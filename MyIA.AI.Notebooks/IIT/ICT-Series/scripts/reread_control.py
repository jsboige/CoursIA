"""Controle de relecture : le moteur qui relit aurait-il choisi les memes mots ?

Un agent joue a pleine vitesse ; son texte complet est ensuite relu, mot pour
mot, par les memes poids, dans un moteur qui expose les etats internes. C'est
la methode qui evite de ralentir l'agent pour le sonder (#35181).

Avant de croire une mesure prise par ce moteur de relecture, il faut savoir
si **le moteur de relecture aurait bien choisi les memes mots** que le
serveur. Ce script mesure precisement cela : la part des positions ou les
deux choix diffèrent.

Trois etats de la mesure, tous rendus dans le meme artefact :

``apparié``
    le texte produit par le modele, relu par le meme modele. C'est le
    **plancher** de la paire de moteurs : il mesure le bruit numerique de la
    relecture (generation avec cache KV contre passe complete en teacher
    forcing), pas une divergence de fond.
``étranger``
    un texte tire au hasard, relu par le meme modele. C'est le **temoin
    negatif** : il doit diverger massivement. S'il ne diverge pas, la
    mesure ne sait rien distinguer et le rapport le dit.
``serveur``
    le texte produit par un serveur OpenAI-compatible (vLLM en production),
    relu localement. C'est le cas qui interesse l'agent reel.

Usage (GPU, env ``coursia-sae``)::

    python scripts/reread_control.py --model Qwen/Qwen3-1.7B \
        --max-new-tokens 96 --out runs/reread_control_qwen3-1-7b.json

    python scripts/reread_control.py --self-test --model Qwen/Qwen3-1.7B \
        --out runs/reread_control_selftest.json

    python scripts/reread_control.py --model Qwen/Qwen3-1.7B \
        --server-url http://127.0.0.1:8000/v1/chat/completions \
        --served-model qwen2.5:7b --out runs/reread_control_serveur.json

GPU UNIQUEMENT : ``ict/`` reste numpy-only, ce script confine torch et
transformers (regle d'architecture de la serie).
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
# Le module voisin est importe par son **nom de fichier**, pas par le nom de
# paquet `scripts.` : un paquet `scripts/` regulier d'un autre workspace peut
# ombrer le notre (mesure : `d:\2025-Epita-Intelligence-Symbolique` est sur
# sys.path de cet env et porte un `scripts/__init__.py`), et l'import
# `from scripts.extract_sae_traces import ...` irait alors chercher le
# module chez l'autre workspace -- import silencieusement different, donc
# batterie de prompts differente, donc mesure incomparable.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ict.reread_metrics import divergence_positions  # noqa: E402
from extract_sae_traces import PROMPT_SETS  # noqa: E402

DEFAULT_MODEL = "Qwen/Qwen3-1.7B"

# Plafond du planker "apparié" : la part des positions ou le moteur de
# relecture differe du texte qu'il relit, quand il s'agit des memes poids.
# Au-dela, la relecture ne rejoue pas le meme agent et le controle est
# inconcluant -- consequence ecrite dans la fiche de #35181, avant la mesure.
MATCHED_SHARE_CEILING = 0.02


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    p.add_argument("--model", default=DEFAULT_MODEL,
                   help="modele dont les poids servent a la relecture")
    p.add_argument("--out", default=None,
                   help="chemin du JSON de sortie (defaut : stdout)")
    p.add_argument("--max-new-tokens", type=int, default=96)
    p.add_argument("--prompt-set", default="series",
                   choices=["series"],
                   help="batterie de prompts : 'series' = un prompt par jeu "
                        "canonique de scripts/extract_sae_traces.py")
    p.add_argument("--prompts-file", default=None,
                   help="fichier texte, un prompt par ligne (prime sur "
                        "--prompt-set)")
    p.add_argument("--server-url", default=None,
                   help="endpoint OpenAI-compatible qui sert le texte a relire "
                        "(vLLM en production). Sans ce drapeau, le texte est "
                        "produit par ce meme processus.")
    p.add_argument("--served-model", default=None,
                   help="nom du modele servi, tel que le serveur l'attend")
    p.add_argument("--seed", type=int, default=42,
                   help="graine du temoin negatif (texte etranger)")
    p.add_argument("--self-test", action="store_true",
                   help="ajoute le temoin negatif et rend un verdict "
                        "(le plan de la mesure reste valide sans)")
    p.add_argument("--max-gpu-gib", type=float, default=None,
                   help="budget GPU du placement des poids (device_map=auto)")
    return p.parse_args()


def load_model(model_id: str, device: torch.device,
               max_gpu_gib: float | None):
    from transformers import AutoModelForCausalLM, AutoTokenizer

    tokenizer = AutoTokenizer.from_pretrained(model_id)
    if max_gpu_gib is not None:
        model = AutoModelForCausalLM.from_pretrained(
            model_id, dtype=torch.bfloat16, device_map="auto",
            max_memory={0: f"{max_gpu_gib}GiB", "cpu": "64GiB"},
        )
    else:
        # Placement direct : `device_map` ecrit chaque tenseur a sa
        # destination au moment de la lecture du checkpoint. Sans lui,
        # transformers materialise d'abord la copie CPU complete du state
        # dict -- puis un `.to(device)` la recopie sur la carte.
        # Rattachement a l'erreur 1455 (os error, `safe_open`) du siege
        # `myia-po-2024` : SUPPOSE, non mesure. `safe_open` projette le
        # fichier de poids avant toute copie CPU, et aucun drapeau de
        # transformers n'y change rien ; la mesure de la charge de commit
        # au pic sur la carte 8 Go de ce siege est demandee a
        # `myia-po-2024:CoursIA-2` (protocole dans le body de la PR). Tant
        # qu'elle n'est pas faite, ce remede est mesure sur les appels
        # reels au chargeur, pas sur la cause de l'erreur 1455.
        model = AutoModelForCausalLM.from_pretrained(
            model_id, dtype=torch.bfloat16, device_map={"": device})
    model.eval()
    return tokenizer, model


def series_prompts() -> list[tuple[str, str]]:
    """Un prompt par jeu canonique de la serie (memes textes que les traces)."""
    return [(name, texts[0]) for name, texts in PROMPT_SETS.items() if texts]


def read_prompts(path: str) -> list[tuple[str, str]]:
    lines = [line.strip() for line in Path(path).read_text(encoding="utf-8").splitlines()]
    return [(f"ligne_{i + 1}", line) for i, line in enumerate(lines) if line]


def generate_ids(model, tokenizer, prompt: str, max_new_tokens: int,
                 device: torch.device) -> tuple[list[int], int]:
    """Genere en greedy. Renvoie (ids complets, longueur du prompt)."""
    enc = tokenizer(prompt, return_tensors="pt").to(device)
    n_prompt = int(enc["input_ids"].shape[1])
    with torch.no_grad():
        out = model.generate(
            **enc, max_new_tokens=int(max_new_tokens), do_sample=False,
            num_beams=1, pad_token_id=tokenizer.eos_token_id,
        )
    return out[0].tolist(), n_prompt


def replay_argmax(model, ids: list[int], device: torch.device) -> list[int]:
    """Rejoue la suite en teacher forcing et rend le choix du moteur.

    ``pred[t]`` est le jeton que le moteur aurait choisi a la position
    ``t + 1`` ; la suite rendue est donc alignee sur ``ids[1:]``.
    """
    tensor = torch.tensor([ids], dtype=torch.long, device=device)
    with torch.no_grad():
        logits = model(input_ids=tensor, use_cache=False).logits[0]
    return logits.argmax(dim=-1)[:-1].tolist()


def fetch_server_text(url: str, served_model: str, prompt: str,
                      max_tokens: int) -> str:
    """Texte produit par un serveur OpenAI-compatible (greedy, temperature 0)."""
    import urllib.error
    import urllib.request

    payload = json.dumps({
        "model": served_model,
        "messages": [{"role": "user", "content": prompt}],
        "temperature": 0.0,
        "max_tokens": int(max_tokens),
    }).encode("utf-8")
    request = urllib.request.Request(
        url, data=payload,
        headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(request, timeout=300) as response:
            body = json.loads(response.read().decode("utf-8"))
    except urllib.error.URLError as exc:
        raise RuntimeError(f"serveur injoignable ({url}) : {exc}") from exc
    return body["choices"][0]["message"]["content"]


def measure_text(tokenizer, model, ids: list[int], n_prompt: int,
                 device: torch.device,
                 reference_ids: list[int] | None = None) -> dict:
    """Divergence entre les jetons rejoues et la suite de reference.

    Seules les positions **generees** sont comparables. Les jetons du prompt
    ont ete ecrits par un humain : le choix du moteur n'a aucune raison de
    les reproduire, et les comparer ferait diverger la mesure sur des
    positions qui ne mesurent rien (constat du 28/12 : la comparaison de
    toute la suite donnait 37 % de divergence pour un modele et un moteur
    identiques, contre une valeur qui doit tendre vers zero).

    ``reference_ids`` permet de substituer une autre suite de reference (le
    temoin etranger) ; elle est alors alignee sur les memes positions.
    """
    replay = replay_argmax(model, ids, device)
    if n_prompt < 1:
        n_prompt = 1
    reference = (ids[n_prompt:] if reference_ids is None
                 else reference_ids[n_prompt:])
    return divergence_positions(reference, replay[n_prompt - 1:])


def main() -> None:
    args = parse_args()
    t0 = time.time()
    torch.manual_seed(args.seed)
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    prompts = (read_prompts(args.prompts_file) if args.prompts_file
               else series_prompts())
    print(f"[device] {device}" + (f" ({torch.cuda.get_device_name(0)})"
                                   if device.type == "cuda" else ""))
    print(f"[model] {args.model}")
    print(f"[prompts] {len(prompts)}")

    tokenizer, model = load_model(args.model, device, args.max_gpu_gib)

    records = []
    last_prompt_length = 0
    for name, text in prompts:
        if args.server_url:
            served = fetch_server_text(args.server_url,
                                       args.served_model or args.model, text,
                                       args.max_new_tokens)
            ids = tokenizer(served, return_tensors="pt")["input_ids"][0].tolist()
            # Le serveur expose le texte, pas ses identifiants : la suite
            # rejouee est la **retokenisation** locale. L'ecart eventuel de
            # re-tokenisation est donc dans la mesure, et il est dit.
            # n_prompt = 1 : tout le texte servi a ete choisi par le
            # serveur, sauf le premier jeton, qui n'a pas de contexte ici.
            stats = measure_text(tokenizer, model, ids, 1, device)
            last_prompt_length = 1
        else:
            ids, n_prompt = generate_ids(model, tokenizer, text,
                                         args.max_new_tokens, device)
            stats = measure_text(tokenizer, model, ids, n_prompt, device)
            last_prompt_length = n_prompt
            # Temoin "deux tirages du meme cas" : la generation est-elle
            # reproductible ? C'est le bruit de fond du serveur.
            ids2, _ = generate_ids(model, tokenizer, text,
                                   args.max_new_tokens, device)
            stats["repeat_identical"] = bool(ids2 == ids)
        records.append({
            "id": name,
            "text": text,
            "n_tokens": len(ids),
            "divergence": stats,
        })
        print(f"[prompt] {name}: part divergente = "
              f"{stats['share']:.4f} ({stats['n_divergent']}/{stats['n_positions']})")

    total_positions = sum(r["divergence"]["n_positions"] for r in records)
    total_divergent = sum(r["divergence"]["n_divergent"] for r in records)
    summary = {
        "n_positions": int(total_positions),
        "n_divergent": int(total_divergent),
        "share": float(total_divergent) / float(total_positions)
        if total_positions else 0.0,
    }

    witnesses: dict = {}
    if args.self_test:
        # Temoin negatif : un texte etranger, relu par le meme modele. Il doit
        # diverger massivement ; sinon la mesure ne distingue rien.
        name, text = prompts[0]
        ids, n_prompt_w = generate_ids(model, tokenizer, text,
                                       args.max_new_tokens, device)
        rng = np.random.default_rng(args.seed)
        vocab = int(getattr(model.config, "vocab_size", 0) or 151936)
        noise = rng.integers(0, vocab, size=len(ids)).tolist()
        foreign = measure_text(tokenizer, model, ids, n_prompt_w, device,
                               reference_ids=noise)
        matched = summary
        witnesses = {
            "apparié": matched,
            "étranger": foreign,
        }
        ok = (matched["share"] <= MATCHED_SHARE_CEILING
              and foreign["share"] > matched["share"])
        verdict = ("TEMOINS_CONSISTANTS" if ok else "TEMOINS_INCOHERENTS")
        print(f"[temoin] apparié={matched['share']:.4f} "
              f"(plafond {MATCHED_SHARE_CEILING}) "
              f"étranger={foreign['share']:.4f} -> {verdict}")

    artifact = {
        "instrument": "reread_control",
        "issue": 35181,
        "model": args.model,
        "served_by": (f"server:{args.server_url}" if args.server_url
                      else "in_process_generate"),
        "served_model": args.served_model,
        "device": str(device),
        "dtype": "bfloat16",
        "max_new_tokens": int(args.max_new_tokens),
        "seed": int(args.seed),
        "matched_share_ceiling": MATCHED_SHARE_CEILING,
        "records": records,
        "summary": summary,
        "witnesses": witnesses,
        "verdict": verdict if args.self_test else "MESURE",
        "elapsed_s": round(time.time() - t0, 2),
    }
    text_out = json.dumps(artifact, ensure_ascii=False, indent=2)
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text_out, encoding="utf-8")
        print(f"[out] {out_path}")
    else:
        print(text_out)
    if args.self_test and verdict != "TEMOINS_CONSISTANTS":
        sys.exit(1)


if __name__ == "__main__":
    main()
