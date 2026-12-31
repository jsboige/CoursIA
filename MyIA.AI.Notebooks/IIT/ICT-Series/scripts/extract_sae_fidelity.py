"""Capture de fidelite de reconstruction SAE par taille (Livrable 1 Phase 0, #8236).

Etablit la verite-terrain demandee par le corps de #8236 : pour chaque taille
modelee localement, mesure ce que le SAE officiel Qwen-Scope reconstruit du
residual stream a sa profondeur appariee, sur la MEME batterie de prompts que
les traces ICT-21 (``PROMPT_SETS`` de :mod:`scripts.extract_sae_traces` --
batterie appariee, Phase 2 de l'issue).

Pour chaque jeu de prompts et pour le corpus aggrege :

* capture du ``resid_post`` a ``--layer-frac`` (profondeur relative appariee,
  convention cross-echelle de la serie) ;
* encodage top-k officiel (demo Qwen-Scope) puis decodage ``acts @ W_dec``
  (le checkpoint stocke ``W_dec`` en [d_model, d_sae] : mathematiquement
  ``acts @ W_dec.T``, prises en colonnes) :
  la reconstruction est produite par le pipeline pour que la metrique mesure
  ce que l'aval consomme reellement ;
* metriques : MSE par element, FVU corpus, L0 mesure, compte d'activations
  par feature -> features mortes. Toutes calculees par
  :mod:`ict.sae_calibration` (numpy-only, teste unitairement) -- aucun calcul
  duplique dans ce script.

Sortie ``traces/calib_fidelity_<slug>_layer{L}of{N}.npz``, ou le meme nom sous
``traces/nf4/`` avec ``--quant nf4`` (``N`` = nombre total
de couches, convention des artefacts ICT-21, sans pickle) :

* ``counts_total`` [d_sae] int64 et ``counts_<set>`` -- activites par feature ;
* ``l0_vals_<set>`` [T, k] float16 -- valeurs top-k (distribution L0) ;
* ``report`` -- JSON : ``fidelity_report`` corpus + un sous-dict par jeu ;
* ``meta`` -- modele / depot SAE / couche / k / d_model.

GPU UNIQUEMENT (regle d'architecture : ``ict/`` reste numpy-only, ce script
confine torch/transformers, cf :mod:`scripts.extract_sae_traces`). Dimensionne
pour les cartes 8 Go de la serie : bf16, un seul modele en memoire, un prompt
a la fois.

Usage (carte locale, venv GPU) :
    python extract_sae_fidelity.py --model Qwen/Qwen3-1.7B-Base \
        --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 --layer-frac 0.5
"""
from __future__ import annotations

import argparse
import json
import re
import sys
import time
from pathlib import Path

import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
# Le module voisin est importe par son **nom de fichier**, pas par le nom de
# paquet `scripts.` : un paquet `scripts/` regulier d'un autre workspace peut
# ombrer le notre (mesure : `d:\2025-Epita-Intelligence-Symbolique` est sur
# sys.path de l'env `coursia-sae` et porte un `scripts/__init__.py`), et
# l'import `from scripts.extract_sae_traces import ...` irait alors chercher
# le module chez l'autre workspace -- batterie de prompts differente, donc
# mesure non comparable a celle des traces deja publiees.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ict.nf4_calibration import (  # noqa: E402
    QUANTIZATIONS,
    check_readout_quantization,
    trace_directory,
)
from ict.sae_calibration import (  # noqa: E402
    dead_features,
    fidelity_report,
    fraction_variance_unexplained,
    l0_measured,
    reconstruction_mse,
    sommes_carres,
)
from ict.sae_traces import (  # noqa: E402
    assert_sae_topk_compatible,
    check_sae_model_match,
    check_sae_pairing,
    resolve_capture_layer,
)
from extract_sae_traces import (  # noqa: E402
    PROMPT_SETS,
    declared_lineage,
    fetch_sae_config,
    load_sae,
    model_facts_from_config,
    sae_encode_topk,
)

DEFAULT_MODEL = "Qwen/Qwen3-1.7B-Base"
DEFAULT_SAE_REPO = "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50"


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    depth = p.add_mutually_exclusive_group()
    depth.add_argument("--layer", type=int, default=None,
                       help="couche resid_post absolue")
    depth.add_argument("--layer-frac", type=float, default=None,
                       help="profondeur relative appariee (defaut 0.5 si ni --layer "
                            "ni --layer-frac, convention #8236)")
    p.add_argument("--model", default=DEFAULT_MODEL)
    p.add_argument("--sae-repo", default=DEFAULT_SAE_REPO)
    p.add_argument("--out-dir", default=str(Path(__file__).resolve().parent.parent / "traces"))
    p.add_argument("--variant-tag", default="",
                   help="suffixe du nom de trace (ex. 'sanspos0') : il permet "
                        "de publier une VARIANTE de la meme mesure dans un "
                        "fichier distinct, sans ecraser la trace canonique. "
                        "La trace se lit toujours avec son report.")
    p.add_argument("--k", type=int, default=None,
                   help="top-k d'encodage (defaut : lu du config.json du depot SAE)")
    p.add_argument("--max-gpu-gib", type=float, default=None,
                   help="si defini : charger le modele en device_map=auto avec ce "
                        "budget GPU GiB (le surplus de couches en RAM CPU, bf16 "
                        "intact -- aucune quantification). Pour mesurer sur une "
                        "carte plus petite que le modele (ex. 8B/9B sur 16 Gio) ; "
                        "la metrique est inchangee, seul le placement bouge.")
    p.add_argument("--quant", choices=QUANTIZATIONS, default="bf16",
                   help="precision de lecture ; nf4 = quatre bits, trace rangee "
                        "dans nf4/ (controle de quantification, #8236)")
    p.add_argument("--prompts-json", default=None,
                   help="jeux de prompts externes (JSON {set_name: [textes]}) "
                        "au lieu de PROMPT_SETS : c'est le canal par lequel "
                        "une autre lane fournit les cas caches de #35130 "
                        "(empreinte sha256 publiee avant la mesure). Le meme "
                        "fichier doit servir aux deux modeles : les textes "
                        "doivent etre identiques de part et d'autre.")
    p.add_argument("--recon", choices=["sae", "constant"], default="sae",
                   help="mode de reconstruction : 'sae' = la reconstruction "
                        "produite par le pipeline (mesure) ; 'constant' = le "
                        "biais du decodeur seul, sans aucune activation "
                        "(temoin : une reconstruction qui n'utilise rien du "
                        "signal doit tomber au niveau du bruit, FVU proche "
                        "de 1). Meme richesse de sortie, aucun sens.")
    p.add_argument("--permute-decoder", type=int, default=None,
                   metavar="GRAINE",
                   help="temoin negatif : permute les lignes de W_dec "
                        "(les directions decodees des features), donc chaque "
                        "feature est lue dans la direction d'une autre. Le "
                        "FVU mesure alors la desalignement du decodeur, pas "
                        "la fidelite du SAE. Meme richesse, aucun sens. La "
                        "trace produite est un temoin, pas une mesure : "
                        "l'ecrire dans un autre dossier (--out-dir).")
    p.add_argument("--allow-sibling", action="store_true",
                   help="autorise l'application du SAE a un JUMEAU du modele "
                        "sur lequel il a ete appris (meme architecture, poids "
                        "differents : c'est le transfert de sonde mesure par "
                        "#35181). La garde exige alors la lignee declaree par "
                        "la carte du modele vise (balise HF 'base_model:') ET "
                        "l'egalite d'architecture (d_model, nombre de couches, "
                        "vocabulaire) avec le modele de base. Sans ce drapeau, "
                        "tout modele autre que celui du SAE est refuse : "
                        "d_model seul ne suffit pas (2048 est partage par "
                        "Qwen3-1.7B-Base et Qwen3.5-2B-Base).")
    return p.parse_args()


def model_slug(model: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", model.split("/")[-1].lower()).strip("-")


def main() -> None:
    args = parse_args()
    if args.layer is None and args.layer_frac is None:
        args.layer_frac = 0.5
    if args.quant == "nf4" and args.max_gpu_gib is not None:
        sys.exit("ERREUR: --quant nf4 tient sur une seule carte, sans --max-gpu-gib.")
    t0 = time.time()
    torch.manual_seed(42)
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"[device] {device}" + (f" ({torch.cuda.get_device_name(0)})" if device.type == "cuda" else ""))

    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer

    print(f"[load] config {args.model} ...")
    cfg = AutoConfig.from_pretrained(args.model)
    text_cfg = getattr(cfg, "text_config", cfg)
    n_layers = getattr(text_cfg, "num_hidden_layers", None)
    d_model = getattr(text_cfg, "hidden_size", None)
    depth = resolve_capture_layer(n_layers, args.layer, args.layer_frac)
    layer = depth["layer"]
    print(f"[depth] couche {layer}/{n_layers - 1} (frac {depth['layer_frac']:.3f})")

    # Garde quantization : les SAE sont entraines sur le residual pleine
    # precision. Un checkpoint deja quantifie est refuse dans les deux modes ;
    # la lecture NF4 se demande par --quant et part dans son propre dossier.
    check_readout_quantization(getattr(cfg, "quantization_config", None), args.quant)

    # --- Garde d'appariement SAE / modele, AVANT le telechargement du SAE --- #
    # `check_sae_model_match` ne compare que d_model, et 2048 est partage par
    # Qwen3-1.7B-Base (28 couches) et Qwen3.5-2B-Base (24 couches) : un SAE
    # du 1,7 B passe la garde sur le 2 B et lit les features a la mauvaise
    # profondeur, silencieusement. La garde d'appariement exige l'identite du
    # modele de base ; en mode jumeau (--allow-sibling) elle exige la lignee
    # declaree ET l'egalite d'architecture avec le modele de base.
    sae_cfg = fetch_sae_config(args.sae_repo)
    model_facts = model_facts_from_config(cfg)
    base_facts = None
    lineage = None
    if args.allow_sibling:
        base_id = str(sae_cfg.get("base_model") or "")
        lineage = declared_lineage(args.model)
        if base_id:
            try:
                base_facts = model_facts_from_config(
                    AutoConfig.from_pretrained(base_id))
            except Exception as exc:  # noqa: BLE001
                print(f"[appariement] architecture du modele de base "
                      f"inconnue ({base_id}) : {exc}")
    try:
        pairing = check_sae_pairing(sae_cfg, model_facts, args.model,
                                    args.sae_repo, args.allow_sibling,
                                    base_facts, lineage)
    except ValueError as exc:
        sys.exit(f"ERREUR: {exc}")
    print(f"[appariement] mode={pairing['mode']} "
          f"sae_ appris sur {pairing['base_model']} / modele vise "
          f"{pairing['model']} (d_model={pairing['d_model']}, "
          f"couches={pairing['n_layers']})")

    sae = load_sae(args.sae_repo, layer, device)
    check_sae_model_match(sae["W_enc"].shape[1], d_model, args.sae_repo, args.model)
    if sae["W_dec"] is None:
        sys.exit(f"ERREUR: {args.sae_repo} n'expose pas W_dec -- reconstruction impossible.")
    # Layout heterogene : les checkpoints W32K (1.7B et 2B, verifies firsthand)
    # stockent W_dec [d_model, d_sae]. Normalisation vers [d_sae, d_model],
    # non ambigue car d_model != d_sae sur toutes les releases visees.
    if sae["W_dec"].shape[0] == d_model:
        sae["W_dec"] = sae["W_dec"].t().contiguous()

    # Temoin negatif : decodeur permute (meme richesse, aucun sens). Les
    # lignes de W_dec sont les directions decodees des features ; les
    # permuter fait que chaque feature est lue dans la direction d'une
    # autre, et le FVU mesure alors le desalignement du decodeur.
    decoder_permuted = None
    if args.permute_decoder is not None:
        generator = torch.Generator().manual_seed(int(args.permute_decoder))
        permutation = torch.randperm(sae["W_dec"].shape[0], generator=generator)
        sae["W_dec"] = sae["W_dec"][permutation].contiguous()
        decoder_permuted = int(args.permute_decoder)
        print(f"[temoin] decodeur permute (graine {decoder_permuted}) : "
              "le FVU qui suit mesure le desalignement, pas la fidelite.")

    # k : lu depuis le config.json du depot SAE (top-k officiel de la release),
    # garde assert_sae_topk_compatible contre une --k explicite divergente.
    # Les releases Qwen-Scope exposent le top-k sous la cle "k" (le fallback 50
    # ne serait correct que pour les releases L0_50 -- L0_100 serait faux).
    k_release = int(sae_cfg.get("k") or 50)
    k = args.k if args.k is not None else k_release
    assert_sae_topk_compatible(k_release, k)
    print(f"[sae] k={k} (release {args.sae_repo.rsplit('-', 1)[-1]})")

    print(f"[load] modele {args.model} ({args.quant}) ...")
    if args.quant == "nf4":
        from scripts.nf4_loading import load_nf4_by_shard, quantized_linear_counts

        model = load_nf4_by_shard(args.model)
        print(f"[quant] couches lineaires {quantized_linear_counts(model)}")
    elif args.max_gpu_gib is not None:
        # Placement mixte GPU/CPU : les couches qui ne tiennent pas dans le
        # budget residient en RAM CPU. Le bf16 est preserve colonne par
        # colonne (aucune quantification -> la garde bf16 reste vraie),
        # le hook ramene le residual ou qu'il soit calcule.
        model = AutoModelForCausalLM.from_pretrained(
            args.model, torch_dtype=torch.bfloat16, device_map="auto",
            max_memory={0: f"{args.max_gpu_gib}GiB", "cpu": "64GiB"},
        )
    else:
        model = AutoModelForCausalLM.from_pretrained(
            args.model, torch_dtype=torch.bfloat16, device_map=device
        )
    model.eval()
    tokenizer = AutoTokenizer.from_pretrained(args.model)
    blocks = model.model.layers

    d_sae = sae["W_enc"].shape[0]

    # Jeux de prompts : batterie canonique de la serie, ou jeu externe
    # (canal des cas caches de #35130). Le meme jeu doit servir aux deux
    # modeles : c'est la condition "memes textes" de la mesure.
    prompt_sets = PROMPT_SETS
    if args.prompts_json:
        with open(args.prompts_json, encoding="utf-8") as f:
            custom = json.load(f)
        if (not isinstance(custom, dict) or not custom or not all(
                isinstance(v, list) and v
                and all(isinstance(t, str) and t for t in v)
                for v in custom.values())):
            sys.exit("ERREUR: --prompts-json doit etre un dict non vide "
                     "{set_name: [textes non vides]}.")
        prompt_sets = custom
        print(f"[prompts] {len(prompt_sets)} jeux charges depuis "
              f"{args.prompts_json} "
              f"({sum(len(v) for v in prompt_sets.values())} prompts)")

    arrays: dict[str, np.ndarray] = {}
    h_all: list[np.ndarray] = []
    r_all: list[np.ndarray] = []
    v_all: list[np.ndarray] = []
    # Meme extraction, deux populations : tous les jetons, et les memes jetons
    # SANS la position initiale de chaque texte. Le premier jeton porte une
    # activation massive (Sun, Chen, Kolter, Liu, *Massive Activations in Large
    # Language Models*, COLM 2024, arXiv 2402.17762) : il domine la variance
    # expliquee par le SAE. Mesurer les deux populations dans la MEME passe
    # rend la comparaison interne au run, sans deux extractions a comparer.
    h_all_sans0: list[np.ndarray] = []
    r_all_sans0: list[np.ndarray] = []
    counts_total = np.zeros(d_sae, dtype=np.int64)
    per_set: dict[str, dict] = {}

    for set_name, prompts in prompt_sets.items():
        h_parts, r_parts, v_parts, ids_parts = [], [], [], []
        h_parts_sans0, r_parts_sans0 = [], []
        for text in prompts:
            enc = tokenizer(text, return_tensors="pt").to(device)
            captured: dict[str, torch.Tensor] = {}

            def hook(module, inputs, output):
                out = output[0] if isinstance(output, tuple) else output
                captured["h"] = out.detach()[0].to(torch.float32).cpu()

            handle = blocks[layer].register_forward_hook(hook)
            with torch.no_grad():
                model(**enc)
            handle.remove()
            h = captured["h"]                                    # [T, d] f32
            ids, vals = sae_encode_topk(h, sae, k=k)             # convention demo
            # Reconstruction sparse-exacte : somme des k contributions decodeur
            # + b_dec (decode officiel topk_sae Qwen-Scope). b_dec [d_model] est
            # du meme ordre que le signal sur les modeles a residual de faible
            # variance (9B hybride couche 16 : FVU 1.72 sans / 0.35 avec) --
            # l'omettre n'etait pas neutre.
            w_cols = sae["W_dec"][ids.to(torch.long)]            # [T, k, d]
            recon = torch.einsum("tk,tkd->td", vals.to(torch.float32), w_cols)
            if sae.get("b_dec") is not None:
                recon = recon + sae["b_dec"].to(torch.float32)
            if args.recon == "constant":
                # Temoin : une reconstruction qui n'utilise **aucune**
                # activation -- le seul bias du decodeur. Elle doit tomber au
                # niveau du bruit (FVU proche de 1) ; sinon la metrique ne
                # mesure rien.
                recon = (sae["b_dec"].to(torch.float32).expand_as(recon).clone()
                         if sae.get("b_dec") is not None
                         else torch.zeros_like(recon))
            h_parts.append(h.numpy())
            r_parts.append(recon.numpy())
            v_parts.append(vals.to(torch.float16).numpy())
            ids_parts.append(ids.numpy())
            # Position initiale ecustee : la population « sans premier
            # jeton » est le meme signal moins sa tete.
            h_parts_sans0.append(h.numpy()[1:])
            r_parts_sans0.append(recon.numpy()[1:])
        h_set = np.concatenate(h_parts)                          # [T_set, d]
        r_set = np.concatenate(r_parts)
        v_set = np.concatenate(v_parts).astype(np.float32)       # [T_set, k]
        h_set_sans0 = np.concatenate(h_parts_sans0)              # [T_set - n_textes, d]
        r_set_sans0 = np.concatenate(r_parts_sans0)
        # Counts alignes sur la semantique de ict.sae_calibration : une feature
        # est "active" sur un token si sa valeur relu est NON NULLE (un slot
        # top-k selectionne mais annule par relu n'est pas une activation).
        counts_set = np.zeros(d_sae, dtype=np.int64)
        for i, v in zip(ids_parts, v_parts):
            live = i.reshape(-1)[v.reshape(-1).astype(np.float32) > 0]
            np.add.at(counts_set, live, 1)
        counts_total += counts_set
        sommes_set = sommes_carres(h_set, r_set)
        sommes_set_sans0 = (sommes_carres(h_set_sans0, r_set_sans0)
                            if h_set_sans0.shape[0] > 0 else None)
        per_set[set_name] = {
            "n_tokens": int(h_set.shape[0]),
            "reconstruction_mse": round(reconstruction_mse(h_set, r_set), 6),
            "fvu": round(fraction_variance_unexplained(h_set, r_set), 4),
            "l0_measured": round(l0_measured(v_set), 2),
            # Les deux sommes de chaque population : elles se comparent
            # population contre population (part de la position initiale dans
            # l'inexplique), sans deduire une moyenne a la main.
            "sse_residual": sommes_set["sse_residual"],
            "ssq_total": sommes_set["ssq_total"],
            "n_tokens_sans_premier_jeton": int(h_set_sans0.shape[0]),
            "fvu_sans_premier_jeton": (
                round(fraction_variance_unexplained(h_set_sans0, r_set_sans0), 4)
                if h_set_sans0.shape[0] > 0 else None
            ),
            "sse_residual_sans_premier_jeton": (
                sommes_set_sans0["sse_residual"] if sommes_set_sans0 else None),
            "ssq_total_sans_premier_jeton": (
                sommes_set_sans0["ssq_total"] if sommes_set_sans0 else None),
        }
        arrays[f"counts_{set_name}"] = counts_set
        arrays[f"l0_vals_{set_name}"] = v_set.astype(np.float16)
        h_all.append(h_set)
        r_all.append(r_set)
        v_all.append(v_set)
        h_all_sans0.append(h_set_sans0)
        r_all_sans0.append(r_set_sans0)
        print(f"[set] {set_name}: {per_set[set_name]}")

    h_corpus = np.concatenate(h_all)
    r_corpus = np.concatenate(r_all)
    v_corpus = np.concatenate(v_all)
    h_corpus_sans0 = np.concatenate(h_all_sans0)
    r_corpus_sans0 = np.concatenate(r_all_sans0)
    label = f"{model_slug(args.model)} / {args.sae_repo.rsplit('-', 2)[-2]} ({layer}/{n_layers - 1})"
    report = fidelity_report(
        h_corpus, r_corpus, v_corpus, counts_total,
        k_release=k_release, label=label,
    )
    report["per_set"] = per_set
    # Meme extraction, deux populations : le rapport porte les DEUX FVU, au
    # niveau corpus comme au niveau de chaque jeu. C'est la valeur corpus qui
    # est publiee dans la litterature (et dans le tableau cross-echelle des
    # carnets) : sans elle, la comparaison « avec / sans premier jeton » n'a
    # pas de point de depart comparable.
    report["n_tokens_sans_premier_jeton"] = int(h_corpus_sans0.shape[0])
    report["fvu_sans_premier_jeton"] = (
        round(fraction_variance_unexplained(h_corpus_sans0, r_corpus_sans0), 4)
        if h_corpus_sans0.shape[0] > 0 else None
    )
    # Les deux sommes de la population « sans premier jeton » : elles se
    # comparent a celles de la population complete (meme extraction), et le
    # rapport des residus donne la part que porte la position initiale.
    if h_corpus_sans0.shape[0] > 0:
        sommes_corpus_sans0 = sommes_carres(h_corpus_sans0, r_corpus_sans0)
        report["sse_residual_sans_premier_jeton"] = sommes_corpus_sans0["sse_residual"]
        report["ssq_total_sans_premier_jeton"] = sommes_corpus_sans0["ssq_total"]
    report["sae_repo"] = args.sae_repo
    report["model"] = args.model
    report["layer_frac"] = depth["layer_frac"]

    out_dir = trace_directory(args.out_dir, args.quant)
    out_dir.mkdir(parents=True, exist_ok=True)
    out = out_dir / (
        f"calib_fidelity_{model_slug(args.model)}"
        + (f"_temoin_permute{decoder_permuted}" if decoder_permuted is not None
           else "")
        + ("_temoin_constant" if args.recon == "constant" else "")
        + (f"_{args.variant_tag}" if args.variant_tag else "")
        + f"_layer{layer}of{n_layers}.npz"
    )
    np.savez_compressed(
        out,
        counts_total=counts_total,
        report=np.array(json.dumps(report, ensure_ascii=False)),
        meta=np.array(json.dumps({
            "model": args.model, "sae_repo": args.sae_repo, "layer": layer,
            "n_layers": n_layers, "d_model": d_model, "d_sae": d_sae, "k": k,
            "quantization": args.quant,
            "decoder_permuted": decoder_permuted,
            "recon_mode": args.recon,
            "prompts_json": args.prompts_json,
            "variant_tag": args.variant_tag,
            # Appariement verifie : une trace qui ne dit pas avec quel modele
            # le SAE a ete appris, ni s'il s'agit d'un jumeau, ne permet pas
            # de relire le resultat.
            "pairing": pairing,
        }, ensure_ascii=False)),
        **arrays,
    )
    print(f"[out] {out} ({out.stat().st_size / 1e6:.1f} Mo)")
    print(f"[done] {time.time() - t0:.1f}s")


if __name__ == "__main__":
    main()
