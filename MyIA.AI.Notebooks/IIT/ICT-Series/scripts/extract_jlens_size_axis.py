#!/usr/bin/env python3
"""Axe de taille J-Lens : lecture entraînée, contrôles multi-graines, deux instruments.

Le contrôle historique (``apply_control_permutation``) permute les lignes de la matrice
d'entrée. Sur les petits modèles Qwen (1.7B, 2B, 4B), cette matrice est aussi la tête de
sortie (``tie_word_embeddings``) : la permutation brouille alors une seconde fois les
identifiants que la lentille rend. À 8B, 9B et 14B, la tête est distincte et rien de tel
n'arrive. Comparer des tailles avec ce contrôle compare donc deux protocoles.

Ici la tête d'origine est conservée à toutes les tailles : seule l'entrée est permutée.
Le contrôle historique reste calculable sans autre passe, car permuter la tête revient à
renommer les identifiants lus ; il est écrit à part (``shift_tied``).

Un seul chargement du modèle sert à toutes les variantes :

- ``trained`` : poids publiés ;
- ``control_s<graine>`` : permutation complète de la matrice d'entrée ;
- ``dose<pour-cent>_s<graine>`` : permutation d'une partie du vocabulaire seulement, pour
  savoir si une observable distingue encore quelque chose ou si elle est saturée.

À chaque variante, une seule passe avant alimente tous les instruments : la lentille
J-Lens, éventuellement une seconde lentille ajustée sur un autre corpus, et la lecture
directe par la tête du modèle (``logit``, sans jacobien).

La sortie est compacte : les dissimilarités entre segments et les décalages, pas les
top-k. Le carnet recalcule ses estimateurs depuis ces dyades.

Exemple ::

    python extract_jlens_size_axis.py --model Qwen/Qwen3-1.7B --precision bf16 \\
        --lens jlens=<cache>/Qwen3-1.7B_jacobian_lens.pt --out-dir ../traces
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import os
import sys
import time
from pathlib import Path
from typing import TYPE_CHECKING

import numpy as np

# Numéros de carte de nvidia-smi : par défaut CUDA range les cartes par vitesse, et un index
# donné peut alors désigner la carte d'un autre service.
os.environ.setdefault("CUDA_DEVICE_ORDER", "PCI_BUS_ID")

if TYPE_CHECKING:
    import torch

SEG_LEN = 16
CONTROL_SEEDS = (42, 43, 44, 45, 46, 47, 48, 49)
DOSES = (0.05, 0.15, 0.40)
DOSE_SEEDS = (42, 43, 44, 45)

# Second jeu de textes, écrit pour ce script : quatre invites neuves par concept,
# de même genre mais souvent plus courtes que les invites publiées. Il sert à demander
# si l'ordre des concepts tient aux concepts ou aux quatre textes qui les représentent.
REPLICATION_SETS: dict[str, list[str]] = {
    "code_python": [
        "def merge_sorted(left, right):\n    merged = []\n    i = j = 0\n"
        "    while i < len(left) and j < len(right):\n        if left[i] <= right[j]:\n"
        "            merged.append(left[i])\n            i += 1\n        else:\n"
        "            merged.append(right[j])\n            j += 1\n    merged.extend(left[i:])\n"
        "    merged.extend(right[j:])\n    return merged\n\nassert merge_sorted([1, 4], [2, 3]) == [1, 2, 3, 4]\n",
        "import csv\nfrom collections import defaultdict\n\ndef totals_by_city(path):\n"
        "    totals = defaultdict(float)\n    with open(path, newline='', encoding='utf-8') as handle:\n"
        "        for row in csv.DictReader(handle):\n            if not row['amount']:\n"
        "                continue\n            totals[row['city']] += float(row['amount'])\n"
        "    return dict(sorted(totals.items(), key=lambda item: -item[1]))\n",
        "class Graph:\n    def __init__(self):\n        self.edges = {}\n\n"
        "    def add_edge(self, a, b, weight=1):\n        self.edges.setdefault(a, []).append((b, weight))\n"
        "        self.edges.setdefault(b, []).append((a, weight))\n\n    def neighbours(self, node):\n"
        "        return [other for other, _ in self.edges.get(node, [])]\n\n    def degree(self, node):\n"
        "        return len(self.edges.get(node, []))\n",
        "import asyncio\n\nasync def fetch_all(urls, session, limit=8):\n    gate = asyncio.Semaphore(limit)\n\n"
        "    async def one(url):\n        async with gate:\n            async with session.get(url) as response:\n"
        "                response.raise_for_status()\n                return await response.text()\n\n"
        "    return await asyncio.gather(*(one(url) for url in urls), return_exceptions=True)\n",
    ],
    "prose_fr": [
        "La boulangerie ouvrait a six heures, mais l'odeur du pain montait dans l'escalier bien avant. "
        "Au deuxieme etage, monsieur Delmas disait qu'il n'avait plus besoin de reveil depuis vingt ans. "
        "Il descendait en pantoufles, achetait une demi-baguette et remontait lire le journal de la veille, "
        "parce que celui du jour, assurait-il, n'avait pas encore eu le temps de se tromper. Sa voisine le "
        "trouvait triste ; lui se croyait simplement organise.",
        "Les tourbieres couvrent une faible part des terres, mais elles retiennent une grande quantite de "
        "carbone. L'eau stagnante y prive les debris vegetaux d'oxygene, et leur decomposition ralentit au "
        "point que la matiere s'accumule pendant des siecles. Quand on les draine pour cultiver ou "
        "construire, l'air penetre de nouveau dans le sol, les microbes reprennent leur travail et le "
        "carbone patiemment stocke repart vers l'atmosphere.",
        "Au marche du samedi, les etals se montent dans un ordre que personne n'a jamais ecrit. Le fromager "
        "prend l'angle, les maraichers se partagent le cote de l'ombre, et le marchand de livres d'occasion "
        "s'installe la ou il reste de la place. Une nouvelle venue avait un jour garni la mauvaise table ; on "
        "ne lui fit aucun reproche, mais toute la matinee les clients lui demanderent du fromage.",
        "L'horlogerie de precision a longtemps servi la navigation. Pour connaitre sa longitude, un marin "
        "devait comparer l'heure du bord a celle du port de depart, et la moindre derive de la montre se "
        "payait en lieues. Les ateliers apprirent donc a compenser la chaleur, le froid et le roulis, en "
        "associant des metaux qui se dilatent differemment. Beaucoup de ces solutions sont encore visibles "
        "dans les montres mecaniques d'aujourd'hui.",
    ],
    "dialogue": [
        "Le client : Bonjour, ma commande devait arriver mardi et je n'ai toujours rien.\n"
        "La conseillere : Je regarde. Vous avez le numero sous les yeux ?\n"
        "Le client : Oui, il finit par 418.\nLa conseillere : Le colis est bloque au depot depuis lundi, "
        "l'adresse etait incomplete.\nLe client : Il manquait quoi ?\nLa conseillere : Le numero du batiment. "
        "Je le corrige et il repart ce soir.\nLe client : Et si je ne suis pas la demain ?\n"
        "La conseillere : Le voisin peut signer, si vous me donnez son nom.",
        "Ines : On garde la scene du train ou on la coupe ?\nMathieu : On la garde, mais elle est trop longue.\n"
        "Ines : Elle dure deux minutes.\nMathieu : Deux minutes ou personne ne parle.\n"
        "Ines : C'est justement pour ca qu'elle marche.\nMathieu : Alors enleve la musique, au moins.\n"
        "Ines : Sans musique on entend le compresseur du studio.\nMathieu : On dira que c'est le train.\n"
        "Ines : Tu plaisantes, mais ca peut passer.",
        "Le professeur : Qui peut me dire pourquoi la glace flotte ?\nLea : Parce qu'elle est plus froide ?\n"
        "Le professeur : L'eau froide coule pourtant sous l'eau tiede.\nLea : Alors parce qu'elle est plus legere.\n"
        "Le professeur : A volume egal, oui. Et pourquoi ?\nKarim : L'eau prend plus de place en gelant.\n"
        "Le professeur : Exact. Que se passe-t-il si on oublie une bouteille pleine au congelateur ?\n"
        "Karim : Elle eclate. J'ai deja essaye.",
        "Nadia : Tu montes la tente pendant que je cherche de l'eau ?\nPaul : Il manque un piquet.\n"
        "Nadia : Regarde dans la poche du sac.\nPaul : Il y a une fourchette et la carte de l'an dernier.\n"
        "Nadia : Prends la fourchette, alors.\nPaul : Pour tenir une tente ?\nNadia : Il n'y a pas de vent.\n"
        "Paul : Il n'y en avait pas non plus l'an dernier.\nNadia : D'accord, je cherche une branche.",
    ],
    "math": [
        "Probleme. Montrer que la somme des n premiers entiers impairs vaut n^2.\nSolution. Par recurrence. "
        "Pour n = 1, la somme vaut 1 = 1^2. Supposons 1 + 3 + ... + (2n - 1) = n^2. On ajoute l'entier impair "
        "suivant, 2n + 1 : la somme devient n^2 + 2n + 1 = (n + 1)^2. La propriete est vraie au rang n + 1, "
        "donc pour tout n >= 1.",
        "Resolvons l'equation x^2 - 6x + 5 = 0. Le discriminant vaut 36 - 20 = 16, sa racine est 4. Les "
        "solutions sont (6 - 4)/2 = 1 et (6 + 4)/2 = 5. Verification : 1 - 6 + 5 = 0 et 25 - 30 + 5 = 0. Le "
        "polynome se factorise en (x - 1)(x - 5), il est negatif entre 1 et 5 et positif ailleurs.",
        "Soit f(x) = x e^(-x) sur [0, +infini[. Sa derivee est f'(x) = (1 - x) e^(-x), positive avant x = 1 et "
        "negative apres. Le maximum est donc atteint en x = 1 et vaut 1/e, soit environ 0,368. Par parties, "
        "l'integrale de f entre 0 et A vaut 1 - (A + 1) e^(-A), qui tend vers 1 quand A tend vers l'infini.",
        "Theoreme. Il existe une infinite de nombres premiers.\nPreuve. Supposons la liste finie : p1, p2, ..., "
        "pk. Posons N = p1 p2 ... pk + 1. La division de N par chaque pi laisse le reste 1, donc aucun pi ne "
        "divise N. Or N > 1 possede au moins un diviseur premier, qui n'est pas dans la liste. Contradiction : "
        "la liste n'etait pas complete.",
    ],
    "narrative_en": [
        "The lighthouse had been automated for a decade, yet Tobias still climbed the stairs every evening and "
        "wrote the weather in a ledger nobody would collect. On the night of the storm the lamp failed at ten "
        "past two. He stood in the dark for a moment, listening, and then did what his father had taught him: he "
        "lit the old burner, turned the glass by hand, and counted the seconds aloud until morning.",
        "Nobody in the orchestra admitted to moving the piano. It had stood by the east wall since the war, and "
        "on Monday it stood by the window, polished, with a glass of water on the lid. The conductor asked twice "
        "and then let the matter rest. At the end of rehearsal the caretaker sat down and played, badly at first, "
        "the slow movement they had been failing to agree on for a month.",
        "My grandmother kept a map of the village on which she crossed out the houses as they emptied. She did it "
        "without sadness, in pencil, so that a line could be erased if someone came back. The summer I turned "
        "twelve a family with three loud boys took the mill, and she let me hold the rubber. I pressed so hard "
        "that I tore the paper, and she said that was the right way to do it.",
        "The bus broke down eleven miles short of the border, in a place with one petrol pump and a dog. The driver "
        "opened the bonnet, closed it again, and announced that they would wait. By noon the passengers had pooled "
        "their food; by four they knew one another's names. When the replacement finally appeared on the ridge, a "
        "woman near the front sighed and began, very slowly, to pack away the cards.",
    ],
}


def permutation(size: int, seed: int, dose: float = 1.0) -> torch.Tensor:
    """Table ``perm`` telle que la ligne ``i`` reçoit la ligne ``perm[i]``.

    À dose 1, c'est exactement le tirage du contrôle historique, pour la même graine.
    À dose partielle, un sous-ensemble tiré au hasard est décalé d'un cran sur
    lui-même : chacune de ses lignes change, toutes les autres restent en place.
    """
    import torch

    generator = torch.Generator(device="cpu").manual_seed(seed)
    drawn = torch.randperm(size, generator=generator)
    if dose >= 1.0:
        return drawn
    subset = drawn[: int(round(dose * size))]
    perm = torch.arange(size)
    perm[subset] = subset.roll(1)
    return perm


def inverse_permutation(perm: torch.Tensor) -> torch.Tensor:
    """Permutation réciproque : ``inverse[perm[i]] == i``."""
    import torch

    inverse = torch.empty_like(perm)
    inverse[perm] = torch.arange(perm.numel(), device=perm.device)
    return inverse


def segment_matrix(ids: torch.Tensor, vals: torch.Tensor, dim: int) -> torch.Tensor:
    """Vecteurs-segments normés ``[n, dim]`` : somme des top-k de 16 tokens contigus.

    Même définition que ``segment_vectors`` du carnet, valeurs arrondies en ``float16``
    comme dans les traces publiées.
    """
    import torch

    tokens = ids.shape[0]
    n_seg = (tokens + SEG_LEN - 1) // SEG_LEN
    owner = torch.arange(tokens, device=ids.device) // SEG_LEN
    out = torch.zeros(n_seg * dim, dtype=torch.float32, device=ids.device)
    flat = (owner[:, None] * dim + ids.long()).reshape(-1)
    out.index_add_(0, flat, vals.to(torch.float16).float().reshape(-1))
    out = out.reshape(n_seg, dim)
    return out / out.norm(dim=1, keepdim=True).clamp_min(1e-12)


def dyads(vectors: torch.Tensor) -> np.ndarray:
    """Dissimilarités ``(1 - cosinus) / 2`` du triangle supérieur, ligne par ligne."""
    import torch

    delta = (1.0 - vectors @ vectors.T) / 2.0
    rows, cols = torch.triu_indices(len(vectors), len(vectors), 1)
    return delta[rows, cols].cpu().numpy().astype(np.float16)


def shift(reference: torch.Tensor, other: torch.Tensor) -> np.ndarray:
    """Décalage par segment face à la lecture entraînée : ``1 - cosinus``."""
    return (1.0 - (reference * other).sum(dim=1)).cpu().numpy().astype(np.float32)


def variant_plan(
    seeds: tuple[int, ...], doses: tuple[float, ...], dose_seeds: tuple[int, ...]
) -> list[tuple[str, int, float]]:
    """Variantes de contrôle : (nom, graine, dose), le contrôle complet d'abord."""
    plan = [(f"control_s{seed}", seed, 1.0) for seed in seeds]
    plan += [
        (f"dose{round(100 * dose):02d}_s{seed}", seed, dose)
        for dose in doses
        for seed in dose_seeds
    ]
    return plan


def remap_tied_control(source: Path, target: Path) -> dict:
    """Défait la permutation de la tête sur un contrôle publié à matrices partagées.

    La tête permutée rend sous l'identifiant ``i`` le score du token ``perm[i]`` ; la
    correction est donc un renommage exact des identifiants, sans nouvelle lecture.
    """
    import torch

    with np.load(source) as data:
        arrays = {name: data[name] for name in data.files}
    meta = json.loads(str(arrays["__meta__"]))
    if meta["variant"] != "control":
        raise ValueError(f"{source.name} n'est pas une trace de contrôle")
    perm = permutation(int(meta["d_sae"]), int(meta["seed"])).numpy()
    for name in arrays:
        if name.endswith("__topk_ids"):
            arrays[name] = perm[arrays[name]].astype(np.int32)
    meta["head"] = "tête d'origine : identifiants renommés par la permutation du contrôle"
    meta["remapped_from"] = source.name
    arrays["__meta__"] = np.array(json.dumps(meta, ensure_ascii=False))
    np.savez_compressed(target, **arrays)
    return meta


def load_model(name: str, precision: str) -> torch.nn.Module:
    """Charge le modèle sur l'unique carte visible, tête de sortie détachée de l'entrée."""
    import torch
    from transformers import AutoModelForCausalLM

    if precision == "nf4":
        from nf4_loading import load_nf4_by_shard, quantized_linear_counts

        model = load_nf4_by_shard(name)
        print(f"[nf4] {quantized_linear_counts(model)}", flush=True)
    else:
        model = AutoModelForCausalLM.from_pretrained(
            name, dtype=torch.bfloat16, device_map={"": 0}
        ).eval()
    embedding = model.get_input_embeddings().weight
    model.lm_head_was_tied = model.lm_head.weight is embedding
    if model.lm_head_was_tied:
        model.lm_head.weight = torch.nn.Parameter(embedding.detach().clone(), requires_grad=False)
    return model


def read_topk(
    model, lenses: dict, text: str, layer: int, k: int
) -> tuple[dict[str, tuple[torch.Tensor, torch.Tensor]], torch.Tensor]:
    """Une passe avant, puis les ``k`` premiers tokens selon chaque instrument."""
    import torch
    from jlens.hooks import ActivationRecorder

    with torch.no_grad():
        input_ids = model.encode(text)
        with ActivationRecorder(model.layers, at=[layer]) as recorder:
            model.forward(input_ids)
            residual = recorder.activations[layer][0].float()
        out = {}
        for label, lens in lenses.items():
            moved = residual if lens is None else lens.transport(residual, layer)
            vals, ids = torch.topk(model.unembed(moved).float(), k, dim=-1)
            out[label] = (ids, vals)
    return out, input_ids[0]


def check_against_library(model, lens, text: str, layer: int, k: int) -> None:
    """La lecture en une passe doit rendre exactement celle de ``JacobianLens.apply``."""
    import torch

    ours, _ = read_topk(model, {"jlens": lens, "logit": None}, text, layer, k)
    for label, use_jacobian in (("jlens", True), ("logit", False)):
        logits, _, _ = lens.apply(model, text, layers=[layer], use_jacobian=use_jacobian)
        vals, _ = torch.topk(logits[layer], k, dim=-1)
        gap = float((vals - ours[label][1].cpu()).abs().max())
        if gap != 0.0:
            raise RuntimeError(f"lecture {label} différente de jlens.apply : écart {gap}")
    print("[contrôle] lecture identique à jlens.apply, avec et sans jacobien", flush=True)


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--model")
    parser.add_argument("--precision", choices=("bf16", "nf4"), default="bf16")
    parser.add_argument("--layer", type=int, help="défaut : la moitié du nombre de couches")
    parser.add_argument("--lens", action="append", default=[], metavar="NOM=FICHIER",
                        help="la première doit s'appeler jlens ; répétable")
    parser.add_argument("--k", type=int, default=50)
    parser.add_argument("--seeds", type=int, nargs="+", default=list(CONTROL_SEEDS))
    parser.add_argument("--doses", type=float, nargs="*", default=list(DOSES))
    parser.add_argument("--dose-seeds", type=int, nargs="+", default=list(DOSE_SEEDS))
    parser.add_argument("--out-dir", type=Path)
    parser.add_argument("--out-name", help="nom du fichier de sortie, sans extension")
    parser.add_argument("--write-traces", action="store_true",
                        help="écrit aussi les traces top-k J-Lens (entraînée et graine 42)")
    parser.add_argument("--remap-tied-control", type=Path, nargs=2, metavar=("SOURCE", "CIBLE"),
                        help="corrige un contrôle publié à matrices partagées, sans modèle")
    args = parser.parse_args(argv)
    if args.remap_tied_control is None:
        if not (args.model and args.out_dir and args.out_name and args.lens):
            parser.error("--model, --lens, --out-dir et --out-name sont requis")
        if len(args.seeds) < 4:
            parser.error("au moins quatre graines de contrôle")
    return args


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if args.remap_tied_control is not None:
        source, target = args.remap_tied_control
        meta = remap_tied_control(source, target)
        print(f"[out] {target.name} : {meta['head']}")
        return 0

    import jlens
    import torch
    from extract_jlens_traces import load_published_lens_file
    from extract_sae_traces import PROMPT_SETS
    from transformers import AutoTokenizer

    if torch.cuda.device_count() != 1:
        sys.exit("ERREUR : une seule carte doit être visible (CUDA_VISIBLE_DEVICES)")
    started = time.time()
    hf = load_model(args.model, args.precision)
    tokenizer = AutoTokenizer.from_pretrained(args.model)
    model = jlens.from_hf(hf, tokenizer)
    layer = model.n_layers // 2 if args.layer is None else args.layer
    tied = bool(hf.lm_head_was_tied)
    embedding = hf.get_input_embeddings().weight
    original = embedding.detach().clone()
    vocab = embedding.shape[0]
    print(f"[modèle] {args.model} {args.precision} couche {layer}/{model.n_layers} "
          f"matrices partagées={tied} vram={torch.cuda.memory_allocated() / 2**30:.1f} Gio "
          f"carte={torch.cuda.get_device_name(0)}", flush=True)

    lenses: dict = {}
    provenance: dict = {}
    for spec in args.lens:
        label, _, path = spec.partition("=")
        lens, digest = load_published_lens_file(path, args.model)
        lens.jacobians = {layer: lens.jacobians[layer].to(embedding.device).float()}
        lens.source_layers = [layer]
        lenses[label] = lens
        provenance[label] = {"file": Path(path).name, "sha256": digest, "n_prompts": lens.n_prompts}
    lenses["logit"] = None
    prompts = {name: [*texts, *REPLICATION_SETS[name]] for name, texts in PROMPT_SETS.items()}
    n_published = {name: len(texts) for name, texts in PROMPT_SETS.items()}
    first = next(iter(prompts.values()))[0]
    check_against_library(model, lenses["jlens"], first, layer, args.k)

    arrays: dict[str, np.ndarray] = {}
    traces: dict[str, dict[str, np.ndarray]] = {}
    reference: dict[tuple[str, str], torch.Tensor] = {}
    plan = [("trained", None, 0.0), *variant_plan(tuple(args.seeds), tuple(args.doses), tuple(args.dose_seeds))]
    for variant, seed, dose in plan:
        perm = None
        with torch.no_grad():
            if seed is None:
                embedding.copy_(original)
            else:
                perm = permutation(vocab, seed, dose).to(embedding.device)
                embedding.copy_(original[perm])
        for concept, texts in prompts.items():
            parts: dict[str, list] = {label: [] for label in lenses}
            parts_tied: dict[str, list] = {label: [] for label in lenses}
            owners = []
            for index, text in enumerate(texts):
                reading, input_ids = read_topk(model, lenses, text, layer, args.k)
                for label, (ids, vals) in reading.items():
                    parts[label].append(segment_matrix(ids, vals, vocab))
                    if perm is not None and dose >= 1.0:
                        renamed = inverse_permutation(perm)[ids]
                        parts_tied[label].append(segment_matrix(renamed, vals, vocab))
                owners += [index] * len(parts["logit"][-1])
                if variant == "trained":
                    arrays[f"tokens__{concept}__{index}"] = input_ids.cpu().numpy().astype(np.int32)
                if args.write_traces and index < n_published[concept] and variant in ("trained", "control_s42"):
                    ids, vals = reading["jlens"]
                    bucket = traces.setdefault(variant, {})
                    bucket[f"{concept}__{index}__topk_ids"] = ids.cpu().numpy().astype(np.int32)
                    bucket[f"{concept}__{index}__topk_vals"] = vals.cpu().numpy().astype(np.float16)
                    bucket[f"{concept}__{index}__tokens"] = np.array(
                        tokenizer.convert_ids_to_tokens(input_ids.tolist()), dtype=str)
            arrays[f"owner__{concept}"] = np.array(owners, dtype=np.int16)
            for label in lenses:
                vectors = torch.cat(parts[label])
                if variant == "trained":
                    reference[label, concept] = vectors
                else:
                    arrays[f"shift__{label}__{variant}__{concept}"] = shift(reference[label, concept], vectors)
                if dose == 0.0 or dose >= 1.0:
                    arrays[f"dyads__{label}__{variant}__{concept}"] = dyads(vectors)
                if parts_tied[label]:
                    arrays[f"shift_tied__{label}__{variant}__{concept}"] = shift(
                        reference[label, concept], torch.cat(parts_tied[label]))
        print(f"[variante] {variant} {time.time() - started:.0f} s", flush=True)

    meta = {
        "model": args.model, "precision": args.precision, "layer": layer,
        "n_layers": model.n_layers, "d_model": model.d_model, "vocab": vocab, "k": args.k,
        "seg_len": SEG_LEN, "tied_in_checkpoint": tied,
        "head": "tête d'origine conservée, seule la matrice d'entrée est permutée",
        "instruments": list(lenses), "lenses": provenance,
        "concepts": list(prompts), "n_published_prompts": n_published,
        "n_prompts": {name: len(texts) for name, texts in prompts.items()},
        "seeds": args.seeds, "doses": args.doses, "dose_seeds": args.dose_seeds,
        "date": _dt.datetime.now(_dt.timezone.utc).isoformat(timespec="seconds"),
    }
    arrays["__meta__"] = np.array(json.dumps(meta, ensure_ascii=False))
    args.out_dir.mkdir(parents=True, exist_ok=True)
    out = args.out_dir / f"{args.out_name}.npz"
    np.savez_compressed(out, **arrays)
    print(f"[out] {out.name} ({out.stat().st_size / 2**20:.2f} Mio)")
    for variant, bucket in traces.items():
        suffix = "trained" if variant == "trained" else "control"
        bucket["__meta__"] = np.array(json.dumps({
            "model": args.model, "precision": args.precision, "layer": layer, "k": args.k,
            "d_model": model.d_model, "variant": suffix, "seed": 42, "lens": "jacobian",
            "d_sae": vocab, "d_sae_semantics": "taille du vocabulaire (identifiants de tokens)",
            "lens_file": provenance["jlens"]["file"], "lens_sha256": provenance["jlens"]["sha256"],
            "lens_fit_n": provenance["jlens"]["n_prompts"], "head": meta["head"],
            "prompt_sets": n_published, "date": meta["date"],
        }, ensure_ascii=False))
        path = args.out_dir / f"{args.out_name}_{suffix}.npz"
        np.savez_compressed(path, **bucket)
        print(f"[out] {path.name} ({path.stat().st_size / 2**20:.2f} Mio)")
    print(f"[fin] {time.time() - started:.0f} s, pic {torch.cuda.max_memory_allocated() / 2**30:.1f} Gio")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
