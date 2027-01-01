#!/usr/bin/env python3
"""Banc des sondes (#35181) — M2 sur les **cas cachés** (amendement n° 2).

Ce script ne calcule **aucune métrique nouvelle** : il appelle les organes
natifs de la série, comme le banc canonique
(``scripts/analyse_sondes_panneau.py``), et n'implémente que ce que le
protocole gelé impose :

- la **revérification de l'empreinte** du fichier de cas cachés, **avant**
  toute lecture de son contenu ;
- la **reprise du panneau scellé** de 64 features tel quel, sans aucune
  reselection sur les textes cachés ;
- l'**agrégation pondérée par jeton** et l'exclusion de la position 0 ;
- le **critère conjonctif** : rho au-dessus du maximum de la nulle de
  permutation **et** au moins 32 signes non nuls concordants sur 64.

Organes appelés (aucun calcul dupliqué) :

- ``ict.sae_traces.load_traces``            — rechargement d'une trace ;
- ``ict.sae_traces.mean_activation_by_set`` — activation moyenne par jeu ;
- ``ict.reread_metrics.signed_contrast``    — contraste signé entre deux jeux ;
- ``ict.reread_metrics.permutation_null_spearman`` — la nulle qui donne le seuil.

Protocole, seuils et clause « ce qui réfute » :
``docs/ict/sondes-pre-enregistrement.md`` (amendement n° 2 du 31/12/2026).

Rejeu (CPU, quelques secondes) :

.. code-block:: bash

   python scripts/analyse_sondes_panneau_caches.py \\
     --prompts runs/i2_cas_caches.json \\
     --base-traces traces/ict51_caches_qwen3-17b-base_layer14of28_trained.npz \\
     --twin-traces traces/ict51_caches_qwen3-17b_layer14of28_trained.npz \\
     --sealed-panel runs/sondes_m2_panneau.json \\
     --out runs/sondes_m2_panneau_caches.json
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
SERIES_DIR = SCRIPT_DIR.parent
if str(SERIES_DIR) not in sys.path:
    sys.path.insert(0, str(SERIES_DIR))

from ict.reread_metrics import permutation_null_spearman, signed_contrast  # noqa: E402
from ict.sae_traces import load_traces, mean_activation_by_set  # noqa: E402

#: Empreinte SHA-256 du fichier de cas cachés, gelee par l'amendement n° 2.
#: Elle est relue **avant** la lecture du JSON : une empreinte qui diverge
#: arrete le banc, elle ne se signale pas dans la sortie.
EXPECTED_SHA256 = "56bb9aac2b76ee99cfd72d8ea290f4fe12d434492e43549b7b3b165813adb625"

#: Nombre de jetons total des 40 textes caches, mesure d'avant (le sanity
#: de l'extraction le repete jeton pour jeton).
EXPECTED_TOKEN_TOTAL = 6321

#: Positions retirees : le premier jeton de chaque texte (amendement n° 2).
PREMIER_JETON_SKIP = 1

#: Le panneau scelle : 64 features, reprises telles quelles du rapport canonique.
PANEL_SIZE = 64

#: Le seuil d'accord de signe : au moins 32 features sur 64 (critere primaire).
SIGN_AGREEMENT_FLOOR = 32

#: Graine et taille de la nulle de permutation (amendement n° 2).
NULL_SEED = 0
NULL_PERMUTATIONS = 1000

#: Les paires mesurees : la primaire scellee, puis les deux descriptives.
PAIRES = (
    ("code_python", "prose_fr", "primaire"),
    ("dialogue", "narrative_en", "descriptive_secondaire"),
    ("code_python", "math", "descriptive_secondaire"),
)

#: Les cles de jeu, dans l'ordre du fichier de cas caches.
CLES_ATTENDUES = ("code_python", "math", "prose_fr", "dialogue", "narrative_en")

#: Textes par jeu dans le fichier de cas caches.
TEXTES_PAR_JEU = 8

#: Ce que la trace doit declarer pour etre lisible ici (couche 14/28,
#: top-k 50, variante entrainnee).
META_ATTENDUE = {"layer": 14, "n_layers": 28, "k": 50, "variant": "trained"}


def _verifier_empreinte(chemin: Path) -> str:
    """Relit l'empreinte du fichier de cas caches avant de le lire.

    L'ordre est la regle : une empreinte divergente arrete le banc **avant**
    que le contenu n'ait ete lu, donc avant qu'une mesure ait pu etre prise
    sur des textes qui ne sont pas ceux du protocole.
    """
    empreinte = hashlib.sha256(chemin.read_bytes()).hexdigest()
    if empreinte != EXPECTED_SHA256:
        raise SystemExit(
            f"empreinte du fichier de cas caches divergente : {empreinte} "
            f"(attendue {EXPECTED_SHA256}) -- banc arrete avant lecture."
        )
    return empreinte


def _controler_traces(base: dict, jumeau: dict, prompts: dict) -> None:
    """Controle les metadonnees et la parite jeton pour jeton des deux traces."""
    for libelle, trace in (("base", base), ("jumeau", jumeau)):
        meta = trace["meta"]
        for cle, attendu in META_ATTENDUE.items():
            if meta.get(cle) != attendu:
                raise SystemExit(
                    f"metadonnees de la trace {libelle} hors protocole : "
                    f"{cle}={meta.get(cle)!r} (attendu {attendu!r})."
                )
        comptes = meta.get("prompt_sets", {})
        attendus = {jeu: TEXTES_PAR_JEU for jeu in prompts}
        if comptes != attendus:
            raise SystemExit(
                f"nombre de prompts par jeu different pour la trace {libelle} : "
                f"{comptes} (attendu {attendus})."
            )
    for cle in sorted(base["prompts"]):
        if cle not in jumeau["prompts"]:
            raise SystemExit(f"la trace jumeau n'a pas le prompt {cle}.")
        jetons_base = base["prompts"][cle]["tokens"]
        jetons_jumeau = jumeau["prompts"][cle]["tokens"]
        if not np.array_equal(jetons_base, jetons_jumeau):
            raise SystemExit(f"jetons differents entre les deux modeles pour {cle}.")
    if len(base["prompts"]) != len(prompts) * TEXTES_PAR_JEU:
        raise SystemExit(
            f"nombre de prompts inattendu : {len(base['prompts'])} "
            f"(attendu {len(prompts) * TEXTES_PAR_JEU})."
        )


def main(argv: list[str] | None = None) -> int:
    """Execute le banc sur les cas caches et ecrit le rapport JSON."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--prompts", required=True,
                        help="fichier JSON des cas caches (5 jeux de 8 textes)")
    parser.add_argument("--base-traces", required=True,
                        help="trace sparse du modele de base")
    parser.add_argument("--twin-traces", required=True,
                        help="trace sparse du modele jumeau")
    parser.add_argument("--sealed-panel", required=True,
                        help="rapport canonique portant le panneau scelle de 64")
    parser.add_argument("--out", required=True, help="rapport JSON a ecrire")
    args = parser.parse_args(argv)

    chemin_prompts = Path(args.prompts)
    empreinte = _verifier_empreinte(chemin_prompts)
    prompts = json.loads(chemin_prompts.read_text(encoding="utf-8"))
    if tuple(prompts) != CLES_ATTENDUES:
        raise SystemExit(f"cles de jeu inattendues : {tuple(prompts)}")
    for jeu, textes in prompts.items():
        if len(textes) != TEXTES_PAR_JEU:
            raise SystemExit(f"le jeu {jeu} porte {len(textes)} textes "
                             f"(attendu {TEXTES_PAR_JEU}).")

    scelle = json.loads(Path(args.sealed_panel).read_text(encoding="utf-8"))
    panneau = np.asarray(scelle["panel_features"], dtype=np.int64)
    if panneau.size != PANEL_SIZE or len(set(panneau.tolist())) != PANEL_SIZE:
        raise SystemExit(f"panneau scelle invalide : {panneau.size} valeurs.")

    base = load_traces(args.base_traces)
    jumeau = load_traces(args.twin_traces)
    _controler_traces(base, jumeau, prompts)

    jetons_total = sum(len(entree["tokens"]) for entree in base["prompts"].values())
    if jetons_total != EXPECTED_TOKEN_TOTAL:
        raise SystemExit(
            f"nombre de jetons different de la remise mesuree : {jetons_total} "
            f"(attendu {EXPECTED_TOKEN_TOTAL})."
        )

    moyennes_base = mean_activation_by_set(base, skip=PREMIER_JETON_SKIP)
    moyennes_jumeau = mean_activation_by_set(jumeau, skip=PREMIER_JETON_SKIP)

    rapport = {
        "protocole": "#35181 amendement n° 2 ; suivi M2 post-hoc sur cas caches",
        "empreinte_entree": empreinte,
        "entree_octets": chemin_prompts.stat().st_size,
        "jeux_prompts": {jeu: len(textes) for jeu, textes in prompts.items()},
        "jetons_total_avant_skip": jetons_total,
        "positions_exclues": PREMIER_JETON_SKIP,
        "agregation": "ponderee par jeton (mean_activation_by_set natif)",
        "panneau": "panel_features du rapport canonique ; aucune reselection",
        "taille_panneau": int(panneau.size),
        "modele_base": base["meta"].get("model"),
        "modele_jumeau": jumeau["meta"].get("model"),
        "sae_repo": base["meta"].get("sae_repo"),
        "couche": base["meta"].get("layer"),
        "permutations_nulle": NULL_PERMUTATIONS,
        "graine_nulle": NULL_SEED,
        "critere_primaire": (
            "rho observe > maximum de la nulle ET au moins "
            f"{SIGN_AGREEMENT_FLOOR} signes non nuls concordants sur {PANEL_SIZE}"
        ),
        "paires": {},
    }

    for jeu_a, jeu_b, role in PAIRES:
        for libelle, moyennes in (("base", moyennes_base), ("jumeau", moyennes_jumeau)):
            for jeu in (jeu_a, jeu_b):
                if jeu not in moyennes:
                    raise SystemExit(f"jeu {jeu} absent des moyennes {libelle}.")
        contraste_base = signed_contrast(moyennes_base[jeu_a], moyennes_base[jeu_b])[panneau]
        contraste_jumeau = signed_contrast(moyennes_jumeau[jeu_a], moyennes_jumeau[jeu_b])[panneau]
        nulle = permutation_null_spearman(
            contraste_base, contraste_jumeau, n_perm=NULL_PERMUTATIONS, seed=NULL_SEED
        )
        signes_base = np.sign(contraste_base)
        signes_jumeau = np.sign(contraste_jumeau)
        non_nuls = (signes_base != 0) & (signes_jumeau != 0)
        memes_signes = int(np.count_nonzero(non_nuls & (signes_base == signes_jumeau)))
        comparables = int(np.count_nonzero(non_nuls))
        passe = bool(
            nulle["observed"] > nulle["null_max"]
            and memes_signes >= SIGN_AGREEMENT_FLOOR
        )
        rapport["paires"][f"{jeu_a}_vs_{jeu_b}"] = {
            "role": role,
            "rho_observe": float(nulle["observed"]),
            "rho_max_nulle": float(nulle["null_max"]),
            "p_valeur": float(nulle["p_value"]),
            "depasse_max_nulle": bool(nulle["exceeds_null_max"]),
            "signes_non_nuls_concordants": memes_signes,
            "signes_non_nuls_comparables": comparables,
            "signes_nuls_ou_absents": int(PANEL_SIZE - comparables),
            "denominateur_panneau": PANEL_SIZE,
            "critere_primaire_satisfait": passe if role == "primaire" else None,
            "contraste_base": contraste_base.tolist(),
            "contraste_jumeau": contraste_jumeau.tolist(),
        }

    sortie = Path(args.out)
    sortie.write_text(json.dumps(rapport, ensure_ascii=False, indent=2), encoding="utf-8")
    for nom, paire in rapport["paires"].items():
        print(f"{nom} [{paire['role']}] : rho={paire['rho_observe']:.4f} "
              f"> nulle max {paire['rho_max_nulle']:.4f} "
              f"(p={paire['p_valeur']:.4f}), "
              f"signes concordants {paire['signes_non_nuls_concordants']}"
              f"/{paire['signes_non_nuls_comparables']} comparables "
              f"sur {paire['denominateur_panneau']}, "
              f"critere primaire : {paire['critere_primaire_satisfait']}")
    print(f"[out] {sortie}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
