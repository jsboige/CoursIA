#!/usr/bin/env python3
"""Banc des sondes (#35181) — M2 **post-hoc** sur cas cachés, panneau sans
premier jeton.

Ce script ne touche à **aucune mesure scellée** et à **aucun seuil** : il
applique, aux **cas cachés**, le panneau **re-sélectionné sans la position
initiale** que le §3 du banc canonique a déjà calculé sur la seule batterie
canonique (``posthoc.sans_premier_jeton.panel_sans_premier_jeton``).

Deux questions, deux mesures :

- **caches / caches** : sur les mêmes textes cachés, la base et le jumeau
  lisent-ils le même contraste ? (la question de robustesse du panneau) ;
- **canonique / caches** : le contraste appris sur la batterie canonique se
  retrouve-t-il chez le jumeau, sur des textes choisis par une autre lane ?
  (la question de #35181 : ce que la lentille a appris sur des textes se
  retrouve sur le jumeau, sur d'autres textes.)

La seconde mesure **croise deux batteries** : le profil vient de la base sur
les textes canoniques, le jumeau est lu sur les textes cachés. Elle est donc
la plus exigeante des deux, et c'est elle qui porte la question de l'issue.

Organes appelés (aucun calcul dupliqué) :

- ``ict.sae_traces.load_traces``            — rechargement d'une trace ;
- ``ict.sae_traces.mean_activation_by_set`` — activation moyenne par jeu ;
- ``ict.reread_metrics.signed_contrast``    — contraste signé entre deux jeux ;
- ``ict.reread_metrics.permutation_null_spearman`` — la nulle qui donne le seuil ;
- ``analyse_sondes_panneau_caches._verifier_empreinte`` — la revérification de
  l'empreinte des cas cachés, **avant** toute lecture de leur contenu.

Rejeu (CPU, quelques secondes) :

.. code-block:: bash

   python scripts/analyse_sondes_panneau_caches_posthoc.py \\
     --prompts runs/i2_cas_caches.json \\
     --base-traces-canoniques traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz \\
     --twin-traces-canoniques traces/ict21_sae_qwen3-17b_layer14of28_trained.npz \\
     --base-traces-caches traces/ict51_caches_qwen3-17b-base_layer14of28_trained.npz \\
     --twin-traces-caches traces/ict51_caches_qwen3-17b_layer14of28_trained.npz \\
     --rapport-canonique runs/sondes_m2_panneau.json \\
     --out runs/sondes_m2_panneau_caches_posthoc.json
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
SERIES_DIR = SCRIPT_DIR.parent
if str(SERIES_DIR) not in sys.path:
    sys.path.insert(0, str(SERIES_DIR))

from analyse_sondes_panneau_caches import _verifier_empreinte  # noqa: E402
from ict.reread_metrics import permutation_null_spearman, signed_contrast  # noqa: E402
from ict.sae_traces import load_traces, mean_activation_by_set  # noqa: E402

#: Positions retirees : le premier jeton de chaque texte (meme convention que
#: le banc gele et que la selection du panneau post-hoc du §3).
PREMIER_JETON_SKIP = 1

#: Taille du panneau post-hoc.
PANEL_SIZE = 64

#: Graine et taille de la nulle de permutation (memes reglages que le banc gele).
NULL_SEED = 0
NULL_PERMUTATIONS = 1000

#: Les paires mesurees : la primaire scellee, puis les deux descriptives.
PAIRES = (
    ("code_python", "prose_fr", "primaire"),
    ("dialogue", "narrative_en", "descriptive_secondaire"),
    ("code_python", "math", "descriptive_secondaire"),
)


def _contraste(moyennes: dict, jeu_a: str, jeu_b: str, panneau: np.ndarray) -> np.ndarray:
    """Contraste signe des deux jeux, restreint au panneau."""
    for jeu in (jeu_a, jeu_b):
        if jeu not in moyennes:
            raise SystemExit(f"jeu {jeu} absent des moyennes.")
    return signed_contrast(moyennes[jeu_a], moyennes[jeu_b])[panneau]


def _mesurer(contraste_a: np.ndarray, contraste_b: np.ndarray) -> dict:
    """Rho observe, nulle de permutation et accord de signe."""
    nulle = permutation_null_spearman(
        contraste_a, contraste_b, n_perm=NULL_PERMUTATIONS, seed=NULL_SEED
    )
    signes_a = np.sign(contraste_a)
    signes_b = np.sign(contraste_b)
    non_nuls = (signes_a != 0) & (signes_b != 0)
    memes = int(np.count_nonzero(non_nuls & (signes_a == signes_b)))
    comparables = int(np.count_nonzero(non_nuls))
    return {
        "rho_observe": float(nulle["observed"]),
        "rho_max_nulle": float(nulle["null_max"]),
        "p_valeur": float(nulle["p_value"]),
        "depasse_max_nulle": bool(nulle["exceeds_null_max"]),
        "signes_non_nuls_concordants": memes,
        "signes_non_nuls_comparables": comparables,
        "signes_nuls_ou_absents": int(contraste_a.size - comparables),
        "denominateur_panneau": int(contraste_a.size),
        "contraste_a": contraste_a.tolist(),
        "contraste_b": contraste_b.tolist(),
    }


def main(argv: list[str] | None = None) -> int:
    """Execute le banc post-hoc et ecrit le rapport JSON."""
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--prompts", required=True,
                        help="fichier JSON des cas caches (5 jeux de 8 textes)")
    parser.add_argument("--base-traces-canoniques", required=True)
    parser.add_argument("--twin-traces-canoniques", required=True)
    parser.add_argument("--base-traces-caches", required=True)
    parser.add_argument("--twin-traces-caches", required=True)
    parser.add_argument("--rapport-canonique", required=True,
                        help="rapport canonique portant le panneau SANS premier jeton")
    parser.add_argument("--out", required=True, help="rapport JSON a ecrire")
    args = parser.parse_args(argv)

    chemin_prompts = Path(args.prompts)
    # L'empreinte est relue AVANT la lecture du contenu : c'est le meme code
    # que le banc gele, execute dans le meme ordre.
    empreinte = _verifier_empreinte(chemin_prompts)
    prompts = json.loads(chemin_prompts.read_text(encoding="utf-8"))

    canonique = json.loads(Path(args.rapport_canonique).read_text(encoding="utf-8"))
    panneau = np.asarray(
        canonique["posthoc"]["sans_premier_jeton"]["panel_sans_premier_jeton"],
        dtype=np.int64,
    )
    if panneau.size != PANEL_SIZE or len(set(panneau.tolist())) != PANEL_SIZE:
        raise SystemExit(f"panneau post-hoc invalide : {panneau.size} valeurs.")

    base_canon = load_traces(args.base_traces_canoniques)
    twin_canon = load_traces(args.twin_traces_canoniques)
    base_caches = load_traces(args.base_traces_caches)
    twin_caches = load_traces(args.twin_traces_caches)

    moy = {
        "base_canonique": mean_activation_by_set(base_canon, skip=PREMIER_JETON_SKIP),
        "jumeau_canonique": mean_activation_by_set(twin_canon, skip=PREMIER_JETON_SKIP),
        "base_caches": mean_activation_by_set(base_caches, skip=PREMIER_JETON_SKIP),
        "jumeau_caches": mean_activation_by_set(twin_caches, skip=PREMIER_JETON_SKIP),
    }

    rapport = {
        "protocole": "#35181 amendement n° 2 ; analyse POSTERIEURE sur cas cachés",
        "statut": (
            "Analyse postérieure : elle ne modifie aucune mesure scellée et "
            "aucun seuil. Elle applique aux cas cachés le panneau re-sélectionné "
            "SANS la position initiale (posthoc.sans_premier_jeton du rapport "
            "canonique), choisi sur la seule batterie canonique."
        ),
        "empreinte_entree": empreinte,
        "jeux_prompts": {jeu: len(textes) for jeu, textes in prompts.items()},
        "positions_exclues": PREMIER_JETON_SKIP,
        "agregation": "ponderee par jeton (mean_activation_by_set natif)",
        "panneau": "panel_sans_premier_jeton du rapport canonique ; aucune reselection",
        "taille_panneau": int(panneau.size),
        "recouvrement_avec_panneau_publie": canonique["posthoc"]["sans_premier_jeton"].get(
            "recouvrement_avec_panel_publie"
        ),
        "modele_base": base_caches["meta"].get("model"),
        "modele_jumeau": twin_caches["meta"].get("model"),
        "sae_repo": base_caches["meta"].get("sae_repo"),
        "couche": base_caches["meta"].get("layer"),
        "permutations_nulle": NULL_PERMUTATIONS,
        "graine_nulle": NULL_SEED,
        "paires": {},
    }

    for jeu_a, jeu_b, role in PAIRES:
        contraste_base_caches = _contraste(moy["base_caches"], jeu_a, jeu_b, panneau)
        contraste_jumeau_caches = _contraste(moy["jumeau_caches"], jeu_a, jeu_b, panneau)
        contraste_base_canon = _contraste(moy["base_canonique"], jeu_a, jeu_b, panneau)
        rapport["paires"][f"{jeu_a}_vs_{jeu_b}"] = {
            "role": role,
            "caches_base_vs_caches_jumeau": _mesurer(
                contraste_base_caches, contraste_jumeau_caches
            ),
            "canonique_base_vs_caches_jumeau": _mesurer(
                contraste_base_canon, contraste_jumeau_caches
            ),
        }

    sortie = Path(args.out)
    sortie.write_text(json.dumps(rapport, ensure_ascii=False, indent=2), encoding="utf-8")
    for nom, paire in rapport["paires"].items():
        a = paire["caches_base_vs_caches_jumeau"]
        b = paire["canonique_base_vs_caches_jumeau"]
        print(f"{nom} [{paire['role']}] : "
              f"caches/caches rho={a['rho_observe']:.4f} > nulle {a['rho_max_nulle']:.4f}, "
              f"signes {a['signes_non_nuls_concordants']}/{a['signes_non_nuls_comparables']} | "
              f"canonique/caches rho={b['rho_observe']:.4f} > nulle {b['rho_max_nulle']:.4f}, "
              f"signes {b['signes_non_nuls_concordants']}/{b['signes_non_nuls_comparables']}")
    print(f"[out] {sortie}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
