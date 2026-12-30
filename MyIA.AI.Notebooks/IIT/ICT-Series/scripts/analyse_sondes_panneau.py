#!/usr/bin/env python3
"""Banc des sondes (#35181) — M2 : le panneau de 64 features, base vs jumeau.

Ce script ne calcule **aucune métrique nouvelle** : il appelle les organes
natifs de la série et n'implémente que le **témoin lexical**, qui n'a pas
d'organe dans le dépôt.

Organes appelés (aucun calcul dupliqué) :

- ``ict.sae_traces.load_traces``        — rechargement d'une trace ;
- ``ict.sae_traces.differential_features`` — sélection du panneau (variance
  **inter-jeux** de l'activation moyenne), **sur la base** ;
- ``ict.sae_traces.mean_activation_by_set`` — activation moyenne par jeu ;
- ``ict.reread_metrics.signed_contrast`` — contraste signé entre deux jeux ;
- ``ict.reread_metrics.permutation_null_spearman`` — la nulle qui donne le
  seuil (1000 permutations, graine scellée 0 : la graine par défaut de l'organe).

Ce qui est calculé ici, et pourquoi : le **témoin lexical** du §5 de la fiche
« le contraste lexical des deux jeux (sac de mots) : ce que les mots seuls
disent du classement ». Il n'existe pas d'organe lexical dans le dépôt ; la
construction est donc déclarée ici, et elle est **mot par mot** celle du
témoin : des **comptages de mots**, jamais des magnitudes d'activation.

Protocole, seuils et clause « ce qui réfute » : ``docs/ict/sondes-pre-enregistrement.md``
(scellé avant la mesure ; amendement n° 1 du 30/12/2026).
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
SERIES_DIR = SCRIPT_DIR.parent
if str(SERIES_DIR) not in sys.path:
    sys.path.insert(0, str(SERIES_DIR))

from ict.reread_metrics import permutation_null_spearman, signed_contrast  # noqa: E402
from ict.sae_traces import (  # noqa: E402
    differential_features,
    load_traces,
    mean_activation_by_set,
)

#: Le panneau : 64 features, selection sur la base (fiche, §4.2).
PANEL_SIZE = 64

#: La paire scellee (§4.2) : le contraste signe entre deux jeux nommes.
SEALED_PAIR = ("code_python", "prose_fr")

#: Paires supplementaires, calculees **en plus** du scelle, jamais a la place.
SUPPLEMENTARY_PAIRS = (
    ("dialogue", "narrative_en"),
    ("code_python", "math"),
)

#: Le seuil d'accord de signe (§4.2) : au moins 32 features sur 64.
SIGN_AGREEMENT_FLOOR = 32

#: Graine de la nulle de permutation : la graine par defaut de l'organe
#: (``permutation_null_spearman``), fixee a 0 et publiee dans l'amendement.
NULL_SEED = 0

#: Nombre de permutations de la nulle (fiche, §4.2).
NULL_PERMUTATIONS = 1000

#: Marqueurs d'espace de la tokenisation BPE : un mot, pas un fragment.
_BPE_MARKERS = ("Ġ", "Ċ")


def _word(token: str) -> str:
    """Surface d'un mot : sans les marqueurs d'espace BPE, en minuscules."""
    for marker in _BPE_MARKERS:
        token = token.replace(marker, "")
    return token.strip().lower()


def word_rates(traces: dict) -> dict[str, Counter]:
    """Compte des mots par jeu de prompts (sac de mots), normalise par jeu.

    Les jetons sont lus dans la trace elle-meme : ce sont les **mots** que le
    modele a vus, sans aucune magnitude d'activation.
    """
    counts: dict[str, Counter] = {}
    sizes: dict[str, int] = {}
    for (set_name, _idx), entry in traces["prompts"].items():
        words = [_word(str(t)) for t in entry["tokens"]]
        counts.setdefault(set_name, Counter()).update(words)
        sizes[set_name] = sizes.get(set_name, 0) + len(words)
    return {
        set_name: Counter({w: c / max(sizes[set_name], 1) for w, c in counter.items()})
        for set_name, counter in counts.items()
    }


def lexical_profile(traces: dict, panel: np.ndarray, set_a: str, set_b: str) -> np.ndarray:
    """Profil lexical du panneau : ce que les **mots seuls** disent.

    Pour chaque feature du panneau, on prend les positions (dans les traces de
    la base) où la feature est parmi les top-k, et on y moyenne l'ecart de
    frequence du mot entre les deux jeux. Un profil nul partout signifie que
    les mots ne distinguent rien : c'est un resultat, pas une panne.

    L'association feature <-> mot vient de la trace ; la **valeur** est un
    ecart de frequence de mots, jamais une magnitude d'activation : le
    temoin ne voit que les mots.
    """
    rates = word_rates(traces)
    rate_a, rate_b = rates[set_a], rates[set_b]
    panel_ids = set(int(f) for f in panel)

    buckets: dict[int, list[float]] = {int(f): [] for f in panel}
    for (set_name, _idx), entry in traces["prompts"].items():
        if set_name not in (set_a, set_b):
            continue
        ids = entry["ids"]
        tokens = entry["tokens"]
        for position in range(ids.shape[0]):
            row = ids[position]
            token = _word(str(tokens[position]))
            delta = rate_a.get(token, 0.0) - rate_b.get(token, 0.0)
            for feature in row:
                feature = int(feature)
                if feature in panel_ids:
                    buckets[feature].append(delta)
    return np.array(
        [float(np.mean(buckets[int(f)])) if buckets[int(f)] else 0.0 for f in panel],
        dtype=np.float64,
    )


def spearman(a: np.ndarray, b: np.ndarray) -> float:
    """Rang de Spearman (implementation de rang, gestion des ex aequo)."""
    a = np.asarray(a, dtype=np.float64).ravel()
    b = np.asarray(b, dtype=np.float64).ravel()
    if a.size != b.size or a.size < 2:
        return float("nan")

    def _ranks(values: np.ndarray) -> np.ndarray:
        order = np.argsort(values, kind="mergesort")
        ranks = np.empty(values.size, dtype=np.float64)
        ranks[order] = np.arange(1, values.size + 1, dtype=np.float64)
        # Les ex aequo recoivent le rang moyen de leur groupe.
        sorted_values = values[order]
        start = 0
        while start < values.size:
            stop = start + 1
            while stop < values.size and sorted_values[stop] == sorted_values[start]:
                stop += 1
            if stop - start > 1:
                ranks[order[start:stop]] = (start + 1 + stop) / 2.0
            start = stop
        return ranks

    ra, rb = _ranks(a), _ranks(b)
    ra -= ra.mean()
    rb -= rb.mean()
    denom = float(np.sqrt((ra ** 2).sum() * (rb ** 2).sum()))
    if denom == 0.0:
        return float("nan")
    return float((ra * rb).sum() / denom)


def analyse_pair(base_traces: dict, twin_traces: dict, panel: np.ndarray,
                 set_a: str, set_b: str) -> dict:
    """Contraste signe, rho, nulle de permutation et accord de signe."""
    base_means = mean_activation_by_set(base_traces)
    twin_means = mean_activation_by_set(twin_traces)
    for label, means in (("base", base_means), ("jumeau", twin_means)):
        for set_name in (set_a, set_b):
            if set_name not in means:
                raise SystemExit(
                    f"jeu de prompts absent : {set_name} ({label}). "
                    f"Jeux disponibles : {sorted(means)}")

    contrast_base = signed_contrast(base_means[set_a], base_means[set_b])[panel]
    contrast_twin = signed_contrast(twin_means[set_a], twin_means[set_b])[panel]

    null = permutation_null_spearman(
        contrast_base, contrast_twin,
        n_perm=NULL_PERMUTATIONS, seed=NULL_SEED,
    )

    signs_base = np.sign(contrast_base)
    signs_twin = np.sign(contrast_twin)
    keep = (signs_base != 0) & (signs_twin != 0)
    n_same_sign = int(np.count_nonzero(signs_base[keep] == signs_twin[keep]))
    n_comparable = int(np.count_nonzero(keep))

    lexical = lexical_profile(base_traces, panel, set_a, set_b)
    rho_lexical_base = spearman(lexical, contrast_base)
    rho_lexical_twin = spearman(lexical, contrast_twin)

    return {
        "paire": [set_a, set_b],
        "rho_observe": null["observed"],
        "rho_nulle_max": null["null_max"],
        "rho_nulle_moyenne": null["null_mean"],
        "rho_nulle_p95": null["null_p95"],
        "p_value": null["p_value"],
        "exceeds_null_max": bool(null["exceeds_null_max"]),
        "n_permutations": null["n_perm"],
        "graine_nulle": NULL_SEED,
        "n_panel": int(panel.size),
        "accord_de_signe": n_same_sign,
        "accord_de_signe_denominateur": n_comparable,
        "accord_de_signe_atteint": bool(n_same_sign >= SIGN_AGREEMENT_FLOOR),
        "plancher_accord_de_signe": SIGN_AGREEMENT_FLOOR,
        "temoin_lexical": {
            "rho_lexical_vers_base": rho_lexical_base,
            "rho_lexical_vers_jumeau": rho_lexical_twin,
            "rho_activation_base": null["observed"],
            "note": (
                "Le temoin lexical ne voit que des comptes de mots. "
                "A4 se declenche si le profil lexical classe le panneau au "
                "moins aussi bien que le profil d'activation "
                "(rho_lexical >= rho_activation)."
            ),
        },
        "contraste_base": contrast_base.tolist(),
        "contraste_jumeau": contrast_twin.tolist(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Banc des sondes #35181 — M2 (panneau base vs jumeau)")
    parser.add_argument("--base-traces", required=True,
                        help="traces sparse du modele de base (.npz)")
    parser.add_argument("--twin-traces", required=True,
                        help="traces sparse du jumeau conversationnel (.npz)")
    parser.add_argument("--out", required=True,
                        help="rapport JSON du panneau (runs/sondes_m2_panneau.json)")
    parser.add_argument("--panel-size", type=int, default=PANEL_SIZE,
                        help="taille du panneau (64 par defaut, fiche §4.2)")
    args = parser.parse_args(argv)

    base_traces = load_traces(args.base_traces)
    twin_traces = load_traces(args.twin_traces)

    panel = differential_features(base_traces, k=args.panel_size)
    panel = np.asarray(panel, dtype=np.int64)

    pairs = [SEALED_PAIR, *SUPPLEMENTARY_PAIRS]
    results = {
        "issue": 35181,
        "protocole": "docs/ict/sondes-pre-enregistrement.md (scelle) + amendement n° 1 du 30/12/2026",
        "base_traces": str(Path(args.base_traces).as_posix()),
        "twin_traces": str(Path(args.twin_traces).as_posix()),
        "base_model": base_traces["meta"].get("model"),
        "twin_model": twin_traces["meta"].get("model"),
        "sae_repo": base_traces["meta"].get("sae_repo"),
        "layer": base_traces["meta"].get("layer"),
        "n_layers": base_traces["meta"].get("n_layers"),
        "panel_size": int(panel.size),
        "panel_features": panel.tolist(),
        "panel_selection": (
            "variance inter-jeux de l'activation moyenne, calculee sur la "
            "BASE (ict.sae_traces.differential_features)"
        ),
        "paire_scellee": list(SEALED_PAIR),
        "paires": {},
    }

    for set_a, set_b in pairs:
        try:
            results["paires"][f"{set_a}_vs_{set_b}"] = analyse_pair(
                base_traces, twin_traces, panel, set_a, set_b)
        except SystemExit as exc:
            results["paires"][f"{set_a}_vs_{set_b}"] = {"erreur": str(exc)}

    sealed = results["paires"].get(f"{SEALED_PAIR[0]}_vs_{SEALED_PAIR[1]}", {})
    if "erreur" not in sealed:
        c2_rho = bool(sealed.get("exceeds_null_max"))
        c2_signs = bool(sealed.get("accord_de_signe_atteint"))
        results["c2"] = {
            "rho_au_dessus_de_la_nulle": c2_rho,
            "accord_de_signe_au_dessus_du_plancher": c2_signs,
            "c2_franchi": bool(c2_rho and c2_signs),
        }
        lexical = sealed.get("temoin_lexical", {})
        rho_lex = lexical.get("rho_lexical_vers_base")
        rho_act = lexical.get("rho_activation_base")
        if rho_lex is not None and rho_act is not None:
            results["a4"] = {
                "rho_lexical": rho_lex,
                "rho_activation": rho_act,
                "a4_declenche": bool(rho_lex >= rho_act),
                "note": (
                    "A4 : si le contraste lexical (les mots seuls) classe le "
                    "panneau au moins aussi bien que l'activation, le banc ne "
                    "discrimine pas. La fiche scellee dit 'rho eleve' sans "
                    "chiffre ; l'operationnalisation retenue est publiee ici."
                ),
            }

    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(results, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"[out] {out}")
    if "c2" in results:
        print(f"[C2] rho > nulle : {results['c2']['rho_au_dessus_de_la_nulle']} ; "
              f"signes : {results['c2']['accord_de_signe_au_dessus_du_plancher']} ; "
              f"c2 franchi : {results['c2']['c2_franchi']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
