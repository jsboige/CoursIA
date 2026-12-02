"""Cosinus rejeu / campagne des activations de la couche 18 (ICT-25a, bras N).

Ce que ce compteur mesure
-------------------------
Deux campagnes activent la couche 18 du meme modele, bras N, pas 120,
pour 4 graines x 5 prompts (p01..p05) :

  * la **campagne de reference** (24/11), `runs/ict25a_N_s<graine>_step120.npz` ;
  * le **rejeu** du 30/11, `runs/rejeu-2026-11-30/ict25a_N_s<graine>_step120.npz`.

Le corps de la PR #29703 compare les **normes** de ces 20 paires et reserve
la question directionnelle. Ce script la mesure :

  1. **Par paire** (meme graine, meme prompt) : cosinus, angle en degres,
     ratio de norme (rejeu / reference).
  2. **Dispersion inter-graines** (meme prompt, deux graines distinctes),
     separement dans chaque campagne : dit si la graine laisse une signature
     directionnelle.
  3. **Attribution** : pour chaque vecteur du rejeu, quelle reference (toutes
     graines confondues, meme prompt) est la plus proche -- la bonne graine
     n'est-elle pas la plus proche ?
  4. **Ecart entre prompts** (meme graine, deux prompts distincts) : l'echelle
     a laquelle comparer l'ecart rejeu / reference.
  5. **Projection** : <rejeu, ref> / ||ref||^2 : la part de la reference
     portee par le rejeu ; proche de 1 et cosinus < 1 = la difference est
     surtout orthogonale a la reference.
  6. **Composante commune** : moyenne des differences (rejeu - reference)
     sur les paires ; la norme du residu dit si l'ecart est un decalage
     commun a la campagne ou varie d'une paire a l'autre.

Tout est en `float64`. Aucune valeur n'est lue d'un texte : l'artefact JSON
sort de ce script et se recalcule.

Usage
-----
    python ict25a_rejeu_cosinus.py --runs <dossier runs> --output <json>
    python ict25a_rejeu_cosinus.py --runs <dossier runs>            # stdout

Une population incomplete est **nommee** dans la sortie (liste des vecteurs
absents), jamais completee silencieusement : les comparaisons se font sur
l'intersection des prompts et des graines disponibles des deux cotes.
"""
from __future__ import annotations

import argparse
import json
from itertools import combinations
from pathlib import Path
import sys
from typing import Dict, List, Sequence, Tuple

import numpy as np

GRAINES = (0, 1, 7, 42)
PROMPTS = ("p01", "p02", "p03", "p04", "p05")
DOSSIER_REJEU = "rejeu-2026-11-30"


def chemin_npz(runs: Path, campagne: str, graine: int) -> Path:
    """Chemin du `.npz` d'une campagne pour une graine."""
    dossier = runs / DOSSIER_REJEU if campagne == "rejeu" else runs
    return dossier / f"ict25a_N_s{graine}_step120.npz"


def charger_vecteur(chemin: Path, prompt: str) -> np.ndarray:
    """Lit un vecteur d'activation en float64 ; refuse un `.npz` d'une autre couche."""
    with np.load(chemin, allow_pickle=False) as z:
        if str(z["__couche__"]) != "18":
            raise ValueError(f"{chemin}: couche {z['__couche__']!s}, attendu 18")
        return np.asarray(z[prompt], dtype=np.float64)


def cosinus(a: np.ndarray, b: np.ndarray) -> float:
    """Cosinus de l'angle entre deux vecteurs (numpy seul)."""
    return float(np.dot(a, b) / (np.linalg.norm(a) * np.linalg.norm(b)))


def angle_degres(c: float) -> float:
    """Angle en degres d'un cosinus, borne a [-1, 1] par surete numerique."""
    return float(np.degrees(np.arccos(np.clip(c, -1.0, 1.0))))


def synthese(valeurs: Sequence[float]) -> Dict[str, float]:
    """Minimum, mediane, maximum d'une serie, avec son effectif."""
    v = sorted(float(x) for x in valeurs)
    n = len(v)
    if n == 0:
        return {"n": 0, "min": None, "mediane": None, "max": None}
    return {"n": n, "min": v[0], "mediane": v[n // 2] if n % 2 else 0.5 * (v[n // 2 - 1] + v[n // 2]), "max": v[-1]}


def mesurer(runs: Path, graines: Sequence[int] = GRAINES, prompts: Sequence[str] = PROMPTS) -> Dict[str, object]:
    """Mesure toutes les comparaisons sur les vecteurs disponibles des deux campagnes."""
    absents: List[str] = []
    ref: Dict[Tuple[int, str], np.ndarray] = {}
    rej: Dict[Tuple[int, str], np.ndarray] = {}
    batteries = set()
    for graine in graines:
        for campagne, table in (("reference", ref), ("rejeu", rej)):
            chemin = chemin_npz(runs, campagne, graine)
            if not chemin.exists():
                absents.append(f"{campagne} s{graine} (fichier absent)")
                continue
            with np.load(chemin, allow_pickle=False) as z:
                batteries.add(str(z["__batterie__"]))
            for prompt in prompts:
                try:
                    table[(graine, prompt)] = charger_vecteur(chemin, prompt)
                except KeyError:
                    absents.append(f"{campagne} s{graine} {prompt}")

    communs = sorted(set(ref) & set(rej))
    if len(batteries) > 1:
        raise ValueError(f"empreintes de batterie differentes : {sorted(batteries)}")

    paires = []
    for graine, prompt in communs:
        a, b = rej[(graine, prompt)], ref[(graine, prompt)]
        c = cosinus(a, b)
        paires.append(
            {
                "graine": graine,
                "prompt": prompt,
                "cosinus": c,
                "angle_degres": angle_degres(c),
                "norme_rejeu": float(np.linalg.norm(a)),
                "norme_reference": float(np.linalg.norm(b)),
                "ratio_norme": float(np.linalg.norm(a) / np.linalg.norm(b)),
                "projection_sur_ref": float(np.dot(a, b) / np.dot(b, b)),
            }
        )

    def inter(campagne: Dict[Tuple[int, str], np.ndarray], cle: str) -> List[Dict[str, object]]:
        lignes = []
        if cle == "inter_graines":
            groupes: Dict[str, List[int]] = {}
            for g, p in campagne:
                groupes.setdefault(p, []).append(g)
            couples = [(p, g1, g2) for p, gs in sorted(groupes.items()) for g1, g2 in combinations(sorted(gs), 2)]
            for p, g1, g2 in couples:
                c = cosinus(campagne[(g1, p)], campagne[(g2, p)])
                lignes.append({"prompt": p, "a": f"s{g1}", "b": f"s{g2}", "cosinus": c, "angle_degres": angle_degres(c)})
        else:
            groupes = {}
            for g, p in campagne:
                groupes.setdefault(g, []).append(p)
            for g, ps in sorted(groupes.items()):
                for p1, p2 in combinations(sorted(ps), 2):
                    c = cosinus(campagne[(g, p1)], campagne[(g, p2)])
                    lignes.append({"graine": g, "a": p1, "b": p2, "cosinus": c, "angle_degres": angle_degres(c)})
        return lignes

    attribution = []
    for graine, prompt in communs:
        candidats = {g: cosinus(rej[(graine, prompt)], ref[(g, prompt)]) for g, _ in communs if _ == prompt}
        meilleur = max(candidats, key=candidats.get)
        # cles en texte : le JSON ne garde pas les cles entieres, l'artefact doit se relire egal a lui-meme
        attribution.append(
            {
                "graine_rejeu": graine,
                "prompt": prompt,
                "graine_reference_la_plus_proche": meilleur,
                "bonne_graine": meilleur == graine,
                "cosinus": {f"s{g}": c for g, c in sorted(candidats.items())},
            }
        )

    croises = [
        cosinus(rej[(g1, p)], ref[(g2, p)]) for g1, p in communs for g2, _ in communs if _ == p
    ]
    # Difference rejeu - reference : la part portee par un vecteur commun aux paires.
    # Un residu presque aussi grand que la difference = pas de composante commune.
    communs_vec: Dict[str, object] = {}
    if len(communs) >= 2:
        differences = np.stack([rej[k] - ref[k] for k in communs])
        moyenne = differences.mean(axis=0)
        residus = differences - moyenne
        communs_vec = {
            "norme_difference_moyenne_par_paire": float(np.linalg.norm(differences, axis=1).mean()),
            "norme_difference_commune": float(np.linalg.norm(moyenne)),
            "norme_residu_moyenne_par_paire": float(np.linalg.norm(residus, axis=1).mean()),
            "cosinus_difference_avec_commune": synthese(
                cosinus(differences[i], moyenne) for i in range(len(communs)) if np.linalg.norm(differences[i]) > 0
            ),
            "norme_reference_moyenne": float(np.mean([np.linalg.norm(ref[k]) for k in communs])),
        }
    meme = [row["cosinus"] for row in paires]
    bonne = sum(1 for row in attribution if row["bonne_graine"])
    inter_ref = inter(ref, "inter_graines")
    inter_rej = inter(rej, "inter_graines")
    entre_prompts = inter(rej, "entre_prompts")

    return {
        "description": "Cosinus des activations de la couche 18, rejeu 30/11 contre campagne 24/11, bras N, pas 120",
        "couche": 18,
        "bras": "N",
        "dimension": int(ref[communs[0]].shape[0]) if communs else None,
        "batterie": sorted(batteries)[0] if batteries else None,
        "population": {
            "graines_demandees": list(graines),
            "prompts_demandes": list(prompts),
            "paires_mesurees": len(paires),
            "attendues": len(graines) * len(prompts),
            "absents": absents,
            "complete": not absents,
        },
        "paires_meme_graine_meme_prompt": paires,
        "synthese_meme_graine": {
            "cosinus": synthese(meme),
            "angle_degres": synthese(row["angle_degres"] for row in paires),
            "ratio_norme": synthese(row["ratio_norme"] for row in paires),
            "projection_sur_ref": synthese(row["projection_sur_ref"] for row in paires),
            "par_graine": {
                f"s{g}": synthese(row["cosinus"] for row in paires if row["graine"] == g) for g in sorted({r["graine"] for r in paires})
            },
        },
        "dispersion_inter_graines_meme_prompt": {
            "reference": synthese(r["cosinus"] for r in inter_ref),
            "rejeu": synthese(r["cosinus"] for r in inter_rej),
            "paires": [{"campagne": "reference", **r} for r in inter_ref]
            + [{"campagne": "rejeu", **r} for r in inter_rej],
        },
        "attribution_de_graine": {
            "bonne_graine_la_plus_proche": bonne,
            "sur": len(attribution),
            "detail": attribution,
        },
        "composante_commune_de_la_difference": communs_vec,
        "rejeu_contre_graine_differente": synthese(croises),
        "ecart_entre_prompts_meme_graine_rejeu": {"synthese": synthese(r["cosinus"] for r in entre_prompts), "paires": entre_prompts},
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--runs", required=True, type=Path, help="dossier runs/ de la serie ICT-25a")
    parser.add_argument("--output", type=Path, default=None, help="JSON de sortie (defaut : stdout)")
    args = parser.parse_args(argv)
    rapport = mesurer(args.runs)
    texte = json.dumps(rapport, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.output is None:
        sys.stdout.write(texte)
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(texte, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
