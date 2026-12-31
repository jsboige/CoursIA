"""Validation des traces J-Lens Track P (persona, 4B) — ICT-24, #5681.

Le script **valide le livrable** (les ``.npz`` Track P) et calcule le **témoin
de différence** entre deux variantes (``trained`` / ``control``). Il s'appuie
sur l'organe natif :func:`ict.jlens_trackP_traces.load_traces`, qui porte déjà
la garde anti-mélange (trace SAE refusée, fixture Track S refusée) et la
validation du contrat de trace v1 (:mod:`ict.trace_contract`). Aucune
sémantique de lecture n'est réimplémentée ici : le script **consomme** l'organe.

Ce que le script vérifie, par trace :

* le chargement passe par l'organe (donc : ni trace SAE, ni fixture Track S) ;
* les personas présents sont exactement ceux annoncés par ``meta["persona_sets"]`` ;
* chaque persona a le même nombre de prompts, indexés ``0..n-1`` ;
* la forme des panneaux est ``(T, k)`` pour les ids et les vals, ``(T,)`` pour
  les tokens, avec ``k == meta["k"]`` ;
* les ids de token sont dans le vocabulaire (``0 <= id < meta["d_sae"]``) ;
* les vals sont décroissantes par rang (le top-k est ordonné) ;
* **l'espace lu est le vocabulaire** : ``meta["d_sae"]`` est la taille du
  vocabulaire et le readout est un top-k de logits de token — la géométrie
  mesurée par ces traces est une géométrie *dans l'espace des tokens*.

Le **témoin de différence** (deux traces fournies) quantifie l'écart entre les
deux variantes : Jaccard moyen des ensembles de top-k ids par position,
cosinus moyen des vals alignées par rang, taux d'accord du top-1.

Usage :

    python scripts/validate_trackP_traces.py traces/ict_trackP_jlens_layer16_trained.npz \\
        traces/ict_trackP_jlens_layer16_control.npz

Code de sortie : ``0`` si toutes les traces passent, ``1`` sinon.
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from ict import jlens_trackP_traces as jtp  # noqa: E402

__all__ = [
    "verifier_trace",
    "temoin_difference",
    "TRACES_TRACK_P",
    "main",
]

# Les deux traces Track P committées (Qwen3.5-4B base, couche 16, k=50).
TRACES_TRACK_P = (
    "traces/ict_trackP_jlens_layer16_trained.npz",
    "traces/ict_trackP_jlens_layer16_control.npz",
)


def _controle(nom: str, ok: bool, detail: str) -> dict:
    return {"nom": nom, "ok": bool(ok), "detail": detail}


def verifier_trace(chemin: str | Path) -> dict:
    """Valide une trace Track P contre le contrat de schéma.

    Retourne un dict ``{"chemin", "ok", "controles", "erreur"}``. ``ok`` est
    vrai si **tous** les contrôles passent ; ``erreur`` porte le message
    levé par l'organe quand le chargement est refusé.
    """
    chemin = Path(chemin)
    controles: list[dict] = []
    erreur = None

    try:
        charge = jtp.load_traces(chemin)
    except (ValueError, KeyError, OSError) as exc:
        return {
            "chemin": str(chemin),
            "ok": False,
            "controles": [_controle("chargement_organe", False, f"{type(exc).__name__}: {exc}")],
            "erreur": f"{type(exc).__name__}: {exc}",
        }

    meta = charge["meta"]
    prompts = charge["prompts"]
    controles.append(_controle("chargement_organe", True, f"{len(prompts)} panneaux charges"))

    personas_attendus = list(meta.get("persona_sets", []))
    personas_vus = sorted({nom for nom, _ in prompts})
    controles.append(_controle(
        "personas_conformes",
        personas_attendus and personas_vus == sorted(personas_attendus),
        f"attendus={sorted(personas_attendus)} vus={personas_vus}",
    ))

    indices_par_persona = {
        nom: sorted(idx for (autre, idx) in prompts if autre == nom)
        for nom in personas_vus
    }
    tailles = {nom: len(idx) for nom, idx in indices_par_persona.items()}
    controles.append(_controle(
        "prompts_par_persona",
        len(set(tailles.values())) == 1 and all(
            idx == list(range(len(idx))) for idx in indices_par_persona.values()
        ),
        f"prompts par persona={tailles}",
    ))

    k = int(meta.get("k", 0))
    d_sae = int(meta.get("d_sae", 0))
    forme_ok = True
    ids_hors_vocab = 0
    vals_non_ordonnes = 0
    positions_total = 0
    for (nom, idx), panneau in prompts.items():
        ids = np.asarray(panneau["ids"])
        vals = np.asarray(panneau["vals"])
        tokens = np.asarray(panneau["tokens"])
        if ids.ndim != 2 or ids.shape[1] != k:
            forme_ok = False
        if vals.shape != ids.shape or tokens.shape != (ids.shape[0],):
            forme_ok = False
        positions_total += int(ids.shape[0]) if ids.ndim == 2 else 0
        if ids.size:
            ids_hors_vocab += int(((ids < 0) | (ids >= d_sae)).sum())
        if vals.ndim == 2 and vals.shape[1] > 1 and vals.size:
            vals_non_ordonnes += int((np.diff(vals, axis=1) > 0).sum())
    controles.append(_controle("forme_panneaux", forme_ok, f"{positions_total} positions, k={k}"))
    controles.append(_controle(
        "ids_dans_vocabulaire",
        ids_hors_vocab == 0,
        f"{ids_hors_vocab} identifiants hors [0, {d_sae})",
    ))
    controles.append(_controle(
        "vals_decroissantes",
        vals_non_ordonnes == 0,
        f"{vals_non_ordonnes} paires de rangs non decroissants",
    ))

    readout = str(meta.get("readout", ""))
    semantique = str(meta.get("d_sae_semantics", ""))
    controles.append(_controle(
        "espace_lu_vocabulaire",
        "vocab" in semantique.lower() or "token" in readout.lower(),
        f"d_sae={d_sae} (vocabulaire), readout={readout[:80]}",
    ))
    controles.append(_controle(
        "identite_lecture",
        "layer" in meta and "lens_fit_n" in meta,
        f"layer={meta.get('layer')} lens_fit_n={meta.get('lens_fit_n')} "
        f"lens={meta.get('lens_repo')}",
    ))

    return {
        "chemin": str(chemin),
        "ok": all(c["ok"] for c in controles),
        "controles": controles,
        "erreur": None,
        "meta": {k: v for k, v in meta.items() if isinstance(v, (str, int, float, bool))},
        "n_panneaux": len(prompts),
        "n_positions": positions_total,
    }


def temoin_difference(trace_a: str | Path, trace_b: str | Path) -> dict:
    """Quantifie l'écart entre deux traces Track P (même schéma).

    Les panneaux sont alignés par ``(persona, index)`` et tronqués à la
    longueur commune ; les positions sont comparées par rang.

    Retourne ``{"jaccard_moyen", "cosinus_moyen", "accord_top1", "positions"}``.
    """
    a = jtp.load_traces(Path(trace_a))["prompts"]
    b = jtp.load_traces(Path(trace_b))["prompts"]
    cles = sorted(set(a) & set(b))
    if not cles:
        return {"jaccard_moyen": 0.0, "cosinus_moyen": 0.0, "accord_top1": 0.0, "positions": 0}

    jaccards: list[float] = []
    cosinus: list[float] = []
    accords: list[float] = []
    for cle in cles:
        ids_a = np.asarray(a[cle]["ids"])
        ids_b = np.asarray(b[cle]["ids"])
        vals_a = np.asarray(a[cle]["vals"], dtype=np.float64)
        vals_b = np.asarray(b[cle]["vals"], dtype=np.float64)
        n = min(ids_a.shape[0], ids_b.shape[0])
        if n == 0:
            continue
        for t in range(n):
            set_a = set(ids_a[t].tolist())
            set_b = set(ids_b[t].tolist())
            union = set_a | set_b
            jaccards.append(len(set_a & set_b) / len(union) if union else 1.0)
            accords.append(1.0 if ids_a[t][0] == ids_b[t][0] else 0.0)
            va, vb = vals_a[t], vals_b[t]
            denom = float(np.linalg.norm(va) * np.linalg.norm(vb))
            cosinus.append(float(va @ vb / denom) if denom > 0 else 0.0)

    return {
        "jaccard_moyen": float(np.mean(jaccards)) if jaccards else 0.0,
        "cosinus_moyen": float(np.mean(cosinus)) if cosinus else 0.0,
        "accord_top1": float(np.mean(accords)) if accords else 0.0,
        "positions": len(jaccards),
    }


def _rapport(trace: dict) -> str:
    lignes = [f"trace : {trace['chemin']}"]
    for c in trace["controles"]:
        lignes.append(f"  [{'OK ' if c['ok'] else 'NON'}] {c['nom']} : {c['detail']}")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        print(__doc__.strip())
        print("\nAucune trace fournie : rien a valider.")
        return 1

    codes = 0
    for chemin in args:
        trace = verifier_trace(chemin)
        print(_rapport(trace))
        if not trace["ok"]:
            codes = 1
    if len(args) == 2:
        print("\ntemoin de difference :")
        print(json.dumps(temoin_difference(args[0], args[1]), indent=2, ensure_ascii=False))
    return codes


if __name__ == "__main__":
    raise SystemExit(main())
