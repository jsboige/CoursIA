"""Exporte les tables de reference qui manquaient au jumeau C# de ChoixSocial-07.

Issue #28212 (parite C# de ``ChoixSocial-07-Committees-Core``). Trois lanes ont
lache ce grain en mesurant le meme blocage : le carnet Python tire ses entrees
stochastiques et imprime des agregats, mais les tirages eux-memes ne figurent
nulle part dans le depot. Un jumeau C# ne peut donc pas « rejouer les memes
entrees » par assertion, et reimplementer le generateur PCG64 de NumPy est hors
contrat (option (b) de la discussion du 23/11, non retenue).

Ce script execute l'option (a) : il reconstruit, depuis les generateurs
**declares du carnet source**, les trois jeux d'entrees cites, et il le prouve.

Trois jeux exportes, avec leur provenance exacte dans
``MyIA.AI.Notebooks/GameTheory/SocialChoice/ChoixSocial-07-Committees-Core-Python.ipynb`` :

1. cellule 10 : 200 tirages ``numpy.random.default_rng(42)`` --
   ``k = int(rng.integers(2, 6))`` puis ``rng.dirichlet(ones(k))`` ;
2. cellule 12 : 200 tirages ``numpy.random.default_rng(7)``, meme schema
   (generateur distinct ``rng_prop``) ;
3. cellule 19 : les 25 profils d'approbation issus de ``random.seed(0)``
   (``n`` votants dans 4..6, ``m`` candidats dans 4..6, ``k`` dans 2..3,
   ``A_i = {c : random.random() < 0.5}``, instances vides ecartees).

Preuve de fidelite (aucune sortie n'est fabriquee) : chaque jeu est rejoue a
travers les ORGANES du carnet (``F``, ``Phi``, ``E_x``, ``racine_E``, ``regle_AV``,
``regle_PAV``, ``is_core`` -- copies a l'identique des cellules 10, 12 et 19) et
les agregats recalcules sont compares a ceux que les cellules ont IMPRIMES dans
leurs sorties commitees. Un export qui ne reproduit pas ces agregats est faux,
et le script sort en erreur.

Les fonctions mathematiques sont recopiees du carnet : elles sont l'organe de la
serie, et la comparaison aux sorties commitees est precisement ce qui interdit
de les modifier sans que cela se voie.

Usage :
    python scripts/notebook_tools/export_choixsocial07_reference.py           # ecrit le JSON
    python scripts/notebook_tools/export_choixsocial07_reference.py --check   # verifie seulement
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
import sys
from pathlib import Path
from typing import Any

import numpy as np

REPO = Path(__file__).resolve().parents[2]
NOTEBOOK = (
    "MyIA.AI.Notebooks/GameTheory/SocialChoice/"
    "ChoixSocial-07-Committees-Core-Python.ipynb"
)
OUTPUT = (
    REPO
    / "MyIA.AI.Notebooks/GameTheory/SocialChoice/assets"
    / "choixsocial07_reference.json"
)

# Sorties commitees du carnet source, relevees le 2026-12-03 (cellules 10, 12, 19).
COMMITTED = {
    "cell10_max_gap": 3.55e-15,
    "cell12_max_identity_gap": 1.11e-16,
    "cell12_max_root_gap": 5.55e-17,
    "cell12_min_g_step": 7.83e-02,
    "cell19_instances": 25,
    "cell19_rows": {
        0: ("02", "02"),
        4: ("013", "013"),
        5: ("03", "01"),
        6: ("025", "025"),
        7: ("034", "034"),
        8: ("013", "013"),
        9: ("03", "03"),
        10: ("023", "024"),
    },
}

# Valeurs de reference imprimees par les cellules 16 et 19 (donnees CITEES).
CITED_VALUES = {
    "cell16_v_by_committee": {
        "ab": 3.0,
        "ac": 3.0,
        "ad": 3.0,
        "bc": 3.0,
        "bd": 3.0,
        "cd": 2.0,
    },
    "cell16_argmax_tie_winner": "ab",
    "cell16_tie_set": ["ab", "ac", "ad", "bc", "bd"],
    "cell19_two_blocks": {
        "profile": "3x{a,b} + 3x{c,d} (n=6, k=2, q=3)",
        "AV": {"committee": ["a", "b"], "in_core": False},
        "PAV": {"committee": ["a", "c"], "in_core": True},
        "Entropique": {"committee": ["a", "c"], "in_core": True},
    },
}


# --------------------------------------------------------------------------
# Organes du carnet source, recopies a l'identique (cellules 4, 10, 12, 19).
# --------------------------------------------------------------------------


def is_core(A: list[frozenset[str]], k: int, W: object, q: float | None = None):
    n = len(A)
    q = q if q is not None else n / k
    W = frozenset(W)
    cands = sorted(set().union(*A))
    for t in range(1, len(cands) + 1):
        for T in itertools.combinations(cands, t):
            T = frozenset(T)
            members = [i for i in range(n) if len(T & A[i]) >= len(W & A[i]) + 1]
            if members and len(members) >= q * t:
                return False, (members, sorted(T))
    return True, None


def _S_t(x: np.ndarray, t: int) -> float:
    s = np.sort(x)[::-1]
    return float(s[:t].sum())


def f_ell(x: np.ndarray, ell: int) -> float:
    x = np.asarray(x, float)
    if ell == 0:
        return float(x.max())
    return max(_S_t(x, t) / (ell + t) for t in range(1, len(x) + 1))


def _t_star(x: np.ndarray, tol: float = 1e-6) -> int:
    s = np.sort(x)[::-1]
    tot = s.sum()
    for t in range(1, len(x)):
        if s[:t].sum() >= tot - tol:
            return t
    return len(x)


def F(x: np.ndarray) -> float:
    x = np.asarray(x, float)
    if not np.isfinite(x).all():
        return 0.0
    tot = x.sum()
    if tot > 0:
        x = x / tot
    tstar = _t_star(x)
    out = 1.0 - x.max()
    ell = 1
    while True:
        ratios = [_S_t(x, t) / (ell + t) for t in range(1, len(x) + 1)]
        t_arg = int(np.argmax(ratios)) + 1
        out += 1.0 / (ell + 1) - ratios[t_arg - 1]
        if t_arg == tstar:
            return out + sum(1.0 / j for j in range(ell + 2, ell + tstar + 1))
        ell += 1
        if ell > 100_000:
            return out


def Phi(x: np.ndarray) -> np.ndarray:
    tau = f_ell(np.asarray(x, float), 1)
    return np.append(np.minimum(x, tau), tau)


def E_x(x: np.ndarray, tau: float) -> float:
    s = np.sort(np.asarray(x, float))[::-1]
    S = np.append(0.0, np.cumsum(s))
    return float(np.max(S - np.arange(len(S)) * tau))


def racine_E(l: int, x: np.ndarray, n_iter: int = 100) -> tuple[float, float, float]:
    x = np.asarray(x, float)
    g = lambda t: E_x(x, t) - l * t  # noqa: E731
    lo, hi = 0.0, float(x.max())
    for _ in range(n_iter):
        mid = (lo + hi) / 2
        if g(mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2, g(0.0), g(float(x.max()))


def regle_AV(A: list[frozenset[int]], k: int) -> frozenset[int]:
    cands = sorted(set().union(*A))
    scores = {c: sum(c in A[i] for i in range(len(A))) for c in cands}
    return frozenset(sorted(cands, key=lambda c: (-scores[c], c))[:k])


def regle_PAV(A: list[frozenset[int]], k: int) -> frozenset[int]:
    cands = sorted(set().union(*A))
    best, best_s = None, -1.0
    for W in itertools.combinations(cands, k):
        s = 0.0
        for i in range(len(A)):
            t = len(frozenset(W) & A[i])
            s += sum(1.0 / j for j in range(1, t + 1))
        if s > best_s + 1e-12:
            best_s, best = s, frozenset(W)
    if best is None:
        raise ValueError("regle_PAV : aucun comite de taille k parmi les candidats")
    return best


# --------------------------------------------------------------------------
# Les trois jeux d'entrees
# --------------------------------------------------------------------------


def cell10_draws(n: int = 200) -> list[dict[str, Any]]:
    """Cellule 10 : generateur global ``default_rng(42)``."""
    rng = np.random.default_rng(42)
    draws: list[dict[str, Any]] = []
    for _ in range(n):
        k = int(rng.integers(2, 6))
        draws.append({"k": k, "x": [float(v) for v in rng.dirichlet(np.ones(k))]})
    return draws


def cell12_draws(n: int = 200) -> list[dict[str, Any]]:
    """Cellule 12 : generateur distinct ``rng_prop = default_rng(7)``."""
    rng = np.random.default_rng(7)
    draws: list[dict[str, Any]] = []
    for _ in range(n):
        k = int(rng.integers(2, 6))
        draws.append({"k": k, "x": [float(v) for v in rng.dirichlet(np.ones(k))]})
    return draws


def cell19_profiles(n_attempts: int = 30) -> list[dict[str, Any]]:
    """Cellule 19 : ``random.seed(0)``, instances vides ecartees."""
    random.seed(0)
    profiles: list[dict[str, Any]] = []
    for inst in range(n_attempts):
        n = random.randint(4, 6)
        m = random.randint(4, 6)
        k = random.randint(2, 3)
        A = [frozenset(c for c in range(m) if random.random() < 0.5) for _ in range(n)]
        if any(not a for a in A):
            continue
        profiles.append(
            {"inst": inst, "n": n, "m": m, "k": k, "A": [sorted(a) for a in A]}
        )
    return profiles


# --------------------------------------------------------------------------
# Auto-controle contre les sorties commitees
# --------------------------------------------------------------------------


def self_check(
    d10: list[dict[str, Any]],
    d12: list[dict[str, Any]],
    profiles: list[dict[str, Any]],
) -> dict[str, Any]:
    failures: list[str] = []

    gaps = [abs(F(Phi(np.array(r["x"]))) - F(np.array(r["x"])) - max(r["x"])) for r in d10]
    max_gap = max(gaps)
    if abs(max_gap - COMMITTED["cell10_max_gap"]) > 2e-15:
        failures.append(
            f"cellule 10 : ecart max {max_gap:.2e} != sortie commitee "
            f"{COMMITTED['cell10_max_gap']:.2e}"
        )

    ecarts_id, ecarts_rac, pas = [], [], []
    for r in d12:
        x = np.array(r["x"])
        for l in (1, 2, 3):
            fl = f_ell(x, l)
            ecarts_id.append(abs(E_x(x, fl) - l * fl))
            rac, _, _ = racine_E(l, x)
            ecarts_rac.append(abs(rac - fl))
            grille = np.linspace(0.0, float(x.max()), 20)
            vals = [E_x(x, t) - l * t for t in grille]
            pas.append(max(vals[i] - vals[i + 1] for i in range(len(grille) - 1)))
    max_id, max_rac, min_pas = max(ecarts_id), max(ecarts_rac), min(pas)
    if abs(max_id - COMMITTED["cell12_max_identity_gap"]) > 2e-16:
        failures.append(f"cellule 12 : identite {max_id:.2e} != sortie commitee")
    if abs(max_rac - COMMITTED["cell12_max_root_gap"]) > 2e-16:
        failures.append(f"cellule 12 : racine {max_rac:.2e} != sortie commitee")
    if abs(min_pas - COMMITTED["cell12_min_g_step"]) > 1e-3:
        failures.append(f"cellule 12 : pas min {min_pas:.2e} != sortie commitee")

    if len(profiles) != COMMITTED["cell19_instances"]:
        failures.append(
            f"cellule 19 : {len(profiles)} profils != {COMMITTED['cell19_instances']} commites"
        )
    by_inst = {p["inst"]: p for p in profiles}
    for inst, (av_reference, pav_reference) in COMMITTED["cell19_rows"].items():
        p = by_inst.get(inst)
        if p is None:
            failures.append(f"cellule 19 : instance {inst} absente de l'export")
            continue
        A = [frozenset(a) for a in p["A"]]
        av = "".join(map(str, sorted(regle_AV(A, p["k"]))))
        pav = "".join(map(str, sorted(regle_PAV(A, p["k"]))))
        if av != av_reference or pav != pav_reference:
            failures.append(
                f"cellule 19, instance {inst} : AV/PAV {av}/{pav} != "
                f"{av_reference}/{pav_reference} commite"
            )

    if failures:
        raise SystemExit("AUTO-CONTROLE ECHOUE :\n  " + "\n  ".join(failures))

    return {
        "cell10_max_gap": max_gap,
        "cell12_max_identity_gap": max_id,
        "cell12_max_root_gap": max_rac,
        "cell12_min_g_step": min_pas,
        "cell19_instances": len(profiles),
        "cell19_rows_checked": len(COMMITTED["cell19_rows"]),
        "verdict": "reproduit les sorties commitees des cellules 10, 12 et 19",
    }


def build() -> dict[str, Any]:
    d10 = cell10_draws()
    d12 = cell12_draws()
    profiles = cell19_profiles()
    checks = self_check(d10, d12, profiles)
    payload: dict[str, Any] = {
        "purpose": (
            "Entrees de reference pour le jumeau C# de ChoixSocial-07 "
            "(issue #28212, option (a) : export des entrees stochastiques)."
        ),
        "source_notebook": NOTEBOOK,
        "provenance": {
            "cell10": "numpy.random.default_rng(42), 200 tirages "
            "integers(2,6) puis dirichlet(ones(k))",
            "cell12": "numpy.random.default_rng(7) (rng_prop), meme schema, 200 tirages",
            "cell19": "random.seed(0), 30 tentatives, instances avec votant vide ecartees",
            "generated_by": "scripts/notebook_tools/export_choixsocial07_reference.py",
            "generated_on": "2026-12-03",
        },
        "cell10_dirichlet_seed42": d10,
        "cell12_dirichlet_seed7": d12,
        "cell19_profiles_seed0": profiles,
        "cited_reference_values": CITED_VALUES,
        "self_check": checks,
    }
    canonical = json.dumps(payload, ensure_ascii=False, sort_keys=True).encode("utf-8")
    payload["digest_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verifie sans ecrire")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()

    payload = build()
    print(f"tirages cellule 10 : {len(payload['cell10_dirichlet_seed42'])}")
    print(f"tirages cellule 12 : {len(payload['cell12_dirichlet_seed7'])}")
    print(f"profils cellule 19 : {len(payload['cell19_profiles_seed0'])}")
    for key, value in payload["self_check"].items():
        print(f"  auto-controle {key} : {value}")
    print(f"digest sha256 : {payload['digest_sha256']}")

    if args.check:
        return 0
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(
        json.dumps(payload, ensure_ascii=False, indent=1) + "\n", encoding="utf-8"
    )
    print(f"ecrit : {args.output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
