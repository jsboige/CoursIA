"""frontier_v2 -- etiquetage et test de la frontiere de l'inference pure (v2).

Instrument du protocole v2 ``docs/research/sudoku-frontiere-inference-v2-protocole.md``
(issue #27214, volet 3 de l'Epic #26242). Il applique le repli que le
protocole scelle du 25/11 prevoit lui-meme (section 6.1) : l'echelle des
quinze niveaux n'est pas dans le depot, l'etude est donc menee sur une
**echelle operationnelle**, mesuree par l'effort de recherche, et le resultat
se publie sous son propre nom.

Deux sous-commandes :

- ``label`` -- etiquette chaque grille des six corpus (effort mesure, empreinte
  SHA-256, bande, strate) et ecrit le manifeste
  ``MyIA.AI.Notebooks/Sudoku/Puzzles/effort_labels.csv``. Le manifeste est
  committe **avant** toute execution de l'etude (protocole v2, section 3) ;
- ``study`` -- lit le manifeste committe, profile chaque grille avec
  l'instrument du protocole v1 (``path_profile``), applique la regle de
  decision (protocole v1, section 7) et publie le rapport.

Ce module n'implemente aucune regle d'inference et ne resout rien par
lui-meme : il appelle ``inference_trace.InferenceSolver`` a travers
``path_profile``, et n'utilise l'oracle ``dlx_certificates`` que par
``verify_trace``, comme le protocole v1 l'exige (section 7.6).

Usage :

    python frontier_v2.py label --write
    python frontier_v2.py study --markdown rapport.md --json rapport.json
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import random
import sys
from pathlib import Path
from statistics import median
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

_SCRIPTS = Path(__file__).resolve().parent
_SUDOKU = _SCRIPTS.parent
for _p in (str(_SUDOKU), str(_SCRIPTS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

_RACINE = next(
    (p for p in _SUDOKU.parents
     if (p / "scripts" / "sudoku" / "core" / "corpus.py").exists()),
    None,
)
if _RACINE is None:
    raise RuntimeError("racine du depot introuvable : scripts/sudoku/core/corpus.py")
sys.path.insert(0, str(_RACINE / "scripts" / "sudoku" / "core"))

from path_profile import profile_grid  # noqa: E402

# `numpy` et l'organe `corpus` (scripts/sudoku/core/corpus.py) ne sont
# importes que dans `effort()` : les helpers purs de ce module -- et donc
# sa suite de tests -- restent sur la stdlib seule, comme la jambe CI de la
# serie.
CORPUS = (
    "Sudoku_gen_facile.txt",
    "Sudoku_gen_moyen.txt",
    "Sudoku_gen_difficile.txt",
    "Sudoku_Easy51.txt",
    "Sudoku_hardest.txt",
    "Sudoku_top95.txt",
)
PUZZLES = _SUDOKU / "Puzzles"
MANIFESTE = PUZZLES / "effort_labels.csv"

SEUIL_REFERENCE = 13
SEUILS_SENSIBILITE = (10, 13, 20, 50, 100)
GRAINE = 20261125
PERMUTATIONS_MAX = 100_000
ASSIGNATIONS_EXHAUSTIVES_MAX = 500_000
PORTE_FAISABILITE = 20
SEUIL_P = 0.05
EFFET_MIN_RANGS = 2
EFFET_MIN_CASES = 2
EFFET_MIN_PAS = 2


# ---------------------------------------------------------------------------
# Corpus et etiquetage
# ---------------------------------------------------------------------------


def charger_corpus() -> List[Tuple[str, int, str]]:
    """Retourne les grilles des six corpus : (nom du corpus, index, grille).

    Les lignes vides et les lignes de commentaire sont ecartees (protocole
    v1, section 7.5). Aucune autre exclusion n'est appliquee ici : les
    doublons, les grilles sans solution unique et les traces refusees sont
    comptes par l'etude, jamais filtres.
    """
    grille: List[Tuple[str, int, str]] = []
    for nom in CORPUS:
        chemin = PUZZLES / nom
        for index, brute in enumerate(chemin.read_text(encoding="utf-8").splitlines()):
            ligne = brute.strip()
            if not ligne or ligne.startswith("#"):
                continue
            grille.append((nom, index, ligne))
    return grille


def empreinte(grille: str) -> str:
    """SHA-256 de la chaine de 81 caracteres, telle qu'elle est lue."""
    return hashlib.sha256(grille.encode("utf-8")).hexdigest()


def effort(grille: str) -> int:
    """Effort de recherche mesure : decisions de retour arriere (instrument
    ``corpus.search_effort``). -1 signale une grille sans solution."""
    import numpy as np  # noqa: PLC0415
    import corpus as corpus_organ  # noqa: PLC0415  -- scripts/sudoku/core/corpus.py

    tableau = np.array(
        [int(car) if car in "123456789" else 0 for car in grille], dtype=int
    )
    return int(corpus_organ.search_effort(tableau))


def bande_certifiee(valeur: int) -> str:
    """Bande du corpus certifie : ``facile`` = 0, ``moyen`` = 1..9, ``difficile``
    au-dela (mesure de la difficulte, ``generate_certified_corpus.py``)."""
    if valeur < 0:
        return "sans_solution"
    if valeur == 0:
        return "facile"
    if valeur <= 9:
        return "moyen"
    return "difficile"


def strate(valeur: int, seuil: int = SEUIL_REFERENCE) -> str:
    """Strate du protocole v2 : definie par l'echelle, jamais par ``R``."""
    if valeur < 0:
        return "hors_echelle"
    if valeur >= seuil:
        return "haut"
    if valeur >= 6:
        return "milieu"
    return "bas"


def cmd_label(args: argparse.Namespace) -> int:
    """Ecrit le manifeste des grilles etiquetees."""
    lignes: List[Dict[str, object]] = []
    doublons = 0
    vues: Dict[str, str] = {}
    for nom, index, grille in charger_corpus():
        sha = empreinte(grille)
        if sha in vues:
            doublons += 1
            continue
        vues[sha] = nom
        valeur = effort(grille)
        lignes.append({
            "corpus": nom,
            "index": index,
            "sha256": sha,
            "effort": valeur,
            "bande": bande_certifiee(valeur),
            "strate": strate(valeur),
        })
        print(f"{nom} #{index} effort={valeur} strate={strate(valeur)}", flush=True)
    if args.write:
        with MANIFESTE.open("w", encoding="utf-8", newline="") as flux:
            redacteur = csv.DictWriter(
                flux,
                fieldnames=["corpus", "index", "sha256", "effort", "bande", "strate"],
            )
            redacteur.writeheader()
            redacteur.writerows(lignes)
        print(f"manifeste ecrit : {MANIFESTE.name} ({len(lignes)} lignes, "
              f"{doublons} doublon(s) ecarte(s))")
    else:
        print(f"{len(lignes)} grille(s) etiquetee(s), {doublons} doublon(s) ; "
              f"ecriture desactivee (--write)")
    return 0


# ---------------------------------------------------------------------------
# Statistiques -- test de permutation, U de Mann-Whitney, binomial exact
# ---------------------------------------------------------------------------


def rangs_moyens(valeurs: Sequence[float]) -> List[float]:
    """Rangs moyens (1..n) ; les ex aequo recoivent le rang moyen."""
    ordre = sorted(range(len(valeurs)), key=lambda i: valeurs[i])
    rangs: List[float] = [0.0] * len(valeurs)
    i = 0
    while i < len(ordre):
        j = i
        while j + 1 < len(ordre) and valeurs[ordre[j + 1]] == valeurs[ordre[i]]:
            j += 1
        rang_moyen = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            rangs[ordre[k]] = rang_moyen
        i = j + 1
    return rangs


def u_mann_whitney(groupe: Sequence[float], reference: Sequence[float]) -> float:
    """U de Mann-Whitney : nombre de paires (x du groupe, y de la reference)
    telles que x > y (une egalite compte pour un demi)."""
    if not groupe or not reference:
        return float("nan")
    rangs = rangs_moyens(list(groupe) + list(reference))
    n = len(groupe)
    return sum(rangs[:n]) - n * (n + 1) / 2.0


def _combinaisons(items: Sequence[int], k: int) -> Iterable[Tuple[int, ...]]:
    """Combinaisons de ``k`` elements parmi ``items`` (ordre conserve)."""
    if k == 0:
        yield ()
        return
    for i in range(len(items) - k + 1):
        for suite in _combinaisons(items[i + 1:], k - 1):
            yield (items[i],) + suite


def p_permutation(
    groupe: Sequence[float],
    reference: Sequence[float],
    *,
    sens: str = "plus_grand",
    graine: int = GRAINE,
) -> Tuple[Optional[float], Optional[float], int]:
    """Test de permutation unilateral sur ``U``.

    Renvoie ``(p, u_observe, n_permutations)``. Enumeration exhaustive quand
    le nombre d'assignations est <= 500 000, sinon 100 000 tirages avec la
    graine fixee (protocole v1, section 7.1). ``sens = "plus_petit"`` teste
    l'autre queue.
    """
    if not groupe or not reference:
        return None, None, 0
    observe = u_mann_whitney(groupe, reference)
    combine = list(groupe) + list(reference)
    n = len(combine)
    n_groupe = len(groupe)
    assignations = math.comb(n, n_groupe)
    compte = 0
    if assignations <= ASSIGNATIONS_EXHAUSTIVES_MAX:
        for combinaison in _combinaisons(list(range(n)), n_groupe):
            retenus = set(combinaison)
            u = u_mann_whitney(
                [combine[i] for i in combinaison],
                [combine[i] for i in range(n) if i not in retenus],
            )
            if (sens == "plus_grand" and u >= observe) or (
                sens == "plus_petit" and u <= observe
            ):
                compte += 1
        return compte / assignations, observe, assignations
    generateur = random.Random(graine)
    for _ in range(PERMUTATIONS_MAX):
        melange = combine[:]
        generateur.shuffle(melange)
        u = u_mann_whitney(melange[:n_groupe], melange[n_groupe:])
        if (sens == "plus_grand" and u >= observe) or (
            sens == "plus_petit" and u <= observe
        ):
            compte += 1
    return (compte + 1) / (PERMUTATIONS_MAX + 1), observe, PERMUTATIONS_MAX


def p_binomiale(k: int, n: int, p: float = 0.5) -> Optional[float]:
    """Test binomial exact unilateral : P(X >= k) pour X ~ Bin(n, p)."""
    if n == 0:
        return None
    return sum(
        math.comb(n, i) * (p ** i) * ((1 - p) ** (n - i)) for i in range(k, n + 1)
    )


def holm(p_valeurs: Dict[str, Optional[float]]) -> Dict[str, Optional[float]]:
    """Correction de Holm sur des p-values unilaterales."""
    retenues = sorted(
        ((nom, p) for nom, p in p_valeurs.items() if p is not None),
        key=lambda couple: couple[1],
    )
    m = len(retenues)
    ajustes: Dict[str, Optional[float]] = {nom: None for nom in p_valeurs}
    maxi = 0.0
    for rang, (nom, p) in enumerate(retenues):
        maxi = max(maxi, min(1.0, (m - rang) * p))
        ajustes[nom] = maxi
    return ajustes


def mediane(valeurs: Sequence[float]) -> Optional[float]:
    """Mediane, ou ``None`` pour une liste vide."""
    return median(valeurs) if valeurs else None


# ---------------------------------------------------------------------------
# Etude
# ---------------------------------------------------------------------------


def _valeurs(profils: Sequence[Dict[str, object]], champ: str) -> List[float]:
    """Valeurs definies d'un champ, dans l'ordre des profils."""
    return [
        float(profil[champ])
        for profil in profils
        if profil.get(champ) is not None
    ]


def _strates(
    observations: Sequence[Dict[str, object]], seuil: int
) -> Dict[str, List[Dict[str, object]]]:
    """Repartit les observations en trois strates, par l'echelle."""
    groupes: Dict[str, List[Dict[str, object]]] = {"haut": [], "milieu": [], "bas": []}
    for observation in observations:
        groupes[strate(int(observation["effort"]), seuil)].append(observation)
    return groupes


def _test_primaire(
    haut: Sequence[Dict[str, object]], bas: Sequence[Dict[str, object]]
) -> Dict[str, object]:
    """Test primaire H-W1 : ``rank_last`` de la strate haute contre la basse."""
    valeurs_haut = _valeurs(haut, "rank_last")
    valeurs_bas = _valeurs(bas, "rank_last")
    mediane_haut = mediane(valeurs_haut)
    mediane_bas = mediane(valeurs_bas)
    p, u, n_perm = p_permutation(valeurs_haut, valeurs_bas, sens="plus_grand")
    ecart = (
        mediane_haut - mediane_bas
        if mediane_haut is not None and mediane_bas is not None
        else None
    )
    verdict = "NON CONCLUANTE"
    if p is not None and ecart is not None:
        if p < SEUIL_P and ecart >= EFFET_MIN_RANGS:
            verdict = "SOUTENUE"
        elif p < SEUIL_P and ecart <= 0:
            verdict = "REFUTEE"
    return {
        "n_haut": len(valeurs_haut),
        "n_bas": len(valeurs_bas),
        "mediane_haut": mediane_haut,
        "mediane_bas": mediane_bas,
        "ecart_medianes": ecart,
        "u": u,
        "p": p,
        "n_permutations": n_perm,
        "verdict": verdict,
    }


def cmd_study(args: argparse.Namespace) -> int:
    """Execute l'etude sur le manifeste committe et publie le rapport."""
    if not MANIFESTE.is_file():
        print(f"manifeste absent : {MANIFESTE} (lancer d'abord `label --write`)")
        return 2
    index = {(nom, i): grille for nom, i, grille in charger_corpus()}
    with MANIFESTE.open(encoding="utf-8", newline="") as flux:
        lignes = list(csv.DictReader(flux))

    observations: List[Dict[str, object]] = []
    compte_refuses = 0
    compte_absentes = 0
    for ligne in lignes:
        cle = (ligne["corpus"], int(ligne["index"]))
        grille = index.get(cle)
        if grille is None:
            compte_absentes += 1
            continue
        if empreinte(grille) != ligne["sha256"]:
            raise RuntimeError(f"empreinte divergente pour {cle}")
        try:
            profil = profile_grid(grille)
        except Exception:  # grille sans solution unique ou trace refusee
            compte_refuses += 1
            continue
        observation = dict(profil.to_dict())
        observation["corpus"] = ligne["corpus"]
        observation["effort"] = int(ligne["effort"])
        observation["sha256"] = ligne["sha256"]
        observations.append(observation)

    groupes = _strates(observations, SEUIL_REFERENCE)
    haut, bas = groupes["haut"], groupes["bas"]
    primaire = _test_primaire(haut, bas)

    # Secondaires : meme schema, correction de Holm sur les trois predictions.
    p_w2, _, _ = p_permutation(
        _valeurs(haut, "support_last"), _valeurs(bas, "support_last"), sens="plus_grand"
    )
    p_collapse, _, _ = p_permutation(
        _valeurs(haut, "collapse"), _valeurs(bas, "collapse"), sens="plus_petit"
    )
    positions = _valeurs(haut, "pos_r_max")
    n_positions = len(positions)
    k_positions = sum(1 for valeur in positions if valeur >= 0.5)
    p_pos = p_binomiale(k_positions, n_positions)
    p_secondaires = {"H-W2": p_w2, "H-collapse": p_collapse, "H-pos": p_pos}
    ajustes = holm(p_secondaires)

    # Exploratoire : tangle, sans correction, etiquette explicite.
    p_tangle, _, _ = p_permutation(
        _valeurs(haut, "tangle_last"), _valeurs(bas, "tangle_last"), sens="plus_grand"
    )

    n_resolues_haut = sum(1 for observation in haut if observation.get("solved"))
    n_geste_haut = sum(
        1 for observation in haut if observation.get("rank_last") is not None
    )
    faisable = n_geste_haut >= PORTE_FAISABILITE

    # Sensibilite : le verdict primaire recalcule pour une famille de seuils.
    sensibilite = []
    for seuil in SEUILS_SENSIBILITE:
        groupes_seuil = _strates(observations, seuil)
        test = _test_primaire(groupes_seuil["haut"], groupes_seuil["bas"])
        sensibilite.append({
            "seuil": seuil,
            "n_haut": test["n_haut"],
            "n_bas": test["n_bas"],
            "ecart_medianes": test["ecart_medianes"],
            "p": test["p"],
            "verdict": test["verdict"],
            "faisable": sum(
                1
                for observation in groupes_seuil["haut"]
                if observation.get("rank_last") is not None
            ) >= PORTE_FAISABILITE,
        })

    rapport = {
        "echelle": "effort de recherche mesure (decisions de retour arriere)",
        "seuil_reference": SEUIL_REFERENCE,
        "porte_faisabilite": PORTE_FAISABILITE,
        "grilles_etiquettees": len(lignes),
        "grilles_profilees": len(observations),
        "grilles_refusees": compte_refuses,
        "grilles_absentes": compte_absentes,
        "strates": {
            nom: {
                "n": len(profils),
                "resolues": sum(1 for p in profils if p.get("solved")),
                "avec_geste_final": sum(
                    1 for p in profils if p.get("rank_last") is not None
                ),
                "mediane_rank_last": mediane(_valeurs(profils, "rank_last")),
                "mediane_support_last": mediane(_valeurs(profils, "support_last")),
                "mediane_collapse": mediane(_valeurs(profils, "collapse")),
                "mediane_pos_r_max": mediane(_valeurs(profils, "pos_r_max")),
                "mediane_tangle_last": mediane(_valeurs(profils, "tangle_last")),
            }
            for nom, profils in groupes.items()
        },
        "primaire": primaire,
        "secondaires": {
            "p_brut": p_secondaires,
            "p_ajuste_holm": ajustes,
            "H-W2": {
                "mediane_haut": mediane(_valeurs(haut, "support_last")),
                "mediane_bas": mediane(_valeurs(bas, "support_last")),
            },
            "H-collapse": {
                "mediane_haut": mediane(_valeurs(haut, "collapse")),
                "mediane_bas": mediane(_valeurs(bas, "collapse")),
            },
            "H-pos": {"k": k_positions, "n": n_positions},
        },
        "exploratoire_tangle": {
            "p": p_tangle,
            "mediane_haut": mediane(_valeurs(haut, "tangle_last")),
            "mediane_bas": mediane(_valeurs(bas, "tangle_last")),
        },
        "faisabilite": {
            "grilles_resolues_de_haut": n_resolues_haut,
            "grilles_avec_geste_final_de_haut": n_geste_haut,
            "faisable": faisable,
        },
        "sensibilite": sensibilite,
        "arrets_residuels_de_haut": [
            {
                "corpus": observation["corpus"],
                "sha256": observation["sha256"],
                "effort": observation["effort"],
                "cases_vides": observation.get("empty_stall"),
                "candidats": observation.get("cands_stall"),
                "pas": observation.get("steps_stall"),
            }
            for observation in haut
            if not observation.get("solved")
        ],
    }

    rapport["conclusion"] = _conclusion(rapport)
    if args.json:
        Path(args.json).write_text(
            json.dumps(rapport, ensure_ascii=False, indent=2), encoding="utf-8"
        )
    texte = _rendre(rapport)
    if args.markdown:
        Path(args.markdown).write_text(texte, encoding="utf-8")
    print(texte)
    return 0


def _conclusion(rapport: Dict[str, object]) -> Dict[str, object]:
    """Verdict final, selon la porte de faisabilite du protocole v1."""
    faisable = rapport["faisabilite"]["faisable"]  # type: ignore[index]
    primaire = rapport["primaire"]  # type: ignore[index]
    if not faisable:
        return {
            "type": "frontiere",
            "verdict": "NON TESTABLE SOUS CETTE FORME",
            "phrase": (
                "Moins de 20 grilles de la strate haute ne sont resolues par R avec "
                "un geste final : le resultat publie est la frontiere elle-meme, "
                "la liste des arrets residuels de la strate haute."
            ),
        }
    verdict = primaire["verdict"]  # type: ignore[index]
    return {
        "type": "test",
        "verdict": verdict,
        "phrase": (
            f"Test primaire H-W1 sur la frontiere definie par l'effort mesure : "
            f"verdict {verdict}."
        ),
    }


def _format(valeur: object, chiffres: int = 3) -> str:
    """Rendu court d'une valeur, ``None`` inclus."""
    if valeur is None:
        return "—"
    if isinstance(valeur, float):
        return f"{valeur:.{chiffres}f}"
    return str(valeur)


def _rendre(rapport: Dict[str, object]) -> str:
    """Rend le rapport en markdown."""
    lignes: List[str] = []
    lignes.append("# Frontiere de l'inference pure sur les corpus du depot, "
                  "triee par effort mesure")
    lignes.append("")
    lignes.append("Resultat de `MyIA.AI.Notebooks/Sudoku/scripts/frontier_v2.py study`, protocole v2 "
                  "(`docs/research/sudoku-frontiere-inference-v2-protocole.md`). "
                  "Ce resultat n'est pas un test des niveaux 13 a 15 : l'echelle "
                  "des quinze niveaux n'est pas dans le depot.")
    lignes.append("")
    lignes.append("## Corpus")
    lignes.append("")
    lignes.append(f"- grilles etiquetees : {rapport['grilles_etiquettees']}")
    lignes.append(f"- grilles profilees : {rapport['grilles_profilees']}")
    lignes.append(f"- grilles refusees par l'oracle ou la trace : {rapport['grilles_refusees']}")
    lignes.append(f"- grilles absentes du corpus : {rapport['grilles_absentes']}")
    lignes.append("")
    lignes.append("## Strates")
    lignes.append("")
    lignes.append("| Strate | Grilles | Resolues par R | Avec geste final | "
                  "Mediane rank_last | Mediane support_last | Mediane collapse | "
                  "Mediane tangle_last |")
    lignes.append("|---|---:|---:|---:|---:|---:|---:|---:|")
    for nom in ("bas", "milieu", "haut"):
        bloc = rapport["strates"][nom]  # type: ignore[index]
        lignes.append(
            f"| {nom} | {bloc['n']} | {bloc['resolues']} | {bloc['avec_geste_final']} | "
            f"{_format(bloc['mediane_rank_last'], 1)} | "
            f"{_format(bloc['mediane_support_last'], 1)} | "
            f"{_format(bloc['mediane_collapse'], 1)} | "
            f"{_format(bloc['mediane_tangle_last'], 4)} |"
        )
    lignes.append("")
    lignes.append("## Test primaire (H-W1 : rank_last)")
    lignes.append("")
    primaire = rapport["primaire"]  # type: ignore[index]
    lignes.append(f"- grilles comparees : {primaire['n_haut']} (haut) contre "
                  f"{primaire['n_bas']} (bas)")
    lignes.append(f"- medianes : {_format(primaire['mediane_haut'], 1)} contre "
                  f"{_format(primaire['mediane_bas'], 1)} ; ecart "
                  f"{_format(primaire['ecart_medianes'], 1)}")
    lignes.append(f"- U = {_format(primaire['u'], 1)} ; p = {_format(primaire['p'], 4)} "
                  f"({primaire['n_permutations']} permutations)")
    lignes.append(f"- **verdict : {primaire['verdict']}**")
    lignes.append("")
    lignes.append("## Tests secondaires (correction de Holm)")
    lignes.append("")
    lignes.append("| Test | p brut | p ajuste | mediane haut | mediane bas |")
    lignes.append("|---|---:|---:|---:|---:|")
    seconds = rapport["secondaires"]  # type: ignore[index]
    for code in ("H-W2", "H-collapse", "H-pos"):
        lignes.append(
            f"| {code} | {_format(seconds['p_brut'][code], 4)} | "
            f"{_format(seconds['p_ajuste_holm'][code], 4)} | "
            f"{_format(seconds[code].get('mediane_haut'), 1)} | "
            f"{_format(seconds[code].get('mediane_bas'), 1)} |"
        )
    lignes.append("")
    lignes.append(f"H-pos : {seconds['H-pos']['k']} grilles sur {seconds['H-pos']['n']} "
                  "ont un geste le plus lourd a la moitie du chemin ou apres "
                  "(seuil 0,5).")
    lignes.append("")
    lignes.append("## Lecture topologique (exploratoire, sans correction)")
    lignes.append("")
    tangent = rapport["exploratoire_tangle"]  # type: ignore[index]
    lignes.append(f"- tangle_last median : {_format(tangent['mediane_haut'], 4)} (haut) "
                  f"contre {_format(tangent['mediane_bas'], 4)} (bas) ; "
                  f"p = {_format(tangent['p'], 4)}")
    lignes.append("")
    faisabilite = rapport["faisabilite"]  # type: ignore[index]
    lignes.append("## Porte de faisabilite")
    lignes.append("")
    lignes.append(f"- grilles de la strate haute resolues par R : "
                  f"{faisabilite['grilles_resolues_de_haut']}")
    lignes.append(f"- grilles de la strate haute portant un geste final : "
                  f"{faisabilite['grilles_avec_geste_final_de_haut']} "
                  f"(seuil {rapport['porte_faisabilite']})")
    lignes.append(f"- etude declared executable : {faisabilite['faisable']}")
    lignes.append("")
    lignes.append("## Sensibilite au seuil")
    lignes.append("")
    lignes.append("| Seuil | Grilles haut | Grilles bas | Ecart des medianes | p | "
                  "Verdict | Porte franchie |")
    lignes.append("|---:|---:|---:|---:|---:|---|---|")
    for ligne in rapport["sensibilite"]:  # type: ignore[index]
        lignes.append(
            f"| {ligne['seuil']} | {ligne['n_haut']} | {ligne['n_bas']} | "
            f"{_format(ligne['ecart_medianes'], 1)} | {_format(ligne['p'], 4)} | "
            f"{ligne['verdict']} | {ligne['faisable']} |"
        )
    lignes.append("")
    arrets = rapport["arrets_residuels_de_haut"]  # type: ignore[index]
    lignes.append("## Arrets residuels de la strate haute")
    lignes.append("")
    lignes.append(f"- {len(arrets)} grille(s) de la strate haute ne sont pas "
                  "resolues par les regles nommees.")
    if arrets:
        lignes.append("")
        lignes.append("| Corpus | Effort | Cases vides | Candidats | Pas | SHA-256 |")
        lignes.append("|---|---:|---:|---:|---:|---|")
        for arret in arrets:
            lignes.append(
                f"| {arret['corpus']} | {arret['effort']} | "
                f"{_format(arret['cases_vides'])} | {_format(arret['candidats'])} | "
                f"{_format(arret['pas'])} | `{arret['sha256'][:16]}` |"
            )
    lignes.append("")
    conclusion = rapport["conclusion"]  # type: ignore[index]
    lignes.append("## Conclusion")
    lignes.append("")
    lignes.append(f"- **{conclusion['verdict']}** — {conclusion['phrase']}")
    lignes.append("")
    return "\n".join(lignes)


def main(argv: Optional[Sequence[str]] = None) -> int:
    """Point d'entree."""
    analyseur = argparse.ArgumentParser(description=__doc__)
    sous = analyseur.add_subparsers(dest="commande", required=True)

    etiquette = sous.add_parser("label", help="etiquette les grilles et ecrit le manifeste")
    etiquette.add_argument("--write", action="store_true",
                            help="ecrire le manifeste (sinon simple lecture)")
    etiquette.set_defaults(fonction=cmd_label)

    etude = sous.add_parser("study", help="execute le test et publie le rapport")
    etude.add_argument("--markdown", help="fichier markdown de sortie")
    etude.add_argument("--json", help="fichier JSON de sortie")
    etude.set_defaults(fonction=cmd_study)

    args = analyseur.parse_args(argv)
    return int(args.fonction(args))


if __name__ == "__main__":
    raise SystemExit(main())
