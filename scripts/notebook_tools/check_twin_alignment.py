#!/usr/bin/env python3
"""Alignement de structure entre carnets jumeaux : sections, exercices, interpretations.

Ce que fait cet outil
---------------------
`check_twin_parity.py` (#8057) mesure la **derive de contenu** d'une paire : le
contenu pedagogique d'un cote a change depuis le dernier audit de l'autre.
C'est un temoin de **fraicheur**, pas d'**alignement** : il repond « ce carnet a
bouge ? », pas « ces deux carnets enseignent-ils la meme chose, dans le meme
ordre ? ».

L'EPIC #29531 (fille 1) demande l'organe qui rend l'ecart de structure d'une
paire. C'est cet outil, sur le modele du census de densite
(`scripts/notebook_tools/pedagogy_density.py`) : un **releve par unite**, un
**verdict**, toujours **advisory** (code de sortie 0), le payload est le
verdict et non la couleur du job.

Ce qui est mesure, cote a cote
------------------------------
* les **sections** (titres de niveau 2 et 3) -- presence, appariement, ordre ;
* les **exercices** -- presence, appariement par libelle, et **renumerotation**
  (le meme exercice porte un autre numero d'un cote) ;
* les **interpretations** -- nombre (une interpretation commente la sortie
  d'une cellule : elle n'a pas de titre propre, elle ne se compare donc que
  par son NOMBRE).

L'appariement
--------------
Un jumeau n'est pas une traduction litterale : le meme contenu s'appelle
« Representation du plateau » d'un cote et « Plateau » de l'autre. Un appariement
par egalite stricte rendrait chaque paire divergente. Deux titres sont donc
apparies si l'un contient les jetons de l'autre (inclusion) ou si leur
recouvrement de Jaccard atteint 0,5. Le reste est un ecart.

L'ecart declare ou non
----------------------
Un ecart n'est un finding que s'il n'est **pas declare**. Le registre
`twin_pairs.d/` porte un champ `known_differences` qui documente les
divergences assumees. Deux formes sont reconnues :

* une **clause d'asymetrie de famille** (« Asymetrie de couverture : Python (54
  cellules) couvre ... ; C# (31 cellules) couvre ... ») declare toute
  divergence de structure de la paire -- elle dit en clair que les deux cotes
  ne couvrent pas la meme chose ;
* une **declaration nominative** qui cite le titre de la section ou le libelle
  de l'exercice declare CE ecart precis.

Un ecart declare n'est pas un finding, mais il est **compte** : le registre
sert aussi a mesurer la couverture des declarations.

Une declaration qui cite un nombre de cellules (« Python (54 cellules) ») et
qui ne correspond plus au carnet est **perimee** : c'est un finding a part
(`declaration_perimee`), parce que la divergence qu'elle declarait peut
s'etre refermee ou s'etre deplacee.

La decision sortie du fichier
-----------------------------
#26364 (tranche T7) : la **DECISION** -- quels ecarts existent, et si chacun
est declare par le registre -- vit desormais dans un module NEUF et PUR,
`scripts/notebook_tools/jumeaux/twin_alignment_gaps.py`. L'organe garde la LECTURE
(les carnets, les registres, l'arbre git) et les EFFETS (le rapport, l'ecriture
sur stdout) : il lit les carnets, en tire les signatures, puis demande la
decision au module. La frontiere est un contrat, verifie sur l'arbre
syntaxique par `scripts/tests/test_twin_alignment_gaps.py`.

Sorties
-------
* ``0`` -- le releve est termine (always : l'outil est advisory) ;
* ``2`` -- incident : registre ou carnet illisible (jamais un vert muet).

Usage
-----
    python scripts/notebook_tools/check_twin_alignment.py --census
    python scripts/notebook_tools/check_twin_alignment.py --pair "App-01 NQueens"
    python scripts/notebook_tools/check_twin_alignment.py --diff origin/main...HEAD
    python scripts/notebook_tools/check_twin_alignment.py --census --json
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
TOOLS_DIR = Path(__file__).resolve().parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

# Les organes natifs : on ne reinvente ni le compte d'exercices ni le motif
# d'interpretation (regle organ-first). `count_exercises` est l'organe du
# compte d'exercices du depot ; `check_interp_positioning` porte le motif
# d'interpretation ancre en tete de cellule.
from count_exercises import count_exercises_in_notebook  # noqa: E402
from check_interp_positioning import INTERP_HEADER_RE  # noqa: E402

# #26364 tranche T7 : la DECISION des ecarts d'alignement sort dans un module
# PUR (`jumeaux/twin_alignment_gaps.py`) -- l'organe garde la lecture des carnets et
# des registres, et les effets (le rapport). Le module ne lit rien.
from jumeaux import twin_alignment_gaps as _gaps  # noqa: E402

# Les deux registres de familles : une paire Python/C# du registre de parite,
# un triplet Python/C#/Rust du registre de conformance Rust.
REGISTRIES: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("scripts/notebook_tools/rust_conformance.d", ("python", "csharp", "rust")),
    ("scripts/notebook_tools/twin_pairs.d", ("python", "csharp")),
)

# Un titre de section : les niveaux 2 et 3 sont les sections internes (le h1
# est le titre du carnet). Meme convention que `check_interp_positioning`
# (SECTION_HEADER_RE : `#{2,3}`).
SECTION_HEADER_RE = re.compile(r"^\s*(#{2,3})\s+(\S.*?)\s*$")

# Les titres qui sont une METADONNEE pedagogique et non une section : les
# deux jumeaux n'ont pas les memes indications de duree, et leur absence
# d'un cote n'est pas une divergence de fond.
METADATA_TITLES = frozenset({"duree estimee", "duree estimee de lecture", "duree"})

# Un titre normalise qui designe une ANCRE D'INTERPRETATION : ce n'est pas une
# section. Le motif est le meme que celui de l'organe natif, applique au
# libelle normalise (le libelle peut porter un complement : « Interpretation :
# Moteur de jeu »).
_INTERP_ANCHOR_TITLE_RE = re.compile(
    r"^(interpretation|lecture resultat|lecture resultats|lecture du resultat)s?\b"
)

# Le VOCABULAIRE de la decision : les trois motifs que la decision doit
# reconnaitre. Ce sont des reglements d'ecriture, pas des mesures du monde ;
# l'organe les tient (et un test peut les remplacer pour verifier qu'une
# detection mord), le module les recoit en parametre -- il ne garde aucun
# etat global.
_DURATION_PAREN_RE = _gaps.DURATION_PAREN_RE
_DURATION_SUFFIX_RE = _gaps.DURATION_SUFFIX_RE
FAMILY_ASYMMETRY_RE = _gaps.FAMILY_ASYMMETRY_RE


class Incident(Exception):
    """Le corpus n'a pas pu etre lu : pas de verdict possible."""


def _vocabulaire() -> _gaps.Vocabulaire:
    """Le vocabulaire que l'organe impose a la decision.

    Les trois motifs sont lus ICI, a chaque appel : un test qui les remplace
    (contre-temoin par mutation) change bien la decision.
    """
    return _gaps.Vocabulaire(
        _DURATION_PAREN_RE, _DURATION_SUFFIX_RE, FAMILY_ASYMMETRY_RE)


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(repo), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        raise Incident(f"git {' '.join(args)} : {proc.stderr.strip()}")
    return proc.stdout


def _read_notebook(repo: Path, rel_path: str) -> dict[str, Any] | None:
    path = repo / rel_path
    if not path.is_file():
        return None
    try:
        with path.open(encoding="utf-8") as handle:
            return json.load(handle)
    except Exception as exc:  # noqa: BLE001 -- un carnet illisible est un incident
        raise Incident(f"{rel_path} illisible : {exc}") from exc


def _as_text(source: Any) -> str:
    """Concatene les elements `source` d'une cellule (convention ipynb)."""
    if isinstance(source, list):
        return "".join(str(part) for part in source)
    return str(source or "")


def _first_line(text: str) -> str:
    """La premiere ligne NON VIDE de la cellule (apres strip).

    C'est le contrat de l'organe natif `check_interp_positioning` : l'ancre
    d'interpretation est la premiere ligne non vide, pas la premiere ligne
    brute (une cellule peut commencer par une ligne vide).
    """
    for line in text.splitlines():
        stripped = line.strip()
        if stripped:
            return stripped
    return ""


# --- la forme canonique des libelles (deleguee au module pur) ---------------

def normalize_title(title: str) -> str:
    """Forme canonique d'un libelle, pour la comparaison entre jumeaux.

    Les numeros de section sont effaces : les deux jumeaux n'ont pas
    forcement le meme nombre de sections, donc le meme contenu porte des
    numeros differents. Ce qui doit matcher, c'est le CONTENU du libelle.
    Les mentions de duree sont retirees : « Introduction (~3 min) » et
    « Introduction » designent la meme section.
    Les mots vides sont retires : « Lecture du resultat » et « Lecture des
    resultats » ne partagent que des mots vides, ils ne doivent pas matcher.
    """
    return _gaps.normalize_title(title, vocabulaire=_vocabulaire())


def exercise_key(preview: str) -> str:
    """La cle d'appariement d'un exercice, d'apres son libelle.

    Le libelle porte le sujet (« Apprendre mother/2 (la mere) »). La cle est
    ce libelle normalise, prefixe « Exercice N : » retire. On ne compare JAMAIS
    des indices de cellules : les deux jumeaux n'ont pas la meme longueur, un
    index ne designe rien de comparable.
    """
    return _gaps.exercise_key(preview, vocabulaire=_vocabulaire())


def exercise_ordinal(preview: str) -> int | None:
    """Le numero declare d'un exercice, quand il en porte un.

    Un carnet qui ne numerote pas ses exercices ne peut pas etre mesure sur
    la renumerotation : le resultat est `None`, pas un ecart.
    """
    return _gaps.exercise_ordinal(preview)


def align_titles(
    a: list[str], b: list[str]
) -> tuple[list[tuple[str, str]], list[str], list[str]]:
    """Apparie deux listes de titres.

    Rend les paires appariees, les titres de `a` non apparies et ceux de `b`
    non apparies. La regle elle-meme vit dans le module pur ; l'organe n'en
    garde que l'entree, pour que le vocabulaire reste le sien.
    """
    return _gaps.align_titles(a, b, vocabulaire=_vocabulaire())


# --- la lecture des carnets et des registres -------------------------------

def section_titles(notebook: dict[str, Any]) -> list[str]:
    """Les titres de section (h2/h3) du carnet, dans l'ordre, normalises.

    Tous les headers d'une cellule markdown sont lus, pas seulement le
    premier : une cellule peut porter un titre puis son contenu, ou plusieurs
    sections. Le h1 est exclu : c'est le titre du carnet, pas une section.

    Les ANCRES D'INTERPRETATION sont exclues : une cellule d'interpretation
    commence par « Interpretation : ... » ou « Lecture du resultat » et
    commente la sortie d'une cellule de code. Ce n'est pas une section, c'est
    le commentaire d'un resultat -- et son nombre est deja mesure a part
    (voir `interpretation_count`). Les compter comme des sections creait un
    ecart fantome de une unite par interpretation, sur chaque cote.
    """
    titles: list[str] = []
    for cell in notebook.get("cells", []) or []:
        if cell.get("cell_type") != "markdown":
            continue
        text = _as_text(cell.get("source", []))
        if INTERP_HEADER_RE.match(_first_line(text)):
            continue
        for line in text.split("\n"):
            match = SECTION_HEADER_RE.match(line)
            if not match:
                continue
            normalized = normalize_title(match.group(2))
            if not normalized or normalized in METADATA_TITLES:
                continue
            if _INTERP_ANCHOR_TITLE_RE.match(normalized):
                continue
            titles.append(normalized)
    return titles


def interpretation_count(notebook: dict[str, Any]) -> int:
    """Le nombre de cellules d'interpretation (ancrees en tete de cellule).

    Le motif est celui de l'organe natif `check_interp_positioning` : une
    cellule d'interpretation commence par un header `### Lecture du resultat`
    ou `### Interpretation`. On le compte ici, on ne le re-juge pas : le
    placement est la competence de l'autre organe.
    """
    count = 0
    for cell in notebook.get("cells", []) or []:
        if cell.get("cell_type") != "markdown":
            continue
        if INTERP_HEADER_RE.match(_first_line(_as_text(cell.get("source", [])))):
            count += 1
    return count


def exercise_entries(repo: Path, rel_path: str) -> list[dict[str, Any]]:
    """Les exercices du carnet, identifies par l'organe natif du compte.

    `count_exercises_in_notebook` rend les exercices avec leur cellule
    d'ancrage. On en tire une CLE par exercice (le libelle normalise) et le
    NUMERO declare (pour la renumerotation). La cle sert a comparer les deux
    jumeaux ; le numero sert a dire si le meme exercice a ete renumerote.
    """
    path = repo / rel_path
    if not path.is_file():
        return []
    result = count_exercises_in_notebook(path)
    if result.parse_error:
        raise Incident(f"{rel_path} illisible pour le compte d'exercices : {result.parse_error}")
    entries: list[dict[str, Any]] = []
    for hit in result.exercises:
        key = exercise_key(hit.preview)
        if not key:
            continue
        entries.append({
            "cle": key,
            "numero": exercise_ordinal(hit.preview),
            "libelle": (hit.preview or "").strip()[:160],
        })
    return entries


def _entries(repo: Path, registry_rel: str) -> list[tuple[str, dict[str, Any]]]:
    registry = repo / registry_rel
    if not registry.is_dir():
        return []
    from jumeaux.twin_pairs_layout import discover_fiches  # noqa: E402
    found: list[tuple[str, dict[str, Any]]] = []
    # discover_fiches (#31742) : lit le registre plat OU l'arborescence miroir
    # avec la meme regle (fiche = `*.yaml` dont le parent n'est pas un dossier
    # d'attestation). Sur un registre plat, l'ensemble rendu est identique a
    # l'ancien `glob("*.yaml")` moins les `_`-préfixes. La fiche est rendue
    # par son chemin RELATIF au depot : en disposition miroir elle vit dans
    # `<registre>/<famille>/<fiche>.yaml`, et `touched_families` compare ce
    # chemin aux chemins changes de la PR.
    for yaml_path in discover_fiches(registry):
        try:
            with yaml_path.open(encoding="utf-8") as handle:
                data = yaml.safe_load(handle)
        except Exception as exc:  # noqa: BLE001
            raise Incident(f"{yaml_path} illisible : {exc}") from exc
        if isinstance(data, list):
            entries = data
        elif isinstance(data, dict):
            entries = [data]
        else:
            entries = []
        rel = yaml_path.relative_to(repo).as_posix()
        for entry in entries:
            if isinstance(entry, dict):
                found.append((rel, entry))
    return found


def families(repo: Path) -> list[dict[str, Any]]:
    """Toutes les familles declarees, avec leurs membres presents sur disque."""
    result: list[dict[str, Any]] = []
    for registry_rel, keys in REGISTRIES:
        for fiche_rel, entry in _entries(repo, registry_rel):
            members: dict[str, str] = {}
            for key in keys:
                rel = entry.get(key)
                if isinstance(rel, str) and rel.endswith(".ipynb"):
                    members[key] = rel
            if len(members) >= 2:
                result.append({
                    "famille": Path(fiche_rel).name,
                    "nom": entry.get("name", Path(fiche_rel).stem),
                    "registre": registry_rel,
                    "fiche": fiche_rel,
                    "membres": members,
                    "entry": entry,
                })
    return result


def _changed_paths(repo: Path, base: str, head: str) -> set[str]:
    diff = _git(repo, "diff", "--name-only", f"{base}...{head}")
    return {line.strip() for line in diff.splitlines() if line.strip()}


def touched_families(repo: Path, base: str, head: str) -> list[dict[str, Any]]:
    """Les familles qu'une PR touche : un registre change, ou un membre change."""
    changed = _changed_paths(repo, base, head)
    touched: list[dict[str, Any]] = []
    for family in families(repo):
        members = set(family["membres"].values())
        # La fiche elle-meme changee (#31742) : chemin relatif reel du
        # fichier, plat ou miroir -- pas de prefixe reconstruit.
        if members & changed or family["fiche"] in changed:
            touched.append(family)
    return touched


def compare_side(repo: Path, family: dict[str, Any], key: str) -> dict[str, Any] | None:
    """La signature structurelle d'un membre de la famille."""
    rel = family["membres"][key]
    notebook = _read_notebook(repo, rel)
    if notebook is None:
        return None
    return {
        "chemin": rel,
        "sections": section_titles(notebook),
        "exercices": exercise_entries(repo, rel),
        "interpretations": interpretation_count(notebook),
        "cellules": len(notebook.get("cells", []) or []),
    }


def _signatures(repo: Path, family: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Les signatures des membres presents de la famille (la MESURE).

    C'est ici que s'arrete la lecture : l'organe lit les carnets, le module
    decide sur ces mesures.
    """
    signatures: dict[str, dict[str, Any]] = {}
    for key in family["membres"]:
        signature = compare_side(repo, family, key)
        if signature is not None:
            signatures[key] = signature
    return signatures


# --- la decision et le releve (delegues au module pur) ---------------------

def alignment_gaps(repo: Path, family: dict[str, Any]) -> list[dict[str, Any]]:
    """Les ecarts de structure entre deux membres d'une famille.

    Pour chaque paire de membres, on compare :
    * les **sections** -- par appariement de titres ;
    * les **exercices** -- par appariement de libelles, plus la
      **renumerotation** ;
    * les **interpretations** -- par leur NOMBRE (une interpretation n'a pas
      de titre propre : son contenu depend de la sortie qu'elle commente) ;
    * l'**ordre** des sections communes.

    Chaque ecart porte son statut : ``declare`` si une declaration de la
    paire le couvre, ``non_declare`` sinon. Seuls les seconds sont des
    findings.

    L'organe lit les carnets ; la DECISION (quels ecarts, et quel statut)
    est dans `scripts/notebook_tools/jumeaux/twin_alignment_gaps.py`.
    """
    return _gaps.family_gaps(
        family, _signatures(repo, family), vocabulaire=_vocabulaire())


def examine(repo: Path, family: dict[str, Any]) -> list[dict[str, Any]]:
    """Les ecarts NON declares d'une famille (les findings)."""
    return [gap for gap in alignment_gaps(repo, family) if gap["statut"] == "non_declare"]


def _report_for(repo: Path, selected: list[dict[str, Any]]) -> dict[str, Any]:
    """Le releve sur une liste de familles selectionnees.

    L'organe lit les carnets une fois par famille et en tire les mesures ;
    le module assemble le releve (totaux, par type, verdict par famille).
    """
    lectures: list[dict[str, Any]] = []
    for family in selected:
        signatures = _signatures(repo, family)
        lectures.append({
            "family": family,
            "gaps": _gaps.family_gaps(
                family, signatures, vocabulaire=_vocabulaire()),
            "signatures": signatures,
        })
    return _gaps.build_report(lectures, vocabulaire=_vocabulaire())


def census(repo: Path) -> dict[str, Any]:
    """Le releve complet sur tout le registre."""
    return _report_for(repo, families(repo))


def _human_report(report: dict[str, Any], max_per_family: int = 5) -> str:
    lines = [
        f"[twin-alignment] {report['ecarts_non_declares']} ecart(s) non declare(s) "
        f"sur {report['total_familles']} famille(s) ; "
        f"{report['ecarts_declares']} ecart(s) declare(s) par le registre.",
        f"[twin-alignment] {report['familles_non_alignees']} famille(s) portent une "
        "divergence non declaree.",
    ]
    if report["par_type"]:
        lines.append("[twin-alignment] par type : " + ", ".join(
            f"{key}={value}" for key, value in report["par_type"].items()
        ))
    for family in report["familles"]:
        if not family["non_declares"]:
            continue
        lines.append(f"  {family['famille']} ({family['registre']}) : "
                     f"{family['ecarts_non_declares']} ecart(s) non declare(s)")
        for gap in family["non_declares"][:max_per_family]:
            lines.append(f"    - [{gap['type']}] {gap['detail']}")
        if len(family["non_declares"]) > max_per_family:
            lines.append(f"    - ... et {len(family['non_declares']) - max_per_family} autre(s)")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--repo-root", default=str(REPO_ROOT),
                        help="racine du depot (defaut : la racine du fichier)")
    parser.add_argument("--pair", default=None,
                        help="restreindre a une famille (nom du registre, ex. 'App-01 NQueens')")
    parser.add_argument("--census", action="store_true",
                        help="releve complet sur tout le registre")
    parser.add_argument("--diff", default=None,
                        help="comparer base...head (ex. origin/main...HEAD) au lieu du registre entier")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    repo = Path(args.repo_root).resolve()
    try:
        if args.diff:
            base, _, head = args.diff.partition("...")
            if not base or not head:
                print("--diff attend base...head", file=sys.stderr)
                return 2
            selected = touched_families(repo, base, head)
        else:
            selected = families(repo)
        if args.pair:
            needle = args.pair.strip().lower()
            selected = [f for f in selected if needle in f["nom"].lower()]
            if not selected:
                print(f"[twin-alignment] aucune famille ne porte le nom '{args.pair}'", file=sys.stderr)
                return 2
        report = _report_for(repo, selected)
    except Incident as exc:
        print(f"[twin-alignment] INCIDENT : {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(_human_report(report))
    # Advisory : l'outil sort toujours 0. Le payload est le verdict, pas la
    # couleur du job (modele du census de densite, #10479).
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
