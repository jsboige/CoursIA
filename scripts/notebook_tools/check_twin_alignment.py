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

# Une clause d'asymetrie de famille : elle declare que les deux cotes ne
# couvrent pas la meme chose. C'est la forme dominante du registre (77 entrees
# mesurees au 2026-12-01).
FAMILY_ASYMMETRY_RE = re.compile(r"^\s*asym[ée]trie\b", re.IGNORECASE)

# Une declaration qui cite un nombre de cellules (« Python (54 cellules) ») :
# si ce nombre ne correspond plus au carnet, la declaration est perimee.
DECLARED_CELL_COUNT_RE = re.compile(
    r"\b(python|c#|csharp|rust)\s*\(\s*(\d+)\s*cellules?\s*\)", re.IGNORECASE
)

# Les mots vides francais : ils ne portent pas d'information d'alignement et
# les retirer evite des faux positifs (le mot « la » apparait partout).
STOPWORDS = frozenset(
    "a au aux avec ce ces dans de des du elle en et eux il je la le les leur lui "
    "ma mais me meme mes moi ne nos notre nous on ou par pas pour qu que qui sa "
    "se ses son sur ta te tes toi ton tu un une vos votre vous c d j l m n s t y "
    "est sont etre plus moins tout tous toute toutes autre autres".split()
)

# Les marqueurs de commentaire a retirer d'un libelle d'exercice.
COMMENT_MARKER_RE = re.compile(r"^\s*(#|//|--|\*)\s*")

# Les mentions de duree : « Introduction (~3 min) » et « Introduction 3 min ».
# Le jumeau qui n'annonce pas de duree n'enseigne pas autre chose : la duree
# est une indication de lecture, pas une section. Elle est donc retiree du
# libelle, sinon deux titres identiques ne matchent jamais.
_DURATION_UNIT = r"(?:min|mins|minute|minutes|h|heure|heures)"
_DURATION_PAREN_RE = re.compile(rf"\(\s*~?\s*\d+\s*{_DURATION_UNIT}\s*\)", re.IGNORECASE)
_DURATION_SUFFIX_RE = re.compile(rf"\s+~?\d+\s*{_DURATION_UNIT}\s*$", re.IGNORECASE)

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

_ACCENTS = str.maketrans(
    "àâäéèêëîïôöùûüçÀÂÄÉÈÊËÎÏÔÖÙÛÜÇ", "aaaeeeeiioouuucAAAEEEEIIOOUUUC"
)
_NUMBER_PREFIX_RE = re.compile(r"^\s*(?:\d+(?:\.\d+)*\.?)\s+")
_EXERCISE_MARKER_RE = re.compile(
    r"\bexercices?\s*(?:\d+\s*)?[:\-–]?\s*", re.IGNORECASE
)
_EXERCISE_ORDINAL_RE = re.compile(r"\bexercices?\s*(\d+)", re.IGNORECASE)

# Le seuil d'appariement de deux titres (Jaccard sur les jetons significatifs).
MATCH_THRESHOLD = 0.5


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
    text = _NUMBER_PREFIX_RE.sub("", title.strip())
    text = _DURATION_PAREN_RE.sub("", text)
    text = _DURATION_SUFFIX_RE.sub("", text)
    text = text.translate(_ACCENTS).lower()
    text = re.sub(r"[^a-z0-9 ]+", " ", text)
    words = [w for w in text.split() if w not in STOPWORDS]
    return " ".join(words)


def exercise_key(preview: str) -> str:
    """La cle d'appariement d'un exercice, d'apres son libelle.

    Le libelle porte le sujet (« Apprendre mother/2 (la mere) »). La cle est
    ce libelle normalise, prefixe « Exercice N : » retire. On ne compare JAMAIS
    des indices de cellules : les deux jumeaux n'ont pas la meme longueur, un
    index ne designe rien de comparable.
    """
    text = COMMENT_MARKER_RE.sub("", preview or "")
    text = _EXERCISE_MARKER_RE.sub("", text)
    return normalize_title(text)


def exercise_ordinal(preview: str) -> int | None:
    """Le numero declare d'un exercice, quand il en porte un.

    Un carnet qui ne numerote pas ses exercices ne peut pas etre mesure sur
    la renumerotation : le resultat est `None`, pas un ecart.
    """
    match = _EXERCISE_ORDINAL_RE.search(preview or "")
    return int(match.group(1)) if match else None


class Incident(Exception):
    """Le corpus n'a pas pu etre lu : pas de verdict possible."""


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo), *args],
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


def _tokens(title: str) -> set[str]:
    return set(normalize_title(title).split())


def _score(source: str, candidate: str) -> float:
    """Le recouvrement entre deux titres.

    Deux titres sont apparies si l'un contient les jetons de l'autre
    (« Plateau » et « Representation du plateau »), ou si leur recouvrement
    de Jaccard atteint le seuil.
    """
    src = _tokens(source)
    cand = _tokens(candidate)
    if not src or not cand:
        return 0.0
    union = len(src | cand)
    score = len(src & cand) / union if union else 0.0
    if src <= cand or cand <= src:
        score = max(score, MATCH_THRESHOLD)
    return score


def align_titles(
    a: list[str], b: list[str]
) -> tuple[list[tuple[str, str]], list[str], list[str]]:
    """Apparie deux listes de titres.

    Rend les paires appariees, les titres de `a` non apparies et ceux de `b`
    non apparies.

    L'appariement est un **appariement glouton par score decroissant** (et non
    titre par titre) : on classe tous les couples candidats par recouvrement,
    puis on prend les meilleurs un par un en ecarteant les titres deja pris.
    Un appariement titre par titre ferait dependre le resultat de l'ORDRE des
    sections : un titre generique (« Plateau ») consommait alors le candidat
    d'un titre precis, et la paire paraissait divergente a tort.
    """
    candidates: list[tuple[float, int, int]] = []
    for i, source in enumerate(a):
        for j, candidate in enumerate(b):
            score = _score(source, candidate)
            if score >= MATCH_THRESHOLD:
                candidates.append((score, i, j))
    candidates.sort(key=lambda item: (-item[0], item[1], item[2]))

    taken_a: set[int] = set()
    taken_b: set[int] = set()
    matched: list[tuple[str, str]] = []
    for _score_value, i, j in candidates:
        if i in taken_a or j in taken_b:
            continue
        taken_a.add(i)
        taken_b.add(j)
        matched.append((a[i], b[j]))
    matched.sort(key=lambda pair: a.index(pair[0]))
    unmatched_a = [item for index, item in enumerate(a) if index not in taken_a]
    unmatched_b = [item for index, item in enumerate(b) if index not in taken_b]
    return matched, unmatched_a, unmatched_b


def _declared_differences(entry: dict[str, Any]) -> list[str]:
    """Les declarations d'une paire, sous forme de liste de textes."""
    raw = entry.get("known_differences") or []
    if isinstance(raw, str):
        raw = [raw]
    return [item for item in raw if isinstance(item, str)]


def _family_asymmetry(declarations: list[str]) -> bool:
    """La paire porte-t-elle une clause d'asymetrie de famille ?

    Une telle clause dit en clair que les deux cotes ne couvrent pas la meme
    chose : elle declare toute divergence de structure de la paire.
    """
    return any(FAMILY_ASYMMETRY_RE.match(text) for text in declarations)


def _mentions(declarations: list[str], needle: str) -> bool:
    """Une declaration mentionne-t-elle l'element `needle` ?

    La recherche est par MOT ENTIER, sur la forme normalisee : `backtracking`
    ne doit pas matcher `backtracking_hint`. Un needle trop court (< 4
    caracteres) n'est pas searchable : trop de faux positifs.
    """
    if not needle or len(needle) < 4:
        return False
    normalized = normalize_title(needle)
    if not normalized:
        return False
    for text in declarations:
        haystack = normalize_title(text)
        if re.search(
            rf"(?<![a-z0-9]){re.escape(normalized)}(?![a-z0-9])", haystack
        ):
            return True
    return False


def _mentions_interpretation(declarations: list[str]) -> bool:
    """Une declaration parle-t-elle des interpretations (ou des lectures) ?"""
    for text in declarations:
        haystack = normalize_title(text)
        if re.search(r"(?<![a-z0-9])interpretation(?![a-z0-9])", haystack):
            return True
        if re.search(r"(?<![a-z0-9])lectures?( des? resultats?| du resultat)?(?![a-z0-9])", haystack):
            return True
    return False


def _entries(repo: Path, registry_rel: str) -> list[tuple[str, dict[str, Any]]]:
    registry = repo / registry_rel
    if not registry.is_dir():
        return []
    found: list[tuple[str, dict[str, Any]]] = []
    for yaml_path in sorted(registry.glob("*.yaml")):
        if yaml_path.name.startswith("_"):
            continue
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
        for entry in entries:
            if isinstance(entry, dict):
                found.append((yaml_path.name, entry))
    return found


def families(repo: Path) -> list[dict[str, Any]]:
    """Toutes les familles declarees, avec leurs membres presents sur disque."""
    result: list[dict[str, Any]] = []
    for registry_rel, keys in REGISTRIES:
        for name, entry in _entries(repo, registry_rel):
            members: dict[str, str] = {}
            for key in keys:
                rel = entry.get(key)
                if isinstance(rel, str) and rel.endswith(".ipynb"):
                    members[key] = rel
            if len(members) >= 2:
                result.append({
                    "famille": name,
                    "nom": entry.get("name", name),
                    "registre": registry_rel,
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
        registry_prefix = f"{family['registre']}/{family['famille']}"
        if members & changed or registry_prefix in changed:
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


def _order_divergence(a: list[str], b: list[str]) -> bool:
    """Les deux suites contiennent les memes elements, mais dans un autre ordre.

    On ne compare que les elements COMMUNS : un element present d'un seul
    cote est deja signale comme ecart, il ne doit pas polluer le verdict
    d'ordre.
    """
    common_a = [item for item in a if item in b]
    common_b = [item for item in b if item in a]
    if not common_a or len(set(common_a)) != len(common_a):
        return False
    return common_a != common_b


def _gap(
    family: dict[str, Any],
    label: str,
    item: str,
    present: str,
    absent: str,
    declarations: list[str],
    family_declared: bool,
) -> dict[str, Any]:
    """Un ecart structurel, avec son statut de declaration."""
    declared = family_declared or _mentions(declarations, item)
    return {
        "famille": family["nom"],
        "registre": family["registre"],
        "type": label,
        "cote_present": present,
        "cote_absent": absent,
        "detail": f"{present} porte '{item}', {absent} ne le porte pas",
        "statut": "declare" if declared else "non_declare",
    }


def _stale_declarations(
    family: dict[str, Any], signatures: dict[str, dict[str, Any]]
) -> list[dict[str, Any]]:
    """Les declarations qui citent un nombre de cellules perime.

    Une declaration « Python (54 cellules) » qui ne correspond plus au carnet
    decrit une realite qui n'existe plus : la divergence qu'elle declarait
    peut s'etre refermee, ou s'etre deplacee. C'est un finding, pas un ecart
    de structure.
    """
    gaps: list[dict[str, Any]] = []
    for text in _declared_differences(family["entry"]):
        for match in DECLARED_CELL_COUNT_RE.finditer(text):
            side, count = match.group(1).lower(), int(match.group(2))
            key = {"c#": "csharp", "csharp": "csharp", "python": "python", "rust": "rust"}.get(side)
            signature = signatures.get(key) if key else None
            if signature is None:
                continue
            if signature["cellules"] != count:
                gaps.append({
                    "famille": family["nom"],
                    "registre": family["registre"],
                    "type": "declaration_perimee",
                    "cote_present": key,
                    "cote_absent": "",
                    "detail": (
                        f"la declaration cite {count} cellules pour {key}, "
                        f"le carnet en porte {signature['cellules']}"
                    ),
                    "statut": "non_declare",
                })
    return gaps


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
    """
    declarations = _declared_differences(family["entry"])
    family_declared = _family_asymmetry(declarations)
    signatures: dict[str, dict[str, Any]] = {}
    for key in family["membres"]:
        signature = compare_side(repo, family, key)
        if signature is not None:
            signatures[key] = signature

    keys = sorted(signatures)
    gaps: list[dict[str, Any]] = []
    for index, key_a in enumerate(keys):
        for key_b in keys[index + 1:]:
            a, b = signatures[key_a], signatures[key_b]
            matched_s, unmatched_a, unmatched_b = align_titles(a["sections"], b["sections"])
            for item in unmatched_a:
                gaps.append(_gap(family, "section_absente", item, key_a, key_b,
                                 declarations, family_declared))
            for item in unmatched_b:
                gaps.append(_gap(family, "section_absente", item, key_b, key_a,
                                 declarations, family_declared))
            if _order_divergence([m[0] for m in matched_s], [m[1] for m in matched_s]):
                gaps.append({
                    "famille": family["nom"],
                    "registre": family["registre"],
                    "type": "ordre_divergent",
                    "cote_present": key_a,
                    "cote_absent": key_b,
                    "detail": (
                        f"les sections communes a {key_a} et {key_b} ne sont pas "
                        "dans le meme ordre"
                    ),
                    "statut": "declare" if family_declared else "non_declare",
                })

            keys_a = [e["cle"] for e in a["exercices"]]
            keys_b = [e["cle"] for e in b["exercices"]]
            matched_e, unmatched_ea, unmatched_eb = align_titles(keys_a, keys_b)
            for item in unmatched_ea:
                gaps.append(_gap(family, "exercice_absent", item, key_a, key_b,
                                 declarations, family_declared))
            for item in unmatched_eb:
                gaps.append(_gap(family, "exercice_absent", item, key_b, key_a,
                                 declarations, family_declared))
            index_a = {e["cle"]: e for e in a["exercices"]}
            index_b = {e["cle"]: e for e in b["exercices"]}
            for left, right in matched_e:
                num_a = index_a[left]["numero"]
                num_b = index_b[right]["numero"]
                if num_a is not None and num_b is not None and num_a != num_b:
                    declared = family_declared or _mentions(declarations, left)
                    gaps.append({
                        "famille": family["nom"],
                        "registre": family["registre"],
                        "type": "exercice_renumerote",
                        "cote_present": key_a,
                        "cote_absent": key_b,
                        "detail": (
                            f"l'exercice '{left}' porte le numero {num_a} chez "
                            f"{key_a} et le numero {num_b} chez {key_b}"
                        ),
                        "statut": "declare" if declared else "non_declare",
                    })

            if a["interpretations"] != b["interpretations"]:
                declared = family_declared or _mentions_interpretation(declarations)
                gaps.append({
                    "famille": family["nom"],
                    "registre": family["registre"],
                    "type": "interpretation_ecart",
                    "cote_present": key_a,
                    "cote_absent": key_b,
                    "detail": (
                        f"{key_a} porte {a['interpretations']} interpretation(s), "
                        f"{key_b} en porte {b['interpretations']}"
                    ),
                    "statut": "declare" if declared else "non_declare",
                })
    gaps.extend(_stale_declarations(family, signatures))
    return gaps


def examine(repo: Path, family: dict[str, Any]) -> list[dict[str, Any]]:
    """Les ecarts NON declares d'une famille (les findings)."""
    return [gap for gap in alignment_gaps(repo, family) if gap["statut"] == "non_declare"]


def _measure_pair(
    key_a: str, key_b: str,
    a: dict[str, Any], b: dict[str, Any],
) -> dict[str, Any]:
    """Les mesures d'une paire de membres, sans les ecarts."""
    matched_s, unmatched_a, unmatched_b = align_titles(a["sections"], b["sections"])
    keys_a = [e["cle"] for e in a["exercices"]]
    keys_b = [e["cle"] for e in b["exercices"]]
    matched_e, unmatched_ea, unmatched_eb = align_titles(keys_a, keys_b)
    return {
        "cotes": [key_a, key_b],
        "sections": {
            key_a: len(a["sections"]), key_b: len(b["sections"]),
            "appariees": len(matched_s),
            "non_apparies": len(unmatched_a) + len(unmatched_b),
        },
        "exercices": {
            key_a: len(a["exercices"]), key_b: len(b["exercices"]),
            "apparies": len(matched_e),
            "non_apparies": len(unmatched_ea) + len(unmatched_eb),
        },
        "interpretations": {key_a: a["interpretations"], key_b: b["interpretations"]},
    }


def _report_for(repo: Path, selected: list[dict[str, Any]]) -> dict[str, Any]:
    """Le releve sur une liste de familles selectionnees."""
    gaps: list[dict[str, Any]] = []
    per_family: list[dict[str, Any]] = []
    for family in selected:
        here = alignment_gaps(repo, family)
        gaps.extend(here)
        undeclared = [g for g in here if g["statut"] == "non_declare"]
        if not here:
            continue
        signatures = {
            key: compare_side(repo, family, key)
            for key in family["membres"]
        }
        signatures = {k: v for k, v in signatures.items() if v}
        keys = sorted(signatures)
        paires = []
        for index, key_a in enumerate(keys):
            for key_b in keys[index + 1:]:
                paires.append(_measure_pair(key_a, key_b, signatures[key_a], signatures[key_b]))
        per_family.append({
            "famille": family["nom"],
            "registre": family["registre"],
            "membres": family["membres"],
            "verdict": "divergence_non_declaree" if undeclared else "divergence_declaree",
            "ecarts_declares": len([g for g in here if g["statut"] == "declare"]),
            "ecarts_non_declares": len(undeclared),
            "non_declares": undeclared,
            "paires": paires,
        })
    undeclared_all = [g for g in gaps if g["statut"] == "non_declare"]
    return {
        "total_familles": len(selected),
        "familles_avec_ecart": len(per_family),
        "familles_non_alignees": len([f for f in per_family if f["verdict"] == "divergence_non_declaree"]),
        "ecarts_total": len(gaps),
        "ecarts_declares": len([g for g in gaps if g["statut"] == "declare"]),
        "ecarts_non_declares": len(undeclared_all),
        "par_type": _par_type(undeclared_all),
        "familles": per_family,
    }


def _par_type(gaps: list[dict[str, Any]]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for gap in gaps:
        counts[gap["type"]] = counts.get(gap["type"], 0) + 1
    return dict(sorted(counts.items()))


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
