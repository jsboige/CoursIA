#!/usr/bin/env python3
"""Check that every notebook of a series is REACHABLE through its navigation chain.

Pourquoi cet outil existe
-------------------------
`check_notebook_navlinks.py` verifie que chaque cible de lien **existe** (404).
Il ne verifie pas que la chaine de navigation **atteint** chaque notebook. Les
deux proprietes divergent exactement sur un notebook **insere** dont les voisins
pointent encore l'un vers l'autre :

    avant :  12 -> 13        13 -> 12        (chaine intacte, 12b invisible)
    apres :  12 -> 12b       12b -> 13       13 -> 12

Dans l'etat « avant », `12b` n'a **aucun lien entrant**. Tous les liens de la
serie resolvent, donc le garde 404 est **vert**, et pourtant aucun lecteur ne
peut atteindre `12b` en suivant la navigation. C'est ce qui a laisse passer
`QC-Py-12b` et `QC-Py-23c` sur toute la serie QC-Py (corrige par #17277 en tant
qu'**instance**, jamais en tant que **classe**).

Comment ca marche
-----------------
Le depot est lu comme un graphe oriente : noeuds = notebooks git-tracked sous
`MyIA.AI.Notebooks/`, aretes = liens de navigation d'un notebook vers un autre
`.ipynb`. Une **serie** = le dossier parent d'un notebook.

Pour chaque serie S on calcule :

- `entries(S)` : les notebooks de S sans **aucun lien entrant** (depuis n'importe
  ou dans le depot). Une serie pedagogique a **un** point d'entree : la premiere
  notebook. Deux entrees = un notebook que rien ne relie a la chaine.
- `chain_starts(S)` : les non-entrees dont **tout lien entrant vient d'un
  notebook qu'elles atteignent elles-memes**. Dans la forme canonique
  mutualisee (#17277 : Suivant ET Precedent sur chaque paire), le PREMIER
  notebook recoit le Precedent du deuxieme -- il a un lien entrant, donc
  `entries` ne le voit pas, et la chaine principale parait « inatteignable »
  (angle mort #17625, mesure sur QC-Py : 42 faux inatteignables). Un depart de
  chaine rejoint la base du parcours : sa chaine est jugee navigable.
- `independent_chain` : finding emis quand un depart de chaine n'est atteint
  par AUCUNE entree. Le graphe ne peut pas decider si une composante mutualisee
  deconnectee est « la serie principale » (QC-Py) ou « un ilot oublie »
  (07 <-> 08) -- les deux formes sont isomorphes vues des liens. Le seeding
  l'accepte comme navigable, mais la deconnection reste RAPPORTEE : la serie ne
  devient jamais silencieuse sur ce cas.
- `unreachable(S)` : les notebooks de S **non-entries** qu'aucune entree ni
  depart de chaine n'atteint (ilot non mutualise, chaines cassees). Calcul par
  parcours en largeur.
- `wrapped` : les series ou **tout** notebook a un lien entrant (la chaine
  **boucle** : le « suivant » du dernier pointe le premier). C'est une
  convention legitime, pas un cas non jugeable — la serie est jugee depuis son
  depart le plus couvrant. Les declarer non jugeables laissait **18 series**
  hors du garde (mesure du 2026-09-21).

`entries` et `unreachable` sont **disjoints** : une entree orpheline est
rapportee une seule fois, comme entree.

Ce qui est juge, et ce qui ne l'est pas
---------------------------------------
Une serie n'est jugee que si elle **exhibe** une convention de navigation (au
moins une arete interne). Un dossier de recherche, de scripts ou de brouillons
n'en a aucune : le juger produirait un finding par notebook, tous faux. Ces
dossiers sont ecartes, **comptes et publies** (`not_judged`), jamais ecartes en
silence.

**Artefacts generes.** Un carnet GENERE n'est pas un cran de chaine : il n'a
pas de place dans un fil pedagogique, et le compter comme orpheline produirait
un finding par artefact, tous faux. La regle de reconnaissance est **deja ecrite
et mesuree** dans `nav_chain_keys.py` (`ARTIFACT_RE`, mesure du 2026-11-29 du
fixer nav-chain) : elle est **reusee** ici, pas recopiee -- les deux organes
doivent voir le meme perimetre, sinon le fixer et le garde jugeraient deux
perimetres differents. Mesure sur l'arbre courant : la regle attrape
**exactement 6** carnets, **zero** faux positif sur 2 497 carnets
git-tracked. Les artefacts sont **comptes et publies** (`excluded_artifacts`),
jamais ecartes en silence (decision du coordinateur du 2026-12-09 sur #29329,
option (a) : « une regle mecanique ecrite dans l'organe », jamais une liste
de noms).

L'arete est reconnue a **trois portees**, chacune ajoutee apres mesure d'un faux
orphelin (detail dans `_looks_nav` et `NAV_LINE_MARKERS`) : le texte du lien, la
ligne entiere, la cellule. Ce qui n'est **pas** une arete, volontairement : une
mention en prose (nom de fichier entre `backticks`), une liste « voir aussi »
titree, un lien de parite de jumeaux C#/Python. Ce sont des references, pas la
chaine de navigation — et c'est la chaine qui est jugee.

**Calibration (mesure du 2026-09-21)**, sur un echantillon aleatoire de 30
orphelins declares : 12 portaient une reference entrante d'apres `grep`. Les 12
ont ete instrutes un par un — **toutes** sont de la prose, une liste « voir
aussi » ou un lien de jumeaux, donc **aucun faux positif** dans l'echantillon.
Le taux brut de `grep` (12/30) est une borne **superieure**, pas le taux de FP.
Residu connu et assume : une rangee d'en-tete de type « Ladder L1 · L2 · L3 »
sans mot de navigation n'est pas reconnue comme une arete.

Ce que cet outil ne dit PAS
---------------------------
- Il ne juge pas la **qualite** d'un ordre : une chaine qui passe par tous les
  notebooks dans un ordre pedagogicalement absurde est « atteignable ».
- Il ne remplace pas le garde 404 : les deux sont necessaires ensemble.

Le mode « chaine d'une serie » (direction)
------------------------------------------
Le scan ci-dessus repond a « ce carnet est-il **atteignable** ? ». Il ne
repond pas a « la barre de navigation pointe-t-elle vers la **bonne** marche
? » : un carnet peut etre parfaitement atteignable et pointer malgre tout
dans la mauvaise direction. C'est la classe de la reserve NanoClaw sur
#20374 (« le checker nav-links valide les cibles, pas la direction du
parcours »), qui a laisse passer six carnets de l'escalier Dynamics sans
barre, et un carnet dont le « precedent » sautait une marche.

Le mode `--series-chain` lit l'ordre declare par le README d'une serie et
verifie, pour chaque paire de marches consecutives, que la premiere porte un
lien « suivant » vers la seconde et la seconde un lien « precedent » vers la
premiere. Il est **opt-in par serie** : l'ordre pedagogique n'est pas une
propriete universelle — une marche d'approfondissement n'est pas un
« suivant » — et un garde global rougeirait sur des series legitimement non
lineaires. L'ordre est lu dans un TABLEAU du README ; quand le README expose
plusieurs tableaux de carnets (catalogue, parcours, approfondissements),
`--chain-table` designe celui qui declare la lecture : on ne devine pas.

Modes (convention check_notebook_navlinks.py / check_docs_links.py)
------------------------------------------------------------------
    python check_notebook_nav_chain.py                  # scan complet, exit 1 si findings
    python check_notebook_nav_chain.py --baseline       # ecrit scripts/tests/baseline_nb_nav_chain.json (main propre requis)
    python check_notebook_nav_chain.py --baseline --baseline-anyway  # ecrit hors main, provenance non_main
    python check_notebook_nav_chain.py --check          # check vs baseline (exit 1 si NEW)
    python check_notebook_nav_chain.py --check --diff-base origin/main  # NEW bloquent seulement s'ils sont imputables au diff
    python check_notebook_nav_chain.py --family Sharp   # limiter le RAPPORT a une famille
    python check_notebook_nav_chain.py NB.ipynb         # limiter le rapport a la serie de ce notebook
    python check_notebook_nav_chain.py --series-chain MyIA.AI.Notebooks/<Serie>/README.md
                                                      # mode « chaine d'une serie » : la
                                                      # DIRECTION du parcours (prev/next)
                                                      # est-elle celle que le README
                                                      # declare ? (opt-in par serie)
    python check_notebook_nav_chain.py --series-chain <README> --chain-table "Phase 1"
                                                      # selectionne le tableau qui declare
                                                      # l'ordre (obligatoire si le README
                                                      # expose plusieurs tableaux)
    python check_notebook_nav_chain.py --json           # sortie machine
    python check_notebook_nav_chain.py --quiet          # sortie minimale (CI)

Exit codes
----------
    0 = aucun finding (ou mode --check : aucun NEW finding)
    1 = findings presents (ou NEW findings vs baseline, ou baseline ecrit hors
        de main propre -- verdict distinct d'un NEW, cf. #22121)
    2 = erreur d'execution (aucun notebook, argument introuvable)
    3 = --baseline refuse : arbre != main propre (cf. --baseline-anyway)

Voir aussi
----------
- scripts/notebook_tools/check_notebook_navlinks.py (garde 404, source unique
  de l'extraction de liens et de la decouverte : ce tool l'importe au lieu de
  redupliquer sa logique)
- #17093 (chaine QC-Py cassee), #17277 (l'instance corrigee)
"""
import argparse
import datetime
import json
import re
import subprocess
import sys
from collections import defaultdict, deque
from pathlib import Path

# Source unique de l'extraction de liens, de la resolution de cible et de la
# decouverte de notebooks : on importe le garde 404 au lieu de redupliquer sa
# logique (meme convention que son propre `from notebook_walk import SKIP_DIRS`).
# Si ces primitives divergent un jour, les deux gardes divergeraient ensemble --
# ce qui est le comportement recherche.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_notebook_navlinks import (  # noqa: E402
    LINK_PATTERN,
    NOTEBOOKS_ROOT,
    REPO_ROOT,
    _iter_notebooks,
    _resolve_target,
)

BASELINE_PATH = REPO_ROOT / "scripts" / "tests" / "baseline_nb_nav_chain.json"

# Regle de reconnaissance d'un carnet GENERE (artefact). Elle n'est PAS ecrite
# ici : elle vit dans `nav_chain_keys.py`, socle partage du fixer nav-chain
# (mesure du 2026-11-29). On l'importe plutot que de la recopier -- deux
# organes qui recopient la meme regle finissent par diverger (#29329, decision
# du coordinateur du 2026-12-09 : une regle mecanique, ecrite UNE fois).
from nav_chain_keys import ARTIFACT_RE  # noqa: E402

# Version de l'instrument, ecrite dans la provenance du baseline (#22121). A
# incrementer quand la FORME des findings change : un baseline ecrit par une
# version anterieure ne se compare pas a l'identique.
INSTRUMENT_VERSION = "2026-12-09.1"

# Vocabulaire de navigation. Base sur celui de check_notebook_navlinks.py (ou il
# sert a CLASSER un lien casse), **complete par mesure** : il sert ici a decider
# si un lien est une ARETE du graphe, et un mot manquant fabrique un faux
# orphelin. Mesure du 2026-09-21, sur un echantillon de 30 orphelins declares :
# 13 portaient une reference entrante, dont la rangee de nav canonique ecrite
# avec des FLECHES plutot que des chevrons --
#
#     [← MGS-7b LandscapeMultidim](MGS-07b-LandscapeMultidim.ipynb) · [MGS-8 LandscapeExplorer →](MGS-08-LandscapeExplorer.ipynb)
#
# ni « precedent »/« suivant » ni marqueur `Navigation` dans la cellule : la
# rangee etait donc invisible au detecteur. Les fleches sont ajoutees ici.
# Les autres references de l'echantillon sont de la PROSE (un nom de fichier en
# `backticks`) ou des listes « voir aussi » titrees : elles ne sont pas des
# aretes, et ne doivent pas le devenir -- c'est la chaine de navigation qui est
# jugee, pas la simple mention.
NAV_KEYWORDS = (
    "precedent", "précédent", "prec", "préc",
    "suivant", "suivante", "next", "prev",
    "navigation", "index", ">>", "<<",
    "←", "→", "↑", "↓",  # ← → ↑ ↓
)

# Sous-ensemble employe pour scanner la LIGNE ENTIERE (et non le seul texte du
# lien). Mesure du 2026-09-21 : `MGS-10-CenterBias` ecrit sa rangee de nav ainsi
#
#     **Série MetaGeneticSharp** | Précédent : [MGS-9 - Relief Everest](MGS-09-EverestRelief.ipynb) | [↑ Série MGS](README.md)
#
# -- le mot « Précédent » est sur la ligne, HORS du texte du lien, et le texte du
# lien est le titre du voisin. Scanner le seul `text+target` manquait l'arete.
# `index`/`prec`/`préc` sont EXCLUS de ce scan large : trop frequents en prose
# (« l'index de la liste », « precisement ») pour y servir de marqueur.
NAV_LINE_MARKERS = (
    "precedent", "précédent", "suivant", "suivante", "next", "prev",
    "navigation", ">>", "<<",
    "←", "→", "↑", "↓",
)


def _rel(path: Path) -> str:
    """Chemin repo-relatif POSIX (stable cross-OS pour le baseline)."""
    return path.relative_to(REPO_ROOT).as_posix()


def _looks_nav(text: str, target: str, line: str, cell_is_nav: bool) -> bool:
    """True si le lien est une arete de navigation.

    Trois portees, parce que les trois conventions coexistent dans le depot et
    qu'une portee trop etroite fabrique un faux orphelin (mesures du 2026-09-21) :

      1. **le lien** — `[Suivant >>](13-foo.ipynb)` : le mot est dans le texte du
         lien ou dans la cible.
      2. **la ligne** — `**Série MGS** | Précédent : [MGS-9 ...](MGS-09-....ipynb)` :
         le mot est sur la ligne, HORS du lien, et le texte du lien est le titre
         du voisin. Scan restreint a `NAV_LINE_MARKERS`.
      3. **la cellule** — le bloc canonique est une TABLE sous un titre, donc le
         marqueur et les liens sont sur deux lignes differentes :

             ## Navigation
             | [Sudoku-05-PSO](Sudoku-05-PSO-CSharp.ipynb) | | [Sudoku-07-...](...) |

    Ce qui n'est **pas** une arete, volontairement : une mention en prose (nom de
    fichier entre `backticks`), une liste « voir aussi » titree, un lien de
    parite de jumeaux (`| ↔ Python | [Search-03c — LDS (Python)](...)`). Ce sont
    des references, pas la chaine de navigation — c'est la chaine qui est jugee.
    """
    low = f"{text} {target}".lower()
    if any(k in low for k in NAV_KEYWORDS):
        return True
    if any(k in line.lower() for k in NAV_LINE_MARKERS):
        return True
    return cell_is_nav


def nav_edges(nb_path: Path):
    """Aretes sortantes de `nb_path` : les .ipynb cibles de ses liens de nav.

    Retourne une liste de chemins resolus (absolus, dedupliques). Un lien dont
    la cible n'existe pas est **ignore** : c'est un 404, deja le metier de
    check_notebook_navlinks.py, et il ne peut pas etre un noeud du graphe.
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return []
    out = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", [])
        text_lines = src if isinstance(src, str) else "".join(src)
        cell_is_nav = "navigation" in text_lines.lower()
        for line in text_lines.splitlines():
            for m in LINK_PATTERN.finditer(line):
                text, target = m.group(1), m.group(2)
                if not _looks_nav(text, target, line, cell_is_nav):
                    continue
                resolved = _resolve_target(nb_path, target)
                if resolved.suffix.lower() != ".ipynb":
                    continue
                if not resolved.is_file():
                    continue
                out.append(resolved)
    # dedup en preservant l'ordre (determinisme du parcours)
    seen, uniq = set(), []
    for r in out:
        if r not in seen:
            seen.add(r)
            uniq.append(r)
    return uniq


def broken_nav_links(nb_path: Path):
    """Liens de nav d'un notebook dont la cible .ipynb est ABSENTE (404).

    Meme portee trois-niveaux que `_looks_nav` : on ne retourne que les liens
    RECONNUS comme navigation (mot-cle dans le texte, sur la ligne, ou cellule
    `## Navigation`), sinon on confondrait un 404 de prose et un 404 de nav.
    Un lien de prose est deja le metier de check_notebook_navlinks.py.

    Retourne une liste de dicts {text, target} -- un par lien casse.
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return []
    out = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", [])
        text_lines = src if isinstance(src, str) else "".join(src)
        cell_is_nav = "navigation" in text_lines.lower()
        for line in text_lines.splitlines():
            for m in LINK_PATTERN.finditer(line):
                text, target = m.group(1), m.group(2)
                if not _looks_nav(text, target, line, cell_is_nav):
                    continue
                resolved = _resolve_target(nb_path, target)
                if resolved.suffix.lower() != ".ipynb":
                    continue
                if resolved.is_file():
                    continue
                out.append({"text": text, "target": target})
    return out


def scan_broken_nav(notebooks) -> list:
    """Scanne tous les notebooks du set et rapporte les 404 de nav.

    Les liens casses du Z3-08 sweep d'origine (un seul exemple fondateur :
    `Z3-01b-Style-Declaratif-Linq` pointe depuis Z3-08 sans exister dans la
    serie Python) etaient ajustes par un organe dedie Z3-only -- doublon
    structurel de check_notebook_navlinks.py, qui couvrait deja le 404
    universel sans discrimination nav. La discrimination nav est ce qui
    manquait ; elle vit ici.
    """
    findings = []
    for nb in sorted(notebooks, key=_rel):
        for bl in broken_nav_links(nb):
            findings.append({
                "kind": "link_404",
                "notebook": _rel(nb),
                "target": bl["target"],
                "text": bl["text"],
            })
    return findings


# --------------------------------------------------------------------------
# Mode « chaine d'une serie » (item 5 de #20381)
# --------------------------------------------------------------------------
# Le garde 404 verifie que la CIBLE existe ; le graphe d'atteignable verifie
# qu'un lecteur PARVIENT au carnet. Aucun des deux ne dit si la barre de
# navigation pointe vers l'ARRIERE ou vers l'AVANT de l'escalier : c'est
# exactement la reserve de NanoClaw sur #20374 (« le checker nav-links valide
# les cibles, pas la direction du parcours »), et c'est la classe que ce mode
# rend detectable.
#
# Ce mode est **opt-in par serie** : l'ordre pedagogique n'est pas une
# propriete universelle (une serie peut etre lineaire, une autre avoir des
# approfondissements, une autre un capstone), et un garde global would
# rougeir sur des series legitinement non lineaires. L'ordre declare est lu
# dans le README de la serie — c'est la que la serie l'ecrit.

# Marqueurs de direction portes par le TEXTE d'un lien. Les chevrons sont la
# convention de la serie GameTheory (`<< X | Index | Y >>`), les fleches celle
# de MetaGeneticSharp (`[← MGS-7b ...](...)`).
CHAIN_PREV_MARKS = ("<<", "←", "‹")
CHAIN_NEXT_MARKS = (">>", "→", "›")
# Mots de direction. `prec`/`préc` sont ecrits avec leur separateur (`préc `,
# `prec.`) : sans lui, « precisement » serait lu comme un « precedent ».
CHAIN_PREV_WORDS = ("précédent", "precedent", "préc.", "préc ", "prec.", "prec ", "prev")
CHAIN_PREV_PATTERN = re.compile("|".join(re.escape(word) for word in CHAIN_PREV_WORDS))
# Le diagnostic d’entrée unique exige un mot de direction : « preview » et
# « previously » annoncent souvent une illustration ou un rappel de lecture.
ENTRY_PREV_PATTERN = re.compile(r"\b(?:pr[ée]c(?:[ée]dente?s?)?|prev(?:ious)?)\b")
CHAIN_NEXT_WORDS = ("suivant", "suivante", "next")
# Marqueurs de navigation au niveau de la CELLULE : une cellule qui porte l'un
# d'eux est une cellule de navigation, et c'est dans ces cellules que le
# repli positionnel (le mot de direction est sur la ligne, hors du lien) a le
# droit de s'appliquer.
CHAIN_CELL_MARKERS = ("navigation", "nav ", "précédent", "precedent",
                       "suivant", "suivante", "prev", "next")


def _explicit_direction(text: str, prev_pattern=CHAIN_PREV_PATTERN):
    """Direction portee par le texte d'un lien : 'prev', 'next' ou None.

    Un lien sans marqueur de direction n'est PAS une arete de parcours : c'est
    une reference (index, jumeau C#/Python, « voir aussi »). C'est ce qui
    permet de lire un carnet reel sans transformer chaque mention en prose en
    arete.
    """
    low = text.lower()
    for mark in CHAIN_PREV_MARKS:
        if mark in low:
            return "prev"
    for mark in CHAIN_NEXT_MARKS:
        if mark in low:
            return "next"
    if prev_pattern.search(low):
        return "prev"
    for word in CHAIN_NEXT_WORDS:
        if word in low:
            return "next"
    return None


def _line_direction(line: str, pos: int, prev_pattern=CHAIN_PREV_PATTERN):
    """Direction portee par la LIGNE, quand elle ne porte qu'un seul lien.

    Repli positionnel : le mot de direction est avant le lien (« Precedent :
    [X](...) ») ou apres (« [X](...) — Suivant »). Volontairement limite au
    cas a un seul lien : une barre multi-liens (`<< A | Index | B >>`) porte
    ses directions DANS les liens, et un repli positionnel y attribuerait une
    direction arbitraire aux liens sans marqueur (l'index deviendrait un
    « precedent »).
    """
    before, after = line[:pos].lower(), line[pos:].lower()
    if prev_pattern.search(before) or any(m in before for m in CHAIN_PREV_MARKS):
        return "prev"
    if any(w in after for w in CHAIN_NEXT_WORDS) or any(m in after for m in CHAIN_NEXT_MARKS):
        return "next"
    return None


def chain_links(nb_path: Path, *, prev_pattern=CHAIN_PREV_PATTERN):
    """Liens de navigation **directionnels** d'un carnet.

    Portee volontairement plus stricte que `nav_edges` : un lien n'entre dans
    le mode chaine que s'il porte une direction explicite dans son texte
    (`<<`, `>>`, `←`, `→`, « precedent », « suivant »), ou qu'il est pose dans
    une cellule de navigation dont la ligne ne porte qu'un seul lien (repli
    positionnel). Une mention en prose — un lien dont le texte ne porte pas
    de direction — n'est donc jamais lue comme une arete de parcours.

    Retourne une liste de dicts {direction, target, text} ; `target` est le
    chemin resolu (absolu).
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return []
    out = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", [])
        text_lines = src if isinstance(src, str) else "".join(src)
        low = text_lines.lower()
        cell_is_nav = any(m in low for m in CHAIN_CELL_MARKERS)
        for line in text_lines.splitlines():
            matches = list(LINK_PATTERN.finditer(line))
            for m in matches:
                text, target = m.group(1), m.group(2)
                direction = _explicit_direction(text, prev_pattern)
                if direction is None and cell_is_nav and len(matches) == 1:
                    direction = _line_direction(line, m.start(), prev_pattern)
                if direction is None:
                    continue
                resolved = _resolve_target(nb_path, target)
                if resolved.suffix.lower() != ".ipynb":
                    continue
                out.append({"direction": direction, "target": resolved, "text": text})
    return out


def readme_tables(readme_path: Path):
    """Tables markdown d'un README : [{caption, header, rows}].

    `caption` = le dernier titre de niveau precede la table (le titre de la
    section qui la porte) ; `header` = sa ligne d'en-tete ; `rows` = ses
    lignes de donnees (la ligne de separation `|---|` est sautee).
    """
    try:
        text = readme_path.read_text(encoding="utf-8")
    except OSError:
        return []
    tables, cur, caption = [], None, ""
    for raw in text.splitlines():
        line = raw.strip()
        if line.startswith("|"):
            if cur is None:
                cur = {"caption": caption, "header": line, "rows": []}
                continue
            if set(line.replace("|", "").replace(" ", "")) <= set("-:"):
                continue
            cur["rows"].append(line)
            continue
        if cur is not None:
            tables.append(cur)
            cur = None
        if line.startswith("#"):
            caption = line.lstrip("#").strip()
    if cur is not None:
        tables.append(cur)
    return tables


def readme_steps(readme_path: Path, table: dict):
    """Marches declarees par une table de README, dans l'ordre du document.

    Regle : la PREMIERE cible `.ipynb` de la ligne est la marche ; les
    suivantes sont des **jumeaux** (le C# d'une marche Python, la version Lean
    d'une marche Python) et ne comptent pas comme marches — convention ecrite
    dans les README de serie (« Les jumeaux ne comptent pas comme marches »).
    Une marche dont le carnet n'existe pas est quand meme listee : l'absence
    est un finding, pas une raison de reordonner la chaine.
    """
    steps = []
    for row in table["rows"]:
        targets = [m.group(2) for m in LINK_PATTERN.finditer(row)
                   if m.group(2).lower().endswith(".ipynb")]
        if not targets:
            continue
        steps.append({
            "notebook": _resolve_target(readme_path, targets[0]),
            "twins": [_resolve_target(readme_path, target) for target in targets[1:]],
        })
    return steps


def _rel_safe(path: Path) -> str:
    """Chemin repo-relatif quand c'est possible, sinon le chemin absolu."""
    try:
        return path.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return path.as_posix()


def check_series_chain(readme_path: Path, table: dict):
    """Verifie la DIRECTION de la chaine declaree par une table de README.

    Pour chaque paire de marches consecutives (A, B) de l'ordre declare :
      - A doit porter un lien de direction `next` vers B ;
      - B doit porter un lien de direction `prev` vers A.

    Les liens vers l'exterieur de la serie (porte d'entree, capstone, index,
    jumeaux) sont hors perimetre : seule l'adjacence **declaree** est jugee.

    Retourne une liste de findings {kind, notebook, series, expected, found}.
    """
    steps = readme_steps(readme_path, table)
    series = _rel_safe(readme_path.parent)
    findings = []

    def add(kind, nb, expected, found):
        findings.append({
            "kind": kind,
            "notebook": _rel_safe(nb),
            "series": series,
            "expected": _rel_safe(expected) if expected else "",
            "found": [_rel_safe(f) for f in found],
        })

    for i, step in enumerate(steps):
        nb = step["notebook"]
        if not nb.is_file():
            add("chain_step_missing", nb, nb, [])
            continue
        links = chain_links(nb)
        prevs = [l["target"] for l in links if l["direction"] == "prev"]
        nexts = [l["target"] for l in links if l["direction"] == "next"]
        if i > 0:
            expected = steps[i - 1]["notebook"]
            if not prevs:
                add("chain_no_prev", nb, expected, [])
            elif expected not in prevs:
                add("chain_prev_wrong", nb, expected, prevs)
        if i < len(steps) - 1:
            expected = steps[i + 1]["notebook"]
            if not nexts:
                add("chain_no_next", nb, expected, [])
            elif expected not in nexts:
                add("chain_next_wrong", nb, expected, nexts)
    return findings


def run_series_chain(readme_args, table_selector=None):
    """Mode chaine : verifie une ou plusieurs chaines declarees.

    Retourne (report, rc, errors) :
      - rc=0 : toutes les chaines lues sont conformes ;
      - rc=1 : au moins un finding ;
      - rc=2 : erreur d'usage (README introuvable, aucun tableau de carnets,
        tableau absent ou ambigu). Le tableau est **ambigu** quand le README
        expose plusieurs tableaux de carnets et qu'aucun selecteur n'est
        donne : on ne devine pas la table qui declare l'ordre — la table
        « Catalogue » d'un README n'est pas l'ordre de lecture.
    """
    chains, findings, errors = [], [], []
    for raw in readme_args:
        readme = Path(raw)
        if not readme.is_absolute():
            readme = REPO_ROOT / raw
        if not readme.is_file():
            errors.append(f"README introuvable: {raw}")
            continue
        candidates = []
        for tb in readme_tables(readme):
            steps = readme_steps(readme, tb)
            if len(steps) >= 2:
                candidates.append((tb, steps))
        if not candidates:
            errors.append(f"{_rel_safe(readme)} : aucun tableau de carnets (>= 2 marches)")
            continue
        if table_selector:
            sel = table_selector.lower()
            matches = [(tb, st) for tb, st in candidates
                       if sel in tb["caption"].lower() or sel in tb["header"].lower()]
            if not matches:
                listed = ", ".join(f"{tb['caption'][:40]!r} ({len(st)} marches)"
                                   for tb, st in candidates)
                errors.append(f"{_rel_safe(readme)} : aucun tableau ne correspond a "
                              f"{table_selector!r} ; candidats : {listed}")
                continue
            if len(matches) > 1:
                errors.append(f"{_rel_safe(readme)} : {table_selector!r} selectionne "
                              f"{len(matches)} tableaux ; le selecteur doit etre plus precis")
                continue
            chosen = matches[0]
        elif len(candidates) == 1:
            chosen = candidates[0]
        else:
            listed = ", ".join(f"{tb['caption'][:40]!r} ({len(st)} marches)"
                               for tb, st in candidates)
            errors.append(f"{_rel_safe(readme)} : {len(candidates)} tableaux de carnets ; "
                          f"--chain-table est obligatoire (candidats : {listed})")
            continue
        tb, steps = chosen
        found = check_series_chain(readme, tb)
        chains.append({"readme": _rel_safe(readme), "table": tb["caption"],
                       "header": tb["header"],
                       "steps": [_rel_safe(s["notebook"]) for s in steps],
                       "findings": found})
        findings.extend(found)
    rc = 2 if errors else (1 if findings else 0)
    return {"chains": chains, "findings": findings}, rc, errors


def is_artifact(nb_path: Path) -> bool:
    """Vrai si le carnet est un ARTEFACT genere (hors fil pedagogique).

    La regle est celle de `nav_chain_keys.ARTIFACT_RE` (fixer nav-chain,
    mesure du 2026-11-29) : motif de NOM etroit, jamais une liste de noms.
    `03_Structured_Outputs` (carnet de cours) n'est PAS un artefact.
    """
    return ARTIFACT_RE.search(nb_path.stem) is not None


def split_artifacts(notebooks):
    """Separe les carnets generes des carnets du fil pedagogique.

    Retourne (judges, artifacts) : un artefact n'est pas un cran de chaine,
    il n'a donc ni point d'entree ni arête a porter. Il reste PUBLIE
    (`excluded_artifacts`) -- une exclusion comptee, jamais silencieuse.
    """
    judged, artifacts = [], []
    for nb in notebooks:
        (artifacts if is_artifact(nb) else judged).append(nb)
    return judged, artifacts


def build_graph(notebooks):
    """Construit le graphe et indexe les series.

    Retourne (inbound, outbound, series) ou :
      - `inbound[node]`  = ensemble des noeuds pointant vers `node`
      - `outbound[node]` = liste des noeuds pointes par `node`
      - `series[dir]`    = liste triee des noeuds de ce dossier
    Seuls les noeuds de `notebooks` sont des noeuds ; une arete vers un notebook
    hors du set (gitignored, hors perimetre) est ignoree.
    """
    nodes = set(notebooks)
    inbound = defaultdict(set)
    outbound = defaultdict(list)
    for nb in nodes:
        for dst in nav_edges(nb):
            if dst not in nodes:
                continue
            outbound[nb].append(dst)
            inbound[dst].add(nb)
    series = defaultdict(list)
    for nb in nodes:
        series[nb.parent].append(nb)
    return inbound, outbound, series


def _reachable_from(entries, outbound):
    """Noeuds atteignables par parcours en largeur depuis `entries`."""
    seen = set(entries)
    queue = deque(entries)
    while queue:
        node = queue.popleft()
        for nxt in outbound.get(node, ()):
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def analyse(inbound, outbound, series):
    """Applique le jugement par serie. Retourne un dict de rapport.

    Un finding est un couple (kind, key) ou `key` identifie la ligne :
      - `orphan_entry` : notebook sans lien entrant, dans une serie qui en a
        plus d'un (donc : rien ne mene a lui depuis la chaine) ;
      - `independent_chain` : la serie porte au moins un depart de chaine
        (forme mutualisee) qu'aucune entree n'atteint -- composante navigable
        mais deconnectee (#17625). Cle = la serie, un finding par serie ;
      - `unreachable`  : notebook non-entry qu'aucune entree ni depart de
        chaine n'atteint.
    Une serie sans entree (chaine bouclee) est jugee depuis son depart le plus
    couvrant -- jamais declaree saine par defaut.

    Statut d'entree INTRA-SERIE (#19076, option (a), arbitrage coordinateur du
    2026-10-11, c.6114582529). Le statut d'entree d'un carnet ne se perd que
    par un lien entrant venu de SA serie : un lien venu d'une AUTRE serie
    (ancre externe) ne le lui retire plus. Historique : calcule sur le graphe
    global, le statut d'entree etait vole par la premiere ancre externe venue
    (cas fondateur 07-Aspire, #18987, reclasse `unreachable` puis baseline
    realigne option b, PR #19075 ; troisieme occurrence Lean-12b/12c, #20392)
    -- un classement par un lien qui n'appartient pas a la convention de
    navigation de la serie jugee. La reachability reste GLOBALE. La vue
    `externally_anchored` (carnets sans lien entrant INTRA-serie mais pourvus
    d'un lien entrant exterieur, avec leurs sources) reste publiee a titre
    informatif : sous l'option (a), ces carnets sont des entrees de leur
    serie, et l'ancre externe reste une information de lecture.

    Une serie n'est jugee que si elle **exhibe** une convention de navigation,
    c'est-a-dire au moins une arete INTERNE. Sans cela le dossier n'est pas une
    serie navigable (dossier de recherche, de scripts, de brouillons) : le juger
    produirait un finding par notebook, tous faux, et un baseline de bruit.
    L'exclusion est **comptee et publiee** (`not_judged`), jamais silencieuse.
    """
    findings = []
    wrapped = []
    not_judged = []
    per_series = []
    for directory in sorted(series, key=lambda d: _rel(d)):
        members = series[directory]
        if len(members) < 2:
            # Une serie d'un seul notebook n'a pas de chaine a juger.
            not_judged.append({"series": _rel(directory), "notebooks": len(members),
                               "reason": "series_single_notebook"})
            continue
        member_set = set(members)
        internal_edges = sum(1 for nb in members
                             for dst in outbound.get(nb, ()) if dst in member_set)
        if internal_edges == 0:
            not_judged.append({"series": _rel(directory), "notebooks": len(members),
                               "reason": "no_internal_nav_edge"})
            continue
        # Statut d'entree INTRA-SERIE (option (a) de l'arbitrage #19076,
        # tranchee par le coordinateur le 2026-10-11, c.6114582529) : un lien
        # venu d'une AUTRE serie ne retire plus a un carnet son statut
        # d'entree dans la sienne. Le statut d'entree se perd desormais
        # seulement par un lien entrant INTRA-serie ; la reachability, elle,
        # reste calculee sur le graphe GLOBAL (BFS depuis le basis).
        def _has_intra_inbound(nb):
            return any(src in member_set for src in inbound.get(nb, ()))

        entries = sorted((nb for nb in members if not _has_intra_inbound(nb)), key=_rel)
        chain_starts = []
        reach_entries = set()
        if entries:
            reach_entries = _reachable_from(entries, outbound)
            # Departs de chaine (#17625) : non-entrees dont tout inbound vient
            # d'un notebook qu'elles atteignent. Detectees par BFS individuel --
            # le Precedent du 2e vers le 1er est l'exemple type.
            for nb in sorted(members, key=_rel):
                if not _has_intra_inbound(nb):
                    continue
                if inbound.get(nb) <= _reachable_from([nb], outbound):
                    chain_starts.append(nb)
            basis = list(entries) + chain_starts
            reach = _reachable_from(basis, outbound)
        else:
            # Aucun notebook n'est sans lien entrant INTRA-serie : la chaine
            # **boucle** (le « suivant » du dernier pointe le premier). C'est une convention de
            # navigation legitime, pas une serie non jugeable -- la declarer
            # telle laissait 18 series hors du garde. On se juge alors depuis le
            # depart le plus couvrant : si partir de la atteint toute la serie,
            # elle se parcourt en entier quel que soit le point d'entree.
            wrapped.append({"series": _rel(directory), "notebooks": len(members)})
            best = max(sorted(members, key=_rel),
                       key=lambda n: len(_reachable_from([n], outbound) & member_set))
            basis = [best]
            reach = _reachable_from(basis, outbound)
        entry_set = set(basis)
        unreachable = sorted(
            (nb for nb in members if nb not in entry_set and nb not in reach), key=_rel
        )
        # Ancres externes (#19076, informative). `externally_anchored` = carnet
        # sans lien entrant INTRA-serie, pourvu d'au moins un lien entrant
        # exterieur : sous l'option (a) c'est une ENTREE de sa serie, et
        # l'ancre externe reste une information de lecture. Les sources sont
        # publiees -- sans elles la classification serait un constat muet.
        # N'entre pas dans `findings` et ne bouge aucun verdict.
        externally_anchored = []
        for nb in sorted(members, key=_rel):
            sources = inbound.get(nb)
            if not sources or any(src in member_set for src in sources):
                continue
            externally_anchored.append({
                "notebook": _rel(nb),
                "sources": sorted({_rel(src) for src in sources}),
            })
        # Le prédécesseur déclaré par l'unique entrée est un indice de lien
        # retour manquant. Il reste consultatif, hors des clés du baseline.
        entry_predecessors = []
        if len(entries) == 1:
            entry = entries[0]
            entry_predecessors = sorted({
                _rel(link["target"]) for link in chain_links(entry, prev_pattern=ENTRY_PREV_PATTERN)
                if link["direction"] == "prev" and link["target"] in member_set
                and link["target"] != entry
            })
        if len(entries) > 1:
            for nb in entries:
                findings.append({"kind": "orphan_entry", "notebook": _rel(nb),
                                 "series": _rel(directory)})
        # Un depart de chaine qu'aucune entree n'atteint : composante mutualisee
        # deconnectee. Navigable en soi (seeding), mais deconnectee -- rapporte,
        # un finding par serie (la cle baseline est la serie, pas chaque membre).
        # NB : reach_entries couvre deja les departs de chaine rattaches a la
        # partie atteignable (BFS transitif), la condition tient en un test.
        independent_heads = [nb for nb in chain_starts if nb not in reach_entries]
        if independent_heads:
            findings.append({"kind": "independent_chain",
                             "notebook": _rel(directory),
                             "series": _rel(directory)})
        for nb in unreachable:
            findings.append({"kind": "unreachable", "notebook": _rel(nb),
                             "series": _rel(directory)})
        per_series.append({
            "series": _rel(directory),
            "notebooks": len(members),
            "entries": [_rel(nb) for nb in entries],
            "basis": [_rel(nb) for nb in basis],
            "wrapped": not entries,
            "chain_starts": len(chain_starts),
            "independent_chains": len(independent_heads),
            "unreachable": [_rel(nb) for nb in unreachable],
            "externally_anchored": externally_anchored,
            "entry_predecessors": entry_predecessors,
        })
    findings.sort(key=lambda f: (f["kind"], f["notebook"]))
    return {"findings": findings, "wrapped": wrapped,
            "not_judged": not_judged, "series": per_series}


def _finding_keys(report):
    """Cles de baseline : (kind, notebook, identifiant discrimant). Le message
    est du confort, pas la cle. `identifiant` = target pour link_404 (plusieurs
    liens casses possibles par notebook), vide sinon (kind+notebook suffit)."""
    keys = set()
    for f in report["findings"]:
        ident = f.get("target", "")
        keys.add((f["kind"], f["notebook"], ident))
    return keys


def _git_output(*args):
    """Sortie d'une commande git dans le depot, ou None si elle echoue."""
    proc = subprocess.run(
        ["git", *args], cwd=REPO_ROOT, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return None
    return proc.stdout.strip()


def _git_provenance(baseline_path=None):
    """Provenance de l'arbre qui ecrit le baseline (#22121).

    Defaut mesure : `--baseline` n'ecrivait que deux cles, donc une reecriture
    depuis une branche de sujet etait indiscernable d'une re-derivation sur
    `main` -- un finding apparu entre-temps devenait « connu » comme effet de
    bord d'une PR sans rapport (#21696, commit `f42c4e30d10`).

    `dirty` ignore la modification du baseline lui-meme : ecrire ce fichier
    salit l'arbre par construction, ce n'est pas un etat de travail.
    """
    head = _git_output("rev-parse", "HEAD") or ""
    branch = _git_output("rev-parse", "--abbrev-ref", "HEAD") or ""
    origin_main = _git_output("rev-parse", "origin/main") or ""

    own = ""
    if baseline_path is not None:
        try:
            own = Path(baseline_path).resolve().relative_to(REPO_ROOT).as_posix()
        except ValueError:
            own = ""

    status = _git_output("status", "--porcelain") or ""
    dirty = any(
        line[3:].strip() and line[3:].strip() != own
        for line in status.splitlines() if line.strip()
    )

    behind = None
    if head and origin_main:
        raw = _git_output("rev-list", "--count", f"{head}..{origin_main}")
        behind = int(raw) if raw and raw.isdigit() else None

    return {
        "instrument": INSTRUMENT_VERSION,
        "head": head,
        "branch": branch,
        "origin_main": origin_main,
        "behind_origin_main": behind,
        "dirty": dirty,
        "written_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        # Drapeau qui porte le verdict de `--check` : vrai des que la source de
        # l'ecriture n'est pas `main` a jour et propre.
        "non_main": (branch != "main" or dirty
                     or (bool(head) and bool(origin_main) and head != origin_main)),
    }


def _baseline_refusal(provenance, anyway):
    """(code, message) : 0 = ecriture permise, 3 = refusee."""
    if anyway or not provenance.get("non_main"):
        return 0, ""
    lines = [
        "error: --baseline refuse : l'arbre n'est pas `main` propre.",
        f"  HEAD        = {provenance.get('head') or '?'}",
        f"  origin/main = {provenance.get('origin_main') or '?'}",
        f"  branche     = {provenance.get('branch') or '?'}"
        f"   dirty = {str(provenance.get('dirty')).lower()}",
        "  Un baseline ecrit hors de `main` absorbe en silence les findings",
        "  apparus entre-temps (#22121). Re-deriver sur main a jour, ou",
        "  relancer avec --baseline-anyway : la provenance portera alors",
        "  `non_main: true` et --check le dira.",
    ]
    return 3, "\n".join(lines)


def _provenance_verdict(provenance):
    """(code, message) du controle de provenance fait par --check (#22121).

    Distinct d'un finding NEW : ce n'est pas le depot qui a change, c'est la
    source du baseline qui n'est pas comparable. Un baseline sans provenance
    (ecrit avant l'introduction du champ) n'est pas rougi mais signale : le
    rendre rouge bloquerait tout le depot jusqu'a une re-derivation.
    """
    if not provenance:
        return 0, ("WARN: baseline sans provenance (ecrit avant #22121) -- "
                   "le re-deriver sur main propre active le controle.")
    if provenance.get("non_main"):
        return 1, (f"FAIL: baseline ecrit HORS de `main` propre "
                   f"(branche={provenance.get('branch') or '?'}, "
                   f"head={provenance.get('head') or '?'}, "
                   f"origin/main={provenance.get('origin_main') or '?'}, "
                   f"dirty={str(provenance.get('dirty')).lower()}, "
                   f"written_at={provenance.get('written_at') or '?'}). "
                   f"Re-deriver sur main : un baseline ecrit depuis une branche "
                   f"absorbe les findings apparus entre-temps (#22121).")
    return 0, ""


def _write_baseline(report, path=None, provenance=None):
    """Ecrit le baseline (snapshot des findings + provenance de la source)."""
    target = Path(path) if path is not None else BASELINE_PATH
    target.parent.mkdir(parents=True, exist_ok=True)
    snapshot = sorted(report["findings"], key=lambda f: (f["kind"], f["notebook"]))
    payload = {
        "provenance": provenance if provenance is not None else _git_provenance(target),
        "findings": snapshot,
        "wrapped": sorted(report["wrapped"], key=lambda s: s["series"]),
    }
    with open(target, "w", encoding="utf-8", newline="\n") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
        f.write("\n")
    return target


def _load_baseline_document():
    """Charge le document baseline entier, ou None si absent/illisible."""
    if not BASELINE_PATH.is_file():
        return None
    try:
        with open(BASELINE_PATH, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, json.JSONDecodeError):
        return None


def _baseline_provenance():
    """Provenance du baseline commite, ou None (absent, ou ecrit avant #22121)."""
    data = _load_baseline_document()
    if not isinstance(data, dict):
        return None
    prov = data.get("provenance")
    return prov if isinstance(prov, dict) else None


def _load_baseline():
    """Charge les cles du baseline, ou set() si absent/illisible.

    Format-compatible avec les baselines anciens : si un baseline n'a que
    (kind, notebook) on retombe sur cette cle (target vide).
    """
    data = _load_baseline_document()
    if not isinstance(data, dict):
        return set()
    keys = set()
    for f in data.get("findings", []):
        ident = f.get("target", "")
        keys.add((f["kind"], f["notebook"], ident))
    return keys


def _select_report(report, series_filter):
    """Restreint le rapport a un ensemble de series (--family / notebook cible)."""
    if series_filter is None:
        return report
    keep = set(series_filter)
    return {
        "findings": [f for f in report["findings"] if f["series"] in keep],
        "wrapped": [s for s in report["wrapped"] if s["series"] in keep],
        "not_judged": [s for s in report["not_judged"] if s["series"] in keep],
        "series": [s for s in report["series"] if s["series"] in keep],
    }


def _filter_broken_nav(broken_nav, series_filter):
    """Filtre les 404 de nav par serie. `f["notebook"]` est repo-relatif POSIX
    (cf. `scan_broken_nav`) : on calcule la serie en `Path.parent.as_posix()`
    directement, sans repasser par `_rel` (qui lèverait `ValueError` sur un
    chemin deja relatif)."""
    return [f for f in broken_nav
            if Path(f["notebook"]).parent.as_posix() in series_filter]


def _load_diff_files(path):
    """Chemins changes par la PR, repo-relatifs POSIX. Absent/vide = fail-closed."""
    try:
        with open(path, encoding="utf-8") as f:
            return {line.strip() for line in f if line.strip()}
    except OSError:
        return set()


def _changed_since(base):
    """Chemins changes entre `base` et HEAD (`git diff --name-only base...HEAD`).

    Meme diff que le workflow d'origine (`pr_files.txt`). C'est le checker qui
    le calcule a partir de la base, comme les gardes soeurs (`--base` du
    cliquet split-reading, `--diff` de prose-counts) : la voie rapide n'a donc
    pas de jeton de liste a fournir. Git en echec = diff inconnu = ensemble vide,
    fail-closed comme un fichier absent.
    """
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "diff", "--name-only", f"{base}...HEAD"],
        cwd=REPO_ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        print(f"WARN: git diff {base}...HEAD en echec, diff inconnu (fail-closed) : "
              f"{proc.stderr.strip()}", file=sys.stderr)
        return set()
    return {line.strip() for line in proc.stdout.splitlines() if line.strip()}


def _partition_new_by_diff(new, diff):
    """(blocking, warning) sur les NEW findings selon l'imputabilite au diff.

    Imputable = le notebook du finding est dans le diff, OU la serie du
    notebook a son README dans le diff (le README est ce qui declare la
    chaine d'une serie). Diff vide = fail-closed : tout NEW bloque.

    Cas particulier `independent_chain` (re-mesure ai-01 c.5856207624) : la
    cle est le REPERTOIRE de la serie, pas un fichier -- `notebook in diff`
    est donc toujours faux, et `rsplit("/", 1)[0]` designerait le README du
    PARENT. La serie est la cle elle-meme : le constat est imputable des
    qu'un chemin du diff vit sous la serie, ou que SON README y est.
    """
    blocking, warning = [], []
    for key in new:
        kind, notebook, target = key
        if kind == "independent_chain":
            prefix = f"{notebook}/" if notebook else ""
            in_series = any(f.startswith(prefix) for f in diff) if prefix else False
            if not diff or in_series or f"{notebook}/README.md" in diff:
                blocking.append(key)
            else:
                warning.append(key)
            continue
        series_dir = notebook.rsplit("/", 1)[0] if "/" in notebook else ""
        series_readme = f"{series_dir}/README.md" if series_dir else ""
        if not diff or notebook in diff or (series_readme and series_readme in diff):
            blocking.append(key)
        else:
            warning.append(key)
    return blocking, warning


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Verifie que chaque notebook d'une serie est ATTEIGNABLE "
                    "par sa chaine de navigation."
    )
    parser.add_argument("notebook", nargs="?",
                        help="Un notebook : limite le rapport a sa serie (defaut: tout)")
    parser.add_argument("--family", help="Limiter le RAPPORT a une famille (ex. Search, Sudoku)")
    parser.add_argument("--baseline", action="store_true",
                        help="Ecrire le baseline (snapshot des findings actuels). "
                             "Refuse (exit 3) si l'arbre n'est pas `main` propre : "
                             "un baseline ecrit depuis une branche de sujet absorbe "
                             "en silence les findings apparus entre-temps (#22121).")
    parser.add_argument("--baseline-anyway", action="store_true", dest="baseline_anyway",
                        help="Avec --baseline : ecrire meme hors de `main` propre. "
                             "La provenance du payload porte alors `non_main: true`, "
                             "et --check le signale comme un rouge distinct d'un "
                             "finding NEW.")
    parser.add_argument("--check", action="store_true",
                        help="Comparer au baseline ; exit 1 si NEW finding (regression)")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--diff-files", metavar="FILE", dest="diff_files",
                       help="Avec --check : fichier des chemins changes par la PR "
                            "(un par ligne, repo-relatifs POSIX). Seuls les NEW "
                            "findings IMPUTABLES au diff blocquent (notebook du "
                            "diff, ou serie dont le README est touche) ; les autres "
                            "deviennent avertissements. Fichier absent/vide = "
                            "fail-closed : tout NEW blocque (decision c.5854935546).")
    scope.add_argument("--diff-base", metavar="REF", dest="diff_base",
                       help="Avec --check : meme portee que --diff-files, mais le "
                            "diff est calcule ici (`git diff --name-only REF...HEAD`). "
                            "C'est la forme de la voie rapide, qui fournit la base "
                            "via {base_ref}.")
    parser.add_argument("--series-chain", action="append", default=[], metavar="README",
                        help="Mode « chaine d'une serie » : verifie la DIRECTION de "
                             "la chaine declaree par le README de la serie (item 5 "
                             "de #20381). Opt-in : une serie par invocation, "
                             "l'ordre pedagogique n'etant pas universel.")
    parser.add_argument("--chain-table", metavar="SUBSTR",
                        help="Avec --series-chain : selecteur du tableau qui declare "
                             "la chaine (sous-chaine de son titre ou de sa ligne "
                             "d'en-tete). Obligatoire si le README expose plusieurs "
                             "tableaux de carnets : on ne devine pas la table.")
    parser.add_argument("--json", action="store_true", help="Sortie JSON machine-readable")
    parser.add_argument("--quiet", action="store_true", help="Sortie minimale (CI)")
    parser.add_argument("--include-untracked", action="store_true", default=False,
                        help="Inclut les .ipynb sur disque non-tracked par git (legacy)")
    args = parser.parse_args(argv)

    # Mode « chaine d'une serie » : EXCLUSIF. Il repond a une autre question
    # (« la direction du parcours est-elle celle declaree ? ») et son resultat
    # ne doit pas se melanger aux findings d'atteignable d'une serie sans
    # rapport. On sort donc avant le scan global du graphe.
    if args.series_chain:
        report, rc, errors = run_series_chain(args.series_chain, args.chain_table)
        for err in errors:
            print(f"error: {err}", file=sys.stderr)
        if args.json:
            json.dump({"chains": report["chains"], "findings": report["findings"],
                       "errors": errors}, sys.stdout, ensure_ascii=False, indent=2)
            sys.stdout.write("\n")
        elif not args.quiet:
            for ch in report["chains"]:
                print(f"Chaine declaree : {ch['readme']} "
                      f"(table « {ch['table']} », {len(ch['steps'])} marche(s))")
            if report["findings"]:
                print(f"FOUND {len(report['findings'])} finding(s) :")
                for f in report["findings"]:
                    extra = f" -> {f['expected']}" if f["expected"] else ""
                    print(f"  [{f['kind']}] {f['notebook']}{extra}")
            else:
                print("OK : chaque marche declaree porte un lien 'suivant' vers la "
                      "marche suivante, et la suivante un lien 'precedent' vers elle.")
        return rc

    tracked_only = not args.include_untracked

    # Le graphe est TOUJOURS global : l'ensemble des entrees d'une serie depend
    # des liens entrants venus de n'importe ou. --family / notebook ne font que
    # restreindre le RAPPORT, jamais le calcul.
    all_notebooks = list(_iter_notebooks(None, tracked_only=tracked_only))
    if not all_notebooks:
        print("error: aucun notebook trouve sous MyIA.AI.Notebooks/", file=sys.stderr)
        return 2

    # Artefacts generes : hors du fil pedagogique (#29329). Ils sont retires
    # du GRAPHE (donc ni point d'entree, ni arete, ni membre de serie) et
    # PUBLIES. Le scan des 404, lui, les garde : un lien casse dans un fichier
    # du depot reste un lien casse.
    notebooks, artifacts = split_artifacts(all_notebooks)

    # Le filtre est exprime en chemins REPO-RELATIFS POSIX : c'est la cle sous
    # laquelle `analyse` publie ses series. Comparer des Path a ces chaines
    # filtrait silencieusement tout (0 serie jugee, rc=0 -- le pire des verts).
    series_filter = None
    if args.notebook:
        p = Path(args.notebook)
        if not p.is_absolute():
            p = REPO_ROOT / args.notebook
        if not p.is_file():
            print(f"error: notebook introuvable: {args.notebook}", file=sys.stderr)
            return 2
        series_filter = {_rel(p.resolve().parent)}
    elif args.family:
        series_filter = {_rel(nb.parent) for nb in notebooks
                         if nb.relative_to(NOTEBOOKS_ROOT).parts[0] == args.family}
        if not series_filter:
            print(f"error: famille inconnue: {args.family}", file=sys.stderr)
            return 2

    inbound, outbound, series = build_graph(notebooks)
    report = _select_report(analyse(inbound, outbound, series), series_filter)
    # Scan des 404 de nav : s'execute APRES le graphe (les liens casses ne sont
    # pas des noeuds du graphe, mais bien des findings a rapporter). Filtre
    # applique a la selection de rapport comme pour le graphe.
    broken_nav = scan_broken_nav(all_notebooks)
    if series_filter is not None:
        # `f["notebook"]` est déjà repo-relatif POSIX (cf. scan_broken_nav), donc
        # `_rel(Path(...).parent)` appelait `relative_to(REPO_ROOT)` sur un chemin
        # déjà relatif et levait `ValueError` au premier 404 + filtre. On
        # travaille directement sur la chaîne repo-relative.
        broken_nav = _filter_broken_nav(broken_nav, series_filter)
    report["findings"].extend(broken_nav)
    report["findings"].sort(key=lambda f: (f["kind"], f.get("notebook", "")))

    if args.baseline:
        provenance = _git_provenance(BASELINE_PATH)
        refusal_code, refusal_msg = _baseline_refusal(provenance, args.baseline_anyway)
        if refusal_code:
            print(refusal_msg, file=sys.stderr)
            return refusal_code
        path = _write_baseline(report, provenance=provenance)
        print(f"baseline ecrit: {path} ({len(report['findings'])} findings connus, "
              f"{len(report['not_judged'])} dossier(s) non juge(s), "
              f"{len(report['wrapped'])} serie(s) bouclee(s))")
        print(f"  provenance: head={provenance['head'] or '?'} "
              f"branche={provenance['branch'] or '?'} "
              f"dirty={str(provenance['dirty']).lower()} "
              f"non_main={str(provenance['non_main']).lower()}")
        return 0

    if args.check:
        prov_code, prov_msg = _provenance_verdict(_baseline_provenance())
        if prov_code:
            print(prov_msg, file=sys.stderr)
            return prov_code
        if prov_msg and not args.quiet:
            print(prov_msg)
        known = _load_baseline()
        current = _finding_keys(report)
        new = sorted(current - known)
        fixed = sorted(known - current)
        if args.diff_files or args.diff_base:
            # Decision c.5854935546 : la jambe ne rougit que sur un NEW finding
            # IMPUTABLE a la PR — notebook du diff, ou serie dont le README est
            # touche. Un NEW sur un notebook hors diff est un avertissement : il
            # n'est pas le fait de cette PR (typiquement un orphelin ne du merge
            # d'une AUTRE PR entre-temps).
            diff = (_load_diff_files(args.diff_files) if args.diff_files
                    else _changed_since(args.diff_base))
            blocking, warning = _partition_new_by_diff(new, diff)
            if warning and not args.quiet:
                print(f"WARN: {len(warning)} NEW finding(s) hors diff "
                      f"(non imputables a cette PR, ne blocquent pas):")
                for kind, notebook, target in warning:
                    extra = f" -> {target}" if target else ""
                    print(f"  [{kind}] {notebook}{extra}")
            new = blocking
        if new:
            if not args.quiet:
                print(f"FAIL: {len(new)} NEW finding(s) vs baseline"
                      + (" (imputables au diff)" if args.diff_files or args.diff_base else "")
                      + ":")
                for kind, notebook, target in new:
                    extra = f" -> {target}" if target else ""
                    print(f"  [{kind}] {notebook}{extra}")
            return 1
        if fixed and not args.quiet:
            print(f"INFO: {len(fixed)} finding(s) resolus depuis le baseline "
                  f"(mettre le baseline a jour).")
        if not args.quiet:
            print(f"OK: 0 NEW finding vs baseline ({len(current)} connus, "
                  f"{len(notebooks)} notebook(s) au graphe).")
        return 0

    findings = report["findings"]
    excluded = sorted(_rel(nb) for nb in artifacts)
    if args.json:
        json.dump({"total_findings": len(findings),
                   "findings": findings,
                   "wrapped": report["wrapped"],
                   "not_judged": report["not_judged"],
                   "excluded_artifacts": excluded,
                   "series": report["series"],
                   "scanned": len(notebooks)}, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
    elif not args.quiet:
        # Les exclusions sont PUBLIEES, jamais silencieuses : un dossier ecarte
        # faute de convention de navigation n'est pas un dossier sain, et un
        # carnet genere ecarte du fil non plus.
        if excluded:
            print(f"INFO: {len(excluded)} carnet(s) GENERE(s) hors du fil "
                  f"pedagogique (artefacts, exclus du graphe) : "
                  f"{', '.join(excluded[:4])}"
                  f"{' ...' if len(excluded) > 4 else ''}")
        by_reason = defaultdict(int)
        for s in report["not_judged"]:
            by_reason[s["reason"]] += 1
        if by_reason:
            detail = ", ".join(f"{n} {r}" for r, n in sorted(by_reason.items()))
            print(f"INFO: {len(report['not_judged'])} dossier(s) NON juge(s) ({detail}).")
        if report["wrapped"]:
            # Convention « le suivant du dernier pointe le premier » : la serie
            # est jugee quand meme, depuis son depart le plus couvrant.
            print(f"INFO: {len(report['wrapped'])} serie(s) a chaine BOUCLEE "
                  f"(aucune entree ; jugee(s) depuis un depart arbitraire) : "
                  f"{', '.join(s['series'] for s in report['wrapped'][:4])}"
                  f"{' ...' if len(report['wrapped']) > 4 else ''}")
        anchored = [(s["series"], a) for s in report["series"]
                    for a in s.get("externally_anchored", ())]
        if anchored:
            # Vue intra-serie publiee, JAMAIS comptee comme finding : le carnet
            # est l'entree de sa serie pour qui la parcourt, et « atteint » pour
            # le graphe global. L'ecart est la matiere de l'arbitrage #19076.
            print(f"INFO: {len(anchored)} carnet(s) ENTREE(s) DE LEUR SERIE "
                  f"ancree(s) depuis une AUTRE serie (informatif, hors findings "
                  f"-- arbitrage #19076) :")
            for serie, a in anchored[:4]:
                print(f"  {a['notebook']}  <- {', '.join(a['sources'])}"
                      f"  (serie {serie})")
            if len(anchored) > 4:
                print(f"  ... et {len(anchored) - 4} autre(s)")
        for item in report["series"]:
            if item["entry_predecessors"]:
                print(f"INFO: l’entrée unique {item['entries'][0]} n’a aucun lien entrant "
                      f"dans sa série et désigne comme précédent : "
                      f"{', '.join(item['entry_predecessors'])}")
        if not findings:
            print(f"OK: aucun constat bloquant de navigation "
                  f"({len(report['series'])} serie(s) jugee(s), "
                  f"{len(notebooks)} notebook(s) au graphe).")
        else:
            orphan = [f for f in findings if f["kind"] == "orphan_entry"]
            unreach = [f for f in findings if f["kind"] == "unreachable"]
            link_404 = [f for f in findings if f["kind"] == "link_404"]
            print(f"FOUND {len(findings)} finding(s) "
                  f"({len(orphan)} entree(s) orpheline(s), "
                  f"{len(unreach)} notebook(s) inatteignable(s), "
                  f"{len(link_404)} lien(s) de nav casse(s)):")
            for f in findings:
                if f["kind"] == "link_404":
                    print(f"  [link_404] {f['notebook']} -> {f.get('target', '?')}")
                else:
                    print(f"  [{f['kind']}] {f['notebook']}  (serie {f['series']})")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
