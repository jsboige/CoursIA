#!/usr/bin/env python3
"""Generate a comprehensive catalog of all notebooks in CoursIA.

Extends count_notebooks_by_series.py with per-notebook metadata:
path, title, serie, sous-serie, kernel, status, deps, requirements.

Output:
    COURSE_CATALOG.generated.json  — machine-readable
    COURSE_CATALOG.generated.md    — human-readable summary

Usage:
    python generate_catalog.py                      # Generate both files
    python generate_catalog.py --json-only           # JSON only
    python generate_catalog.py --series GenAI        # Single series
    python generate_catalog.py --check               # Report status summary
    python generate_catalog.py --status BROKEN       # Filter by status

Status heuristics (B-2 from #623):
    READY     — outputs present, 0 errors
    DEMO      — outputs present, requires API/GPU/cloud
    RESEARCH  — research/archive/examples path
    BROKEN    — errors in outputs (non-pedagogical)
"""

import argparse
import ast
import datetime as _dt
import json
import re
import subprocess
import sys
import time
import unicodedata
from collections import Counter
from functools import lru_cache
from pathlib import Path
from typing import NamedTuple
from urllib.parse import quote

if __package__:
    from .catalog_technologies import technology_for, technology_summary_lines
    from .curriculum_qualification import load_manifest, qualification_for
else:
    from catalog_technologies import technology_for, technology_summary_lines
    from curriculum_qualification import load_manifest, qualification_for

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
NOTEBOOKS_DIR = REPO_ROOT / "MyIA.AI.Notebooks"

EXCLUDE_ALWAYS = {".ipynb_checkpoints", "obj", "bin", "__pycache__", ".git"}
# ``_archive``/``_archives`` mirror ``archive`` (convention #9535 item 10): the
# pedagogical exclusion below uses a substring match (so ``archive`` already
# catches ``_archive``), but ``_is_research_path`` matches dir names EXACTLY --
# listing them explicitly keeps the RESEARCH STATUS consistent with the count
# exclusion and survives a future refactor of either match strategy.
EXCLUDE_PEDAGOGICAL = {"research", "archive", "_archive", "_archives", "_output", "output", "partner-course", "examples"}
RESEARCH_DIR_KEYWORDS = {"research", "archive", "_archive", "_archives", "examples", "partner-course"}

SERIES_ORDER = [
    "GenAI", "Search", "ML", "SymbolicAI", "QuantConnect",
    "GameTheory", "Sudoku", "Probas", "Physique", "SciencesCalcul", "IIT", "RL",
]
# Pas d'entrée "EPF" : elle listait une série sans répertoire sous
# MyIA.AI.Notebooks/ (mesuré #24994 -- aucun dossier EPF sur main). _serie_order
# ne retient que les séries présentes dans les entrées, l'entrée était donc
# inerte ; OWNER_MAP portait la même clé morte, retirée dans le même geste.

# Keywords indicating special requirements
API_KEYWORDS = {"openai", "anthropic", "api_key", "API_KEY", "bearer", "endpoint", "SemanticKernel"}
GPU_KEYWORDS = {"cuda", "gpu", "torch.device", "ComfyUI", "VRAM"}
CLOUD_KEYWORDS = {"QuantBook", "quantconnect", "qc-api", "lean-cli", "AlgorithmImports", "QCAlgorithm"}
WSL_KEYWORDS = {"wsl", "WSL"}

OWNER_MAP = {
    "GenAI": "po-2025",
    "Search": "po-2025",
    "ML": "po-2023",
    "SymbolicAI": "po-2024",
    "QuantConnect": "po-2026",
    "GameTheory": "po-2024",
    "Sudoku": "po-2023",
    "Probas": "po-2023",
    "IIT": "po-2025",
    "RL": "po-2025",
}
# "Physique" is deliberately absent: the map is per-serie and this one is served
# by three lanes on disjoint sub-trees (Jauge, Numerique, Integrales -- EPIC
# #23161). Naming a single owner would credit one lane for another's notebooks,
# which is exactly what owner_logique feeds (auto-review detection). It stays
# empty until the EPIC names one owner for the whole serie.
# "SciencesCalcul" is absent for the same reason: the serie is founded by a single
# feuille (#28135) whose plis will be served by several lanes over time.


def estimate_duration(cells_code: int, kernel: str, requirements: dict) -> str:
    """Estimate notebook execution duration (heuristic)."""
    if cells_code == 0:
        return "5min"
    is_dotnet = ".net" in kernel.lower() or "c#" in kernel.lower()
    minutes_per_cell = 3 if is_dotnet else 2
    total = max(5, cells_code * minutes_per_cell)
    if requirements.get("requires_gpu") or requirements.get("requires_cloud"):
        total = int(total * 1.5)
    if total >= 120:
        return "2h+"
    if total >= 90:
        return "1h30"
    if total >= 60:
        return "1h"
    if total >= 30:
        return "45min"
    if total >= 15:
        return "30min"
    return "15min"


# --- Consommation de ressources (champ `resource_cost`) ----------------------
#
# Deux couts, mesures separement parce qu'ils ne se substituent pas : ce que
# le notebook coute a EXECUTER, et ce qu'il a coute a PRODUIRE.
#
# Le premier est reellement mesure. 92,5 % du corpus porte des horodatages
# `metadata.execution` ecrits par nbclient/papermill (mesure du 2026-09-21 :
# 1173 notebooks a timing complet, 90 partiel, 102 sans, 1 illisible), d'ou
# des quartiles observes de 2,8 s / 9,4 s / 42,3 s et un maximum a 17 762 s.
# Les seuils ci-dessous sont poses sur cette distribution.
#
# Le second est un PROXY, et il est declare comme tel plutot que maquille en
# chiffre. Sur l'historique COMPLET (2309 notebooks dates, remontant a 2024),
# les revisions se distribuent q1 2 / mediane 4 / q3 11 / p90 27 / p95 35 /
# max 64 -- c'est cette distribution qui fixe les seuils ci-dessous. Les
# auteurs distincts, eux, ne discriminent presque rien (mediane 1, max 4) :
# ils sont rendus, ils ne classent pas.
#
# Ce que le proxy ne voit pas, et qu'il ne faut pas lui faire dire : le
# squash-merge ecrase chaque PR en un commit, donc `revisions` compte les PRs,
# pas les cycles ; et ni les cycles d'agent sans commit, ni les tokens brules,
# ni le temps humain n'y figurent. Il separe « ecrit une fois, jamais
# revisite » de « retravaille des dizaines de fois », et rien de plus fin.
#
# Ce que le champ NE mesure pas, et qu'il ne faut pas lui faire dire :
# le temps de paroi d'un appel d'API est de la latence reseau, pas le calcul
# brule a l'autre bout. Un notebook `requires_api` classe LIGHT est leger
# **pour cette machine**, pas pour le monde. C'est pourquoi `external` est
# rendu a cote de la classe sans la corriger : corriger la classe fabriquerait
# un chiffre que rien ne mesure.
EXEC_COST_THRESHOLDS_SECONDS = ((60.0, "LIGHT"), (600.0, "MODERATE"),
                                (3600.0, "HEAVY"))
CREATION_COST_THRESHOLDS_REVISIONS = ((2, "LIGHT"), (11, "MODERATE"),
                                      (34, "HEAVY"))

# Bornes de plausibilite d'une cellule : un ecart negatif (horloge qui recule,
# horodatage forge) ou superieur a 10 h n'est pas une mesure, c'est un artefact.
# Il est ecarte du total et decompte de la couverture -- jamais additionne.
CELL_SECONDS_MAX = 36000.0


def _cell_seconds(cell: dict) -> float | None:
    """Duree mesuree d'une cellule, ou None si elle n'est pas mesurable."""
    execution = (cell.get("metadata") or {}).get("execution") or {}
    start = execution.get("iopub.execute_input") or execution.get("iopub.status.busy")
    end = execution.get("shell.execute_reply") or execution.get("iopub.status.idle")
    if not start or not end:
        return None
    try:
        began = _dt.datetime.fromisoformat(str(start).replace("Z", "+00:00"))
        ended = _dt.datetime.fromisoformat(str(end).replace("Z", "+00:00"))
    except (ValueError, TypeError):
        return None
    seconds = (ended - began).total_seconds()
    if seconds < 0 or seconds > CELL_SECONDS_MAX:
        return None
    return seconds


def measure_execution_cost(code_cells: list, requirements: dict) -> dict:
    """Cout d'execution mesure sur les horodatages des cellules.

    `coverage` dit sur quoi la mesure porte, et la classe en depend : un
    notebook qu'on n'a pas pu chronometrer rend **UNKNOWN**, jamais LIGHT --
    une absence de mesure n'est pas une mesure a zero, et le rendre leger
    ferait passer pour bon marche ce qu'on n'a pas ouvert.
    """
    timed = [d for d in (_cell_seconds(c) for c in code_cells) if d is not None]
    external = [name for name, key in (("api", "requires_api"), ("gpu", "requires_gpu"),
                                       ("cloud", "requires_cloud"), ("wsl", "requires_wsl"))
                if requirements.get(key)]
    if not code_cells:
        coverage = "NONE"
    elif not timed:
        coverage = "NONE"
    elif len(timed) < len(code_cells):
        coverage = "PARTIAL"
    else:
        coverage = "FULL"

    if coverage == "NONE":
        cost_class = "UNKNOWN"
        wall = None
    else:
        wall = round(sum(timed), 1)
        cost_class = "VERY_HEAVY"
        for ceiling, name in EXEC_COST_THRESHOLDS_SECONDS:
            if wall < ceiling:
                cost_class = name
                break
    return {
        "class": cost_class,
        "wall_seconds": wall,
        "cells_timed": len(timed),
        "cells_code": len(code_cells),
        "coverage": coverage,
        "external": external,
    }


def classify_creation_cost(git_meta_entry: dict | None) -> dict:
    """Proxy du cout de production, derive de l'historique git.

    Voir le commentaire de section : proxy faible et assume. Sans historique,
    la classe est **UNKNOWN** -- un notebook dont on ignore l'histoire n'est
    pas un notebook bon marche.
    """
    gm = git_meta_entry or {}
    revisions = gm.get("revisions")
    if not revisions:
        return {"class": "UNKNOWN", "history": "ABSENT", "revisions": None,
                "authors": None, "first_commit": "", "span_days": None}
    if gm.get("history_truncated", True):
        # Les comptes restent rendus -- ils sont vrais pour la fenetre -- mais
        # la CLASSE refuse de naitre d'un horizon, et `first_commit` est tu :
        # sur un clone coupe c'est la date de coupe, pas une date de creation,
        # et la publier fabriquerait l'age qu'on pretend mesurer.
        return {"class": "UNKNOWN", "history": "TRUNCATED",
                "revisions": revisions, "authors": gm.get("authors"),
                "first_commit": "", "span_days": None}
    if gm.get("history_unresolved_rename", False):
        # Le carnet porte un nom nouveau, son histoire est sous un nom
        # ancien, et rien n'etablit le lien (absent du registre des
        # renommages, et pas un renommage exact que git aurait vu) : la
        # chaine n'est pas fermee. La date de premiere revision sous le nom
        # nouveau est la date du RENOUSSAGE, pas une date de creation --
        # elle est tuee comme sur un clone coupe, sinon le catalogue
        # fabriquerait l'age qu'il pretend mesurer.
        return {"class": "UNKNOWN", "history": "UNRESOLVED_RENAME",
                "revisions": revisions, "authors": gm.get("authors"),
                "first_commit": "", "span_days": None}
    cost_class = "VERY_HEAVY"
    for ceiling, name in CREATION_COST_THRESHOLDS_REVISIONS:
        if revisions <= ceiling:
            cost_class = name
            break
    first, last = gm.get("first_commit", ""), gm.get("last_validation", "")
    span = None
    if first and last:
        try:
            span = (_dt.date.fromisoformat(last) - _dt.date.fromisoformat(first)).days
        except ValueError:
            span = None
    return {
        "class": cost_class,
        "history": "COMPLETE",
        "revisions": revisions,
        "authors": gm.get("authors"),
        "first_commit": first,
        "span_days": span,
    }


# Plafond mesure, pas devine. Sur le pool `[self-hosted, coursia-ephemeral,
# coursia-linux]` qui publie le catalogue (checkout `fetch-depth: 0`), sept runs
# du 2026-09-13 rendent ce step entre 10 s et 64 s. Les trois runs sous 25 s
# impriment `Preserved curated fields ... for 1 entries` (sain) ; les trois a
# 40 s et plus impriment `... for 1094 entries` (degrade) -- ils ont brule
# 30 s dans le delai, obtenu {} en silence, et publie un catalogue ou
# `scientific_review` vaut UNREVIEWED partout. C'est #14831.
#
# `git log` ayant ete TUE a 30 s, ce qu'il lui fallait reellement n'a jamais ete
# observe : le plafond est donc releve genereusement plutot qu'ajuste au plus
# juste. L'echec bruyant ci-dessous reste la vraie garantie -- si meme ce plafond
# se revelait insuffisant, la generation s'arrete en le disant au lieu de
# publier un catalogue faux en concluant `success`.
GIT_LOG_TIMEOUT_SECONDS = 180

# Detection de renommages : EXACTEMENT identique au contenu.
#
# Le checkout de `catalog-cron.yml` est un clone PARTIEL (`actions/checkout@v4`
# avec `filter: blob:none`) : le contenu des blobs est absent du runner et
# recupere a la demande depuis le remote promisor. Or la detection de
# renommages par defaut compare le CONTENU des blobs (similarite) -- la passe
# `git log --name-only` devenait donc une commande liee au RESEAU, chaque blob
# candidat etant recupere sur le fil. Le cout suivait la bande passante du
# runner, pas son CPU, son disque ni son overlayfs : d'ou le facteur 50 mesure
# entre runners (3,6 s -> 149 s) et le depassement de la borne de 180 s du
# 2026-11-02 (#24230).
#
# Mesure du 2026-11-02, meme conteneur, meme overlayfs, meme disque, reseau
# injoignable :
#   defaut        -> rc=128 en 44 s ("fatal: could not fetch <sha> from promisor remote")
#   -M100%       -> rc=0  en  2 s
#   --no-renames -> rc=0  en  2 s
# Cote clone local, `GIT_NO_LAZY_FETCH=1` : defaut 6 s / -M100% 1 s / --no-renames 2 s.
#
# `-M100%` garde la detection de renommages mais la restreint aux renommages
# EXACTS (OID de blob identique), que les objets d'arbre repondent sans aucun
# contenu de blob : la commande est donc hors-ligne et deterministe.
#
# Le choix de la variante est fait sur la SEMANTIQUE PUBLIEE, pas sur la
# vitesse : comparees a travers le parseur de production sur les 1746 carnets
# suivis, les deux variantes sans renommages different du comportement
# actuel sur 10 carnets (`--no-renames`) et sur 5 (famille `--diff-filter=AM`),
# la ou `-M100%` n'en differt qu'UN -- et cette difference est une
# CORRECTION (voir le body de la PR).
GIT_LOG_RENAME_FLAG = "-M100%"

# Restreindre l'historique aux notebooks : c'est le seul sous-arbre que le
# parser ci-dessous retient, et 40 % de la sortie de `git log` n'en releve pas.
# Equivalence verifiee en passant les deux sorties par ce meme parser
# (1335 notebooks dates de part et d'autre, aucune cle et aucun champ divergents,
# 1,0 Mo -> 0,6 Mo). Allegement sur -- gain de temps NON demontre : en local les
# deux formes mesurent 0,45 s contre 0,48 s, soit rien. Le remede de #14831 est
# le plafond ci-dessus, pas cette ligne.
GIT_LOG_PATHSPEC = "MyIA.AI.Notebooks"


class GitMetadataUnavailable(RuntimeError):
    """Raised when ``git log`` could not produce notebook history.

    Returning ``{}`` instead is indistinguishable from "no notebook has any
    history". That silence is the defect of #14831: every ``last_validator``
    reads falsy, ``classify_scientific_review`` can open no gate and falls
    through to UNREVIEWED, and ``_merge_curated_fields`` then restores
    ``last_validation``/``last_validator`` from ``origin/main`` -- the two
    fields that would have exposed the failure -- while ``scientific_review``,
    absent from ``CURATED_GIT_FIELDS``, passes through untouched. The run
    concludes ``success`` and publishes a catalog that is green and wrong.
    """


def shallow_boundaries() -> set[str] | None:
    """SHA des commits ou l'historique local est GREFFE (clone shallow).

    Determinant pour le cout de creation : au bord d'une greffe, `revisions`
    ne compte pas les revisions d'un notebook, il compte celles **tombees dans
    la fenetre du clone**. Mesure du 2026-09-21 sur le meme depot, avant et
    apres approfondissement : la fenetre coupee au 2026-08-25 donnait une
    mediane de 3 revisions pour un maximum de 13 ; l'historique complet donne
    une mediane de 4, un q3 de 11, un p95 de 35 et un maximum de 64. Publier
    les premiers chiffres comme un cout de production, c'est publier la
    largeur du clone.

    Pourquoi pas `git rev-parse --is-shallow-repository` : il repond pour le
    DEPOT, pas pour les notebooks. Mesure sur ce meme depot approfondi -- il
    rend `true` a cause de six greffes residuelles dont **aucune** n'est dans
    l'historique de `MyIA.AI.Notebooks`, dont le plus vieux commit remonte a
    2024 et porte un parent. S'y fier rendrait UNKNOWN partout precisement la
    ou le champ fonctionne.

    Rend None si la question n'a pas pu etre posee -- et l'appelant traite
    None comme « coupe », jamais comme « complet ».
    """
    try:
        result = subprocess.run(
            ["git", "rev-parse", "--git-common-dir"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            cwd=str(REPO_ROOT), timeout=30,
        )
    except (subprocess.SubprocessError, OSError):
        return None
    if result.returncode != 0:
        return None
    common = Path(result.stdout.strip())
    if not common.is_absolute():
        common = REPO_ROOT / common
    marker = common / "shallow"
    if not marker.exists():
        return set()            # aucune greffe : historique complet
    try:
        return {line.strip() for line in marker.read_text(encoding="utf-8").splitlines()
                if line.strip()}
    except OSError:
        return None


def _parse_name_status(stdout: str) -> list[dict]:
    """Decoupe la sortie `git log --name-status` en commits.

    Chaque commit porte ses chemins par statut : `added`, `modified`,
    `deleted`, et `renames` (couples ancien -> nouveau). `--name-status` est ce
    qui rend le renommage EXACT visible : `--name-only` ne rendait que le nom
    nouveau, et l'ancien historique etait perdu (#25865).

    La sortie est lue telle quelle, sans lecture de blob : c'est la propriete
    qui permet a la passe de tourner sur le clone PARTIEL du catalogue
    (#24230).
    """
    commits: list[dict] = []
    current: dict | None = None
    for line in stdout.split("\n"):
        if line.startswith("COMMIT:"):
            parts = line[7:].split("|", 3)
            if len(parts) >= 4:
                current = {
                    "sha": parts[0],
                    "date": parts[1][:10],
                    "email": parts[2],
                    "subject": parts[3],
                    "added": [],
                    "modified": [],
                    "deleted": [],
                    "renames": [],
                }
                commits.append(current)
            else:
                current = None
            continue
        if current is None or not line.strip():
            continue
        parts = line.split("\t")
        status = parts[0].strip()
        if status.startswith("R") and len(parts) >= 3:
            current["renames"].append((parts[1].strip(), parts[2].strip()))
        elif status == "A" and len(parts) >= 2:
            current["added"].append(parts[1].strip())
        elif status == "D" and len(parts) >= 2:
            current["deleted"].append(parts[1].strip())
        elif status in ("M", "T") and len(parts) >= 2:
            current["modified"].append(parts[1].strip())
    return commits


def _load_rename_ledger_rows(repo_root: Path) -> list[tuple[str, str, str]]:
    """Les lignes du registre des renommages : (ancien, nouveau, date).

    `docs/reference/rename-ledger.tsv` est un historique partage, appendu par
    plusieurs branches : son en-tete peut apparaitre plus d'une fois dans le
    fichier (mesure du 2026-11-11, #16231). Il est donc reconnu par sa FORME
    -- les deux premieres colonnes valent `ancien` et `nouveau` -- et non par
    sa position.

    Les chemins sont relatifs a la racine du depot, comme ceux que rend
    `git log`. Un registre absent ou illisible rend une liste vide : la passe
    reste alors celle d'avant, jamais une table a moitie lue.
    """
    path = repo_root / "docs" / "reference" / "rename-ledger.tsv"
    lignes: list[tuple[str, str, str]] = []
    try:
        text = path.read_text(encoding="utf-8")
    except OSError:
        return lignes
    for line in text.splitlines():
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        old, new = parts[0].strip(), parts[1].strip()
        if not old or not new:
            continue
        if old == "ancien" and new == "nouveau":
            continue                      # en-tete, ou qu'il soit dans le fichier
        date = parts[2].strip() if len(parts) > 2 else ""
        lignes.append((old, new, date))
    return lignes


def _load_rename_ledger(repo_root: Path) -> dict[str, str]:
    """Table d'alias `ancien` -> `nouveau`, lue dans le registre des renommages.

    Voir `_load_rename_ledger_rows` pour la lecture du registre.
    """
    return {old: new for old, new, _ in _load_rename_ledger_rows(repo_root)}


class _AliasEdge(NamedTuple):
    """Une arete de renommage, datee et ordonnee.

    `order` situe l'arete parmi celles de MEME date : une ligne du registre
    prend sa position dans le fichier (>= 0), un renommage vu par git prend
    `-1 - index` -- le commit le plus recent est a l'index 0, donc au plus
    grand rang. Sans cet ordre, deux aretes du meme jour resteraient
    indiscernables : l'echange de noms `App-17` du 2026-11-10 en porte deux,
    et c'est leur ordre qui dit laquelle a vide quel nom (#26198).
    """

    name: str
    date: str
    order: int


# Rang d'un evenement sans ordre connu : plus petit que tout ce que produisent
# les deux sources. `-1` ne suffirait pas -- un renommage git porte
# `-1 - index`, donc un rang d'autant plus petit que le commit est ancien, et
# une arete du meme jour qu'une entree se lirait comme ANTERIEURE a elle.
_ORDRE_MIN = -(10 ** 9)


def _alias_edges(commits: list[dict]) -> dict[str, _AliasEdge]:
    """La table d'alias, chaque arete portant sa date et son rang.

    Memes sources et meme priorite que `_alias_table` -- registre d'abord,
    puis renommages EXACTS vus par git (`R100`) -- pour que les deux tables
    portent exactement les memes cles.

    Une seule arete par nom, la plus recente, comme la table plate. En garder
    plusieurs ferait boucler les renommages aller-retour : un carnet sorti
    puis revenu au meme nom (`fort-boyard-chsarp.ipynb`, 2026-01-19 puis
    2026-01-22) rendrait une chaine qui repasse par un nom deja visite, donc
    `None`, donc l'historique perdu. Une arete unique rend la chaine
    fonctionnelle : elle ne peut pas se mordre la queue.
    """
    edges: dict[str, _AliasEdge] = {}
    for order, (old, new, date) in enumerate(_load_rename_ledger_rows(REPO_ROOT)):
        edges[old] = _AliasEdge(new, date, order)
    for index, commit in enumerate(commits):
        for old, new in commit["renames"]:
            if old.endswith(".ipynb") and new.endswith(".ipynb"):
                edges.setdefault(old, _AliasEdge(new, commit["date"], -1 - index))
    return edges


def _ledger_exits() -> dict[str, list[str]]:
    """Les dates ou le registre fait SORTIR un chemin.

    Une ligne `B -> C` datee dit que `B` a ete vide a cette date : elle ferme
    l'incarnation de `B` a compter de la, meme quand git n'y voit qu'un `M`
    -- c'est le cas d'un nom reste en place et pourtant vide, puis repris par
    un autre contenu (#26198). Toutes les lignes comptent, y compris celles
    qu'une ligne plus recente du meme chemin a supplantees dans la table
    d'alias : c'est la sortie qui ferme l'incarnation, pas la destination.
    """
    exits: dict[str, list[str]] = {}
    for old, _new, date in _load_rename_ledger_rows(REPO_ROOT):
        if date:
            exits.setdefault(old, []).append(date)
    return exits


def _is_posterior(mark: tuple[str, int], since: tuple[str, int]) -> bool:
    """L'arete datee `mark` est-elle posterieure a l'entree datee `since` ?

    Une date manquante d'un cote ou de l'autre ne permet pas d'ordonner les
    deux evenements : l'arete s'applique alors, comme avant #26198. C'est le
    seul choix qui ne perde pas d'historique quand la source ne date pas ce
    qu'elle declare.
    """
    date, order = mark
    since_date, since_order = since
    if not date or not since_date:
        return True
    if date != since_date:
        return date > since_date
    return order > since_order


def _next_edge(
    path: str,
    aliases: dict[str, str],
    edges: dict[str, _AliasEdge] | None,
    since: tuple[str, int],
) -> _AliasEdge | None:
    """L'arete qui s'applique a une chaine entree dans `path` au moment `since`.

    Sans `edges` (audit, appel d'avant #26198), la table plate fait foi : le
    successeur declare, sans borne temporelle.

    Avec `edges`, une arete ANTERIEURE a l'entree ne s'applique pas : elle
    appartient a une incarnation precedente du meme nom -- un autre contenu a
    emprunte ce chemin, l'a vide en partant, et l'historique de ce contenu ne
    doit pas suivre celui qui l'a remplace (#26198).

    Le veto est le SEUL role de la date. Choisir parmi plusieurs aretes serait
    une erreur : sur un renommage aller-retour, la plus ancienne des aretes
    posterieures ramene a un nom deja parcouru, et la chaine se declare
    cyclique alors qu'elle est simplement revenue sur ses pas.
    """
    edge = edges.get(path) if edges is not None else None
    if edge is not None:
        return edge if _is_posterior((edge.date, edge.order), since) else None
    suivant = aliases.get(path)
    return None if suivant is None else _AliasEdge(suivant, "", _ORDRE_MIN)


def _resolve_current_path(
    path: str,
    aliases: dict[str, str],
    alive: set[str],
    edges: dict[str, _AliasEdge] | None = None,
    entry: tuple[str, int] | None = None,
) -> str | None:
    """Chemin courant d'un chemin historique, a travers les renommages.

    `aliases` relie un chemin a son successeur ; `alive` porte les chemins qui
    existent encore. La chaine est suivie jusqu'a son bout -- un maillon
    intermediaire a disparu, ca ne rompt pas la chaine, c'est son dernier
    maillon qui compte. Le resultat est le DERNIER maillon vivant : c'est le
    nom que porte aujourd'hui le carnet.

    `edges` et `entry` rendent la resolution TEMPORELLE : une arete ne
    s'applique qu'a une chaine entree AVANT elle. Sans eux, la table plate
    reste celle d'avant #26198 -- l'audit et les appelants existants gardent
    leur comportement.

    La resolution s'arrete sur un CYCLE -- le registre est un graphe, pas une
    liste -- et rend alors None plutot qu'un chemin invente.
    """
    seen = {path}
    chain = [path]
    current = path
    since = entry or ("", _ORDRE_MIN)
    while True:
        edge = _next_edge(current, aliases, edges, since)
        if edge is None:
            break
        if edge.name in seen:
            return None                  # chaine ambigue : on ne devine pas
        seen.add(edge.name)
        chain.append(edge.name)
        current = edge.name
        since = (edge.date, edge.order)
    for node in reversed(chain):
        if node in alive:
            return node
    return path


def _rename_chain(path: str, aliases_ci: dict[str, str]) -> list[str]:
    """Les noms successifs d'un chemin, registre compris.

    La table est indexee SANS CASSE : le depot ecrit `-Csharp` et `-CSharp`
    pour deux noms distincts, et c'est le second qui porte l'historique du
    premier. Une chaine s'arrete sur un cycle -- le registre est un graphe --
    plutot que de boucler.
    """
    chain = [path]
    vus = {path.lower()}
    current = path
    while current.lower() in aliases_ci:
        suivant = aliases_ci[current.lower()]
        if suivant.lower() in vus:
            break
        vus.add(suivant.lower())
        chain.append(suivant)
        current = suivant
    return chain


def _run_git_log() -> tuple[list[dict], float]:
    """`git log` du depot, decoupe en commits. Leve `GitMetadataUnavailable`.

    La passe rend `--name-status` : c'est ce qui rend le renommage EXACT
    visible (`R100`, compare par OID, sans lecture de blob). `--name-only` ne
    rendait que le nom nouveau, et l'historique anterieur etait perdu (#25865).
    """
    started = time.monotonic()
    try:
        result = subprocess.run(
            [
                "git", "-c", "core.quotePath=false", "log", GIT_LOG_RENAME_FLAG,
                "--name-status", "--format=COMMIT:%H|%ai|%ae|%s",
                "--", GIT_LOG_PATHSPEC,
            ],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            cwd=str(REPO_ROOT), timeout=GIT_LOG_TIMEOUT_SECONDS,
        )
    except subprocess.TimeoutExpired as exc:
        raise GitMetadataUnavailable(
            f"'git log' a depasse le delai de {GIT_LOG_TIMEOUT_SECONDS}s "
            f"(cwd={REPO_ROOT})"
        ) from exc
    except FileNotFoundError as exc:
        raise GitMetadataUnavailable(
            f"executable 'git' introuvable (cwd={REPO_ROOT})"
        ) from exc

    elapsed = time.monotonic() - started
    if result.returncode != 0:
        stderr = (result.stderr or "").strip().replace("\n", " | ")[:500]
        raise GitMetadataUnavailable(
            f"'git log' a rendu rc={result.returncode} en {elapsed:.1f}s "
            f"(cwd={REPO_ROOT}) -- stderr: {stderr or '(vide)'}"
        )
    return _parse_name_status(result.stdout), elapsed


def audit_rename_reconnection() -> dict:
    """Compte les carnets dont l'historique reste coupe par un renommage.

    Deux mesures sur les memes cibles (les carnets du registre qui existent
    encore) :

    - **AVANT** : premiere revision sous le CHEMIN COURANT seul -- l'historique
      anterieur au renommage est hors de portee ;
    - **APRES** : premiere revision une fois l'historique raccorde a travers
      les renommages connus.

    Un carnet est coupe quand sa premiere revision est POSTERIEURE ou egale a
    la date du renommage : la date mesuree est alors celle du renommage, pas
    une date de creation.

    La fonction rend aussi les renommages que rien n'explique, et ceux qui ne
    sont rattaches a aucun carnet actuel (orphelins).
    """
    commits, _ = _run_git_log()
    prefix = f"{GIT_LOG_PATHSPEC}/"

    # Les cibles du registre : chemin nouveau -> date du renommage le plus
    # ancien qui y aboutit (une chaine de renommages a plusieurs dates).
    dates_renommage: dict[str, str] = {}
    for _ancien, nouveau, date in _load_rename_ledger_rows(REPO_ROOT):
        if not nouveau.startswith(prefix):
            continue
        rel = nouveau[len(prefix):]
        if rel not in dates_renommage or (date and date < dates_renommage[rel]):
            dates_renommage[rel] = date

    # L'historique BRUT : premiere revision de chaque chemin, sans raccord.
    # `git log` rend du plus recent au plus ancien : la date retenue est
    # la PLUS ANCIENNE -- celle que le catalogue annoncait avant le raccord.
    premiere_brute: dict[str, str] = {}
    for commit in commits:
        for path in commit["added"] + commit["modified"]:
            if not path.startswith(prefix) or not path.endswith(".ipynb"):
                continue
            rel = path[len(prefix):]
            if rel not in premiere_brute or commit["date"] < premiere_brute[rel]:
                premiere_brute[rel] = commit["date"]
        for old, new in commit["renames"]:
            # `--name-status` ne rend qu'une ligne `R` pour un renommage :
            # les DEUX noms doivent etre remis dans l'historique brut,
            # sinon le nom nouveau y serait absent.
            for chemin in (old, new):
                if not chemin.startswith(prefix) or not chemin.endswith(".ipynb"):
                    continue
                rel = chemin[len(prefix):]
                if rel not in premiere_brute or commit["date"] < premiere_brute[rel]:
                    premiere_brute[rel] = commit["date"]

    metadata = build_git_metadata()

    avant = apres = sans_revision = 0
    for rel, date_renommage in dates_renommage.items():
        if rel not in premiere_brute:
            sans_revision += 1
            continue
        if date_renommage and premiere_brute[rel] >= date_renommage:
            avant += 1
        entry = metadata.get(rel)
        if entry is None:
            continue
        if date_renommage and entry.get("first_commit", "") >= date_renommage:
            apres += 1

    aliases = _alias_table(commits)
    alive = _alive_paths(commits)
    rattachements, orphelins = _unresolved_renames(commits, aliases, alive)
    return {
        "cibles": len(dates_renommage),
        "avant": avant,
        "apres": apres,
        "sans_revision": sans_revision,
        "non_raccordes": sorted(rattachements),
        "orphelins": sorted(orphelins),
    }



def _alias_table(commits: list[dict]) -> dict[str, str]:
    """La table des renommages connus : registre + renommages exacts vus par git.

    Ce sont deux tables de chemins, jamais des lectures de blob : la passe
    reste jouable sur le clone PARTIEL du catalogue (#24230).
    """
    aliases = _load_rename_ledger(REPO_ROOT)
    for commit in commits:
        for old, new in commit["renames"]:
            if old.endswith(".ipynb") and new.endswith(".ipynb"):
                aliases.setdefault(old, new)
    return aliases


def _alive_paths(commits: list[dict]) -> set[str]:
    """Les chemins qui existent encore.

    `git log` rend du plus recent au plus ancien : le PREMIER statut vu pour
    un chemin est donc son statut actuel. Un chemin renomme n'existe plus sous
    son ancien nom (`R`), un chemin supprime non plus (`D`) ; `A` et `M` sont
    les statuts d'un chemin vivant.
    """
    statut: dict[str, str] = {}
    for commit in commits:
        for old, new in commit["renames"]:
            statut.setdefault(old, "R")
            statut.setdefault(new, "A")
        for path in commit["added"]:
            statut.setdefault(path, "A")
        for path in commit["modified"]:
            statut.setdefault(path, "M")
        for path in commit["deleted"]:
            statut.setdefault(path, "D")
    return {path for path, code in statut.items() if code in ("A", "M")}


def _unresolved_renames(
    commits: list[dict], aliases: dict[str, str], alive: set[str],
) -> tuple[dict[str, str], set[str]]:
    """Les renommages que rien n'explique.

    Un ajout est EXPLIQUE quand la chaine d'un fichier supprime dans le meme
    commit passe par son nom : le renommage est connu, meme si la chaine
    continue apres (deplacement ulterieur dans un sous-dossier). Un ajout non
    explique n'est signale que si son nom prolonge un nom supprime dans le
    meme dossier -- meme famille que le renommage du depot : meme dossier,
    nom nouveau = nom ancien + suffixe. La comparaison des noms est insensible
    a la casse (`-Csharp` et `-CSharp` sont deux noms distincts, mais la
    difference n'est qu'une capitalisation) ; l'egalite, elle, est exacte --
    un nom qui ne differe que par sa casse reste un renommage a signaler.

    Rend (rattachements, orphelins) :
    - rattachements : chemin courant du carnet -> chemin historique non
      explique ; le drapeau va sur l'entree du catalogue ;
    - orphelins : les renommages non expliques dont AUCUN carnet actuel n'est
      identifiable -- le registre ne dit pas par quel nom il a ete renomme.
    """
    aliases_ci = {k.lower(): v for k, v in aliases.items()}
    non_resolus: set[str] = set()
    for commit in commits:
        ajoutes = [p for p in commit["added"] if p.endswith(".ipynb")]
        supprimes = [p for p in commit["deleted"] if p.endswith(".ipynb")]
        for neuf in ajoutes:
            dossier_n, base_n = neuf.rsplit("/", 1)
            memes_dossier = [
                p for p in supprimes
                if p.rsplit("/", 1)[0].lower() == dossier_n.lower()
            ]
            if not memes_dossier:
                continue
            if any(noeud.lower() == neuf.lower()
                   for ancien in memes_dossier
                   for noeud in _rename_chain(ancien, aliases_ci)):
                continue                    # rename connu : rien a signaler
            for ancien in memes_dossier:
                base_a = ancien.rsplit("/", 1)[1]
                if base_n[:-6].lower().startswith(base_a[:-6].lower()):
                    if base_n[:-6] != base_a[:-6]:
                        non_resolus.add(neuf)
                    break

    rattachements: dict[str, str] = {}
    orphelins: set[str] = set()
    for path in non_resolus:
        resolved = _resolve_current_path(path, aliases, alive) or path
        if resolved in alive:
            rattachements[resolved] = path
        else:
            orphelins.add(path)
    return rattachements, orphelins



def build_git_metadata() -> dict[str, dict]:
    """Build last-commit metadata for all notebooks via git log.

    Returns dict keyed by relative path (forward slashes) with:
        last_validation: ISO date of last commit touching the file
        last_validator: email of last committer
        issues_prs: list of '#NNN' references from commit messages
        revisions: number of commits touching the file
        authors: number of distinct committer emails
        first_commit: ISO date of the OLDEST commit touching the file

    Les trois derniers alimentent le proxy de cout de creation. Ils sont
    accumules dans cette meme passe -- `git log` parcourt deja tout
    l'historique pour ne retenir que le commit le plus recent, donc les
    compter est gratuit ; les obtenir autrement couterait un second parcours.

    L'historique est RACCORDE a travers les renommages : un carnet renomme
    porte l'historique de ses noms anciens (registre des renommages +
    renommages exacts vus par git). Sans ce raccord, le catalogue annonçait
    une date de creation posterieure au renommage, et un historique coupe
    qu'il declarait COMPLETE (#25865).

    Raises:
        GitMetadataUnavailable: git timed out, is missing, or exited non-zero.
            Whether that aborts the run or degrades it is the caller's
            decision (``--allow-degraded-git``) -- never this function's, and
            never silent.
    """
    commits, elapsed = _run_git_log()

    prefix = f"{GIT_LOG_PATHSPEC}/"

    # Qui existe encore ? `git log` rend du plus recent au plus ancien : le
    # PREMIER statut vu pour un chemin est donc son statut actuel. Un chemin
    # renomme n'existe plus sous son ancien nom (`R`), un chemin supprime non
    # plus (`D`) ; `A` et `M` sont les statuts d'un chemin vivant.
    alive = _alive_paths(commits)

    # Table d'alias : le registre des renommages, complete par les
    # renommages EXACTS que git a vus (`R100`, contenu identique). Les deux
    # sources sont des tables de chemins, jamais des lectures de blob. La
    # version datee sert a la resolution, qui doit distinguer deux
    # incarnations successives du meme nom (#26198).
    aliases = _alias_table(commits)
    edges = _alias_edges(commits)

    # Sorties DECLAREES par le registre : les dates ou une ligne fait sortir
    # un chemin. Elles ferment l'incarnation a cette date, ce que git ne dit
    # pas quand le chemin ne bouge pas (#26198).
    sorties = _ledger_exits()

    metadata: dict[str, dict] = {}
    raccordes = 0

    # Frontieres d'incarnation : les evenements qui changent l'existence d'un
    # chemin -- ajout (`A`), renommage (`R` sur l'ancien nom), suppression
    # (`D`). `git log` rend du plus recent au plus ancien : l'index 0 est le
    # commit le plus recent, donc un evenement d'index < i est PLUS RECENT que
    # le commit i.
    frontieres: dict[str, list[tuple[int, str]]] = {}
    for index, commit in enumerate(commits):
        for path in commit["added"]:
            frontieres.setdefault(path, []).append((index, "A"))
        for path in commit["deleted"]:
            frontieres.setdefault(path, []).append((index, "D"))
        for old, new in commit["renames"]:
            frontieres.setdefault(old, []).append((index, "R"))
            frontieres.setdefault(new, []).append((index, "A"))

    def _entry_mark(path: str, index: int) -> tuple[str, int]:
        """Le moment ou l'incarnation PORTANT le commit `index` entre dans `path`.

        C'est le plus proche `A` au sens du temps, c'est-a-dire -- `git log`
        rendant du plus recent au plus ancien -- le plus PETIT index parmi les
        `A` d'index >= `index`. Prendre le plus ancien `A` de tous melangerait
        les incarnations : un nom renomme puis repris verrait ses aretes de la
        premiere incarnation s'appliquer aux commits de la seconde, et la
        chaine repartirait en arriere (#26198).

        Le rang vaut `_ORDRE_MIN`, donc une arete du registre datee du MEME jour
        reste posterieure et s'applique : un carnet cree puis renomme le meme
        jour garde son historique. Sans `A` connu -- chemin vu pour la premiere
        fois sur un `M` -- aucune date, et toute arete s'applique comme avant
        #26198.
        """
        meilleur: int | None = None
        for idx, code in frontieres.get(path, ()):
            if code == "A" and idx >= index and (meilleur is None or idx < meilleur):
                meilleur = idx
        if meilleur is None:
            return ("", _ORDRE_MIN)
        return (commits[meilleur]["date"], _ORDRE_MIN)

    def _incarnation_ended(path: str, index: int) -> bool:
        """L'incarnation du chemin au commit `index` s'est-elle terminee
        ENSUITE ?

        C'est ce qui distingue un renommage d'une RENUMEROTATION de nom : un
        nom supprime puis recree garde sa propre incarnation, et son
        historique ne doit pas partir vers le successeur du premier.

        Deux signaux, et le second est celui que git ne donne pas : une ligne
        du registre qui fait sortir `path` ferme son incarnation a cette date,
        meme quand git n'y voit qu'un `M` (#26198). Sans lui, un nom reste en
        place et repris par un autre carnet portait l'historique des deux.
        """
        date_commit = commits[index]["date"]
        if date_commit:
            for date_sortie in sorties.get(path, ()):
                if date_commit < date_sortie:
                    return True
        evenements = frontieres.get(path)
        if not evenements:
            return False
        for j in range(len(evenements) - 1, -1, -1):
            idx, code = evenements[j]
            if idx < index:
                return code in ("R", "D")
        return False

    for index, commit in enumerate(commits):
        issue_nums = re.findall(r"#(\d+)", commit["subject"])
        directes: list[str] = []
        supprimees: list[str] = []
        for path in commit["added"] + commit["modified"]:
            if path.endswith(".ipynb"):
                directes.append(path)
        for old, new in commit["renames"]:
            if new.endswith(".ipynb"):
                directes.append(new)
        for path in commit["deleted"]:
            if path.endswith(".ipynb"):
                supprimees.append(path)

        vus: dict[str, bool] = {}
        for path in directes:
            if _incarnation_ended(path, index):
                resolved = _resolve_current_path(
                    path, aliases, alive, edges, _entry_mark(path, index),
                )
                if resolved is None:
                    resolved = path          # chaine ambigue : chemin brut
                if resolved != path:
                    raccordes += 1
            else:
                resolved = path              # incarnation vivante : son propre nom
            vus[resolved] = True
        for path in supprimees:
            # Une suppression EST le renommage : le chemin disparu porte
            # l'historique de son successeur.
            resolved = _resolve_current_path(
                path, aliases, alive, edges, _entry_mark(path, index),
            )
            if resolved is None:
                resolved = path
            if resolved != path:
                raccordes += 1
            vus.setdefault(resolved, False)

        for resolved, direct in vus.items():
            if not resolved.startswith(prefix):
                continue
            rel = resolved[len(prefix):].replace("\\", "/")
            entry = metadata.get(rel)
            if entry is None:
                entry = metadata[rel] = {
                    "last_validation": "",
                    "last_validator": "",
                    "issues_prs": [],
                    "revisions": 0,
                    "_authors": set(),
                    "_issues": [],
                    "_alias_issues": [],
                    "_last_any": ("", ""),
                }
            entry["revisions"] += 1
            entry["_authors"].add(commit["email"])
            # `git log` rend du plus recent au plus ancien : le dernier commit
            # vu pour un chemin est donc le plus ancien.
            entry["first_commit"] = commit["date"]
            entry["_first_sha"] = commit["sha"]
            if not entry["_last_any"][0]:
                entry["_last_any"] = (commit["date"], commit["email"])
            if direct:
                # Le commit touche le chemin LUI-MEME : c'est lui qui date la
                # derniere validation et qui porte les issues du carnet.
                if not entry["last_validation"]:
                    entry["last_validation"] = commit["date"]
                    entry["last_validator"] = commit["email"]
                    entry["_issues"] = list(issue_nums)
            else:
                # Le commit touche un CHEMIN ANCIEN : il compte pour le
                # chemin courant (revisions, auteurs, premiere revision), et
                # ses issues rattachent aussi a ce carnet.
                for num in issue_nums:
                    if num not in entry["_alias_issues"]:
                        entry["_alias_issues"].append(num)

    # Un renommage que rien ne raccorde : le carnet porte le nom nouveau, son
    # historique est sous l'ancien nom, et le registre ne dit rien de ce
    # lien. La chaine n'est donc pas etablie -- l'etat sera visible, jamais un
    # COMPLETE silencieux.
    rattachements, orphelins = _unresolved_renames(commits, aliases, alive)
    for resolved in rattachements:
        rel = resolved[len(prefix):].replace("\\", "/")
        entry = metadata.get(rel)
        if entry is not None:
            entry["history_unresolved_rename"] = True
    non_resolus = set(rattachements.values()) | orphelins

    grafts = shallow_boundaries()
    truncated_count = 0
    for entry in metadata.values():
        entry["authors"] = len(entry.pop("_authors"))
        first_sha = entry.pop("_first_sha", "")
        # Les issues du carnet : celles de son dernier commit, plus celles des
        # commits qui touchaient ses chemins anciens (le renommage et ce qui
        # l'a precede). Sans renommage, la liste est celle d'avant.
        issues = list(entry.pop("_issues"))
        for num in entry.pop("_alias_issues"):
            if num not in issues:
                issues.append(num)
        entry["issues_prs"] = [f"#{n}" for n in issues[:5]]
        last_any = entry.pop("_last_any")
        if not entry["last_validation"]:
            entry["last_validation"], entry["last_validator"] = last_any
        # Un notebook est coupe si son PROPRE plus vieux commit est une
        # frontiere de greffe : l'historique s'y arrete faute d'objets, pas
        # faute de commits. `grafts is None` (question impossible) est traite
        # comme coupe -- fail-closed.
        entry["history_truncated"] = grafts is None or first_sha in grafts
        truncated_count += entry["history_truncated"]
    if truncated_count:
        print(f"Git metadata: {truncated_count} notebook(s) a historique COUPE "
              "-- resource_cost.creation y rendra UNKNOWN/TRUNCATED")
    if raccordes:
        print(f"Git metadata: {raccordes} commit(s) raccorde(s) a travers un "
              "renommage -- l'historique precede le carnet renomme")
    if non_resolus:
        print(f"Git metadata: {len(non_resolus)} notebook(s) ont un renommage "
              "NON RACCORDE (absent du registre, non exact) -- "
              "resource_cost.creation y rendra UNRESOLVED_RENAME")
        if orphelins:
            print(f"Git metadata: {len(orphelins)} de ces renommages sont ORPHELINS "
                  "-- aucun carnet actuel n'est identifiable : le registre ne "
                  "dit pas par quel nom le carnet a ete renomme")

    # Emitted on every run so a healthy pass is legible too: a low
    # "Preserved curated fields" count only means something next to the number
    # of notebooks git actually dated here.
    print(f"Git metadata: {len(metadata)} notebooks dates en {elapsed:.1f}s")
    return metadata


def get_head_sha() -> str:
    """Return the current HEAD short SHA (7 chars hex) or '' if unavailable.

    Used by classify_reproducibility() to decide whether a notebook is REPRODUCED
    (its last_success_sha == HEAD) or merely EXECUTED. See docs/PARCOURS.md.
    """
    try:
        result = subprocess.run(
            ["git", "rev-parse", "--short=7", "HEAD"],
            capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=str(REPO_ROOT), timeout=10,
        )
        if result.returncode == 0:
            # Largeur epinglee a 7 (#24860), miroir de forensic_scan.get_last_commit_sha :
            # sans epinglage, l'abrege suit la taille du depot (9 puis 10 puis 9 mesures)
            # et classify_reproducibility() compare deux resolutions independantes.
            return result.stdout.strip()[:7]
    except (subprocess.TimeoutExpired, FileNotFoundError):
        pass
    return ""


def build_forensic_metadata() -> dict[str, dict]:
    """Run the forensic scan and return per-notebook execution metadata.

    Returns dict keyed by relative path (forward slashes, no 'MyIA.AI.Notebooks/'
    prefix) with:
        forensic_category : 'A_ALL_EXEC_OK' / 'B_PARTIAL_EXEC' / 'C_NEVER_EXECUTED' / ...
        last_success_sha  : 7-char short SHA of the last commit touching the file
        executed_at       : ISO date of the last commit touching the file

    Empty dict if forensic scan is unavailable (e.g. CLI not on PATH). Caller must
    handle the absence gracefully — `forensic_category == ''` is a legitimate state
    (we still emit a catalog entry, just without reproducibility promotion).
    """
    try:
        # Local import to avoid circulars at module load
        import importlib.util as _ilu
        here = Path(__file__).resolve().parent
        spec = _ilu.spec_from_file_location("forensic_scan", here / "forensic_scan.py")
        if spec is None or spec.loader is None:
            return {}
        mod = _ilu.module_from_spec(spec)
        spec.loader.exec_module(mod)
    except Exception as e:  # noqa: BLE001
        print(f"Warning: forensic_scan import failed ({e!r}); "
              f"reproducibility will fall back to UNTESTED", file=sys.stderr)
        return {}

    notebooks_root = Path(__file__).resolve().parents[2] / "MyIA.AI.Notebooks"
    if not notebooks_root.exists():
        return {}

    try:
        meta: dict[str, dict] = {}
        # Path('MyIA.AI.Notebooks') + .rglob('*.ipynb') = all notebooks
        for nb_path in sorted(notebooks_root.rglob("*.ipynb")):
            if mod.is_excluded(nb_path):
                continue
            info = mod.categorize_notebook(nb_path)
            cat = info.get("category", "")
            rel = str(nb_path.relative_to(notebooks_root)).replace("\\", "/")
            entry: dict[str, str] = {"forensic_category": cat}

            # Only attach SHA + date for files git knows about. The forensic
            # scan itself is git-agnostic for the category classification, but
            # last_success_sha / executed_at require a git-tracked file.
            if cat in ("A_ALL_EXEC_OK", "B_PARTIAL_EXEC"):
                repo_root = Path(__file__).resolve().parents[2]
                sha = mod.get_last_commit_sha(nb_path, repo_root)
                date = mod.get_last_commit_date(nb_path, repo_root)
                entry["last_success_sha"] = sha or ""
                entry["executed_at"] = date or ""
            meta[rel] = entry
        return meta
    except Exception as e:  # noqa: BLE001
        print(f"Warning: forensic_scan execution failed ({e!r}); "
              f"reproducibility will fall back to UNTESTED", file=sys.stderr)
        return {}


def detect_kernel(notebook: dict) -> str:
    """Extract kernel display name from notebook metadata."""
    ks = notebook.get("metadata", {}).get("kernelspec", {})
    return ks.get("display_name", ks.get("name", "unknown"))


_MARKDOWN_EMPHASIS_RE = re.compile(r"(\*\*|__|`+)")
_NOTEBOOK_PREFIX_RE = re.compile(r"^Notebook\s*:\s*", re.IGNORECASE)
# Emoji / pictograms: symbols & pictographs (astral plane, includes flags
# U+1F1E6-U+1F1FF and skin-tone modifiers U+1F3FB-U+1F3FF), misc symbols,
# dingbats, transport, supplemental symbols, variation selector. Flags and
# skin tones are NOT listed separately: they are subsets of the 1F000-1FAFF
# range, and re-declaring them triggers CodeQL "overly permissive range"
# for zero coverage gain (#11852).
_EMOJI_RE = re.compile(
    "["
    "\U0001F000-\U0001FAFF"
    "\U00002600-\U000027BF"
    "\U00002190-\U000021FF"
    "\U00002B00-\U00002BFF"
    "\U0000FE0F"
    "]+",
)


def sanitize_title(title: str) -> str:
    """Normalize a notebook H1 for catalog display (#11840).

    Strips inline markdown (**bold**, __bold__, `code`), emojis, and the
    redundant "Notebook:" prefix; collapses leftover whitespace.
    """
    title = _MARKDOWN_EMPHASIS_RE.sub("", title)
    title = _EMOJI_RE.sub("", title)
    title = _NOTEBOOK_PREFIX_RE.sub("", title)
    return " ".join(title.split())


def truncate_at_word(text: str, limit: int) -> str:
    """Truncate on a word boundary with an ellipsis instead of mid-word cuts."""
    if len(text) <= limit:
        return text
    cut = text[: limit + 1]
    boundary = cut.rfind(" ")
    if boundary <= 0:
        return text[:limit] + "…"
    return cut[:boundary].rstrip() + "…"


def extract_title(notebook: dict) -> str:
    """Extract title from first markdown heading (sanitized for display)."""
    for cell in notebook.get("cells", []):
        if cell["cell_type"] == "markdown":
            src = "".join(cell.get("source", []))
            for line in src.split("\n"):
                line = line.strip()
                if line.startswith("#"):
                    return sanitize_title(line.lstrip("#").strip())
    return ""


def detect_requirements(notebook: dict) -> dict:
    """Detect API/GPU/cloud/WSL requirements from notebook source."""
    all_source = ""
    for cell in notebook.get("cells", []):
        if cell["cell_type"] == "code":
            all_source += "".join(cell.get("source", [])) + "\n"

    all_lower = all_source.lower()

    def _matches(keywords: set[str]) -> bool:
        return any(kw.lower() in all_lower for kw in keywords)

    return {
        "requires_api": _matches(API_KEYWORDS),
        "requires_gpu": _matches(GPU_KEYWORDS),
        "requires_cloud": _matches(CLOUD_KEYWORDS),
        "requires_wsl": _matches(WSL_KEYWORDS),
    }


def check_errors(outputs: list) -> list[str]:
    """Check for error outputs in a code cell's output list."""
    errors = []
    for out in outputs:
        if out.get("output_type") == "error":
            errors.append(out.get("ename", "UnknownError"))
    return errors


def _is_research_path(nb_path: Path) -> bool:
    """Check if notebook is in a research/archive/examples/partner-course directory."""
    parts = nb_path.relative_to(NOTEBOOKS_DIR).parts
    return any(part in RESEARCH_DIR_KEYWORDS for part in parts)


def determine_status(
    nb_path: Path,
    notebook: dict,
    code_cells: list,
    requirements: dict,
    pedagogical: bool,
) -> str:
    """Determine notebook status using heuristics.

    READY     — outputs present, no errors
    DEMO      — outputs present, requires external services
    RESEARCH  — in research/archive/examples path
    BROKEN    — errors in outputs
    """
    # Research/archive path → RESEARCH (regardless of pedagogical flag)
    if _is_research_path(nb_path):
        return "RESEARCH"

    # No code cells at all → NO_CODE, not READY. `all([])` is True by vacuous
    # truth, so without this guard a markdown-only notebook (01-1b-Video-Slideshow
    # -Bonus: 2 markdown cells, `forensic_category: NO_CODE`) would be labeled
    # READY -- "executed" with nothing to execute. Reuse the existing
    # `forensic_category` vocabulary rather than inventing a new status
    # (#15080 D01, acceptance 1).
    if not code_cells:
        return "NO_CODE"

    # Check for errors in outputs
    all_errors = []
    for cell in code_cells:
        all_errors.extend(check_errors(cell.get("outputs", [])))

    has_outputs = any(cell.get("outputs") for cell in code_cells)

    # Errors present in outputs → BROKEN
    if all_errors:
        return "BROKEN"

    # No outputs but requires cloud/api → DEMO (not locally executable)
    if not has_outputs and code_cells:
        if (requirements["requires_api"] or requirements["requires_gpu"]
                or requirements["requires_cloud"]):
            return "DEMO"
        return "BROKEN"

    # Has outputs — if ALL code cells have outputs, READY regardless of requires_*
    # Rationale: outputs present = proof of successful execution in compatible env
    all_have_outputs = all(cell.get("outputs") for cell in code_cells)
    if all_have_outputs:
        return "READY"

    # Some cells missing outputs + requires external services → DEMO
    if (requirements["requires_api"] or requirements["requires_gpu"]
            or requirements["requires_cloud"]):
        return "DEMO"

    return "READY"


def count_todos(notebook: dict, *, exclude_executed: bool = True) -> int:
    """Count # TODO markers across code cells.

    When exclude_executed=True (default), TODOs in cells that have been
    executed with outputs are excluded — they represent resolved exercises,
    not incomplete work.

    C.1-compliant exercise stubs (pass, return None, print("Exercice"))
    are also excluded — they're pedagogically complete, not incomplete.
    """
    count = 0
    for cell in notebook.get("cells", []):
        if cell["cell_type"] == "code":
            if exclude_executed and cell.get("outputs"):
                continue
            if _is_exercise_stub(cell):
                continue
            src = "".join(cell.get("source", []))
            count += src.upper().count("# TODO")
    return count


def _normalize_text(s: str) -> str:
    """Lowercase, normalize apostrophes, drop fenced code, and strip accents.

    Accent-stripping makes "synthèse"/"synthese" and "résumé"/"resume" both match
    a single unaccented keyword, removing the latent bug where an accented heading
    was missed while its unaccented twin was detected.

    Fenced code blocks (``` ... ```) are removed first so a keyword appearing inside
    a flow diagram (e.g. "resultat -> synthese" in a fenced ASCII diagram) is NOT
    mistaken for a real "## Synthese" conclusion heading.
    """
    s = re.sub(r"```.*?```", " ", s, flags=re.DOTALL)
    s = s.lower().replace("’", "'").replace("‘", "'")
    return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))


def has_markdown_intro_conclusion(cells: list) -> tuple[bool, bool]:
    """Check if notebook has an intro section and a conclusion section.

    Intro keywords are searched in the FIRST 2 markdown cells: the very first cell
    is frequently a title + navigation header, with the real intro / learning
    objectives living in the second cell (or phrased "Vue d'ensemble" /
    "A la fin de ce notebook, vous saurez"). Conclusion keywords are searched in
    the LAST 3 markdown cells (a conclusion may be followed by a nav/footer cell).
    Text is accent-stripped via _normalize_text so accented headings are detected.

    This detects existing pedagogical structure more reliably; it does not relax
    the maturity bar (output/TODO gates in classify_maturity are unchanged).
    """
    md_cells = [c for c in cells if c["cell_type"] == "markdown"]
    if not md_cells:
        return False, False

    intro_keywords = [
        "introduction", "objectif", "overview", "vue d'ensemble",
        "prerequis", "contexte", "vous saurez", "a la fin de ce notebook",
    ]
    # First 2 MD cells (title/nav header often precedes the real intro)
    first_sources = [_normalize_text("".join(c.get("source", []))) for c in md_cells[:2]]
    has_intro = any(kw in src for src in first_sources for kw in intro_keywords)

    # "bilan" is excluded: as a bare substring it false-positives on body prose
    # ("le bilan des ressources consommees") without heading a real wrap-up section.
    # "synthese" is kept (it heads genuine "## Synthese des apprentissages" sections);
    # _normalize_text strips code fences so it no longer matches flow diagrams.
    conclusion_keywords = [
        "conclusion", "resume", "synthese", "recapitulatif", "summary",
        "points cles", "a retenir", "pour aller plus loin", "next steps",
    ]
    # Check last 5 MD cells (conclusion may be followed by exercises + nav/footer)
    last_sources = [_normalize_text("".join(c.get("source", []))) for c in md_cells[-5:]]
    has_conclusion = any(
        kw in src for src in last_sources for kw in conclusion_keywords
    )
    return has_intro, has_conclusion


def _is_papermill_injected(cell: dict) -> bool:
    """Check if a code cell is a Papermill-injected parameter cell."""
    return "injected-parameters" in cell.get("metadata", {}).get("tags", [])


def _is_comment_only_cell(cell: dict) -> bool:
    """Check if a code cell contains only comments (no executable statements)."""
    source = "".join(cell.get("source", []))
    if not source.strip():
        return True
    lines = [l.strip() for l in source.split("\n") if l.strip()]
    return all(l.startswith("#") for l in lines)


def _is_outputless_by_design(cell: dict) -> bool:
    """Check if a code cell produces no output by design (not a quality issue).

    Covers: assignments, function/class definitions, imports, comments.
    These cells never produce visible Jupyter output and should not block promotion.
    """
    source = "".join(cell.get("source", []))
    if not source.strip():
        return True
    lines = [l.strip() for l in source.split("\n") if l.strip()]
    if all(l.startswith("#") for l in lines):
        return True
    # Strip IPython magic lines (%matplotlib, %load_ext, etc.) before AST parsing.
    # Magics are not valid Python and would cause SyntaxError, but they never
    # produce output that blocks notebook maturity classification.
    clean_lines = [l for l in source.split("\n") if not l.strip().startswith("%")]
    clean_source = "\n".join(clean_lines)
    if not clean_source.strip():
        return True  # entire cell was IPython magics
    try:
        tree = ast.parse(clean_source)
        outputless = (
            ast.Assign, ast.AnnAssign,
            ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef,
            ast.Import, ast.ImportFrom,
        )
        # Also accept Expr nodes that are bare Call expressions for configuration
        # (plt.style.use, warnings.filterwarnings, np.set_printoptions, etc.).
        # These produce no visible output and are purely side-effect configuration.
        # Exclude print()/display() which DO produce output.
        _OUTPUT_FUNCS = {"print", "display", "pprint", "show", "render"}
        for node in ast.iter_child_nodes(tree):
            if not isinstance(node, outputless):
                if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call):
                    # Get the function name (simple or attribute)
                    func = node.value.func
                    fname = ""
                    if isinstance(func, ast.Name):
                        fname = func.id
                    elif isinstance(func, ast.Attribute):
                        fname = func.attr
                    if fname not in _OUTPUT_FUNCS:
                        continue  # config call, no output expected
                return False
        return True
    except SyntaxError:
        return False


def _is_exercise_stub(cell: dict) -> bool:
    """Check if a code cell is a C.1-compliant exercise stub (pedagogically complete).

    Exercise stubs contain # TODO but also have a valid stub pattern per rule C.1:
    - pass
    - return None
    - print("Exercice a completer") / print("Exercice...")
    - result = None  # TODO
    - Comment-only cells with # TODO (no executable code)

    These are NOT incomplete work — they're intentionally stubbed exercises.
    """
    source = "".join(cell.get("source", []))
    upper = source.upper()
    # Exercise markers per C.1: # TODO, # Etape N, # Indice (accent-tolerant).
    # Also support C# style // TODO markers (.NET Interactive notebooks).
    if not any(m in upper for m in ("# TODO", "# ETAPE", "# ÉTAPE", "# INDICE",
                                     "// TODO", "// ETAPE", "// ÉTAPE", "// INDICE")):
        return False
    lines = [l.strip() for l in source.split("\n")
             if l.strip() and not l.strip().startswith("#") and not l.strip().startswith("//")]
    # Comment-only cells with an exercise marker are exercise instructions
    if not lines:
        return True
    last_line = lines[-1]
    # Strip a trailing inline comment so "pass  # TODO: ..." matches "pass".
    # Safe for the bare-statement patterns below (no '#' inside their code).
    code_part = last_line.split("#", 1)[0].strip()
    # C.1 patterns: pass, return None/null, print("Exercice..."), var = None
    if code_part == "pass":
        return True
    if code_part.startswith("return None"):
        return True
    if code_part.startswith("return null"):
        return True
    if 'print("Exercice' in last_line or "print('Exercice" in last_line:
        return True
    if code_part.startswith("print(") and "completer" in last_line.lower():
        return True
    # var = None  # TODO pattern (marker already verified above)
    if code_part.endswith("= None"):
        return True
    # Also check all non-comment lines for C# stubs (return null;)
    # Multi-line C# exercise stubs may end with a closing brace, but the
    # last executable statement is often "return null;  // TODO etudiant"
    for line in reversed(lines):
        # Strip both Python (#) and C# (//) inline comments
        cp = line
        if "//" in cp:
            cp = cp[:cp.index("//")].strip()
        cp = cp.rstrip(";").strip()
        if cp == "return null":
            return True
        if cp == "}" or cp == "{":
            continue
        if cp:
            break
    return False


def _effective_code_cells(code_cells: list) -> list:
    """Filter cells excluded from maturity classification.

    Excludes: Papermill injected-parameters, outputless-by-design cells
    (assignments, function/class definitions, imports, comments), and
    C.1-compliant exercise stubs (pass / return None / print("Exercice")
    with a # TODO / # Etape marker). All of these are output-free by design
    and must not block PRODUCTION promotion (they are already excluded from
    the TODO count for the same reason).
    """
    return [
        c for c in code_cells
        if not _is_papermill_injected(c)
        and not _is_outputless_by_design(c)
        and not _is_exercise_stub(c)
    ]


def classify_maturity(
    notebook: dict,
    code_cells: list,
    kernel: str,
    *,
    is_template: bool = False,
    requires_cloud: bool = False,
) -> str:
    """Classify notebook maturity level.

    Heuristics (B-2 from #656):
        TEMPLATE   — filename contains "template" (case-insensitive)
        PRODUCTION — kernel defined, all outputs, <=3 TODO, intro+conclusion, structured
        BETA       — outputs present, <5 TODO, markdown structure
        ALPHA      — partial outputs OR 5-10 TODO
        DRAFT      — no outputs OR >10 TODO OR no markdown cells
    """
    # Templates are always TEMPLATE regardless of content
    if is_template:
        return "TEMPLATE"
    cells = notebook.get("cells", [])
    md_cells = [c for c in cells if c["cell_type"] == "markdown"]
    todo_count = count_todos(notebook)
    has_intro, has_conclusion = has_markdown_intro_conclusion(cells)

    effective = _effective_code_cells(code_cells)
    total_code = len(effective)
    code_with_outputs = sum(1 for c in effective if c.get("outputs"))
    code_without_outputs = total_code - code_with_outputs
    all_have_outputs = total_code > 0 and code_with_outputs == total_code
    # Allow 1 cell without output (typical student exercise cell)
    nearly_all_outputs = total_code > 0 and code_without_outputs <= 1
    has_outputs = code_with_outputs > 0

    # QC Cloud notebooks: no output penalty (require cloud execution)
    if requires_cloud and total_code > 0 and not has_outputs:
        has_outputs = True
        nearly_all_outputs = True
        all_have_outputs = True

    # No markdown at all → DRAFT
    if not md_cells:
        return "DRAFT"

    # No outputs on any code cell → DRAFT
    if total_code > 0 and not has_outputs:
        return "DRAFT"

    # >10 TODO → DRAFT
    if todo_count > 10:
        return "DRAFT"

    # 5-10 TODO or partial outputs → ALPHA
    if 5 <= todo_count <= 10:
        return "ALPHA"
    if total_code > 0 and not nearly_all_outputs:
        return "ALPHA"

    # BETA: outputs present, <5 TODO, has some markdown structure
    kernel_defined = kernel and kernel != "unknown"
    has_structure = has_intro or has_conclusion or len(md_cells) >= 3

    if has_outputs and todo_count < 5 and has_structure:
        # PRODUCTION: stricter requirements (all outputs, <=3 TODO, intro+conclusion)
        # Allow <=3 TODOs: exercise stubs (C.1-compliant) are excluded by count_todos,
        # so remaining TODOs are legitimate scaffolding/placeholder markers.
        if kernel_defined and all_have_outputs and todo_count <= 3 and has_intro and has_conclusion:
            return "PRODUCTION"
        return "BETA"

    return "ALPHA"


def classify_editorial(
    notebook: dict,
    code_cells: list,
    *,
    is_template: bool = False,
) -> str:
    """Axe 1 — maturite editoriale (DRAFT/ALPHA/BETA/FINAL).

    Cf docs/PARCOURS.md. Orthogonale a la reproductibilite et a la revue scientifique.
    Heuristique :

        TEMPLATE  — is_template (filenames contenant 'template')
        DRAFT     — cells_markdown / cells_total < 0.20 OU titre placeholder OU premiere cellule
                    markdown = # TODO
        ALPHA     — DRAFT non verifie ET >=1 cellule markdown d'introduction ET >=1 exemple
        BETA      — cells_markdown >= 0.40 ET conclusion presente ET >=3 cellules code
                    (proxy structure pedagogique, cf three-exercises-per-notebook)
        FINAL     — BETA + signal 'editorial_reviewed_by' dans le catalogue (filtre catalogue,
                    pas le notebook — par defaut on retombe sur BETA)

    Le passage BETA -> FINAL necessite une intervention explicite (PR de revue editorial),
    pas une heuristique purement structurelle. Cette fonction n'emet donc jamais 'FINAL'
    depuis le notebook seul — un patch catalogue ou un signal PR fait passer la valeur.
    """
    if is_template:
        return "TEMPLATE"

    cells = notebook.get("cells", [])
    md_cells = [c for c in cells if c["cell_type"] == "markdown"]
    code_cells_n = sum(1 for c in cells if c["cell_type"] == "code")
    total_cells = len(cells)
    if total_cells == 0:
        return "DRAFT"

    md_ratio = len(md_cells) / total_cells

    # Premiere cellule markdown : placeholder -> DRAFT
    first_md = next((c for c in cells if c["cell_type"] == "markdown"), None)
    first_md_text = "".join(first_md.get("source", [])) if first_md else ""
    if "TODO" in first_md_text[:200] or "placeholder" in first_md_text[:200].lower():
        return "DRAFT"
    if not first_md_text.strip():
        return "DRAFT"

    # Pas assez de markdown -> DRAFT
    if md_ratio < 0.20:
        return "DRAFT"

    has_intro, has_conclusion = has_markdown_intro_conclusion(cells)
    # >=3 cellules code et >=0.40 markdown et conclusion presente -> BETA
    if md_ratio >= 0.40 and has_conclusion and code_cells_n >= 3:
        return "BETA"

    # >=1 markdown d'introduction et >=1 exemple (cellule code avec outputs)
    effective = _effective_code_cells(code_cells)
    has_example = any(c.get("outputs") for c in effective)
    if has_intro and has_example:
        return "ALPHA"

    return "DRAFT"


# Axe 2 — reproductibilite : depend de la categorie forensic (A/B/C/D) et de la
# coherence last_success_sha / executed_at. Ces deux dernieres infos proviennent du
# forensic scan (cf scripts/notebook_tools/forensic_scan.py --with-git).
_FORENSIC_CATEGORY_REPRO = {
    "A_ALL_EXEC_OK": "EXECUTED",
    "B_PARTIAL_EXEC": "STATIC_OK",
    "C_NEVER_EXECUTED": "UNTESTED",
    "D_HAS_ERRORS": "UNTESTED",
    "NO_CODE": "STATIC_OK",
    "PARSE_ERROR": "UNTESTED",
    # REFERENCE (`metadata.qc_reference == true`) = QC Cloud / full-QCAlgorithm
    # reference notebook, never executed locally by design (#3776). It is a
    # DOCUMENT TYPE carried by `forensic_category`, NOT a reproducibility claim.
    # The execution axis (axe 2) values what the real forensic says: a reference
    # notebook with no output / no execution_count is UNTESTED, never REPRODUCED
    # (#14814). REPRODUCED requires the attestation proof (executed_at +
    # last_success_sha == head_sha), which a never-executed reference lacks.
    "REFERENCE": "UNTESTED",
}


def _sha_prefix_equal(a: str, b: str) -> bool:
    """Egalite d'abreges SHA robuste a la largeur (#24860).

    L'historique du champ `last_success_sha` porte des largeurs 9 et 10 issues
    d'abreges non epingles ; les producteurs sont desormais epingles a 7
    (forensic_scan.get_last_commit_sha, get_head_sha). Deux abreges designent
    le meme commit ssi leur prefixe commun -- d'au moins 7 caracteres -- est
    identique ; une valeur trop courte ne suffit pas a attester.
    """
    n = min(len(a), len(b))
    return n >= 7 and a[:n].lower() == b[:n].lower()


def classify_reproducibility(
    forensic_category: str | None,
    *,
    last_success_sha: str | None = None,
    executed_at: str | None = None,
    head_sha: str | None = None,
) -> str:
    """Axe 2 — reproductibilite (UNTESTED/STATIC_OK/EXECUTED/REPRODUCED).

    Cf docs/PARCOURS.md. La categorie de base vient du forensic scan ; REPRODUCED
    n'est emis que si `last_success_sha` correspond au SHA HEAD (coherence),
    c'est-a-dire une attestation d'execution (`executed_at` + SHA coherent),
    jamais le seul type de document (#14814).
    """
    if not forensic_category:
        return "UNTESTED"
    base = _FORENSIC_CATEGORY_REPRO.get(forensic_category, "UNTESTED")
    # Pas de promotion EXECUTED -> REPRODUCED sans coherence SHA.
    # Comparaison normalisee en prefixe (#24860) : l'attestation ne depend plus
    # de la largeur d'abrege (historique 9/10 vs epingle 7).
    if base == "EXECUTED" and last_success_sha and head_sha and _sha_prefix_equal(last_success_sha, head_sha) and executed_at:
        return "REPRODUCED"
    return base


# Axe 3 — revue scientifique. Heuristique pauvre par defaut (UNREVIEWED) :
# la promotion necessite un signal catalogue (PR label, peer-review attache, etc.)
# Cette fonction est un placeholder stable qui ne pretend pas deviner la revue.
# --- Axe 3 : confiance scientifique (#14831, sign-off user 2026-09-21) -------
#
# L'ancienne echelle (UNREVIEWED / AUTHOR_REVIEWED / PEER_REVIEWED /
# FORMALLY_VERIFIED) mesurait la PROVENANCE d'une relecture : qui a relu, et
# avec quelle rigueur formelle. Elle etait *inversee* dans ses effets — une
# serie de recherche active relue par des pairs atteignait le haut de l'echelle,
# pendant qu'un notebook de cours classique, universellement admis et sans
# aucun risque, restait UNREVIEWED faute de reviewer nomme.
#
# La nouvelle echelle mesure autre chose : **notre propre appreciation du
# niveau de confiance scientifique dans le contenu**. Elle ne classe pas les
# relecteurs, elle classe le RISQUE de ce qui est enonce.
SCIENTIFIC_CONFIDENCE = {
    # Rien n'a ete apprecie. Ce n'est PAS un mauvais score : c'est l'absence de
    # jugement, et c'est le defaut honnete.
    "UNASSESSED": 0,
    # Contenu communement admis et universellement pratique. Le notebook ne
    # prend aucun risque sur ce qu'il affirme.
    "ESTABLISHED": 1,
    # Protocoles plus avances, executions moins controlees, theories recentes,
    # interpretations discutables. Le contenu tient, mais il engage.
    "ADVANCED": 2,
    # Recherche active — ICT au premier chef. Le contenu est explicitement en
    # cours d'elaboration, et le dire est la seule position honnete.
    "RESEARCH": 3,
}

# Ce que le registre ecrit (minuscules) -> ce que le catalogue emet.
_CONFIDENCE_FROM_REGISTRY = {
    "established": "ESTABLISHED",
    "advanced": "ADVANCED",
    "research": "RESEARCH",
}


def code_source_sha(notebook: dict) -> str:
    """Empreinte du CODE d'un notebook — source des cellules code, rien d'autre.

    C'est l'ancre de la retrogradation : une appreciation scientifique porte sur
    ce que le notebook CALCULE et AFFIRME, donc elle survit a l'enrichissement
    markdown et meurt au changement de code.

    **Trois exclusions deliberees, chacune pour une raison mesuree :**

    - **le markdown** — la campagne de densification a modifie 178 notebooks en
      trois semaines sans toucher une ligne de code. Une projection qui
      l'inclurait retrograderait tout le corpus au premier passage, et une
      retrogradation qui frappe tout ne signale plus rien.
    - **les sorties** — une re-execution change les sorties sans changer ce que
      le notebook affirme. Les inclure ferait de chaque passage kernel une
      retrogradation.
    - **`execution_count`** — pur artefact d'ordre d'execution.

    **Empreinte de CONTENU, jamais un blob SHA git** : un squash-merge reecrit
    les blobs et tuerait l'ancre a chaque merge (#11919). Le contenu, lui,
    traverse le squash.
    """
    import hashlib

    h = hashlib.sha256()
    for cell in notebook.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            source = "".join(source)
        h.update(source.encode("utf-8"))
        h.update(bytes([0]))  # separateur sans echappement
    return h.hexdigest()


def classify_scientific_review(
    notebook: dict,
    *,
    confidence: str | None = None,
    reviewed_code_sha: str | None = None,
    scientific_reviewed_by: str | None = None,
    last_validator: str | None = None,
    sorry_free: bool = False,
) -> dict:
    """Axe 3 — confiance scientifique. Rend un DICT, plus une chaine.

    Sign-off user 2026-09-21 (#14831). Deux changements de nature :

    1. **L'echelle mesure le risque, pas la provenance** — cf SCIENTIFIC_CONFIDENCE.
    2. **L'appreciation se perime quand le CODE bouge.** Elle porte sur ce que le
       notebook calcule ; si le calcul change, l'appreciation ne porte plus sur
       ce qui est la. La grade est CONSERVEE et `stale` passe a True : perdre la
       grade effacerait l'information (« personne n'a jamais apprecie ») alors
       que le fait est autre (« quelqu'un a apprecie, puis le code a bouge »).
       C'est ce qui rend l'audit permanent, et c'est voulu.

    `sorry_free` et `scientific_reviewed_by` ne PILOTENT plus la grade — ils sont
    rendus comme **preuves a cote**. Le compte de `sorry` ne concerne qu'une
    poignee de notebooks : en faire l'indicateur unique d'un axe qui couvre tout
    le corpus etait un defaut d'echelle.
    """
    grade = _CONFIDENCE_FROM_REGISTRY.get((confidence or "").strip().lower(), "UNASSESSED")
    current_sha = code_source_sha(notebook)
    stale = bool(grade != "UNASSESSED" and reviewed_code_sha and reviewed_code_sha != current_sha)
    return {
        "grade": grade,
        "stale": stale,
        "code_sha": current_sha,
        "reviewed_code_sha": reviewed_code_sha or "",
        # Preuves conservees, sans effet sur la grade.
        "reviewed_by": scientific_reviewed_by or "",
        "peer": bool(
            scientific_reviewed_by and last_validator and scientific_reviewed_by != last_validator
        ),
        "sorry_free": bool(sorry_free),
    }


# Agregat retro-compatible : ancien label monolithique `maturity` derive des 3 axes.
# Cf docs/PARCOURS.md section "Migration / retro-compatibilite".
def aggregate_maturity(
    editorial: str,
    reproducibility: str,
    scientific_review: str,
    *,
    is_template: bool = False,
    production_signed: bool = False,
) -> str:
    """Calcule le label `maturity` (TEMPLATE/PRODUCTION/BETA/ALPHA/DRAFT).

    **PRODUCTION n'est plus derive** (sign-off user 2026-09-21, #14831).

    PRODUCTION ne decrit pas une propriete mesurable du fichier : il dit que le
    responsable pedagogique a appose son tampon, et juge le notebook finalise
    pour etre utilise en cours **par d'autres**. Aucune combinaison d'axes ne
    peut produire ce fait — le calculer revenait a fabriquer une signature.

    Le signal vient donc de `docs/notebook-metadata/production-scope.md`, dont la
    colonne « Verdict » est la surface de decision. Un notebook non tranche reste
    BETA, ce qui est le verdict correct : l'auteur enseigne lui-meme sur les beta
    et les beta-teste avec ses etudiants.

    `scientific_review` reste **necessaire mais pas suffisant** : il est exige
    par le validateur de perimetre (`check_production_scope.py`), pas par cet
    agregat — un axe qui gate ne doit pas etre le meme objet que l'axe qui decrit.
    """
    if is_template:
        return "TEMPLATE"
    if production_signed:
        return "PRODUCTION"
    if editorial in ("BETA", "FINAL") and reproducibility in ("EXECUTED", "REPRODUCED"):
        return "BETA"
    if editorial in ("ALPHA", "BETA") and reproducibility in ("STATIC_OK", "EXECUTED"):
        return "ALPHA"
    return "DRAFT"


def analyze_notebook(
    nb_path: Path, pedagogical: bool, git_meta: dict | None = None,
    qualification_manifest: dict | None = None,
) -> dict | None:
    """Analyze a single notebook and return its catalog entry."""
    try:
        notebook = json.loads(nb_path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError):
        return None

    cells = notebook.get("cells", [])
    code_cells = [c for c in cells if c["cell_type"] == "code"]
    effective = _effective_code_cells(code_cells)
    rel = nb_path.relative_to(NOTEBOOKS_DIR)
    parts = rel.parts

    # Determine serie and sous-serie
    serie = parts[0] if parts else ""
    sous_serie = parts[1] if len(parts) > 2 else ""
    # Profondeur réelle de l'arbre (#24994) : `sous_serie` garde le PREMIER
    # segment (compat marqueurs/parcours qui filtrent par égalité), tandis que
    # `sous_serie_path` / `sous_serie_levels` portent le chemin complet sous la
    # série, tous niveaux compris. C'est ce niveau-là que le rendu bucketise et
    # que l'export RDF de l'Epic #24993 réutilisera : la structure du graphe,
    # pas seulement un affichage.
    sous_serie_path = "/".join(parts[1:-1])
    sous_serie_levels = list(parts[1:-1])

    title = extract_title(notebook)
    kernel = detect_kernel(notebook)
    technology = technology_for(notebook)
    requirements = detect_requirements(notebook)

    # Directory-based requirement overrides (stronger than keyword detection)
    if serie == "QuantConnect":
        requirements["requires_cloud"] = True
    if serie in ("GameTheory", "SymbolicAI") and any("Lean" in p for p in parts):
        requirements["requires_wsl"] = True

    status = determine_status(nb_path, notebook, code_cells, requirements, pedagogical)
    is_template = "template" in nb_path.stem.lower()

    code_with_outputs = sum(1 for c in effective if c.get("outputs"))
    code_without_outputs = len(effective) - code_with_outputs
    md_cells = sum(1 for c in cells if c["cell_type"] == "markdown")

    rel_str = str(rel).replace("\\", "/")
    gm = (git_meta or {}).get(rel_str, {})
    qualification = qualification_for(
        qualification_manifest or {}, f"{NOTEBOOKS_DIR.name}/{rel_str}"
    )

    # Maturity 3-axes (cf docs/PARCOURS.md, issue #8051) :
    #   1. editorial    = prose pedagogique (DRAFT/ALPHA/BETA/FINAL)
    #   2. reproducibility = forensic scan (UNTESTED/STATIC_OK/EXECUTED/REPRODUCED)
    #   3. scientific_review = revue (UNREVIEWED/AUTHOR_REVIEWED/PEER_REVIEWED/FORMALLY_VERIFIED)
    # + retro-compat `maturity` = agregat des 3 axes (cf aggregate_maturity).
    editorial = classify_editorial(
        notebook, effective,
        is_template=is_template,
    )
    reproducibility = classify_reproducibility(
        forensic_category=gm.get("forensic_category"),
        last_success_sha=gm.get("last_success_sha"),
        executed_at=gm.get("executed_at"),
        head_sha=gm.get("head_sha"),
    )
    # Registre curé axe 3 (c.997, issue #14831 voie 1) — analog of
    # editorial-review-registry (c.764, axe 1). If this notebook has a curated
    # scientific_reviewed_by in the registry, prefer it over gm (curated beats
    # git-derived, same convention as _merge_curated_fields).
    rel_str_for_registry = str(rel) if hasattr(rel, "__fspath__") else str(rel)
    sr_registry = _load_scientific_review_registry()
    sr_curated = sr_registry.get(rel_str_for_registry) or sr_registry.get(rel_str_for_registry.replace("\\", "/")) or {}
    # `sorry_free` reste rendu comme PREUVE A COTE, il ne pilote plus la grade :
    # le compte de sorry ne concerne qu'une poignee de notebooks, et en faire
    # l'indicateur d'un axe qui couvre tout le corpus etait un defaut d'echelle.
    scientific_review = classify_scientific_review(
        notebook,
        confidence=sr_curated.get("confidence"),
        reviewed_code_sha=sr_curated.get("reviewed_code_sha"),
        scientific_reviewed_by=sr_curated.get("reviewer") or gm.get("scientific_reviewed_by"),
        last_validator=gm.get("last_validator"),
        sorry_free=gm.get("sorry_free", False),
    )
    production_signed = production_is_signed(_production_scope(), rel_str_for_registry)
    maturity = aggregate_maturity(
        editorial, reproducibility, scientific_review["grade"],
        is_template=is_template,
        production_signed=production_signed,
    )

    return {
        "path": rel_str,
        "title": title or nb_path.stem,
        "serie": serie,
        "sous_serie": sous_serie,
        # Chemin complet et niveaux sous la série (#24994) -- `sous_serie` seul
        # ne portait que le premier segment et aplatissait DataScienceWithAgents
        # (113 carnets sur 3 niveaux) et Lean (159 sur 2) en sections plates.
        "sous_serie_path": sous_serie_path,
        "sous_serie_levels": sous_serie_levels,
        "kernel": kernel,
        # Technologie resolue depuis le `metadata` (#29416) ; le noyau brut reste lisible.
        "technology": technology,
        "status": status,
        # Axes déclarés indépendants du statut historique basé sur le chemin.
        "difficulte": qualification["difficulte"] if qualification else None,
        "recherche": qualification["recherche"] if qualification else None,
        "qualification_justification": qualification["justification"] if qualification else None,
        # Jugement editorial curé (registre, #15080 critere 4) : a quoi SERT le
        # notebook pour un etudiant. Independant de `status` par construction --
        # un corrige resolu est READY et inutilisable comme sujet ; un enonce
        # sans support peut etre un vrai sujet ouvert.
        "pedagogical_role": _load_pedagogical_roles_registry().get(rel_str, ""),
        "maturity": maturity,
        "editorial": editorial,
        "reproducibility": reproducibility,
        # La grade reste une CHAINE : tous les consommateurs lisent ce champ
        # tel quel. Le detail (peremption, empreintes, preuves) vit a cote,
        # pour que l'ajout n'oblige personne a changer sa lecture.
        "scientific_review": scientific_review["grade"],
        "scientific_review_stale": scientific_review["stale"],
        "scientific_review_detail": scientific_review,
        "production_signed": production_signed,
        "last_success_sha": gm.get("last_success_sha", ""),
        "executed_at": gm.get("executed_at", ""),
        "forensic_category": gm.get("forensic_category", ""),
        "duree_estimee": estimate_duration(len(code_cells), kernel, requirements),
        "resource_cost": {
            "schema": 1,
            "execution": measure_execution_cost(code_cells, requirements),
            "creation": classify_creation_cost(gm),
        },
        "owner_logique": OWNER_MAP.get(serie, ""),
        "last_validation": gm.get("last_validation", ""),
        "last_validator": gm.get("last_validator", ""),
        "issue_pr_associee": ", ".join(gm.get("issues_prs", [])),
        "cells_total": len(cells),
        "cells_code": len(code_cells),
        "cells_markdown": md_cells,
        "cells_with_outputs": code_with_outputs,
        "cells_without_outputs": code_without_outputs,
        "requires_api": requirements["requires_api"],
        "requires_gpu": requirements["requires_gpu"],
        "requires_cloud": requirements["requires_cloud"],
        "requires_wsl": requirements["requires_wsl"],
        "executable_locally": (
            not requirements["requires_api"]
            and not requirements["requires_gpu"]
            and not requirements["requires_cloud"]
            and not requirements["requires_wsl"]
        ),
    }


# Fields derived from git history that may be more up-to-date on origin/main
# than on the current branch. These should be preserved from origin/main
# for entries that were NOT modified on the current branch.
CURATED_GIT_FIELDS = (
    "last_validation", "last_validator", "issue_pr_associee",
    "last_success_sha", "executed_at", "forensic_category",
    "scientific_reviewed_by", "head_sha",
)


def _load_main_catalog() -> dict[str, dict]:
    """Load the catalog from origin/main via git show.

    Returns a dict keyed by notebook path with the full entry dict.
    Returns empty dict if not in a git repo or file doesn't exist on main.
    """
    try:
        result = subprocess.run(
            ["git", "show", "origin/main:COURSE_CATALOG.generated.json"],
            capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=str(REPO_ROOT), timeout=15,
        )
        if result.returncode != 0:
            return {}
        import json as _json
        data = _json.loads(result.stdout)
        return {e["path"]: e for e in data if "path" in e}
    except (subprocess.TimeoutExpired, FileNotFoundError, ValueError):
        return {}


# Registre curé `scientific_reviewed_by` (c.997, issue #14831 voie 1) — analogue
# au pattern `editorial-review-registry.md` (c.764, axe 1). Le registre whitelist
# YAML pose le signal canonique : sans signal, classify_scientific_review retombe
# sur UNREVIEWED (design délibéré cf #8051). Le champ est dans CURATED_GIT_FIELDS
# (l.949) donc préservable par _merge_curated_fields.
def _registry_entry_is_usable(entry) -> bool:
    """Une entree de registre porte-t-elle un signal exploitable ?

    Depuis #14831, **`confidence` suffit** : une appreciation de risque n'est pas
    une relecture, et les entrees qui en portent une n'ont pas de `reviewer` par
    conception. Exiger `reviewer` jetait 77 entrees sur 80 (mesure du
    2026-09-21) sans rien signaler -- le registre paraissait simplement vide.

    `reviewer` reste accepte seul : les entrees anterieures a #14831 continuent
    d'etre lues, et leur relecteur est rendu comme preuve a cote.

    Les entrees gabarit (`<chemin ...>`) sont ecartees dans tous les cas.
    """
    if not entry or not entry.get("notebook_path"):
        return False
    for champ in ("notebook_path", "reviewer", "evidence_pr", "confidence"):
        if "<" in (entry.get(champ) or ""):
            return False
    return bool(entry.get("confidence") or entry.get("reviewer"))


def _load_scientific_review_registry() -> dict[str, dict]:
    """Load the curated scientific review registry (cf scientific-review-registry.md).

    Returns a dict keyed by notebook_path with the FULL entry as value (#14831,
    sign-off user 2026-09-21) : l'axe a besoin de `confidence` et de
    `reviewed_code_sha`, plus seulement du nom du relecteur.

    Empty dict si le registre est absent ou malforme (fail-OPEN : ne lève pas,
    retombe sur UNASSESSED — l'absence d'appreciation, pas un mauvais score).
    """
    registry_path = REPO_ROOT / "docs" / "notebook-metadata" / "scientific-review-registry.md"
    if not registry_path.exists():
        return {}
    try:
        text = registry_path.read_text(encoding="utf-8")
        # Parse YAML fenced blocks (simplified — analogue à check_scientific_review.py).
        import re as _re
        yaml_blocks = _re.findall(r"```yaml\s*\n(.*?)```", text, _re.DOTALL)
        registry = {}
        for block in yaml_blocks:
            current = None
            for line in block.splitlines():
                stripped = line.strip()
                if not stripped or stripped.startswith("#"):
                    continue
                if stripped.startswith("- "):
                    if _registry_entry_is_usable(current):
                        registry[current["notebook_path"]] = dict(current)
                    kv = stripped[2:]
                    key, _, value = kv.partition(":")
                    current = {key.strip(): value.strip().strip('"').strip("'")}
                elif current is not None and ":" in stripped:
                    key, _, value = stripped.partition(":")
                    current[key.strip()] = value.strip().strip('"').strip("'")
            if _registry_entry_is_usable(current):
                registry[current["notebook_path"]] = dict(current)
        return registry
    except (UnicodeDecodeError, ValueError):
        return {}


# --- Registre des roles pedagogiques (#15080, critere 4) ----------------------
#
# Aucun champ du catalogue ne dit A QUOI SERT le notebook pour un etudiant.
# `status: READY` signifie « s'execute proprement » et se lit a tort « pret a
# etre confie a un etudiant » : un corrige entierement resolu est READY et
# inutilisable comme sujet. Le role pedagogique est un jugement editorial --
# pas derivable du fichier -- donc il vit dans un registre whitelist cure,
# sur le pattern de scientific-review-registry.md (axe 3, c.997).
PEDAGOGICAL_ROLES_REGISTRY_PATH = (
    REPO_ROOT / "docs" / "notebook-metadata" / "pedagogical-roles-registry.md"
)

# Vocabulaire ferme (issue #15080 : « a minima : sujet ouvert / corrige /
# demonstration de methode »). Valeurs machines anglaises, alignees sur le
# vocabulaire du reste du catalogue (READY/DEMO/...).
PEDAGOGICAL_ROLE_VOCAB = frozenset({"open_subject", "worked_solution", "method_demo"})


@lru_cache(maxsize=1)
def _load_pedagogical_roles_registry() -> dict[str, str]:
    """Load the curated pedagogical-roles registry.

    Returns a dict keyed by notebook path (POSIX, relative to
    MyIA.AI.Notebooks/) with the role token as value. Fail-OPEN : registre
    absent ou malforme -> dict vide (le champ vaut alors "" partout, comme
    ``owner_logique`` sans mapping) ; une valeur hors vocabulaire est ecartee
    avec un avertissement plutot que d'inventer un role non declare.
    """
    if not PEDAGOGICAL_ROLES_REGISTRY_PATH.exists():
        return {}
    entries: dict[str, str] = {}
    try:
        text = PEDAGOGICAL_ROLES_REGISTRY_PATH.read_text(encoding="utf-8")
        for block in re.findall(r"```yaml\s*\n(.*?)```", text, re.DOTALL):
            current: dict[str, str] = {}
            for line in block.splitlines():
                s = line.strip()
                if not s or s.startswith("#"):
                    continue
                if s.startswith("- "):
                    _flush_role_entry(current, entries)
                    current = {}
                    s = s[2:]
                if ":" in s:
                    key, _, value = s.partition(":")
                    current[key.strip()] = value.strip().strip('"').strip("'")
            _flush_role_entry(current, entries)
        return entries
    except (UnicodeDecodeError, ValueError) as exc:
        print(f"Warning: pedagogical-roles registry illisible ({exc!r})", file=sys.stderr)
        return {}


def _flush_role_entry(current: dict[str, str], out: dict[str, str]) -> None:
    """Valide une entree du registre des roles et l'ajoute si elle est saine.

    Une entree sans ``notebook_path`` ou sans ``role``, ou dont le role sort du
    vocabulaire ferme, est ecartee (avec avertissement pour le cas hors
    vocabulaire) -- jamais devinee.
    """
    path = (current.get("notebook_path") or "").strip()
    role = (current.get("role") or "").strip()
    if not path or not role:
        return
    # Gabarit de schema (§2 du registre) : les placeholders <...> ne sont pas
    # des entrees -- rejet silencieux, pattern de _registry_entry_is_usable.
    if "<" in path or "<" in role:
        return
    if role not in PEDAGOGICAL_ROLE_VOCAB:
        print(
            f"Warning: pedagogical role hors vocabulaire ({role!r}) "
            f"pour {path} -- entree ecartee",
            file=sys.stderr,
        )
        return
    out[path.replace("\\", "/")] = role


# --- Tampon PRODUCTION (#14831, sign-off user 2026-09-21) --------------------
#
# PRODUCTION n'est pas une propriete du fichier : c'est la signature du
# responsable pedagogique, qui juge le notebook finalise pour etre utilise en
# cours PAR D'AUTRES. L'auteur enseigne lui-meme sur les beta et les beta-teste
# avec ses etudiants -- « ca n'est pas forcement un probleme ». Un notebook non
# tranche reste donc BETA, et c'est le verdict correct, pas un manque.
#
# La surface de decision est la colonne « Verdict » du tableau « La passe par
# serie » de production-scope.md : 13 lignes, une reponse par ligne. La strate A
# en dessous ENUMERE les 99 chemins signes par ces reponses.
#
# **Le join ligne -> chemins passe par le commentaire de groupe** de la strate A
# (`<!-- MyIA.AI.Notebooks/... -->`), resolu via le notebook « Tete de serie ».
# Deux autres joins ont ete mesures sur le document reel et rejetes :
#   - par LIBELLE de serie : aucune correspondance dans le catalogue, devine ;
#   - par REPERTOIRE de la tete : sous-signe (90/99) -- SmartContracts s'etale
#     sur `00-Foundations` et `01-Solidity-Foundation`.
# Le join retenu rend 13 groupes / 99 chemins, et resout 12 des 13 lignes avec
# un N conforme a la table.
PRODUCTION_SCOPE_PATH = REPO_ROOT / "docs" / "notebook-metadata" / "production-scope.md"

# Ce qui vaut signature dans la colonne Verdict. Fail-CLOSED : tout ce qui n'est
# pas reconnu laisse la serie NON signee. Une colonne vide -- l'etat actuel des
# 13 lignes -- ne signe rien, et c'est l'etat correct tant que le user n'a pas
# repondu.
_PRODUCTION_YES = ("oui", "yes", "o")

_SCOPE_STRATE_RE = re.compile(r"^##\s+Strate\s+([ABC])\b")
_SCOPE_GROUP_RE = re.compile(r"^<!--\s*(\S+)\s*-->$")
_SCOPE_ITEM_RE = re.compile(r"^- \[([ xX])\]\s*`([^`]+)`")


_PRODUCTION_SCOPE_CACHE: dict = {}


def _production_scope() -> dict:
    """Scope memoise : sans ca le document serait relu 1124 fois."""
    if "v" not in _PRODUCTION_SCOPE_CACHE:
        scope = _load_production_scope()
        for warn in scope.get("unresolved", []):
            print("WARN production-scope: %s" % warn, file=sys.stderr)
        _PRODUCTION_SCOPE_CACHE["v"] = scope
    return _PRODUCTION_SCOPE_CACHE["v"]


def _load_production_scope(scope_path=None) -> dict:
    """Lit le tampon de production. Fail-CLOSED, et silencieux si le doc est absent.

    Rend ``{"signed": set[str], "unresolved": list[str]}`` ou ``signed`` porte des
    chemins de notebook **exacts**, tels qu'ecrits dans la strate A.

    ``unresolved`` nomme les lignes qui signent mais dont la tete de serie ne
    resout aucun groupe : elles ne signent alors RIEN, et l'appelant le dit. Une
    ligne qui signe zero notebook en silence est la panne que ce champ existe
    pour rendre impossible.
    """
    path = Path(scope_path) if scope_path else PRODUCTION_SCOPE_PATH
    out: dict = {"signed": set(), "unresolved": []}
    if not path.exists():
        return out
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return out

    strate = group = None
    groups: dict = {}
    rows = []
    for line in text.splitlines():
        s = line.strip()
        m = _SCOPE_STRATE_RE.match(s)
        if m:
            strate, group = m.group(1), None
            continue
        if s.startswith("## "):
            strate, group = None, None
            continue
        m = _SCOPE_GROUP_RE.match(s)
        if m:
            group = m.group(1)
            continue
        m = _SCOPE_ITEM_RE.match(s)
        if m and strate == "A":
            ticked, nb = m.group(1).lower() == "x", m.group(2)
            groups.setdefault(group, []).append(nb)
            # Une case cochee vaut signature par elle-meme : c'est le meme geste,
            # pose notebook par notebook au lieu de serie par serie.
            if ticked:
                out["signed"].add(nb)
            continue
        if s.startswith("|") and not s.startswith("|--"):
            cells = [c.strip() for c in s.strip("|").split("|")]
            if len(cells) == 5 and cells[0].lower() not in ("serie", "série"):
                rows.append(cells)

    for serie, _cours, tete, _n, verdict in rows:
        low = verdict.lower()
        head = low.split("sauf")[0].strip().strip("*` ")
        if head not in _PRODUCTION_YES:
            continue
        base = tete.strip("` ")
        hits = [g for g, paths in groups.items()
                if any(nb.endswith("/" + base) for nb in paths)]
        if len(hits) != 1:
            out["unresolved"].append(
                "%s -- tete de serie %r resout %d groupe(s) de strate A"
                % (serie, base, len(hits))
            )
            continue
        # « oui sauf X » : une exclusion nommee l'emporte toujours sur la
        # signature de sa serie -- l'inverse transformerait une reserve en
        # approbation.
        excluded = []
        if "sauf" in low:
            rest = verdict.split("sauf", 1)[1]
            excluded = [n.strip().strip("`*, ") for n in rest.replace(";", ",").split(",")]
            excluded = [n for n in excluded if n]
        for nb in groups[hits[0]]:
            if any(nb.endswith("/" + n) or Path(nb).name == n for n in excluded):
                continue
            out["signed"].add(nb)
    return out


def production_is_signed(scope: dict, notebook_path: str) -> bool:
    """Le tampon couvre-t-il CE notebook ? Comparaison de chemins exacts.

    Le document ecrit ses chemins en separateurs POSIX ; l'appelant peut porter
    des separateurs Windows. La normalisation est la seule tolerance accordee --
    aucune correspondance approximative, aucun repli sur le nom de fichier seul,
    qui signerait des homonymes d'autres series.
    """
    if not scope or not scope.get("signed"):
        return False
    norm = str(notebook_path).replace("\\", "/").lstrip("./")
    return norm in scope["signed"]


def _merge_curated_fields(
    entries: list[dict],
    main_catalog: dict[str, dict],
) -> list[dict]:
    """Preserve curated git fields from origin/main for unchanged entries.

    When running from a branch that is behind main, git log won't include
    commits that landed on main after the branch diverged. This causes
    last_validation/last_validator/issue_pr_associee to be blanked for
    entries not touched on the current branch.

    This function merges the curated fields from origin/main's catalog
    into the freshly generated entries, preserving the more complete data.
    """
    if not main_catalog:
        return entries

    merged_count = 0
    for entry in entries:
        path = entry.get("path", "")
        main_entry = main_catalog.get(path)
        if not main_entry:
            continue

        cur_date = entry.get("last_validation", "") or ""
        main_date = main_entry.get("last_validation", "") or ""
        # origin/main is authoritative for curated git history. A branch behind main
        # computes an OLDER (or empty) last_validation for notebooks it did not touch,
        # because its `git log` is missing the commits that landed on main after the
        # branch diverged. Writing that out silently reverts main's curated metadata
        # on merge (stale-catalog-silent-revert). Take main's whole triple whenever
        # main's date is more recent, or backfill fields the branch left empty.
        # ISO YYYY-MM-DD compares lexicographically; a genuine re-validation committed
        # on the branch carries the newest date, so it still wins.
        prefer_main = bool(main_date) and (not cur_date or main_date > cur_date)
        changed = False
        for field in CURATED_GIT_FIELDS:
            main_val = main_entry.get(field, "")
            cur_val = entry.get(field, "")
            if main_val and (prefer_main or not cur_val) and cur_val != main_val:
                entry[field] = main_val
                changed = True
        if changed:
            merged_count += 1

    if merged_count:
        print(f"Preserved curated fields from origin/main for {merged_count} entries")

    return entries


# --- Editorial-review registry promotion (issue #8051, c.763/c.764) -----------
#
# classify_editorial() never emits FINAL by design: a structural heuristic cannot
# assert editorial maturity. A merged third-party review recorded in the curated
# whitelist `docs/notebook-metadata/editorial-review-registry.md` is the human
# signal that promotes FINAL. The validator `scripts/audit/check_editorial_review.py`
# checks the registry's coherence; THIS function is the downstream "catalogue
# patch" the classify_editorial() docstring refers to — it consumes the registry
# and applies the promotion so whitelisted notebooks reach editorial=FINAL in the
# generated catalogue (and propagate to the retro-compat `maturity` aggregate).

EDITORIAL_REGISTRY_PATH = REPO_ROOT / "docs" / "notebook-metadata" / "editorial-review-registry.md"

# review_scope values that warrant an editorial promotion to FINAL. Per registry
# §3.2, typo/pedagogie alone do not guarantee technical truthfulness.
PROMOTING_REVIEW_SCOPES = ("factual", "substance", "full")


def _load_editorial_registry(registry_path=None):
    """Parse the editorial-review whitelist YAML embedded in the registry markdown.

    Returns a dict keyed by notebook_path -> {reviewer, review_date, evidence_pr,
    review_scope, notes}. Returns {} if the file is missing or unparseable: the
    registry is optional, and its absence leaves every entry at the structural
    editorial classification emitted by classify_editorial().

    The registry markdown embeds one or more fenced YAML blocks (schema example
    in §2 + the curated pilot entries in §4). Only entries whose notebook_path
    looks like a real relative path (ends with ``.ipynb`` and contains no ``<``)
    are kept, so the §2 placeholder schema block is filtered out.
    """
    path = registry_path or EDITORIAL_REGISTRY_PATH
    if not Path(path).exists():
        return {}
    import re
    import yaml  # PyYAML — part of repo tooling (cf check_twin_parity.py, #8057)
    text = Path(path).read_text(encoding="utf-8")
    fence = "`" * 3
    blocks = re.findall(fence + r"yaml\n(.*?)" + fence, text, re.DOTALL)
    registry = {}
    for block in blocks:
        # Drop full-line comments (the pilot block carries a curation header).
        lines = [ln for ln in block.split("\n") if not ln.lstrip().startswith("#")]
        cleaned = "\n".join(lines).strip()
        if not cleaned:
            continue
        try:
            parsed = yaml.safe_load(cleaned)
        except yaml.YAMLError:
            continue
        if not isinstance(parsed, list):
            continue
        for entry in parsed:
            if not isinstance(entry, dict):
                continue
            nb_path = entry.get("notebook_path")
            if (not isinstance(nb_path, str)
                    or not nb_path.endswith(".ipynb")
                    or "<" in nb_path):
                continue
            review_date = entry.get("review_date")
            # PyYAML parses bare ISO dates (2026-07-22) as datetime.date, which
            # json.dumps cannot serialize — coerce to its ISO string form.
            if hasattr(review_date, "isoformat"):
                review_date = review_date.isoformat()
            registry[nb_path] = {
                "reviewer": entry.get("reviewer"),
                "review_date": review_date,
                "evidence_pr": entry.get("evidence_pr"),
                "review_scope": entry.get("review_scope"),
                "notes": entry.get("notes"),
            }
    return registry


def _apply_editorial_review_promotion(entries, registry=None):
    """Promote whitelisted notebooks' editorial axis BETA -> FINAL (issue #8051).

    Eligibility mirrors `editorial-review-registry.md` §3.1/§3.2:
      - notebook_path is present in the registry;
      - reviewer != owner_logique (no self-review promotion, §3.1 #4);
      - review_scope in (factual, substance, full) (§3.2);
      - the entry is not a TEMPLATE (templates keep their own axis).

    On promotion: set ``editorial = FINAL``, populate ``editorial_reviewed_by``
    (+ review_date / evidence_pr for traceability), and recompute the retro-compat
    ``maturity`` aggregate so FINAL propagates (BETA -> PRODUCTION when repro and
    review axes are sufficient).
    """
    if registry is None:
        registry = _load_editorial_registry()
    if not registry:
        return entries

    promoted = 0
    for entry in entries:
        if entry.get("maturity") == "TEMPLATE":
            continue
        review = registry.get(entry.get("path", ""))
        if not review:
            continue
        reviewer = review.get("reviewer")
        scope = review.get("review_scope")
        if not reviewer or reviewer == entry.get("owner_logique"):
            continue  # §3.1 #4 auto-review guard
        if scope not in PROMOTING_REVIEW_SCOPES:
            continue  # §3.2 scope guard
        entry["editorial"] = "FINAL"
        entry["editorial_reviewed_by"] = reviewer
        if review.get("review_date"):
            entry["editorial_review_date"] = review["review_date"]
        if review.get("evidence_pr"):
            entry["editorial_review_evidence_pr"] = review["evidence_pr"]
        # Recompute retro-compat maturity so FINAL propagates downstream.
        entry["maturity"] = aggregate_maturity(
            entry["editorial"],
            entry.get("reproducibility", "UNTESTED"),
            entry.get("scientific_review", "UNASSESSED"),
            is_template=False,
            production_signed=bool(entry.get("production_signed")),
        )
        promoted += 1

    if promoted:
        print(f"Applied editorial-review promotion (BETA->FINAL) for {promoted} entries")
    return entries


def _git_tracked_files() -> set[str] | None:
    """Return set of git-tracked relative paths, or None if not in a git repo."""
    try:
        result = subprocess.run(
            ["git", "ls-files", "-z", "--", "MyIA.AI.Notebooks/"],
            capture_output=True, text=False, cwd=str(REPO_ROOT),
        )
        if result.returncode != 0:
            return None
        return set(result.stdout.decode("utf-8").strip("\x00").split("\x00"))
    except FileNotFoundError:
        return None


def scan_all_notebooks(
    pedagogical: bool = True,
    series_filter: str | None = None,
    git_meta: dict | None = None,
    git_tracked_only: bool = False,
    exclusions: Counter[str] | None = None,
) -> list[dict]:
    """Scan all notebooks and return catalog entries.

    Quand ``exclusions`` est fourni (un ``collections.Counter``), chaque
    notebook écarté du catalogue y est compté sous son motif exact, dans
    l'ordre de précédence réel des règles du scan — pour que l'écart
    arbre/catalogue se réconcilie par construction et qu'aucune alarme
    « catalogue incomplet » ne puisse confondre une exclusion voulue avec
    un notebook oublié (#15606 point 2). La règle est documentée dans
    scripts/notebook_tools/README.md (section Catalogue).
    """
    tracked = _git_tracked_files() if git_tracked_only else None
    try:
        qualification_manifest = load_manifest(REPO_ROOT / "docs/curriculum/qualification/manifest.json")
    except FileNotFoundError:
        # Un ancien checkout peut ne pas encore porter le manifeste.
        qualification_manifest = {}
    entries = []
    dirs = sorted(NOTEBOOKS_DIR.iterdir()) if not series_filter else [
        NOTEBOOKS_DIR / series_filter
    ]

    def _count(motif: str, nb_path: Path) -> None:
        if exclusions is not None:
            exclusions[motif] += 1

    for series_dir in dirs:
        if not series_dir.is_dir():
            continue
        if series_dir.name in EXCLUDE_ALWAYS or series_dir.name.startswith("."):
            for nb_path in sorted(series_dir.rglob("*.ipynb")):
                if tracked and str(nb_path.relative_to(REPO_ROOT)).replace("\\", "/") not in tracked:
                    continue
                _count(f"serie_exclue:{series_dir.name}", nb_path)
            continue

        for nb_path in sorted(series_dir.rglob("*.ipynb")):
            if tracked and str(nb_path.relative_to(REPO_ROOT)).replace("\\", "/") not in tracked:
                _count("git_non_tracke", nb_path)
                continue
            if pedagogical and nb_path.stem.endswith("_executed"):
                _count("suffixe_executed", nb_path)
                continue
            parts = nb_path.relative_to(series_dir).parts
            always_part = next(
                (part for part in parts if part in EXCLUDE_ALWAYS), None
            )
            if always_part is not None:
                _count(f"segment_exclu:{always_part}", nb_path)
                continue
            if pedagogical and any(
                exc in str(nb_path.relative_to(series_dir))
                for exc in EXCLUDE_PEDAGOGICAL
            ):
                motif = next(
                    exc for exc in sorted(EXCLUDE_PEDAGOGICAL)
                    if exc in str(nb_path.relative_to(series_dir))
                )
                _count(f"pedagogical:{motif}", nb_path)
                continue
            entry = analyze_notebook(
                nb_path, pedagogical, git_meta=git_meta,
                qualification_manifest=qualification_manifest,
            )
            if entry:
                entries.append(entry)
            else:
                _count("json_illisible", nb_path)

    # Le scan itère les RÉPERTOIRES de série : un .ipynb posé directement à la
    # racine de MyIA.AI.Notebooks/ n'est jamais visité (#15606 — GradeBook.ipynb
    # est l'instance vivante). Compté sous son propre motif pour que la
    # réconciliation arbre/catalogue ne laisse aucun écart inexpliqué.
    if exclusions is not None and not series_filter:
        for nb_path in sorted(NOTEBOOKS_DIR.glob("*.ipynb")):
            if tracked and str(nb_path.relative_to(REPO_ROOT)).replace("\\", "/") not in tracked:
                continue
            exclusions["racine_non_parcourue"] += 1

    return entries


# Bucket label for notebooks that live directly at serie root (no sous-serie).
ROOT_BUCKET = "Racine"


def _md_escape_cell(text: str) -> str:
    """Escape Markdown-sensitive characters inside a table cell (#15490).

    Pipes break the cell, backticks switch to code spans, square brackets open
    link syntax -- all three appear in real notebook titles/kernels.
    Backslash is escaped first so it cannot counterfeit the other escapes.
    """
    text = text.replace("\\", "\\\\")
    text = text.replace("|", "\\|")
    text = text.replace("`", "\\`")
    text = text.replace("[", "\\[")
    text = text.replace("]", "\\]")
    return text


def _md_href(path: str) -> str:
    """Percent-encode a repo-relative path for use as a Markdown href.

    Spaces, accents and parentheses must not leak into the URL: GitHub would
    break the link at the first space. '/' stays literal (path separators).
    '&' also stays literal: it is a legal URL sub-delim that Markdown handles
    raw, and Quarto's link resolver does NOT decode %26 -- encoding it broke
    the 3 ML.Net `Data&Features` links at render time (measured, #15490).
    """
    return quote(path, safe="/&")


def _serie_buckets(items: list[dict]) -> list[tuple[str, list[dict]]]:
    """Group a serie's entries by full sous-serie path; root notebooks under Racine.

    Le bucket est le CHEMIN COMPLET de sous-série (#24994) : un carnet
    ``Serie/A/B/nb.ipynb`` vit sous ``A/B``, pas sous ``A`` -- chaque niveau de
    l'arbre reste visible jusqu'au carnet, et les buckets restent disjoints
    (leur somme réconcilie le total de la série, cf l'assertion des tests).
    Markdown plafonne les headings à h6 alors que l'arbre réel descend à 5
    niveaux de sous-série (mesuré #24994) : une heading par bucket portant le
    chemin complet tient à toute profondeur, là où des headings imbriqués par
    niveau casseraient. Les entrées synthétiques qui ne portent que
    ``sous_serie`` (tests, consommateurs tiers) retombent sur ce champ.

    Deterministic order: Racine first, then paths alphabetically
    (case-insensitive, exact case as tiebreaker).
    """
    buckets: dict[str, list[dict]] = {}
    for e in items:
        name = e.get("sous_serie_path") or e.get("sous_serie") or ROOT_BUCKET
        buckets.setdefault(name, []).append(e)
    return sorted(
        buckets.items(),
        key=lambda kv: (kv[0] != ROOT_BUCKET, kv[0].lower(), kv[0]),
    )


def _serie_order(by_serie: dict[str, list[dict]]) -> list[str]:
    """SERIES_ORDER first (only series present), then the rest, sorted.

    A serie absent from SERIES_ORDER used to be silently dropped from the
    report; it must still render (#15490).
    """
    listed = [s for s in SERIES_ORDER if s in by_serie]
    rest = sorted(s for s in by_serie if s not in SERIES_ORDER)
    return listed + rest


def generate_markdown_report(entries: list[dict], repo_root: Path | None = None) -> str:
    """Generate the human-readable Markdown catalog page (#15490).

    Deterministic: no wall-clock timestamp -- two generations at the same SHA
    are byte-identical. Entries are re-sorted by path so the report does not
    depend on the caller's ordering.

    Structure:
      - Status/Maturity summaries rendered from the DATA (any status or
        maturity value present appears -- no closed list that would hide
        NO_CODE or a future value);
      - an aggregate table serie x sous-serie whose rows sum to the grand
        total (reconciliation is asserted by tests);
      - per-serie sections (SERIES_ORDER first, unknown series after),
        each split into sous-serie buckets (root notebooks under Racine);
      - one row per notebook: full canonical basename (clickable link to the
        real path when the target exists under ``repo_root``, plain text +
        ``(missing)`` marker otherwise) DISTINCT from the pedagogical title.

    ``repo_root=None`` checks targets against the module's REPO_ROOT.
    """
    root = Path(repo_root) if repo_root is not None else REPO_ROOT
    ordered = sorted(entries, key=lambda e: e.get("path", ""))

    by_serie: dict[str, list[dict]] = {}
    status_counts: dict[str, int] = {}
    maturity_counts: dict[str, int] = {}
    for e in ordered:
        by_serie.setdefault(e["serie"], []).append(e)
        status_counts[e["status"]] = status_counts.get(e["status"], 0) + 1
        m = e.get("maturity", "UNKNOWN")
        maturity_counts[m] = maturity_counts.get(m, 0) + 1

    lines = [
        # Quarto takes the browser-tab title from frontmatter pagetitle;
        # without it the rendered page is titled by its file slug
        # ("course_catalog.generated", measured 03/11 on #10921 criterion 5).
        # The README pages get theirs from hand-written frontmatter (#24259);
        # this file is generated, so the generator owns its title.
        "---",
        "pagetitle: \"CoursIA Notebook Catalog\"",
        "---",
        "",
        # Page-scoped responsive guard: the 8-column notebook tables are wider
        # than a ~400px viewport; without this rule the PAGE itself scrolls
        # horizontally on mobile (measured: 904px scrollWidth at 400px). The
        # style only ships in this generated page, so the rest of the Quarto
        # site is untouched. GitHub MD rendering sanitizes <style> -- harmless.
        "<style>",
        "/* Wide catalog tables scroll inside the page -- never widen the page (#15490). */",
        "#quarto-document-content table { display: block; overflow-x: auto; }",
        "</style>",
        "",
        "# CoursIA Notebook Catalog",
        "",
        f"Total notebooks: {len(ordered)}",
        "",
        "## Status Summary",
        "",
    ]
    for status in sorted(status_counts):
        lines.append(f"- **{status}**: {status_counts[status]}")
    lines.append(f"- **TOTAL**: {len(ordered)}")

    # Par technologie, pas par alias de noyau (#29416) ; le noyau brut reste lisible.
    lines.extend(technology_summary_lines(ordered))

    lines.extend(["", "## Maturity Summary", ""])
    for maturity in sorted(maturity_counts):
        lines.append(f"- **{maturity}**: {maturity_counts[maturity]}")
    lines.append(f"- **TOTAL**: {len(ordered)}")

    series = _serie_order(by_serie)

    # Aggregate serie/sous-serie table: every row is a disjoint bucket, so the
    # column sums to the grand total exactly (asserted in tests).
    lines.extend(["", "## Series / Sub-series Totals", ""])
    lines.append("| Series | Sub-series | Notebooks |")
    lines.append("|--------|-----------|-----------|")
    for serie in series:
        for bucket_name, bucket_items in _serie_buckets(by_serie[serie]):
            lines.append(
                f"| {_md_escape_cell(serie)} | {_md_escape_cell(bucket_name)} "
                f"| {len(bucket_items)} |"
            )
    lines.append(f"| **TOTAL** | | **{len(ordered)}** |")

    lines.extend(["", "## By Series", ""])
    for serie in series:
        items = by_serie[serie]
        statuses: dict[str, int] = {}
        maturities: dict[str, int] = {}
        for e in items:
            statuses[e["status"]] = statuses.get(e["status"], 0) + 1
            m = e.get("maturity", "UNKNOWN")
            maturities[m] = maturities.get(m, 0) + 1
        status_str = ", ".join(
            f"{_md_escape_cell(s)}:{c}" for s, c in sorted(statuses.items())
        )
        mat_str = ", ".join(
            f"{_md_escape_cell(m)}:{c}" for m, c in sorted(maturities.items())
        )
        lines.append(f"### {serie} ({len(items)} notebooks) — {status_str} | {mat_str}")
        lines.append("")
        for bucket_name, bucket_items in _serie_buckets(items):
            lines.append(f"#### {bucket_name} ({len(bucket_items)})")
            lines.append("")
            lines.append(
                "| # | Notebook | Title | Kernel | Status | Maturity | Difficulté | Recherche | Duration | Owner |"
            )
            lines.append(
                "|---|----------|-------|--------|--------|----------|------------|----------|----------|-------|"
            )
            for i, e in enumerate(bucket_items, 1):
                basename = Path(e["path"]).name if e.get("path") else ""
                # Entry paths are relative to MyIA.AI.Notebooks/, but the MD
                # artifact lives at repo root: the href AND the existence
                # check both need the MyIA.AI.Notebooks/ prefix.
                rel_link = (
                    f"{NOTEBOOKS_DIR.name}/{e['path']}" if e.get("path") else ""
                )
                target = root / rel_link if rel_link else None
                if target is not None and target.exists():
                    notebook_cell = (
                        f"[{_md_escape_cell(basename)}]({_md_href(rel_link)})"
                    )
                else:
                    # Missing target: a link would 404 the rendered page --
                    # keep the basename visible and SIGNAL the absence.
                    notebook_cell = f"{_md_escape_cell(basename)} *(missing)*"
                title = _md_escape_cell(truncate_at_word(e["title"], 50))
                kernel = _md_escape_cell(truncate_at_word(e["kernel"], 30))
                status_cell = _md_escape_cell(str(e.get("status", "")))
                maturity_cell = _md_escape_cell(
                    str(e.get("maturity", "UNKNOWN"))
                )
                duration_cell = _md_escape_cell(
                    str(e.get("duree_estimee", ""))
                )
                owner_cell = _md_escape_cell(
                    str(e.get("owner_logique", ""))
                )
                lines.append(
                    f"| {i} | {notebook_cell} | {title} | {kernel} "
                    f"| {status_cell} | {maturity_cell} | "
                    f"{_md_escape_cell(str(e.get('difficulte') or '—'))} | "
                    f"{_md_escape_cell(str(e.get('recherche') or '—'))} | "
                    f"{duration_cell} | {owner_cell} |"
                )
            lines.append("")

    # Requirements summary
    req_counts = {
        "API": sum(1 for e in entries if e["requires_api"]),
        "GPU": sum(1 for e in entries if e["requires_gpu"]),
        "Cloud": sum(1 for e in entries if e["requires_cloud"]),
        "WSL": sum(1 for e in entries if e["requires_wsl"]),
        "Local": sum(1 for e in entries if e["executable_locally"]),
    }
    lines.extend(["", "## Requirements", ""])
    for req, count in req_counts.items():
        lines.append(f"- **{req}**: {count} notebooks")

    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(
        description="Generate CoursIA notebook catalog"
    )
    parser.add_argument(
        "--json-only", action="store_true",
        help="Output JSON only (no markdown)",
    )
    parser.add_argument(
        "--md-only", action="store_true",
        help="Output markdown only (no JSON)",
    )
    parser.add_argument(
        "--series", type=str, default=None,
        help="Scan only a specific series",
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Print status summary and exit",
    )
    parser.add_argument(
        "--audit-renommages", action="store_true",
        help=(
            "Compte les carnets dont l'historique reste coupe par un "
            "renommage (avant / apres raccord), et les renommages que "
            "rien n'explique. N'ecrit aucun catalogue."
        ),
    )
    parser.add_argument(
        "--status", type=str, default=None,
        choices=["READY", "DEMO", "RESEARCH", "BROKEN"],
        help="Filter entries by status",
    )
    parser.add_argument(
        "--maturity", type=str, default=None,
        choices=["PRODUCTION", "BETA", "TEMPLATE", "ALPHA", "DRAFT"],
        help="Filter entries by maturity level",
    )
    parser.add_argument(
        "--all", action="store_true",
        help="Include research, examples, and archive notebooks",
    )
    parser.add_argument(
        "--output-dir", type=str, default=str(REPO_ROOT),
        help="Output directory for generated files",
    )
    parser.add_argument(
        "--git-tracked-only", action="store_true",
        help="Only include notebooks tracked by git (for CI consistency)",
    )
    parser.add_argument(
        "--allow-degraded-git", action="store_true",
        help=(
            "Generate even when 'git log' fails, leaving git metadata empty. "
            "Without it a git failure aborts, rather than publishing a catalog "
            "whose scientific_review silently reads UNREVIEWED (#14831)."
        ),
    )
    args = parser.parse_args()

    if args.audit_renommages:
        try:
            rapport = audit_rename_reconnection()
        except GitMetadataUnavailable as exc:
            print(f"ERREUR: metadonnees git indisponibles -- {exc}", file=sys.stderr)
            raise SystemExit(2)
        print("=== AUDIT DU RACCORD DES RENOMMAGES ===")
        print(f"cibles du registre (carnets presents) : {rapport['cibles']}")
        print(f"AVANT -- premiere revision posterieure au renommage : {rapport['avant']}")
        print(f"APRES -- premiere revision posterieure au renommage : {rapport['apres']}")
        print(f"cibles sans aucune revision dans l'historique brut : {rapport['sans_revision']}")
        print(f"renommages NON RACCORDES : {len(rapport['non_raccordes'])}")
        for rel in rapport["non_raccordes"]:
            print(f"    {rel}")
        print(f"renommages ORPHELINS (aucun carnet actuel identifiable) : {len(rapport['orphelins'])}")
        for rel in rapport["orphelins"]:
            print(f"    {rel}")
        return

    scan_exclusions: Counter[str] = Counter()
    pedagogical = not args.all
    try:
        git_meta = build_git_metadata()
    except GitMetadataUnavailable as exc:
        print(f"ERREUR: metadonnees git indisponibles -- {exc}", file=sys.stderr)
        print(
            "  Sans elles, chaque notebook perd last_validation/last_validator, "
            "scientific_review retombe a UNREVIEWED, et _merge_curated_fields "
            "restaure justement les deux champs qui auraient revele la panne "
            "(#14831). Le catalogue produit serait vert et faux.",
            file=sys.stderr,
        )
        if not args.allow_degraded_git:
            print(
                "  Abandon sans ecrire de catalogue. Utiliser --allow-degraded-git "
                "pour generer malgre tout (hors depot git, par exemple).",
                file=sys.stderr,
            )
            sys.exit(2)
        print(
            "  --allow-degraded-git: poursuite avec des metadonnees git vides.",
            file=sys.stderr,
        )
        git_meta = {}
    forensic_meta = build_forensic_metadata()
    head_sha = get_head_sha()
    # Merge forensic metadata into git_meta (forensic wins on overlap for forensic-only keys)
    for rel, fmeta in forensic_meta.items():
        gm = git_meta.setdefault(rel, {})
        for k, v in fmeta.items():
            if k not in gm or not gm.get(k):
                gm[k] = v
        gm["head_sha"] = head_sha
    # HEAD SHA is shared across all entries (same git checkout)
    for rel in git_meta:
        git_meta[rel]["head_sha"] = head_sha
    entries = scan_all_notebooks(
        pedagogical=pedagogical, series_filter=args.series,
        git_meta=git_meta, git_tracked_only=args.git_tracked_only,
        exclusions=scan_exclusions,
    )

    # Compte des exclusions par motif (#15606 point 2) : la règle d'exclusion
    # du scan est ÉMISE à chaque run pour que l'écart arbre/catalogue se
    # réconcilie sans document humain — la réponse ne se périme pas.
    total_excl = sum(scan_exclusions.values())
    print(
        f"Scan: {len(entries)} notebooks indexes, "
        f"{total_excl} exclus par la regle (cf scripts/notebook_tools/README.md, Catalogue)"
    )
    for motif, n in sorted(scan_exclusions.items(), key=lambda kv: (-kv[1], kv[0])):
        print(f"  excluded {n:>4}  {motif}")

    # Preserve curated git fields from origin/main for entries not
    # touched on the current branch (prevents stale-branch blanching)
    main_catalog = _load_main_catalog()
    entries = _merge_curated_fields(entries, main_catalog)

    # Apply the editorial-review whitelist promotion (issue #8051): whitelisted
    # notebooks reviewed by a third party get editorial BETA -> FINAL — the
    # downstream "catalogue patch" classify_editorial() deliberately never emits.
    entries = _apply_editorial_review_promotion(entries)

    # Deterministic ordering by path. Filesystem iteration order (iterdir/rglob)
    # differs between the Linux CI runner that owns main's catalog and the Windows
    # agent machines that regenerate on feature branches, which otherwise produces
    # massive spurious reorder diffs (~1300 lines) on every regen even when no entry
    # changed. Sorting by path makes the output identical across platforms = the core
    # of idempotent regeneration.
    entries.sort(key=lambda e: e.get("path", ""))

    if args.status:
        entries = [e for e in entries if e["status"] == args.status]

    if args.maturity:
        entries = [e for e in entries if e.get("maturity") == args.maturity]

    if args.check:
        status_counts = {}
        maturity_counts = {}
        for e in entries:
            status_counts[e["status"]] = status_counts.get(e["status"], 0) + 1
            m = e.get("maturity", "UNKNOWN")
            maturity_counts[m] = maturity_counts.get(m, 0) + 1
        print(f"\nCatalog Status Summary ({len(entries)} notebooks)")
        print("=" * 40)
        for status in ["READY", "DEMO", "RESEARCH", "BROKEN"]:
            count = status_counts.get(status, 0)
            print(f"  {status:<12} {count:>4}")
        print("-" * 40)
        for maturity in ["PRODUCTION", "BETA", "TEMPLATE", "ALPHA", "DRAFT"]:
            count = maturity_counts.get(maturity, 0)
            print(f"  {maturity:<12} {count:>4}")
        print("=" * 40)
        print(f"  {'TOTAL':<12} {len(entries):>4}")
        return

    out_dir = Path(args.output_dir)

    if not args.md_only:
        json_path = out_dir / "COURSE_CATALOG.generated.json"
        # write_bytes (not write_text): Path.write_text opens in text mode,
        # which translates \n to os.linesep on Windows -> CRLF artifacts and
        # guaranteed churn vs the Linux CI that owns main's catalog (#15490).
        json_path.write_bytes(
            json.dumps(entries, indent=2, ensure_ascii=False).encode("utf-8")
        )
        print(f"JSON: {json_path} ({len(entries)} entries)")

    if not args.json_only:
        md_path = out_dir / "COURSE_CATALOG.generated.md"
        report = generate_markdown_report(entries)
        md_path.write_bytes(report.encode("utf-8"))
        print(f"MD:  {md_path}")


if __name__ == "__main__":
    main()
