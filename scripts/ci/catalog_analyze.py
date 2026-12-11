#!/usr/bin/env python3
"""La couche de DECISION de l'analyse d'un carnet (#26364, tranche T7).

``scripts/notebook_tools/generate_catalog.py`` est l'organe : il parle au
disque (le carnet, les registres), a git (les metadonnees) et a la sortie.
Sa fonction ``analyze_notebook`` melangeait deux choses : les MESURES et les
DECISIONS.

Ce module ne parle a PERSONNE : il ne lit aucun fichier, n'ecrit aucun
fichier, n'appelle aucun sous-processus, ne consulte ni l'horloge ni le
journal. Il calcule des DECISIONS a partir de donnees recues en parametre et
rend la meme entree de catalogue, au meme octet, qu'avant l'extraction.

Ce qui est decide ici : le CHEMIN du carnet (serie, sous-serie, niveaux), les
EXIGENCES (detection par mots-cles et reaffirmations par serie), le STATUT,
les TROIS AXES de maturite et leur agregat, les COUTS (duree estimee, cout
d'execution, cout de production) et l'ENTREE publiee.

Ce qui reste dans l'organe : la LECTURE du carnet sur disque (et le ``None``
rendu quand le JSON est illisible), la LECTURE des registres (revue
scientifique, roles pedagogiques, tampon de production, contrats de
capacite) et du manifeste de qualification, la MESURE des durees (les
horodatages deja ecrits dans le carnet sont DECODES par l'organe ; le module
ne lit pas l'heure, il classe les durees qu'on lui donne), le SCAN, et le
MONOLITHE ``classify_maturity``, heritage du premier modele a un axe que la
generation n'appelle plus : il reste dans l'organe, et lit ses dependances
ICI.

Un module propose, il ne fait pas autorite : il ne rend aucun code de sortie,
n'ecrit aucun fichier et n'imprime aucune ligne.
"""
from __future__ import annotations

import ast
import hashlib
import re
import unicodedata
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any, Callable, Mapping, Sequence

#: Mots-cles qui signalent une dependance a une API distante.
API_KEYWORDS = frozenset({"openai", "anthropic", "api_key", "API_KEY", "bearer", "endpoint", "SemanticKernel"})
#: Mots-cles qui signalent une dependance a un GPU.
GPU_KEYWORDS = frozenset({"cuda", "gpu", "torch.device", "ComfyUI", "VRAM"})
#: Mots-cles qui signalent une dependance a un service dans le cloud.
CLOUD_KEYWORDS = frozenset({"QuantBook", "quantconnect", "qc-api", "lean-cli", "AlgorithmImports", "QCAlgorithm"})
#: Mots-cles qui signalent une dependance a WSL.
WSL_KEYWORDS = frozenset({"wsl", "WSL"})

#: Les couts d'execution mesures, par seuil de secondes.
EXEC_COST_THRESHOLDS_SECONDS = ((60.0, "LIGHT"), (600.0, "MODERATE"),
                                (3600.0, "HEAVY"))
#: Les couts de production (proxy), par nombre de revisions.
CREATION_COST_THRESHOLDS_REVISIONS = ((2, "LIGHT"), (11, "MODERATE"),
                                      (34, "HEAVY"))

# Axe 2 — reproductibilite : depend de la categorie forensic (A/B/C/D) et de la
# coherence last_success_sha / executed_at. Ces deux dernieres infos viennent du
# forensic scan (cf scripts/notebook_tools/forensic_scan.py --with-git).
# REFERENCE (`metadata.qc_reference == true`) = QC Cloud / full-QCAlgorithm
# reference notebook, never executed locally by design (#3776) : c'est un TYPE DE
# DOCUMENT porte par `forensic_category`, pas une revendication de reproductibilite.
_FORENSIC_CATEGORY_REPRO = MappingProxyType({
    "A_ALL_EXEC_OK": "EXECUTED",
    "B_PARTIAL_EXEC": "STATIC_OK",
    "C_NEVER_EXECUTED": "UNTESTED",
    "D_HAS_ERRORS": "UNTESTED",
    "NO_CODE": "STATIC_OK",
    "PARSE_ERROR": "UNTESTED",
    "REFERENCE": "UNTESTED",
})

# Axe 3 — confiance scientifique (#14831) : l'echelle mesure le RISQUE de ce qui
# est enonce, plus la PROVENANCE de la relecture. UNASSESSED n'est pas un mauvais
# score : c'est l'absence de jugement, et c'est le defaut honnete.
SCIENTIFIC_CONFIDENCE = MappingProxyType({
    "UNASSESSED": 0,
    "ESTABLISHED": 1,
    "ADVANCED": 2,
    "RESEARCH": 3,
})

# Ce que le registre ecrit (minuscules) -> ce que le catalogue emet.
_CONFIDENCE_FROM_REGISTRY = MappingProxyType({
    "established": "ESTABLISHED",
    "advanced": "ADVANCED",
    "research": "RESEARCH",
})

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


# ---------------------------------------------------------------------------
# 1. LE CHEMIN -- la serie, la sous-serie et ses niveaux


def notebook_paths(rel_parts: Sequence[str]) -> dict[str, Any]:
    """La serie, la sous-serie et le chemin complet sous la serie.

    Profondeur reelle de l'arbre (#24994) : ``sous_serie`` garde le PREMIER
    segment (compat marqueurs/parcours qui filtrent par egalite), tandis que
    ``sous_serie_path`` / ``sous_serie_levels`` portent le chemin complet
    sous la serie -- la structure du graphe, pas seulement un affichage.
    """
    parts = tuple(rel_parts)
    return {
        "serie": parts[0] if parts else "",
        "sous_serie": parts[1] if len(parts) > 2 else "",
        "sous_serie_path": "/".join(parts[1:-1]),
        "sous_serie_levels": list(parts[1:-1]),
    }


# ---------------------------------------------------------------------------
# 2. LES EXIGENCES -- la detection et les reaffirmations par serie


def series_requirements(
    requirements: Mapping[str, Any],
    serie: str,
    rel_parts: Sequence[str],
) -> dict[str, Any]:
    """Les exigences du carnet, reaffirmees par le repertoire qui le porte.

    Les reaffirmations par repertoire sont plus fortes que la detection par
    mots-cles : un carnet Lean qui ne dit pas « wsl » en a besoin quand meme,
    et un carnet QuantConnect est un carnet cloud. Le dict recu n'est pas
    modifie : la fonction en rend un autre, egal.
    """
    out = dict(requirements)
    if serie == "QuantConnect":
        out["requires_cloud"] = True
    if serie in ("GameTheory", "SymbolicAI") and any("Lean" in p for p in rel_parts):
        out["requires_wsl"] = True
    return out


# ---------------------------------------------------------------------------
# 3. LE STATUT -- ce que le carnet fait de lui-meme


def decide_status(
    is_research: bool,
    code_cells: list,
    requirements: Mapping[str, Any],
) -> str:
    """Le statut du carnet : RESEARCH, NO_CODE, BROKEN, DEMO ou READY.

    ``is_research`` est decide par l'organe : il depend du REPERTOIRE du carnet.
    """
    # Research/archive path → RESEARCH (regardless of pedagogical flag)
    if is_research:
        return "RESEARCH"

    # No code cells at all → NO_CODE, not READY : ``all([])`` est vrai par
    # vacuite, et un carnet markdown-seil n'a rien a executer (#15080 D01).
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


# ---------------------------------------------------------------------------
# 4. LES TROIS AXES DE MATURITE


def classify_editorial(
    notebook: dict,
    code_cells: list,
    *,
    is_template: bool = False,
) -> str:
    """Axe 1 — maturite editoriale (DRAFT/ALPHA/BETA/FINAL).

    Cf docs/PARCOURS.md. Orthogonale a la reproductibilite et a la revue
    scientifique. Heuristique :

        TEMPLATE  — is_template (filenames contenant 'template')
        DRAFT     — cells_markdown / cells_total < 0.20 OU titre placeholder OU
                    premiere cellule markdown = # TODO
        ALPHA     — DRAFT non verifie ET >=1 cellule markdown d'introduction ET
                    >=1 exemple
        BETA      — cells_markdown >= 0.40 ET conclusion presente ET >=3
                    cellules code (proxy structure pedagogique)
        FINAL     — BETA + signal 'editorial_reviewed_by' dans le catalogue

    ``code_cells`` sont les cellules EFFECTIVES : le filtrage des cellules sans
    sortie vit dans l'organe, qui le partage avec les autres consommateurs.

    Le passage BETA -> FINAL necessite une intervention explicite (PR de revue
    editorial) : cette fonction n'emet jamais 'FINAL' depuis le notebook seul.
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

    # >=1 markdown d'introduction et >=1 exemple (cellule code avec outputs).
    # Les cellules recues sont les cellules EFFECTIVES : le filtrage des
    # cellules sans sortie vit dans l'organe, qui le partage avec les autres
    # consommateurs (et le filtre est idempotent).
    has_example = any(c.get("outputs") for c in code_cells)
    if has_intro and has_example:
        return "ALPHA"

    return "DRAFT"


def _sha_prefix_equal(a: str, b: str) -> bool:
    """Egalite d'abreges SHA robuste a la largeur (#24860).

    L'historique du champ ``last_success_sha`` porte des largeurs 9 et 10
    issues d'abreges non epingles ; les producteurs sont desormais epingles a 7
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
    n'est emis que si ``last_success_sha`` correspond au SHA HEAD (coherence),
    c'est-a-dire une attestation d'execution (``executed_at`` + SHA coherent),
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


def code_source_sha(notebook: dict) -> str:
    """Empreinte du CODE d'un notebook — source des cellules code, rien d'autre.

    C'est l'ancre de la retrogradation : une appreciation scientifique porte sur
    ce que le notebook CALCULE et AFFIRME, donc elle survit a l'enrichissement
    markdown et meurt au changement de code.

    **Trois exclusions deliberees, chacune pour une raison mesuree :** le
    markdown (la densification a modifie 178 notebooks sans toucher une ligne
    de code : l'inclure retrograderait tout le corpus au premier passage), les
    sorties (une re-execution change les sorties sans changer ce que le
    notebook affirme) et ``execution_count`` (pur artefact d'ordre).

    **Empreinte de CONTENU, jamais un blob SHA git** : un squash-merge reecrit
    les blobs et tuerait l'ancre a chaque merge (#11919).
    """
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

    1. **L'echelle mesure le risque, pas la provenance** — cf
       SCIENTIFIC_CONFIDENCE.
    2. **L'appreciation se perime quand le CODE bouge.** Elle porte sur ce que
       le notebook calcule ; si le calcul change, la grade est CONSERVEE et
       ``stale`` passe a True : perdre la grade effacerait l'information
       (« personne n'a jamais apprecie ») alors que le fait est autre («
       quelqu'un a apprecie, puis le code a bouge »).

    ``sorry_free`` et ``scientific_reviewed_by`` ne PILOTENT plus la grade —
    ils sont rendus comme **preuves a cote**.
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


def aggregate_maturity(
    editorial: str,
    reproducibility: str,
    scientific_review: str,
    *,
    is_template: bool = False,
    production_signed: bool = False,
) -> str:
    """Calcule le label ``maturity`` (TEMPLATE/PRODUCTION/BETA/ALPHA/DRAFT).

    **PRODUCTION n'est plus derive** (sign-off user 2026-09-21, #14831).
    PRODUCTION ne decrit pas une propriete mesurable du fichier : il dit que le
    responsable pedagogique a appose son tampon, et juge le notebook finalise
    pour etre utilise en cours **par d'autres**. Aucune combinaison d'axes ne
    peut produire ce fait — le calculer revenait a fabriquer une signature.

    Le signal vient donc de ``docs/notebook-metadata/production-scope.md``, dont
    la colonne « Verdict » est la surface de decision. Un notebook non tranche
    reste BETA, ce qui est le verdict correct.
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


# ---------------------------------------------------------------------------
# 5. LES COUTS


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


def classify_execution_cost(
    timed_seconds: Sequence[float],
    cells_code: int,
    requirements: Mapping[str, Any],
) -> dict:
    """Le cout d'execution, classe depuis les durees deja mesurees.

    Les durees sont MESUREES par l'organe (les horodatages ecrits dans le
    carnet sont decodes la-bas) : le module ne lit pas l'heure.

    ``coverage`` dit sur quoi la mesure porte, et la classe en depend : un
    notebook qu'on n'a pas pu chronometrer rend **UNKNOWN**, jamais LIGHT.
    """
    timed = list(timed_seconds)
    external = [name for name, key in (("api", "requires_api"), ("gpu", "requires_gpu"),
                                       ("cloud", "requires_cloud"), ("wsl", "requires_wsl"))
                if requirements.get(key)]
    if not cells_code:
        coverage = "NONE"
    elif not timed:
        coverage = "NONE"
    elif len(timed) < cells_code:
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
        "cells_code": cells_code,
        "coverage": coverage,
        "external": external,
    }


def classify_creation_cost(
    git_meta_entry: Mapping[str, Any] | None,
    *,
    span_days: Callable[[], int | None] | None = None,
) -> dict:
    """Proxy du cout de production, derive de l'historique git.

    Sans historique, la classe est **UNKNOWN** -- un notebook dont on ignore
    l'histoire n'est pas un notebook bon marche. Un historique coupe ou un
    renommage non resolu ne fait pas naitre une classe non plus.

    ``span_days`` est la MESURE de l'organe, recue par un APPELABLE (les dates
    y sont decodees) et demandee SEULEMENT si l'historique est COMPLETE.
    """
    gm = git_meta_entry or {}
    revisions = gm.get("revisions")
    if not revisions:
        return {"class": "UNKNOWN", "history": "ABSENT", "revisions": None,
                "authors": None, "first_commit": "", "span_days": None}
    if gm.get("history_truncated", True):
        # Les comptes restent rendus -- ils sont vrais pour la fenetre -- mais
        # la CLASSE refuse de naitre d'un horizon, et ``first_commit`` est tu :
        # sur un clone coupe c'est la date de coupe, pas une date de creation.
        return {"class": "UNKNOWN", "history": "TRUNCATED",
                "revisions": revisions, "authors": gm.get("authors"),
                "first_commit": "", "span_days": None}
    if gm.get("history_unresolved_rename", False):
        # Le carnet porte un nom nouveau, son histoire est sous un nom ancien,
        # et rien n'etablit le lien : la chaine n'est pas fermee. La date de
        # premiere revision est la date du RENOUSSAGE, pas une date de creation.
        return {"class": "UNKNOWN", "history": "UNRESOLVED_RENAME",
                "revisions": revisions, "authors": gm.get("authors"),
                "first_commit": "", "span_days": None}
    cost_class = "VERY_HEAVY"
    for ceiling, name in CREATION_COST_THRESHOLDS_REVISIONS:
        if revisions <= ceiling:
            cost_class = name
            break
    return {
        "class": cost_class,
        "history": "COMPLETE",
        "revisions": revisions,
        "authors": gm.get("authors"),
        "first_commit": gm.get("first_commit", ""),
        "span_days": span_days() if span_days is not None else None,
    }


# ---------------------------------------------------------------------------
# 6. LA LECTURE DU CARNET -- des faits, jamais des effets


def detect_kernel(notebook: dict) -> str:
    """Extract kernel display name from notebook metadata."""
    ks = notebook.get("metadata", {}).get("kernelspec", {})
    return ks.get("display_name", ks.get("name", "unknown"))


def sanitize_title(title: str) -> str:
    """Normalize a notebook H1 for catalog display (#11840).

    Strips inline markdown, emojis et le prefixe "Notebook:" redondant.
    """
    title = _MARKDOWN_EMPHASIS_RE.sub("", title)
    title = _EMOJI_RE.sub("", title)
    title = _NOTEBOOK_PREFIX_RE.sub("", title)
    return " ".join(title.split())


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

    def _matches(keywords: frozenset[str]) -> bool:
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


def _normalize_text(s: str) -> str:
    """Lowercase, normalize apostrophes, drop fenced code, and strip accents.

    Accent-stripping makes "synthese" and "resume" match their accented twins.
    Fenced code blocks are removed first so a keyword inside a flow diagram is
    not mistaken for a section heading.
    """
    s = re.sub(r"```.*?```", " ", s, flags=re.DOTALL)
    s = s.lower().replace("’", "'").replace("‘", "'")
    return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))


def has_markdown_intro_conclusion(cells: list) -> tuple[bool, bool]:
    """Check if notebook has an intro section and a conclusion section.

    Intro keywords live in the FIRST 2 markdown cells (the first is often a
    title + nav header) ; conclusion keywords in the LAST 3 (a conclusion may
    be followed by a nav/footer cell).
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
    # ("le bilan des ressources consommees") without heading a real wrap-up.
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


# ---------------------------------------------------------------------------
# 7. L'ENTREE -- l'assemblage publie par le catalogue
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class NotebookFacts:
    """Ce que l'organe a MESURE, et que le module ne peut pas mesurer lui.

    Tout ce qui parle au monde est ici : le carnet, son chemin, les registres,
    l'historique git. Le module ne fait qu'en DECIDER l'entree.
    """

    notebook: dict
    code_cells: list
    effective_cells: list
    rel_path: str
    rel_parts: tuple[str, ...]
    stem: str
    is_research: bool
    technology: str
    git_entry: Mapping[str, Any]
    qualification: Mapping[str, Any] | None
    scientific_review_curated: Mapping[str, Any]
    production_signed: bool
    pedagogical_role: str
    capability_contracts: Sequence[Mapping[str, Any]]
    timed_cell_seconds: Sequence[float]
    creation_span_days: Callable[[], int | None] | None
    owner_map: Mapping[str, str]


def build_entry(facts: NotebookFacts) -> dict:
    """L'entree de catalogue d'un carnet, decidee a partir des faits mesures.

    L'ordre des cles est FIXE : le catalogue publie est compare au caractere
    pres d'une generation a l'autre, et le JSON rend les cles dans l'ordre ou
    elles sont posees.
    """
    notebook = facts.notebook
    cells = notebook.get("cells", [])
    code_cells = facts.code_cells
    effective = facts.effective_cells
    paths = notebook_paths(facts.rel_parts)
    serie = paths["serie"]

    title = extract_title(notebook)
    kernel = detect_kernel(notebook)
    requirements = series_requirements(
        detect_requirements(notebook), serie, facts.rel_parts
    )

    status = decide_status(facts.is_research, code_cells, requirements)
    is_template = "template" in facts.stem.lower()

    code_with_outputs = sum(1 for c in effective if c.get("outputs"))
    code_without_outputs = len(effective) - code_with_outputs
    md_cells = sum(1 for c in cells if c["cell_type"] == "markdown")

    gm = facts.git_entry
    qualification = facts.qualification

    # Maturity 3-axes (cf docs/PARCOURS.md, issue #8051) : 1. editorial (prose
    # pedagogique), 2. reproducibility (forensic scan), 3. scientific_review
    # (revue) ; + retro-compat ``maturity`` = agregat des 3 axes.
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
    # Registre curé axe 3 (c.997, issue #14831 voie 1) : le curé bat le
    # derive de git (meme convention que _merge_curated_fields).
    sr_curated = facts.scientific_review_curated
    # ``sorry_free`` reste rendu comme PREUVE A COTE, il ne pilote plus la grade.
    scientific_review = classify_scientific_review(
        notebook,
        confidence=sr_curated.get("confidence"),
        reviewed_code_sha=sr_curated.get("reviewed_code_sha"),
        scientific_reviewed_by=sr_curated.get("reviewer") or gm.get("scientific_reviewed_by"),
        last_validator=gm.get("last_validator"),
        sorry_free=gm.get("sorry_free", False),
    )
    production_signed = facts.production_signed
    maturity = aggregate_maturity(
        editorial, reproducibility, scientific_review["grade"],
        is_template=is_template,
        production_signed=production_signed,
    )

    return {
        "path": facts.rel_path,
        "title": title or facts.stem,
        "serie": serie,
        "sous_serie": paths["sous_serie"],
        # Chemin complet et niveaux sous la série (#24994) -- ``sous_serie`` seul
        # ne portait que le premier segment et aplatissait DataScienceWithAgents
        # (113 carnets sur 3 niveaux) et Lean (159 sur 2) en sections plates.
        "sous_serie_path": paths["sous_serie_path"],
        "sous_serie_levels": paths["sous_serie_levels"],
        "kernel": kernel,
        # Technologie resolue depuis le ``metadata`` (#29416) ; le noyau brut reste lisible.
        "technology": facts.technology,
        "status": status,
        # Axes déclarés indépendants du statut historique basé sur le chemin.
        "difficulte": qualification["difficulte"] if qualification else None,
        "recherche": qualification["recherche"] if qualification else None,
        "qualification_justification": qualification["justification"] if qualification else None,
        # Jugement editorial curé (registre, #15080 critere 4) : a quoi SERT le
        # notebook pour un etudiant -- independant de ``status``.
        "pedagogical_role": facts.pedagogical_role,
        "maturity": maturity,
        "editorial": editorial,
        "reproducibility": reproducibility,
        # La grade reste une CHAINE : tous les consommateurs lisent ce champ
        # tel quel. Le detail (peremption, empreintes, preuves) vit a cote.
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
            "execution": classify_execution_cost(
                facts.timed_cell_seconds, len(code_cells), requirements),
            "creation": classify_creation_cost(
                gm, span_days=facts.creation_span_days),
        },
        # Contrat de capacite (#30992) : les contrats COMPLETS du registre.
        "capability_contracts": facts.capability_contracts,
        "owner_logique": facts.owner_map.get(serie, ""),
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
