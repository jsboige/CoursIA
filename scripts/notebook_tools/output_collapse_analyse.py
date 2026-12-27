"""Couche d'analyse PURE de l'effondrement des sorties (#26364, tranche T7).

Extraite de l'organe check_output_collapse.py : elle recoit du texte ou des
structures deja lues (carnets analyses, corps de PR en memoire, lignes de
constat) et rend des structures. Aucune lecture de fichier, aucun appel
reseau, aucune ecriture, aucun code de sortie, aucune lecture de l'horloge,
aucune journalisation, aucun print.

L'organe continue d'exposer tous ces noms dans son espace de noms (re-export) :
le comportement observable est inchange. Les fonctions qui dependent de Git ou
des carnets (compare, _cell_chars_at, _find_restore_point, history, main)
restent dans l'organe : l'organe mesure, le module decide.
"""

import re
import unicodedata
from collections import Counter



# A base output below this many chars is noise (a shorter tqdm bar, a
# different seed): never judged. The reference case's guilty cells sit at
# 2074-2568 chars; ai-01's calibration puts the p99 per-cell output object
# count at 1, so 500 chars of text is already a substantial cell.
BASE_FLOOR = 500


# Order-of-magnitude contraction (reference case: factors 14.9 / 67.6 / 49.4).
MAGNITUDE_FACTOR = 10


# The signature signal needs SOME real contraction, not sub-noise jitter, but
# deliberately far below the magnitude factor: the motif itself is the
# discriminator, the ratio only rules out a coincidental substring.
SIGNATURE_FACTOR = 2


# Moved-content exemption: an added notebook's output volume counts against
# the magnitude losses of the same diff from this fraction up ("un volume
# comparable", ai-01 on #14795's split).
MOVED_GAIN_FRACTION = 0.5


# Diagnostic-purge exemption: this fraction of the REMOVED lines must be
# diagnostic-shaped for the cell to be exempt (Sudoku-06 #15144 purged 21
# CS8632 warnings -- the warnings WERE the output).
DIAGNOSTIC_LINE_FRACTION = 0.8


# Issue #21424 T2-corrige (2026-10-19, calibration coordinateur sur 23
# cellules main) : la signature devient << motif present en tete ET absent
# en base, meme cellule >>. Le plancher de 500 ignore les sorties reelles
# perdues entre 200 et 400 caracteres (Bonsai `recipe-cell` 274 chars,
# App-5-Timetabling 361 chars), et la contraction x2 ignore les replis qui
# remplacent une ligne par une ligne de meme longueur (Planners-0 538->593,
# MiniMax 218->239) ou qui font grossir la cellule en y ajoutant le motif
# (Kokoro `f82ed24e` 566->15602). Vocabulaire elargi d'apres les motifs
# observes sur les 10 derives confirmees a la lecture (cf. PR #21426
# CHANGES_REQUESTED et commentaire 6268481954).
DEGRADATION_RE = re.compile(
    r"execution sautee"
    r"|comparaison sautee"
    r"|non configure"
    r"|not configured"
    r"|mode simulation"
    r"|\bskipped\b"
    r"|not available"
    r"|non disponible"
    r"|indisponible"
    r"|unavailable"
    r"|non installe"
    r"|n[' ]?est pas installe"
    r"|not installed"
    r"|demonstration sautee"
    r"|generation sautee"
    r"|\bskip(ping|pee)?\b"
    r"|cles? (api )?(absente|manquante)"
    r"|api[_ ]key (absente|manquante|missing)"
    r"|mode (squelette|mock|degrade)"
    r"|simulee? :"
)


# Issue #21424 T2-corrige : la regle << motif nouveau >> attrape aussi 8
# faux positifs mesures (coordinateur, 2026-10-19, jeu des 23 cellules
# de calibration). On les exempte explicitement. La liste est STRICTEMENT
# specifique pour eviter d'innocenter les 4 controles positifs (Bonsai,
# Planners-0, Kokoro f82ed24e, SD-3.5) dont les sorties REELLES portent
# le motif en clair. Une exemption non listee ici laisse passer le
# finding vers le gate. Couverture mesuree sur les 13 FPs : 4/8 exempte
# (9 PT_11d_qwen, 14 11_Quantization, 18 MultiModel-Video, 19
# Video-Workflow). Les 4 FPs restants (4 AceStep, 15+16
# 04-Claude-CLI-Agents, 23 Planners-6-Domains) relevent de la
# justification explicite par le PR (cf. parse_collapse_justification).
#
# Portee de l'exemption : la LIGNE, pas la cellule (#21426 R3). Une
# cellule qui melange un avertissement de bibliotheque et une degradation
# reelle (co-occurrence) doit rester signalee ; seule la ligne exemptée
# est retiree, puis DEGRADATION_RE est cherche sur le reste
# (cf. _strip_exempt_lines).
EXEMPT_FP_PATTERNS = re.compile(
    r"\[transformers\]"  # library-specific bracket (transformers warning)
    r"|sdpa fallback"
    r"|allow_fallback"
    r"|flash[- ]?attn? .*(absent|fall|fallback)"
    r"|\.env non trouve"  # specific .env warning, not a real degradation
)


# Diagnostic-shaped lines (removed-text classification). CS#### is the C#
# compiler; the warning family covers Python (DeprecationWarning and
# friends) and both spellings of the French "warning : CS####".
DIAGNOSTIC_RE = re.compile(
    r"\bCS\d{4}\b"
    r"|warning"
    r"|deprecationwarning"
    r"|futurewarning"
    r"|userwarning"
    r"|runtimewarning"
    r"|pendingdeprecationwarning"
)


def _normalize(text):
    """Lowercase, accents stripped: motif matching is accent-blind."""
    decomposed = unicodedata.normalize("NFD", text)
    stripped = "".join(c for c in decomposed
                       if unicodedata.category(c) != "Mn")
    return stripped.lower()


def _text_of(value):
    """nbformat stores output text as str or list[str]; flatten both."""
    if isinstance(value, list):
        return "".join(str(x) for x in value)
    return str(value or "")


def _cell_output_text(cell):
    """Concatenated `text` + `data["text/plain"]` of a cell's outputs.

    This is the exact quantity the issue defines as the output volume.
    """
    parts = []
    for o in cell.get("outputs", []) or []:
        parts.append(_text_of(o.get("text")))
        data = o.get("data") or {}
        parts.append(_text_of(data.get("text/plain")))
    return "".join(parts)


def _cell_chars(cell):
    return len(_cell_output_text(cell))


def _cell_key(cell, index):
    """Cle de cellule : id nbformat v4.5 s'il existe, sinon cle positionnelle.

    Meme contrat que check_output_flood._cell_key, recopie ici pour que ce
    module reste pur et autonome (aucun import d'un organe qui lit Git).
    """
    cid = cell.get("id")
    return cid if cid else "@%d" % index


def _code_cells(nb):
    """{(id-or-positional-key): cell} for every code cell."""
    if not nb:
        return {}
    out = {}
    for i, c in enumerate(nb.get("cells", []) or []):
        if c.get("cell_type") != "code":
            continue
        out[_cell_key(c, i)] = c
    return out


def _strip_exempt_lines(text):
    """Drop the lines that carry a library-warning marker.

    The FP exemption is LINE-scoped, not cell-scoped. A cell whose output
    mixes a library warning with a real degradation -- co-occurrence, the
    positive control of #21426 R3 (``sdpa fallback engaged.`` on one line,
    ``ComfyUI non disponible : generation skippee.`` on the next) -- must
    still be flagged. Dropping only the offending lines, then searching
    the remainder, keeps the real degradation visible.

    Line granularity is not a nicety: the ``[transformers]`` warning line
    itself contains ``not available``, a DEGRADATION_RE motif. Removing
    the exempt *match* instead of the exempt *line* would leave that
    motif behind and re-flag a known false positive.
    """
    kept = []
    for line in text.splitlines():
        if EXEMPT_FP_PATTERNS.search(_normalize(line)):
            continue
        kept.append(line)
    return "\n".join(kept)


def _diagnostic_fraction(base_text, head_text):
    """Fraction (in chars) of the REMOVED text that is diagnostic-shaped.

    Removed lines are a multiset difference (duplicate warnings count), so a
    purge of 21 identical CS8632 lines is fully accounted. The fraction is
    weighted by CHARS, not lines: the ratchet guards output VOLUME, so a
    purge that also swallows a large real output line must not ride along a
    handful of short warnings.
    """
    removed = Counter(base_text.splitlines()) - Counter(head_text.splitlines())
    total = sum(len(line) * n for line, n in removed.items())
    if total == 0:
        return 0.0
    diag = sum(len(line) * n for line, n in removed.items()
               if DIAGNOSTIC_RE.search(_normalize(line)))
    return diag / total


def analyze(base_nb, head_nb):
    """Pure per-notebook collapse analysis on two parsed notebooks.

    ``base_nb`` is None for a notebook ADDED by the branch (never judged).
    Returns one row dict; the moved-content exemption is applied later, at
    diff scale, by ``compare`` (it needs the other rows of the same diff).

    Detection rules (Issue #21424 T2-corrige, calibration 2026-10-19) :

      - ``signature`` : motif DEGRADATION_RE present dans la sortie de
        tete ET absent dans la sortie de base, SANS plancher ni
        contraction (couvre les replis de meme longueur et les cellules
        qui grossissent en y ajoutant le motif). Les lignes porteuses
        d'un marqueur EXEMPT_FP_PATTERNS (avertissements de bibliotheque)
        sont retirees AVANT la recherche du motif -- exemption
        line-scoped, pas cell-scoped (#21426 R3).
      - ``magnitude`` : contraction d'un ordre de grandeur (factor >= 10)
        sans motif de degradation, exempte par purge de diagnostic ou
        contenu deplace au niveau du diff.
    """
    added = base_nb is None
    b_cells, h_cells = _code_cells(base_nb), _code_cells(head_nb)

    b_total = sum(_cell_chars(c) for c in b_cells.values())
    h_total = sum(_cell_chars(c) for c in h_cells.values())

    findings = []
    for key, h_cell in h_cells.items():
        b_cell = b_cells.get(key)
        if b_cell is None:
            continue  # cell added by the branch: no baseline, no judgement
        b_chars, h_chars = _cell_chars(b_cell), _cell_chars(h_cell)
        b_text = _cell_output_text(b_cell)
        h_text = _cell_output_text(h_cell)
        b_norm = _normalize(b_text)
        h_norm = _normalize(h_text)
        factor = b_chars / max(h_chars, 1)

        # Signature: motif nouveau, sans plancher ni contraction.
        # Bonsai 274 chars (sous ancien plancher), Planners-0 538->593
        # (longueur egale), Kokoro 566->15602 (grossit) sont tous
        # attrapes ici.
        m_h = DEGRADATION_RE.search(_normalize(_strip_exempt_lines(h_text)))
        m_b = DEGRADATION_RE.search(b_norm)
        if m_h is not None and m_b is None:
            findings.append({
                "cell": key, "kind": "signature",
                "base": b_chars, "head": h_chars,
                "factor": round(factor, 2),
                "motif": m_h.group(0),
            })
            continue

        # Magnitude: contraction d'un ordre de grandeur, exempte par
        # purge de diagnostic. ATTENTION : le plancher porte sur la BASE
        # (b_chars >= BASE_FLOOR = 500). Une cellule dont la base est
        # deja sous 500 chars n'est jugee par AUCUNE des deux regles --
        # signature exige un motif nouveau, magnitude exige une base
        # >= 500. QC @17 (428 -> 0) est ce point mort mesure, hors
        # perimetre de cet organe (cf. le blind spot dans le body).
        if b_chars >= BASE_FLOOR and factor >= MAGNITUDE_FACTOR:
            diag_frac = _diagnostic_fraction(b_text, h_text)
            if diag_frac >= DIAGNOSTIC_LINE_FRACTION:
                findings.append({
                    "cell": key, "kind": "exempt-diagnostic",
                    "base": b_chars, "head": h_chars,
                    "factor": round(factor, 1),
                    "diagnostic_fraction": round(diag_frac, 2),
                })
            else:
                findings.append({
                    "cell": key, "kind": "magnitude",
                    "base": b_chars, "head": h_chars,
                    "factor": round(factor, 1),
                })

    regressed = (not added) and any(
        f["kind"] in ("signature", "magnitude") for f in findings)
    return {
        "added": added,
        "base_total": b_total,
        "head_total": h_total,
        "cells": findings,
        "regressed": regressed,
    }


def _apply_moved_content(rows):
    """Diff-scale exemption: volume that reappears in an ADDED notebook of
    the same diff is content that moved, not content that vanished."""
    moved_gain = sum(r["head_total"] for r in rows if r["added"])
    magnitude_loss = sum(f["base"] - f["head"] for r in rows
                         for f in r["cells"] if f["kind"] == "magnitude")
    if magnitude_loss <= 0 or moved_gain < MOVED_GAIN_FRACTION * magnitude_loss:
        return rows
    for r in rows:
        for f in r["cells"]:
            if f["kind"] == "magnitude":
                f["kind"] = "exempt-moved"
                f["moved_gain"] = moved_gain
        r["regressed"] = any(f["kind"] == "signature" for f in r["cells"])
    return rows


# ---------------------------------------------------------------------------
# Body-justification bypass (Issue #21424 T2 / NAMING c.2193 family).
# The PR may carry a `## Output-collapse justification` section listing the
# cells the author considers legitimate. The organ reports which flagged
# findings are NOT covered by the section; only those gate the merge.
# ---------------------------------------------------------------------------
JUSTIFICATION_HEADER = re.compile(
    r"^##\s*Output-collapse\s*justification\b[^\n]*\n(.*?)(?=^##\s|\Z)",
    re.IGNORECASE | re.MULTILINE | re.DOTALL,
)


# A cell line: `- notebook.ipynb cell abcd1234: reason` or
#              `- notebook.ipynb#abcd1234 reason` or
#              `- abcd1234 (notebook.ipynb): reason`.
# The cell id accepts the hyphen: the nbformat ids of this repo are the
# conventional `cell-<nom>` (`cell-setup`, `cell-melody`,
# `cell-text-to-music`), and a `[A-Za-z0-9_]+` capture stopped at the
# hyphen -- the bypass then named a cell that does not exist, and the
# finding stayed unaddressed on exactly the notebooks it targets
# (measured on `02-3-MusicGen-Generation.ipynb`, cell `cell-melody`).
JUSTIFICATION_CELL = re.compile(
    r"^\s*[-*]\s*"
    r"(?P<notebook>[^#\s:]+(?:\.ipynb))"
    r"(?:\s*cell\s+|\s*#)(?P<cell>@[0-9]+(?=$|[\s:;])|[A-Za-z0-9_-]+\b)",
    re.IGNORECASE,
)


# Issue #21424 T2-corrige (2026-10-19, revue coordinateur) : la soupape
# accepte seulement 3 motifs de justification. Toute raison qui nomme
# une absence d'environnement (cle, outil, GPU, service, mode degrade)
# est REFUSEE et compte comme non traitee (= HARD-fail). Les trois
# motifs acceptes : faux positif (avertissement bibliotheque, prose
# imprimee), allegement declare, contenu deplace.
ACCEPTED_JUSTIFICATION_RE = re.compile(
    r"\bfaux[ -]?positif\b"
    r"|\ballegement\b|\balleg[eé]\b"
    r"|\bcontenu deplace\b|\bdeplace\b|\bmoved\b",
    re.IGNORECASE,
)


# Refused keywords : any of these in the reason text means the
# justification is REJECTED. Conservative: default is to refuse if no
# accepted keyword is found.
REFUSED_JUSTIFICATION_RE = re.compile(
    r"\b(non disponible|indisponible|non installe|n[' ]?est pas installe"
    r"|not installed|not available)"
    r"|\b(non configure|not configured|cles? (api )?(absente|manquante)"
    r"|api[_ ]key (absente|manquante|missing))"
    r"|\b(mode (squelette|mock|degrade|simulation))"
    r"|\b(skipped|skip(ping|pee)|demonstration sautee|generation sautee)"
    r"|\b(gpu absent|out of scope|hors scope|env(ironment)? (absent|manquant))",
    re.IGNORECASE,
)


def parse_collapse_justification(body):
    """Extract the set of (notebook, cell) pairs the body justifies.

    Returns a dict ``{(notebook, cell): "reason text..."}`` so the caller
    can both count and surface the justifications. Returns an empty dict
    if the section is absent or no cell lines parse.
    """
    if not body:
        return {}
    m = JUSTIFICATION_HEADER.search(body)
    if not m:
        return {}
    section = m.group(1)
    justified = {}
    for line in section.splitlines():
        m2 = JUSTIFICATION_CELL.search(line)
        if not m2:
            continue
        notebook = m2.group("notebook")
        cell = m2.group("cell")
        # Reason = the part of the line after the cell token
        tail = line[m2.end():].strip(" :;-")
        justified[(notebook, cell)] = tail[:240]
    return justified


def classify_justification_reason(reason):
    """Return 'accepted', 'refused' or 'empty' for a justification reason.

    'accepted' : the reason names one of the 3 accepted motifs
                 (faux positif, allegement, contenu deplace).
    'refused'  : the reason names a refused motif (env absent, mode
                 degrade, cle absente, etc.) -- the Epic #21424 and
                 #21427 (CLAUDE.md section C.2) close this door.
    'empty'    : no reason text -- the cell is not justified.

    Matching is accent-blind (cf. ``_normalize``), so 'allègement' and
    'allegement' both count.
    """
    if not reason or not reason.strip():
        return "empty"
    norm = _normalize(reason)
    if REFUSED_JUSTIFICATION_RE.search(norm):
        return "refused"
    if ACCEPTED_JUSTIFICATION_RE.search(norm):
        return "accepted"
    # Default : refuse silently. A line that names neither an accepted
    # motif nor a refused one is treated as a soft refusal -- the
    # author has not justified anything, they have just left prose.
    return "refused"


def _unaddressed(bad_rows, justified):
    """Flatten flagged findings into a list of dicts not covered by the body.

    A cell listed in ``justified`` is only treated as covered when its
    reason classifies as 'accepted'. 'refused' reasons (env absent, mode
    degrade, etc.) keep the cell unaddressed -- this is the soupape
    restriction demanded in the PR #21426 CHANGES_REQUESTED review.
    """
    out = []
    for r in bad_rows:
        for f in r["cells"]:
            if f["kind"] not in ("signature", "magnitude"):
                continue
            key = (r["notebook"], f["cell"])
            if key in justified:
                klass = classify_justification_reason(justified[key])
                if klass == "accepted":
                    continue
            out.append({"notebook": r["notebook"], "cell": f["cell"],
                        "kind": f["kind"], "factor": f["factor"],
                        "base": f["base"], "head": f["head"]})
    return out
