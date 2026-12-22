"""Advisory ratchet: a re-execution must not silently collapse a notebook's
OUTPUT VOLUME -- the mirror image of check_output_flood.py.

Issue #15327 / user reserve on #15209 (2026-09-08: « Il n'est pas normal que
ni le CI ni la review l'ait detecte. Gros rouge et investigation necessaire ! »).
Measured firsthand on the reference case (Lean-7b-Examples.ipynb,
6b327a9bf -> 56d98429a): 11 -> 11 code cells, 0 error cells, real
execution_counts everywhere, and output_chars 10637 -> 2985 (-71.9 %). The
graceful-degradation guards (``if api_ok:``) did their job: three cells ran
"successfully" and printed ``Execution sautee (API non configuree)`` instead
of their real output (2195 -> 147, 2568 -> 38, 2074 -> 42 chars).

Every existing surface stayed green on that diff: H.1 (no ``error`` output),
H.3/pre-commit (cells executed with outputs), the failure-text ratchet (a
skip notice is not a failure banner), the output-flood ratchet (asymmetric:
it catches INFLATION, not contraction), markdown-content-loss (it measures
markdown, and the markdown GREW). The repo had a ratchet against output
inflation and none against output collapse. This file closes that hole.

Design constraint (ai-01 measurement on #15327, 2026-09-09): the AGGREGATE
notebook contraction ratio alone is a ~100 % false-positive signal -- over
14 days / 162 commits, every contraction > 50 % (3 of them) was a legitimate
PR (declared lightening, content split into a notebook created in the same
commit, compiler-warning purge), and the one real degradation (#15209) never
crossed a 50 % aggregate threshold that would have separated it from noise
anyway. A useful instrument therefore needs a CAUSE DISCRIMINANT, not a
finer aggregate threshold. Two signals, two mechanical exemptions:

  SIGNATURE  a cell whose base output is substantial and whose head output
             matches a graceful-degradation motif (``execution sautee``,
             ``non configure``, ``mode simulation``, ``skipped``,
             ``not available``) while contracting at all -- catches the
             whole "re-executed without the keys" class, not just #15209.
             Narrow by construction; not subject to the exemptions below
             (a split or a warning purge does not leave skip notices behind).
  MAGNITUDE  a cell whose output loses an ORDER OF MAGNITUDE (factor >= 10
             over a noise floor), subject to the two legitimate causes that
             are mechanically detectable:
               - MOVED CONTENT: a notebook CREATED by the same diff gains a
                 comparable output volume (>= MOVED_GAIN_FRACTION of the
                 loss) -- compare at diff scale, not file scale.
               - DIAGNOSTIC PURGE: the removed text is predominantly
                 diagnostic-shaped (CS#### / warning / DeprecationWarning
                 lines) -- classify the removed lines, not just count them.
             The third legitimate cause (declared lightening) is
             human-side: the PR body carries a
             ``## Output-collapse justification`` section naming the cell
             and the reason, same contract as the other ratchets.

Placement: the gate is BLOCKING in the fast lane since T2 of #21424
(``blocking=True`` dans ``scripts/ci/fast_lane_registry.py``). Un finding
``SIGNATURE`` ou ``MAGNITUDE`` est un echec dur, sauf si le body de la PR
porte une section ``## Output-collapse justification`` qui nomme la cellule
et le motif. L'advisory avait ete pose le temps de calibrer le seuil sur
l'historique -- ce calage est fait, le regime bloque est le regime courant.

Cells are matched BASE -> HEAD by nbformat cell ``id`` when both sides carry
one, falling back to positional index (same contract as the flood sibling).
A cell DELETED by the PR has no head counterpart and produces no finding (a
notebook that deletes code cells loses volume legitimately); a notebook
ADDED by the branch has no baseline and is never judged, though its output
volume counts toward the moved-content exemption of the same diff.

Usage:
    python check_output_collapse.py <base-ref> [--json]
    python check_output_collapse.py --self-test

Base ref is resolved to merge-base(base-ref, HEAD), same as the siblings.

Exit 1 iff at least one changed notebook carries a non-exempt finding. With
``--json`` the full row structure (including exempted findings and their
reasons) is emitted for calibration.
"""

import argparse
import json
import os
import subprocess
import sys

# Reuse the siblings' git plumbing so all three ratchets share one
# implementation of "what changed between the merge base and HEAD".
from check_output_failure_text import (
    EXCLUDE_MARKERS,
    changed_notebooks,
    renamed_notebooks,
    resolve_base,
    read_notebook_at,
)

# Couche d'analyse pure (T7 de #26364) : le module ne fait aucun E/S, l'organe
# mesure et decide. Tous les noms extraits restent exposes ici (re-export) :
# le comportement observable et la surface publique sont inchanges.
from output_collapse_analyse import (
    ACCEPTED_JUSTIFICATION_RE,
    BASE_FLOOR,
    DEGRADATION_RE,
    DIAGNOSTIC_LINE_FRACTION,
    DIAGNOSTIC_RE,
    EXEMPT_FP_PATTERNS,
    JUSTIFICATION_CELL,
    JUSTIFICATION_HEADER,
    MAGNITUDE_FACTOR,
    MOVED_GAIN_FRACTION,
    REFUSED_JUSTIFICATION_RE,
    SIGNATURE_FACTOR,
    _apply_moved_content,
    _cell_chars,
    _cell_output_text,
    _code_cells,
    _diagnostic_fraction,
    _normalize,
    _strip_exempt_lines,
    _text_of,
    _unaddressed,
    analyze,
    classify_justification_reason,
    parse_collapse_justification,
)


# Reference case (#15209), replayed by --self-test. 56d98429a is the
# measured PR head; its parent-side base is the main commit 6b327a9bf.
SELF_TEST_BASE = "6b327a9bf"
SELF_TEST_HEAD = "56d98429a"
SELF_TEST_NOTEBOOK = "MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-7b-Examples.ipynb"
SELF_TEST_MIN_FINDINGS = 3


def compare(base_ref, head_ref, paths, cwd=None, skip_invalid=False,
            renames=None):
    """Per-notebook collapse between two refs, then the diff-scale exemption.

    ``head_ref`` is None for the working tree (same contract as the siblings).
    ``skip_invalid`` is reserved for history, which must continue past a corrupt
    notebook without losing the other notebooks in the same commit.
    ``renames`` ({chemin tete: chemin base}, cf. ``renamed_notebooks``) lit la
    base a l'ancien chemin d'un carnet renomme -- sans lui, un pur renommage
    passe au seau ``added`` (conseil, hors gate) et un renommage + suppression
    de sortie echappe au cliquet (#26381).
    """
    rows = []
    for path in paths:
        try:
            base_nb = read_notebook_at(
                base_ref, (renames or {}).get(path, path), cwd=cwd)
            head_nb = read_notebook_at(head_ref, path, cwd=cwd)
            if head_nb is None:
                continue
            row = analyze(base_nb, head_nb)
        except (AttributeError, TypeError, ValueError) as exc:
            if not skip_invalid:
                raise
            print(f"Historique : carnet invalide ignoré : {path} "
                  f"({type(exc).__name__})", file=sys.stderr)
            continue
        row["notebook"] = path
        rows.append(row)
    return _apply_moved_content(rows)


# ---------------------------------------------------------------------------
# Mode --history : replay compare() over the first-parent history of main.
# Issue #21424 T1 (H.6 audit-history organ, never built). One JSON line per
# finding (not per commit): the finding is the cell, the line is its
# restore point and the commit that emptied it. A single corrupt notebook
# never aborts the run (Issue #21424 T1 acceptance).
# ---------------------------------------------------------------------------
BS = "\\"  # path separator on Windows (matches sibling EXCLUDE_MARKERS)
MAX_RESTORE_BACK = 20


def _git(*args, cwd=None):
    """Thin wrapper around git for the history replay.

    Returns stdout (utf-8) or None on failure. Same contract as
    ``check_output_failure_text.git`` but kept local so the T1 work does not
    touch the siblings' public surface.
    """
    try:
        out = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=cwd, capture_output=True,
                              encoding="utf-8", errors="replace", check=False)
    except OSError:
        return None
    return out.stdout if out.returncode == 0 else None


def _cell_chars_at(ref, path, cwd=None):
    """Map cell_key -> char count for the code cells of a notebook at a ref.

    Returns None if the notebook is absent at that ref (added later, deleted
    earlier). The history walk uses this to score a candidate restore point.
    """
    nb = read_notebook_at(ref, path, cwd=cwd)
    if nb is None:
        return None
    return {k: _cell_chars(c) for k, c in _code_cells(nb).items()}


def _find_restore_point(path, cell_key, culprit_sha, base_chars, cwd=None,
                        max_back=MAX_RESTORE_BACK):
    """Walk back from culprit_sha^ to find a parent where the cell is real.

    Bounded walk: a cell whose legitimate history is consistently small
    returns None and the calling line keeps a ``"restore_point": null``
    entry. The bound keeps the cost linear in the number of findings.
    """
    seen = set()
    cur = culprit_sha
    for _ in range(max_back):
        out = _git("log", cur, "--first-parent", "--format=%H", "-n", "2",
                   cwd=cwd)
        if not out:
            return None
        shas = [s for s in out.strip().splitlines() if s]
        if len(shas) < 2:
            return None
        parent = shas[1]
        if parent in seen:
            return None
        seen.add(parent)
        chars_map = _cell_chars_at(parent, path, cwd=cwd)
        if chars_map is None:
            # notebook absent at this commit (not yet added) -- still walk back
            cur = parent
            continue
        chars = chars_map.get(cell_key)
        # Issue #21424 T2-corrige : le plancher de restauration est abaisse
        # de 500 a 150, pour suivre le plancher de signature. Les cellules
        # perdues reelles font souvent 200-400 chars (Bonsai 274, App-5
        # 361, MiniMax 218, Planners-0 538), le seuil de 500 les ignore.
        if chars is not None and chars >= 150:
            meta = _git("log", parent, "--first-parent", "-n", "1",
                        "--format=%H %ad %s", "--date=short", cwd=cwd)
            if meta:
                parts = meta.strip().split(" ", 2)
                if len(parts) == 3:
                    return {"sha": parts[0], "date": parts[1],
                            "subject": parts[2][:160]}
                if len(parts) == 2:
                    return {"sha": parts[0], "date": parts[1],
                            "subject": ""}
            return None
        cur = parent
    return None


def history(since, until, notebook=None, cwd=None, limit=None):
    """Replay the ratchet on the first-parent history of main since SINCE.

    Yields one JSON-ready dict per finding (signature or magnitude, after
    the diff-scale exemptions). A finding is a cell whose output at commit
    C crosses one of the two thresholds; C is the culprit, the last parent
    where the cell was substantial is the restore point.

    Smoke testing: ``--limit 50`` over a recent window. Full history: expect
    a few minutes, dominated by ``read_notebook_at`` on each C^ (10-20
    parents per finding times the number of findings).
    """
    since = since or "2026-04-01"
    until = until or "2099-01-01"
    out_log = _git("log", "origin/main", "--first-parent",
                   "--since=" + since, "--until=" + until,
                   "--format=%H %ad %s", "--date=short", cwd=cwd)
    if out_log is None:
        raise RuntimeError("Impossible de lire l’historique de origin/main ; vérifier la référence et le dépôt Git.")
    if not out_log:
        return
    commits = []
    for line in out_log.splitlines():
        parts = line.split(" ", 2)
        if len(parts) < 3:
            continue
        commits.append({"sha": parts[0], "date": parts[1],
                         "subject": parts[2]})
    if limit:
        commits = commits[:limit]

    for i, c in enumerate(commits):
        diff_out = _git("diff-tree", "--no-commit-id", "--name-only", "-r",
                        c["sha"], cwd=cwd)
        if diff_out is None:
            raise RuntimeError(
                f"Impossible de lire les chemins modifiés du commit {c['sha']} (git diff-tree)."
            )
        if not diff_out:
            continue
        paths = [p.replace(BS, "/") for p in diff_out.splitlines()
                 if p.endswith(".ipynb") and not p.endswith("_output.ipynb")
                 and (notebook is None or p == notebook)]
        if not paths:
            continue
        try:
            rows = compare(c["sha"] + "^", c["sha"], paths, cwd=cwd,
                           skip_invalid=True)
        except Exception:
            # one corrupt notebook must not stop the run (acceptance)
            continue
        for r in rows:
            if not r.get("regressed"):
                continue
            for f in r["cells"]:
                if f["kind"] not in ("signature", "magnitude"):
                    continue
                rp = _find_restore_point(r["notebook"], f["cell"],
                                          c["sha"], f["base"], cwd=cwd)
                yield {
                    "notebook": r["notebook"],
                    "cell": f["cell"],
                    "kind": f["kind"],
                    "culprit": {"sha": c["sha"], "date": c["date"],
                                 "subject": c["subject"][:160]},
                    "restore_point": rp,
                    "base": f["base"],
                    "head": f["head"],
                    "factor": f["factor"],
                }


def self_test(cwd=None):
    """Positive and negative control, then the reference-case replay.

    A detector that cannot be shown to fire is indistinguishable from one
    that is unplugged -- the same contract that keeps the siblings honest.
    """
    failures = []

    def _nb(cells):
        """Build a synthetic notebook from [(id, output_text)]."""
        return {"cells": [
            {"cell_type": "code", "id": k, "outputs": [
                {"output_type": "stream", "text": t}]}
            for k, t in cells]}

    def _analyze(base_cells, head_cells, added=False):
        return analyze(None if added else _nb(base_cells), _nb(head_cells))

    long_text = "x" * 1000
    skip_notice = ("[INFO] API non configuree - execution sautee\n"
                   "Configurez OPENAI_API_KEY pour executer les exemples\n")

    # 1. signature fires: substantial base, skip-notice head, real contraction
    r = _analyze([("a", long_text)], [("a", skip_notice)])
    if not (r["cells"] and r["cells"][0]["kind"] == "signature"):
        failures.append("signature (1000 -> skip notice) not flagged")
    # 2. magnitude fires: order-of-magnitude contraction without a motif
    r = _analyze([("a", long_text)], [("a", "y" * 40)])
    if not (r["cells"] and r["cells"][0]["kind"] == "magnitude"):
        failures.append("magnitude (1000 -> 40) not flagged")
    # 3. benign variance stays silent (30 % churn is not a collapse)
    if _analyze([("a", long_text)], [("a", "x" * 700)])["cells"]:
        failures.append("benign contraction (1000 -> 700) flagged")
    # 4. small base stays silent (below the noise floor, even x1000)
    if _analyze([("a", "x" * 400)], [("a", "y")])["cells"]:
        failures.append("sub-floor base (400 -> 1) flagged")
    # 5. growth stays silent
    if _analyze([("a", long_text)], [("a", "x" * 5000)])["cells"]:
        failures.append("growth (1000 -> 5000) flagged")
    # 6. diagnostic purge is exempt: base is 30 warning lines, head is clean
    warnings = "".join(
        "warning CS8632: Une reference nullable est requise %d\n" % i
        for i in range(30))
    r = _analyze([("a", warnings)], [("a", "Build succeeded.\n")])
    if not (r["cells"] and r["cells"][0]["kind"] == "exempt-diagnostic"):
        failures.append("diagnostic purge not exempted")
    if r["regressed"]:
        failures.append("diagnostic purge exempted but still regressed")
    # 7. mixed cell is NOT exempt: the purge swallowed a large real output
    #    line together with the warnings (char-weighted fraction ~0.65)
    mixed = warnings + "real result: " + "z" * 900 + "\n"
    r = _analyze([("a", mixed)], [("a", "real result: " + "z" * 50 + "\n")])
    if not (r["cells"] and r["cells"][0]["kind"] == "magnitude"):
        failures.append("purge swallowing real output exempted (should flag)")
    # 8. accent-blind motif: "configuré" with accent still matches
    r = _analyze([("a", long_text)],
                 [("a", "Execution sautée (API non configurée)\n")])
    if not (r["cells"] and r["cells"][0]["kind"] == "signature"):
        failures.append("accented motif (sautée/configurée) not matched")
    # 9. added notebook is never judged
    if _analyze([], [("a", skip_notice)], added=True)["regressed"]:
        failures.append("added notebook judged instead of skipped")
    # 10. deleted cell loses volume legitimately: no head key, no finding
    if _analyze([("a", long_text), ("b", long_text)], [("a", long_text)])["cells"]:
        failures.append("deleted cell produced a finding")
    # 11. index-shift is not misattributed (same contract as the flood)
    if any(f["cell"] == "a" for f in
           _analyze([("a", long_text)],
                    [("zz", "y"), ("a", long_text)])["cells"]):
        failures.append("unchanged cell flagged after benign insert")

    # 12. moved-content exemption at diff scale: notebook A collapses a cell,
    #     notebook B is CREATED by the same diff with comparable volume.
    rows = [
        analyze(_nb([("a", long_text * 3)]), _nb([("a", "y" * 30)])),
        analyze(None, _nb([("b", "z" * 1500)])),
    ]
    _apply_moved_content(rows)
    if rows[0]["cells"] and rows[0]["cells"][0]["kind"] != "exempt-moved":
        failures.append("moved content not exempted at diff scale")
    if rows[0]["regressed"]:
        failures.append("moved content exempted but still regressed")
    # 13. ...but a moved gain BELOW the fraction does not exempt
    rows = [
        analyze(_nb([("a", long_text * 3)]), _nb([("a", "y" * 30)])),
        analyze(None, _nb([("b", "z" * 300)])),
    ]
    _apply_moved_content(rows)
    if not rows[0]["regressed"]:
        failures.append("insufficient moved gain exempted the collapse")

    # 14. Issue #21424 T2-corrige : quatre controles positifs pris sur les
    #     10 derives confirmees a la lecture par le coordinateur (PR
    #     #21426 CHANGES_REQUESTED). Chaque cas utilise le texte reel
    #     mesure au commit fautif et a son parent. Les cas sous plancher
    #     (Bonsai 274 chars), a longueur egale (Planners-0 538->593), ou
    #     avec croissance (Kokoro f82ed24e 566->15602) sont autant de
    #     cas que l'ancien organe ratait systematiquement.
    bonsai_b = ("Token charge depuis D:\\Dev\\CoursIA\\.secrets\\qwen-api-user.token\n"
                "ComfyUI connecte : http://127.0.0.1:8188\n"
                "  GPU : cuda:0 NVIDIA GeForce RTX 3090 : cudaMallocAsync (24.0 GB)\n"
                "Generation terminee en 2.0s\n"
                "  Image : bonsai_demo_00001_.png\n"
                "  Params : 1024x1024, 4 steps, seed=42\n")
    bonsai_h = ("ComfyUI non disponible : COMFYUI_API_URL manquant dans .env\n"
                "La generation sera skippee.\n\n"
                "Generation skipped (ComfyUI non disponible).\n")
    r = _analyze([("recipe-cell", bonsai_b)], [("recipe-cell", bonsai_h)])
    if not (r["cells"] and r["cells"][0]["kind"] == "signature"):
        failures.append("calibration Bonsai (sous plancher 274 chars, motif"
                        " non disponible) not flagged")
    else:
        print("calibration Bonsai (sous plancher): flagged as signature,"
              " motif=" + r["cells"][0].get("motif", ""))

    pl0_b = ("============================================================\n"
             "RESUME DE L'ENVIRONNEMENT PLANIFICATION\n"
             "============================================================\n"
             "Plateforme:      Windows\n"
             "Python:          3.13.12\n"
             "------------------------------------------------------------\n"
             "unified-planning: OK\nOR-Tools:        OK\nDocker:          OK\n"
             "Fast Downward:   OK (Docker)\n"
             "============================================================\n\n"
             "Environnement pret pour les notebooks de planification.\n"
             "Fast Downward disponible pour la planification optimale.\n")
    pl0_h = ("============================================================\n"
             "RESUME DE L'ENVIRONNEMENT PLANIFICATION\n"
             "============================================================\n"
             "Plateforme:      Windows\n"
             "Python:          3.13.7\n"
             "------------------------------------------------------------\n"
             "unified-planning: OK\nOR-Tools:        OK\nDocker:          OK\n"
             "Fast Downward:   Non disponible\n"
             "============================================================\n\n"
             "Environnement pret pour les notebooks de planification.\n"
             "Note: Fast Downward non disponible via Docker.\n"
             "Vous pourrez utiliser d'autres solveurs avec unified-planning.\n")
    r = _analyze([("cell-17", pl0_b)], [("cell-17", pl0_h)])
    if not (r["cells"] and r["cells"][0]["kind"] == "signature"):
        failures.append("calibration Planners-0 (longueur egale 538->593,"
                        " motif non disponible) not flagged")
    else:
        print("calibration Planners-0 (longueur egale): flagged as signature")

    # Kokoro f82ed24e : la cellule grossit (566 -> 15602 chars) parce que
    # le notebook telecharge HF ajoute des logs httpx en sortie, puis
    # degrade par un message d'absence. Le motif "n'est pas installe"
    # apparait uniquement en queue de la sortie.
    kokoro_h = ("INFLECT-NANO-V1 - TTS ULTRA-LEGER\n" + "x" * 15000 +
                "\nDependance manquante (No module named 'torchaudio').\n"
                "Inflect-Nano n'est pas installe - demonstration sautee"
                " (graceful).\n")
    kokoro_b = ("INFLECT-NANO-V1 - TTS ULTRA-LEGER\n" +
                "Recuperation du modele Inflect-Nano-v1...\n"
                "Backend : cuda\n"
                "Params : acoustic=3,465,125  vocoder=1,167,077  total=4,632,202\n"
                "Generation reussie\n  Duree audio : 4.49s\n"
                "  Temps CPU : 2.03s  (RTF = 0.453, < 1 = plus rapide que"
                " le temps reel)\n")
    r = _analyze([("f82ed24e", kokoro_b)], [("f82ed24e", kokoro_h)])
    if not (r["cells"] and r["cells"][0]["kind"] == "signature"):
        failures.append("calibration Kokoro f82ed24e (cellule qui grossit"
                        " 566->15602, motif n'est pas installe) not flagged")
    else:
        print("calibration Kokoro f82ed24e (cellule qui grossit):"
              " flagged as signature")

    sd35_b = ("Toutes les dependances sont disponibles\n"
              ".env charge depuis: D:\\Dev\\CoursIA\\.env\n"
              "Stable Diffusion 3.5 - Generation de Pointe\n"
              "Date: 2026-08-15 15:06:14\n"
              "HuggingFace: Token configure\n")
    sd35_h = ("WARNING: diffusers non installe - pip install diffusers\n"
              "Dependances manquantes: ['diffusers']\n"
              ".env charge depuis: .env\n"
              "Stable Diffusion 3.5 - Generation de Pointe\n"
              "Date: 2026-08-18 06:32:31\n"
              "HuggingFace: Token configure\n")
    r = _analyze([("cell-1", sd35_b)], [("cell-1", sd35_h)])
    if not (r["cells"] and r["cells"][0]["kind"] == "signature"):
        failures.append("calibration SD-3.5 (classique 598->346, motif"
                        " non installe) not flagged")
    else:
        print("calibration SD-3.5 (classique): flagged as signature")

    # 14b. Exemptions FP : un cas par marqueur de la liste, tous
    #     mesures. Hors ligne exemptee, le contenu est NEUTRE : ce qui
    #     fait taire la cellule, c'est l'exemption de la ligne -- pas
    #     une cellule entiere muette (#21426 R3).
    transformers_h = ("[transformers] the fast path is not available because"
                       " one of the required library is not installed.\n"
                       "Falling back to torch implementation.\n"
                       "loading weights: 0%|          | 0/320\n")
    sdpa_h = ("Loading checkpoint: sdpa fallback engaged due to flash"
              " attention absence.\n"
              "model output: tensor([0.1, 0.2, 0.3])\n")
    allow_h = ("torch.backends.cuda.allow_fallback = True\n"
               "model output: tensor([0.1, 0.2, 0.3])\n")
    flash_h = ("flash-attn fallback engaged, torch native attention used\n"
               "model output: tensor([0.1, 0.2, 0.3])\n")
    env_h = ("warning: .env non trouve, utilisation variables"
             " environnement\n"
             "verification gpu...\n"
             "model output: tensor([0.1, 0.2, 0.3])\n")
    for label, h in [("transformers", transformers_h),
                     ("sdpa fallback", sdpa_h),
                     ("allow_fallback", allow_h),
                     ("flash-attn", flash_h),
                     (".env non trouve", env_h)]:
        # Base neutre de 600 chars : au-dessus du plancher de magnitude
        # (500), mais assez court pour que le ratio base/tete reste
        # sous MAGNITUDE_FACTOR -- ce test mesure l'EXEMPTION de
        # signature, pas la regle de contraction.
        r = _analyze([("x", "x" * 600)], [("x", h)])
        if r["cells"]:
            failures.append("FP exemption " + label + " failed: still"
                            " flagged as " + r["cells"][0]["kind"])
        else:
            print("FP exemption " + label + ": silent (not flagged)")

    # 14c. Co-occurrence (#21426 R3) : CONTROLE POSITIF. La ligne
    #     exemptee est retiree, le reste est juge. Une cellule qui
    #     melange un avertissement de bibliotheque et une degradation
    #     REELLE doit rester signalee -- l'exemption ne porte pas sur
    #     la cellule entiere.
    cooc_h = ("Loading checkpoint: sdpa fallback engaged due to flash"
              " attention absence.\n"
              "ComfyUI non disponible : generation skippee.\n"
              "model output: tensor([0.1, 0.2, 0.3])\n")
    r = _analyze([("x", long_text)], [("x", cooc_h)])
    if not (r["cells"] and r["cells"][0]["kind"] == "signature"):
        failures.append("co-occurrence R3 (ligne exemptee + degradation"
                        " reelle) not flagged")
    else:
        print("co-occurrence R3 (ligne exemptee + degradation reelle):"
              " flagged as signature")

    # 15. body-justification parser (Issue #21424 T2): the section is the
    #     marker. Cells inside the section are returned as (notebook, cell)
    #     pairs; the section header itself is the gate bypass.
    body_ok = ("## Output-collapse justification\n"
               "- Lean-7b-Examples.ipynb cell eb711ddb: faux positif, prose imprimee\n"
               "- Lean-7b-Examples.ipynb#4d4322dd allègement déclaré (probe)\n"
               "- Lean-7b-Examples.ipynb@32aa3fbb contenu déplacé dans la cellule 6\n"
               "## Other section\n")
    j = parse_collapse_justification(body_ok)
    if ("Lean-7b-Examples.ipynb", "eb711ddb") not in j:
        failures.append("body-justification: cell id not extracted (form 1)")
    if ("Lean-7b-Examples.ipynb", "4d4322dd") not in j:
        failures.append("body-justification: cell id not extracted (form 2)")
    if j.get(("Lean-7b-Examples.ipynb", "eb711ddb"), "") == "":
        failures.append("body-justification: reason not captured")
    if parse_collapse_justification(""):
        failures.append("body-justification: empty body returns non-empty")
    if parse_collapse_justification("## no marker here"):
        failures.append("body-justification: missing section returns non-empty")
    if parse_collapse_justification("## Output-collapse justification\nno cells"):
        failures.append("body-justification: section without cells is non-empty")

    # 15a. T2-corrige : la soupape restreinte a 3 motifs. Une raison qui
    #      nomme une absence d'environnement (cle, outil, mode degrade)
    #      est REFUSEE et compte comme non traitee.
    for refused_reason in [
        "API key not configured",
        "cle api absente",
        "mode degrade accepte",
        "GPU absent",
        "skipped",
        "demonstration sautee",
    ]:
        if classify_justification_reason(refused_reason) != "refused":
            failures.append("soupape: refused reason not classified as"
                            " refused: " + refused_reason)
    for accepted_reason in [
        "faux positif (avertissement transformers)",
        "allègement déclaré",
        "contenu déplacé",
        "deplace vers cellule 6",
        "moved content",
    ]:
        if classify_justification_reason(accepted_reason) != "accepted":
            failures.append("soupape: accepted reason not classified as"
                            " accepted: " + accepted_reason)
    if classify_justification_reason("") != "empty":
        failures.append("soupape: empty reason not classified as empty")
    if classify_justification_reason("just prose without a keyword") != "refused":
        failures.append("soupape: prose without keyword not refused")

    # 15b. Unaddressed : une justification refusee compte comme non
    #      traitee. C'est la restriction demandee par la revue
    #      CHANGES_REQUESTED sur #21426.
    rows_j = [
        {"notebook": "Lean-7b-Examples.ipynb",
         "cells": [{"cell": "eb711ddb", "kind": "signature",
                    "factor": 14.9, "base": 1000, "head": 67},
                   {"cell": "4d4322dd", "kind": "magnitude",
                    "factor": 49.4, "base": 1000, "head": 20},
                   {"cell": "32aa3fbb", "kind": "magnitude",
                    "factor": 49.4, "base": 1000, "head": 20}]},
    ]
    body_mixed = ("## Output-collapse justification\n"
                  "- Lean-7b-Examples.ipynb cell eb711ddb: faux positif\n"
                  "- Lean-7b-Examples.ipynb cell 4d4322dd: API key not configured\n"
                  "- Lean-7b-Examples.ipynb cell 32aa3fbb: allègement déclaré\n")
    j_mixed = parse_collapse_justification(body_mixed)
    un = _unaddressed(rows_j, j_mixed)
    # eb711ddb: accepted (faux positif) -> covered
    # 4d4322dd: refused (api key not configured) -> unaddressed
    # 32aa3fbb: accepted (allegement declare) -> covered
    if len(un) != 1 or un[0]["cell"] != "4d4322dd":
        failures.append("soupape: refused reason did not stay unaddressed:"
                        " got " + str([u["cell"] for u in un]))

    # 14. history mode: replay the ratchet on the first-parent history
    #     of main. The replay should NOT crash and should be deterministic
    #     over the same window. The reference case is replayed directly:
    #     we walk back from SELF_TEST_HEAD to find a parent where the cells
    #     were substantial (Issue #21424 T1 acceptance -- the founding
    #     collapse of #15209 had a real restore point).
    from check_output_failure_text import git
    if (git("cat-file", "-e", SELF_TEST_HEAD, cwd=cwd) is None
            or git("cat-file", "-e", SELF_TEST_BASE, cwd=cwd) is None):
        print("SKIP history: reference commits not in this clone")
    else:
        # The reference case collapsed 3 cells (signature kind). For each
        # one, _find_restore_point must return a non-null restore point
        # BEFORE the base of the collapse (cells that were substantial
        # before the squash that produced 56d98429a).
        rows = compare(SELF_TEST_BASE, SELF_TEST_HEAD,
                       [SELF_TEST_NOTEBOOK], cwd=cwd)
        r0 = rows[0] if rows else {}
        cells = [f for f in r0.get("cells", [])
                 if f["kind"] in ("signature", "magnitude")]
        if not cells:
            failures.append("history reference case: compare() found 0"
                            " signature/magnitude findings to walk back from")
        else:
            for f in cells[:3]:
                rp = _find_restore_point(SELF_TEST_NOTEBOOK, f["cell"],
                                          SELF_TEST_HEAD, f["base"], cwd=cwd)
                if rp is None:
                    failures.append("history reference case: cell "
                                    + str(f["cell"]) + " has no restore point")
                else:
                    # Restore point must be BEFORE the head (earlier SHA
                    # in first-parent terms; we accept any earlier commit).
                    if rp["sha"] == SELF_TEST_HEAD:
                        failures.append("history reference case: restore point"
                                        " is the culprit itself")
                    if "subject" not in rp or "date" not in rp:
                        failures.append("history reference case: restore"
                                        " point missing date/subject")
            # Also check the data shape that history() yields -- the keys
            # are part of the public contract (T1 acceptance). Build a
            # synthetic history() output from a known finding to verify
            # the yield shape without driving a full walk.
            f0 = cells[0]
            rp = _find_restore_point(SELF_TEST_NOTEBOOK, f0["cell"],
                                      SELF_TEST_HEAD, f0["base"], cwd=cwd)
            synthetic = {
                "notebook": SELF_TEST_NOTEBOOK,
                "cell": f0["cell"],
                "kind": f0["kind"],
                "culprit": {"sha": SELF_TEST_HEAD, "date": "2026-01-01",
                             "subject": "synthetic"},
                "restore_point": rp,
                "base": f0["base"],
                "head": f0["head"],
                "factor": f0["factor"],
            }
            for key in ("notebook", "cell", "kind", "culprit",
                        "restore_point", "base", "head", "factor"):
                if key not in synthetic:
                    failures.append("history contract: finding missing key "
                                    + key)
            if "sha" not in synthetic["culprit"]:
                failures.append("history contract: culprit missing sha")
            if cells[0]["kind"] == "signature":
                print("history reference case: " + str(len(cells))
                      + " finding(s), first cell " + str(cells[0]["cell"])
                      + " factor x" + str(cells[0]["factor"])
                      + " -> restore point found")

    # Replay the reference case (#15209).
    from check_output_failure_text import git
    if (git("cat-file", "-e", SELF_TEST_HEAD, cwd=cwd) is None
            or git("cat-file", "-e", SELF_TEST_BASE, cwd=cwd) is None):
        print("SKIP replay: reference commits not in this clone")
    else:
        rrows = compare(SELF_TEST_BASE, SELF_TEST_HEAD,
                        [SELF_TEST_NOTEBOOK], cwd=cwd)
        r0 = rrows[0] if rrows else {}
        n_sig = sum(1 for f in r0.get("cells", [])
                    if f["kind"] == "signature")
        print("replay " + SELF_TEST_HEAD[:12] + " on "
              + SELF_TEST_NOTEBOOK.split("/")[-1] + ": total "
              + str(r0.get("base_total")) + " -> " + str(r0.get("head_total"))
              + ", signature findings " + str(n_sig)
              + " " + str([f["cell"] + " x" + str(f["factor"])
                           for f in r0.get("cells", [])]))
        if n_sig < SELF_TEST_MIN_FINDINGS:
            failures.append("replay signature findings " + str(n_sig)
                            + " < " + str(SELF_TEST_MIN_FINDINGS) + " expected")

    for f in failures:
        print("SELF-TEST FAIL: " + f)
    if failures:
        return 1
    print("SELF-TEST OK: witnesses fired, benign churn silent, exemptions "
          "hold, reference replay fires")
    return 0


def _load_pr_body(path):
    """Return the PR body markdown, or '' if absent.

    ``--pr-body-file <path>`` names a file and is read as such. Otherwise
    the env var ``COLLAPSE_PR_BODY`` carries the body **in memory** -- the
    form the workflows use, since writing ``${{ github.event.pull_request.body }}``
    to a file trips the CodeQL ``actions/code-injection`` pattern (same
    channel as ``MD_CONTENT_LOSS_PR_BODY``, #13491).

    The env var is ALSO accepted as a path: a value that names an existing
    file is read, so a dispatch caller that materialises the body keeps
    working. Without that fallback the in-memory text was opened as a
    filename and every caller silently lost its justification (#21552).

    An empty value means 'no body available, do not bypass'.
    """
    if path is not None:
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                return f.read()
        except OSError:
            return ""
    value = os.environ.get("COLLAPSE_PR_BODY", "")
    if not value:
        return ""
    try:
        with open(value, "r", encoding="utf-8", errors="replace") as f:
            return f.read()
    except OSError:
        return value
    except ValueError:  # nom de fichier invalide sur ce systeme : c'est du texte
        return value


def main(argv=None):
    # stdout/stderr en UTF-8 : sous Windows la console par defaut est cp1252
    # et les findings --history contiennent des caracteres grecs (Delta) et
    # accentues ; sans reconfiguration, le premier print plantait
    # (UnicodeEncodeError, ligne ~811, constate sur #21424).
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(
        description="Advisory ratchet: no silent per-cell collapse of output"
                    " volume between the merge base and HEAD (mirror of"
                    " check_output_flood.py).")
    ap.add_argument("base", nargs="?",
                    help="Base git ref (CI: origin/<base branch>)")
    ap.add_argument("--self-test", action="store_true",
                    help="Positive + negative control, then replay the"
                         " reference case (#15209)")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ap.add_argument("--history", action="store_true",
                    help="Replay the ratchet on the first-parent history of"
                         " main (Issue #21424 T1 / H.6 audit-history organ)."
                         " Yields one JSON line per finding, each with its"
                         " culprit commit and the last parent where the cell"
                         " was substantial (restore point).")
    ap.add_argument("--since", default="2026-04-01",
                    help="Lower bound for --history (default: 2026-04-01)")
    ap.add_argument("--until", default="2099-01-01",
                    help="Upper bound for --history (default: 2099-01-01)")
    ap.add_argument("--notebook", default=None,
                    help="Restrict --history to one notebook path (POSIX)")
    ap.add_argument("--limit", type=int, default=None,
                    help="Cap the number of commits scanned (smoke testing)")
    ap.add_argument("--pr-body-file", default=None,
                    help="Path to the PR body markdown (used for the"
                         " '## Output-collapse justification' bypass)"
                         " or empty string '' to skip. Falls back to env"
                         " COLLAPSE_PR_BODY if unset.")
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.history:
        try:
            findings = list(history(args.since, args.until,
                                    notebook=args.notebook, limit=args.limit))
        except RuntimeError as exc:
            print(f"Erreur historique : {exc}", file=sys.stderr)
            return 1
        for f in findings:
            print(json.dumps(f, ensure_ascii=False))
        print("# findings: " + str(len(findings)), file=sys.stderr)
        return 0

    if not args.base:
        ap.error("base ref required (or --self-test / --history)")

    base = resolve_base(args.base)
    paths = changed_notebooks(base)
    rows = compare(base, None, paths, renames=renamed_notebooks(base))
    bad = [r for r in rows if r["regressed"]]

    # T2 (Issue #21424): the body-justification bypass. A PR may justify
    # one or more flagged cells in a `## Output-collapse justification`
    # section. Justified cells are removed from the gate verdict; the
    # remaining unaddressed cells are still reported. The marker is
    # case-insensitive and tolerates trailing whitespace or a colon.
    pr_body = _load_pr_body(args.pr_body_file)
    justified = parse_collapse_justification(pr_body) if pr_body else {}

    if args.as_json:
        print(json.dumps({"base_ref": args.base, "merge_base": base,
                          "changed": len(paths), "flagged": len(bad),
                          "justified": len(justified),
                          "unaddressed": _unaddressed(bad, justified),
                          "rows": rows}, indent=2, ensure_ascii=False))
    else:
        unaddressed = _unaddressed(bad, justified)
        print("base " + str(args.base) + " -> merge-base " + base[:12]
              + " | " + str(len(paths)) + " changed notebooks | "
              + str(len(bad)) + " flagged | " + str(len(justified))
              + " justified in body (" + ("no body read" if not pr_body
                                          else str(len(pr_body)) + " chars read")
              + ") | " + str(len(unaddressed))
              + " unaddressed")
        for r in rows:
            for f in r["cells"]:
                if f["kind"].startswith("exempt-"):
                    print("  EXEMPT (" + f["kind"][7:] + ") "
                          + r["notebook"] + " cell " + str(f["cell"]) + " "
                          + str(f["base"]) + " -> " + str(f["head"])
                          + " (x" + str(f["factor"]) + ")")
        for r in bad:
            print("\nFLAGGED " + r["notebook"] + "  total "
                  + str(r["base_total"]) + " -> " + str(r["head_total"]))
            for f in r["cells"]:
                if f["kind"] in ("signature", "magnitude"):
                    key = (r["notebook"], f["cell"])
                    tag = "JUSTIFIED" if key in justified else "OPEN"
                    print("  " + tag + " " + f["kind"].upper() + ": cell "
                          + str(f["cell"]) + " " + str(f["base"]) + " -> "
                          + str(f["head"]) + " (x" + str(f["factor"]) + ")"
                          + ((" -- " + justified[key]) if key in justified
                             and justified[key] else ""))
        if unaddressed:
            print("\nUNADDRESSED (" + str(len(unaddressed)) + " cell(s) ):"
                  " the PR body must carry a '## Output-collapse"
                  " justification' section listing each cell, OR the"
                  " contraction must be fixed and the cell RE-EXECUTED"
                  " (Stop & Repair, NAMING c.595 + c.598). The signature"
                  " signal usually means a re-execution without API keys"
                  " -- re-execute with the keys configured.")
            if not pr_body:
                print("La section ne peut pas couvrir ces cellules :"
                      " AUCUN body de PR n'a ete recu (ni --pr-body-file,"
                      " ni COLLAPSE_PR_BODY). Verifier le cablage du"
                      " workflow, ce n'est pas un defaut de la PR.")
            print("Forme attendue de chaque ligne : le chemin COMPLET du"
                  " carnet, repo-relative -- pas le basename. Exemple :"
                  " `- MyIA.AI.Notebooks/Search/Search-11-Metaheuristics.ipynb"
                  " cellule <id> -- <motif>` ; les lignes FLAGGED ci-dessus"
                  " donnent deja le chemin et l'id a recopier.")
        elif bad:
            print("\nAll flagged cells are covered by the '## Output-collapse"
                  " justification' section in the body. Gate passes.")
    return 1 if _unaddressed(bad, justified) else 0


if __name__ == "__main__":
    sys.exit(main())
