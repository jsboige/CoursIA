#!/usr/bin/env python3
"""Per-PR advisory check for the ">= 3 exercises" convention (#2161).

This is the missing ORGAN pointed out by issue #8814: the convention
(``.claude/rules/three-exercises-per-notebook.md``) and its tool
(``count_exercises.py``) existed, but nothing wired the tool to a PR, so the
rule relied entirely on reviewer vigilance. This script + the
``exercises-advisory.yml`` workflow make the convention VISIBLE on each PR.

It is ADVISORY by design (issue #8814 acceptance 5): it always exits 0. The
actionable payload is the ``exercises-below-threshold`` LABEL the workflow
posts when a modified notebook is below threshold -- never the green
conclusion of the job, which is green by construction. A reviewer who reads
only "exit 0" as "conforming" has read the wrong signal (the same trap that
let a non-conforming PR through in #8797).

Consumes, never re-implements, the classification of ``count_exercises.py``
(issue #8814 acceptance 4): it calls ``classify_notebook`` (the corpus/kind
logic -- setup/Lean exemptions, out-of-corpus artifacts) and
``count_exercises_in_notebook`` (the count). If the two diverged because this
script reinvented the rules, the label and the canonical tool would disagree.

Scope: only ``*.ipynb`` MODIFIED by the PR (issue #8814 acceptance 1) -- not
a repo-wide scan on every push. The caller passes the changed paths.

#18740 — Extension credited examples
-------------------------------
In addition to the exercise count, this script now also reports the loss of
**credited examples** (exemple guides portant une attribution ``#NNNN``)
between the base and the head of the PR. The detector lives in
``check_credited_examples.py`` (acceptance #18740); this script merely calls
it for each modified notebook and surfaces the loss in the payload under the
key ``credited_examples_lost``. The dedicated ``exemples-loss:`` exemption
marker (analogue of plan-loss: from #14532) is honored if a ``--pr-body-file``
is passed.

Le câblage CI existe (``exercises-advisory.yml`` : ``--base`` + body +
label ``credited-examples-lost``) mais est **présent, dormant sous les
déclencheurs actuels** : le workflow ne tourne que sur ``schedule`` et
``workflow_dispatch`` (tranche 1 de #12817), qui n'ouvrent pas de contexte
PR -- la branche crédités est donc toujours sautée et le label ne peut pas
être posé. Faire tirer ce câblage est suivi par #19101. Ce script expose le
verdict regardless (logs + ``--json``) pour les passes locales.

Usage:
    python check_pr_exercises.py --paths a.ipynb b.ipynb
    python check_pr_exercises.py --paths a.ipynb --json
    git diff --name-only BASE HEAD -- '*.ipynb' | python check_pr_exercises.py --stdin
    python check_pr_exercises.py --paths a.ipynb --base origin/main --head HEAD --pr-body-file body.md

#32039 — Ratchet base-vs-PR
---------------------------
``--ratchet`` (avec ``--base`` obligatoire) ne rapporte que les findings
**NOUVEAU** par rapport a la base : un carnet deja sous le seuil a la base
(stock herite) n'est pas attribue a la PR ; un carnet absent de la base ou
devenu sous le seuil est rapporte. Les ``parse_errors`` restent toujours
rapportes (un carnet non lu n'est jamais excuse par un ratchet).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path

# Import the canonical classification + counter rather than re-implementing
# them (issue #8814 acceptance 4: the two must not diverge).
_TOOLS_DIR = Path(__file__).resolve().parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from count_exercises import (  # noqa: E402
    OUT_OF_CORPUS_KINDS,
    classify_notebook,
    count_exercises_in_notebook,
)

# #18740 — extension credited examples (consumes the sibling module).
try:
    from check_credited_examples import (  # noqa: E402
        _read_git_blob,
        _read_nb,
        count_credited_examples,
        diff_examples,
        _exemption_markers,
        _norm_title,
    )
    _HAS_CREDITED = True
except ImportError:  # pragma: no cover -- safety: missing sibling must not crash
    _HAS_CREDITED = False

LABEL_NAME = "exercises-below-threshold"
# A SECOND, distinct label for notebooks the checker could NOT READ (issue #8819).
# "I could not measure" and "I measured, it is below threshold" are two different
# states calling for two different reactions, so they get two different labels --
# collapsing them into one would re-create the very defect #8819 fixes (a gate
# whose official signal reassures while the true state sleeps in the log).
LABEL_UNPARSEABLE = "exercises-unparseable"


@dataclass
class NotebookVerdict:
    """One notebook's advisory verdict, with the evidence the label needs."""

    path: str
    kind: str
    threshold: int | None  # None = out of corpus (convention does not apply)
    count: int
    status: str  # 'sub_threshold' | 'ok' | 'out_of_corpus' | 'parse_error'
    detail: str = ""
    # #18740 — credited examples loss (None si pas vérifié : base/head absents).
    credited_lost: int = 0
    credited_lost_unexempted: int = 0
    credited_lost_titles: list[str] = field(default_factory=list)
    # #18761 — visible status of the credited-diff computation. 'ok' if the diff
    # was computed; 'skipped' if no base_ref; 'error: <type>' if it failed.
    # The advisory workflow reads this to decide whether to pose the
    # 'credited-examples-lost' label (only when status == 'ok' AND
    # credited_lost_unexempted > 0).
    credited_diff_status: str = "skipped"


@dataclass
class CheckResult:
    """Aggregate verdict over all PR-modified notebooks."""

    sub_threshold: list[NotebookVerdict] = field(default_factory=list)
    ok: list[NotebookVerdict] = field(default_factory=list)
    out_of_corpus: list[NotebookVerdict] = field(default_factory=list)
    parse_errors: list[NotebookVerdict] = field(default_factory=list)
    # #18740 — credited examples perdues, agregees.
    credited_lost_total: int = 0
    credited_lost_unexempted_total: int = 0
    # #32039 — ratchet base-vs-PR : les findings sous le seuil qui etaient
    # DEJA sous le seuil a la base (stock herite) ne sont pas atribues a la PR.
    ratchet_active: bool = False
    ratchet_inherited: list[NotebookVerdict] = field(default_factory=list)

    def as_payload(self) -> dict:
        """Machine-readable payload for the workflow to decide the labels.

        Issue #8819: a notebook the checker could not read is NOT conforming --
        it is UNVERIFIED. The summary therefore exposes ``unverified`` (parse
        errors) at the top, and the payload carries TWO labels: one for
        "measured, below threshold" (below_threshold) and one for "could not
        measure" (unparseable). The workflow raises each when its count is > 0,
        and crucially never claims "all conform" while ``unverified > 0``.

        #18761: the ``credited_diff_statuses`` field exposes per-notebook the
        status of the credited-diff computation. The advisory NEVER poses the
        ``credited-examples-lost`` label when ANY notebook reports a non-OK
        status (i.e. ``error: ...``); it reports a "diff-error" advisory
        instead, so a broken diff doesn't masquerade as "0 verified".
        """
        n_sub = len(self.sub_threshold)
        n_parse = len(self.parse_errors)
        n_ok = len(self.ok)
        n_out = len(self.out_of_corpus)
        # #18761 — agrège les statuts du credited-diff sur l'ensemble des
        # notebooks in-corpus. Une seule erreur bloque la pose du label
        # credited-examples-lost.
        diff_statuses = [
            v.credited_diff_status
            for v in (self.sub_threshold + self.ok + self.parse_errors)
        ]
        diff_errors = [s for s in diff_statuses if s.startswith("error:")]
        return {
            "labels": {
                "below_threshold": {"name": LABEL_NAME, "count": n_sub},
                "unparseable": {"name": LABEL_UNPARSEABLE, "count": n_parse},
                # #18740 / #18761 -- label pose ONLY si tous les credited-diff
                # ont reussi (pas d'error: dans diff_statuses) ET count > 0.
                "credited_examples_lost": {
                    "name": "credited-examples-lost",
                    "count": self.credited_lost_unexempted_total
                    if not diff_errors else 0,
                    "blocked_by_errors": len(diff_errors),
                },
            },
            "summary": {
                # unverified FIRST (issue #8819 criterion 4): a glance at the
                # payload makes the gap obvious without arithmetic. A gate that
                # claims more than it measured is the defect class #8819 fixes.
                "unverified": n_parse,
                "total": n_sub + n_ok + n_out + n_parse,
                # in_corpus counts everything the convention COULD apply to,
                # including unparseable ones -- an unread notebook is still in
                # the corpus, just not measured.
                "in_corpus": n_sub + n_ok + n_parse,
                "out_of_corpus": n_out,
                "below_threshold": n_sub,
                "sub_threshold": n_sub,  # kept alias for readability
                "parse_errors": n_parse,
                # #18740
                "credited_lost_total": self.credited_lost_total,
                "credited_lost_unexempted": self.credited_lost_unexempted_total,
                # #18761
                "credited_diff_errors": len(diff_errors),
            },
            "sub_threshold": [asdict(v) for v in self.sub_threshold],
            "ok": [asdict(v) for v in self.ok],
            "out_of_corpus": [asdict(v) for v in self.out_of_corpus],
            "parse_errors": [asdict(v) for v in self.parse_errors],
            # #18761 -- detail de chaque credited-diff pour le log.
            "credited_diff_per_notebook": [
                {"path": v.path, "status": v.credited_diff_status}
                for v in (self.sub_threshold + self.ok + self.parse_errors)
            ],
            # #32039 -- ratchet base-vs-PR : le bloc rend la distinction
            # nouveau/herite lisible meme quand le compte "new" est 0 (un
            # ratchet silencieux sur du stock herite doit se voir).
            "ratchet": {
                "active": self.ratchet_active,
                "new": n_sub,
                "inherited": len(self.ratchet_inherited),
                "inherited_paths": [v.path for v in self.ratchet_inherited],
            },
        }


def _base_exercise_count(path: Path, base_ref: str) -> int | None:
    """Nombre d'exercices de ``path`` a ``base_ref``, ou ``None`` si illisible.

    #32039 — ``None`` couvre les deux cas « nouveau par rapport a la base » :
    blob absent (carnet ajoute par la PR) et blob non analysable a la base.
    Dans les deux cas le finding ne peut PAS etre attribue a du stock herite,
    donc l'appelant le rapporte comme NOUVEAU. Un ratchet qui cacherait des
    findings neuf derriere une base illisible serait vert pour la mauvaise
    raison (le controle positif de #8814 s'applique aussi au ratchet).

    La classification reste sur ``path`` (regles de repertoire), comme dans
    ``check_notebooks`` : le blob temporaire de la base ne porte pas les
    regles de repertoire.
    """
    try:
        blob = _read_git_blob(base_ref, str(path).replace("\\", "/"))
    except (subprocess.CalledProcessError, OSError):
        return None
    cnt = count_exercises_in_notebook(blob)
    if cnt.parse_error is not None:
        return None
    return cnt.count


def check_notebooks(
    paths: list[Path],
    base_ref: str = "",
    head_ref: str = "",
    pr_body: str = "",
    base_path_of: dict[str, str] | None = None,
    ratchet: bool = False,
) -> CheckResult:
    """Classify + count each path, bucketing by advisory status.

    A notebook is ``sub_threshold`` only when it is IN the pedagogical corpus
    (threshold is not None) AND its exercise count is below its KIND-SPECIFIC
    threshold. A setup notebook (threshold 0), a Lean notebook (threshold 2),
    or an out-of-corpus artifact is never sub-threshold -- the rule exempts
    them, and this function consumes that exemption rather than overriding it.

    #18740 -- if ``base_ref`` is provided, this additionally diffs the credited
    examples between the base and the head, honoring the ``exemples-loss:``
    exemption markers from ``pr_body``. The default (``base_ref=""``) skips
    this check (preserves backward compatibility for callers that don't pass
    a base ref).

    #19251 -- ``base_path_of`` maps a ``path`` to the location it had at the
    base, for a notebook the PR **renamed**: the credited diff then reads
    ``base:previousFilename`` against ``head:path`` instead of the same path on
    both sides (which would find nothing at the base and read as a full loss).
    Absent from the map, ``path`` is used for both sides -- the pre-rename case.

    #32039 -- ``ratchet=True`` (with ``base_ref``) filters the sub-threshold
    bucket down to NEW findings : a notebook already below its kind threshold
    at the base is inherited stock and is not attributed to the PR (it is
    recorded in ``ratchet_inherited`` for transparency). A notebook absent
    from the base, or that fell below the threshold, is reported. Parse
    errors are never filtered by the ratchet.
    """
    result = CheckResult()
    result.ratchet_active = bool(ratchet and base_ref and _HAS_CREDITED)
    # Pré-calcul des exemptions une seule fois (cf. #18740).
    exemption_index: set[tuple] = set()
    if pr_body and _HAS_CREDITED:
        for ex in _exemption_markers(pr_body):
            exemption_index.add((ex["notebook"], _norm_title(ex["title"])))

    for path in paths:
        kind, threshold = classify_notebook(path)
        if threshold is None:
            result.out_of_corpus.append(
                NotebookVerdict(
                    path=str(path), kind=kind, threshold=None,
                    count=0, status="out_of_corpus",
                    detail=f"out of corpus (kind={kind}) -- convention does not apply",
                )
            )
            continue

        # #19215 (review 5411248369) : le comptage doit porter sur la MEME
        # revision que le diff credite, pas sur l'arbre du jour. Un carnet
        # MODIFIE par une PR puis RENOMME (ou supprime) par une PR suivante
        # est absent de l'arbre : `count_exercises_in_notebook` levait un
        # FileNotFoundError qui emportait tout le balayage -- les autres PR
        # de la fenetre n'etaient pas mesurees. Le blob de tete, lui, existe
        # par construction pour un chemin MODIFIED.
        #
        # La classification, elle, reste sur `path` : `classify_notebook` lit
        # les regles de REPERTOIRE (`IIT/`, `groupe-`, `_`) et le fichier
        # temporaire du blob ne les porte pas -- classify sur le blob
        # reclasserait le carnet en `archive`/`tooling` sur son seul prefixe.
        count_path = path
        if head_ref and _HAS_CREDITED:
            try:
                count_path = _read_git_blob(head_ref, str(path).replace("\\", "/"))
            except (subprocess.CalledProcessError, OSError):
                # Blob absent de la tete : on garde l'arbre du jour. Si lui
                # aussi manque, l'echec est nomme par l'appelant (sweep).
                count_path = path
        cnt = count_exercises_in_notebook(count_path)
        if cnt.parse_error is not None:
            result.parse_errors.append(
                NotebookVerdict(
                    path=str(path), kind=kind, threshold=threshold,
                    count=cnt.count, status="parse_error", detail=cnt.parse_error,
                )
            )
            continue

        verdict = NotebookVerdict(
            path=str(path), kind=kind, threshold=threshold, count=cnt.count,
            status="ok" if cnt.count >= threshold else "sub_threshold",
        )

        # #18740 -- credited examples loss.
        if base_ref and _HAS_CREDITED:
            try:
                # HEAD : fichier de travail par défaut, ou ref git explicite.
                if head_ref:
                    head_blob = _read_git_blob(head_ref, str(path).replace("\\", "/"))
                    head_examples = count_credited_examples(_read_nb(head_blob))
                else:
                    head_examples = count_credited_examples(_read_nb(path))
                # #19251 -- un carnet RENOMME par la PR n'existe pas au meme
                # chemin dans la base : sans la correspondance, `base:path`
                # rendrait un blob absent et le diff lirait une perte totale.
                # La carte est clee en POSIX (le chemin GraphQL) : on normalise
                # la cle du `Path` avant de la consulter, sinon sous Windows
                # (`str(path)` rend des `\`) la correspondance raterait en
                # silence et le renommage redeviendrait non mesure.
                posix_path = str(path).replace("\\", "/")
                base_side = (base_path_of or {}).get(posix_path, posix_path)
                base_path = _read_git_blob(base_ref, base_side)
                base_examples = count_credited_examples(_read_nb(base_path))
                diff = diff_examples(base_examples, head_examples)
                nb_name = path.name
                lost_unexempted = []
                for ex in diff["lost"]:
                    if (nb_name, _norm_title(ex["title"])) in exemption_index:
                        continue
                    lost_unexempted.append(ex)
                verdict.credited_lost = len(diff["lost"])
                verdict.credited_lost_unexempted = len(lost_unexempted)
                verdict.credited_lost_titles = [e["title"] for e in lost_unexempted]
                verdict.credited_diff_status = "ok"
                result.credited_lost_total += len(diff["lost"])
                result.credited_lost_unexempted_total += len(lost_unexempted)
            except Exception as exc:  # pragma: no cover -- git blob may fail
                # #18761 -- surface the error visibly: status='error: <type>'
                # is the only field the advisory workflow relies on to NOT
                # pose the label. detail carries the message for the log.
                err_type = type(exc).__name__
                verdict.credited_diff_status = f"error: {err_type}"
                verdict.detail = (
                    verdict.detail + f" | credited-diff error: {err_type}: {exc}"
                ).strip(" |")

        if cnt.count < threshold:
            result.sub_threshold.append(verdict)
        else:
            result.ok.append(verdict)

    # #32039 -- filtre ratchet : un finding sous le seuil n'est attribue a la
    # PR que s'il est NOUVEAU par rapport a la base. Le stock herite (deja
    # sous le seuil a la base) est conserve dans ratchet_inherited pour la
    # transparence du payload, mais ne porte pas le label.
    if result.ratchet_active and result.sub_threshold:
        kept: list[NotebookVerdict] = []
        for v in result.sub_threshold:
            base_cnt = _base_exercise_count(Path(v.path), base_ref)
            if base_cnt is None or base_cnt >= v.threshold:
                kept.append(v)
            else:
                result.ratchet_inherited.append(v)
        result.sub_threshold = kept
    return result


def _render_text(result: CheckResult) -> str:
    """Human-readable summary (the workflow log; the labels are separate).

    Issue #8819 criterion 2: the closing line asserts ONLY what was measured.
    ``All ... meet their threshold`` is conditional on ``parse_errors == 0`` --
    otherwise the honest statement is "N could not be parsed -- NOT verified",
    never a blanket claim of conformity over notebooks the checker never read.
    """
    s = result.as_payload()["summary"]
    lines = [
        f"Notebooks checked   : {s['total']}",
        f"In corpus           : {s['in_corpus']}",
        f"Out of corpus       : {s['out_of_corpus']}",
        f"Below threshold     : {s['below_threshold']}",
        f"Unverified (parse)  : {s['unverified']}",
    ]
    if result.ratchet_active:
        lines.append(
            f"Ratchet (base)       : {s['below_threshold']} new, "
            f"{len(result.ratchet_inherited)} inherited (not attributed)"
        )
    lines += [
        f"#18740 credited lost: {s['credited_lost_total']} "
        f"(unexempted: {s['credited_lost_unexempted']})",
    ]
    if result.sub_threshold:
        lines.append(
            f"\n--- Below threshold (label: {LABEL_NAME}) ---"
        )
        for v in result.sub_threshold:
            lines.append(
                f"  [{v.count}/{v.threshold}] ({v.kind}) {v.path}"
            )
    if result.out_of_corpus:
        lines.append("\n--- Out of corpus (exempt, not labelled) ---")
        for v in result.out_of_corpus:
            lines.append(f"  ({v.kind}) {v.path} -- {v.detail}")
    if result.parse_errors:
        lines.append(
            f"\n--- Unverified: could not parse (label: {LABEL_UNPARSEABLE}) ---"
        )
        for v in result.parse_errors:
            lines.append(f"  {v.path}: {v.detail[:120]}")
    # #18740 — credited examples lost.
    credited_losers = [
        v for v in (*result.sub_threshold, *result.ok)
        if v.credited_lost_unexempted > 0
    ]
    if credited_losers:
        lines.append(
            f"\n--- Credited examples lost (label: credited-examples-lost) ---"
        )
        for v in credited_losers:
            for title in v.credited_lost_titles:
                lines.append(f"  {v.path}: {title}")
    # Criterion 2: assert only what was measured. A parse error means we did
    # NOT measure that notebook, so "all meet threshold" would be a false claim.
    if s["unverified"] > 0:
        lines.append(
            f"\n{s['unverified']} notebook(s) could not be parsed -- NOT verified."
        )
    elif not result.sub_threshold:
        lines.append(
            "\nAll in-corpus modified notebooks meet their threshold."
        )
    return "\n".join(lines)


def _collect_paths(argv_paths: list[str], from_stdin: bool) -> list[Path]:
    """Resolve paths from CLI args and/or stdin (one path per line).

    The workflow pipes ``git diff --name-only`` output here. Blank lines and
    duplicates are dropped; non-existent paths are warned and skipped (a
    deleted notebook has nothing to count).
    """
    raw: list[str] = list(argv_paths)
    if from_stdin:
        raw += [ln.strip() for ln in sys.stdin if ln.strip()]
    seen: set[str] = set()
    paths: list[Path] = []
    for r in raw:
        if r in seen:
            continue
        seen.add(r)
        p = Path(r)
        if not p.exists():
            print(f"warning: {r} does not exist (deleted?), skipping", file=sys.stderr)
            continue
        if p.suffix != ".ipynb":
            continue
        paths.append(p)
    return paths


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Per-PR advisory check for the >= 3 exercises convention (#2161). "
            "Always exits 0 (advisory): the signal is the "
            f"'{LABEL_NAME}' label, not this exit code."
        ),
    )
    parser.add_argument(
        "--paths", nargs="*", default=[],
        help="Notebook paths modified by the PR.",
    )
    parser.add_argument(
        "--stdin", action="store_true",
        help="Also read paths from stdin (one per line; e.g. git diff output).",
    )
    parser.add_argument(
        "--json", dest="json_out", action="store_true",
        help="Emit machine-readable JSON (the workflow parses this for the label).",
    )
    # #18740 -- paramètres du diff credited examples.
    parser.add_argument(
        "--base", default="",
        help="Ref git de la base (defaut vide = skip credited-diff).",
    )
    parser.add_argument(
        "--head", default="",
        help="Ref git de la tête (informative ; le script lit le fichier de travail).",
    )
    parser.add_argument(
        "--pr-body-file", default="",
        help="Chemin vers le body PR (pour lire les exemptions exemples-loss:).",
    )
    # #32039 -- ratchet base-vs-PR.
    parser.add_argument(
        "--ratchet", action="store_true",
        help="Ne rapporte que les findings NOUVEAU vs la base (--base requis). "
             "Le stock herite (deja sous le seuil a la base) n'est pas attribue.",
    )
    args = parser.parse_args(argv)
    if args.ratchet and not args.base:
        parser.error("--ratchet requiert --base (le ratchet se mesure contre une base)")

    paths = _collect_paths(args.paths, args.stdin)
    pr_body = ""
    if args.pr_body_file:
        try:
            pr_body = Path(args.pr_body_file).read_text(encoding="utf-8", errors="replace")
        except OSError:
            pr_body = ""
    if not paths:
        msg = "No modified notebooks in corpus to check."
        if args.json_out:
            payload = CheckResult().as_payload()
            payload["note"] = msg
            print(json.dumps(payload, indent=2, ensure_ascii=False))
        else:
            print(msg)
        return 0

    result = check_notebooks(
        paths, base_ref=args.base, head_ref=args.head, pr_body=pr_body,
        ratchet=args.ratchet,
    )
    if args.json_out:
        print(json.dumps(result.as_payload(), indent=2, ensure_ascii=False))
    else:
        print(_render_text(result))
    # Advisory: NEVER exit non-zero (issue #8814 acceptance 5).
    return 0


if __name__ == "__main__":
    sys.exit(main())
