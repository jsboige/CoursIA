#!/usr/bin/env python3
"""Per-PR cell-ordering REGRESSION gate (Epic #3240).

Compares the HIGH cell-ordering findings of a notebook between its base revision
and its PR (head) revision and fails only on a *regression* -- a HIGH finding
present in head that was NOT already present in base. Pre-existing HIGH findings
in legacy notebooks therefore do NOT block unrelated PRs; they are tracked
separately under Epic #3240. A brand-new notebook (no base) must be clean: with
an empty base, every HIGH finding counts as a regression.

A finding's identity is its (category, message) pair -- the message embeds the
offending section/exercise numbers, so it is specific enough that moving a bug
around does not mask a newly introduced one. The ratchet compares the pair
MULTIPLICITIES (a counter per pair), not the pair sets, so a second occurrence
of a category already in the inherited stock is still a regression (see the
--severity note below).

Usage:
    cell_order_ci.py --base <base.ipynb|NONE> --head <head.ipynb>
    cell_order_ci.py --base-ref <git-ref> --head <head.ipynb>

--base and --head are FILE PATHS to the notebook revisions on disk -- NOT git
refs. Passing a git ref (e.g. `--head HEAD` or `--base main`) is a usage error:
the path does not exist, and the gate fails loudly with a SystemExit naming the
cause, instead of silently reporting "no regression". `NONE` is the only
accepted non-path value for --base; it means "new notebook, no base".

--base-ref (#22209, absorption dans la voie rapide) is the second entry point:
the base revision is read from the git blob `<ref>:<head path>`, reproducing
the loop the standalone workflow ran (`git show "$BASE:$nb"`). A blob absent
from the ref means "new notebook": the base signature set is empty, exactly the
`NONE` semantics of the original loop (`git cat-file -e` guard). A blob absent
because the notebook was MOVED (renamed) between the ref and the PR is detected
by a Git-confirmed rename (`git diff -M`, #32114 case 1; a homonym whose old
path persists is not a rename and keeps an empty base): the old path's blob
becomes the base, so the inherited stock is attributed instead of announced as
new findings. An
unreadable notebook (broken JSON / non-UTF-8 / IO) is never read as "clean" --
it raises (reserve #32114, case 2), because "scan impossible" must not pass a
corrupted head silently. The fast lane passes `{base_ref}` = `origin/<base
branch>`; `--base` and `--base-ref` are mutually exclusive.

--severity (#32038, T4 de #31426) selects the severity the ratchet judges:
default HIGH (the blocking leg, unchanged); `MED` targets the DANGLING_INTRO /
INTERP_BEFORE_CODE findings that the HIGH-only wrapper never saw. The ratchet
semantics are identical at every severity: only findings NEW in head are
reported, never the inherited stock. "New" is measured per (category, message)
MULTIPLICITY -- the positive part of head - base counts per pair -- so a second
DANGLING_INTRO added to a notebook that already inherits one IS a regression.
This matters because the two MED messages are constant strings (scan_cell_ordering
.py): a set comparison would keep the second occurrence silent (NanoClaw review
P2 on head bdd9d655).

--advisory (#32038) makes the leg signal-only: findings are printed, the exit
code stays 0. The fast-lane guard does NOT pass it (NanoClaw review P2): with
`blocking: false` in the registry, a non-zero rc already renders as a neutral
"signale (advisory)" verdict that is readable in the checks list, while rc 0
would render a green "OK" over a published finding. The flag remains for
signal-only runs.

Exit codes:
    0 - no new findings at the chosen severity, or --advisory (signal only)
    1 - one or more NEW findings introduced by head (regression), non-advisory
    nonzero (SystemExit) - scan impossible (unreadable notebook) or unreadable
        base blob: the gate refuses to report "clean" or "no regression" over
        an input it could not read (#32114, case 2).
"""

import argparse
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from scan_cell_ordering import scan_notebook  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]


def signatures(path: str | None, severity: str = "HIGH") -> set[tuple[str, str]]:
    """Set of (category, message) for findings at `severity`, or empty.

    `None`/`"NONE"` mean "no base revision" and yield the empty set. A path
    that was provided but does not exist is a usage error (a git ref is not a
    file path): it raises SystemExit instead of silently reporting nothing.
    """
    if not path or path == "NONE":
        return set()
    p = Path(path)
    if not p.exists():
        raise SystemExit(
            "cell_order_ci: --base/--head attend un CHEMIN de fichier, "
            f"reçu {path!r} qui n'existe pas (une ref git ne convient pas)"
        )
    return _signatures_of_file(p, severity)


def high_signatures(path: str | None) -> set[tuple[str, str]]:
    """HIGH-only convenience wrapper of `signatures` (blocking leg, #3240)."""
    return signatures(path, "HIGH")


def _signatures_of_file(p: Path, severity: str) -> set[tuple[str, str]]:
    rep = scan_notebook(p)
    if rep.get("error"):
        # Réserve #32114 (cas 2) : une erreur de scan ne se lit JAMAIS comme
        # « aucun constat ». Un carnet illisible (JSON cassé, non-UTF-8, IO)
        # rend le scan IMPOSSIBLE, pas propre -- le rapporter comme propre
        # laisserait une tête corrompue passer le gate en silence (fail-open).
        raise SystemExit(
            f"cell_order_ci: scan impossible pour {p} ({rep['error']}) -- un "
            "carnet illisible n'est pas un carnet propre"
        )
    return {(f["category"], f["message"]) for f in rep["findings"] if f["severity"] == severity}


def _signature_counts_of_file(p: Path, severity: str) -> Counter:
    rep = scan_notebook(p)
    if rep.get("error"):
        # Réserve #32114 (cas 2) : voir _signatures_of_file -- « scan impossible »
        # n'est jamais « scan propre ».
        raise SystemExit(
            f"cell_order_ci: scan impossible pour {p} ({rep['error']}) -- un "
            "carnet illisible n'est pas un carnet propre"
        )
    return Counter((f["category"], f["message"]) for f in rep["findings"]
                   if f["severity"] == severity)


def signature_counts(path: str | None, severity: str = "HIGH") -> Counter:
    """Multiset of (category, message) for findings at `severity`.

    Same contract as `signatures` (None/"NONE" -> empty, missing path ->
    SystemExit), but the multiplicity of each pair is preserved. The ratchet
    compares these counters so that a second occurrence of a category already
    in the inherited stock is a regression: the two MED messages are constant
    strings, so a set comparison would keep it silent (NanoClaw review P2).
    """
    if not path or path == "NONE":
        return Counter()
    p = Path(path)
    if not p.exists():
        raise SystemExit(
            "cell_order_ci: --base/--head attend un CHEMIN de fichier, "
            f"reçu {path!r} qui n'existe pas (une ref git ne convient pas)"
        )
    return _signature_counts_of_file(p, severity)


def _find_renamed_blob(ref: str, head_path: str) -> str | None:
    """Locate `head_path`'s rename source via Git-confirmed rename detection.

    Un carnet déplacé (renommé) entre la ref de base et la PR n'a pas de blob
    à `<ref>:<head_path>`, mais son ancien chemin vit dans la ref. La
    détection par basename seul (réserve #32114, cas 1) confondait un vrai
    renommage avec une HOMONYMIE : `old/same.ipynb` demeure + `new/same.ipynb`
    ajouté -> le basename match imputait à tort le stock hérité à la
    destination (faux delta=0 au lieu de +1 pour le carnet neuf, contre-épreuve
    adjoint). Git confirme un renommage via `--find-renames` : la ligne
    `R<score>` de `git diff -M` n'apparaît que si l'ancien chemin est SUPPRIMÉ
    dans la tête et qu'un chemin au contenu similaire est ajouté. Une
    homonymie (ancien chemin présent) donne `A`, donc base vide : le carnet
    neuf compte. Renvoie l'ancien chemin d'un renommage confirmé, sinon None
    (fichier réellement neuf ou homonyme non renommé).
    """
    proc = subprocess.run(
        ["git", "diff", "--name-status", "-M", "-z", ref, "HEAD"],
        cwd=REPO_ROOT, capture_output=True,
    )
    if proc.returncode != 0:
        return None
    # `-z` : champs separes par NUL et chemins BRUTS. Sans -z, avec le defaut
    # `core.quotePath=true`, git quote une destination accentuee en escapes
    # octal ("Sciences/Alg\303\250bre/same.ipynb") : la comparaison texte
    # echouerait, le renommage serait ignore et le stock herite traite comme
    # neuf (contre-epreuve adjoint, reserve #32114).
    fields = proc.stdout.decode("utf-8", "replace").split("\0")
    i = 0
    while i < len(fields):
        status = fields[i]
        i += 1
        if not status:
            continue
        if status[0] in "RC" and i + 1 < len(fields):
            old_path, new_path = fields[i], fields[i + 1]
            i += 2
            if status[0] == "R" and new_path == head_path:
                return old_path
        else:
            i += 1  # A/M/D : un seul chemin apres le statut.
    return None


def signature_counts_from_ref(ref: str, head_path: str,
                              severity: str = "HIGH") -> Counter:
    """Counter counterpart of `signatures_from_ref` (#22209 + multiplicity)."""
    proc = subprocess.run(
        ["git", "show", f"{ref}:{head_path}"],
        cwd=REPO_ROOT, capture_output=True,
    )
    if proc.returncode != 0:
        # Blob absent de <ref>:<head_path> : fichier neuf OU carnet déplacé.
        # Un renommage ne se lit pas « neuf » -- sinon le stock hérité est
        # annoncé comme nouveau (réserve #32114, cas 1). Détection par
        # renommage Git confirmé (`git diff -M`).
        renamed = _find_renamed_blob(ref, head_path)
        if renamed is None:
            return Counter()  # fichier réellement neuf : base vide (contrat).
        proc = subprocess.run(
            ["git", "show", f"{ref}:{renamed}"],
            cwd=REPO_ROOT, capture_output=True,
        )
        if proc.returncode != 0:
            raise SystemExit(
                f"cell_order_ci: base blob {ref}:{renamed} (rename target of "
                f"{head_path}) illisible -- refus d'imputer le stock hérité"
            )
    tmp = tempfile.NamedTemporaryFile(suffix=".ipynb", delete=False)
    try:
        tmp.write(proc.stdout)
        tmp.close()
        return _signature_counts_of_file(Path(tmp.name), severity)
    finally:
        Path(tmp.name).unlink(missing_ok=True)


def signatures_from_ref(ref: str, head_path: str, severity: str = "HIGH") -> set[tuple[str, str]]:
    """Base signature set read from the git blob `<ref>:<head_path>` (#22209).

    Fidelity to the standalone workflow's loop: `git cat-file -e "$BASE:$nb"`
    decided base-vs-new-file, and a blob absent from the base ref means a NEW
    notebook (empty base -- every finding at `severity` counts). A blob absent
    because the notebook was MOVED (renamed) is detected by a Git-confirmed
    rename (`git diff -M`, #32114 case 1) so the inherited stock is attributed
    instead of announced as new.
    An unreadable blob raises (reserve #32114, case 2) -- it is never read as
    an empty/clean base.
    """
    proc = subprocess.run(
        ["git", "show", f"{ref}:{head_path}"],
        cwd=REPO_ROOT, capture_output=True,
    )
    if proc.returncode != 0:
        # Blob absent : fichier neuf OU carnet déplacé (réserve #32114, cas 1).
        renamed = _find_renamed_blob(ref, head_path)
        if renamed is None:
            return set()  # fichier réellement neuf : base vide (contrat).
        proc = subprocess.run(
            ["git", "show", f"{ref}:{renamed}"],
            cwd=REPO_ROOT, capture_output=True,
        )
        if proc.returncode != 0:
            raise SystemExit(
                f"cell_order_ci: base blob {ref}:{renamed} (rename target of "
                f"{head_path}) illisible -- refus d'imputer le stock hérité"
            )
    tmp = tempfile.NamedTemporaryFile(suffix=".ipynb", delete=False)
    try:
        tmp.write(proc.stdout)
        tmp.close()
        return _signatures_of_file(Path(tmp.name), severity)
    finally:
        Path(tmp.name).unlink(missing_ok=True)


def high_signatures_from_ref(ref: str, head_path: str) -> set[tuple[str, str]]:
    """HIGH-only convenience wrapper of `signatures_from_ref` (#22209)."""
    return signatures_from_ref(ref, head_path, "HIGH")


def _positive_delta(base: Counter, head: Counter) -> list[tuple[str, str]]:
    """Pairs of head minus base, each repeated by its positive multiplicity.

    Counter subtraction keeps only positive counts, so a pair whose count grew
    from base to head is reported once per added occurrence; a pair that shrank
    or stayed flat is not reported at all.
    """
    delta = head - base
    return sorted(pair for pair, n in delta.items() for _ in range(n))


def regressions(base_path: str | None, head_path: str | None,
                severity: str = "HIGH") -> list[tuple[str, str]]:
    """Findings at `severity` present in head but not in base (sorted).

    Multiplicity-aware (NanoClaw review P2): a pair whose count grew from base
    to head is a regression, repeated by the positive delta -- so a notebook
    that adds a second DANGLING_INTRO to one already inherited is reported.
    """
    return _positive_delta(signature_counts(base_path, severity),
                           signature_counts(head_path, severity))


def regressions_from_ref(ref: str, head_path: str,
                         severity: str = "HIGH") -> list[tuple[str, str]]:
    """`regressions` with the base read from the git blob (see #22209)."""
    return _positive_delta(signature_counts_from_ref(ref, head_path, severity),
                           signature_counts(head_path, severity))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Cell-ordering per-PR regression gate.")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--base", help="base revision of the notebook, or NONE for a new file")
    group.add_argument("--base-ref", dest="base_ref",
                       help="git ref whose blob <ref>:<head path> is the base "
                            "revision (absent from the ref = new file). "
                            "Entree de la voie rapide (#22209).")
    ap.add_argument("--head", required=True, help="head (PR) revision of the notebook")
    ap.add_argument("--severity", choices=["LOW", "MED", "HIGH"], default="HIGH",
                    help="severity the ratchet judges (default HIGH, the blocking leg)")
    ap.add_argument("--advisory", action="store_true",
                    help="signal-only mode: print new findings, exit 0 (never gates)")
    args = ap.parse_args(argv)

    if args.base_ref:
        new = regressions_from_ref(args.base_ref, args.head, args.severity)
    else:
        new = regressions(args.base, args.head, args.severity)
    if not new:
        return 0

    label = "ADVISORY" if args.advisory else "REGRESSION"
    print(f"{label} in {args.head}: {len(new)} new {args.severity} "
          f"cell-ordering finding(s):")
    for category, message in new:
        print(f"  [{category}] {message}")
    return 1 if not args.advisory else 0


if __name__ == "__main__":
    raise SystemExit(main())
