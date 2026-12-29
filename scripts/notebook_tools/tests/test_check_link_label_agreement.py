"""Tests for scripts/notebook_tools/check_link_label_agreement.py -- deck scope.

Why this test file exists
-------------------------
The organ was blind to `slides/` (#15867): its `SCAN_GLOBS` covered notebooks,
series READMEs and `docs/`, so a deck could cite a notebook under a label that
names a *different* notebook and nothing looked. The deck convention makes this
the organ's home ground -- a deck cites `[Basename](../../MyIA.AI.Notebooks/...)`
and a rename that updates the href while leaving the label behind is exactly the
#13645 defect the organ exists for.

Two things are pinned here:

  1. **Coverage** -- decks are scanned, and the label predicate actually fires on
     a deck carrying a lying label.
  2. **The measured non-predicate** -- the existing ID-based comparison needed NO
     loosening for the deck form. It compares a family identifier extracted from
     BOTH sides, so the `.ipynb` extension and the glose outside the brackets
     never enter the comparison. A future "fix" that loosens it to a raw
     `label == basename` equality would break it: measured on `origin/main`
     2026-09-13, that naive form mismatches on 108 of 108 deck links.
  3. **Anti-silent-scan** -- `slides/` present but holding no deck must fail
     loudly rather than report a clean scan from an empty scope.
  4. **The product-name bound (#31857)** -- a model name that looks like a
     notebook id (`MiniMax video-01`) must not be read as a citation, while
     the bare token (`Video-01`) stays one.
"""
from __future__ import annotations

import json
import os
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_link_label_agreement as organ  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[3]

DECK_GLOB = organ.DECK_GLOB


def test_deck_glob_targets_deck_files_only():
    """Deck-only scope: decks, not the `analysis/` / `.marp.md` working trees."""
    assert DECK_GLOB == "slides/**/slides.md"


def test_decks_reach_the_scan_on_the_repo():
    """Acceptance 1 (#15867): decks are part of the scanned set."""
    decks = sorted(REPO_ROOT.glob(DECK_GLOB))
    assert decks, "no deck matched the deck glob"
    assert all(p.name == "slides.md" for p in decks)
    assert len([p for p in decks if not organ.EXCLUDE_PARTS & set(p.parts)]) >= 17


def test_archived_deck_divergence_is_deliberate():
    """The two organs treat `_archive/` differently, and that is on purpose.

    `check_docs_links.py` validates archived READMEs (incident #9814) and so
    keeps `slides/S4-trading-algorithmique/_archive/slides.md` in scope; this
    organ excludes `_archive` for ALL its scopes, notebooks included, and
    widening that is a separate subject. The archived deck carries no `.ipynb`
    link, so the divergence costs nothing today -- pinned so it cannot start
    costing something silently.
    """
    archived = [
        p for p in REPO_ROOT.glob(DECK_GLOB) if organ.EXCLUDE_PARTS & set(p.parts)
    ]
    assert [p.relative_to(REPO_ROOT).as_posix() for p in archived] == [
        "slides/S4-trading-algorithmique/_archive/slides.md"
    ]
    assert organ.LINK_RE.findall(archived[0].read_text(encoding="utf-8")) == []


def test_repo_deck_links_produce_no_false_positive():
    """Acceptance 3 (#15867): the existing deck links yield 0 findings.

    The deck labels are basenames; the organ must accept the form as-is. Since
    #23684 the comparison also reads identifiers of OTHER families, but only
    those of the corpus universe -- a deck may shorthand a notebook (`AA-1`,
    `Argument_Analysis_Agentic-1`), and those are not notebook families.
    """
    families = organ.corpus_families(REPO_ROOT)
    findings = []
    for deck in sorted(REPO_ROOT.glob(DECK_GLOB)):
        if organ.EXCLUDE_PARTS & set(deck.parts):
            continue
        rel = deck.relative_to(REPO_ROOT).as_posix()
        findings += organ.check_text(deck.read_text(encoding="utf-8"), rel, families)
    assert findings == [], f"false positives on the existing decks: {findings}"


RECLASS_FAMILIES = {"gametheory", "dynamics", "ict", "lean", "knots"}


def test_reclass_label_is_detected():
    """#23684 positive control: a label naming ANOTHER family is now read.

    The measured case is `docs/curriculum/recherche.md`: the label is the
    notebook's stale H1 (`GameTheory-6c ...`), the target is its reclassified
    path (`Dynamics-01-...`). Before the widening the predicate searched the
    TARGET's family (`dynamics-NN`) inside the label, found nothing, and the
    disagreement was structurally invisible.
    """
    src = ("| 35 | [GameTheory-6c (C#) : Jeux Repetes et Theoreme Folk]"
           "(../../MyIA.AI.Notebooks/GameTheory/Dynamics/"
           "Dynamics-01-Jeux-Repetes-Folk-Theorem-CSharp.ipynb) | BETA | Oui |")
    findings = organ.check_text(src, "docs/curriculum/recherche.md", RECLASS_FAMILIES)
    assert len(findings) == 1
    assert findings[0]["says"] == "gametheory-6c"
    assert findings[0]["points_to"] == "dynamics-1"


def test_reclass_with_matching_ordinal_is_silent():
    """#23684 negative control, mandatory: same ordinal, other family -> silent.

    Without it the widening reds on every cross-family citation in the repo.
    """
    src = "[Lean-03 (Galois)](../../MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-03-x.ipynb)"
    assert organ.check_text(src, "<test>", RECLASS_FAMILIES) == []


def test_domain_vocabulary_inside_a_glose_is_not_an_identifier():
    """A family id buried in the glose is prose, not a citation (#23684).

    Measured on the corpus 2026-11-06: reading identifiers anywhere in the
    label turned model and library names into findings (`Qwen3.5-0.8B`,
    `LTX-2`, `Lumina-2`, `ERC-20`, `DoWhy-2`) and took the organ from 1 to 88.
    Only the head of a label counts for a foreign family.
    """
    src = "[Parcours avance (Knots-2)](../../MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-17b-Knots-Invariants-Companion.ipynb)"
    assert organ.check_text(src, "<test>", RECLASS_FAMILIES) == []


def test_foreign_family_head_of_label_fires_even_with_letter():
    """`Knots-2` as the head of the label is a citation and must fire."""
    src = "[Knots-2 — Invariants](../../MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-17b-Knots-Invariants-Companion.ipynb)"
    findings = organ.check_text(src, "<test>", RECLASS_FAMILIES)
    assert len(findings) == 1
    assert findings[0]["says"] == "knots-2"
    assert findings[0]["points_to"] == "lean-17b"


def test_lying_label_on_a_deck_is_detected():
    """A rename that updates the href and leaves the label behind must fire."""
    src = (
        "*Notebooks : [GameTheory-02-NormalForm-Python]"
        "(../../MyIA.AI.Notebooks/GameTheory/GameTheory-09-BackwardInduction-Python.ipynb).*\n"
    )
    findings = organ.check_text(src, "slides/05-theorie-des-jeux/slides.md")
    assert len(findings) == 1
    assert findings[0]["says"] == "gametheory-2"
    assert findings[0]["points_to"] == "gametheory-9"


def test_deck_basename_form_is_accepted_without_loosening():
    """The deck form passes on the existing predicate, not on a new one.

    Same family, same number, no letter -- and the `.ipynb` extension plus the
    glose outside the brackets are irrelevant to the comparison.
    """
    for src in (
        "*Notebooks : [GameTheory-02-NormalForm-Python]"
        "(../../MyIA.AI.Notebooks/GameTheory/GameTheory-02-NormalForm-Python.ipynb) (matrices).*\n",
        "[Infer-1b-Premiers-Modeles](../../MyIA.AI.Notebooks/Probas/Infer/"
        "Infer-1b-Premiers-Modeles.ipynb)\n",
    ):
        assert organ.check_text(src, "slides/x/slides.md") == []


def test_naive_basename_equality_would_false_positive():
    """Guard the measurement behind the design note above.

    If the predicate were ever rewritten as `label == target basename`, the deck
    corpus would light up: the label omits the extension.
    """
    label, target = "GameTheory-02-NormalForm-Python", "GameTheory-02-NormalForm-Python.ipynb"
    assert label != target  # the naive form would flag this healthy link
    src = f"*Notebooks : [{label}](../../MyIA.AI.Notebooks/GameTheory/{target}).*\n"
    assert organ.check_text(src, "slides/x/slides.md") == []


def test_empty_deck_scope_fails_loudly(tmp_path, monkeypatch, capsys):
    """Anti-silent-scan: no deck found under an existing `slides/` is an error."""
    (tmp_path / "slides" / "01-vide").mkdir(parents=True)
    monkeypatch.setattr(organ, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(sys, "argv", ["check_link_label_agreement.py"])
    assert organ.main() == 2
    assert "portee vide" in capsys.readouterr().err


def test_absent_deck_dir_is_not_an_error(tmp_path, monkeypatch):
    """A tree without `slides/` scans normally -- the guard is not a fixture tax."""
    monkeypatch.setattr(organ, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(sys, "argv", ["check_link_label_agreement.py"])
    assert organ.main() == 0


def test_self_test_still_passes():
    """The organ's own #13645 control is untouched by the scope widening."""
    assert organ.self_test() == 0


def test_reclass_resolves_sibling_target_against_source_path():
    """#23684: the real Dynamics-03 link carries only its target basename."""
    src = "[GameTheory-06c](Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb)"
    path = (
        "MyIA.AI.Notebooks/GameTheory/Dynamics/"
        "Dynamics-03-Sympathie-vs-Engagement-Python.ipynb"
    )
    findings = organ.check_text(src, path)
    assert len(findings) == 1
    assert findings[0]["says"] == "gametheory-6c"
    assert findings[0]["points_to"] == "dynamics-1"

    assert organ.check_text(
        "[GameTheory-01](Dynamics-01-Jeux-Repetes-Folk-Theorem-Python.ipynb)",
        path,
    ) == []


def test_unreadable_path_is_reported_not_fatal(tmp_path, monkeypatch):
    """WinError 1920 must not abort the sweep.

    Measured 2026-10-26 on Windows: `p.is_file()` raised `OSError` on
    `erc20_lean/.lake/packages/batteries/docs/README.md` and killed the whole
    loop, so the organ returned `rc=1` with no verdict at all -- the same code
    `--fail` uses for a real disagreement.
    """
    (tmp_path / "keep.md").write_text("[A-1](A-1-x.ipynb)", encoding="utf-8")
    (tmp_path / "boom.md").write_text("[A-2](A-2-x.ipynb)", encoding="utf-8")
    real_is_file = Path.is_file

    def fake_is_file(self):
        if self.name == "boom.md":
            raise OSError(1920, "simulated: cannot access the file")
        return real_is_file(self)

    monkeypatch.setattr(Path, "is_file", fake_is_file)
    unreadable = []
    scanned = list(organ.iter_scan_files(tmp_path, ("*.md",), unreadable))
    assert [p.name for p in scanned] == ["keep.md"]
    assert [u["path"] for u in unreadable] == ["boom.md"]
    assert "simulated" in unreadable[0]["error"]


def test_excluded_paths_are_never_stat_ed(tmp_path, monkeypatch):
    """Exclusion is lexical and comes FIRST -- `.lake` is in EXCLUDE_PARTS.

    The founding measurement: the path that crashed the sweep was inside
    `.lake`, which the scan excludes. Because `is_file()` was evaluated before
    the exclusion test, the organ died on a path it was never meant to read.
    """
    lake_docs = tmp_path / ".lake" / "packages" / "batteries" / "docs"
    lake_docs.mkdir(parents=True)
    (lake_docs / "README.md").write_text("x", encoding="utf-8")
    (tmp_path / "keep.md").write_text("x", encoding="utf-8")
    real_is_file = Path.is_file

    def fake_is_file(self):
        if ".lake" in self.parts:
            raise AssertionError("an excluded path was stat-ed")
        return real_is_file(self)

    monkeypatch.setattr(Path, "is_file", fake_is_file)
    unreadable = []
    assert [p.name for p in organ.iter_scan_files(tmp_path, ("**/*.md",), unreadable)] == [
        "keep.md"
    ]
    assert unreadable == []


def test_main_surfaces_unreadable_paths_without_changing_rc(tmp_path, monkeypatch, capsys):
    """An unreadable path is visible in `--json` and on stderr, and keeps rc=0.

    Visibility without a red: rc=1 belongs to `--fail`, and stealing it would
    re-create the ambiguity this fix removes.
    """
    nb_dir = tmp_path / "MyIA.AI.Notebooks" / "Serie"
    nb_dir.mkdir(parents=True)
    (nb_dir / "README.md").write_text("[Serie-1](Serie-1-x.ipynb)", encoding="utf-8")
    real_is_file = Path.is_file

    def fake_is_file(self):
        if self.name == "README.md":
            raise OSError(1920, "simulated: cannot access the file")
        return real_is_file(self)

    monkeypatch.setattr(Path, "is_file", fake_is_file)
    monkeypatch.setattr(organ, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(sys, "argv", ["check_link_label_agreement.py", "--json"])
    assert organ.main() == 0
    captured = capsys.readouterr()
    payload = json.loads(captured.out)
    assert [u["path"] for u in payload["unreadable"]] == ["MyIA.AI.Notebooks/Serie/README.md"]
    assert payload["findings"] == []
    assert "chemin illisible" in captured.err


def test_glob_iterator_error_does_not_kill_the_sweep(tmp_path, monkeypatch):
    """The OSError can come out of the glob iterator itself, not only from `is_file()`.

    Measured 2026-12-19 on Windows, Python 3.11 (#32974): before yielding a
    candidate, `Path.glob` probes it (`exists` -> `os.stat`) and raised `OSError`
    on `GameTheory/game_theory_lean/.lake/packages/batteries/docs/README.md` --
    from inside the `for` of `iter_scan_files`, so the `is_file()` guard was never
    reached and the organ died `rc=1` with no verdict at all.
    """
    lake_docs = tmp_path / ".lake" / "packages" / "batteries" / "docs"
    lake_docs.mkdir(parents=True)
    (lake_docs / "README.md").write_text("x", encoding="utf-8")
    (tmp_path / "keep.md").write_text("x", encoding="utf-8")
    real_glob = Path.glob

    def fake_glob(self, pattern):
        for hit in real_glob(self, pattern):
            if ".lake" in hit.parts:
                raise OSError(1920, "simulated: cannot access the file")
            yield hit

    monkeypatch.setattr(Path, "glob", fake_glob)
    unreadable = []
    scanned = list(organ.iter_scan_files(tmp_path, ("**/*.md",), unreadable))
    assert [p.name for p in scanned] == ["keep.md"]


def test_unreadable_directory_is_reported_and_sweep_continues(tmp_path, monkeypatch):
    """A directory the OS refuses to list is surfaced, and the rest is still read.

    `Path.glob` swallows a failing directory listing without a word: the files
    under it vanish and nothing says so -- a cleaner verdict than the scan
    deserves (#15867). The sweep must report the directory in `unreadable` and
    go on with the others.
    """
    locked = tmp_path / "locked"
    locked.mkdir()
    (locked / "hidden.md").write_text("x", encoding="utf-8")
    (tmp_path / "keep.md").write_text("x", encoding="utf-8")
    real_scandir = os.scandir

    def fake_scandir(path="."):
        if Path(path) == locked:
            raise PermissionError(13, "simulated: permission denied", str(path))
        return real_scandir(path)

    monkeypatch.setattr(os, "scandir", fake_scandir)
    unreadable = []
    scanned = list(organ.iter_scan_files(tmp_path, ("**/*.md",), unreadable))
    assert [p.name for p in scanned] == ["keep.md"]
    assert [u["path"] for u in unreadable] == ["locked"]
    assert "simulated" in unreadable[0]["error"]


def test_surviving_glob_matches_pathlib_glob(tmp_path):
    """The replacement sweep keeps the scope of `Path.glob` on the organ's patterns.

    `**/` designates zero directory or more, the literal prefix is the root of
    the walk, excluded parts are never entered, and directories are not matched.
    The comparison is set equality, path by path: a sweep that quietly scanned
    less would read as a cleaner corpus.

    The zero-directory case of `**/` is DERIVED from each pattern, never spelled
    as a literal: for the README pattern its relative name is also that of a
    tracked file, and the read census of #31204 (volet b) takes a literal equal
    to a tracked path for a read of that file. Nothing tracked is read here --
    every case is written under tmp_path.
    """
    patterns = organ.SCAN_GLOBS + (organ.DECK_GLOB,)
    zero_directory = sorted(
        f"{head.removesuffix('**').rstrip('/')}/{tail.replace('*', 'C-1-x')}"
        for head, _, tail in (pattern.rpartition("/") for pattern in patterns)
    )
    assert not any("*" in rel for rel in zero_directory)

    for rel in (
        "MyIA.AI.Notebooks/Serie/A-1-x.ipynb",
        "MyIA.AI.Notebooks/Serie/notebook-deep/B-2-x.ipynb",
        "MyIA.AI.Notebooks/B-1-x.ipynb",
        "MyIA.AI.Notebooks/Serie/README.md",
        "MyIA.AI.Notebooks/Serie/.lake/packages/batteries/docs/README.md",
        "MyIA.AI.Notebooks/Serie/.lake/packages/X-3-x.ipynb",
        "MyIA.AI.Notebooks/Serie/notes.txt",
        "docs/reference/a.md",
        "docs/b.md",
        "slides/deck1/slides.md",
        "README.md",
        *zero_directory,
    ):
        target = tmp_path / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("x", encoding="utf-8")

    def shown(paths):
        return sorted(p.relative_to(tmp_path).as_posix() for p in paths)

    for pattern in organ.SCAN_GLOBS + (organ.DECK_GLOB,):
        expected = tmp_path.glob(pattern)
        assert shown(organ._glob_surviving(tmp_path, pattern, [])) == shown(
            p for p in expected if not organ.EXCLUDE_PARTS & set(p.parts)
        ), pattern


VIDEO_FAMILIES = {"video"}


def test_model_name_is_not_read_as_a_notebook_id():
    """#31857 positive witness: `MiniMax video-01` is a MODEL, not a citation.

    Measured on the renamed Video corpus (`origin/feature/31805-rename-video-v2`,
    2026-12-13): the series renaming turned the family name into a current word
    (`video`), so the guard read the MiniMax model name `video-01` as the
    ordinal of the `Video` family and reported a disagreement on a link that is
    perfectly coherent -- 2 false positives out of 270 findings, the two the
    issue names.

    Before the bound, both labels below yielded one finding each; they yield
    none now. The witness fails before the fix and passes after it.
    """
    target = "Video-04-5b-Video-Cloud-API-v1-Python.ipynb"
    for label in (
        "04-5b MiniMax video-01 v1 >>",
        "MiniMax video-01 (v1) — Service cloud generation video…",
    ):
        src = f"[{label}]({target})"
        assert organ.check_text(src, "<test>", VIDEO_FAMILIES) == [], label


def test_legacy_chain_label_designates_its_target():
    """#31857 bound (a): the inherited identity in the label head is coherent.

    `Video-04-5b-…` and `04-5b-…` are the SAME notebook before and after the
    series renaming (#16231). A label that opens on the inherited identity
    designates its target; the other identifiers it carries are a gloss.
    """
    src = "[04-5b Video-01](Video-04-5b-Video-Cloud-API-v1-Python.ipynb)"
    assert organ.check_text(src, "<test>", VIDEO_FAMILIES) == []


def test_bare_generic_token_stays_a_citation():
    """#31857 negative control, mandatory: `Video-01` alone is a citation.

    The `Video` family owns a `Video-01` group, so the bare token names real
    notebooks: pointing it elsewhere IS a disagreement and must stay red. The
    product list is anchored on the whole expression (`MiniMax video-01`), not
    on the token, precisely to keep this control alive.
    """
    src = "[Video-01](Video-04-5b-Video-Cloud-API-v1-Python.ipynb)"
    findings = organ.check_text(src, "<test>", VIDEO_FAMILIES)
    assert len(findings) == 1
    assert findings[0]["says"] == "video-1"
    assert findings[0]["points_to"] == "video-4"


def test_legacy_chain_concordance_is_exact():
    """#31857 negative control: the inherited identity must match exactly.

    `04-5b` does not designate `Video-04-2`: the concordance is refused, and
    the label is read as the citation it is.
    """
    src = "[04-5b Video-01](Video-04-2-Workflows-Python.ipynb)"
    findings = organ.check_text(src, "<test>", VIDEO_FAMILIES)
    assert len(findings) == 1
    assert findings[0]["says"] == "video-1"
    assert findings[0]["points_to"] == "video-4"


def test_product_phrase_neither_opens_a_label_nor_yields_an_identifier():
    """The bound is read at the two entry points of the comparison."""
    assert organ.leading_label_id("MiniMax video-01 (v1) — Service cloud") is None
    assert organ.labels_in_text("MiniMax video-01 (v1) — Service cloud") == []


def test_product_name_never_produces_a_finding_in_the_corpus():
    """Invariant on the real corpus: the model name never yields a finding.

    Wherever the corpus mentions `MiniMax video-01`, the guard must not report
    a disagreement citing `video-NN`. On `main` the renamed Video series is not
    merged yet, so the invariant is checked on the sites that carry the model
    name; the string witnesses above pin the rule itself.
    """
    families = organ.corpus_families(REPO_ROOT)
    offenders = []
    for path in sorted(REPO_ROOT.glob("MyIA.AI.Notebooks/**/*.ipynb")):
        if organ.EXCLUDE_PARTS & set(path.parts):
            continue
        raw = path.read_text(encoding="utf-8", errors="ignore")
        if "minimax video-01" not in raw.lower():
            continue
        rel = path.relative_to(REPO_ROOT).as_posix()
        for finding in organ.check_text(raw, rel, families):
            if finding["says"].startswith("video-"):
                offenders.append(finding)
    assert offenders == [], f"le nom de modele ne doit jamais produire un desaccord: {offenders}"


MLC_FAMILIES = {"mlc"}


def test_old_numbering_label_fires_and_product_witnesses_stay_silent():
    """#33251: the widening fires on the old decimal label and leaves the
    #31857 product-name witnesses silent -- both acceptance cases in one test.

    Sur `main` (7d99b871), parmi les libelles de forme
    `<n>.<n><lettre ?>-<Mot>-<Mot>`, seuls les trois `2.3d-Modele-Gaussien`
    du trio MLC-03c visent une cible renommee. Les formes a espace ou a tiret
    long (`2.3b Naive Bayes`, `2.3 — …`) restent hors de portee. La borne
    exclut aussi les versions, dates et titres d'un seul mot.
    """
    # (1) flag: an old decimal label naming a renamed target must fire.
    src = "[2.5b-Calibration-Probabilites →](MLC-05b-Calibration-Probabilites-Python.ipynb)"
    findings = organ.check_text(src, "<test>", MLC_FAMILIES)
    assert len(findings) == 1
    assert findings[0]["says"] == "2.5b"
    assert findings[0]["points_to"] == "mlc-5b"

    # (2) witnesses: the #31857 product names stay silent (unchanged by this).
    target = "Video-04-5b-Video-Cloud-API-v1-Python.ipynb"
    for label in (
        "04-5b MiniMax video-01 v1 >>",
        "MiniMax video-01 (v1) — Service cloud generation video…",
    ):
        assert organ.check_text(f"[{label}]({target})", "<test>", VIDEO_FAMILIES) == [], label


def test_version_and_date_labels_stay_silent():
    """#33251 bound: a three-segment version and a date are not notebook ids."""
    for src in (
        "[1.2.3-Stable](../../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)",
        "[2.5-Stable](../../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)",
        "[2.5-release-notes](../../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)",
        "[2024-01-Donnees](../../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15j-NerveDiscriminant-Python.ipynb)",
    ):
        assert organ.check_text(src, "<test>", {"ict"}) == [], src


def test_fail_flag_reds_on_old_numbering_label(tmp_path, monkeypatch):
    """#33251 acceptance, `--fail` compris: the stale label makes `main` return 1."""
    nb_dir = tmp_path / "MyIA.AI.Notebooks" / "ML" / "Cours"
    nb_dir.mkdir(parents=True)
    (nb_dir / "README.md").write_text(
        "[2.5b-Calibration-Probabilites →](MLC-05b-Calibration-Probabilites-Python.ipynb)",
        encoding="utf-8",
    )
    monkeypatch.setattr(organ, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(sys, "argv", ["check_link_label_agreement.py", "--fail"])
    assert organ.main() == 1


if __name__ == "__main__":
    pytest.main([__file__, "-v"])
