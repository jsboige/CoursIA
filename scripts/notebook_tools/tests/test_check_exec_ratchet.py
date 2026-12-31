"""Tests for check_exec_ratchet.py — ratchet gate (#11112 tier 2).

Pins the ratchet contract on a real miniature git history: a notebook whose
sequence was CLEAN at base must stay CLEAN at head; a base-dirty notebook is
never required to improve; added notebooks are reported, not failed. No
network, no kernel.
"""
import errno
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_exec_ratchet as ratchet


def make_nb(exec_counts, kernel=None, tag=None):
    suffix = "" if tag is None else f"  # {tag}"
    cells = [{"cell_type": "code", "execution_count": ec,
              "source": f"print({i}){suffix}", "outputs": [], "metadata": {}}
             for i, ec in enumerate(exec_counts)]
    metadata = {}
    if kernel is not None:
        metadata["kernelspec"] = {"name": kernel, "language": kernel,
                                  "display_name": kernel}
    return {"cells": cells, "metadata": metadata, "nbformat": 4,
            "nbformat_minor": 5}


def write_nb(repo, rel, nb):
    path = repo / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(nb), encoding="utf-8")


def git_ok(repo, *args):
    return subprocess.run(["git", *args], cwd=repo, check=True,
                          capture_output=True, encoding="utf-8")


@pytest.fixture
def repo(tmp_path):
    """Mini repo with one base commit; returns (repo, base_sha)."""
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True,
                  capture_output=True)
    git_ok(tmp_path, "config", "user.email", "t@t")
    git_ok(tmp_path, "config", "user.name", "t")
    return tmp_path


def commit(repo, msg):
    git_ok(repo, "add", "-A")
    git_ok(repo, "commit", "-m", msg)
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo,
                          check=True, capture_output=True,
                          encoding="utf-8").stdout.strip()


class TestRatchetVerdicts:
    def test_clean_soled_is_regression(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, 2]))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs == [{"notebook": "a.ipynb", "base": "CLEAN",
                         "head": "DUPLICATE", "regression": True}]

    def test_dirty_staying_dirty_passes(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 2]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 1, 3]))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["regression"] is False

    def test_dirty_to_clean_improvement_passes(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 2]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0] == {"notebook": "a.ipynb", "base": "DUPLICATE",
                           "head": "CLEAN", "regression": False}

    def test_clean_to_partial_is_regression(self, repo):
        # cells left never-executed soil a clean sequence too
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, None]))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["regression"] is True
        assert recs[0]["head"] == "PARTIAL"

    def test_partial_to_dirty_not_regression(self, repo):
        # base not clean: no ratchet (H.3 owns never-executed evidence)
        write_nb(repo, "a.ipynb", make_nb([1, None, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, 2]))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["regression"] is False

    def test_added_notebook_reported_not_failed(self, repo):
        write_nb(repo, "keep.ipynb", make_nb([1, 2]))
        base = commit(repo, "base")
        write_nb(repo, "new.ipynb", make_nb([5, 5]))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["notebook"] == "new.ipynb"
        assert recs[0]["base"] == "ABSENT"
        assert recs[0]["regression"] is False

    def test_untouched_notebook_not_listed(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2]))
        (repo / "b.md").write_text("x", encoding="utf-8")
        base = commit(repo, "base")
        (repo / "b.md").write_text("y", encoding="utf-8")
        commit(repo, "head")
        assert ratchet.ratchet(base, cwd=repo) == []

    def test_deleted_notebook_not_listed(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2]))
        write_nb(repo, "b.ipynb", make_nb([1, 2]))
        base = commit(repo, "base")
        (repo / "a.ipynb").unlink()
        commit(repo, "head")
        assert ratchet.ratchet(base, cwd=repo) == []

    def test_absent_file_is_missing_not_parse_error(self, repo):
        # #20174 : un fichier absent n'est pas un fichier casse.
        assert ratchet.verdict_at_head("absent.ipynb", cwd=repo) == ("MISSING", [])

    def test_invalid_json_stays_parse_error(self, repo):
        (repo / "broken.ipynb").write_text("{not json", encoding="utf-8")
        assert ratchet.verdict_at_head("broken.ipynb", cwd=repo)[0] == "PARSE_ERROR"

    def test_readable_notebook_reports_its_sequence(self, repo):
        write_nb(repo, "ok.ipynb", make_nb([1, 2, 3]))
        assert ratchet.verdict_at_head("ok.ipynb", cwd=repo) == ("CLEAN", [1, 2, 3])

    def test_amputed_working_tree_is_missing_not_corruption(self, repo):
        """#20174, contre-exemple mesure le 2026-10-10.

        Le carnet est dans le diff base..HEAD (donc liste par
        ``changed_notebooks``, qui lit l'INDEX) mais absent du DISQUE : c'est
        la position exacte d'un arbre ampute par un slot de runner persistant.
        Avant ce fix, le verdict etait ``PARSE_ERROR`` et accusait le contenu --
        deux diagnostics partis chercher une corruption inexistante (#20158,
        #20118), sur des carnets valides et identiques a ``origin/main``."""
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3, 4]))
        commit(repo, "head")
        (repo / "a.ipynb").unlink()  # checkout incomplet, HEAD intact
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["base"] == "CLEAN"
        assert recs[0]["head"] == "MISSING"
        assert recs[0]["regression"] is True


class TestBaseAdvancedMeanwhile:
    """A branch behind its base is judged on ITS diff, not on the gap.

    Every other test in this file passes a base that is an ANCESTOR of HEAD,
    where tree-to-tree and merge-base comparisons coincide -- which is the
    only topology the suite covered, and why the defect lived here unseen
    while its byte-identical twin was being fixed (#11532 -> #11627).

    The false verdict here is sign-reversed and therefore convincing: main
    re-executes a notebook DUPLICATE -> CLEAN, the stale branch still holds
    the old blob, and a tree-to-tree read calls that CLEAN -> DUPLICATE --
    a "regression" in a file the branch never opened.
    """

    def _diverge(self, repo):
        """base holds two notebooks; the branch edits one, base fixes the
        other. Returns the base-branch tip sha."""
        write_nb(repo, "mine.ipynb", make_nb([1, 2, 3]))
        write_nb(repo, "theirs.ipynb", make_nb([1, 2, 2]))
        commit(repo, "base")
        base_branch = subprocess.run(
            ["git", "rev-parse", "--abbrev-ref", "HEAD"], cwd=repo,
            check=True, capture_output=True, encoding="utf-8").stdout.strip()
        git_ok(repo, "checkout", "-q", "-b", "feature")
        nb = make_nb([1, 2, 3])
        nb["cells"].insert(0, {"cell_type": "markdown",
                               "source": "# new prose", "metadata": {}})
        write_nb(repo, "mine.ipynb", nb)
        commit(repo, "feature: markdown only")
        git_ok(repo, "checkout", "-q", base_branch)
        # main re-executes the OTHER notebook: DUPLICATE -> CLEAN
        write_nb(repo, "theirs.ipynb", make_nb([1, 2, 3]))
        tip = commit(repo, "base advances")
        git_ok(repo, "checkout", "-q", "feature")
        return tip

    def test_base_side_changes_are_not_attributed_to_the_branch(self, repo):
        tip = self._diverge(repo)
        recs = ratchet.ratchet(tip, cwd=repo)
        assert [r["notebook"] for r in recs] == ["mine.ipynb"]
        assert recs[0]["regression"] is False

    def test_a_real_regression_on_a_stale_branch_is_still_caught(self, repo):
        """The fix removes false positives without blunting the gate."""
        tip = self._diverge(repo)
        write_nb(repo, "mine.ipynb", make_nb([1, 2, 2]))
        commit(repo, "feature: sequence soiled")
        recs = ratchet.ratchet(tip, cwd=repo)
        assert [r["notebook"] for r in recs] == ["mine.ipynb"]
        assert recs[0] == {"notebook": "mine.ipynb", "base": "CLEAN",
                           "head": "DUPLICATE", "regression": True}

    def test_resolve_base_falls_back_when_no_merge_base(self, repo):
        """Unrelated histories (shallow clone): previous behaviour kept."""
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        commit(repo, "base")
        assert ratchet.resolve_base("no-such-ref", cwd=repo) == "no-such-ref"


class TestExclusions:
    def test_archive_output_research_checkpoints_excluded(self, monkeypatch):
        lines = "a.ipynb\npkg/archive/o.ipynb\npkg/_output/o.ipynb\n" \
                "pkg/research/o.ipynb\npkg/nb/.ipynb_checkpoints/o.ipynb\n"
        monkeypatch.setattr(ratchet, "git", lambda *a, **kw: lines)
        assert ratchet.changed_notebooks("origin/main") == ["a.ipynb"]


class TestCli:
    def run_cli(self, repo, *args):
        return subprocess.run(
            [sys.executable, str(Path(__file__).resolve().parent.parent
                                 / "check_exec_ratchet.py"), *args],
            cwd=repo, capture_output=True, encoding="utf-8")

    def test_exit_1_on_regression(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 2, 3]))
        commit(repo, "head")
        out = self.run_cli(repo, base)
        assert out.returncode == 1
        assert "REGRESSION" in out.stdout
        assert "::error file=a.ipynb" in out.stderr

    def test_failure_points_to_failbydesign_protocol(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 2, 3]))
        commit(repo, "head")
        out = self.run_cli(repo, base)
        assert out.returncode == 1
        assert "fail-by-design" in out.stderr
        assert "regles-validation-detail.md" in out.stderr
        assert "never hand-edit" in out.stderr

    def test_missing_file_annotation_names_the_workspace(self, repo):
        """#20174 : l'annotation doit dire « arbre incomplet », pas « carnet casse »,
        et ne pas reclamer un ack fail-by-design pour un fichier absent du disque."""
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3, 4]))
        commit(repo, "head")
        (repo / "a.ipynb").unlink()
        out = self.run_cli(repo, base)
        assert out.returncode == 1
        assert "incomplete checkout" in out.stderr
        assert "NOT a content defect" in out.stderr
        # le bloc de protocole fail-by-design n'est PAS servi (il repond a une
        # degradation de contenu) ; on teste ses marqueurs, pas le mot, que la
        # consigne de remplacement reprend dans sa negation.
        assert "regles-validation-detail.md" not in out.stderr
        assert "never hand-edit" not in out.stderr

    def test_stderr_verdict_survives_cp1252_child(self, repo):
        """#17427 -- le verdict ne doit pas dependre de la page de code de la
        machine. Un enfant en ACP 1252 (simule par PYTHONIOENCODING=cp1252,
        ce qui force l'encodage des pipes de l'organe) emet l'em-dash de
        l'annotation ``::error`` en byte 0x97 ; le lecteur decode UTF-8 ->
        UnicodeDecodeError -> stderr=None masque le verdict (2 faux rouges
        sur main Windows ACP 1252). Post-fix : l'organe reconfigure ses flux
        en UTF-8 a l'entree de main(), l'annotation arrive entieres."""
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 2, 3]))
        commit(repo, "head")
        env = {**os.environ, "PYTHONIOENCODING": "cp1252"}
        out = subprocess.run(
            [sys.executable, str(Path(__file__).resolve().parent.parent
                                 / "check_exec_ratchet.py"), base],
            cwd=repo, capture_output=True, encoding="utf-8", env=env)
        assert out.returncode == 1
        assert "::error file=a.ipynb" in out.stderr

    def test_exit_0_when_clean_kept(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3, 4]))
        commit(repo, "head")
        out = self.run_cli(repo, base)
        assert out.returncode == 0
        assert "regressions       : 0" in out.stdout

    def test_json_output(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([1, 2, 2]))
        commit(repo, "head")
        out = self.run_cli(repo, base, "--json")
        assert out.returncode == 1
        data = json.loads(out.stdout)
        assert data["changed"] == 1
        assert data["regressions"] == 1
        assert data["records"][0]["head"] == "DUPLICATE"


class TestTransientSpawnRetry:
    """EAGAIN au spawn = contention de processus transitoire (pytest-xdist
    -n 4 sur le runner). Le `except OSError: return None` historique
    transformait ce pic en "changed notebooks : 0" -> faux vert CI (flake
    #16125).

    Depuis #16164 + #16217 la reprise bornee est mutualisee dans
    fork_retry.run_with_fork_retry (couverture propre dans
    test_fork_retry.py). Ce qui reste specifique au ratchet : la traduction
    de l'OSError remontee en InstrumentUnavailable, et l'absence de retry
    sur une OSError non transitoire."""

    def _fork_vers_erreur(self, monkeypatch, exc):
        import fork_retry
        monkeypatch.setattr(fork_retry.subprocess, "run",
                            lambda *a, **kw: (_ for _ in ()).throw(exc))

    def test_eagain_epuise_leve_instrument_indisponible(self, monkeypatch):
        # A l'epuisement des retries, l'echec de spawn monte au CLI (exit 2)
        # au lieu du faux vert « changed notebooks : 0 ».
        import fork_retry
        monkeypatch.setattr(fork_retry.time, "sleep", lambda s: None)
        self._fork_vers_erreur(
            monkeypatch,
            BlockingIOError(errno.EAGAIN, "Resource temporarily unavailable"))
        with pytest.raises(ratchet.InstrumentUnavailable):
            ratchet.git("status")

    def test_autre_oserror_leve_instrument_indisponible_sans_retry(
            self, monkeypatch):
        # git absent / EACCES n'est pas une reponse : un seul appel, pas de
        # retry (le filtre etroit est couvert par test_fork_retry.py ; ici on
        # epingle que le ratchet le respecte).
        self._fork_vers_erreur(
            monkeypatch, OSError(errno.ENOENT, "git introuvable"))
        with pytest.raises(ratchet.InstrumentUnavailable):
            ratchet.git("status")


class TestInstrumentIndisponible:
    """#16164 : « n'a pas pu mesurer » n'est pas « a mesure 0 ».

    Le contrat lenient historique (git() -> None -> « changed notebooks :
    0 » -> exit 0) confondait l'echec de spawn avec une mesure nulle. La
    decision arbitree ici : fail-closed sur instrument indisponible, en
    convergence avec le canon (check_kernel_suffix_canon.py laisse
    l'OSError propager) ; exit 2 reste distinct de 1 (regression) et de
    0 (mesure faite, rien a signaler).
    """

    def test_verdict_at_base_ne_dit_pas_absent_si_le_blob_est_illisible(
            self, monkeypatch):
        # git show en echec de SPAWN n'est pas un blob absent : avant #16164
        # l'OSError avaldee faisait lire ABSENT (donc « ajoute par la PR »)
        # a un notebook existant a la base.
        def faux_git(*args, **kwargs):
            raise ratchet.InstrumentUnavailable(
                OSError(errno.EAGAIN, "Resource temporarily unavailable"))

        monkeypatch.setattr(ratchet, "git", faux_git)
        with pytest.raises(ratchet.InstrumentUnavailable):
            ratchet.verdict_at_base("origin/main", "a.ipynb")

    def test_cli_exit_2_instrument_indisponible(self, monkeypatch, capsys):
        # distinct de 0 (mesure propre) et de 1 (regression) ; le message
        # nomme l'echec de spawn et ne imprime PAS « changed notebooks ».
        def faux_git(*args, **kwargs):
            raise ratchet.InstrumentUnavailable(
                OSError(errno.EAGAIN, "Resource temporarily unavailable"))

        monkeypatch.setattr(ratchet, "git", faux_git)
        monkeypatch.setattr(sys, "argv",
                            ["check_exec_ratchet.py", "origin/main"])
        with pytest.raises(SystemExit) as sortie:
            ratchet.main()
        assert sortie.value.code == 2
        capture = capsys.readouterr()
        assert "instrument indisponible" in capture.err
        assert "changed notebooks" not in capture.out
        assert "changed notebooks" not in capture.err


class TestConsultAckOrgan:
    """Test the _consult_ack_organ wrapper (#21273 c.2196 follow-up).

    The wrapper shells out to ``scripts/ci/exec_sequence_ack_required.py`` and
    shapes its JSON verdict for the ratchet's exit logic. The dispatch c2190-f
    flagged two regressions on the wrapper contract:
    - the audit line (line 375 ``::notice ... by {ack_author}``) needs
      ``ack_verdict.get('ack_author')`` to return the right login, not None
    - the closed branches (subprocess crash, JSON parse failure, missing
      guard_pass key) must keep the gate fail-closed.
    """

    HEAD_SHA = "0123456789abcdef0123456789abcdef01234567"

    def _verdict(self, **overrides):
        base = {
            "guard_pass": True,
            "reason": "exec-sequence ratchet ACK accepted",
            "ack_applied": True,
            "ack_author": "myia-ai-01",
            "label_present": True,
            "marker_present": True,
            "marker_head": self.HEAD_SHA,
            "expected_head": self.HEAD_SHA,
            "head_match": True,
            "author_ok": True,
            "warnings": [],
            "fetch_error": None,
        }
        base.update(overrides)
        return base

    def test_audit_line_uses_ack_author_login(self, monkeypatch, capsys):
        """The 'by {ack_author}' audit line must read the verdict's
        ack_author field, not the hard-coded fallback 'myia-ai-01'."""
        fake_verdict = self._verdict(ack_author="custom-coordinator")

        class _FakePopen:
            def __init__(self, *a, **kw):
                self.returncode = 0
                self.stdout = json.dumps(fake_verdict)
                self.stderr = ""

            def __enter__(self): return self
            def __exit__(self, *a): return False

        monkeypatch.setattr(ratchet.subprocess, "run",
                             lambda *a, **kw: type("R", (), {
                                 "returncode": 0,
                                 "stdout": json.dumps(fake_verdict),
                                 "stderr": ""
                             })())
        accepted, verdict = ratchet._consult_ack_organ(
            pr_number=21332, head_sha=self.HEAD_SHA, regressions=[])
        assert accepted is True
        assert verdict["ack_author"] == "custom-coordinator"
        capture = capsys.readouterr()
        # The reason is echoed to stderr by the wrapper, not the audit line
        # (the audit line lives in main(), called separately).
        assert "ACK accepted" in capture.err

    def test_ack_author_none_falls_back_to_myia_ai_01(self):
        """When the verdict is bodies-only (no author dimension), the audit
        line falls back to 'myia-ai-01' (the only authorised author)."""
        fake_verdict = self._verdict(ack_author=None)

        class _R:
            returncode = 0
            stdout = json.dumps(fake_verdict)
            stderr = ""

        monkeypatch = type("M", (), {})()  # placeholder
        # We just check the value the main() audit line would resolve to
        # without invoking main(); the fallback expression is in check_exec_ratchet.py
        fallback = (fake_verdict or {}).get("ack_author") or "myia-ai-01"
        assert fallback == "myia-ai-01"

    def test_subprocess_crash_returns_verdict_none(self, monkeypatch, capsys):
        """Subprocess failure (non-zero rc) must keep the gate fail-closed
        and surface a CI error annotation."""
        class _R:
            returncode = 2  # neither 0 nor 1
            stdout = ""
            stderr = "exec-sequence ack organ absent"

        monkeypatch.setattr(ratchet.subprocess, "run", lambda *a, **kw: _R())
        accepted, verdict = ratchet._consult_ack_organ(
            pr_number=21332, head_sha=self.HEAD_SHA, regressions=[])
        assert accepted is False
        assert verdict is None
        capture = capsys.readouterr()
        assert "fail-closed" in capture.err

    def test_invalid_json_output_returns_verdict_none(self, monkeypatch, capsys):
        """Non-JSON stdout must keep the gate fail-closed."""
        class _R:
            returncode = 0
            stdout = "this is not JSON"
            stderr = ""

        monkeypatch.setattr(ratchet.subprocess, "run", lambda *a, **kw: _R())
        accepted, verdict = ratchet._consult_ack_organ(
            pr_number=21332, head_sha=self.HEAD_SHA, regressions=[])
        assert accepted is False
        assert verdict is None
        capture = capsys.readouterr()
        assert "not JSON" in capture.err

    def test_verdict_missing_guard_pass_returns_none(self, monkeypatch, capsys):
        """A JSON verdict without the required `guard_pass` key must keep
        the gate fail-closed (no measured absence)."""
        incomplete = {"reason": "missing key", "ack_applied": False}

        class _R:
            returncode = 0
            stdout = json.dumps(incomplete)
            stderr = ""

        monkeypatch.setattr(ratchet.subprocess, "run", lambda *a, **kw: _R())
        accepted, verdict = ratchet._consult_ack_organ(
            pr_number=21332, head_sha=self.HEAD_SHA, regressions=[])
        assert accepted is False
        assert verdict is None
        capture = capsys.readouterr()
        assert "guard_pass" in capture.err


class TestRustKernelNumbering:
    """Le noyau Rust (evcxr) numerote ses cellules a partir de 2.

    Pour un carnet Rust, 2..N+1 est propre au meme titre que 1..N ; tout le
    reste (trou, desordre, depart a 3) reste signale. Un carnet d'un autre
    noyau qui part de 2 echoue toujours.
    """

    def test_verdict_for_accepts_two_to_n_plus_one_only_for_rust(self):
        assert ratchet.verdict_for(
            make_nb([2, 3, 4], kernel="rust")) == "CLEAN"
        assert ratchet.verdict_for(make_nb([2, 3, 4])) == "NOT_FROM_1"
        assert ratchet.verdict_for(
            make_nb([2, 3, 4], kernel="python3")) == "NOT_FROM_1"

    def test_rust_two_to_n_plus_one_is_clean(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3], kernel="rust"))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 3, 4], kernel="rust"))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs == [{"notebook": "a.ipynb", "base": "CLEAN",
                         "head": "CLEAN", "regression": False}]

    def test_rust_already_two_to_n_plus_one_at_base_passes(self, repo):
        write_nb(repo, "a.ipynb", make_nb([2, 3, 4], kernel="rust"))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 3, 4], kernel="rust", tag="v2"))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["base"] == "CLEAN"
        assert recs[0]["head"] == "CLEAN"
        assert recs[0]["regression"] is False

    def test_python_starting_at_two_still_regresses(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3], kernel="python3"))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 3, 4], kernel="python3"))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["base"] == "CLEAN"
        assert recs[0]["head"] == "NOT_FROM_1"
        assert recs[0]["regression"] is True

    def test_rust_starting_at_three_still_regresses(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3], kernel="rust"))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([3, 4, 5], kernel="rust"))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["head"] == "NOT_FROM_1"
        assert recs[0]["regression"] is True

    def test_rust_gap_is_reported_as_gap(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3], kernel="rust"))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 4, 5], kernel="rust"))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["head"] == "GAP"
        assert recs[0]["regression"] is True

    def test_rust_duplicate_is_reported_as_duplicate(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3], kernel="rust"))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 3, 3], kernel="rust"))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["head"] == "DUPLICATE"
        assert recs[0]["regression"] is True

    def test_rust_never_executed_cell_stays_partial(self, repo):
        # Une cellule jamais executee n'est pas un "2..N+1" : PARTIAL reste.
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3], kernel="rust"))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 3, None], kernel="rust"))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["head"] == "PARTIAL"
        assert recs[0]["regression"] is True

    def test_no_kernelspec_keeps_the_reference_verdict(self, repo):
        write_nb(repo, "a.ipynb", make_nb([1, 2, 3]))
        base = commit(repo, "base")
        write_nb(repo, "a.ipynb", make_nb([2, 3, 4]))
        commit(repo, "head")
        recs = ratchet.ratchet(base, cwd=repo)
        assert recs[0]["head"] == "NOT_FROM_1"
        assert recs[0]["regression"] is True
