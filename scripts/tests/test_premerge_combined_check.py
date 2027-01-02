"""Tests de l'organe premerge_combined_check.

Deux familles : un runner scripte pour chaque verdict (aucun git, aucun
pytest reel), puis un depot git jetable qui reproduit le cas fondateur --
deux changements verts chacun de leur cote, rouges une fois fusionnes.
"""

import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
ORGAN_PATH = HERE.parent / "coordination" / "premerge_combined_check.py"
_spec = importlib.util.spec_from_file_location("premerge_under_test", ORGAN_PATH)
pc = importlib.util.module_from_spec(_spec)
sys.modules["premerge_under_test"] = pc
_spec.loader.exec_module(pc)

BASE = "b" * 40
HEAD = "h" * 40
TREE = "a" * 40
MERGE = "c" * 40


@pytest.fixture(autouse=True)
def _sans_porte_memoire(tmp_path, monkeypatch):
    """Les tests ne lisent jamais la vraie porte memoire de la machine."""
    monkeypatch.setattr(pc, "MEMORY_GATE", tmp_path / "porte-absente.json")


class FakeRunner:
    """Rejoue chaque etape du geste ; ``pytest`` rend ce qu'on lui dit."""

    def __init__(self, *, fetch_rc=0, merge_tree_rc=0, worktree_add_rc=0,
                 pytest_rc=0, pytest_out="", pytest_timeout=False,
                 worktree_remove_rc=0):
        self.fetch_rc = fetch_rc
        self.merge_tree_rc = merge_tree_rc
        self.worktree_add_rc = worktree_add_rc
        self.pytest_rc = pytest_rc
        self.pytest_out = pytest_out
        self.pytest_timeout = pytest_timeout
        self.worktree_remove_rc = worktree_remove_rc
        self.calls: list[list[str]] = []

    def run(self, cmd, cwd=None, env=None, timeout=None):
        self.calls.append(list(cmd))
        if cmd[0] == "git":
            verb = cmd[3]
            if verb == "fetch":
                return pc.RunResult(self.fetch_rc, "", "")
            if verb == "rev-parse":
                ref = cmd[-1].split("^")[0]
                sha = {"base": BASE, "head": HEAD}.get(ref)
                if sha is None:
                    # Une base RESOLUE : le sha est deja connu, il se relit.
                    sha = ref if re.fullmatch(r"[0-9a-f]{40,64}", ref) else ""
                return pc.RunResult(0, (sha + "\n") if sha else "", "")
            if verb == "merge-tree":
                out = TREE + "\n" if self.merge_tree_rc == 0 else TREE + "\nCONFLICT"
                return pc.RunResult(self.merge_tree_rc, out, "")
            if verb == "commit-tree":
                return pc.RunResult(0, MERGE + "\n", "")
            if verb == "worktree" and cmd[4] == "add":
                return pc.RunResult(self.worktree_add_rc, "", "")
            if verb == "worktree" and cmd[4] == "remove":
                return pc.RunResult(self.worktree_remove_rc, "", "")
            if verb == "checkout":
                return pc.RunResult(0, "", "")
        if "pytest" in cmd:
            if self.pytest_timeout:
                return pc.RunResult(124, "", "timeout", timed_out=True)
            return pc.RunResult(self.pytest_rc, self.pytest_out, "")
        raise AssertionError("commande non scriptee : " + " ".join(cmd))

    def verbs(self):
        return [" ".join(c[3:5]) if c[0] == "git" else "pytest" for c in self.calls]


def _worktree_with(tmp_path, *tests):
    wt = tmp_path / "wt"
    for rel in tests:
        path = wt / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("", encoding="utf-8")
    return wt


def _check(runner, tmp_path, tests=("t/test_a.py",), pr=None, present=None):
    wt = _worktree_with(tmp_path, *(tests if present is None else present))
    return pc.check(runner, tmp_path, base="base", head="head", worktree=wt,
                    tests=tuple(tests), workers=0, timeout_s=5, pr=pr)


def test_green_when_tests_pass_and_worktree_is_removed(tmp_path):
    runner = FakeRunner()
    v = _check(runner, tmp_path)
    assert v.verdict == "GREEN" and v.exit_code == 0
    assert v.merge_commit == MERGE and v.tests == ["t/test_a.py"]
    assert runner.verbs()[-1] == "worktree remove"
    assert not any("--force" in c for c in runner.calls)


def test_red_names_the_failing_tests(tmp_path):
    out = "FAILED t/test_a.py::test_unique - AssertionError\nERROR t/test_a.py::test_x\n"
    v = _check(FakeRunner(pytest_rc=1, pytest_out=out), tmp_path)
    assert v.verdict == "RED" and v.exit_code == 1
    assert v.failed == ["t/test_a.py::test_unique", "t/test_a.py::test_x"]


def test_textual_conflict_stops_before_any_worktree(tmp_path):
    runner = FakeRunner(merge_tree_rc=1)
    v = _check(runner, tmp_path)
    assert v.verdict == "CONFLICT" and v.exit_code == 1
    assert "worktree add" not in runner.verbs()


def test_fetch_failure_is_unreadable_not_green(tmp_path):
    runner = FakeRunner(fetch_rc=128)
    v = _check(runner, tmp_path, pr=123)
    assert v.verdict == "UNREADABLE" and v.reason == "fetch" and v.exit_code == 2
    assert runner.calls[0][3:] == ["fetch", "--quiet", "origin", "main", "pull/123/head"]


def test_timeout_is_unreadable_and_still_removes_the_worktree(tmp_path):
    runner = FakeRunner(pytest_timeout=True)
    v = _check(runner, tmp_path)
    assert v.verdict == "UNREADABLE" and v.reason == "timeout"
    assert runner.verbs()[-1] == "worktree remove"


def test_pytest_out_of_contract_is_unreadable(tmp_path):
    v = _check(FakeRunner(pytest_rc=4), tmp_path)
    assert v.verdict == "UNREADABLE" and v.reason == "pytest-rc-4"


def test_no_test_present_in_the_tree_is_unreadable(tmp_path):
    runner = FakeRunner()
    v = _check(runner, tmp_path, present=())
    assert v.verdict == "UNREADABLE" and v.reason == "no-tests-present"
    assert "pytest" not in runner.verbs()


def test_only_present_tests_are_run(tmp_path):
    runner = FakeRunner()
    v = _check(runner, tmp_path, tests=("t/test_a.py", "t/test_gone.py"),
               present=("t/test_a.py",))
    assert v.tests == ["t/test_a.py"]
    pytest_call = next(c for c in runner.calls if "pytest" in c)
    assert "t/test_gone.py" not in pytest_call


def test_worktree_git_refuses_to_remove_is_reported_not_forced(tmp_path):
    runner = FakeRunner(worktree_remove_rc=1)
    v = _check(runner, tmp_path)
    assert v.verdict == "GREEN" and v.worktree_left is not None
    assert not any("--force" in c for c in runner.calls)


def test_parse_failed_dedupes_and_keeps_order():
    out = "FAILED a::x - boom\nFAILED a::x - boom\n  FAILED b::y\nfoo FAILED c::z\n"
    assert pc.parse_failed(out) == ["a::x", "b::y"]


def test_le_detail_du_rouge_porte_la_raon():
    """La section FAILURES de pytest : l'assertion, pas seulement l'id.

    Le journal portait `FAILED <id>` : on en conclut qu'un test a rougi, pas
    pourquoi. Un delai depasse et une valeur qui change se distinguent par
    l'assertion.
    """
    out = (
        "=== FAILURES ===\n"
        "____ test_original_intact_under_all_faults ____\n"
        "E   assert proc.returncode == 0\n"
        "=== short test summary info ===\n"
        "FAILED t/test_g.py::test_original_intact - AssertionError\n"
    )
    detail = pc.failure_detail(out)
    assert "assert proc.returncode == 0" in detail
    assert "test_original_intact" in detail


def test_le_detail_du_rouge_replie_sur_le_resume_si_pas_de_section():
    out = "FAILED t/test_g.py::test_x - AssertionError: boom\n"
    assert "test_x" in pc.failure_detail(out)


def test_le_detail_du_rouge_est_vide_sans_echec():
    assert pc.failure_detail("88 passed in 12 s\n") == ""


def test_le_detail_du_rouge_est_tronque():
    out = "=== FAILURES ===\n" + ("E   ligne\n" * 5000)
    detail = pc.failure_detail(out, limit=500)
    assert len(detail) < 700 and "tronque" in detail


def test_integrity_list_points_at_existing_files():
    root = HERE.parents[1]
    missing = [t for t in pc.INTEGRITY_TESTS
               if not (root / pc._fichier_de(t)).is_file()]
    assert missing == []


# --- passe : un worktree, une base (22/11) -----------------------------------


def test_la_base_reste_courante_a_chaque_candidat(tmp_path):
    """Le `main` est re-fetché pour CHAQUE candidat.

    L'idee d'un `main` resolu UNE fois par passe a ete ecartee par la
    mesure : le `main` n'ajoute que ~0,4 s au fetch (18,2/18,8/20,7 s avec,
    17,8/19,6/24,1 s pour la seule tete) -- le cout est l'aller-retour reseau,
    pas la ref. Une base resolue une fois par passe serait PERIMEE, et
    l'organe existe precisement pour attraper le conflit entre deux PRs
    fusionnees contre le meme `main@T` (fenetre residuelle de #24828).
    """
    runner = FakeRunner()
    wt = _worktree_with(tmp_path, "t/test_a.py")
    v = pc.check(runner, tmp_path, base="c" * 40, head="head", worktree=wt,
                 tests=("t/test_a.py",), workers=0, timeout_s=5, pr=123)
    assert v.verdict == "GREEN"
    fetch = next(c for c in runner.calls if c[3] == "fetch")
    assert fetch[3:] == ["fetch", "--quiet", "origin", "main", "pull/123/head"]


def test_un_worktree_de_passe_existant_est_reutilise(tmp_path):
    """Le worktree de la passe existe : un `checkout --detach`, pas d'add.

    Et surtout PAS de `worktree remove` : le dossier appartient a la passe.
    """
    wt = tmp_path / "wt"
    (wt / "t").mkdir(parents=True)
    (wt / ".git").write_text("gitdir: ...\n", encoding="utf-8")
    (wt / "t" / "test_a.py").write_text("", encoding="utf-8")
    runner = FakeRunner()
    v = pc.check(runner, tmp_path, base="base", head="head", worktree=wt,
                 tests=("t/test_a.py",), workers=0, timeout_s=5, pr=1,
                 reuse_worktree=True)
    assert v.verdict == "GREEN"
    verbs = runner.verbs()
    assert "worktree add" not in verbs
    assert "worktree remove" not in verbs
    checkout = next(c for c in runner.calls if "checkout" in c)
    assert "--detach" in checkout and MERGE in checkout


def test_le_worktree_de_passe_absent_est_pose_et_garde(tmp_path):
    """Le worktree de la passe n'existe pas encore : il est POSE, et garde.

    Le retirer ici le ferait disparaitre avant le candidat suivant : la
    passe ne paie qu'un worktree, pas un par candidat.
    """
    wt = tmp_path / "wt-passe"
    (wt / "t").mkdir(parents=True)
    (wt / "t" / "test_a.py").write_text("", encoding="utf-8")
    runner = FakeRunner()
    v = pc.check(runner, tmp_path, base="base", head="head", worktree=wt,
                 tests=("t/test_a.py",), workers=0, timeout_s=5, pr=1,
                 reuse_worktree=True)
    assert v.verdict == "GREEN"
    verbs = runner.verbs()
    assert "worktree add" in verbs
    assert "worktree remove" not in verbs


def test_le_mode_cleanup_retire_le_worktree_de_passe(tmp_path, monkeypatch):
    """`--cleanup` retire le worktree de la passe, sans jamais `--force`."""
    wt = tmp_path / "wt-passe"
    wt.mkdir(parents=True)
    (wt / ".git").write_text("gitdir: ...\n", encoding="utf-8")
    runner = FakeRunner()
    monkeypatch.setattr(pc, "Runner", lambda: runner)
    rc = pc.main(["--cleanup", "--worktree", str(wt),
                  "--repo", str(tmp_path)])
    assert rc == 0
    assert runner.verbs() == ["worktree remove"]
    assert not any("--force" in c for c in runner.calls)


def test_le_mode_cleanup_sur_un_worktree_absent_ne_echoue_pas(tmp_path,
                                                               monkeypatch):
    """Rien a retirer n'est pas un echec : la passe n'a rien pose."""
    runner = FakeRunner()
    monkeypatch.setattr(pc, "Runner", lambda: runner)
    rc = pc.main(["--cleanup", "--worktree", str(tmp_path / "rien"),
                  "--repo", str(tmp_path)])
    assert rc == 0
    assert runner.calls == []


def test_un_worktree_relatif_est_resolu_contre_le_depot(tmp_path, monkeypatch):
    """Un chemin relatif se resout contre la RACINE DU DEPOT.

    La passe donne un chemin relatif au depot ; l'organe doit aboutir au
    meme dossier, quel que soit le repertoire courant du processus.
    """
    wt = tmp_path / "wt-passe"
    wt.mkdir(parents=True)
    (wt / ".git").write_text("gitdir: ...\n", encoding="utf-8")
    runner = FakeRunner()
    monkeypatch.setattr(pc, "Runner", lambda: runner)
    rc = pc.main(["--cleanup", "--worktree", "wt-passe",
                  "--repo", str(tmp_path)])
    assert rc == 0
    rm = next(c for c in runner.calls if "worktree" in c)
    assert str(wt) in rm


def test_un_noeud_pytest_designe_le_test_d_un_fichier():
    """`chemin::test` -> le FICHIER a trouver dans l'arbre fusionne."""
    assert pc._fichier_de("a/b.py") == "a/b.py"
    assert pc._fichier_de("a/b.py::test_x") == "a/b.py"
    assert pc._fichier_de("a/b.py::test_x::autre") == "a/b.py"


def test_un_noeud_pytest_est_joue_comme_noeud(tmp_path):
    """L'entree `chemin::test` est passee telle quelle a pytest."""
    wt = tmp_path / "wt"
    (wt / "t").mkdir(parents=True)
    (wt / "t" / "test_a.py").write_text("", encoding="utf-8")
    runner = FakeRunner()
    v = pc.check(runner, tmp_path, base="base", head="head", worktree=wt,
                 tests=("t/test_a.py::test_unique",), workers=0, timeout_s=5,
                 pr=None)
    assert v.verdict == "GREEN"
    pytest_call = next(c for c in runner.calls if "pytest" in c)
    assert "t/test_a.py::test_unique" in pytest_call


# --- depot jetable : le conflit semantique du 04/11 en miniature ---------------


def _git_supports_write_tree() -> bool:
    out = subprocess.run(["git", "--version"], capture_output=True, text=True,
                         encoding="utf-8", errors="replace", check=False).stdout
    m = re.search(r"(\d+)\.(\d+)", out)
    return bool(m) and (int(m.group(1)), int(m.group(2))) >= (2, 38)


def _git(repo, *args):
    return subprocess.run(
        ["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t",
         "-c", "commit.gpgsign=false", *args],
        check=True, capture_output=True, text=True, encoding="utf-8",
        errors="replace",
    ).stdout.strip()


TEST_SRC = (
    "from pathlib import Path\n\n"
    "def test_registry_indexes_are_unique():\n"
    "    root = Path(__file__).resolve().parents[1]\n"
    "    vals = [p.read_text().strip() for p in sorted((root / 'reg').glob('*.txt'))]\n"
    "    assert len(vals) == len(set(vals)), vals\n"
)


@pytest.mark.skipif(not _git_supports_write_tree(),
                    reason="git merge-tree --write-tree exige git >= 2.38")
def test_semantic_conflict_is_red_only_on_the_merged_tree(tmp_path):
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    (repo / "reg").mkdir()
    (repo / "reg" / "a.txt").write_text("idx=1\n", encoding="utf-8")
    (repo / "tests_int").mkdir()
    (repo / "tests_int" / "test_reg.py").write_text(TEST_SRC, encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "base")
    base = _git(repo, "rev-parse", "HEAD")
    # main recoit une entree idx=2 ...
    (repo / "reg" / "b.txt").write_text("idx=2\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "main adds idx=2")
    main_tip = _git(repo, "rev-parse", "HEAD")
    # ... et la PR, partie de la base, ajoute AUSSI idx=2 dans un autre fichier.
    _git(repo, "checkout", "-q", "-b", "pr", base)
    (repo / "reg" / "c.txt").write_text("idx=2\n", encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "pr adds idx=2")
    pr_tip = _git(repo, "rev-parse", "HEAD")

    tests = ("tests_int/test_reg.py",)
    runner = pc.Runner()
    alone = pc.check(runner, repo, base=base, head=pr_tip,
                     worktree=tmp_path / "wt1", tests=tests, workers=0,
                     timeout_s=120)
    assert alone.verdict == "GREEN", alone
    merged = pc.check(runner, repo, base=main_tip, head=pr_tip,
                      worktree=tmp_path / "wt2", tests=tests, workers=0,
                      timeout_s=120)
    assert merged.verdict == "RED", merged
    assert merged.failed == ["tests_int/test_reg.py::test_registry_indexes_are_unique"]
    # Aucune ref creee ni deplacee, aucun worktree laisse.
    assert _git(repo, "rev-parse", "main") == main_tip
    assert _git(repo, "rev-parse", "pr") == pr_tip
    assert merged.worktree_left is None and alone.worktree_left is None
    assert "wt2" not in _git(repo, "worktree", "list")


# --- #22938 : le cout par PR doit etre DECOMPOSE, pas un total ---------------
#
# Le debit de `merge_ready` est le goulot mesure du depot : une passe
# n'evalue que quelques PRs parce que chaque evaluation coute plusieurs
# minutes. Tant que l'organe ne rend qu'un total, on ne sait pas quel poste
# domine -- et toute reduction de cout est alors une SUPPOSITION.


def test_le_verdict_porte_la_duree_de_chaque_etape(tmp_path):
    v = _check(FakeRunner(), tmp_path)
    assert set(v.steps_s) >= {"merge_tree", "commit_tree", "worktree", "pytest"}
    assert all(isinstance(d, float) and d >= 0 for d in v.steps_s.values())


def test_le_fetch_est_horodate_quand_un_numero_de_pr_est_donne(tmp_path):
    v = _check(FakeRunner(), tmp_path, pr=42)
    assert "fetch" in v.steps_s


def test_le_verdict_porte_le_nombre_de_workers_reellement_demande(tmp_path):
    wt = _worktree_with(tmp_path, "t/test_a.py")
    v = pc.check(FakeRunner(), tmp_path, base="base", head="head", worktree=wt,
                 tests=("t/test_a.py",), workers=8, timeout_s=5)
    assert v.workers == 8


def test_le_nombre_de_workers_par_defaut_est_borne_par_la_machine(monkeypatch):
    # 32 coeurs (le poste qui porte `merge_ready`) -> 8 workers ;
    # un poste plus petit ne descend JAMAIS sous le 4 d'aujourd'hui.
    monkeypatch.setattr(pc.os, "cpu_count", lambda: 32)
    assert pc._default_workers() == 8
    monkeypatch.setattr(pc.os, "cpu_count", lambda: 8)
    assert pc._default_workers() == 4
    monkeypatch.setattr(pc.os, "cpu_count", lambda: 4)
    assert pc._default_workers() == 4
    monkeypatch.setattr(pc.os, "cpu_count", lambda: None)
    assert pc._default_workers() == 4


# ---------------------------------------------------------------------------
# Porte memoire de la machine (22/12/2026) : une passe a lance huit processus
# pytest pendant un lot local, et la memoire libre est descendue a 13,25 Go.


def _porte(tmp_path, monkeypatch, **champs):
    chemin = tmp_path / "porte.json"
    etat = {"level": "ORANGE", "availableGB": 25.0, "staleAfterMinutes": 15}
    chemin.write_text(json.dumps({**etat, **champs}), encoding="utf-8")
    # mtime reel contre horloge gelee : sans recalage, l'age de la porte
    # depasserait staleAfterMinutes et elle serait jugee perimee (#36374).
    os.utime(chemin, (pc.time.time(), pc.time.time()))
    monkeypatch.setattr(pc, "MEMORY_GATE", chemin)
    return chemin


def test_sous_le_plancher_memoire_rien_n_est_lance(tmp_path, monkeypatch):
    _porte(tmp_path, monkeypatch, availableGB=15.4)
    runner = FakeRunner()
    v = _check(runner, tmp_path, pr=42)
    assert v.verdict == "UNREADABLE" and v.exit_code == 2
    assert v.reason == "memoire-15.4Go-sous-19"
    assert runner.calls == []


def test_au_dessus_du_plancher_la_porte_orange_borne_les_workers(
        tmp_path, monkeypatch):
    _porte(tmp_path, monkeypatch, availableGB=19.0)
    wt = _worktree_with(tmp_path, "t/test_a.py")
    v = pc.check(FakeRunner(), tmp_path, base="base", head="head", worktree=wt,
                 tests=("t/test_a.py",), workers=8, timeout_s=5)
    assert v.verdict == "GREEN" and v.workers == pc.WORKERS_SOUS_TENSION


def test_la_porte_verte_ne_borne_rien(tmp_path, monkeypatch):
    _porte(tmp_path, monkeypatch, level="VERT", availableGB=60.0)
    assert pc.memory_bound() == (None, None)


def test_une_porte_perimee_ou_illisible_laisse_jouer_au_plafond_bas(
        tmp_path, monkeypatch):
    chemin = _porte(tmp_path, monkeypatch, availableGB=5.0)
    age = chemin.stat().st_mtime + 16 * 60
    assert pc.memory_bound(now=age) == (None, pc.WORKERS_SOUS_TENSION)
    chemin.write_text("{", encoding="utf-8")
    assert pc.memory_bound() == (None, pc.WORKERS_SOUS_TENSION)


def test_un_mode_sequentiel_reste_sequentiel(tmp_path, monkeypatch):
    _porte(tmp_path, monkeypatch)
    assert _check(FakeRunner(), tmp_path).workers == 0
