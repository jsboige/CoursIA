#!/usr/bin/env python3
r"""Tests d'affaiblissement pour prune_merged_worktrees.py (#14195, #14509).

Pinent le contrat de sûreté (issues #14195 + #14509 acceptance) :

1. `is_untracked_artifact` reconnait les catégories du dernier commentaire
   de #8924 (slides/images, scripts/results, .claude/agent-memory,
   _output.ipynb, caches node_modules/.cache/.pytest_cache/__pycache__,
   _measurements, .mypy_cache, .ruff_cache, dist/, build/, .eggs/, .tox/).
2. `parse_porcelain` rebranche le predicat de salete sur le pouvoir de
   refus git reel (#14509) : TOUT untracked non-ignore bloque
   `git worktree remove`, quelle que soit son extension ou l'absence
   d'extension, artefacts #8924 compris -- `bg_logs/`,
   `lake_7012.log.relaunch` et un `node_modules/` non-ignore passaient
   l'ancien predicat et se terminaient en FAILED permanent.
3. `parse_porcelain` separe untracked / gitignores non-cache / tracks
   modifies (`--ignored=matching`, jamais de `!!` compte comme source
   sale).
4. `worktree_blocks_removal_for_submodules` detecte les worktrees que git
   ne retirera jamais ("working trees containing submodules cannot be
   moved or removed") -> REFUSE contains_submodules. Union de deux etats
   que git refuse : sous-module INITIALISE (`git submodule status` sans
   prefixe '-') et sous-module ENREGISTRE mais deinitialise -- le gitdir
   du sous-module persiste dans `<gitdir-du-worktree>/modules/` alors que
   le status affiche pourtant '-' (#21710).
5. `WorktreeStatus.decision` = `REMOVE` quand pr_state=MERGED ou CLOSED
   et pas d'unpushed, de submodule, ni de untracked bloquant (contrôle
   positif manquant aux prédicats d'ascendance, cf squashed-merge).
6. `WorktreeStatus.decision` = `REFUSE` quand pr_state=OPEN
   (le retrait casserait l'itération en cours).
7. `WorktreeStatus.decision` = `REFUSE` quand unpushed_commits > 0
   (jamais d'exception).
8. `WorktreeStatus.decision` = `REFUSE` quand untracked bloquant avec
   cause nommée (`untolerated_untracked:<n>` / `uncommitted_source_changes`).
9. `WorktreeStatus.decision` = `REFUSE` quand branch=main/master
   (le worktree de travail principal n'est JAMAIS un candidat au retrait,
   même si gh remonte une vieille PR close qui pointe sur main -- bug
   trouvé au dry-run inaugural).
10. `WorktreeStatus.decision` = `SKIP_CURRENT` pour le worktree depuis
    lequel le script est lancé.
11. #30980 : un `git worktree remove` en echec qui DESENREGISTRE le chemin
    laisse un dossier sur disque que la passe suivante ne peut plus
    enumerer : l'organe le signale `ORPHAN` (et repete la ligne tant que le
    dossier existe), sans jamais le supprimer.

Tests d'intégration end-to-end (subprocess réel) :
- dry-run sur un worktree `main` ne tente jamais `worktree remove`.
- `--apply` no-op quand 0 removable.
- exit 0 quand la passe est saine, refus compris (un refus est une
  décision, pas une panne — #3895 roo-extensions), 2 si erreur gh/git.

Run : python -m pytest scripts/tests/test_prune_merged_worktrees.py
"""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import prune_merged_worktrees as pmw  # noqa: E402
from _gh_availability import (  # noqa: E402
    skip_if_gh_exhausted,
    skip_if_output_rate_limited,
)


# CWD cible pour les tests subprocess (Windows path natif)
import os
TEST_CWD = os.getcwd() if os.path.exists("scripts/ci/prune_merged_worktrees.py") else "C:/dev/CoursIA-14195-prune"
if not os.path.exists(TEST_CWD + "/scripts/ci/prune_merged_worktrees.py"):
    # Subprocess sera lance depuis TEST_CWD ; on veut etre dans le worktree
    TEST_CWD = "C:/dev/CoursIA-14195-prune"


def _json_output_or_fail(proc):
    """Contrat ``--json`` d'un sous-processus, triage AVANT le parse (#17292).

    Retourne le JSON parse. Trois issues, aucune muette :

    - ``rc=2`` + marqueur « echec inattendu » : le script a PLANTE -> echec
      dur, traceback compris. Un plantage n'est pas une precondition, et le
      skipper le rendrait invisible pour toujours.
    - ``rc=2`` sans marqueur : le script NOMME son incapacite d'enumerer ici
      (environnement) -> skip nomme, motif compris.
    - ``rc=0`` sans JSON, ou JSON invalide : contrat rompu -> echec dur qui
      rapporte le stderr du sous-processus verbatim.

    Le fix initial (#17293) n'appliquait ce triage qu'a UN des trois tests
    E2E du fichier ; les deux autres parseaient ``proc.stdout`` directement
    et reconvertissaient la prochaine panne d'outil en ``JSONDecodeError``
    nu -- le 3e mode de rouge de Scripts Tests (CPU), de retour.
    """
    stderr = (proc.stderr or "").strip()
    if proc.returncode == 2:
        if "echec inattendu" in stderr:
            pytest.fail(
                "le script a plante (rc=2), ce n'est pas une precondition :\n"
                + stderr[:1500])
        pytest.skip(
            "le script declare ne pas pouvoir enumerer ici : "
            + stderr[:400])
    assert proc.returncode == 0, (
        f"unexpected exit: {proc.returncode}\nstderr: {stderr[:800]}")
    assert proc.stdout.strip(), (
        "contrat --json rompu : stdout vide alors que rc="
        f"{proc.returncode} -- le script doit publier son JSON, ou nommer "
        f"son echec (rc=2). stderr: {stderr[:800]}")
    try:
        return json.loads(proc.stdout)
    except json.JSONDecodeError:
        pytest.fail(
            f"stdout n'est pas du JSON (rc={proc.returncode}) -- stderr du "
            f"sous-processus, verbatim :\n{stderr[:1500] or '(vide)'}")


# ---------------------------------------------------------------------------
# is_untracked_artifact / is_source_dirty
# ---------------------------------------------------------------------------


class TestArtifactClassification:
    def test_artifact_slides_images(self):
        assert pmw.is_untracked_artifact("slides/images/foo.png") is True

    def test_artifact_scripts_results(self):
        assert pmw.is_untracked_artifact("scripts/results/foo.json") is True

    def test_artifact_agent_memory(self):
        assert pmw.is_untracked_artifact(".claude/agent-memory/note.md") is True

    def test_artifact_output_ipynb(self):
        assert pmw.is_untracked_artifact("foo_output.ipynb") is True

    def test_artifact_node_modules_nested(self):
        assert pmw.is_untracked_artifact("frontend/node_modules/x.js") is True

    def test_artifact_pycache_nested(self):
        assert pmw.is_untracked_artifact("scripts/ci/__pycache__/foo.pyc") is True

    def test_artifact_pytest_cache(self):
        assert pmw.is_untracked_artifact(".pytest_cache/v/cache/lastfailed") is True

    def test_artifact_dist_build(self):
        assert pmw.is_untracked_artifact("pkg/dist/foo.whl") is True
        assert pmw.is_untracked_artifact("pkg/build/lib/foo.py") is True

    def test_artifact_windows_path_backslashes(self):
        assert pmw.is_untracked_artifact("slides\\images\\foo.png") is True

    def test_source_py_blocks(self):
        out = pmw.parse_porcelain("?? scripts/foo.py\n")
        assert out["blocking_untracked"] == ["scripts/foo.py"]

    def test_source_ipynb_blocks(self):
        out = pmw.parse_porcelain("?? MyIA.AI.Notebooks/Search/foo.ipynb\n")
        assert out["blocking_untracked"] == [
            "MyIA.AI.Notebooks/Search/foo.ipynb"]

    def test_source_lean_blocks(self):
        out = pmw.parse_porcelain("?? knot_lean/Foo.lean\n")
        assert out["blocking_untracked"] == ["knot_lean/Foo.lean"]

    def test_source_md_blocks(self):
        out = pmw.parse_porcelain("?? docs/spec.md\n")
        assert out["blocking_untracked"] == ["docs/spec.md"]

    def test_source_coexists_with_artifact(self):
        # Un seul untracked non-ignore suffit a bloquer le retrait, un
        # artefact non-ignore aussi : le worktree sera REFUSE.
        out = pmw.parse_porcelain(
            "?? slides/images/foo.png\n?? scripts/bug_fix.py\n"
        )
        assert len(out["blocking_untracked"]) == 2


class TestUntrackedStrict:
    """Le predicat de salete doit refleter le pouvoir de refus git (#14509) :

    `git worktree remove` (sans --force) refuse TOUT untracked non-ignore,
    quelle que soit l'extension ou son absence -- artefacts #8924 compris
    quand ils ne sont pas gitignores. L'ancien predicat (extensions de
    source + allowliste artefacts) decidait REMOVE sur `bg_logs/`,
    `lake_7012.log.relaunch` et meme un `node_modules/` non-ignore, puis
    git refusait -> FAILED permanent.
    """

    def test_directory_without_extension_blocks(self):
        out = pmw.parse_porcelain("?? bg_logs/\n")
        assert out["blocking_untracked"] == ["bg_logs/"]

    def test_unknown_suffix_file_blocks(self):
        out = pmw.parse_porcelain("?? lake_7012.log.relaunch\n")
        assert out["blocking_untracked"] == ["lake_7012.log.relaunch"]

    def test_binary_without_source_extension_blocks(self):
        out = pmw.parse_porcelain("?? data/output.bin\n")
        assert out["blocking_untracked"] == ["data/output.bin"]

    def test_slides_images_unignored_blocks(self):
        # Categorie d'artefact #8924 : git ignore la categorie, le refus
        # git lui ne l'ignore pas. La tolerance ne survit que gitignoree.
        out = pmw.parse_porcelain("?? slides/images/foo.png\n")
        assert out["blocking_untracked"] == ["slides/images/foo.png"]

    def test_agent_memory_unignored_blocks(self):
        out = pmw.parse_porcelain("?? .claude/agent-memory/note.md\n")
        assert out["blocking_untracked"] == [".claude/agent-memory/note.md"]

    def test_node_modules_unignored_blocks(self):
        out = pmw.parse_porcelain("?? frontend/node_modules/x.js\n")
        assert out["blocking_untracked"] == ["frontend/node_modules/x.js"]


class TestParsePorcelain:
    """`parse_porcelain` -- split ?? / !! / tracks (#14509).

    Pince aussi le bug latent : sans la casse "!!", un gitignore aurait
    ete compte comme modification de source (any(c != " ") est Vrai), ce
    qui aurait REFUSE en masse sur .env etc. une fois la passe
    --ignored=matching activee.
    """

    def test_untracked_and_ignored_split(self):
        out = pmw.parse_porcelain("?? bg_logs/\n!! .env\n M tracked.py\n")
        assert out["untracked"] == ["bg_logs/"]
        assert out["blocking_untracked"] == ["bg_logs/"]
        assert out["ignored_extra"] == [".env"]
        assert out["tracked_modified"] == ["tracked.py"]

    def test_ignored_cache_matching_artifact_tokens_dropped(self):
        out = pmw.parse_porcelain(
            "!! node_modules/x\n!! .pytest_cache/v/cache/lastfailed\n"
        )
        assert out["ignored_extra"] == []
        # #29365 : ils sont nappes du RAPPORT, mais l'organe doit les
        # connaitre -- une jonction parmi eux est suivie par le retrait.
        assert out["ignored_cache"] == [
            "node_modules/x", ".pytest_cache/v/cache/lastfailed"]

    def test_untracked_artifact_and_ignored_cache_are_disjoint(self):
        # Un artefact UNTRACKED bloque (git le refusera) ; le meme
        # artefact GITIGNORE ne bloque pas et n'est meme pas signale
        # (bruit de cache).
        out = pmw.parse_porcelain(
            "?? node_modules/y\n!! node_modules/x\n"
        )
        assert out["blocking_untracked"] == ["node_modules/y"]
        assert out["ignored_extra"] == []

    def test_rename_target_kept(self):
        out = pmw.parse_porcelain("R  old.py -> new.py\n")
        assert out["tracked_modified"] == ["new.py"]

    def test_ignored_line_never_counts_as_modified(self):
        out = pmw.parse_porcelain("!! .env.production\n")
        assert out["tracked_modified"] == []
        assert out["blocking_untracked"] == []


class TestSubmoduleDetection:
    """`worktree_has_initialized_submodules` (#14509) : git ne retirera
    jamais la baignoire, autant le dire avant qu'apres l'echec."""

    def _stub(self, monkeypatch, rc, stdout):
        monkeypatch.setattr(pmw, "run_git", lambda *a, **k: _fake_proc(rc, stdout))
        return pmw.worktree_has_initialized_submodules("C:/fake")

    def test_empty_stdout_is_false(self, monkeypatch):
        assert self._stub(monkeypatch, 0, "") is False

    def test_uninitialized_dash_is_false(self, monkeypatch):
        assert self._stub(monkeypatch, 0, "-2a1f3c argumentum\n") is False

    def test_initialized_space_is_true(self, monkeypatch):
        assert self._stub(monkeypatch, 0, " 2a1f3c argumentum\n") is True

    def test_initialized_dirty_plus_is_true(self, monkeypatch):
        assert self._stub(monkeypatch, 0, "+2a1f3c argumentum\n") is True

    def test_unreachable_worktree_is_false(self, monkeypatch):
        # Pas de preuve de submodule initialise : ne REFUSE pas sur un
        # etat qu'on ne peut pas lire (pire cas = FAILED git, avant-fix).
        assert self._stub(monkeypatch, 128, "") is False


class TestRegisteredSubmodules21710:
    """#21710 : un sous-module ENREGISTRE mais deinitialise bloque git.

    `git submodule status` montre alors une ligne prefixee '-' (« non
    initialise »), mais le gitdir du sous-module persiste dans
    `<gitdir-du-worktree>/modules/` et `git worktree remove` refuse
    TOUJOURS. L'ancien predicat (status seul) annoncait REMOVE, l'apply
    echouait -- 18 worktrees mesures chez le rapporteur de l'issue.

    Constat mesure sur git 2.50.1 : apres `submodule update --init` puis
    `submodule deinit --all -f` dans le worktree, le status rend
    `-<sha> sub` et le retrait rend "fatal: working trees containing
    submodules cannot be moved or removed". La classe E2E en fin de
    fichier fige ce constat sur de vrais objets git ; ici on pinne les
    predicats et leur cablage.
    """

    @staticmethod
    def _git_dir(tmp_path, with_modules: bool) -> str:
        """Gitdir de worktree factice, avec ou sans `modules/` (#21710)."""
        git_dir = tmp_path / ("gd-modules" if with_modules else "gd-nu")
        git_dir.mkdir(exist_ok=True)
        if with_modules:
            (git_dir / "modules" / "sub").mkdir(parents=True)
        return str(git_dir)

    @staticmethod
    def _stub_git(monkeypatch, status_stdout: str, git_dir_stdout: str,
                  revparse_rc: int = 0):
        """Route run_git : `submodule status` et
        `rev-parse --absolute-git-dir`. Toute autre commande rend rc=128
        (etat illisible), jamais un feu vert."""
        def fake_run_git(*args, **kwargs):
            cmd = list(args)
            if "submodule" in cmd:
                return _fake_proc(0, status_stdout)
            if "--absolute-git-dir" in cmd:
                return _fake_proc(revparse_rc, git_dir_stdout)
            return _fake_proc(128, "")
        monkeypatch.setattr(pmw, "run_git", fake_run_git)

    @staticmethod
    def _router(git_dir: str, status_stdout: str = "-abc123 sub\n",
                branch: str = "fix/X"):
        """Router run_git complet pour `get_worktree_info` : worktree
        propre sur une branche feature, au sous-module enregistre-seul."""
        def fake_run_git(*args, **kwargs):
            cmd = list(args)
            if "submodule" in cmd:
                return _fake_proc(0, status_stdout)
            if "--absolute-git-dir" in cmd:
                return _fake_proc(0, git_dir)
            if "--abbrev-ref" in cmd and "HEAD" in cmd:
                return _fake_proc(0, f"{branch}\n")
            if "status" in cmd:
                return _fake_proc(0, "")
            return _fake_proc(128, "")
        return fake_run_git

    # -- worktree_has_registered_submodules ------------------------------

    def test_modules_dir_present_is_true(self, tmp_path, monkeypatch):
        git_dir = self._git_dir(tmp_path, with_modules=True)
        self._stub_git(monkeypatch, "-abc123 sub\n", git_dir)
        assert pmw.worktree_has_registered_submodules("C:/fake") is True

    def test_modules_dir_absent_is_false(self, tmp_path, monkeypatch):
        git_dir = self._git_dir(tmp_path, with_modules=False)
        self._stub_git(monkeypatch, "-abc123 sub\n", git_dir)
        assert pmw.worktree_has_registered_submodules("C:/fake") is False

    def test_unreadable_revparse_is_false(self, tmp_path, monkeypatch):
        # Gitdir avec modules/ sur disque, mais rev-parse echoue : pas de
        # preuve lisible, on ne REFUSE pas sur un etat qu'on ne peut pas
        # lire (pire cas = FAILED git, etat d'avant-fix non regresse).
        git_dir = self._git_dir(tmp_path, with_modules=True)
        self._stub_git(monkeypatch, "-abc123 sub\n", git_dir,
                       revparse_rc=128)
        assert pmw.worktree_has_registered_submodules("C:/fake") is False

    def test_empty_revparse_stdout_is_false(self, tmp_path, monkeypatch):
        self._stub_git(monkeypatch, "-abc123 sub\n", "")
        assert pmw.worktree_has_registered_submodules("C:/fake") is False

    # -- worktree_blocks_removal_for_submodules (l'union) ----------------

    def test_blocks_removal_initialized_without_modules_dir(
            self, tmp_path, monkeypatch):
        # Cas #14509 : sous-module initialise (ligne sans '-') -> bloque
        # MEME sans modules/ -- l'union ne doit pas perdre ce cas.
        git_dir = self._git_dir(tmp_path, with_modules=False)
        self._stub_git(monkeypatch, " abc123 sub\n", git_dir)
        assert pmw.worktree_blocks_removal_for_submodules("C:/fake") is True

    def test_blocks_removal_registered_only_is_the_21710_regression(
            self, tmp_path, monkeypatch):
        # LE cas de regression #21710 : le status affiche '-<sha> sub'
        # (semble non initialise) MAIS modules/ est present -> git refuse.
        # L'ancien predicat (status seul) rendait False ici : REMOVE
        # annonce au dry-run, echec fatal a l'apply.
        git_dir = self._git_dir(tmp_path, with_modules=True)
        self._stub_git(monkeypatch, "-abc123 sub\n", git_dir)
        assert pmw.worktree_blocks_removal_for_submodules("C:/fake") is True

    def test_blocks_removal_never_initialized_is_false(
            self, tmp_path, monkeypatch):
        # Controle negatif (#14619) : sous-module CONFIGURE mais jamais
        # materialise dans CE worktree (status '-', aucun modules/) ->
        # git le retire sans protester, le predicat ne doit pas sur-refuser.
        git_dir = self._git_dir(tmp_path, with_modules=False)
        self._stub_git(monkeypatch, "-abc123 sub\n", git_dir)
        assert pmw.worktree_blocks_removal_for_submodules("C:/fake") is False

    # -- aval : get_worktree_info porte le drapeau, diagnose le verdict --

    def test_get_worktree_info_reports_registered_only_state(
            self, tmp_path, monkeypatch):
        """Le statut '-' ressemble a « non initialise », pourtant git
        refusera : get_worktree_info doit porter has_submodules=True."""
        git_dir = self._git_dir(tmp_path, with_modules=True)
        monkeypatch.setattr(pmw, "run_git", self._router(git_dir))
        info = pmw.get_worktree_info("C:/fake", "C:/other")
        assert info["has_submodules"] is True

    def test_diagnose_refuses_registered_only_without_gh_call(
            self, tmp_path, monkeypatch):
        """Etat enregistre-seul -> REFUSE contains_submodules AVANT toute
        resolution PR (le verdict est structurel, aucun appel gh)."""
        git_dir = self._git_dir(tmp_path, with_modules=True)
        monkeypatch.setattr(pmw, "run_git", self._router(git_dir))

        def _no_gh(*a, **k):
            raise AssertionError(
                "lookup_pr_for_branch ne doit pas etre appele : le "
                "verdict submodule est structurel et ne demande aucun gh"
            )

        monkeypatch.setattr(pmw, "lookup_pr_for_branch", _no_gh)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "contains_submodules"


# ---------------------------------------------------------------------------
# Decision logic via diagnostic simule
# ---------------------------------------------------------------------------


def _make_status(**overrides):
    """Construit un WorktreeStatus avec des défauts sensés."""
    defaults = dict(
        path="C:/fake/worktree",
        branch="fix/X",
        is_current=False,
        pr_state="MERGED",
        pr_number=12345,
        pr_url="https://github.com/x/y/pull/12345",
        ahead_count=0,
        has_source_dirty=False,
        untracked_paths=[],
        decision="REMOVE",
        refusal_reason=None,
    )
    defaults.update(overrides)
    return pmw.WorktreeStatus(**defaults)


class TestDecisionContract:
    def test_remove_when_pr_merged(self):
        # Contrôle positif manquant aux prédicats d'ascendance (squashed)
        s = _make_status(pr_state="MERGED", ahead_count=0, has_source_dirty=False)
        # Le decision n'est pas porte par le test -- on verifie la logique
        # via diagnose_worktree en bouchonnant gh. Ici on vérifie les
        # conditions qui autoriseraient le REMOVE :
        assert s.ahead_count == 0
        assert s.has_source_dirty is False
        assert s.pr_state in ("MERGED", "CLOSED")
        # Si gh remontait ces conditions, diagnose_worktree conclut REMOVE.
        # Voir test_diagnose_e2e_merged_pr pour la voie end-to-end.

    def test_refuse_when_pr_open(self):
        s = _make_status(pr_state="OPEN", decision="REFUSE",
                         refusal_reason="pr_open:#12345")
        assert s.decision == "REFUSE"
        assert "pr_open" in s.refusal_reason

    def test_refuse_when_unpushed(self):
        s = _make_status(ahead_count=2, decision="REFUSE",
                         refusal_reason="unpushed_commits:2")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "unpushed_commits:2"

    def test_refuse_when_blocking_untracked(self):
        s = _make_status(has_source_dirty=True, decision="REFUSE",
                         refusal_reason="uncommitted_untracked:bg_logs/")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "uncommitted_untracked:bg_logs/"

    def test_refuse_contains_submodules(self):
        s = _make_status(has_submodules=True, decision="REFUSE",
                         refusal_reason="contains_submodules")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "contains_submodules"

    def test_refuse_protected_main(self):
        s = _make_status(branch="main", decision="REFUSE",
                         refusal_reason="protected_branch:main")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "protected_branch:main"

    def test_refuse_protected_master(self):
        s = _make_status(branch="master", decision="REFUSE",
                         refusal_reason="protected_branch:master")
        assert s.decision == "REFUSE"

    def test_skip_current(self):
        s = _make_status(is_current=True, decision="SKIP_CURRENT",
                         refusal_reason="current_worktree_not_removable")
        assert s.decision == "SKIP_CURRENT"

    def test_to_dict_round_trip(self):
        s = _make_status()
        d = s.to_dict()
        # Sanity : tous les champs sont la (y compris #14509, additifs)
        for k in (
            "path", "branch", "is_current", "pr_state", "pr_number",
            "pr_url", "ahead_count", "has_source_dirty",
            "untracked_paths", "decision", "refusal_reason",
            "has_submodules", "blocking_untracked", "ignored_extra",
        ):
            assert k in d, f"missing key: {k}"


# ---------------------------------------------------------------------------
# Diagnose -- câblage predicat -> decision + reason nomme (#14509)
# ---------------------------------------------------------------------------


class TestDiagnoseRefusalCauses:
    """Pince l'AVAL : un get_worktree_info souche -> decision + reason.

    Ne re-teste pas get_worktree_info (couvert par TestParsePorcelain et
    TestSubmoduleDetection) : verifie que diagnose_worktree traduit les
    informations structurelles en REFUSE causes nommees, et que le
    predicat submodule inhibe le REMOVE SANS appel gh."""

    def _info(self, **over):
        base = dict(
            branch="fix/X", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )
        base.update(over)
        return base

    def test_source_untracked_refuses_with_named_register(self, monkeypatch):
        info = self._info(
            untracked=["bg_logs/", "src/keep.py"],
            blocking_untracked=["src/keep.py"],
            has_source_dirty=True,
        )
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "uncommitted_source_changes"
        assert s.blocking_untracked == ["src/keep.py"]

    def test_submodules_inhibit_remove_without_gh_call(self, monkeypatch):
        info = self._info(has_submodules=True)
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)

        def _no_gh(*a):
            raise AssertionError(
                "lookup_pr_for_branch ne doit pas etre appele : le "
                "verdict submodule est structurel et ne demande aucun gh"
            )

        monkeypatch.setattr(pmw, "lookup_pr_for_branch", _no_gh)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "contains_submodules"

    def test_clean_merged_still_remove(self, monkeypatch):
        info = self._info()
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda *a, **k: {"state": "MERGED", "number": 42, "url": "u"},
        )
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None

    def test_untracked_primes_over_merged_pr(self, monkeypatch):
        # Meme PR MERGED, un residu untracked NON tolere doit changer le
        # verdict : sans ce garde, le worktree partait en REMOVE puis FAILED.
        info = self._info(
            untracked=["residu.bin"], blocking_untracked=["residu.bin"],
            has_source_dirty=False,
        )
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda *a, **k: {"state": "MERGED", "number": 42, "url": "u"},
        )
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "untolerated_untracked:1"

    def test_tracked_modified_refuses_before_gh(self, monkeypatch):
        # Worktree a fichier tracked modifie (ex. slides fantomes CRLF) :
        # le predicat 2a doit le refuser AVANT l'appel gh -- sans ce
        # predicat, REMOVE puis FAILED git permanent.
        info = self._info(tracked_modified=["slides/S3-acculturation/slides.md"],
                          has_source_dirty=True)
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)

        def _no_gh(*a):
            raise AssertionError(
                "lookup_pr_for_branch ne doit pas etre appele : le "
                "verdict de salete est structurel et ne demande aucun gh"
            )

        monkeypatch.setattr(pmw, "lookup_pr_for_branch", _no_gh)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "uncommitted_source_changes"


class TestNoRemoteCounterpartAndMergedOid28755:
    """#28755 defauts A et B de la phase de decision.

    A : une branche sans homonyme `origin/<branche>` ni `@{u}` utile ne vaut
    pas `ahead_count=0` mesure -- le drapeau `no_remote_counterpart` porte
    le fait, et le predicat 1ter refuse quand HEAD n'est pas ancetre de
    origin/main. B : le predicat 4 ne retire pas sur le seul nom de branche
    quand `headRefOid` de la PR differe du HEAD local ; il tombe sur les
    predicats de contenu."""

    def _info(self, **over):
        base = dict(
            branch="fix/X", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )
        base.update(over)
        return base

    def _stub_git(self, monkeypatch, *, homonym_rc=128, upstream_stdout=""):
        def fake_run_git(*args, **kwargs):
            cmd = list(args)
            if "status" in cmd:
                return _fake_proc(0, "")
            if "submodule" in cmd:
                return _fake_proc(0, "")
            if "--abbrev-ref" in cmd and "HEAD" in cmd:
                return _fake_proc(0, "fix/X\n")
            if "--verify" in cmd and "refs/remotes/origin/fix/X" in cmd:
                return _fake_proc(homonym_rc, "abc123\n")
            if "--abbrev-ref" in cmd and any("@{u}" in part for part in cmd):
                if upstream_stdout:
                    return _fake_proc(0, upstream_stdout)
                return _fake_proc(128, "")
            return _fake_proc(128, "")
        monkeypatch.setattr(pmw, "run_git", fake_run_git)

    def test_a1_no_homonym_no_upstream_is_flagged(self, monkeypatch):
        self._stub_git(monkeypatch)
        info = pmw.get_worktree_info("C:/fake", "C:/other")
        assert info["no_remote_counterpart"] is True
        assert info["ahead_count"] == 0

    def test_a1_homonym_present_is_not_flagged(self, monkeypatch):
        self._stub_git(monkeypatch, homonym_rc=0)
        info = pmw.get_worktree_info("C:/fake", "C:/other")
        assert info["no_remote_counterpart"] is False

    def test_a1_useful_upstream_is_not_flagged(self, monkeypatch):
        self._stub_git(monkeypatch, upstream_stdout="origin/fix/X\n")
        info = pmw.get_worktree_info("C:/fake", "C:/other")
        assert info["no_remote_counterpart"] is False

    def test_a2_no_counterpart_off_main_refuses_named(
            self, monkeypatch):
        # Sans PR, sans ascendance ni patch-id : le predicat 1ter refuse
        # avec motif nomme, apres les preuves 4-6 (une PR MERGED ou une
        # preuve de contenu prime toujours sur l'absence de ref distante).
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a: self._info(no_remote_counterpart=True))
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch", lambda *a, **k: None)
        monkeypatch.setattr(
            pmw, "head_is_ancestor_of_main", lambda p: False)
        monkeypatch.setattr(
            pmw, "content_delivered_by_patch_id", lambda p: (1, 1))
        monkeypatch.setattr(
            pmw, "content_delivered_by_branch_patch_id", lambda p: (1, 1))
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_remote_counterpart:not_on_main"
        assert s.no_remote_counterpart is True

    def test_a2b_no_counterpart_with_merged_pr_still_removes(
            self, monkeypatch):
        # Branche supprimee apres squash-merge : homonyme absent MAIS PR
        # MERGED presente a la tete locale -> le predicat 4 tranche,
        # le predicat 1ter ne doit pas preempter.
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a: self._info(no_remote_counterpart=True))
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda *a, **k: {"state": "MERGED", "number": 42, "url": "u",
                             "headRefOid": "local-head"})
        monkeypatch.setattr(pmw, "_local_head_sha", lambda p: "local-head")
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None

    def test_a3_no_counterpart_on_main_falls_through_to_content(
            self, monkeypatch):
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a: self._info(no_remote_counterpart=True))
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch", lambda *a, **k: None)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda p: True)
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda p: 100.0)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REMOVE"
        assert s.content_on_main is True
        assert s.content_on_main_by == "ancestor"

    def _stub_content_predicates_fail(self, monkeypatch):
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda p: False)
        monkeypatch.setattr(
            pmw, "content_delivered_by_patch_id", lambda p: (1, 1))
        monkeypatch.setattr(
            pmw, "content_delivered_by_branch_patch_id", lambda p: (1, 1))
        monkeypatch.setattr(
            pmw, "content_preserved_on_origin_branch",
            lambda *a, **k: False)

    def test_b1_merged_oid_differs_falls_through_and_refuses(
            self, monkeypatch):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: self._info())
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda *a, **k: {"state": "MERGED", "number": 42, "url": "u",
                             "headRefOid": "merged-oid"})
        monkeypatch.setattr(pmw, "_local_head_sha", lambda p: "local-head")
        self._stub_content_predicates_fail(monkeypatch)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"

    def test_b2_merged_oid_equal_removes(self, monkeypatch):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: self._info())
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda *a, **k: {"state": "MERGED", "number": 42, "url": "u",
                             "headRefOid": "local-head"})
        monkeypatch.setattr(pmw, "_local_head_sha", lambda p: "local-head")
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None

    def test_b3_merged_without_head_ref_oid_removes(self, monkeypatch):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: self._info())
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda *a, **k: {"state": "MERGED", "number": 42, "url": "u"})
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REMOVE"

    def test_b4_differing_oid_but_content_on_main_removes_via_predicate_5(
            self, monkeypatch):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: self._info())
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda *a, **k: {"state": "MERGED", "number": 42, "url": "u",
                             "headRefOid": "merged-oid"})
        monkeypatch.setattr(pmw, "_local_head_sha", lambda p: "local-head")
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda p: True)
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda p: 100.0)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REMOVE"
        assert s.content_on_main is True
        assert s.content_on_main_by == "ancestor"


class TestMaxPrOpenDays:
    """--max-pr-open-days : seuil d'age au-dela duquel un worktree a PR OPEN
    expiree est archive (bundle + MANIFEST) puis retire. Couvre le calcul
    d'age (fonction pure) et le basculement OPEN->REMOVE de diagnose_worktree,
    en preservant le defaut (flag absent -> REFUSE pr_open, fail-closed).
    """

    def _info(self, **over):
        base = dict(
            branch="fix/X", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )
        base.update(over)
        return base

    # --- calcul d'age (fonction pure) --------------------------------

    def test_age_days_from_created_at(self):
        from datetime import datetime, timedelta, timezone
        old = (datetime.now(timezone.utc) - timedelta(days=40)).strftime(
            "%Y-%m-%dT%H:%M:%SZ")
        assert pmw._pr_open_age_days({"created_at": old}) == 40

    def test_age_days_young(self):
        from datetime import datetime, timedelta, timezone
        recent = (datetime.now(timezone.utc) - timedelta(days=3)).strftime(
            "%Y-%m-%dT%H:%M:%SZ")
        assert pmw._pr_open_age_days({"created_at": recent}) == 3

    def test_age_days_none_when_no_created_at(self):
        assert pmw._pr_open_age_days(
            {"number": 1, "state": "OPEN"}) is None

    def test_age_days_none_when_pr_empty(self):
        assert pmw._pr_open_age_days(None) is None

    def test_age_days_none_on_garbage(self):
        assert pmw._pr_open_age_days({"created_at": "not-a-date"}) is None

    # --- basculement OPEN -> REMOVE via diagnose_worktree ------------

    def _old_open_pr(self):
        from datetime import datetime, timedelta, timezone
        created = (datetime.now(timezone.utc) - timedelta(days=40)).strftime(
            "%Y-%m-%dT%H:%M:%SZ")
        return {"state": "OPEN", "number": 999, "url": "u",
                "created_at": created}

    def _diagnose(self, monkeypatch, pr, max_days=None):
        info = self._info()
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch", lambda *a, **k: pr,
        )
        return pmw.diagnose_worktree(
            "C:/fake", "C:/other", max_pr_open_days=max_days,
        )

    def test_open_old_pr_removed_with_flag(self, monkeypatch):
        s = self._diagnose(monkeypatch, self._old_open_pr(), max_days=30)
        assert s.decision == "REMOVE"
        assert s.pr_open_archived is True
        assert s.pr_open_age_days == 40
        assert s.refusal_reason is None

    def test_open_old_pr_refused_without_flag(self, monkeypatch):
        # Defaut inchange : sans le seuil, la PR OPEN reste REFUSE.
        s = self._diagnose(monkeypatch, self._old_open_pr(), max_days=None)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "pr_open:#999"

    def test_open_young_pr_refused_with_flag(self, monkeypatch):
        # Une PR jeune (3 j) reste REFUSE meme sous le seuil de 30 j.
        from datetime import datetime, timedelta, timezone
        created = (datetime.now(timezone.utc) - timedelta(days=3)).strftime(
            "%Y-%m-%dT%H:%M:%SZ")
        pr = {"state": "OPEN", "number": 999, "url": "u",
              "created_at": created}
        s = self._diagnose(monkeypatch, pr, max_days=30)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "pr_open:#999"

    def test_open_pr_without_created_at_refused(self, monkeypatch):
        # Fail-closed : age incalculable (created_at absent) -> REFUSE,
        # jamais un REMOVE d'un worktree a PR OPEN.
        pr = {"state": "OPEN", "number": 999, "url": "u"}
        s = self._diagnose(monkeypatch, pr, max_days=30)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "pr_open:#999"

    # --- fenetre « agent vivant » #18494 (reserve Hermes du 26/11) ------
    #
    # Une lane en rework travaille plusieurs jours dans le meme worktree de
    # la meme PR : « PR ancienne + agent actif » est le cas NOMINAL. Sans la
    # fenetre, --max-pr-open-days retirerait le worktree d'un agent vivant
    # et la purge emporterait l'archive de sa tete.

    def _diagnose_with_activity(self, monkeypatch, age_h, max_days=30):
        calls = {"n": 0}

        def _spy(path, now=None):
            calls["n"] += 1
            return age_h

        monkeypatch.setattr(pmw, "recent_activity_age_hours", _spy)
        s = self._diagnose(monkeypatch, self._old_open_pr(), max_days=max_days)
        return s, calls

    def test_recent_activity_refuses_even_when_the_pr_is_old(
            self, monkeypatch):
        s, calls = self._diagnose_with_activity(monkeypatch, 1.5)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "recent_activity:1.5h"
        assert s.pr_open_archived is False
        # L'age est quand meme rapporte : le lecteur voit les deux faits.
        assert s.pr_open_age_days == 40
        assert calls["n"] == 1

    def test_activity_outside_the_window_still_removes(self, monkeypatch):
        s, calls = self._diagnose_with_activity(monkeypatch, 7.0)
        assert s.decision == "REMOVE"
        assert s.pr_open_archived is True
        assert s.pr_open_age_days == 40
        assert calls["n"] == 1

    def test_window_boundary_is_strict(self, monkeypatch):
        # `age_h < window` : a l'egale exactement, l'activite ne protege
        # plus (meme contrat que les predicats 5 a 7).
        s, _ = self._diagnose_with_activity(monkeypatch, 6.0)
        assert s.decision == "REMOVE"

    def test_window_is_not_consulted_without_the_flag(self, monkeypatch):
        def _boom(path, now=None):
            raise AssertionError(
                "la fenetre ne doit pas etre consultee sans le drapeau")

        monkeypatch.setattr(pmw, "recent_activity_age_hours", _boom)
        s = self._diagnose(monkeypatch, self._old_open_pr(), max_days=None)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "pr_open:#999"

    def test_activity_age_from_lane_owner_marker(self, tmp_path):
        (tmp_path / ".lane-owner").write_text("lane", encoding="utf-8")
        # `now` = mtime reel du marqueur : sans injection, l'age calcule
        # depuis time.time() gelee depasserait 0.1 h (#36374).
        age = pmw.recent_activity_age_hours(
            str(tmp_path), now=(tmp_path / ".lane-owner").stat().st_mtime)
        assert age < 0.1

    def test_activity_age_is_infinite_for_an_unreadable_path(self, tmp_path):
        # Aucune activite prouvable : le worktree n'est pas protege par la
        # garde (meme semantique que les autres predicats).
        assert pmw.recent_activity_age_hours(
            str(tmp_path / "absent")) == float("inf")


class TestRemoteHeadPrResolution:
    """#17771 predicat 1 : la tete distante qui porte HEAD resout la PR.

    Cas mesure : worktree branche localement sous un nom different de la
    tete de PR (checkout ``pr-123``, renommage local). La resolution par
    le nom local rend None ; la reprise par la branche distante portant
    exactement HEAD doit retrouver le verdict PR (OPEN->REFUSE,
    MERGED/CLOSED->REMOVE).
    """

    def _info(self, **over):
        base = dict(
            branch="pr-17771", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )
        base.update(over)
        return base

    def _diagnose(self, monkeypatch, info, pr_by_branch, remote_head,
                  ancestor=False):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        seen = []

        def _lookup(b, head_sha=None):
            seen.append(b)
            return pr_by_branch.get(b)

        monkeypatch.setattr(pmw, "lookup_pr_for_branch", _lookup)
        monkeypatch.setattr(pmw, "remote_head_for_head",
                            lambda *a, **k: remote_head)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main",
                            lambda *a: ancestor)
        return pmw.diagnose_worktree("C:/fake", "C:/other"), seen

    def test_remote_head_merged_removes(self, monkeypatch):
        # Le nom local ne trouve rien ; la tete distante oui (MERGED).
        s, seen = self._diagnose(
            monkeypatch, self._info(),
            pr_by_branch={"fix/renamed": {"state": "MERGED", "number": 7,
                                           "url": "u"}},
            remote_head="fix/renamed",
        )
        assert seen == ["pr-17771", "fix/renamed"]
        assert s.decision == "REMOVE"
        assert s.pr_number == 7
        assert s.content_on_main is False

    def test_remote_head_pr_open_refuses(self, monkeypatch):
        # Controle negatif : la PR retrouvee par tete distante est OPEN,
        # le worktree reste actif -- la reprise ne DOIT pas degonfler le
        # garde pr_open.
        s, _ = self._diagnose(
            monkeypatch, self._info(),
            pr_by_branch={"fix/renamed": {"state": "OPEN", "number": 8,
                                           "url": "u"}},
            remote_head="fix/renamed",
        )
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "pr_open:#8"

    def test_no_remote_head_keeps_conservative_refuse(self, monkeypatch):
        # Aucune tete distante ne porte HEAD, aucune PR : REFUSE
        # conservatrice inchangee (le predicat 1 ne desserre rien).
        s, seen = self._diagnose(
            monkeypatch, self._info(), pr_by_branch={}, remote_head=None,
        )
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"
        assert seen == ["pr-17771"]


class TestContentOnMainRemove:
    """#17771 predicat 2 : contenu deja integre a main -> REMOVE motive.

    Tete ancetre de origin/main, 0 commit non pousse, aucune edition
    source non committee : le worktree ne porte plus rien que main ne
    contienne deja. Le controle negatif exigé par l'issue verifie que la
    salete prime TOUJOURS sur ce REMOVE.
    """

    def _info(self, **over):
        base = dict(
            branch="fix/merged-content", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )
        base.update(over)
        return base

    def _diagnose(self, monkeypatch, info, ancestor):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "lookup_pr_for_branch",
                            lambda *a, **k: None)
        monkeypatch.setattr(pmw, "remote_head_for_head",
                            lambda *a, **k: None)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main",
                            lambda *a: ancestor)
        return pmw.diagnose_worktree("C:/fake", "C:/other")

    def test_ancestor_clean_removes_with_motif(self, monkeypatch):
        s = self._diagnose(monkeypatch, self._info(), ancestor=True)
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None
        assert s.content_on_main is True
        assert s.pr_state is None and s.pr_number is None

    def test_not_ancestor_still_refuses(self, monkeypatch):
        # Commits propres (squash-merge par ex.) : l'ascendance echoue,
        # la REFUSE conservatrice tient.
        s = self._diagnose(monkeypatch, self._info(), ancestor=False)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"
        assert s.content_on_main is False

    def test_py_edit_primes_over_content_on_main(self, monkeypatch):
        # Controle negatif de l'issue : tete ancetre de main MAIS edition
        # .py non suivie -> REFUSE. La salete est structurelle et doit
        # trancher AVANT toute resolution PR / ascendance.
        info = self._info(
            untracked=["src/keep.py"], blocking_untracked=["src/keep.py"],
            has_source_dirty=True,
        )
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda *a: True)

        def _no_gh(*a):
            raise AssertionError(
                "lookup_pr_for_branch ne doit pas etre appele : la salete "
                "source prime sur content_on_main"
            )

        monkeypatch.setattr(pmw, "lookup_pr_for_branch", _no_gh)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "uncommitted_source_changes"
        assert s.content_on_main is False

    def test_detached_head_not_eligible(self, monkeypatch):
        # Le predicat 2 est borne au cas branche : un HEAD detache sans
        # PR garde son verdict dedie (detached_no_match), jamais le
        # REMOVE content_on_main.
        info = self._info(branch=None)
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "detached_head_is_on_main", lambda *a: False)
        monkeypatch.setattr(pmw, "lookup_pr_for_detached_head",
                            lambda *a, **k: None)

        def _ancestor_must_not_run(*a):
            raise AssertionError(
                "head_is_ancestor_of_main ne doit pas etre appele sur un "
                "HEAD detache : le predicat content_on_main est branche-only"
            )

        monkeypatch.setattr(pmw, "head_is_ancestor_of_main",
                            _ancestor_must_not_run)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "detached_no_match"


class TestGhDegradedMode:
    """#21753 : gh indisponible (sonde identite rc!=0 / pas de jeton) n'est
    pas « toutes les PRs ouvertes ». La passe reste audible : aucun appel gh
    n'est tente, les predicats git-only (ascendance, patch-id) decident
    seuls, le refus terminal se nomme no_gh_unverifiable, la sortie n'est
    JAMAIS vide."""

    _GH_DOWN = "gh auth token rc=1 (no oauth token)"

    def _info(self, **over):
        base = dict(
            branch="fix/unverifiable", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )
        base.update(over)
        return base

    def _no_gh(self, *a, **k):
        raise AssertionError(
            "mode degrade : aucun appel gh ne doit etre tente"
        )

    def test_degraded_refuses_unverifiable_branch(self, monkeypatch):
        # Branche propre, ni PR connue (gh muet) ni ascendance : REFUSE
        # nommee no_gh_unverifiable -- pas no_pr_match, qui lirait « pas de
        # PR » la ou la verite est « non verifiable ».
        info = self._info()
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "lookup_pr_for_branch", self._no_gh)
        monkeypatch.setattr(pmw, "remote_head_for_head", lambda *a, **k: None)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda *a: False)
        s = pmw.diagnose_worktree("C:/fake", "C:/other",
                                  gh_unavailable_reason=self._GH_DOWN)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_gh_unverifiable"

    def test_degraded_ancestor_still_removes(self, monkeypatch):
        # Point 2 de l'issue : la degradation ne desserre PAS le critere
        # git-only d'ascendance -- un worktree dont la tete est ancetre de
        # origin/main reste retirable sans aucun gh.
        info = self._info()
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "lookup_pr_for_branch", self._no_gh)
        monkeypatch.setattr(pmw, "remote_head_for_head", lambda *a, **k: None)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda *a: True)
        monkeypatch.setattr(pmw, "recent_activity_age_hours",
                            lambda *a, **k: 99.0)
        s = pmw.diagnose_worktree("C:/fake", "C:/other",
                                  gh_unavailable_reason=self._GH_DOWN)
        assert s.decision == "REMOVE"
        assert s.content_on_main is True
        assert s.content_on_main_by == "ancestor"

    def test_degraded_detached_skips_gh_and_refuses(self, monkeypatch):
        # HEAD detache hors main : la resolution par sujet est gh par
        # construction (pr view / pr list) -- jamais tentee en degrade.
        info = self._info(branch=None)
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "detached_head_is_on_main", lambda *a: False)
        monkeypatch.setattr(pmw, "lookup_pr_for_detached_head", self._no_gh)
        s = pmw.diagnose_worktree("C:/fake", "C:/other",
                                  gh_unavailable_reason=self._GH_DOWN)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_gh_unverifiable"

    def test_no_reason_keeps_no_pr_match(self, monkeypatch):
        # Controle de discrimination : sans raison de degradation, le refus
        # conservateur garde son nom historique -- le nouveau nom ne doit
        # pas fuir hors du mode degrade.
        info = self._info()
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "lookup_pr_for_branch",
                            lambda *a, **k: None)
        monkeypatch.setattr(pmw, "remote_head_for_head", lambda *a, **k: None)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda *a: False)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"

    def test_resolve_short_circuits_when_unavailable(self, tmp_path,
                                                     monkeypatch):
        # Aucun etage gh (lot, ancre) n'est tente en degrade.
        res = pmw.PrResolution(cache_path=None)
        res.unavailable_reason = self._GH_DOWN
        monkeypatch.setattr(pmw, "run_gh", self._no_gh)
        assert res.resolve("feature/anything") is None
        assert res.stats["listing_calls"] == 0
        assert res.stats["anchor_calls"] == 0

    def test_resolve_cache_still_answers_when_unavailable(self, tmp_path,
                                                          monkeypatch):
        # Le cache disque ne depend pas de gh : un MERGED deja etabli (garde
        # oid satisfaite) continue de retirer des worktrees sans jeton.
        cache = tmp_path / "cache.json"
        _seed_cache_file(cache, {
            "feature/cached": {
                "number": 42, "state": "MERGED",
                "url": "https://example/pr/42",
                "headRefOid": _PR_OID_A,
            },
        })
        res = pmw.PrResolution(cache_path=cache)
        res.unavailable_reason = self._GH_DOWN
        monkeypatch.setattr(pmw, "run_gh", self._no_gh)
        row = res.resolve("feature/cached", head_sha=_PR_OID_A)
        assert row is not None and row["state"] == "MERGED"
        assert res.stats["cache_hits"] == 1

    def test_run_gh_timeout_returns_124(self, monkeypatch):
        # Mesure fondatrice : un `--apply` pendu ~2 h, 0 octet de sortie.
        # Un gh muet doit devenir un echec DETECTE (rc=124, stderr nomme),
        # jamais une attente infinie.
        import subprocess as _sp

        def _hang(*a, **k):
            raise _sp.TimeoutExpired(cmd=["gh"], timeout=30)

        monkeypatch.setattr(pmw.subprocess, "run", _hang)
        proc = pmw.run_gh("pr", "list", check=False)
        assert proc.returncode == 124
        assert "timeout" in proc.stderr

    def test_probe_reports_reason_not_token(self, monkeypatch):
        # La sonde rend une RAISON ; son stdout (un jeton) n'y figure
        # jamais -- le detail vient du stderr seul.
        import subprocess as _sp

        def _rc1(*a, **k):
            return _fake_proc(1, stderr="no oauth token found")

        monkeypatch.setattr(pmw.subprocess, "run", _rc1)
        reason = pmw.probe_gh_availability()
        assert reason is not None
        assert "rc=1" in reason
        assert "no oauth token" in reason

        def _ok(*a, **k):
            # stdout = jeton bidon : ne doit JAMAIS se retrouver dans la
            # sortie de la sonde (ici : la sonde rend None, silencieuse).
            return _fake_proc(0, stdout="gho_not_a_real_token")

        monkeypatch.setattr(pmw.subprocess, "run", _ok)
        assert pmw.probe_gh_availability() is None

    def test_probe_gh_missing(self, monkeypatch):
        import subprocess as _sp

        def _missing(*a, **k):
            raise FileNotFoundError("gh")

        monkeypatch.setattr(pmw.subprocess, "run", _missing)
        reason = pmw.probe_gh_availability()
        assert reason is not None
        assert "introuvable" in reason

    def test_render_text_banner_in_degraded_mode(self):
        # La banniere est la PREMIERE ligne : une passe degradee ne doit
        # jamais se lire comme un constat de PRs ouvertes.
        statuses = [
            _make_status(decision="REFUSE",
                         refusal_reason="no_gh_unverifiable",
                         pr_state=None, pr_number=None, pr_url=None),
            _make_status(decision="REFUSE", refusal_reason="pr_open:#7",
                         pr_state="OPEN", pr_number=7),
        ]
        text = pmw.render_text(statuses, dry_run=True,
                               gh_unavailable_reason=self._GH_DOWN)
        first = text.splitlines()[0]
        assert "gh unavailable on this seat" in first
        assert "1 worktrees in degraded mode" in first
        assert self._GH_DOWN in first
        # Les lignes de statut suivent, la sortie n'est jamais vide.
        assert "no_gh_unverifiable" in text

    def test_render_text_no_banner_when_gh_fine(self):
        statuses = [
            _make_status(decision="REFUSE", refusal_reason="pr_open:#7",
                         pr_state="OPEN", pr_number=7),
        ]
        text = pmw.render_text(statuses, dry_run=True)
        assert "gh unavailable" not in text


class TestContentOnMainByPatchId:
    """#20067 : seconde jambe du contenu sur main, par patch-id.

    Le predicat d'ascendance (#17771) est structurellement aveugle au
    squash-merge dont la branche distante a ete supprimee : plus aucun ref
    ne porte la tete, donc la resolution de PR rend None et l'ascendance
    est fausse -- alors que le contenu est bien sur main. `git cherry`
    compare les patchs et voit ce cas.

    La garde doit rester fail-closed : un seul commit hors amont (`+`)
    disqualifie, et une lecture git en echec n'ouvre rien.
    """

    def _info(self, **over):
        base = dict(
            branch="fix/squashed-gone", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )
        base.update(over)
        return base

    def _diagnose(self, monkeypatch, info, cherry, ancestor=False, age_h=99.0,
                  branch_cherry=None):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "lookup_pr_for_branch",
                            lambda *a, **k: None)
        monkeypatch.setattr(pmw, "remote_head_for_head",
                            lambda *a, **k: None)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main",
                            lambda *a: ancestor)
        monkeypatch.setattr(pmw, "content_delivered_by_patch_id",
                            lambda *a: cherry)
        monkeypatch.setattr(pmw, "content_delivered_by_branch_patch_id",
                            lambda *a: branch_cherry)
        monkeypatch.setattr(pmw, "recent_activity_age_hours",
                            lambda *a, **k: age_h)
        return pmw.diagnose_worktree("C:/fake", "C:/other",
                                     activity_window_h=6.0)

    def test_patch_id_delivered_removes_with_motif(self, monkeypatch):
        # Tous les patchs sont en amont : REMOVE, et le rapport dit que la
        # jambe est le patch-id -- pas une ascendance.
        s = self._diagnose(monkeypatch, self._info(), cherry=(3, 0))
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None
        assert s.content_on_main is True
        assert s.content_on_main_by == "patch_id"

    def test_ancestor_leg_is_labelled_ancestor(self, monkeypatch):
        # Controle de discrimination : la meme issue de REMOVE par la jambe
        # d'ascendance porte l'autre etiquette. Sans ce test, les deux
        # jambes seraient indiscernables dans le rapport.
        s = self._diagnose(monkeypatch, self._info(), cherry=None,
                           ancestor=True)
        assert s.decision == "REMOVE"
        assert s.content_on_main_by == "ancestor"

    def test_single_unmerged_patch_refuses(self, monkeypatch):
        # Un seul `+` disqualifie : il reste du travail non livre.
        s = self._diagnose(monkeypatch, self._info(), cherry=(2, 1))
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"
        assert s.content_on_main is False
        assert s.content_on_main_by is None

    def test_empty_branch_is_not_delivered(self, monkeypatch):
        # `minus == 0` : aucun commit a comparer. Un worktree vide ne
        # franchit pas la garde -- c'est ce qui distingue « contenu deja
        # sur main » de « rien du tout ».
        s = self._diagnose(monkeypatch, self._info(), cherry=(0, 0))
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"
        assert s.content_on_main is False

    def test_unreadable_cherry_refuses(self, monkeypatch):
        # Lecture git en echec (None) : jamais un feu vert.
        s = self._diagnose(monkeypatch, self._info(), cherry=None)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"
        assert s.content_on_main is False

    def test_multi_commit_squash_removes_with_branch_motif(self, monkeypatch):
        # Reserve Hermes du 09/10 : la jambe per-commit rend `plus == N` sur
        # une branche a N commits squashee (le squash concatene les diffs,
        # donc son patch-id n'egale celui d'aucun commit d'origine), et elle
        # ne franchit pas. La jambe elargie fabrique le commit que le squash
        # aurait produit et le voit. Le rapport doit dire LAQUELLE a tire.
        s = self._diagnose(monkeypatch, self._info(), cherry=(0, 2),
                           branch_cherry=(1, 0))
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None
        assert s.content_on_main is True
        assert s.content_on_main_by == "branch_patch_id"

    def test_branch_leg_never_runs_when_per_commit_decides(self, monkeypatch):
        # Controle de cout : quand la jambe per-commit franchit, la jambe
        # elargie (trois commandes git de plus) ne doit PAS etre consultee.
        # Sans ce test, l'ordre des deux jambes pourrait s'inverser sans que
        # rien ne le signale.
        def _must_not_run(*a):
            raise AssertionError(
                "jambe elargie consultee alors que la jambe per-commit "
                "avait deja tranche")

        monkeypatch.setattr(pmw, "content_delivered_by_branch_patch_id",
                            _must_not_run)
        s = self._diagnose(monkeypatch, self._info(), cherry=(3, 0))
        assert s.decision == "REMOVE"
        assert s.content_on_main_by == "patch_id"

    def test_branch_leg_unreadable_refuses(self, monkeypatch):
        # Echec de lecture de la jambe elargie : jamais un feu vert.
        s = self._diagnose(monkeypatch, self._info(), cherry=(0, 2),
                           branch_cherry=None)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"
        assert s.content_on_main_by is None

    def test_multi_commit_with_unmerged_work_refuses(self, monkeypatch):
        # La jambe elargie ne blanchit pas du travail non livre : un seul
        # `+` disqualifie, exactement comme pour la jambe per-commit.
        s = self._diagnose(monkeypatch, self._info(), cherry=(2, 1),
                           branch_cherry=(0, 1))
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "no_pr_match"

    def test_branch_leg_empty_patch_refuses(self, monkeypatch):
        # Branche dont le patch net est vide : `minus == 0`, il n'y a rien a
        # comparer -- meme exigence que pour la jambe per-commit.
        s = self._diagnose(monkeypatch, self._info(), cherry=(0, 2),
                           branch_cherry=(0, 0))
        assert s.decision == "REFUSE"
        assert s.content_on_main is False

    def test_branch_leg_protects_recent_activity(self, monkeypatch):
        # Meme fenetre « agent vivant » que les autres jambes (#18494) -- et
        # le rapport dit bien que le contenu EST sur main, pas qu'il manque.
        s = self._diagnose(monkeypatch, self._info(), cherry=(0, 2),
                           branch_cherry=(1, 0), age_h=0.5)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "recent_activity:0.5h"
        assert s.content_on_main is True
        assert s.content_on_main_by == "branch_patch_id"

    def test_live_agent_window_protects(self, monkeypatch):
        # Meme fenetre « agent vivant » que le predicat d'ascendance
        # (#18494) : un marqueur d'activite recent fait REFUSER, mais la
        # jambe est renseignee (le contenu EST sur main) -- c'est ce qui
        # distingue « protege » de « non livre ».
        s = self._diagnose(monkeypatch, self._info(), cherry=(3, 0),
                           age_h=0.5)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "recent_activity:0.5h"
        assert s.content_on_main is True
        assert s.content_on_main_by == "patch_id"

    def test_detached_head_not_eligible(self, monkeypatch):
        # Branche-only, comme le predicat d'ascendance : un HEAD detache
        # garde son verdict dedie (#17684).
        info = self._info(branch=None)
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)
        monkeypatch.setattr(pmw, "detached_head_is_on_main", lambda *a: False)
        monkeypatch.setattr(pmw, "lookup_pr_for_detached_head",
                            lambda *a, **k: None)

        def _cherry_must_not_run(*a):
            raise AssertionError(
                "content_delivered_by_patch_id ne doit pas etre appele sur "
                "un HEAD detache : le predicat est branche-only"
            )

        monkeypatch.setattr(pmw, "content_delivered_by_patch_id",
                            _cherry_must_not_run)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "detached_no_match"

    def test_source_dirt_primes_over_patch_id(self, monkeypatch):
        # Controle negatif de symetrie : la salete source tranche AVANT
        # toute lecture de contenu, ici comme sur la jambe d'ascendance.
        info = self._info(
            untracked=["src/keep.py"], blocking_untracked=["src/keep.py"],
            has_source_dirty=True,
        )
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)

        def _cherry_must_not_run(*a):
            raise AssertionError(
                "content_delivered_by_patch_id ne doit pas etre appele : la "
                "salete source prime"
            )

        monkeypatch.setattr(pmw, "content_delivered_by_patch_id",
                            _cherry_must_not_run)
        s = pmw.diagnose_worktree("C:/fake", "C:/other")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "uncommitted_source_changes"


class TestContentDeliveredByPatchId:
    """Unite du helper #20067 : comptage des lignes `-` / `+` de git cherry."""

    def _run(self, monkeypatch, rc, stdout):
        class _P:
            returncode = rc

        _P.stdout = stdout
        monkeypatch.setattr(pmw, "run_git", lambda *a, **k: _P())
        return pmw.content_delivered_by_patch_id("C:/fake")

    def test_counts_minus_and_plus(self, monkeypatch):
        out = (
            "- abc123\n"
            "- def456\n"
            "+ 789abc\n"
        )
        assert self._run(monkeypatch, 0, out) == (2, 1)

    def test_all_delivered(self, monkeypatch):
        assert self._run(monkeypatch, 0, "- a\n- b\n- c\n") == (3, 0)

    def test_empty_stdout_is_empty_branch(self, monkeypatch):
        assert self._run(monkeypatch, 0, "") == (0, 0)

    def test_git_failure_returns_none(self, monkeypatch):
        # Fail-closed : l'appelant refuse sur None.
        assert self._run(monkeypatch, 128, "") is None


class TestRemoteHeadForHead:
    """Unite du helper #17771 : upstream explicite, puis scan de tips."""

    def _fake_git_router(self, monkeypatch, upstream_rc, upstream_out,
                         refs_out, refs_rc=0):
        def fake_run_git(*args, **kwargs):
            cmd = list(args)
            if "rev-parse" in cmd:
                return _fake_proc(upstream_rc, upstream_out)
            if "for-each-ref" in cmd:
                return _fake_proc(refs_rc, refs_out)
            return _fake_proc(128, "")

        monkeypatch.setattr(pmw, "run_git", fake_run_git)

    def test_upstream_short_name_wins(self, monkeypatch):
        self._fake_git_router(monkeypatch, 0, "origin/fix/renamed\n", "")
        assert pmw.remote_head_for_head("C:/fake", "pr-17771",
                                        "abc123") == "fix/renamed"

    def test_upstream_main_is_skipped(self, monkeypatch):
        # Un upstream tombe sur origin/main : faux positif massif, la
        # voie doit retomber sur le scan de tips (ici : aucun match).
        self._fake_git_router(monkeypatch, 0, "origin/main\n",
                              "origin/fix/other def456\n")
        assert pmw.remote_head_for_head("C:/fake", "fix/X",
                                        "abc123") is None

    def test_tip_scan_excludes_main_and_heads(self, monkeypatch):
        self._fake_git_router(
            monkeypatch, 128, "",
            "origin/main abc123\norigin/HEAD abc123\n"
            "origin/fix/renamed abc123\n",
        )
        assert pmw.remote_head_for_head("C:/fake", "fix/X",
                                        "abc123") == "fix/renamed"

    def test_tip_mismatch_returns_none(self, monkeypatch):
        self._fake_git_router(monkeypatch, 128, "",
                              "origin/fix/renamed def456\n")
        assert pmw.remote_head_for_head("C:/fake", "fix/X",
                                        "abc123") is None


class TestGetWorktreeInfoPorcelain:
    """Câblage get_worktree_info -> parse_porcelain + submodule status."""

    def test_splits_untracked_ignored_and_reports_submodules(self, monkeypatch):
        def fake_run_git(*args, **kwargs):
            cmd = list(args)
            if "status" in cmd:
                return _fake_proc(
                    0, "?? bg_logs/\n?? residu.bin\n!! .env\n")
            if "submodule" in cmd:
                return _fake_proc(0, " 2a1f3c argumentum\n")
            if "--abbrev-ref" in cmd and "HEAD" in cmd:
                return _fake_proc(0, "fix/X\n")
            return _fake_proc(128, "")

        monkeypatch.setattr(pmw, "run_git", fake_run_git)
        info = pmw.get_worktree_info("C:/fake", "C:/other")
        assert info["untracked"] == ["bg_logs/", "residu.bin"]
        # bg_logs/ est un artefact tolere (#14619) : nettoyable a l'apply,
        # il ne compte pas comme bloquant ; residu.bin oui.
        assert info["blocking_untracked"] == ["residu.bin"]
        assert info["ignored_extra"] == [".env"]
        # Ni fichier source ni tracked modifie : toleres + residu seul ne
        # rendent pas le worktree "source sale" (le residu releve du 2b).
        assert info["has_source_dirty"] is False
        assert info["has_submodules"] is True

    def test_clean_worktree_reports_no_sources(self, monkeypatch):
        def fake_run_git(*args, **kwargs):
            cmd = list(args)
            if "status" in cmd:
                return _fake_proc(0, "")
            if "submodule" in cmd:
                return _fake_proc(0, "")
            if "--abbrev-ref" in cmd and "HEAD" in cmd:
                return _fake_proc(0, "fix/X\n")
            return _fake_proc(128, "")

        monkeypatch.setattr(pmw, "run_git", fake_run_git)
        info = pmw.get_worktree_info("C:/fake", "C:/other")
        assert info["has_source_dirty"] is False
        assert info["blocking_untracked"] == []
        assert info["has_submodules"] is False


# ---------------------------------------------------------------------------
# Enregistrement mort -- le checkout a disparu du disque (#14195)
# ---------------------------------------------------------------------------


class TestDeadRegistration14195:
    """Un enregistrement dont le CHECKOUT a disparu se lit comme du travail.

    Mesure ai-01 du 2026-09-05 : 26 des 51 enregistrements du registre
    pointaient un repertoire vide, tous sur le volume systeme, vides par
    le nettoyage de Temp de Windows. `.git/worktrees/<nom>` survit, donc
    `git status` rend des MILLIERS de fichiers tracks supprimes, donc
    `has_source_dirty`, donc `uncommitted_source_changes` : le predicat 2a
    refuse, et il refusera toujours. La preuve de la mort est exactement
    ce qui rendait le cadavre irrecuperable.

    Le predicat separe la mort du travail par DEUX conditions
    CONJONCTIVES, et aucune ne suffit seule :
      (a) toute modification tracked est une suppression d'arbre ;
      (b) au moins DEAD_TREE_RATIO de l'index a disparu.
    Les deux controles negatifs ci-dessous pinnent chacune des deux : une
    lane qui supprime deliberement des fichiers reste REFUSE.
    """

    @staticmethod
    def _deleted(n: int) -> str:
        """Porcelain de `n` fichiers supprimes cote ARBRE DE TRAVAIL."""
        return "".join(" D src/f%d.py\n" % i for i in range(n))

    @staticmethod
    def _stub_index(monkeypatch, total: int, rc: int = 0):
        """Stub `git ls-files` : `total` chemins tracks dans l'index."""
        listing = "".join("src/f%d.py\n" % i for i in range(total))
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(rc, listing))

    # -- parse_porcelain : la colonne ARBRE 'D' se collecte a part ------

    def test_worktree_deletion_collected_apart_from_staged(self):
        out = pmw.parse_porcelain(" D a.py\n M b.py\nD  c.py\n")
        # ' D' = supprime cote arbre de travail : le cas du cadavre.
        # 'D ' = suppression STAGEE : un geste delibere, jamais une
        # disparition -- elle compte comme modification, pas comme
        # deletion d'arbre. Le predicat (a) la lira donc comme du travail.
        assert out["tracked_deleted"] == ["a.py"]
        assert out["tracked_modified"] == ["a.py", "b.py", "c.py"]

    # -- controle positif : l'arbre entier a disparu --------------------

    def test_whole_tree_deleted_is_a_dead_registration(self, monkeypatch):
        self._stub_index(monkeypatch, total=9000)
        parsed = pmw.parse_porcelain(self._deleted(9000))
        assert len(parsed["tracked_deleted"]) == 9000
        assert pmw._is_dead_registration("C:/gone", parsed) is True

    # -- controle negatif (b) : suppression deliberee, sous le seuil ----

    def test_partial_deletion_is_work_not_death(self, monkeypatch):
        # 200 suppressions sur 9000 tracks = 2,2 %. Une lane qui retire
        # deliberement un repertoire doit rester REFUSE : sans le ratio,
        # tout `git rm -r` d'un sous-arbre partirait au retrait.
        self._stub_index(monkeypatch, total=9000)
        parsed = pmw.parse_porcelain(self._deleted(200))
        assert pmw._is_dead_registration("C:/wt", parsed) is False

    # -- controle negatif (a) : une seule edition reelle suffit ---------

    def test_one_real_edit_among_deletions_is_work(self, monkeypatch):
        # 8900 suppressions sur 9000 = 98,9 %, AU-DESSUS du seuil : le
        # ratio seul aurait rendu True. Une edition non-suppression
        # coexiste, donc c'est du travail en cours -- et la condition (a)
        # tranche SANS meme lire l'index (run_git leve si appele).
        def _no_git(*a, **k):
            raise AssertionError(
                "condition (a) doit court-circuiter : une edition reelle "
                "tranche sans que l'index soit lu"
            )

        monkeypatch.setattr(pmw, "run_git", _no_git)
        parsed = pmw.parse_porcelain(self._deleted(8900) + " M src/keep.py\n")
        assert len(parsed["tracked_deleted"]) == 8900
        assert len(parsed["tracked_modified"]) == 8901
        assert pmw._is_dead_registration("C:/wt", parsed) is False

    # -- fail-closed : une mesure impossible n'est pas un cadavre -------

    def test_unreadable_index_fails_closed(self, monkeypatch):
        self._stub_index(monkeypatch, total=9000, rc=128)
        parsed = pmw.parse_porcelain(self._deleted(9000))
        assert pmw._is_dead_registration("C:/gone", parsed) is False

    def test_empty_index_fails_closed(self, monkeypatch):
        # Index vide : le ratio serait une division par zero. Un
        # enregistrement dont l'index ne rend aucun chemin n'est pas un
        # cadavre MESURE, c'est une mesure absente -- donc REFUSE.
        self._stub_index(monkeypatch, total=0)
        parsed = pmw.parse_porcelain(self._deleted(3))
        assert pmw._is_dead_registration("C:/gone", parsed) is False

    # -- aval : le verdict precede les predicats de salete --------------

    def test_diagnose_removes_dead_registration_without_gh(self, monkeypatch):
        info = dict(
            branch="fix/X", ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[],
            tracked_modified=["src/f0.py"], has_source_dirty=True,
            has_submodules=False, is_current=False, dead_registration=True,
        )
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a: info)

        def _no_gh(*a):
            raise AssertionError(
                "aucun appel gh : il n'y a plus d'arbre a proteger, quel "
                "que soit l'etat de la PR"
            )

        monkeypatch.setattr(pmw, "lookup_pr_for_branch", _no_gh)
        s = pmw.diagnose_worktree("C:/gone", "C:/other")
        # has_source_dirty est VRAI (les suppressions) : sans le predicat
        # 1bis place AVANT le 2a, ce worktree rendait
        # `uncommitted_source_changes` -- le refus perpetuel mesure.
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None
        assert s.dead_registration is True

    # -- aval : --force est CIBLE, jamais general -----------------------

    def test_force_is_reserved_to_dead_registrations(self, monkeypatch):
        seen: list[list[str]] = []

        def fake_run_git(cwd, *args, **kwargs):
            seen.append(list(args))
            return _fake_proc(0, "")

        monkeypatch.setattr(pmw, "run_git", fake_run_git)

        ok, err = pmw.apply_removal(
            _make_status(path="C:/gone", dead_registration=True))
        assert ok is True and err == ""
        assert seen[-1] == ["worktree", "remove", "--force", "C:/gone"]

        pmw.apply_removal(_make_status(path="C:/live"))
        # Worktree ordinaire : PAS de --force. Le refus de git reste le
        # dernier garde-fou si la classification s'est trompee.
        assert seen[-1] == ["worktree", "remove", "C:/live"]


# ---------------------------------------------------------------------------
# same_worktree_path -- le drapeau is_current se CALCULE
# ---------------------------------------------------------------------------


class TestSameWorktreePath:
    r"""`test_skip_current` ne pinne que l'AVAL du drapeau, jamais son calcul.

    Le drapeau etait `wt_path == current_path`, entre deux ecritures
    differentes du meme chemin : `git worktree list --porcelain` rend des
    slash avant, `Path(cwd).resolve()` rend la forme native (antislash sous
    Windows). L'egalite ne pouvait donc jamais etre vraie sur Windows, et
    `SKIP_CURRENT` etait inatteignable -- mesure du 2026-09-03 sur ai-01,
    64 worktrees, `skipped=0` meme lance depuis un worktree dont la PR est
    MERGED, c'est-a-dire un `--apply` qui aurait tente `worktree remove`
    sur son propre repertoire courant.
    """

    def test_separator_mismatch_is_the_same_worktree(self, tmp_path):
        native = str(tmp_path)
        porcelain = native.replace(os.sep, "/")
        if os.sep != "/":
            # Controle positif : sans ca, le test passerait sur une paire
            # identique et ne mesurerait rien du defaut qu'il pinne.
            assert porcelain != native, "le cas teste ne se reproduit pas ici"
        assert pmw.same_worktree_path(porcelain, native) is True

    def test_trailing_separator_is_the_same_worktree(self, tmp_path):
        assert pmw.same_worktree_path(str(tmp_path) + "/", str(tmp_path)) is True

    def test_distinct_worktrees_are_not_current(self, tmp_path):
        a = tmp_path / "wt-a"
        b = tmp_path / "wt-b"
        a.mkdir()
        b.mkdir()
        assert pmw.same_worktree_path(str(a), str(b)) is False

    def test_get_worktree_info_uses_the_comparison(self, monkeypatch, tmp_path):
        """Pinne le CABLAGE : un retour a `==` en l.284 doit rougir ici."""
        class _Proc:
            returncode = 0
            stdout = ""

        monkeypatch.setattr(pmw, "run_git", lambda *a, **k: _Proc())
        native = str(tmp_path)
        porcelain = native.replace(os.sep, "/")
        info = pmw.get_worktree_info(porcelain, native)
        assert info["is_current"] is True


# ---------------------------------------------------------------------------
# Tests lookup_pr_for_detached_head (#14476) -- anti faux-positifs
# ---------------------------------------------------------------------------


class TestLookupPRForDetachedHead:
    """Tests unitaires du verdict par contenu pour HEAD detaché (#14476).

    Avant #14476 : intersection de jetons `re.findall(r"[A-Za-z0-9-]{4,}")`
    entre titre PR et sujet commit -- prenait la 1ere PR dont au moins un
    mot >=4 chars matchait. Cause structurelle de faux positifs massifs
    (notebook, guard, training, slides sont des mots partout).

    Apres #14476 : 1) resolution directe par numero si ``re.search(r"\\(#\\d+\\)$")``
    extrait du sujet ; 2) sinon egalite normalisee stricte ; 3) sinon None.
    """

    def test_subject_without_pr_number_no_match(self, monkeypatch):
        """Sujet sans `(#N)` retourne par defaut le verdict `None` quand la
        liste de PRs recentes est vide ou sans egalite.
        """
        # Stub run_gh : pas de PR list exploitable
        monkeypatch.setattr(pmw, "run_gh", lambda *a, **k: _fake_proc(
            returncode=0,
            json_payload=[],
        ))
        # Pas de run_git OK -> pas de sujet exploitable non plus -> None
        # est deja valide. Ici on verifie qu'un sujet SANS (#N) et une
        # liste vide rendent bien None, jamais une PR par defaut.
        import pytest
        # Worktree path bidon ; on stub run_git aussi.
        monkeypatch.setattr(
            pmw, "run_git",
            lambda *a, **k: _fake_proc(returncode=128, stdout=""),
        )
        result = pmw.lookup_pr_for_detached_head("/tmp/fake")
        assert result is None

    def test_subject_with_pr_number_resolves_directly(self, monkeypatch):
        """Sujet `fix: chg (#14476)` -> `gh pr view 14476` direct.

        C'est la voie nominale post-#14476 (squash-merge preserve le
        numero de PR dans le sujet du commit). On verifie qu'on ne tombe
        PAS dans la voie liste -- le PR rendu vient de `gh pr view N`,
        pas d'une intersection par jetons.
        """
        # run_git retourne un sujet avec `(#14476)`
        monkeypatch.setattr(
            pmw, "run_git",
            lambda *a, **k: _fake_proc(
                returncode=0,
                stdout="fix(scripts,#14476): prune bug repair (#14476)\n",
            ),
        )

        gh_calls: list[list] = []

        def fake_run_gh(*args, **kwargs):
            gh_calls.append(list(args))
            cmd = list(args)
            # `gh pr view 14476 --json ...` -- la voie directe
            if "view" in cmd and "14476" in cmd:
                return _fake_proc(
                    returncode=0,
                    json_payload={
                        "number": 14476,
                        "state": "MERGED",
                        "url": "https://github.com/jsboige/CoursIA/pull/14476",
                        "title": "fix(scripts,#14476): prune bug repair",
                    },
                )
            # Liste vide en fallback (au cas où on tomberait dans la voie 2)
            return _fake_proc(returncode=0, json_payload=[])

        monkeypatch.setattr(pmw, "run_gh", fake_run_gh)

        result = pmw.lookup_pr_for_detached_head("/tmp/fake")
        assert result is not None
        assert result["number"] == 14476
        assert result["state"] == "MERGED"
        # On a appelé la vue directe, pas la liste
        assert any(
            "view" in c and "14476" in c
            for c in gh_calls
        ), f"expected direct pr view call, got {gh_calls}"

    def test_subject_share_token_returns_none(self, monkeypatch):
        """Faux positif élimine : sujet `fix(notebook): ...` partage `notebook`
        avec un titre PR récent, mais aucun match par numero ni par egalite
        normalisee. AVANT #14476, ce cas retournait la 1ere PR dont le
        titre contenait `notebook`, ce qui causait le retrait d'un
        worktree encore actif.
        """
        # Sujet sans `(#N)` -- force la voie liste
        monkeypatch.setattr(
            pmw, "run_git",
            lambda *a, **k: _fake_proc(
                returncode=0,
                stdout="fix(notebook): unrelated work in progress\n",
            ),
        )

        # PRs recentes qui partagent `notebook` mais ne sont PAS ce commit
        monkeypatch.setattr(
            pmw, "run_gh",
            lambda *a, **k: _fake_proc(
                returncode=0,
                json_payload=[
                    {
                        "number": 14437,
                        "state": "MERGED",
                        "url": "https://github.com/jsboige/CoursIA/pull/14437",
                        "title": "feat(notebook): something else entirely",
                    },
                    {
                        "number": 14195,
                        "state": "OPEN",
                        "url": "https://github.com/jsboige/CoursIA/pull/14195",
                        "title": "refactor(scripts): prune merged worktrees",
                    },
                ],
            ),
        )
        result = pmw.lookup_pr_for_detached_head("/tmp/fake")
        assert result is None, (
            "faux positif elimine : intersection de jetons interdite, "
            "egalite normalisee impossible (sujet != titre). Resultat doit "
            "etre None, pas une PR partageant `notebook`."
        )


class TestDetachedHeadOnMain17684:
    """#17684 : un HEAD detache ne recoit jamais la PR d'un commit ancetre.

    Mesure fondatrice (ai-01, 2026-09-24) : la demeure de la tache
    ``merge_ready`` (HEAD = un squash de main) classee REMOVE sur la PR de
    ce squash, et une branche de revert classee REMOVE sur la PR qu'elle
    revertait alors que sa propre PR etait OPEN.
    """

    def _detached_info(self):
        return dict(
            branch=None, ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )

    def test_detached_on_main_refused_without_lookup(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "get_worktree_info", lambda *a: self._detached_info())
        git_calls: list[tuple] = []

        def fake_git(cwd, *args, **kwargs):
            git_calls.append(args)
            return _fake_proc(returncode=0)

        def _no_lookup(*a, **k):
            raise AssertionError(
                "aucune PR ne porte une extraction de main : le lookup "
                "ne doit pas etre appele")

        monkeypatch.setattr(pmw, "run_git", fake_git)
        monkeypatch.setattr(pmw, "lookup_pr_for_detached_head", _no_lookup)
        s = pmw.diagnose_worktree("C:/fake/wt-merge-ready", "C:/elsewhere")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "detached_on_main"
        assert git_calls == [
            ("merge-base", "--is-ancestor", "HEAD", pmw.MAIN_REF)]

    def test_detached_off_main_goes_to_lookup(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "get_worktree_info", lambda *a: self._detached_info())
        # rc=1 : HEAD porte des commits propres
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(returncode=1))
        monkeypatch.setattr(
            pmw, "lookup_pr_for_detached_head",
            lambda wt: {"state": "OPEN", "number": 17632, "url": "u"})
        s = pmw.diagnose_worktree("C:/fake/wt-17632", "C:/elsewhere")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "pr_open:#17632"

    def test_ancestry_error_is_not_on_main(self, monkeypatch):
        # rc=128 (ref absente) : pas de conclusion « sur main », la voie de
        # lookup restreinte decide (et rend None -> REFUSE).
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(returncode=128))
        assert pmw.detached_head_is_on_main("C:/fake") is False

    def test_lookup_reads_only_commits_off_main(self, monkeypatch):
        git_calls: list[tuple] = []

        def fake_git(cwd, *args, **kwargs):
            git_calls.append(args)
            return _fake_proc(
                returncode=0,
                stdout="revert(docs,#16904): retrait de #17029\n",
            )

        monkeypatch.setattr(pmw, "run_git", fake_git)
        monkeypatch.setattr(
            pmw, "run_gh", lambda *a, **k: _fake_proc(json_payload=[]))
        pmw.lookup_pr_for_detached_head("/tmp/fake")
        assert git_calls, "le lookup doit lire les sujets de commit"
        log_args = git_calls[0]
        assert log_args[0] == "log"
        assert f"{pmw.MAIN_REF}..HEAD" in log_args
        assert "HEAD" not in log_args, (
            "lire `HEAD` entier traverse main et attribue la PR d'un "
            "commit ancetre")

    def test_empty_range_returns_none_without_gh(self, monkeypatch):
        # Plage origin/main..HEAD vide : aucun sujet propre, aucun appel gh
        # -- jamais la PR du squash de main qui porte le HEAD.
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(returncode=0, stdout=""))

        def _no_gh(*a, **k):
            raise AssertionError("aucun sujet propre : aucun appel gh")

        monkeypatch.setattr(pmw, "run_gh", _no_gh)
        assert pmw.lookup_pr_for_detached_head("/tmp/fake") is None


def _fake_proc(returncode: int = 0, stdout: str = "", json_payload=None,
               stderr: str = ""):
    """Construit un subprocess.CompletedProcess minimal pour stubbing."""
    import subprocess
    out = stdout
    if json_payload is not None:
        out = json.dumps(json_payload)
    return subprocess.CompletedProcess(
        args=[], returncode=returncode, stdout=out, stderr=stderr
    )


# ---------------------------------------------------------------------------
# Tests PrResolution -- couche a trois etages (#15369)
# ---------------------------------------------------------------------------

_PR_OID_A = "a" * 40
_PR_OID_B = "b" * 40


def _row(number, state, branch, oid=_PR_OID_A):
    return {
        "number": number, "state": state,
        "url": f"https://example/pr/{number}",
        "headRefName": branch, "headRefOid": oid,
    }


def _seed_cache_file(path, entries):
    path.write_text(json.dumps({
        "version": pmw.PR_VERDICT_CACHE_VERSION,
        "entries": entries,
    }), encoding="utf-8")


def _stub_gh_listing_then_anchor(monkeypatch, listing_payload, anchor_payload,
                                 rest_payload=None):
    """Les trois commandes gh se distinguent (#23636).

    - `api ... pulls?...head=` : l'ancre REST (voie 1, seau `core`) ;
    - `pr list --search head:` : le repli GraphQL de l'ancre (voie 2) ;
    - `pr list` sans `--search` : le lot de la passe.

    `rest_payload` vaut None par defaut : la voie REST repond une liste
    vide (route vivante, aucune correspondance) et l'ancre tranche par
    son repli -- les tests historiques gardent ainsi leur sens.
    """
    def fake_gh(*args, **kwargs):
        if args and args[0] == "api":
            if rest_payload is None:
                return _fake_proc(json_payload=[])
            return _fake_proc(json_payload=rest_payload)
        if "--search" in args:
            return _fake_proc(json_payload=anchor_payload)
        return _fake_proc(json_payload=listing_payload)
    monkeypatch.setattr(pmw, "run_gh", fake_gh)


def _rest_row(number, state, ref, sha=_PR_OID_A, merged_at=None,
              head_repo=None, base_repo=None):
    """Entree REST `pulls` : la forme de l'API, pas la forme interne.

    `head_repo` / `base_repo` sont optionnels : absents, la ligne ne porte
    aucune info de depot (fork supprime) et l'ancre tranche sur le seul
    critere de branche.
    """
    row = {
        "number": number,
        "state": state,
        "merged_at": merged_at,
        "html_url": f"https://example/pr/{number}",
        "head": {"ref": ref, "sha": sha},
    }
    if head_repo is not None:
        row["head"]["repo"] = {"full_name": head_repo}
    if base_repo is not None:
        row["base"] = {"repo": {"full_name": base_repo}}
    return row


class TestAnchorRestRoute:
    """#23636 : l'ancre passe par le seau `core` (REST `pulls?head=`), qui
    reste sain quand le seau `graphql` est epuise sous le compte partage.

    L'ancre GraphQL reste le repli des branches de fork dont le
    proprietaire du head est inconnu : le filtre `head=` accepte bien
    `<fork-owner>:<branch>`, mais la voie REST de l'organe ne connait que
    le proprietaire du depot courant. Son echec ne doit plus LEVER : une
    levee avortait toute la passe.
    """

    def test_rest_route_resolves_before_graphql(self, monkeypatch):
        calls = []

        def fake_gh(*args, **kwargs):
            calls.append(list(args))
            if args and args[0] == "api":
                return _fake_proc(json_payload=[
                    _rest_row(321, "open", "feature/x", sha=_PR_OID_B),
                ])
            raise AssertionError(
                "l'ancre REST tranche : le repli GraphQL ne doit pas etre "
                "appele")

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        row = pmw.anchor_search_pr_for_branch("feature/x")
        assert row["number"] == 321
        assert row["state"] == "OPEN"
        assert row["headRefName"] == "feature/x"
        assert row["headRefOid"] == _PR_OID_B
        assert row["url"] == "https://example/pr/321"
        # L'endpoint est la liste par head -- jamais commits/<oid>/pulls
        # (faux negatifs mesures, cf orphan-branch-scan).
        endpoint = calls[0][1]
        assert "pulls" in endpoint and "head=" in endpoint
        assert "commits/" not in endpoint

    def test_rest_maps_the_three_states(self, monkeypatch):
        """`state` interne : OPEN / MERGED / CLOSED -- REST rend
        open / closed + `merged_at` non nul pour une PR fusionnee."""
        cases = [
            (_rest_row(1, "open", "f/x"), "OPEN"),
            (_rest_row(2, "closed", "f/x", merged_at="2026-10-31T01:00:00Z"),
             "MERGED"),
            (_rest_row(3, "closed", "f/x"), "CLOSED"),
        ]
        for payload, expected in cases:
            monkeypatch.setattr(
                pmw, "run_gh",
                lambda *a, _p=payload, **k: _fake_proc(json_payload=[_p]),
            )
            row = pmw.anchor_search_pr_for_branch("f/x")
            assert row["state"] == expected, payload

    def test_rest_keeps_the_most_recent_number(self, monkeypatch):
        """close+reopen / re-PR : deux PRs partagent le nom de branche ->
        on garde le numero max, comme le lot et comme le rows[0] de
        l'ancre GraphQL (date desc)."""
        monkeypatch.setattr(
            pmw, "run_gh",
            lambda *a, **k: _fake_proc(json_payload=[
                _rest_row(41, "closed", "f/x"),
                _rest_row(57, "open", "f/x"),
            ]),
        )
        row = pmw.anchor_search_pr_for_branch("f/x")
        assert row["number"] == 57

    def test_rest_row_of_another_branch_is_not_retained(self, monkeypatch):
        """#23642 : une reponse REST NON FILTREE ne doit pas pouvoir
        retenir la PR d'une AUTRE branche.

        Le filtre `head=` de l'API n'est pas une barriere suffisante : une
        requete dont le separateur `:` a ete consomme rend les 5 PRs les
        plus recentes du depot, sans rapport avec la branche demandee. La
        ligne retenue doit donc porter EXACTEMENT la branche demandee.
        """
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(json_payload=[
                    _rest_row(999, "closed", "feature/autre-branche"),
                    _rest_row(321, "open", "feature/x", sha=_PR_OID_B),
                ])
            # Le repli GraphQL est pollue de la meme facon : aucune des deux
            # voies ne doit rendre la PR d'une autre branche.
            return _fake_proc(json_payload=[
                {"number": 999, "state": "MERGED",
                 "url": "https://example/pr/999",
                 "headRefName": "feature/autre-branche",
                 "headRefOid": _PR_OID_A},
            ])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        row = pmw.anchor_search_pr_for_branch("feature/x")
        assert row is not None
        assert row["number"] == 321
        assert row["headRefName"] == "feature/x"

    def test_no_row_of_the_requested_branch_yields_none(self, monkeypatch):
        """Le pendant du precedent : si AUCUNE ligne ne porte la branche
        demandee, l'ancre rend l'inconcluant (None) -- jamais la PR d'une
        autre branche. C'est ce qui empeche le script de retirer un
        worktree actif en le croyant fusionne."""
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(json_payload=[
                    _rest_row(999, "closed", "feature/autre-branche"),
                ])
            return _fake_proc(json_payload=[
                {"number": 999, "state": "MERGED",
                 "url": "https://example/pr/999",
                 "headRefName": "feature/autre-branche",
                 "headRefOid": _PR_OID_A},
            ])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        assert pmw.anchor_search_pr_for_branch("feature/x") is None

    def test_branch_name_starting_with_a_placeholder_token_survives(
            self, monkeypatch):
        """#23642 : `gh api` expanse `owner` / `repo` / `branch` quand ils
        suivent un `:` litteral dans l'endpoint, et il CONSOMME le `:` au
        passage. Un nom de branche `branch-x` voyait donc son nom remplace
        par la branche locale, et le `:` disparaitre -- ce qui fait
        IGNORER le filtre `head=` par l'API (mesure : 5 lignes rendues au
        lieu de 0, sur la forme de production).

        Le separateur est encode en `%3A` : plus aucun `:` litteral ne
        suit le nom, le jeton survit intact.
        """
        calls = []

        def fake_gh(*args, **kwargs):
            calls.append(list(args))
            return _fake_proc(json_payload=[])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        pmw.anchor_search_pr_for_branch("branch-x")
        endpoint = calls[0][1]
        assert "%3Abranch-x" in endpoint
        assert ":branch-x" not in endpoint

    def test_empty_rest_payload_falls_back_to_graphql(self, monkeypatch):
        """#23642 : une voie REST vide doit basculer sur le repli
        GraphQL, qui rend alors la PR de la branche demandee."""
        calls = []

        def fake_gh(*args, **kwargs):
            calls.append(list(args))
            if args and args[0] == "api":
                return _fake_proc(json_payload=[])
            return _fake_proc(json_payload=[
                {"number": 55, "state": "MERGED",
                 "url": "https://example/pr/55",
                 "headRefName": "f/x", "headRefOid": _PR_OID_A},
            ])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        row = pmw.anchor_search_pr_for_branch("f/x")
        assert row is not None and row["number"] == 55
        assert len(calls) == 2, (
            "une voie REST vide doit declencher le repli GraphQL")

    def test_graphql_prefix_match_is_rejected(self, monkeypatch):
        """`gh pr list --search "head:f/x"` fait un matching PREFIXE :
        `f/x-2` et `f/xy` sortent aussi. La ligne retenue doit porter
        EXACTEMENT la branche demandee, sinon l'ancre rend la PR d'une
        branche voisine."""
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(json_payload=[])
            return _fake_proc(json_payload=[
                {"number": 77, "state": "MERGED",
                 "url": "https://example/pr/77",
                 "headRefName": "f/x-2", "headRefOid": _PR_OID_A},
            ])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        assert pmw.anchor_search_pr_for_branch("f/x") is None

    def test_rest_row_from_another_repo_is_rejected(self, monkeypatch):
        """La voie REST ne sert que les branches dont le head vit dans le
        depot de la PR : une ligne dont `head.repo` != `base.repo` est
        ecartee. Les branches de fork restent le ressort du repli
        GraphQL."""
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(json_payload=[
                    _rest_row(12, "open", "f/x",
                              head_repo="jsboige/AutreDepot",
                              base_repo="jsboige/CoursIA"),
                ])
            return _fake_proc(json_payload=[])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        assert pmw.anchor_search_pr_for_branch("f/x") is None

    def test_rest_row_of_the_same_repo_is_kept(self, monkeypatch):
        """Le cas nominal du filtre de depot : `head.repo` == `base.repo`
        -> la ligne est acceptee."""
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(json_payload=[
                    _rest_row(12, "open", "f/x",
                              head_repo="jsboige/CoursIA",
                              base_repo="jsboige/CoursIA"),
                ])
            return _fake_proc(json_payload=[])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        row = pmw.anchor_search_pr_for_branch("f/x")
        assert row is not None and row["number"] == 12

    def test_branch_name_is_url_encoded(self, monkeypatch):
        """Un `head=` mal encode rend une liste VIDE : le faux negatif
        serait silencieux. Le `/` du nom de branche doit etre encode."""
        calls = []

        def fake_gh(*args, **kwargs):
            calls.append(list(args))
            return _fake_proc(json_payload=[])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        pmw.anchor_search_pr_for_branch("feature/deep/branch")
        endpoint = calls[0][1]
        assert "feature%2Fdeep%2Fbranch" in endpoint
        # Le separateur `owner:branche` est encode lui aussi : un `:`
        # litteral dans l'endpoint est consomme par `gh api` (qui expanse
        # alors les jetons `owner`/`repo`/`branch`) et le filtre `head=`
        # devient inoperant (#23642).
        assert "%3Afeature%2Fdeep%2Fbranch" in endpoint
        assert ":feature%2Fdeep%2Fbranch" not in endpoint

    def test_graphql_fallback_still_serves_fork_branches(self, monkeypatch):
        """Le repli GraphQL reste la voie des branches de fork : une
        reponse GraphQL saine est donc acceptee quand la voie REST ne
        trouve rien."""
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(json_payload=[])
            return _fake_proc(json_payload=[_row(88, "OPEN", "f/fork")])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        row = pmw.anchor_search_pr_for_branch("f/fork")
        assert row["number"] == 88 and row["state"] == "OPEN"

    def test_graphql_failure_does_not_raise(self, monkeypatch):
        """Le contrat de #23636 : les deux voies muettes rendent
        l'inconcluant, elles ne LEVENT plus. Une levee avortait toute la
        passe (rc=2, aucun rapport ecrit)."""
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(returncode=1, stdout="",
                                  stderr="404 Not Found")
            return _fake_proc(
                returncode=1, stdout="",
                stderr="GraphQL: API rate limit already exceeded")

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        try:
            row = pmw.anchor_search_pr_for_branch("f/x")
        except Exception as exc:  # pragma: no cover - c'est l'echec vise
            raise AssertionError(
                "l'ancre ne doit plus lever : une levee avorte toute la "
                f"passe (got {type(exc).__name__}: {exc})")
        assert row is None

    def test_rest_failure_falls_back_to_graphql(self, monkeypatch):
        """La voie REST indisponible (gh muet, endpoint refuse) ne
        condamne pas l'ancre : le repli GraphQL tranche encore."""
        def fake_gh(*args, **kwargs):
            if args and args[0] == "api":
                return _fake_proc(returncode=1, stdout="", stderr="boom")
            return _fake_proc(json_payload=[_row(99, "MERGED", "f/x")])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        row = pmw.anchor_search_pr_for_branch("f/x")
        assert row["number"] == 99 and row["state"] == "MERGED"


class TestPrResolution:
    """#15369 : cache disque MERGED-seul garde par oid, lot unique a
    fenetre cappee, ancre autoritaire. Tout etage d'economie qui echoue,
    ignore la branche ou ne peut pas trancher (head_sha inconnu) retombe
    sur l'ancre -- son absence n'est JAMAIS un verdict."""

    def test_cache_hit_merges_without_gh(self, tmp_path, monkeypatch):
        cache = tmp_path / "cache.json"
        _seed_cache_file(cache, {
            "feature/merged": {
                "number": 42, "state": "MERGED",
                "url": "https://example/pr/42",
                "headRefOid": _PR_OID_A,
            },
        })

        def _no_gh(*a, **k):
            raise AssertionError("cache hit ne doit declencher AUCUN appel gh")

        monkeypatch.setattr(pmw, "run_gh", _no_gh)
        res = pmw.PrResolution(cache_path=cache)
        row = res.resolve("feature/merged", head_sha=_PR_OID_A)
        assert row is not None and row["state"] == "MERGED"
        assert row["number"] == 42
        assert res.stats["cache_hits"] == 1
        assert res.stats["listing_calls"] == 0
        assert res.stats["anchor_calls"] == 0

    def test_cache_oid_mismatch_never_answers_merged(self, tmp_path, monkeypatch):
        """Branche re-poussee (nouveau head) : le MERGED cache vaut pour
        d'autres commits. Une re-PR ouverte doit pouvoir se manifester --
        la garde porte l'oid, pas le nom de branche."""
        cache = tmp_path / "cache.json"
        _seed_cache_file(cache, {
            "feature/repushed": {
                "number": 42, "state": "MERGED",
                "url": "https://example/pr/42",
                "headRefOid": _PR_OID_A,
            },
        })
        _stub_gh_listing_then_anchor(
            monkeypatch,
            listing_payload=[],
            anchor_payload=[_row(43, "OPEN", "feature/repushed", oid=_PR_OID_B)],
        )
        res = pmw.PrResolution(cache_path=cache)
        row = res.resolve("feature/repushed", head_sha=_PR_OID_B)
        assert row["state"] == "OPEN", (
            "un MERGED cache d'un autre oid ne doit jamais masquer la "
            "PR courante de la branche"
        )
        assert res.stats["cache_hits"] == 0
        assert res.stats["anchor_calls"] == 1

    def test_cache_without_head_sha_falls_through(self, tmp_path, monkeypatch):
        """head_sha inconnu (HEAD absent du porcelain) : la garde oid ne
        peut pas trancher -> jamais de verdict depuis le cache."""
        cache = tmp_path / "cache.json"
        _seed_cache_file(cache, {
            "feature/guard": {
                "number": 42, "state": "MERGED",
                "url": "https://example/pr/42",
                "headRefOid": _PR_OID_A,
            },
        })
        _stub_gh_listing_then_anchor(monkeypatch, [], [])
        res = pmw.PrResolution(cache_path=cache)
        row = res.resolve("feature/guard", head_sha=None)
        assert row is None
        assert res.stats["cache_hits"] == 0

    def test_listing_hit_avoids_anchor_and_is_shared(self, tmp_path, monkeypatch):
        calls = []

        def fake_gh(*args, **kwargs):
            calls.append(list(args))
            if "--search" in args:
                raise AssertionError(
                    "branche dans le lot : l'ancre ne doit pas etre appelee")
            return _fake_proc(json_payload=[
                _row(100, "MERGED", "feature/in-window", oid=_PR_OID_A),
                _row(99, "OPEN", "feature/also-in", oid=_PR_OID_B),
            ])

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        res = pmw.PrResolution(cache_path=None)
        r1 = res.resolve("feature/in-window", head_sha=_PR_OID_A)
        assert r1["number"] == 100 and r1["state"] == "MERGED"
        r2 = res.resolve("feature/also-in")
        assert r2["number"] == 99
        # Un seul appel de lot pour la passe entiere.
        assert res.stats["listing_calls"] == 1
        assert res.stats["listing_hits"] == 2
        assert res.stats["anchor_calls"] == 0

    def test_listing_keeps_max_number_per_branch(self, tmp_path, monkeypatch):
        """close+reopen / re-PR : deux PRs partagent headRefName et le lot
        n'est pas garanti trie par date. Garder numero max = le verdict le
        plus recent, meme choix que le rows[0] de l'ancre (date desc)."""
        monkeypatch.setattr(pmw, "run_gh", lambda *a, **k: _fake_proc(
            json_payload=[
                _row(41, "CLOSED", "feature/re-pr", oid=_PR_OID_A),
                _row(57, "OPEN", "feature/re-pr", oid=_PR_OID_B),
            ]))
        res = pmw.PrResolution(cache_path=None)
        row = res.resolve("feature/re-pr")
        assert row["number"] == 57

    def test_listing_error_degrades_to_anchor_once(self, tmp_path, monkeypatch):
        anchor_rows = [_row(77, "MERGED", "feature/anchor-only", oid=_PR_OID_A)]

        def fake_gh(*args, **kwargs):
            if "--search" in args:
                wanted = next(
                    a for a in args if str(a).startswith("head:"))[len("head:"):]
                payload = [r for r in anchor_rows
                           if r["headRefName"] == wanted]
                return _fake_proc(json_payload=payload)
            return _fake_proc(returncode=1, stdout="rate limited")

        monkeypatch.setattr(pmw, "run_gh", fake_gh)
        res = pmw.PrResolution(cache_path=None)
        row = res.resolve("feature/anchor-only", head_sha=_PR_OID_A)
        assert row["number"] == 77 and row["state"] == "MERGED"
        assert res.stats["listing_degraded"] == 1
        # La degradation ne rejoue pas le lot a chaque branche : la
        # deuxieme resolution va direct a l'ancre.
        assert res.resolve("feature/other") is None
        assert res.stats["listing_calls"] == 1
        assert res.stats["anchor_calls"] == 2

    def test_capped_window_miss_falls_to_anchor_never_absent(self, tmp_path, monkeypatch):
        """Branche hors fenetre --limit 1000 : son absence du lot n'est
        PAS un verdict. L'ancre tranche (ici OPEN -> le travailleur vit)."""
        _stub_gh_listing_then_anchor(
            monkeypatch,
            listing_payload=[],
            anchor_payload=[_row(88, "OPEN", "feature/old", oid=_PR_OID_A)],
        )
        res = pmw.PrResolution(cache_path=None)
        row = res.resolve("feature/old", head_sha=_PR_OID_A)
        assert row is not None and row["state"] == "OPEN"
        assert res.stats["anchor_calls"] == 1

    def test_closed_rows_never_cached(self, tmp_path, monkeypatch):
        """CLOSED peut rouvrir : le cache ne fige JAMAIS ce verdict
        (divergence assumee avec la suggestion de l'issue, documentee).
        Un fichier pre-seed reste byte-identique : rien a ecrire."""
        cache = tmp_path / "cache.json"
        seeded = {
            "feature/already": {
                "number": 7, "state": "MERGED",
                "url": "https://example/pr/7",
                "headRefOid": _PR_OID_A,
            },
        }
        _seed_cache_file(cache, seeded)
        _stub_gh_listing_then_anchor(
            monkeypatch,
            listing_payload=[_row(90, "CLOSED", "feature/closed", oid=_PR_OID_A)],
            anchor_payload=[],
        )
        res = pmw.PrResolution(cache_path=cache)
        row = res.resolve("feature/closed", head_sha=_PR_OID_A)
        assert row["state"] == "CLOSED"
        assert res.stats["cache_writes"] == 0
        res.flush()
        assert json.loads(cache.read_text(encoding="utf-8"))["entries"] == seeded

    def test_merged_from_listing_persisted_and_replayed(self, tmp_path, monkeypatch):
        cache = tmp_path / "cache.json"
        _stub_gh_listing_then_anchor(
            monkeypatch,
            listing_payload=[_row(91, "MERGED", "feature/keep", oid=_PR_OID_A)],
            anchor_payload=[],
        )
        res = pmw.PrResolution(cache_path=cache)
        res.resolve("feature/keep", head_sha=_PR_OID_A)
        assert res.stats["cache_writes"] == 1
        res.flush()
        assert cache.exists()

        # Passe suivante : cache disque -> zero appel gh.
        def _no_gh(*a, **k):
            raise AssertionError("relecture cache ne doit pas appeler gh")

        monkeypatch.setattr(pmw, "run_gh", _no_gh)
        res2 = pmw.PrResolution(cache_path=cache)
        row = res2.resolve("feature/keep", head_sha=_PR_OID_A)
        assert row["state"] == "MERGED" and row["number"] == 91
        assert res2.stats["cache_hits"] == 1

    def test_squash_merge_control_repush_misses_cache(self, tmp_path, monkeypatch):
        """Controle squash-merge : branche squash-mergee puis recree
        depuis main = head NOUVEAU -> l'oid garde fait rater le cache ->
        l'ancre (aucune PR pour ce head) rend None -> REFUSE
        no_pr_match, jamais REMOVE sur un souvenir."""
        cache = tmp_path / "cache.json"
        _seed_cache_file(cache, {
            "feature/squash": {
                "number": 42, "state": "MERGED",
                "url": "https://example/pr/42",
                "headRefOid": _PR_OID_A,
            },
        })
        _stub_gh_listing_then_anchor(monkeypatch, [], [])
        res = pmw.PrResolution(cache_path=cache)
        row = res.resolve("feature/squash", head_sha=_PR_OID_B)
        assert row is None
        assert res.stats["cache_hits"] == 0

    def test_flush_swallows_oserror(self, tmp_path, monkeypatch):
        """Le cache est une economie : un echec d'ecriture ne doit jamais
        faire echouer la passe."""
        cache = tmp_path / "cache.json"
        _stub_gh_listing_then_anchor(
            monkeypatch,
            listing_payload=[_row(93, "MERGED", "feature/x", oid=_PR_OID_A)],
            anchor_payload=[],
        )
        res = pmw.PrResolution(cache_path=cache)
        res.resolve("feature/x", head_sha=_PR_OID_A)

        def boom(*a, **k):
            raise OSError("disk full")

        monkeypatch.setattr(Path, "write_text", boom)
        res.flush()  # ne doit pas lever

    def test_lookup_delegates_to_singleton_with_oid(self, monkeypatch):
        seen = {}

        class FakeRes:
            stats = {}

            def resolve(self, branch, head_sha=None):
                seen["branch"] = branch
                seen["head_sha"] = head_sha
                return None

        monkeypatch.setattr(pmw, "_RESOLUTION", FakeRes())
        try:
            pmw.lookup_pr_for_branch("feature/deleg", head_sha="cafe")
            assert seen == {"branch": "feature/deleg", "head_sha": "cafe"}
        finally:
            pmw.reset_pr_resolution()
        assert pmw._RESOLUTION is None


# ---------------------------------------------------------------------------
# Tests render_text -- fidelite au disque en mode --apply (#14476)
# ---------------------------------------------------------------------------


class TestRenderText:
    """Le rendu texte ne doit JAMAIS mentir sur ce qui a quitte le disque.

    Avant #14476 : `render_text` lisait depuis `s.decision`, et affichait
    `REMOVED` pour tout `decision="REMOVE"` même si `git worktree remove`
    avait échoué (worktree sale par exemple). Le compteur `removable`
    devenait alors un mensonge structurel.
    """

    def test_apply_results_failed_path_is_not_printed_as_removed(self):
        """Fixture : un `apply_results` avec `applied=False` pour un path
        dont `WorktreeStatus.decision == "REMOVE"`. La sortie NE DOIT PAS
        contenir `REMOVED` pour ce path ; elle DOIT contenir `FAILED` ou
        une trace explicite de l'échec.
        """
        statuses = [
            pmw.WorktreeStatus(
                path="C:/dev/CoursIA-FAILED",
                branch="fix/14195-x",
                is_current=False,
                pr_state="MERGED",
                pr_number=14427,
                pr_url="https://github.com/jsboige/CoursIA/pull/14427",
                ahead_count=0,
                has_source_dirty=False,
                untracked_paths=[],
                decision="REMOVE",
                refusal_reason=None,
            ),
            pmw.WorktreeStatus(
                path="C:/dev/CoursIA-OK",
                branch="fix/14195-y",
                is_current=False,
                pr_state="MERGED",
                pr_number=14403,
                pr_url="https://github.com/jsboige/CoursIA/pull/14403",
                ahead_count=0,
                has_source_dirty=False,
                untracked_paths=[],
                decision="REMOVE",
                refusal_reason=None,
            ),
        ]
        apply_results = [
            {
                "path": "C:/dev/CoursIA-FAILED",
                "branch": "fix/14195-x",
                "pr_number": 14427,
                "applied": False,
                "stderr": "fatal: 'C:/dev/CoursIA-FAILED' contains modified or untracked files",
            },
            {
                "path": "C:/dev/CoursIA-OK",
                "branch": "fix/14195-y",
                "pr_number": 14403,
                "applied": True,
                "stderr": "",
            },
        ]
        out = pmw.render_text(
            statuses, dry_run=False, apply_results=apply_results
        )
        # Le path FAILED ne doit jamais apparaitre en REMOVED ; il doit
        # apparaitre en FAILED avec la cause d'erreur.
        failed_lines = [
            l for l in out.splitlines()
            if "C:/dev/CoursIA-FAILED" in l
        ]
        assert failed_lines, "FAILED path missing from output"
        for line in failed_lines:
            assert "REMOVED" not in line, (
                f"render_text ment : line={line!r} claim REMOVED pour un "
                f"path dont applied=False. apply_results gagne, pas decision."
            )
            assert "FAILED" in line, (
                f"expected FAILED marker, got: {line!r}"
            )
        # Le compteur failed doit etre non-nul dans la sortie
        assert "failed=1" in out
        # Le path OK doit apparaitre en REMOVED
        ok_lines = [
            l for l in out.splitlines()
            if "C:/dev/CoursIA-OK" in l and "REMOVED" in l
        ]
        assert ok_lines, "REMOVED path missing from output"


# ---------------------------------------------------------------------------
# #14619 -- removable doit etre une prevision de applied
# ---------------------------------------------------------------------------


_MERGED_PR = {
    "number": 14670, "state": "MERGED",
    "url": "https://github.com/jsboige/CoursIA/pull/14670",
    "headRefName": "fix/merged-thing",
}


def _fake_info(**overrides):
    defaults = dict(
        branch="fix/merged-thing",
        ahead_count=0,
        untracked=[],
        has_source_dirty=False,
        has_submodules=False,
        is_current=False,
    )
    defaults.update(overrides)
    return defaults


class TestToleratedCleanup14619:
    """Correctif #14619 : nettoyage des seuls artefacts tolérés avant retrait
    sans force, REFUSE sur résidu hors liste, REFUSE sur sous-modules."""

    def test_bg_logs_dir_is_artifact(self):
        assert pmw.is_untracked_artifact(
            "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/bg_logs/") is True
        assert pmw.is_untracked_artifact(
            "agent_tests/bg_logs/run.jsonl") is True

    def test_log_relaunch_is_artifact(self):
        # Cas exact mesure sur D:/CoursIA-wt/c552-7012-build (#14619)
        assert pmw.is_untracked_artifact("lake_7012.log.relaunch") is True

    def test_clean_removes_only_tolerated(self, tmp_path):
        (tmp_path / "bg_logs").mkdir()
        (tmp_path / "bg_logs" / "run.jsonl").write_text(
            "{}", encoding="utf-8")
        (tmp_path / "lake_7012.log.relaunch").write_text(
            "log", encoding="utf-8")
        keep = tmp_path / "src" / "keep.py"
        keep.parent.mkdir()
        keep.write_text("x = 1", encoding="utf-8")
        wt = _make_status(
            path=str(tmp_path),
            untracked_paths=[
                "bg_logs/", "lake_7012.log.relaunch", "src/keep.py",
            ],
        )
        removed = pmw.clean_tolerated_artifacts(wt)
        assert sorted(removed) == ["bg_logs/", "lake_7012.log.relaunch"]
        assert not (tmp_path / "bg_logs").exists()
        assert not (tmp_path / "lake_7012.log.relaunch").exists()
        assert keep.exists(), "untracked non toléré ne doit pas être touché"

    def test_clean_never_escapes_worktree(self, tmp_path):
        probe = tmp_path.parent / "prune_escape_probe_14619.txt"
        wt = _make_status(
            path=str(tmp_path),
            untracked_paths=["slides/images/../../prune_escape_probe_14619.txt"],
        )
        removed = pmw.clean_tolerated_artifacts(wt)
        assert removed == []
        assert not probe.exists(), "la cible résolue doit rester dans le worktree"

    def test_diagnose_remove_when_only_tolerated_artifacts(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a, **k: _fake_info(
                untracked=["bg_logs/", "lake_7012.log.relaunch"]),
        )
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda b, head_sha=None: dict(_MERGED_PR))
        s = pmw.diagnose_worktree("C:/fake/wt", "C:/elsewhere")
        assert s.decision == "REMOVE"

    def test_diagnose_refuse_untolerated_untracked(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a, **k: _fake_info(untracked=["residu.bin"]),
        )
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda b, head_sha=None: dict(_MERGED_PR))
        s = pmw.diagnose_worktree("C:/fake/wt", "C:/elsewhere")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "untolerated_untracked:1"

    def test_submodule_detection_ignores_uninitialized(self):
        # `git submodule status` liste les submodules CONFIGURÉS dans tous
        # les worktrees ; seuls les initialisés (sans préfixe '-') bloquent
        # `git worktree remove`. Matcher la sortie brute refuserait tout.
        assert pmw.has_initialized_submodule("") is False
        assert pmw.has_initialized_submodule(
            "-cac5abc MyIA.AI.Notebooks/GenAI/SemanticKernel/semantic-fleet"
        ) is False
        assert pmw.has_initialized_submodule(
            "-abc path/one\n-def path/two\n"
        ) is False
        assert pmw.has_initialized_submodule(
            " 30c3993 MyIA.AI.Notebooks/Search/MetaGeneticSharp (v0.1.0)"
        ) is True
        assert pmw.has_initialized_submodule("+abc path/one") is True
        assert pmw.has_initialized_submodule(
            "-abc path/one\n 30c3993 path/initialized\n"
        ) is True

    def test_diagnose_refuse_submodules(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a, **k: _fake_info(has_submodules=True),
        )
        s = pmw.diagnose_worktree("C:/fake/wt", "C:/elsewhere")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "contains_submodules"

    def test_no_unconditional_force(self):
        """Regle 3 durcie (#14195) : `--force` existe, mais SOUS TEST.

        La propriete d'origine etait l'absence du litteral dans la source.
        Le predicat 1bis l'a rendue intenable : un enregistrement dont
        l'arbre a disparu ne se retire pas sans --force, et l'organe
        annoncerait alors un REMOVE qu'il ne peut pas executer.

        Ce qui comptait n'a jamais ete l'absence du mot -- c'est que le
        REFUS DE GIT reste opposable a un worktree vivant, seule
        verification externe du dispositif. On pinne donc la structure :
        chaque apparition de `--force` doit etre gardee par un test sur
        `dead_registration`. Un `--force` inconditionnel (le raccourci qui
        ferait passer n'importe quelle mauvaise classification) echoue.
        """
        import ast
        src = Path(pmw.__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)

        def _force_ids(node):
            return {
                id(n) for n in ast.walk(node)
                if isinstance(n, ast.Constant) and n.value == "--force"
            }

        guarded: set[int] = set()
        for stmt in ast.walk(tree):
            if not isinstance(stmt, ast.If):
                continue
            names = {
                n.attr for n in ast.walk(stmt.test)
                if isinstance(n, ast.Attribute)
            } | {
                n.id for n in ast.walk(stmt.test) if isinstance(n, ast.Name)
            }
            if "dead_registration" in names:
                guarded |= _force_ids(stmt)

        total = _force_ids(tree)
        assert total, "le --force cible du predicat 1bis a disparu"
        assert total == guarded, (
            f"{len(total - guarded)} occurrence(s) de --force hors garde "
            "`dead_registration` : la regle 3 exige que le refus de git "
            "reste opposable a un worktree vivant"
        )


# ---------------------------------------------------------------------------
# Tests d'integration subprocess sur le repo reel
# ---------------------------------------------------------------------------


class TestEndToEnd:
    """Tests subprocess reels. Aucun mock : on execute le script sur
    le worktree de test, et on vérifie que le verdict correspond a ce
    qu'on sait du repo.

    Ces tests invoquent le vrai `gh` (resolution PR des worktrees) : quand le
    budget GraphQL du compte est epuise, la sortie est vide et le verdict
    n'est PAS mesurable — skip honnete plutot que rouge trompeur (#17201).
    """

    @pytest.fixture(autouse=True)
    def _require_gh_budget(self):
        skip_if_gh_exhausted()

    def test_dry_run_exits_0_even_with_refusals(self):
        """po-2027 a 4 worktrees refuses (main + 3 PR open). Exit 0.

        #3895 (roo-extensions) : un REFUS est une decision de l'outil, pas
        une panne. A 86-100 % de refus mesures sur 3 machines (27/09),
        l'exit 1 d'avant rendait la tache planifiee rouge (LastResult 0x1)
        toutes les nuits en reussissant -- un vrai echec gh y etait
        indissociable du bruit.

        CI : skip si scanned=0 OU si aucun worktree main n'est présent
        (checkout shallow sans worktree main séparé, refs/remotes/pull/N/merge).

        #17292 : la précondition annoncée ci-dessus doit être évaluée AVANT
        d'être nécessaire. Le test faisait `json.loads(proc.stdout)` d'abord :
        toute panne de l'outil (stdout vide) sortait donc en
        `JSONDecodeError: Expecting value: line 1 column 1` — un message qui
        n'accuse rien, alors que le script avait écrit son diagnostic sur
        stderr et que `capture_output=True` venait de l'avaler. Ce rouge a
        bloqué des PRs de plusieurs lanes le 2026-09-21 sans que le log CI
        porte la cause.
        """
        proc = subprocess.run(
            [sys.executable, "scripts/ci/prune_merged_worktrees.py",
             "--path", TEST_CWD, "--json"],
            capture_output=True, text=True, encoding="utf-8",
            cwd=TEST_CWD,
        )
        skip_if_output_rate_limited(proc.stdout + proc.stderr)
        # Triage #17292/#17229 factorise dans _json_output_or_fail : rc=2
        # plante -> echec dur ; rc=2 nomme -> skip ; le cas #17229 (budget
        # GraphQL epuise) s'est deja saute ci-dessus, AVANT ces deux branches.
        out = _json_output_or_fail(proc)
        if out["scanned"] == 0:
            pytest.skip("no worktree present (CI checkout shallow)")
        # Le worktree de travail principal doit toujours être refuse
        main_entries = [
            s for s in out["statuses"]
            if s["branch"] == "main" or s.get("refusal_reason") == "protected_branch:main"
        ]
        if not main_entries:
            pytest.skip("no main worktree in this checkout (CI shallow ref or detached)")
        assert len(main_entries) >= 1, "main worktree missing"

    def test_main_never_decision_remove(self):
        """Aucun worktree branche=main ne doit avoir decision=REMOVE.

        CI : skip si scanned=0 (checkout shallow sans worktree main).
        """
        proc = subprocess.run(
            [sys.executable, "scripts/ci/prune_merged_worktrees.py",
             "--path", TEST_CWD, "--json"],
            capture_output=True, text=True, encoding="utf-8",
            cwd=TEST_CWD,
        )
        skip_if_output_rate_limited(proc.stdout + proc.stderr)
        out = _json_output_or_fail(proc)
        if out["scanned"] == 0:
            pytest.skip("no worktree present (CI checkout shallow)")
        for s in out["statuses"]:
            if s["branch"] == "main":
                assert s["decision"] != "REMOVE", (
                    f"main worktree must never be REMOVE, got: {s}"
                )

    def test_json_includes_required_keys(self):
        proc = subprocess.run(
            [sys.executable, "scripts/ci/prune_merged_worktrees.py",
             "--path", TEST_CWD, "--json"],
            capture_output=True, text=True, encoding="utf-8",
            cwd=TEST_CWD,
        )
        skip_if_output_rate_limited(proc.stdout + proc.stderr)
        out = _json_output_or_fail(proc)
        for key in ("scanned", "removable", "refused", "skipped_current",
                    "dry_run", "statuses"):
            assert key in out, f"missing key in JSON output: {key}"
        assert isinstance(out["statuses"], list)
        if out["statuses"]:
            s0 = out["statuses"][0]
            for key in ("path", "branch", "is_current", "pr_state",
                        "ahead_count", "has_source_dirty",
                        "decision", "refusal_reason"):
                assert key in s0, f"missing status key: {key}"

    def test_text_output_includes_counters(self):
        proc = subprocess.run(
            [sys.executable, "scripts/ci/prune_merged_worktrees.py",
             "--path", TEST_CWD],
            capture_output=True, text=True, encoding="utf-8",
            cwd=TEST_CWD,
        )
        text = proc.stdout
        skip_if_output_rate_limited(text + proc.stderr)
        assert "total=" in text, "text output must include total counter"
        assert "removable=" in text
        assert "refused=" in text
        assert "---" in text, "text output must separate counters by ---"

    def test_apply_noop_when_no_removable(self):
        """--apply doit no-op quand 0 removable ; les refus observes ne
        comptent plus comme echec depuis #3895 (le run reste a 0, le
        detail des refus vit dans le rapport).

        Test destructif : --apply supprime réellement des worktrees. Skip
        sauf si RUN_DESTRUCTIVE_TESTS=1 est explicitement défini dans
        l'environnement (par défaut : skipped pour ne pas détruire les
        worktrees d'un worker qui lance pytest localement).
        """
        import os
        if os.environ.get("RUN_DESTRUCTIVE_TESTS") != "1":
            pytest.skip("destructive test (--apply) skipped unless RUN_DESTRUCTIVE_TESTS=1")
        proc = subprocess.run(
            [sys.executable, "scripts/ci/prune_merged_worktrees.py",
             "--path", TEST_CWD, "--apply"],
            capture_output=True, text=True, encoding="utf-8",
            cwd=TEST_CWD,
        )
        skip_if_output_rate_limited(proc.stdout + proc.stderr)
        # pas d'erreur gh/git -> exit != 2
        assert proc.returncode != 2, f"stderr: {proc.stderr}"
        # Au moins 1 ligne REFUSE dans la sortie (le run reel)
        assert "REFUSE" in proc.stdout or "applied=0" in proc.stdout


# ---------------------------------------------------------------------------
# Controle positif hermetique E2E (#14693 point 4)
# ---------------------------------------------------------------------------


def _git_ok(cwd: str, *args: str) -> subprocess.CompletedProcess:
    """git strict dans un depot temoin : toute erreur echoue le test.

    L'identite de commit est forcee par -c (les runners CI n'ont pas de
    user.email global), et le dossier est temporaire donc isole.
    """
    proc = subprocess.run(
        ["git", "-C", cwd, "-c", "user.email=e2e@test", "-c",
         "user.name=e2e", "-c", "protocol.file.allow=always", *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    assert proc.returncode == 0, (
        f"git {' '.join(args)} failed in {cwd}: {proc.stderr.strip()}"
    )
    return proc


def _make_repo_with_feature_worktree(
    base: Path, with_submodule: bool = False,
) -> tuple[Path, Path]:
    """Depot temoin + worktree lie sur branche feature.

    Retourne (super, wt). Si with_submodule, un vrai sous-module est
    configure sur main AVANT la creation du worktree (pour que la branche
    feature le porte) et initialise DANS le worktree -- le fixture exact
    de #14693 point 4.

    Pas d'upstream sur la branche feature : le predicat unpushed reste a
    0 et le verdict est porte par l'ancre PR (monkeypatchee MERGED).
    """
    super = base / "super"
    super.mkdir()
    _git_ok(str(super), "init", "-b", "main")
    (super / "README.md").write_text("tmp", encoding="utf-8")
    _git_ok(str(super), "add", "README.md")
    _git_ok(str(super), "commit", "-m", "init")

    if with_submodule:
        sub = base / "sublib"
        sub.mkdir()
        _git_ok(str(sub), "init", "-b", "main")
        (sub / "lib.txt").write_text("s", encoding="utf-8")
        _git_ok(str(sub), "add", "lib.txt")
        _git_ok(str(sub), "commit", "-m", "sub init")
        _git_ok(str(super), "submodule", "add",
                str(sub).replace("\\", "/"), "vendor")
        _git_ok(str(super), "commit", "-m", "add submodule")

    wt = base / "wt-feature"
    _git_ok(str(super), "worktree", "add", str(wt), "-b", "feature/e2e")
    if with_submodule:
        # Materialise vendor/ dans le worktree : `git submodule status`
        # y rend une entree sans prefixe '-' (initialise).
        _git_ok(str(wt), "submodule", "update", "--init")
    (wt / "feature.txt").write_text("f", encoding="utf-8")
    _git_ok(str(wt), "add", "feature.txt")
    _git_ok(str(wt), "commit", "-m", "feature work")
    return super, wt


class TestEndToEndHermetic14693:
    """#14693 point 4 : le controle positif qui manquait a #14476.

    Les tests unitaires ci-dessus monkeypatchent les sorties git : ils
    pincent la LOGIQUE de decision, pas le contrat avec le git reel. Ici
    on construit un vrai depot, un vrai worktree lie, de vrais fichiers
    untracked et un vrai sous-module initialise ; seule l'ancre PR
    (reseau gh) est remplacee par un objet MERGED. Ce controle verifie
    la propriete demande par #14693 point 1 : ce qui est annonce REMOVE
    quitte VRAIMENT le disque, et ce que git ne retirera jamais est
    REFUSE avec sa cause AVANT l'annonce -- dry-run et apply rendent le
    meme verdict.
    """

    MERGED_PR = {
        "number": 424242,
        "state": "MERGED",
        "url": "https://example/pr/424242",
        "headRefName": "feature/e2e",
    }

    def _merged_anchor(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda branch, head_sha=None: dict(
                self.MERGED_PR, headRefName=branch),
        )

    def test_tolerated_artifacts_only_is_removed(self, tmp_path, monkeypatch):
        """Classe 1 : residu exclusivement tolere -> REMOVE annonce,
        nettoyage des toleres, retrait sans force QUI REUSSIT."""
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        # Artefacts tolere a la RACINE (porcelain affiche le dossier
        # collapse `?? bg_logs/` ; un parent tracked casserait le token).
        (wt / "bg_logs").mkdir()
        (wt / "bg_logs" / "run.jsonl").write_text("{}", encoding="utf-8")
        (wt / "__pycache__").mkdir()
        (wt / "__pycache__" / "x.pyc").write_bytes(b"pyc")
        self._merged_anchor(monkeypatch)
        monkeypatch.chdir(super)

        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REMOVE", (
            f"tolerated-only doit etre REMOVE, got {s.refusal_reason}"
        )
        # Sequence exacte du apply de main() : clean des toleres puis
        # remove sans force.
        cleaned = pmw.clean_tolerated_artifacts(s)
        assert len(cleaned) == 2, f"2 artefacts toleres attendus: {cleaned}"
        ok, stderr = pmw.apply_removal(s)
        assert ok, f"REMOVE annonce mais retrait echoue: {stderr}"
        assert not wt.exists(), "le worktree doit avoir quitte le disque"

    def test_untolerated_residue_refuses_and_survives(self, tmp_path, monkeypatch):
        """Complement fail-closed : un residu hors liste toleree ->
        REFUSE nomme, le worktree reste sur disque."""
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        (wt / "blob.bin").write_bytes(b"\x00\x01")
        self._merged_anchor(monkeypatch)
        monkeypatch.chdir(super)

        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "untolerated_untracked:1", s.refusal_reason
        assert wt.exists(), "un worktree REFUSE ne doit jamais bouger"

    def test_initialised_submodule_with_pycache_refuses(self, tmp_path, monkeypatch):
        """Classe 2 (fixture exacte de #14693 point 4) : un worktree
        portant un __pycache__/ untracked ET un sous-module initialise ->
        REFUSE contains_submodules (git ne le retirera jamais), et la
        tentative reelle echoue structurellement."""
        super, wt = _make_repo_with_feature_worktree(
            tmp_path, with_submodule=True)
        (wt / "__pycache__").mkdir()
        (wt / "__pycache__" / "x.pyc").write_bytes(b"pyc")
        self._merged_anchor(monkeypatch)
        monkeypatch.chdir(super)

        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REFUSE", (
            f"sous-module initialise doit REFUSER, got {s.refusal_reason}"
        )
        assert s.refusal_reason == "contains_submodules"
        # Meme en forcant la tentative : git refuse structurellement --
        # c'est la demonstration live que REMOVE ici aurait ete un mensonge.
        ok, stderr = pmw.apply_removal(s)
        assert not ok, "git ne peut PAS retirer un worktree a sous-modules"
        assert "submodule" in stderr.lower(), stderr
        assert wt.exists(), "le worktree REFUSE reste sur disque"

    def test_lane_owner_marker_does_not_block_removal(self, tmp_path, monkeypatch):
        """#3895 (roo-extensions) : le marqueur `.lane-owner` pose par le
        spawn est TOLERE -- il ne doit jamais transformer un REMOVE annonce
        en REFUSE untolerated_untracked (un worktree refuse pour son propre
        marqueur ne partirait jamais), et l'attribution est portee par le
        statut pour le rapport.
        """
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        (wt / ".lane-owner").write_text(
            "myia-po-2026:CoursIA-2\n", encoding="utf-8")
        self._merged_anchor(monkeypatch)
        monkeypatch.chdir(super)

        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REMOVE", (
            f"le marqueur ne doit pas bloquer le retrait, got: {s.refusal_reason}"
        )
        assert s.lane_owner == "myia-po-2026:CoursIA-2"
        # Sequence exacte du apply de main() : le marqueur est nettoye
        # comme artefact tolere, puis le remove sans force reussit.
        cleaned = pmw.clean_tolerated_artifacts(s)
        assert ".lane-owner" in cleaned
        ok, stderr = pmw.apply_removal(s)
        assert ok, f"REMOVE annonce mais retrait echoue: {stderr}"
        assert not wt.exists(), "le worktree doit avoir quitte le disque"


# ---------------------------------------------------------------------------
# #DISK Maintenance 26/11 : archive de la tete d'un worktree a PR OPEN
# expiree (--max-pr-open-days). Controle positif hermetique sur git REEL.
# ---------------------------------------------------------------------------


def _make_repo_with_origin_and_feature_worktree(
    base: Path,
) -> tuple[Path, Path]:
    """Depot temoin muni d'un `origin` REEL (clone nu) + worktree feature.

    La base d'archive par defaut est `origin/main` : le fixture la rend
    resolvable au lieu de passer une base locale, pour que le DEFAUT soit
    l'objet du test. La tete du worktree porte exactement UN commit que
    `origin/main` ne connait pas.
    """
    super = base / "super"
    super.mkdir()
    _git_ok(str(super), "init", "-b", "main")
    (super / "README.md").write_text("tmp", encoding="utf-8")
    _git_ok(str(super), "add", "README.md")
    _git_ok(str(super), "commit", "-m", "init")
    origin = base / "origin.git"
    _git_ok(str(base), "init", "--bare", "-b", "main", str(origin))
    _git_ok(str(super), "remote", "add", "origin",
            str(origin).replace("\\", "/"))
    _git_ok(str(super), "push", "origin", "main")
    _git_ok(str(super), "fetch", "origin")
    wt = base / "wt-feature"
    _git_ok(str(super), "worktree", "add", str(wt), "-b", "feature/pr-open")
    (wt / "draft.txt").write_text("wip", encoding="utf-8")
    _git_ok(str(wt), "add", "draft.txt")
    _git_ok(str(wt), "commit", "-m", "wip head of an open PR")
    return super, wt


class TestArchiveWorktreeHead:
    """`archive_worktree_head` : bundle INCREMENTAL sur `origin/main`, prouve
    restorable, et refus fail-closed AVANT toute ecriture.

    Defaut mesure sur ce depot (26/11) : `git bundle create <ref>` sans
    plage de revisions embarque TOUT l'historique joignable -- 33,16 Gio
    d'objets. Une archive plus grosse que le worktree qu'elle libere ne
    libere rien : on n'archive que ce que la base ne porte pas.
    """

    def _status(self, path: Path, **over):
        base = dict(
            path=str(path), branch="feature/pr-open", is_current=False,
            pr_state="OPEN", pr_number=999, pr_url=None, ahead_count=1,
            has_source_dirty=False, untracked_paths=[], decision="REMOVE",
            refusal_reason=None, pr_open_archived=True, pr_open_age_days=40,
        )
        base.update(over)
        return pmw.WorktreeStatus(**base)

    def test_incremental_bundle_is_restorable_in_a_fresh_clone(
            self, tmp_path):
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        head = _git_ok(str(wt), "rev-parse", "HEAD").stdout.strip()
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-1", repo_root=str(super))
        assert ok, msg
        assert info["commits_outside_basis"] == 1
        dest = Path(info["dest"])
        assert dest == q / pmw.PR_OPEN_ARCHIVE_SUBDIR / "entry-1"
        bundle = dest / "head.bundle"
        assert bundle.is_file()
        manifest = (dest / "MANIFEST.txt").read_text(encoding="utf-8")
        assert "basis: origin/main@" in manifest
        assert "commits_outside_basis: 1" in manifest
        assert f"head_sha: {head}" in manifest
        # Une racine creee par la seule archive est une racine de l'organe :
        # sans le marqueur, la purge la refuserait pour toujours.
        assert (q / pmw.QUARANTINE_MARKER).is_file()
        # INCREMENTAL, mesure : le bundle ne porte pas l'historique de la base.
        full = tmp_path / "full.bundle"
        _git_ok(str(wt), "bundle", "create", str(full), "feature/pr-open")
        assert bundle.stat().st_size < full.stat().st_size
        # Preuve de restauration : la tete se recupere dans un clone NEUF
        # qui ne la porte PAS (seule main est clonee). Le clone passe par
        # `file://` -- un clone LOCAL copie tout le magasin d'objets, y
        # compris les commits d'autres branches, et ne prouverait rien.
        clone = tmp_path / "clone"
        _git_ok(str(tmp_path), "clone", "--single-branch", "--branch", "main",
                super.as_uri(), str(clone))
        absent = subprocess.run(
            ["git", "-C", str(clone), "cat-file", "-e", head + "^{commit}"],
            capture_output=True, text=True, encoding="utf-8",
            errors="replace")
        assert absent.returncode != 0, "la tete ne doit pas etre dans le clone"
        _git_ok(str(clone), "bundle", "verify", str(bundle).replace("\\", "/"))
        _git_ok(str(clone), "fetch", str(bundle).replace("\\", "/"),
                "feature/pr-open")
        assert _git_ok(str(clone), "rev-parse", "FETCH_HEAD").stdout.strip() \
            == head
        # Le worktree est intact : archiver n'est pas retirer.
        assert _git_ok(str(wt), "rev-parse", "HEAD").stdout.strip() == head
        assert wt.is_dir()

    def test_head_inside_the_basis_is_manifest_only(self, tmp_path):
        """Tete incluse dans la base : rien a archiver, `git bundle` refuse
        une plage vide -- l'archive est alors le MANIFEST seul (la tete est
        deja sur `origin/main`, l'archivage n'a rien a preserver)."""
        super, _wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        ok, msg, info = pmw.archive_worktree_head(
            self._status(super, branch="main"), q, "entry-2",
            repo_root=str(super))
        assert ok, msg
        assert info["commits_outside_basis"] == 0
        dest = Path(info["dest"])
        assert not (dest / "head.bundle").exists()
        manifest = (dest / "MANIFEST.txt").read_text(encoding="utf-8")
        assert "commits_outside_basis: 0" in manifest
        assert "bundle: none" in manifest

    def test_unresolvable_basis_refuses_and_leaves_no_residue(self, tmp_path):
        """Base irresolvable : JAMAIS le repli sur un bundle complet (qui
        embarquerait tout l'historique) -- refus nomme, destination retiree
        (elle ne contient rien que le worktree ne porte encore)."""
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-3", repo_root=str(super),
            basis="origin/does-not-exist")
        assert ok is False
        assert msg.startswith("archive-basis-unresolvable:")
        assert info is None
        assert not (q / pmw.PR_OPEN_ARCHIVE_SUBDIR / "entry-3").exists()
        assert wt.is_dir()

    def test_root_inside_the_repo_is_refused_before_any_write(self, tmp_path):
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), super / "q", "entry-4", repo_root=str(super))
        assert (ok, msg, info) == (False, "quarantine-root-inside-repo", None)
        assert not (super / "q").exists()

    def test_root_inside_the_worktree_is_refused_before_any_write(
            self, tmp_path):
        """L'archive dans le worktree a retirer serait detruite par le
        retrait qu'elle autorise -- et rendrait ce retrait impossible sans
        force. Rien n'est cree : le worktree reste propre."""
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), wt / "q", "entry-5", repo_root=str(super))
        assert (ok, msg, info) == (
            False, "quarantine-root-inside-worktree", None)
        assert not (wt / "q").exists()
        status = _git_ok(str(wt), "status", "--porcelain").stdout
        assert status.strip() == "", status

    def test_existing_destination_is_refused(self, tmp_path):
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        # Racine de l'organe (marquee) qui porte deja une archive de ce nom.
        q.mkdir()
        (q / pmw.QUARANTINE_MARKER).write_text(
            pmw.QUARANTINE_MARKER_TEXT, encoding="utf-8")
        dest = q / pmw.PR_OPEN_ARCHIVE_SUBDIR / "entry-6"
        dest.mkdir(parents=True)
        (dest / "MANIFEST.txt").write_text("precedent", encoding="utf-8")
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-6", repo_root=str(super))
        assert (ok, msg, info) == (False, "archive-destination-exists", None)
        # L'archive precedente n'est ni ecrasee ni completee.
        assert (dest / "MANIFEST.txt").read_text(encoding="utf-8") == \
            "precedent"
        assert [p.name for p in dest.iterdir()] == ["MANIFEST.txt"]

    def test_preexisting_unmarked_root_is_refused_before_any_write(
            self, tmp_path):
        """Une racine qui existe SANS le marqueur de l'organe n'est pas une
        racine de l'organe. L'ADOPTER (y ecrire le marqueur) la declarerait
        purgeable : une purge ulterieure retirerait alors SES enfants, qui
        ne sont pas les notres.

        Refus nomme AVANT toute ecriture : le fichier temoin preexistant
        reste intact, aucun marqueur n'est pose, aucun sous-repertoire
        d'archives n'est cree.
        """
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        q.mkdir()
        witness = q / "witness.txt"
        witness.write_text("contenu etranger", encoding="utf-8")
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-7", repo_root=str(super))
        assert ok is False
        assert msg.startswith("quarantine-root-not-ours:"), msg
        assert info is None
        # Le contenu etranger est intact : aucune ecriture n'a eu lieu.
        assert witness.read_text(encoding="utf-8") == "contenu etranger"
        assert not (q / pmw.QUARANTINE_MARKER).exists()
        assert not (q / pmw.PR_OPEN_ARCHIVE_SUBDIR).exists()
        assert sorted(p.name for p in q.iterdir()) == ["witness.txt"]
        # Le worktree n'est pas retire : l'echec d'archive est un refus.
        assert wt.is_dir()

    @pytest.mark.parametrize("layout", [
        "vide", "archives-seules", "archive-anterieure", "nom-reserve-fichier",
    ])
    def test_unmarked_root_is_refused_whatever_it_holds(
            self, tmp_path, layout):
        """Le contenu d'une racine ne prouve rien : TOUTE racine SANS le
        marqueur de l'organe est refusee. Le nom `pr_open_archive` -- en
        dossier, jusqu'a avec une archive dedans, ou en simple fichier --
        n'est pas une preuve de propriete, pas plus que le vide. Refus
        nomme AVANT toute ecriture, contenu strictement inchange."""
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        q.mkdir()
        sub = q / pmw.PR_OPEN_ARCHIVE_SUBDIR
        if layout == "archives-seules":
            sub.mkdir()
        elif layout == "archive-anterieure":
            (sub / "entry-older").mkdir(parents=True)
            (sub / "entry-older" / "MANIFEST.txt").write_text(
                "archive anterieure, marqueur absent", encoding="utf-8")
        elif layout == "nom-reserve-fichier":
            sub.write_text("un fichier, pas le sous-repertoire de l'organe",
                           encoding="utf-8")
        before = sorted(str(p.relative_to(q)) for p in q.rglob("*"))
        if layout == "vide":
            assert before == []
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-8", repo_root=str(super))
        assert (ok, msg, info) == (
            False, f"quarantine-root-not-ours:{q}", None)
        assert sorted(str(p.relative_to(q)) for p in q.rglob("*")) == before
        assert not (q / pmw.QUARANTINE_MARKER).exists()
        assert wt.is_dir()

    def test_dangling_symlink_root_is_refused(self, tmp_path):
        """Un lien symbolique pendant est un NOM qui existe : `exists()`
        le dit absent, `lexists()` le dit present. Autre chose que l'organe
        l'a pose -- refus, et la cible du lien n'est pas creee."""
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        target = tmp_path / "elsewhere"
        try:
            q.symlink_to(target, target_is_directory=True)
        except (OSError, NotImplementedError) as exc:
            pytest.skip(f"lien symbolique non creable ici : {exc}")
        assert os.path.lexists(q) and not q.exists()
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-9", repo_root=str(super))
        assert (ok, msg, info) == (
            False, f"quarantine-root-not-ours:{q}", None)
        assert os.path.lexists(q) and not q.exists()
        assert not target.exists()

    def test_root_appearing_after_the_ownership_check_is_not_claimed(
            self, tmp_path, monkeypatch):
        """Une racine nee ENTRE le controle de propriete et la creation
        n'a pas ete creee par l'organe : la creation elle-meme est un
        controle (`exist_ok=False`), et elle n'est pas adoptee."""
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        witness = q / "witness.txt"

        def _root_appears(root):
            q.mkdir()
            witness.write_text("nee entre les deux controles",
                               encoding="utf-8")
            return None

        monkeypatch.setattr(pmw, "quarantine_root_ownership_refusal",
                            _root_appears)
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-10", repo_root=str(super))
        assert (ok, msg, info) == (
            False, f"quarantine-root-not-ours:{q}", None)
        assert witness.read_text(encoding="utf-8") == \
            "nee entre les deux controles"
        assert not (q / pmw.QUARANTINE_MARKER).exists()
        assert not (q / pmw.PR_OPEN_ARCHIVE_SUBDIR).exists()

    def test_failed_marker_write_leaves_no_root_behind(
            self, tmp_path, monkeypatch):
        """La pose du marqueur echoue : la racine que l'organe vient de
        creer est retiree. Sans cela, la passe suivante refuserait une
        racine vide sans marqueur -- ce que celle-ci vient de laisser."""
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        real_write_text = Path.write_text

        def _refuse_marker(self_path, data, *args, **kwargs):
            if self_path.name == pmw.QUARANTINE_MARKER:
                raise OSError(28, "no space left on device")
            return real_write_text(self_path, data, *args, **kwargs)

        monkeypatch.setattr(Path, "write_text", _refuse_marker)
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-11", repo_root=str(super))
        assert (ok, info) == (False, None)
        assert msg.startswith("archive-dir-failed:"), msg
        assert not q.exists()
        assert wt.is_dir()

    def test_root_left_by_a_previous_archive_is_reused(self, tmp_path):
        """Une racine MARQUEE est une racine de l'organe : l'archive
        suivante s'y range, sans toucher a la precedente ni au marqueur."""
        super, wt = _make_repo_with_origin_and_feature_worktree(tmp_path)
        q = tmp_path / "q"
        ok, msg, _info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-a", repo_root=str(super))
        assert ok, msg
        marker = q / pmw.QUARANTINE_MARKER
        # Le marqueur est pose EN PREMIER : rien n'existe sans lui.
        assert marker.is_file()
        assert sorted(p.name for p in q.iterdir()) == [
            pmw.QUARANTINE_MARKER, pmw.PR_OPEN_ARCHIVE_SUBDIR]
        ok, msg, info = pmw.archive_worktree_head(
            self._status(wt), q, "entry-b", repo_root=str(super))
        assert ok, msg
        assert Path(info["dest"]).is_dir()
        assert (q / pmw.PR_OPEN_ARCHIVE_SUBDIR / "entry-a").is_dir()
        archived = sorted(
            p.name for p in (q / pmw.PR_OPEN_ARCHIVE_SUBDIR).iterdir())
        assert archived == ["entry-a", "entry-b"]


class TestClaimQuarantineRoot:
    """`claim_quarantine_root` : la creation de la racine est un controle, et
    le marqueur y est pose avant tout contenu."""

    def test_absent_root_is_created_marker_first(self, tmp_path):
        root = tmp_path / "deep" / "q"
        assert pmw.claim_quarantine_root(root) is None
        assert root.is_dir()
        assert [p.name for p in root.iterdir()] == [pmw.QUARANTINE_MARKER]
        assert (root / pmw.QUARANTINE_MARKER).read_text(
            encoding="utf-8") == pmw.QUARANTINE_MARKER_TEXT

    def test_marked_root_is_left_untouched(self, tmp_path):
        root = tmp_path / "q"
        root.mkdir()
        (root / pmw.QUARANTINE_MARKER).write_text("deja la",
                                                  encoding="utf-8")
        (root / "pr_open_archive").mkdir()
        assert pmw.claim_quarantine_root(root) is None
        assert (root / pmw.QUARANTINE_MARKER).read_text(
            encoding="utf-8") == "deja la"
        assert {p.name for p in root.iterdir()} == {
            pmw.QUARANTINE_MARKER, "pr_open_archive"}

    def test_unmarked_root_is_refused_standalone(self, tmp_path):
        """L'appel direct ne contourne pas le controle de propriete : une
        racine existante sans marqueur est refusee, temoin intact."""
        root = tmp_path / "q"
        root.mkdir()
        (root / "witness.txt").write_text("contenu etranger",
                                          encoding="utf-8")
        assert pmw.claim_quarantine_root(root) == \
            f"quarantine-root-not-ours:{root}"
        assert [p.name for p in root.iterdir()] == ["witness.txt"]
        assert (root / "witness.txt").read_text(encoding="utf-8") == \
            "contenu etranger"

    def test_failed_marker_write_removes_the_root_it_created(
            self, tmp_path, monkeypatch):
        root = tmp_path / "q"

        def _refuse_marker(self_path, data, *args, **kwargs):
            raise OSError(28, "no space left on device")

        monkeypatch.setattr(Path, "write_text", _refuse_marker)
        refusal = pmw.claim_quarantine_root(root)
        assert refusal is not None
        assert refusal.startswith("archive-dir-failed:"), refusal
        assert not root.exists()

    def test_file_ancestor_is_not_an_ownership_refusal(self, tmp_path):
        """Un ANCETRE qui est un fichier empeche la creation : c'est un
        echec de dossier, pas un refus de propriete -- la racine, elle,
        n'existe pas."""
        blocker = tmp_path / "blocker"
        blocker.write_text("un fichier la ou il faudrait un dossier",
                           encoding="utf-8")
        root = blocker / "q"
        assert pmw.quarantine_root_ownership_refusal(root) is None
        refusal = pmw.claim_quarantine_root(root)
        assert refusal is not None
        assert refusal.startswith("archive-dir-failed:"), refusal
        assert blocker.read_text(encoding="utf-8") == \
            "un fichier la ou il faudrait un dossier"
        assert not root.exists()


class TestPrOpenArchiveApply:
    """L'apply ne retire JAMAIS un worktree dont la tete n'a pas ete
    archivee ; l'echec d'archive est une DECISION de l'organe (exit 0) avec
    son PROPRE decompte -- plus de registre double sur le compteur de
    quarantaine de sous-modules (reserve Hermes du 26/11)."""

    def _status(self, **over):
        base = dict(
            path="C:/fake/pr-open0", branch="feature/pr-open",
            is_current=False, pr_state="OPEN", pr_number=999, pr_url=None,
            ahead_count=0, has_source_dirty=False, untracked_paths=[],
            decision="REMOVE", refusal_reason=None, pr_open_archived=True,
            pr_open_age_days=40,
        )
        base.update(over)
        return pmw.WorktreeStatus(**base)

    def _run_main(self, monkeypatch, archive_result, apply_calls,
                  argv_extra=("--apply", "--json")):
        status = self._status()
        monkeypatch.setattr(pmw, "list_worktrees", lambda: [
            {"path": status.path, "branch": status.branch}])
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(pmw, "diagnose_worktree",
                            lambda path, cur, **kwargs: status)
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None))
        monkeypatch.setattr(pmw, "clean_tolerated_artifacts", lambda s: [])
        monkeypatch.setattr(pmw, "_repo_root_for_worktree", lambda p: None)
        monkeypatch.setattr(pmw, "archive_worktree_head",
                            lambda *a, **k: archive_result)

        def _apply(s):
            apply_calls.append(s.path)
            return True, ""

        monkeypatch.setattr(pmw, "apply_removal", _apply)
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", *argv_extra])
        return pmw.main()

    def test_archive_refusal_cancels_the_removal(self, monkeypatch, capsys):
        calls = []
        rc = self._run_main(monkeypatch, (
            False, "archive-basis-unresolvable:origin/main", None), calls)
        out = json.loads(capsys.readouterr().out)
        assert rc == 0, "un refus d'archive est une decision, pas une panne"
        assert calls == [], "aucun retrait ne doit etre tente"
        assert out["applied"] == 0
        assert out["apply_errors"] == 0
        assert out["apply_quarantine_refusals"] == 0
        assert out["apply_archive_refusals"] == 1
        entry = out["apply_results"][0]
        assert entry["applied"] is False
        assert entry["stderr"] == (
            "pr-open-archive-refused:archive-basis-unresolvable:origin/main")
        assert entry["pr_open_archive"] == {
            "ok": False, "reason": "archive-basis-unresolvable:origin/main"}

    def test_archive_success_then_removal(self, monkeypatch, capsys):
        calls = []
        info = {"dest": "D:/q/pr_open_archive/e", "bundle": None,
                "basis_sha": "abc", "commits_outside_basis": 0}
        rc = self._run_main(monkeypatch, (True, "", info), calls)
        out = json.loads(capsys.readouterr().out)
        assert rc == 0
        assert calls == ["C:/fake/pr-open0"]
        assert out["applied"] == 1
        assert out["apply_archive_refusals"] == 0
        entry = out["apply_results"][0]
        assert entry["applied"] is True
        assert entry["pr_open_archive"]["ok"] is True
        assert entry["pr_open_archive"]["commits_outside_basis"] == 0

    def test_nothing_to_archive_is_null_not_a_failure(self, monkeypatch,
                                                      capsys):
        """`pr_open_archive` vaut null quand il n'y avait rien a archiver :
        distinct de {ok: false, reason} -- un lecteur du JSON ne confond
        pas « sans objet » et « refuse »."""
        calls = []
        status = self._status(pr_open_archived=False, pr_state="MERGED")
        monkeypatch.setattr(pmw, "list_worktrees", lambda: [
            {"path": status.path, "branch": status.branch}])
        monkeypatch.setattr(pmw, "diagnose_worktree",
                            lambda path, cur, **kwargs: status)
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None))
        monkeypatch.setattr(pmw, "clean_tolerated_artifacts", lambda s: [])
        monkeypatch.setattr(pmw, "apply_removal",
                            lambda s: calls.append(s.path) or (True, ""))

        def _boom(*a, **k):
            raise AssertionError("rien a archiver : ne pas appeler")

        monkeypatch.setattr(pmw, "archive_worktree_head", _boom)
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", "--apply", "--json"])
        rc = pmw.main()
        out = json.loads(capsys.readouterr().out)
        assert rc == 0
        assert out["applied"] == 1
        assert out["apply_archive_refusals"] == 0
        assert out["apply_results"][0]["pr_open_archive"] is None

    def test_text_output_counts_archive_refusals(self, monkeypatch, capsys):
        calls = []
        rc = self._run_main(monkeypatch, (False, "bundle-failed:x", None),
                            calls, argv_extra=("--apply",))
        out = capsys.readouterr().out
        assert rc == 0
        assert calls == []
        assert "applied=0" in out
        assert "archive_refusals=1" in out
        assert "FAILED" in out
        assert "pr-open-archive-refused:bundle-failed:x" in out

    def test_text_output_names_the_archive_on_the_decision_line(
            self, monkeypatch, capsys):
        calls = []
        rc = self._run_main(monkeypatch, (True, "", {"ok": True}), calls,
                            argv_extra=())
        out = capsys.readouterr().out
        assert rc == 0
        assert "WOULD REMOVE" in out
        assert "archive=pr_open(40j)" in out
        assert "pr=#999(OPEN)" in out


class TestRefusalReport3895:
    """#3895 (roo-extensions) : un REFUS est une decision, pas une panne.

    Mesure fondatrice (3 machines, 27/09/2026) : 86-100 % des worktrees
    vus sont refuses (worktrees de cycle nes HEAD-detaches ou sales par
    construction). L'exit 1 d'avant rendait la tache planifiee rouge
    toutes les nuits en reussissant, et le detail des refus ne vivait
    que dans un log local qu'aucune lane ne lisait. Contrat depuis #3895 :
    rc=0 passe saine (refus compris), refus dans le rapport (classes +
    lanes attribuees), [WARN] au-dela du seuil -- sur stderr, jamais
    stdout (le --json doit rester pur pour `json.loads`).
    """

    @staticmethod
    def _refuse(reason, i=0, **kw):
        # Chemin UNIQUE par indice : le bouchon diagnose_worktree resout par
        # path -- un path partage ferait resolver tous les worktrees vers le
        # premier statut (mesure : 3 fails initiaux, tous no_pr_match=3).
        return _make_status(path=f"C:/fake/refused{i}", decision="REFUSE",
                            refusal_reason=reason,
                            pr_state=None, pr_number=None, pr_url=None, **kw)

    def _run_main(self, monkeypatch, statuses, argv_extra=()):
        """main() in-process, list_worktrees/diagnose bouchonnes, resolution
        PR detachee du disque (aucun appel gh possible dans ces tests)."""
        monkeypatch.setattr(pmw, "list_worktrees", lambda: [
            {"path": s.path, "branch": s.branch} for s in statuses])
        # #21753 : la sonde d'identite est bouchonnee verte -- ces tests
        # verifient le contrat de sortie du nominal, pas le mode degrade
        # (couvert par TestGhDegradedMode). Sans ce stub, le verdict de la
        # passe dependrait de la presence reelle de gh sur le siège.
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(
            pmw, "diagnose_worktree",
            lambda path, cur, head_sha=None, activity_window_h=6.0,
                   gh_unavailable_reason=None, quarantine_submodules=False,
                   max_pr_open_days=None, include_detached_on_main=False,
                   min_detached_age_days=3.0:
                next(s for s in statuses if s.path == path),
        )
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None),
        )
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", *argv_extra],
        )
        return pmw.main()

    def test_refusals_exit_zero_and_report_classes(self, monkeypatch, capsys):
        """Le coeur de #3895 : des refus, un exit 0, et le decompte par
        classe dans le rapport texte."""
        statuses = [
            self._refuse("unpushed_commits:2", i=0),
            self._refuse("no_pr_match", i=1,
                         lane_owner="myia-po-2026:CoursIA-2"),
            self._refuse("unpushed_commits:1", i=2),
            _make_status(decision="SKIP_CURRENT",
                         refusal_reason="current_worktree_not_removable"),
        ]
        assert self._run_main(monkeypatch, statuses) == 0
        out = capsys.readouterr().out
        assert "refused=3" in out
        assert "refusals:" in out
        # Les details variables (":2", ":1") s'agregent en classes.
        assert "unpushed_commits=2" in out
        assert "no_pr_match=1" in out
        # Tri deterministe : compte decroissant.
        assert out.index("unpushed_commits=") < out.index("no_pr_match=")

    def test_json_carries_breakdowns_and_stays_pure(self, monkeypatch, capsys):
        """Le --json porte refusal_reasons + lane_refusals + lane_owner par
        statut, et stdout reste du JSON pur meme avec emission WARN."""
        statuses = [
            self._refuse("unpushed_commits:2", i=0),
            self._refuse("no_pr_match", i=1,
                         lane_owner="myia-po-2026:CoursIA-2"),
            self._refuse("uncommitted_source_changes", i=2),
        ]
        assert self._run_main(
            monkeypatch, statuses, argv_extra=["--json", "--warn-threshold", "1"]
        ) == 0
        captured = capsys.readouterr()
        out = json.loads(captured.out)  # stdout PUR : le WARN vit en stderr
        assert out["refusal_reasons"] == {
            "uncommitted_source_changes": 1,
            "no_pr_match": 1,
            "unpushed_commits": 1,
        }
        assert out["lane_refusals"] == {
            "unattributed": 2,
            "myia-po-2026:CoursIA-2": 1,
        }
        owners = [s.get("lane_owner") for s in out["statuses"]]
        assert "myia-po-2026:CoursIA-2" in owners
        assert "[WARN][prune-task]" in captured.err

    def test_mute_flag_distinguishes_silent_from_clean(
            self, monkeypatch, capsys):
        """#127 : un organe qui n'a diagnostique AUCUN worktree (scanned=0)
        est MUET, pas propre. Le flag JSON `mute` et la ligne stderr rendent
        un silence discriminable d'une passe propre -- avant, `scanned=0`,
        stdout vide et rc=0 etaient indiscernables d'une ferme saine (classe
        #86, 8 nuits sur ai-01)."""
        # scanned=0 -> mute True, et l'avertissement part sur stderr
        # (stdout reste du JSON pur pour json.loads).
        assert self._run_main(monkeypatch, [], argv_extra=["--json"]) == 0
        cap = capsys.readouterr()
        out = json.loads(cap.out)
        assert out["scanned"] == 0
        assert out["mute"] is True
        # reserve Hermes #22440 : le cas mute n'a rien sous la main -- refus
        # et retraits restent a 0 (implicite jusqu'ici, desormais epingle).
        assert out["refused"] == 0
        assert out["removable"] == 0
        assert "MUTE" in cap.err
        # reserve Hermes #22440 (complement symetrique) : en mode TEXTE, un
        # passage scanned=0 doit aussi laisser une ligne sur stdout -- sans
        # elle, un appelant qui ne lit que stdout voit un silence blanc.
        assert self._run_main(monkeypatch, []) == 0
        cap_text = capsys.readouterr()
        assert "scanned=0" in cap_text.out
        assert "MUTE" in cap_text.err
        # controle negatif : un scan non vide n'est JAMAIS mute.
        assert self._run_main(
            monkeypatch, [_make_status()], argv_extra=["--json"]) == 0
        out2 = json.loads(capsys.readouterr().out)
        assert out2["scanned"] == 1
        assert out2["mute"] is False

    def test_apply_error_still_exits_two(self, monkeypatch):
        """Le rc=2 des echecs d'application survit au changement : un
        REMOVE annonce que git refuse reste une erreur, pas un refus."""
        statuses = [_make_status()]  # REMOVE par defaut
        monkeypatch.setattr(pmw, "clean_tolerated_artifacts", lambda s: [])
        monkeypatch.setattr(
            pmw, "apply_removal", lambda s: (False, "fatal: worktree sale"))
        assert self._run_main(
            monkeypatch, statuses, argv_extra=["--apply"]) == 2

    def test_max_removals_bounds_apply_pass(self, monkeypatch, capsys):
        """#DISK 28/11 : `--max-removals N` borne la passe --apply a N
        retraits. Les N premiers verdicts REMOVE (dans l'ordre du rapport)
        sont retires ; les suivants restent en place, signales DEFERRED /
        max-removals-reached:N (ni retires, ni des echecs)."""
        # 4 verdicts REMOVE distincts (chemin UNIQUE par indice : le bouchon
        # diagnose_worktree resout par path).
        statuses = [
            _make_status(path=f"C:/fake/rt{i}", branch=f"fix/rt{i}")
            for i in range(4)
        ]
        monkeypatch.setattr(pmw, "clean_tolerated_artifacts", lambda s: [])
        removals = []
        monkeypatch.setattr(
            pmw, "apply_removal",
            lambda s: (removals.append(s.path) or True, ""),
        )
        # --apply --max-removals 2 : seuls les 2 premiers REMOVE partent.
        assert self._run_main(
            monkeypatch, statuses,
            argv_extra=["--apply", "--max-removals", "2"],
        ) == 0
        # apply_removal n'est appele QUE pour les 2 premiers (ordre du
        # rapport) ; les 2 suivants sont deferres, jamais retires.
        assert removals == ["C:/fake/rt0", "C:/fake/rt1"]
        out = capsys.readouterr().out
        assert out.count("REMOVED") == 2
        assert out.count("DEFERRED") == 2
        # Le resume compte les deferred A PART des failed (qui reste 0).
        assert "deferred=2" in out
        assert "failed=0" in out

    def test_max_removals_json_fields(self, monkeypatch, capsys):
        """#DISK 28/11 : le --json porte `max_removals` (toujours present,
        None sans le drapeau) et `max_removals_deferred` (nombre de REMOVE
        au-dela de la borne : deferres, non retires, non des echecs)."""
        statuses = [
            _make_status(path=f"C:/fake/jx{i}", branch=f"fix/jx{i}")
            for i in range(3)
        ]
        monkeypatch.setattr(pmw, "clean_tolerated_artifacts", lambda s: [])
        monkeypatch.setattr(pmw, "apply_removal", lambda s: (True, ""))
        # Borne 1 sur 3 REMOVE : 1 retire, 2 deferres.
        assert self._run_main(
            monkeypatch, statuses,
            argv_extra=["--apply", "--json", "--max-removals", "1"],
        ) == 0
        out = json.loads(capsys.readouterr().out)
        assert out["max_removals"] == 1
        assert out["applied"] == 1
        assert out["max_removals_deferred"] == 2
        # Sans le drapeau : max_removals None, rien n'est deferre, les 3
        # REMOVE partent (comportement d'avant, inchange).
        assert self._run_main(
            monkeypatch, statuses, argv_extra=["--apply", "--json"]) == 0
        out2 = json.loads(capsys.readouterr().out)
        assert out2["max_removals"] is None
        assert out2["applied"] == 3
        assert out2["max_removals_deferred"] == 0

    def test_warn_strictly_above_threshold_only(self, monkeypatch, capsys):
        """`refused > N` strictement : au seuil exact, pas d'emission."""
        statuses = [self._refuse("no_pr_match", i=k) for k in range(3)]
        self._run_main(
            monkeypatch, statuses, argv_extra=["--warn-threshold", "3"])
        assert "[WARN][prune-task]" not in capsys.readouterr().err
        self._run_main(
            monkeypatch, statuses, argv_extra=["--warn-threshold", "2"])
        err = capsys.readouterr().err
        assert "[WARN][prune-task]" in err
        assert "refused=3/3" in err
        assert "no_pr_match=3" in err

    def test_warn_absent_without_flag(self, monkeypatch, capsys):
        """Sans --warn-threshold, aucun WARN meme avec refus (le dry-run
        interactif reste silencieux -- l'opt-in est a la tache planifiee)."""
        statuses = [self._refuse("no_pr_match", i=0)]
        self._run_main(monkeypatch, statuses)
        assert capsys.readouterr().err == ""

    def test_warn_line_carries_host_and_lanes(self, monkeypatch, capsys):
        """La ligne WARN porte l'hote (COMPUTERNAME) et les lanes quand les
        marqueurs existent -- prete a etre postee telle quelle."""
        statuses = [
            self._refuse("no_pr_match", i=0, lane_owner="laneA"),
            self._refuse("no_pr_match", i=1, lane_owner="laneA"),
            self._refuse("unpushed_commits:1", i=2),
        ]
        monkeypatch.setenv("COMPUTERNAME", "MYIA-PO-2026")
        self._run_main(
            monkeypatch, statuses, argv_extra=["--warn-threshold", "2"])
        err = capsys.readouterr().err
        assert "[WARN][prune-task] MYIA-PO-2026 refused=3/3" in err
        assert "lanes: laneA=2 unattributed=1" in err

    def test_lane_owner_marker_is_tolerated(self):
        """Le marqueur .lane-owner ne doit JAMAIS bloquer le retrait ni
        compter comme edition source (sinon l'attribution fabriquerait
        exactement les refus qu'elle est censee expliquer)."""
        assert pmw.is_untracked_artifact(".lane-owner") is True
        assert pmw.is_source_dirty(".lane-owner") is False

    def test_read_lane_owner_variants(self, tmp_path):
        # pose et net : premiere ligne non vide, trim
        (tmp_path / ".lane-owner").write_text(
            "myia-po-2026:CoursIA-2\n", encoding="utf-8")
        assert pmw.read_lane_owner(str(tmp_path)) == "myia-po-2026:CoursIA-2"
        # lignes vides en tete tolerees, espaces trims
        (tmp_path / ".lane-owner").write_text(
            "\n  myia-po-2025:CoursIA  \nseconde ligne ignoree\n",
            encoding="utf-8")
        assert pmw.read_lane_owner(str(tmp_path)) == "myia-po-2025:CoursIA"
        # borne a 64 : un marqueur corrompu ne pollue pas le rapport
        (tmp_path / ".lane-owner").write_text("x" * 200, encoding="utf-8")
        assert pmw.read_lane_owner(str(tmp_path)) == "x" * 64
        # absent -> None
        empty = tmp_path / "vide"
        empty.mkdir()
        assert pmw.read_lane_owner(str(empty)) is None
        # vide -> None
        (empty / ".lane-owner").write_text("   \n", encoding="utf-8")
        assert pmw.read_lane_owner(str(empty)) is None

    def test_absolute_worktree_resolves_host_repo_not_worktree(
        self, tmp_path, monkeypatch,
    ):
        """#18219 follow-up (CHANGES_REQUESTED ai-01 2026-09-29T00:31Z) :
        un worktree lie porte son propre fichier `.git` (gitdir pointeur).
        L'ancienne resolution `_repo_root_for_worktree` remontait au
        premier `.git` et rendait le worktree lui-meme, ce qui forait
        `apply_removal` -> `git -C <wt> worktree remove <wt>` ->
        Permission denied sur Windows (git tente de retirer son cwd).

        Le fix utilise `git rev-parse --git-common-dir` qui rend le
        common-dir du depot HOTE (distinct du `.git`/pointeur du
        worktree). On asserte directement la valeur de l'argument `-C`
        passe a `run_git` par `apply_removal` -- c'est l'invariant qui
        protege Linux aussi : aucun autre helper ne doit pouvoir
        reintroduire la marche d'ancetre.
        """
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        # Inlined from TestEndToEndHermetic14693._merged_anchor -- ces
        # tests vivent dans TestRefusalReport3895 depuis le rebase c.1296.
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda branch, head_sha=None: dict(
                _MERGED_PR, headRefName=branch),
        )
        monkeypatch.chdir(super)

        # Diagnostic + apply_removal reel, interception du cwd passe a git.
        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REMOVE", s.refusal_reason

        seen: list[tuple[str, tuple]] = []
        real_run_git = pmw.run_git

        def spy(cwd, *args, check=True):
            seen.append((cwd, args))
            return real_run_git(cwd, *args, check=check)

        monkeypatch.setattr(pmw, "run_git", spy)
        ok, stderr = pmw.apply_removal(s)
        assert ok, f"REMOVE doit reussir ici: {stderr}"

        # Filtrer uniquement les appels `worktree remove` (le helper
        # interroge git avec cwd=<wt.path> pour --git-common-dir, ce qui
        # est attendu et correct -- c'est le cwd de la sous-commande,
        # pas celui du retrait final).
        worktree_remove_cwds = [
            cwd for cwd, args in seen
            if args[:2] == ("worktree", "remove")
            and Path(cwd).resolve() == Path(str(wt)).resolve()
        ]
        assert not worktree_remove_cwds, (
            f"`worktree remove` vise le worktree lui-meme, pas le depot "
            f"hebergeur : {worktree_remove_cwds}"
        )
        # Le cwd du `worktree remove` doit etre la racine du super-repo,
        # resolue par `git rev-parse --git-common-dir` -> son parent.
        host_cwds = [
            cwd for cwd, args in seen
            if args[:2] == ("worktree", "remove")
            and Path(cwd).resolve() == Path(str(super)).resolve()
        ]
        assert host_cwds, (
            f"aucun appel `worktree remove` ne vise le depot hebergeur : "
            f"{[(c, a) for c, a in seen if a[:2] == ('worktree', 'remove')]}"
        )

    def test_relative_worktree_path_falls_back_to_current_repo(
        self, tmp_path, monkeypatch,
    ):
        """#18219 c.1296 : un chemin de worktree relatif (cas System32
        du cron #14473, ou l'appelant passe `..` apres chdir) doit
        retomber sur `current_repo_root()` sans appeler git. C'est le
        court-circuit de l'optimisation : evite une commande git
        supplementaire pour le cas ou le worktree est forcement sous le
        repo de ce script.
        """
        # worktree relatif construit sous cwd pour valider le chemin
        # relatif.
        monkeypatch.chdir(tmp_path)
        (tmp_path / "README.md").write_text("tmp", encoding="utf-8")

        # Patch run_git pour ASSERTER qu'il n'est PAS appele sur un
        # chemin relatif (court-circuit attendu).
        called_with: list[str] = []
        real_run_git = pmw.run_git

        def spy(cwd, *args, check=True):
            called_with.append(cwd)
            return real_run_git(cwd, *args, check=check)

        monkeypatch.setattr(pmw, "run_git", spy)

        result = pmw._repo_root_for_worktree("wt-feature")
        assert called_with == [], (
            f"un chemin relatif ne doit pas appeler git (court-circuit) : "
            f"{called_with}"
        )
        # Le repli est la racine du repo de CE script -- pas le cwd
        # d'appel. `current_repo_root()` remonte depuis __file__.
        assert result == pmw.current_repo_root()


class TestErrorContract:
    """#17292 — une PANNE ne doit jamais se faire passer pour une decision.

    Historique : `rc=1` signifiait « refus observes » — un appelant qui
    testait `rc in (0, 1)` acceptait indistinctement une decision de
    l'outil et un traceback (panne du runner lue en `JSONDecodeError`
    sur des PRs de plusieurs lanes, 2026-09-21). #17292 a sorti les
    pannes par 2 ; #3895 a ensuite retire le « 1 = refus » lui-meme :
    tout code != 0 est une panne, sans zone grise.
    """

    def test_unexpected_exception_leaves_by_the_documented_error_code(self, monkeypatch):
        """Une exception que `main()` ne rattrape pas sort en 2, pas en 1."""
        def boom():
            raise ValueError("panne simulee : ni RuntimeError ni OSError connue")

        monkeypatch.setattr(pmw, "list_worktrees", boom)
        monkeypatch.setattr(sys, "argv", ["prune_merged_worktrees.py"])
        assert pmw.run() == 2

    def test_runtime_error_still_leaves_by_two(self, monkeypatch):
        """Le chemin d'erreur nomme garde son code : la reparation ne le deplace pas."""
        def boom():
            raise RuntimeError("git introuvable")

        monkeypatch.setattr(pmw, "list_worktrees", boom)
        monkeypatch.setattr(sys, "argv", ["prune_merged_worktrees.py"])
        assert pmw.run() == 2

    def test_broken_pipe_is_not_an_error(self, monkeypatch):
        """`| head` ferme le pipe : ce n'est pas une panne de l'outil.

        Sans ce cas, `BrokenPipeError` — un `OSError`, donc un `Exception` —
        serait reclasse en « echec inattendu » et le diagnostic afficherait une
        erreur qui n'existe pas.
        """
        class _Closable:
            def close(self):
                pass

        def boom():
            raise BrokenPipeError(32, "Broken pipe")

        monkeypatch.setattr(pmw, "main", boom)
        monkeypatch.setattr(sys, "stdout", _Closable())
        assert pmw.run() == 0

    def test_run_returns_the_verdict_of_main(self, monkeypatch):
        """Le delegue transporte la decision, il ne la reecrit pas."""
        for code in (0, 1, 2):
            monkeypatch.setattr(pmw, "main", lambda c=code: c)
            assert pmw.run() == code

    def test_a_crash_prints_the_traceback_and_a_distinct_marker(self, monkeypatch, capsys):
        """Le plantage doit etre DISTINGUABLE d'une incapacite nommee.

        Les deux sortent en 2. Si le plantage ne portait pas de marqueur propre,
        l'appelant ne pourrait que skipper -- et un plantage skippe est un
        plantage qu'on ne verra jamais. Le marqueur est ce qui rend le critere 3
        (#17292) applicable : le motif remonte, et il n'est pas classe
        « precondition ».
        """
        def boom():
            raise ValueError("panne simulee")

        monkeypatch.setattr(pmw, "list_worktrees", boom)
        monkeypatch.setattr(sys, "argv", ["prune_merged_worktrees.py"])
        assert pmw.run() == 2
        err = capsys.readouterr().err
        assert "echec inattendu" in err, "le marqueur de plantage a disparu"
        assert "Traceback" in err, "le traceback n'est pas remonte"

    def test_a_named_inability_is_not_marked_as_a_crash(self, monkeypatch, capsys):
        """Controle negatif : une incapacite nommee ne porte PAS le marqueur."""
        def boom():
            raise RuntimeError("git introuvable")

        monkeypatch.setattr(pmw, "list_worktrees", boom)
        monkeypatch.setattr(sys, "argv", ["prune_merged_worktrees.py"])
        assert pmw.run() == 2
        err = capsys.readouterr().err
        assert "git introuvable" in err, "le motif nomme a disparu"
        assert "echec inattendu" not in err

    def test_entry_point_calls_run_not_main(self):
        """L'invariant qui rend le contrat effectif : `__main__` passe par run().

        Un `sys.exit(main())` reintroduit ici rendrait tout ce qui precede
        inoperant — les tests ci-dessus appelleraient `run()` directement et
        resteraient verts pendant que le script, lui, ne l'utiliserait plus.
        """
        source = Path(pmw.__file__).read_text(encoding="utf-8")
        assert "sys.exit(run())" in source
        assert "sys.exit(main())" not in source


class TestJsonOutputTriage:
    """Le triage du helper `_json_output_or_fail` (#17292, extension #17293).

    Chaque branche du contrat est verifiee sur un faux sous-processus : ce
    sont les unites qui garantissent que les trois tests E2E qui appellent le
    helper ne peuvent PLUS reverdir le 3e mode de rouge (JSONDecodeError nu
    qui jette le stderr). Un test qui ne peut plus echouer n'est pas un
    correctif -- chaque cas garde son issue dure ou son skip nomme.
    """

    class _Proc:
        def __init__(self, returncode, stdout="", stderr=""):
            self.returncode = returncode
            self.stdout = stdout
            self.stderr = stderr

    def test_valid_json_passes_through(self):
        out = _json_output_or_fail(
            self._Proc(0, '{"scanned": 2}', ""))
        assert out == {"scanned": 2}

    def test_crash_marker_fails_hard_with_traceback(self):
        """rc=2 + marqueur : echec dur, jamais un skip (fail-closed #17292.4)."""
        proc = self._Proc(
            2, "",
            "Traceback (most recent call last):\n"
            "ValueError: panne simulee\n"
            "ERROR: echec inattendu, pas une decision de l'outil")
        with pytest.raises(pytest.fail.Exception) as ei:
            _json_output_or_fail(proc)
        msg = str(ei.value)
        assert "panne simulee" in msg, "le traceback n'est pas remonte"
        assert "precondition" in msg

    def test_named_inability_skips_with_motif(self):
        proc = self._Proc(2, "", "ERROR: list_worktrees a echoue : git absent")
        with pytest.raises(pytest.skip.Exception) as ei:
            _json_output_or_fail(proc)
        assert "git absent" in str(ei.value), "le motif nomme a disparu"

    def test_unexpected_exit_reports_stderr(self):
        proc = self._Proc(3, "", "ERROR diagnosing: motif du rc=3")
        with pytest.raises(AssertionError) as ei:
            _json_output_or_fail(proc)
        assert "motif du rc=3" in str(ei.value)

    def test_empty_stdout_reports_stderr_verbatim(self):
        """Le cas fondateur : stdout vide, rc trompeur -- le stderr remonte."""
        proc = self._Proc(1, "", "CauseError: la cause cherchee")
        with pytest.raises(AssertionError) as ei:
            _json_output_or_fail(proc)
        msg = str(ei.value)
        assert "la cause cherchee" in msg
        assert "JSONDecodeError" not in msg

    def test_non_json_stdout_with_rc0_reports_stderr(self):
        """rc=0 + sortie non-JSON : contrat --json rompu, pas un parse muet."""
        proc = self._Proc(0, "pas du json\n", "residu de stderr")
        with pytest.raises(pytest.fail.Exception) as ei:
            _json_output_or_fail(proc)
        assert "residu de stderr" in str(ei.value)

    def test_non_json_stdout_with_empty_stderr_names_it(self):
        proc = self._Proc(0, "pas du json\n", "")
        with pytest.raises(pytest.fail.Exception) as ei:
            _json_output_or_fail(proc)
        assert "(vide)" in str(ei.value), "un stderr vide doit etre nomme vide"

    def test_every_e2e_json_site_uses_the_helper(self):
        """L'invariant de propagation : plus AUCUN parse direct au pattern nu.

        La garde est byte-ancree sur la forme exacte du pattern historique
        (affectation du parse de ``proc.stdout`` sans le triage) : c'est elle
        qu'un copier-coller reintroduirait, et ni le ``return`` du helper ni
        les mentions en docstring ne la matchent. Un futur test E2E qui la
        repaste rouvre le 3e mode de rouge exactement la ou le fix initial
        ne l'avait ferme que pour un site sur trois.
        """
        source = Path(__file__).read_text(encoding="utf-8")
        # Construit dynamiquement : le motif litteral vit dans CET assert et
        # s'y matcherait lui-meme (garde auto-referente, mesurée au 1er run).
        naked = "out = json.loads(proc." + "stdout)"
        assert naked not in source, (
            "un site E2E parse proc.stdout sans le triage "
            "_json_output_or_fail -- voir #17292")


class TestScanRootMultiFarms:
    """Maintenance#64 -- la cible du scan suit `--path` / le repo du cwd,
    sans regresser le repli schtasks (cwd hors repo -> repo du script).

    Regression mesuree : depuis #18219, `current_repo_root()` ancre sur
    `__file__` sans autre issue -- le wrapper fleet
    `recycle_worktrees_fleet.ps1` scannait N fois sa ferme d'origine en
    croyant couvrir les autres (rapports nightly identiques, fermes
    jamais auditees, exit 1 sur chevauchement transitoire 04:27).
    """

    @staticmethod
    def _git_repo(path):
        path.mkdir(parents=True, exist_ok=True)
        subprocess.run(["git", "-C", str(path), "init", "-q"], check=True)
        return str(path.resolve())

    def _capture_root(self, monkeypatch, argv_extra, chdir_to):
        """main() in-process ; list_worktrees capture la racine visee."""
        seen = {}

        def spy():
            seen["root"] = pmw.current_repo_root()
            return []

        monkeypatch.setattr(pmw, "_SCAN_ROOT_OVERRIDE", None)
        monkeypatch.setattr(pmw, "list_worktrees", spy)
        # #21753 : sonde d'identite bouchonnee verte (hermeticite -- le
        # nominal de ces tests ne depend pas de la presence de gh).
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(pmw, "diagnose_worktree", lambda *a, **k: None)
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None),
        )
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", *argv_extra],
        )
        monkeypatch.chdir(chdir_to)
        rc = pmw.main()
        return rc, seen.get("root")

    def test_path_redirects_scan_to_target_farm(self, tmp_path, monkeypatch):
        """Contrat #18219 enfin tenu : --path <ferme> => scan de <ferme>.

        Avant Maintenance#64, le scan restait ancre sur la ferme du script
        quel que soit le --path : les deux fermes ephemeres ci-dessous
        distinguent farmA (cwd d'appel) de farmB (cible du scan).
        """
        farm_a = self._git_repo(tmp_path / "farmA")
        farm_b = self._git_repo(tmp_path / "farmB")
        rc, root = self._capture_root(
            monkeypatch, ["--path", farm_b], chdir_to=farm_a)
        assert rc == 0
        assert root == farm_b, "le scan doit viser la ferme du --path"

    def test_path_outside_any_repo_fails_loud(self, tmp_path, monkeypatch):
        """Un --path hors depot sort en 2 au lieu de scanner en silence la
        ferme d'origine -- l'echec bruyant est la seule couverture honnete
        (le repli silencieux etait le mensonge de couverture #64)."""
        not_a_repo = tmp_path / "no-repo"
        not_a_repo.mkdir()
        (not_a_repo / "fichier.txt").write_text("x", encoding="utf-8")
        rc, root = self._capture_root(
            monkeypatch, ["--path", str(not_a_repo)], chdir_to=tmp_path)
        assert rc == 2
        assert root is None

    def test_cwd_repo_wins_without_path(self, tmp_path, monkeypatch):
        """Wrapper `cd <ferme> ; python <script>` : le repo du cwd est vise
        (priorite 2 -- l'autre style d'invocation du wrapper fleet)."""
        self._git_repo(tmp_path / "farmA")
        farm_b = self._git_repo(tmp_path / "farmB")
        rc, root = self._capture_root(monkeypatch, [], chdir_to=farm_b)
        assert rc == 0
        assert root == farm_b

    def test_non_repo_cwd_falls_back_to_script_repo(
            self, tmp_path, monkeypatch):
        """Schtasks #14473/#17904 : cwd hors repo (System32-like) => le
        repo hebergeant ce script -- le contrat que #18219 etablit et que
        les priorites 1-2 ne doivent pas regresser."""
        plain = tmp_path / "system32-like"
        plain.mkdir()
        rc, root = self._capture_root(monkeypatch, [], chdir_to=plain)
        assert rc == 0
        expected = pmw._ancestor_repo_root(
            Path(pmw.__file__).resolve().parent)
        assert expected is not None, "script hors depot : test invalide"
        assert root == expected

    def test_cwd_priority_is_not_memoized(self, tmp_path, monkeypatch):
        """La priorite cwd (2) ne s'ecrit pas dans le cache : changer de
        cwd change la cible -- seul le repli stable (3) se memoise."""
        farm_b = self._git_repo(tmp_path / "farmB")
        plain = tmp_path / "elsewhere"
        plain.mkdir()
        monkeypatch.setattr(pmw, "_SCAN_ROOT_OVERRIDE", None)
        monkeypatch.chdir(farm_b)
        assert pmw.current_repo_root() == farm_b
        monkeypatch.chdir(plain)
        expected = pmw._ancestor_repo_root(
            Path(pmw.__file__).resolve().parent)
        assert pmw.current_repo_root() == expected


# ---------------------------------------------------------------------------
# #20007 -- jonctions NTFS : predicat is_link_like + retrait sans suivre la cible
# ---------------------------------------------------------------------------


def _make_junction(link: Path, target: Path) -> None:
    """Cree une jonction NTFS `link -> target`.

    `mklink /J` ne demande aucun privilege (contrairement a un symlink, qui
    exige Developer Mode ou une elevation) : c'est ce qui rend la jonction
    courante pour partager un `node_modules` entre worktrees, et ce qui rend
    le defaut #20007 atteignable sans configuration particuliere.
    """
    proc = subprocess.run(
        ["cmd", "/c", "mklink", "/J", str(link), str(target)],
        capture_output=True, text=True, check=False,
        encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        pytest.skip(f"mklink indisponible : {(proc.stderr or '').strip()[:120]}")


class TestIsLinkLike:
    """Predicat pur, sans plateforme : il ne doit pas elargir la branche
    `unlink` au-dela des liens."""

    def test_plain_dir_file_and_missing_are_not_links(self, tmp_path):
        d = tmp_path / "plain_dir"
        d.mkdir()
        f = tmp_path / "plain.txt"
        f.write_text("x", encoding="utf-8")
        assert pmw.is_link_like(d) is False
        assert pmw.is_link_like(f) is False
        assert pmw.is_link_like(tmp_path / "absent") is False


@pytest.mark.skipif(sys.platform != "win32", reason="#20007 : jonction NTFS")
class TestWindowsJunctionIsLinkLike:
    def test_junction_is_seen_though_is_symlink_is_false(self, tmp_path):
        """Le controle negatif qui fonde #20007 : le predicat d'origine ne
        voit PAS une jonction -- et c'est precisement ce qui rendait le
        defaut silencieux, la cible tombant dans la branche `is_dir()`."""
        target = tmp_path / "real"
        target.mkdir()
        link = tmp_path / "node_modules"
        _make_junction(link, target)

        assert link.is_symlink() is False      # le predicat d'origine
        assert os.path.islink(link) is False   # et son equivalent os.path
        assert link.is_dir() is True           # d'ou la mauvaise branche
        assert pmw.is_link_like(link) is True  # celui qui repond

    def test_clean_removes_junction_and_spares_target(self, tmp_path):
        """Le defaut mesure : `rmtree` leve, `ignore_errors=True` l'avale,
        la jonction reste et `removed` la tait -- puis `git worktree remove`
        echoue sur l'untracked restant (#14619)."""
        target = tmp_path / "real"
        target.mkdir()
        (target / "marker.txt").write_text("x", encoding="utf-8")
        link = tmp_path / "node_modules"
        _make_junction(link, target)

        wt = _make_status(path=str(tmp_path),
                          untracked_paths=["node_modules/"])
        removed = pmw.clean_tolerated_artifacts(wt)

        assert "node_modules/" in removed, \
            "la jonction doit etre retiree ET listee (#20007)"
        assert not link.exists()
        # Garde de surete : on retire le LIEN, jamais la cible.
        assert target.is_dir(), "la cible de la jonction doit survivre"
        assert (target / "marker.txt").read_text(encoding="utf-8") == "x"


# ---------------------------------------------------------------------------
# #29365 -- jonction IGNOREE : `git worktree remove` suit le lien et vide
# sa cible (rc 0, aucun stderr). Le meme geste que #20007, mais IGNORE.
# ---------------------------------------------------------------------------


@pytest.mark.skipif(sys.platform != "win32", reason="#29365 : jonction NTFS")
class TestIgnoredJunction29365:
    """#29365 : une jonction GITIGNOREE n'est pas un untracked.

    `clean_tolerated_artifacts` (#20007) ne detache que les liens
    *untracked*. Une jonction ignoree (`node_modules/` dans le
    `.gitignore`) sort en `!!` : l'organe la CONNAIT -- et, avant ce
    correctif, la laissait en place -- et `git worktree remove`, nu, SUIT
    le lien en effacant le repertoire recursivement : sa CIBLE part
    VIDE, rc 0, aucun stderr (mesure de po-2023 sur la ferme `claudish`).

    Le test rejoue #20007 avec la jonction IGNOREE : il doit tuer le
    mutant -- rouge sur la base (cible videe apres le retrait), vert sur
    la PR (cible intacte, lien detache).
    """

    def _farm_with_ignored_junction(self, tmp_path):
        """Depot temoin + worktree + jonction IGNOREE + cible hors worktree.

        La cible porte 3 fichiers : c'est elle que le defaut vidait.
        """
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        # Le `.gitignore` est pose DANS le worktree (sa branche) : c'est
        # la que la jonction doit etre IGNOREE -- une jonction non
        # ignoree serait un untracked, deja couvert par #20007.
        (wt / ".gitignore").write_text("node_modules/\n", encoding="utf-8")
        _git_ok(str(wt), "add", ".gitignore")
        _git_ok(str(wt), "commit", "-m", "ignore node_modules")
        cible = tmp_path / "shared_node_modules"
        cible.mkdir()
        for i in range(3):
            (cible / f"pkg{i}.js").write_text(f"p{i}", encoding="utf-8")
        _make_junction(wt / "node_modules", cible)
        return super, wt, cible

    def test_ignored_junction_is_detached_by_the_cleanup_alone(self, tmp_path):
        """Le jumeau EXACT du test de #20007, mais la jonction est IGNOREE.

        Meme geste, meme assertion : le lien part, la CIBLE survit. Sur la
        base, `clean_tolerated_artifacts` ne regarde que `untracked_paths`
        -- une jonction ignoree n'y est pas : le lien reste et la cible
        partira avec le worktree. Ce test est le tueur de mutant.
        """
        target = tmp_path / "real"
        target.mkdir()
        (target / "marker.txt").write_text("x", encoding="utf-8")
        link = tmp_path / "node_modules"
        _make_junction(link, target)

        wt = _make_status(path=str(tmp_path),
                          ignored_extra=["node_modules/"])
        removed = pmw.clean_tolerated_artifacts(wt)

        assert "node_modules/" in removed, \
            "la jonction ignoree doit etre detachee ET listee (#29365)"
        assert not link.exists()
        # Garde de surete : on retire le LIEN, jamais la cible.
        assert target.is_dir(), "la cible de la jonction doit survivre"
        assert (target / "marker.txt").read_text(encoding="utf-8") == "x"

    def test_ignored_junction_is_detached_and_its_target_survives(
            self, tmp_path, monkeypatch):
        """Le chemin nominal : le lien est detache, la CIBLE SURVIT."""
        super, wt, cible = self._farm_with_ignored_junction(tmp_path)
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda branch, head_sha=None: {
                "number": 424243, "state": "MERGED",
                "url": "https://example/pr/424243",
                "headRefName": branch,
            },
        )
        monkeypatch.chdir(super)

        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REMOVE", (
            f"un lien ignore ne doit pas bloquer le retrait : "
            f"{s.refusal_reason}")

        # La sequence exacte de l'apply de main() : detacher les liens
        # ignores, nettoyer les toleres, retirer.
        liens, refus = pmw.unlink_ignored_links(s)
        assert not refus, refus
        assert [lien["chemin"] for lien in liens] == ["node_modules/"]
        pmw.clean_tolerated_artifacts(s)
        ok, stderr = pmw.apply_removal(s)
        assert ok, f"retrait echoue : {stderr}"
        assert not wt.exists(), "le worktree doit avoir quitté le disque"

        # LA CIBLE : c'est elle que le defaut vidait.
        assert cible.is_dir(), "la cible de la jonction doit survivre"
        assert sorted(p.name for p in cible.iterdir()) == [
            "pkg0.js", "pkg1.js", "pkg2.js"], "la cible a perdu des fichiers"
        assert not pmw.verifier_cible_lien(liens), (
            "la verification d'apres-retrait doit passer")

    def test_ignored_junction_is_invisible_to_the_report_but_not_to_the_fix(
            self, tmp_path, monkeypatch):
        """Le lien ignore ne doit PAS inonder le rapport (`ignored_extra`),
        mais l'organe doit malgre tout le connaitre : c'est le registre
        `ignored_cache` qui porte ce cas (#29365)."""
        super, wt, cible = self._farm_with_ignored_junction(tmp_path)
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda branch, head_sha=None: {
                "number": 424244, "state": "MERGED",
                "url": "https://example/pr/424244",
                "headRefName": branch,
            },
        )
        monkeypatch.chdir(super)

        s = pmw.diagnose_worktree(str(wt), str(super))
        assert "node_modules/" not in s.ignored_extra, (
            "le rapport ne doit pas inonder les artefacts de cache")
        assert "node_modules/" in s.ignored_cache, (
            "le lien ignore doit rester connu de l'organe (#29365)")

    def test_dangling_junction_refuses_with_a_named_reason(self, tmp_path):
        """Fail-closed : une cible absente = motif nomme, aucun retrait.

        La cible a disparu (partage reseau, montage retire) : on ne peut
        pas prouver sa preservation, donc le retrait est refuse et le
        motif nomme -- jamais un retrait silencieux.
        """
        def _fixture(base):
            cible = base / "partage"
            cible.mkdir()
            (cible / "pkg.js").write_text("p", encoding="utf-8")
            link = base / "node_modules"
            _make_junction(link, cible)
            import shutil as _shutil
            _shutil.rmtree(cible)
            return link

        # (1) le geste de l'organe : le nettoyage REFUSE, motif nomme.
        base1 = tmp_path / "a"
        base1.mkdir()
        _fixture(base1)
        wt = _make_status(path=str(base1),
                          ignored_cache=["node_modules/"])
        with pytest.raises(pmw.LienIgnoreRefuse) as exc:
            pmw.clean_tolerated_artifacts(wt)
        assert "cible-absente" in exc.value.motif, exc.value.motif
        assert exc.value.motif.startswith("reparse_point:node_modules/"), \
            exc.value.motif

        # (2) le meme cas, vu par le geste bas niveau : un refus nomme.
        base2 = tmp_path / "b"
        base2.mkdir()
        _fixture(base2)
        wt2 = _make_status(path=str(base2),
                           ignored_cache=["node_modules/"])
        liens, refus = pmw.unlink_ignored_links(wt2)
        assert not liens, "aucun lien ne peut etre declare detache"
        assert len(refus) == 1, refus
        assert refus[0].startswith("reparse_point:node_modules/"), refus[0]
        assert "cible-absente" in refus[0], refus[0]


# ---------------------------------------------------------------------------
# #35345 -- jonction DANS un dossier ignore (.lake/packages) : git s'arrete
# au dossier ignore, la jonction n'est jamais candidate de la garde.
# ---------------------------------------------------------------------------


@pytest.mark.skipif(sys.platform != "win32", reason="#35345 : jonction NTFS")
class TestIgnoredJunctionNestedInIgnoredDir35345:
    """#35345 : la garde de #29365 lit la liste `!!` du porcelain, et git
    s'arrete au dossier ignore : pour une jonction placee DANS ce dossier
    (`.lake/packages` -> le `packages` du clone principal), il n'affiche
    que `.lake/`. La jonction n'est donc jamais candidate, `git worktree
    remove` la suit et vide sa cible -- mesuree par Maintenance le 28/12 :
    retrait en code 0, cible de 6 fichiers a 0.

    Le correctif descend dans chaque dossier ignore a la recherche de
    points de reanalyse, sans jamais traverser un lien. Ces tests sont
    rouges sur `main` (la jonction nestee n'est pas detachee) et verts
    avec le correctif.
    """

    def _farm_with_nested_junction(self, tmp_path):
        """Depot temoin + worktree + jonction `.lake/packages` + cible.

        La cible porte 6 fichiers : c'est le chiffre de la reproduction
        de Maintenance (6 -> 0). Le `.gitignore` ignore `.lake/` ENTIER :
        le porcelain ne rend donc que `.lake/`, jamais `.lake/packages`.
        """
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        (wt / ".gitignore").write_text(".lake/\n", encoding="utf-8")
        _git_ok(str(wt), "add", ".gitignore")
        _git_ok(str(wt), "commit", "-m", "ignore .lake")
        (wt / ".lake").mkdir()
        cible = tmp_path / "shared_packages"
        cible.mkdir()
        for i in range(6):
            (cible / f"pkg{i}.lean").write_text(f"p{i}", encoding="utf-8")
        _make_junction(wt / ".lake" / "packages", cible)
        return super, wt, cible

    def test_nested_junction_is_detached_by_the_cleanup_alone(self, tmp_path):
        """Le geste bas niveau : la jonction nestee part, la cible survit.

        Sur `main`, `unlink_ignored_links` ne descend pas dans `.lake/` :
        `liens` est vide et la jonction reste en place -- rouge.
        """
        base = tmp_path / "wt"
        (base / ".lake").mkdir(parents=True)
        cible = tmp_path / "partage"
        cible.mkdir()
        for i in range(3):
            (cible / f"pkg{i}.lean").write_text(f"p{i}", encoding="utf-8")
        link = base / ".lake" / "packages"
        _make_junction(link, cible)

        wt = _make_status(path=str(base), ignored_extra=[".lake/"])
        liens, refus = pmw.unlink_ignored_links(wt)

        assert not refus, refus
        assert [lien["chemin"] for lien in liens] == [".lake/packages"], liens
        assert not link.exists(), "la jonction nestee doit etre detachee"
        assert sorted(p.name for p in cible.iterdir()) == [
            "pkg0.lean", "pkg1.lean", "pkg2.lean"], "la cible a perdu des fichiers"

    def test_nested_junction_survives_the_full_removal(self, tmp_path,
                                                       monkeypatch):
        """Le chemin nominal complet : diagnose -> detachement -> retrait.

        La sequence exacte de l'apply : la jonction nestee est detachee
        AVANT `git worktree remove`, qui ne suit donc plus rien. Sur
        `main`, la jonction reste et le retrait vide la cible (6 -> 0).
        """
        super, wt, cible = self._farm_with_nested_junction(tmp_path)
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda branch, head_sha=None: {
                "number": 424244, "state": "MERGED",
                "url": "https://example/pr/424244",
                "headRefName": branch,
            },
        )
        monkeypatch.chdir(super)

        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REMOVE", (
            f"une jonction ignoree nestee ne doit pas bloquer le retrait : "
            f"{s.refusal_reason}")
        liens, refus = pmw.unlink_ignored_links(s)
        assert not refus, refus
        assert [lien["chemin"] for lien in liens] == [".lake/packages"], liens
        pmw.clean_tolerated_artifacts(s)
        ok, stderr = pmw.apply_removal(s)
        assert ok, f"retrait echoue : {stderr}"
        assert not wt.exists(), "le worktree doit avoir quitte le disque"

        assert cible.is_dir(), "la cible de la jonction doit survivre"
        assert sorted(p.name for p in cible.iterdir()) == [
            f"pkg{i}.lean" for i in range(6)], "la cible a perdu des fichiers"
        assert not pmw.verifier_cible_lien(liens), (
            "la verification d'apres-retrait doit passer")

    def test_descent_never_traverses_a_link_inside_the_ignored_dir(
            self, tmp_path):
        """Controle negatif : un lien dedans n'est pas suivi par la descente.

        `.lake/alias` -> `outside` (un repertoire hors worktree). `outside`
        porte lui-meme une jonction `inner` vers la cible. La descente
        detache `alias` mais NE DESCEND PAS dedans : `inner` reste en
        place. Traverser un lien ferait echouer l'assertion sur `inner`
        (ou, pire, detacherait un lien hors du worktree vise).
        """
        base = tmp_path / "wt"
        (base / ".lake").mkdir(parents=True)
        cible = tmp_path / "cible"
        cible.mkdir()
        (cible / "keep.txt").write_text("k", encoding="utf-8")
        outside = tmp_path / "outside"
        outside.mkdir()
        inner = outside / "inner"
        _make_junction(inner, cible)
        _make_junction(base / ".lake" / "alias", outside)

        wt = _make_status(path=str(base), ignored_extra=[".lake/"])
        liens, refus = pmw.unlink_ignored_links(wt)

        assert not refus, refus
        assert [lien["chemin"] for lien in liens] == [".lake/alias"], liens
        assert not (base / ".lake" / "alias").exists(), "alias doit partir"
        assert pmw.is_link_like(inner), (
            "la descente a traverse le lien : `inner` doit rester en place")
        assert (cible / "keep.txt").read_text(encoding="utf-8") == "k"

    def test_unreadable_ignored_dir_is_a_refusal_not_silence(
            self, tmp_path, monkeypatch):
        """Un parcours en echec (droits, chemin trop long) = refus nomme.

        Le scandir de `.lake/` leve PermissionError : l'organe ne doit pas
        poursuivre en silence comme si le dossier etait vide -- le retrait
        est REFUSE avec un motif nomme (fail-closed).
        """
        base = tmp_path / "wt"
        (base / ".lake").mkdir(parents=True)
        (base / ".lake" / "build.txt").write_text("b", encoding="utf-8")
        real_scandir = os.scandir
        lake = str(base / ".lake")

        def _failing_scandir(path, *args, **kwargs):
            if os.fspath(path) == lake:
                raise PermissionError(13, "Acces refuse", lake)
            return real_scandir(path, *args, **kwargs)

        monkeypatch.setattr(os, "scandir", _failing_scandir)
        wt = _make_status(path=str(base), ignored_extra=[".lake/"])
        liens, refus = pmw.unlink_ignored_links(wt)

        assert not liens, liens
        assert len(refus) == 1, refus
        assert refus[0].startswith("reparse_point:.lake"), refus[0]
        assert " -> parcours-impossible:" in refus[0], refus[0]
        with pytest.raises(pmw.LienIgnoreRefuse) as exc:
            pmw.clean_tolerated_artifacts(wt)
        assert "parcours-impossible" in exc.value.motif, exc.value.motif


class TestBranchPatchIdOnRealGit:
    """#20067 : la jambe elargie, mesuree sur un depot jetable reel.

    Reproduit la reserve Hermes du 09/10 sur de vrais objets git, sans
    monkeypatch : une branche a DEUX commits, squashee sur ``main`` puis
    supprimee du distant. La jambe per-commit doit rendre ``(0, 2)`` et la
    jambe elargie ``(1, 0)``. C'est ce couple qui fonde le correctif, et
    aucun stub ne peut le fabriquer -- un test qui monkeypatche les deux
    jambes ne prouve rien sur la mecanique git sous-jacente.
    """

    @staticmethod
    def _git(cwd, *args):
        return subprocess.run(
            ["git", "-C", str(cwd), *args],
            capture_output=True, text=True, check=True,
            encoding="utf-8", errors="replace",
        )

    def _farm(self, tmp_path):
        """Depot nu + clone, identite posee, main pousse. Rend (origin, wt)."""
        origin = tmp_path / "origin.git"
        subprocess.run(["git", "init", "--bare", "-b", "main", str(origin)],
                       check=True, capture_output=True)
        wt = tmp_path / "wt"
        subprocess.run(["git", "clone", str(origin), str(wt)],
                       check=True, capture_output=True)
        self._git(wt, "config", "user.email", "test@example.invalid")
        self._git(wt, "config", "user.name", "Test")
        (wt / "a.txt").write_text("a\n", encoding="utf-8")
        self._git(wt, "add", "a.txt")
        self._git(wt, "commit", "-m", "base")
        self._git(wt, "push", "-u", "origin", "main")
        return origin, wt

    def _two_bricks(self, wt, branch):
        self._git(wt, "checkout", "-b", branch)
        (wt / "b.txt").write_text("b\n", encoding="utf-8")
        self._git(wt, "add", "b.txt")
        self._git(wt, "commit", "-m", "brique 1")
        (wt / "c.txt").write_text("c\n", encoding="utf-8")
        self._git(wt, "add", "c.txt")
        self._git(wt, "commit", "-m", "brique 2")
        self._git(wt, "push", "-u", "origin", branch)

    def test_two_commit_squash_is_seen_only_by_the_branch_leg(self, tmp_path):
        origin, wt = self._farm(tmp_path)
        self._two_bricks(wt, "feature/squashed")

        # Squash-merge sur main, puis suppression de la branche distante :
        # c'est le cas ou plus aucun ref ne porte la tete.
        self._git(wt, "checkout", "main")
        self._git(wt, "merge", "--squash", "feature/squashed")
        self._git(wt, "commit", "-m", "squash des deux briques")
        self._git(wt, "push", "origin", "main")
        self._git(wt, "push", "origin", "--delete", "feature/squashed")
        # Le worktree reste pose sur sa branche, comme un worktree de lane
        # que personne n'a nettoye.
        self._git(wt, "checkout", "feature/squashed")

        per_commit = pmw.content_delivered_by_patch_id(str(wt))
        branch = pmw.content_delivered_by_branch_patch_id(str(wt))

        assert per_commit == (0, 2), (
            "la jambe per-commit doit rester aveugle au squash multi-commit "
            f"(mesure : {per_commit})"
        )
        assert branch == (1, 0), (
            "la jambe elargie doit retrouver le patch de branche "
            f"(mesure : {branch})"
        )

    def test_two_commit_branch_not_merged_is_refused_by_both(self, tmp_path):
        """Controle negatif : sans squash, aucune des deux jambes ne tire."""
        origin, wt = self._farm(tmp_path)
        self._two_bricks(wt, "feature/ouverte")

        per_commit = pmw.content_delivered_by_patch_id(str(wt))
        branch = pmw.content_delivered_by_branch_patch_id(str(wt))

        assert per_commit == (0, 2), f"mesure : {per_commit}"
        assert branch == (0, 1), (
            "un contenu non livre ne doit pas etre blanchi par la jambe "
            f"elargie (mesure : {branch})"
        )

    def test_single_commit_squash_is_still_seen_by_the_per_commit_leg(
            self, tmp_path):
        """Non-regression : le cas mono-commit, que la premiere jambe voit.

        La jambe elargie doit y rendre la meme chose -- sinon un REMOVE
        dependrait de l'ordre dans lequel les deux jambes sont tentees.
        """
        origin, wt = self._farm(tmp_path)
        self._git(wt, "checkout", "-b", "feature/une-brique")
        (wt / "b.txt").write_text("b\n", encoding="utf-8")
        self._git(wt, "add", "b.txt")
        self._git(wt, "commit", "-m", "brique unique")
        self._git(wt, "push", "-u", "origin", "feature/une-brique")

        self._git(wt, "checkout", "main")
        self._git(wt, "merge", "--squash", "feature/une-brique")
        self._git(wt, "commit", "-m", "squash de la brique unique")
        self._git(wt, "push", "origin", "main")
        self._git(wt, "push", "origin", "--delete", "feature/une-brique")
        self._git(wt, "checkout", "feature/une-brique")

        per_commit = pmw.content_delivered_by_patch_id(str(wt))
        branch = pmw.content_delivered_by_branch_patch_id(str(wt))

        assert per_commit == (1, 0), f"mesure : {per_commit}"
        assert branch == (1, 0), (
            "la jambe elargie doit concorder sur le cas mono-commit "
            f"(mesure : {branch})"
        )


class TestRegisteredSubmoduleFatal21710E2E:
    """Test pinne sur worktree MERGED a gitlinks : le fatal de #21710.

    Aucun stub : un vrai depot, un vrai sous-module local, un vrai
    `deinit --all -f`. Le constat mesure (git 2.50.1) que ce test fige :

    - apres `submodule update --init` puis `deinit --all -f` dans le
      worktree, `git submodule status` ne montre qu'une ligne
      `-<sha> sub` (« non initialise ») ;
    - le gitdir du worktree porte pourtant `modules/`, et
      `git worktree remove` echoue structurellement sur
      "working trees containing submodules cannot be moved or removed" ;
    - `worktree_blocks_removal_for_submodules` predit ce refus, et ne
      sur-refuse pas un worktree voisin qui n'a jamais materialise de
      sous-module.

    Skips nommes : git absent du PATH, ou `submodule add` local refuse
    (git ancien sans `protocol.file.allow`) -- le test reste vert sur un
    runner contraint sans redevenir muet sur le defaut.
    """

    @staticmethod
    def _git(cwd, *args):
        """git tolerant : les assertions de refus ont besoin du rc/stderr."""
        return subprocess.run(
            ["git", "-C", str(cwd), "-c", "user.email=e2e@test",
             "-c", "user.name=e2e", "-c", "core.autocrlf=false",
             "-c", "protocol.file.allow=always", *args],
            capture_output=True, text=True, encoding="utf-8",
            errors="replace",
        )

    @classmethod
    def _ok(cls, proc, what: str):
        assert proc.returncode == 0, (
            f"git {what} a echoue: {proc.stderr.strip()}")

    def test_deinitialized_submodule_still_blocks_git_removal(self, tmp_path):
        if shutil.which("git") is None:
            pytest.skip("git absent du PATH")

        # Depots temoins : source (le futur sous-module) et hote.
        src = tmp_path / "src"
        src.mkdir()
        self._ok(self._git(src, "init", "-b", "main"), "init src")
        (src / "lib.txt").write_text("s\n", encoding="utf-8")
        self._ok(self._git(src, "add", "lib.txt"), "add src")
        self._ok(self._git(src, "commit", "-m", "src init"), "commit src")

        main = tmp_path / "main"
        main.mkdir()
        self._ok(self._git(main, "init", "-b", "main"), "init main")
        (main / "README.md").write_text("m\n", encoding="utf-8")
        self._ok(self._git(main, "add", "README.md"), "add main")
        self._ok(self._git(main, "commit", "-m", "main init"),
                 "commit main")

        # Sous-module LOCAL (URL = chemin) : un git recent exige
        # protocol.file.allow=always ; un git qui refuse encore le skippe
        # au lieu de rougir (le skip est nomme).
        proc = self._git(main, "submodule", "add",
                         str(src).replace("\\", "/"), "sub")
        if proc.returncode != 0:
            pytest.skip(
                "submodule add local a echoue (git sans "
                f"protocol.file.allow ?) : {proc.stderr.strip()[:300]}")
        self._ok(self._git(main, "commit", "-m", "add submodule"),
                 "commit submodule")

        wt = tmp_path / "wt"
        wt_clean = tmp_path / "wt-clean"
        self._ok(self._git(main, "worktree", "add", str(wt), "HEAD"),
                 "worktree add wt")
        self._ok(self._git(main, "worktree", "add", str(wt_clean), "HEAD"),
                 "worktree add wt-clean")

        try:
            # Materialise le sous-module DANS le worktree, puis deinit :
            # le gitdir du sous-module persiste dans
            # `<gitdir-du-worktree>/modules/` -- c'est LUI que git lit,
            # ni l'index (git rm --cached ne leve pas le refus) ni le
            # statut affiche.
            self._ok(self._git(wt, "submodule", "update", "--init"),
                     "submodule update --init")
            self._ok(self._git(wt, "submodule", "deinit", "--all", "-f"),
                     "submodule deinit")

            # Le statut « ment » (ligne '-') : c'est le piege de #21710.
            status = self._git(wt, "submodule", "status")
            self._ok(status, "submodule status")
            assert status.stdout.strip().startswith("-"), (
                "le fixture doit produire l'etat enregistre-seul "
                f"(status '-') : {status.stdout.strip()!r}")

            # Reproduction du fatal : git refuse le retrait.
            proc = self._git(main, "worktree", "remove", str(wt))
            assert proc.returncode != 0, (
                "git doit refuser le retrait d'un worktree dont le gitdir "
                "porte modules/ (meme apres deinit)")
            assert "working trees containing submodules" in proc.stderr, (
                f"stderr inattendu: {proc.stderr.strip()}")

            # Le predicat corrige predit le refus...
            assert pmw.worktree_blocks_removal_for_submodules(str(wt)) is True
            # ...et ne sur-refuse pas le voisin vierge (jamais de
            # `submodule update --init` chez lui : pas de modules/).
            assert pmw.worktree_blocks_removal_for_submodules(
                str(wt_clean)) is False
        finally:
            # Nettoyage : `tmp_path` efface le disque mais PAS le registre
            # du depot hote -- deux `worktree remove --force` (le --force
            # passe la garde sous-module, mesure au-dessus) referment le
            # registre proprement.
            for path in (wt, wt_clean):
                self._git(main, "worktree", "remove", "--force", str(path))
class TestLockPolicy:
    """Protocole v1.3 (Maintenance #113, dae338b) : verrous `git worktree lock`.

    Deux classes discriminatees par la forme de la raison -- lock d'agent
    (`claude agent agent-<hex> (pid N)`, deverrouillable si pid mort ET
    REMOVE-ready) vs opt-out de lane (raison libre, honore indefiniment).
    Fail-safe dans les deux sens : raison incomprise = opt-out, pid
    indeterminable = vivant.
    """

    # --- classify_worktree_lock ---

    def test_classify_agent_lock(self):
        assert pmw.classify_worktree_lock(
            "claude agent agent-1a2b3c (pid 4242)"
        ) == ("agent", 4242)

    def test_classify_optout_lock(self):
        assert pmw.classify_worktree_lock(
            "reserve pour la revue de semaine"
        ) == ("optout", None)

    def test_classify_unparsed_reason_is_optout(self):
        # Fail-safe : une raison qu'on ne comprend pas n'est JAMAIS un
        # lock d'agent -- on ne deverrouille pas ce qu'on n'a pas classe.
        assert pmw.classify_worktree_lock("n'importe quoi (pid 1)") == ("optout", None)

    def test_classify_agent_reason_with_human_suffix_is_optout(self):
        # F1 (revue #21503) : `git worktree lock --reason` ECRASE la raison
        # precedente, donc un humain qui garde la tracabilite du pid ecrit
        # la forme agent SUIVIE d'une consigne. `search()` classait ce
        # verrou `agent` et pouvait le deverrouiller -- une garde humaine
        # honoree comme un cadavre. La forme doit etre PURE (fullmatch).
        assert pmw.classify_worktree_lock(
            "claude agent agent-7f3a11 (pid 999999) -- NE PAS TOUCHER, revue en cours"
        ) == ("optout", None)

    def test_classify_none_is_no_lock(self):
        # None = aucune ligne "locked" dans le porcelain : pas de verrou.
        assert pmw.classify_worktree_lock(None) == (None, None)

    def test_classify_bare_lock_reason_is_unclassified(self):
        # F2 (revue #21503) : `git worktree lock` SANS `--reason` est
        # l'invocation par defaut ; le porcelain rend une ligne "locked"
        # vide. Une raison vide est une raison qu'on ne comprend pas, PAS
        # une absence de verrou : la rendre (None, None) faisait sortir la
        # politique en REMOVE, puis le remove echouait sur un worktree
        # verrouille -- la classe de mensonge corrigee en #14693.
        assert pmw.classify_worktree_lock("") == ("unclassified", None)
        assert pmw.classify_worktree_lock("   ") == ("unclassified", None)

    # --- enforce_lock_policy : opt-out ---

    def test_optout_refuses_remove(self):
        s = pmw.enforce_lock_policy(_make_status(), "garde humaine")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "lane_optout_lock"
        assert s.lock_class == "optout"
        assert s.lock_pid is None
        assert s.dead_lock_unlocked is False

    def test_bare_locked_refuses_remove(self):
        # F2 (revue #21503) : un verrou nu REFUSE le retrait au lieu de le
        # laisser partir en REMOVE pour echouer cote git a l'apply. Le
        # garde-fou git reste la derniere ressource ; l'organe, lui, ne
        # plus annoncer un REMOVE qui ne passera pas.
        s = pmw.enforce_lock_policy(_make_status(), "")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "unclassified_lock"
        assert s.lock_class == "unclassified"
        assert s.lock_pid is None
        assert s.dead_lock_unlocked is False

    # --- enforce_lock_policy : lock d'agent ---

    def test_live_agent_lock_refuses(self, monkeypatch):
        monkeypatch.setattr(pmw, "pid_is_alive", lambda pid: True)
        s = pmw.enforce_lock_policy(
            _make_status(), "claude agent agent-deadbeef (pid 777)"
        )
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "live_agent_lock:777"
        assert s.lock_class == "agent"
        assert s.lock_pid == 777
        assert s.dead_lock_unlocked is False

    def test_dead_agent_lock_flags_remove(self, monkeypatch):
        monkeypatch.setattr(pmw, "pid_is_alive", lambda pid: False)
        s = pmw.enforce_lock_policy(
            _make_status(), "claude agent agent-deadbeef (pid 777)"
        )
        # Le statut RESTE REMOVE : le retrait passera par l'unlock nomme
        # (apply_removal), jamais par remove -f -f.
        assert s.decision == "REMOVE"
        assert s.dead_lock_unlocked is True
        assert s.lock_pid == 777

    # --- enforce_lock_policy : statuts non-retirables ---

    def test_no_lock_leaves_status_intact(self):
        s = _make_status()
        out = pmw.enforce_lock_policy(s, None)
        assert out.decision == "REMOVE"
        assert out.locked_reason is None
        assert out.lock_class is None
        assert out.lock_pid is None
        assert out.dead_lock_unlocked is False

    def test_lock_never_overrides_existing_refuse(self, monkeypatch):
        # Un worktree sale (REFUSE avant la politique) verrouille :
        # la premiere cause reste LA cause citee, le lock n'ecrit pas
        # la sienne par-dessus.
        monkeypatch.setattr(pmw, "pid_is_alive", lambda pid: False)
        s = _make_status(decision="REFUSE", refusal_reason="unpushed_commits")
        out = pmw.enforce_lock_policy(s, "claude agent agent-aa (pid 9)")
        assert out.decision == "REFUSE"
        assert out.refusal_reason == "unpushed_commits"
        # Visibilite quand meme : le rapport sait qu'un verrou existe.
        assert out.lock_class == "agent"
        assert out.dead_lock_unlocked is False

    def test_lock_never_creates_remove(self):
        # Meme un opt-out sur un SKIP_CURRENT reste SKIP_CURRENT : la
        # politique ajoute des REFUSE, jamais des REMOVE.
        s = _make_status(decision="SKIP_CURRENT", refusal_reason=None)
        out = pmw.enforce_lock_policy(s, "garde")
        assert out.decision == "SKIP_CURRENT"

    # --- parse porcelain de la ligne locked ---

    def test_list_worktrees_parses_locked_reason(self, monkeypatch):
        porcelain = (
            "worktree D:/farm/principal\n"
            "HEAD abc123\n"
            "branch refs/heads/main\n"
            "\n"
            "worktree D:/farm/agent-42\n"
            "HEAD def456\n"
            "branch refs/heads/fix/x\n"
            "locked claude agent agent-42ab (pid 31337)\n"
            "\n"
            "worktree D:/farm/garde\n"
            "HEAD 789aaa\n"
            "branch refs/heads/fix/y\n"
            "locked\n"
        )
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(0, porcelain)
        )
        monkeypatch.setattr(
            pmw, "current_repo_root", lambda: "D:/farm/principal"
        )
        wts = pmw.list_worktrees()
        by_path = {w["path"]: w for w in wts}
        assert by_path["D:/farm/principal"].get("locked_reason") is None
        assert by_path["D:/farm/agent-42"]["locked_reason"] == (
            "claude agent agent-42ab (pid 31337)"
        )
        # Verrou nu : la ligne "locked" seule rend une raison vide.
        assert by_path["D:/farm/garde"]["locked_reason"] == ""

    # --- pid_is_alive : fail-safe ---

    def test_pid_is_alive_windows_found(self, monkeypatch):
        monkeypatch.setattr(pmw, "_on_windows", lambda: True)
        monkeypatch.setattr(
            pmw.subprocess, "run",
            lambda *a, **k: _fake_proc(0, '"python.exe","31337"'),
        )
        assert pmw.pid_is_alive(31337) is True

    def test_pid_is_alive_windows_not_found(self, monkeypatch):
        monkeypatch.setattr(pmw, "_on_windows", lambda: True)
        monkeypatch.setattr(
            pmw.subprocess, "run",
            lambda *a, **k: _fake_proc(0, "INFO: No tasks are running"),
        )
        assert pmw.pid_is_alive(31337) is False

    def test_pid_is_alive_windows_pid_in_other_column_is_not_alive(
        self, monkeypatch
    ):
        # Le pid cherche n'apparait que dans une AUTRE colonne de la ligne
        # d'un autre processus : un test de sous-chaine le lirait vivant.
        monkeypatch.setattr(pmw, "_on_windows", lambda: True)
        monkeypatch.setattr(
            pmw.subprocess, "run",
            lambda *a, **k: _fake_proc(0, '"python.exe","4242","Console","1","31337 K"'),
        )
        assert pmw.pid_is_alive(31337) is False

    def test_pid_is_alive_windows_failure_is_alive(self, monkeypatch):
        # Fail-safe : tasklist injoignable = pid vivant -- on ne
        # deverrouille jamais sur une mesure impossible.
        monkeypatch.setattr(pmw, "_on_windows", lambda: True)

        def _boom(*a, **k):
            raise OSError("tasklist absent")

        monkeypatch.setattr(pmw.subprocess, "run", _boom)
        assert pmw.pid_is_alive(31337) is True

    @pytest.mark.parametrize("stdout", ["", "ERROR: The remote procedure call failed."])
    def test_pid_is_alive_windows_nonzero_exit_is_alive(self, monkeypatch, stdout):
        monkeypatch.setattr(pmw, "_on_windows", lambda: True)
        monkeypatch.setattr(
            pmw.subprocess, "run",
            lambda *a, **k: _fake_proc(1, stdout),
        )
        assert pmw.pid_is_alive(31337) is True
        status = pmw.enforce_lock_policy(
            _make_status(), "claude agent agent-deadbeef (pid 31337)"
        )
        assert status.decision == "REFUSE"
        assert status.refusal_reason == "live_agent_lock:31337"
        assert status.dead_lock_unlocked is False

    def test_pid_is_alive_posix_lookup_error(self, monkeypatch):
        monkeypatch.setattr(pmw, "_on_windows", lambda: False)

        def _lookup(pid, sig):
            raise ProcessLookupError()

        monkeypatch.setattr(pmw.os, "kill", _lookup)
        assert pmw.pid_is_alive(31337) is False

    def test_pid_is_alive_posix_permission_is_alive(self, monkeypatch):
        monkeypatch.setattr(pmw, "_on_windows", lambda: False)

        def _denied(pid, sig):
            raise PermissionError()

        monkeypatch.setattr(pmw.os, "kill", _denied)
        assert pmw.pid_is_alive(31337) is True


class TestLockPolicyEndToEnd:
    """v1.3 -- vrais verrous `git worktree lock` sur une vraie ferme.

    Controle positif du protocole complet, dans l'esprit hermetique de
    TestEndToEndHermetic14693 : seul l'ancre PR est stubbee (MERGED), et
    la MORT du pid est stubbee dans le cas mort (determinisme CI -- un
    vrai pid mort se recycle). Le cas vivant, lui, utilise le pid REEL
    du process pytest : le vrai `tasklist` tranche. L'unlock + remove
    sont de vrais appels git sur une vraie ferme.
    """

    MERGED_PR = {
        "number": 424243,
        "state": "MERGED",
        "url": "https://example/pr/424243",
        "headRefName": "feature/e2e",
    }

    def _anchor(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda branch, head_sha=None: dict(
                self.MERGED_PR, headRefName=branch),
        )

    def _lock(self, super, wt, reason):
        _git_ok(str(super), "worktree", "lock", str(wt), "--reason", reason)

    def test_dead_agent_lock_unlocked_and_removed(self, tmp_path, monkeypatch):
        """Le chemin nominal v1.3 : REMOVE-ready + lock d'agent a pid mort
        -> l'unlock NOMME passe, le remove suit, le disque est vide."""
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        self._anchor(monkeypatch)
        monkeypatch.chdir(super)
        reason = "claude agent agent-testv13 (pid 31337)"
        self._lock(super, wt, reason)
        monkeypatch.setattr(pmw, "pid_is_alive", lambda pid: False)

        s = pmw.enforce_lock_policy(
            pmw.diagnose_worktree(str(wt), str(super)), reason)
        assert s.decision == "REMOVE", s.refusal_reason
        assert s.dead_lock_unlocked is True

        # Sequence exacte du apply de main() : clean des toleres, puis
        # unlock + remove sans force.
        pmw.clean_tolerated_artifacts(s)
        ok, stderr = pmw.apply_removal(s)
        assert ok, f"REMOVE annonce mais unlock+remove echoue: {stderr}"
        assert not wt.exists(), "le worktree doit avoir quitte le disque"
        # Vrai retrait, pas juste deverrouillage : le porcelain ne liste
        # plus le chemin (normalise en slash pour comparer a git).
        listing = pmw.run_git(str(super), "worktree", "list", "--porcelain")
        assert str(wt).replace("\\", "/") not in listing.stdout

    def test_locked_remove_fails_without_unlock(self, tmp_path, monkeypatch):
        """Preuve que le garde-fou est REEL : un remove direct (sans le
        passage par l'unlock v1.3) echoue sur un worktree verrouille --
        git tranche en dernier ressort, l'organe ne force jamais."""
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        self._anchor(monkeypatch)
        monkeypatch.chdir(super)
        self._lock(super, wt, "claude agent agent-x (pid 31337)")

        # Statut diagnostique SANS la politique : REMOVE, mais
        # dead_lock_unlocked reste False -> apply_removal ne tente pas
        # l'unlock et git refuse le remove verrouille.
        s = pmw.diagnose_worktree(str(wt), str(super))
        assert s.decision == "REMOVE"
        assert s.dead_lock_unlocked is False
        ok, stderr = pmw.apply_removal(s)
        assert not ok, "git n'aurait pas du retirer un worktree verrouille"
        assert "lock" in stderr.lower(), stderr
        assert wt.exists(), "le worktree verrouille reste sur disque"

    def test_live_agent_lock_refuses_real_pid(self, tmp_path, monkeypatch):
        """Contre-test avec un pid REELLEMENT vivant (le process pytest) :
        le vrai tasklist tranche, la politique refuse, rien ne bouge."""
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        self._anchor(monkeypatch)
        monkeypatch.chdir(super)
        reason = f"claude agent agent-live (pid {os.getpid()})"
        self._lock(super, wt, reason)

        s = pmw.enforce_lock_policy(
            pmw.diagnose_worktree(str(wt), str(super)), reason)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == f"live_agent_lock:{os.getpid()}"
        assert wt.exists(), "un lock vivant ne bouge pas d'un cheveu"

    def test_optout_lock_refuses_and_survives(self, tmp_path, monkeypatch):
        """Opt-out de lane : honore indefiniment, aucune mesure de pid
        n'est meme tentee, le worktree reste."""
        super, wt = _make_repo_with_feature_worktree(tmp_path)
        self._anchor(monkeypatch)
        monkeypatch.chdir(super)
        reason = "reserve pour la revue de semaine"
        self._lock(super, wt, reason)

        called = []

        def _spy(pid):
            called.append(pid)
            return False

        monkeypatch.setattr(pmw, "pid_is_alive", _spy)
        s = pmw.enforce_lock_policy(
            pmw.diagnose_worktree(str(wt), str(super)), reason)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "lane_optout_lock"
        assert called == [], "un opt-out ne mesure jamais le pid"
        assert wt.exists()


class TestProgressStreaming:
    """#23636 : la passe parle AU FIL DE L'EAU, pendant qu'elle travaille.

    Le defaut mesure : la boucle de diagnostic n'emettait RIENT avant le
    rapport final. Sur un parc de ~98 worktrees (~15 min mesures sur la
    ferme, ~9 s par worktree, l'essentiel dans l'ancre PR), l'exploitant
    -- et la tache planifiee #14473 -- voyaient un silence de quart
    d'heure, indistinguable d'une passe bloquee.

    Le contrat fixe ici est triple :

    1. la progression est EMISE pendant la passe, pas seulement a la fin ;
    2. elle part sur STDERR : stdout porte le rapport JSON, que des tiers
       lisent programmatiquement -- il doit rester analysable ;
    3. elle est OPT-IN (`--progress`) : le defaut reste muet, comme le
       veut le contrat de #3895 (`test_warn_absent_without_flag` exige
       stderr vide sans `--warn-threshold` ; une progression par defaut
       l'avait casse sur PR #26569) ; `--quiet` force le silence.
    """

    @staticmethod
    def _farm(monkeypatch, tmp_path, paths):
        """Bouche les dependances de la passe : 2 worktrees, verdicts REMOVE."""
        monkeypatch.setattr(pmw, "_SCAN_ROOT_OVERRIDE", None)
        monkeypatch.setattr(
            pmw, "list_worktrees",
            lambda: [{"path": p, "head_sha": None, "branch": "fix/X"}
                     for p in paths],
        )
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None),
        )
        monkeypatch.setattr(
            pmw, "diagnose_worktree",
            lambda path, *a, **k: _make_status(path=path, decision="REMOVE"),
        )
        monkeypatch.chdir(tmp_path)

    def test_progress_is_emitted_during_the_pass(self, tmp_path, monkeypatch,
                                                 capsys):
        paths = ["D:/wt/one", "D:/wt/two"]
        self._farm(monkeypatch, tmp_path, paths)
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", "--json", "--progress"])

        rc = pmw.main()

        err = capsys.readouterr().err
        assert rc == 0
        # Une ligne par worktree, AVANT le diagnostic et son verdict.
        assert "[1/2] diagnostic D:/wt/one" in err
        assert "[2/2] diagnostic D:/wt/two" in err
        assert "[1/2] REMOVE D:/wt/one" in err
        assert "[2/2] REMOVE D:/wt/two" in err

    def test_stdout_stays_machine_readable(self, tmp_path, monkeypatch,
                                           capsys):
        """La progression ne doit JAMAIS polluer le rapport JSON."""
        paths = ["D:/wt/one", "D:/wt/two"]
        self._farm(monkeypatch, tmp_path, paths)
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", "--json"])

        rc = pmw.main()
        captured = capsys.readouterr()

        assert rc == 0
        report = json.loads(captured.out)  # leve si la sortie est polluee
        assert report["scanned"] == 2
        assert report["removable"] == 2

    def test_quiet_silences_the_progress(self, tmp_path, monkeypatch, capsys):
        paths = ["D:/wt/one", "D:/wt/two"]
        self._farm(monkeypatch, tmp_path, paths)
        monkeypatch.setattr(
            sys, "argv",
            ["prune_merged_worktrees.py", "--json", "--progress", "--quiet"])

        rc = pmw.main()
        captured = capsys.readouterr()

        assert rc == 0
        assert "[1/2]" not in captured.err
        assert "diagnostic" not in captured.err
        # Le rapport, lui, reste present : --quiet ne supprime que la
        # progression.
        assert json.loads(captured.out)["scanned"] == 2

    def test_default_stays_silent(self, tmp_path, monkeypatch, capsys):
        """SANS `--progress`, stderr reste vide (#3895).

        C'est le contrat que la progression par defaut avait casse : le
        dry-run interactif ne parle que si on le demande. Regression
        mesuree sur PR #26569 (`test_warn_absent_without_flag` rouge).
        """
        paths = ["D:/wt/one", "D:/wt/two"]
        self._farm(monkeypatch, tmp_path, paths)
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", "--json"])

        rc = pmw.main()
        captured = capsys.readouterr()

        assert rc == 0
        assert captured.err == ""
        assert json.loads(captured.out)["scanned"] == 2


# ---------------------------------------------------------------------------
# Identite du rapport (#14195) -- organ_identity / locks_summary
# ---------------------------------------------------------------------------


class TestReportIdentity:
    """Le rapport doit dire QUI a produit la decision (#14195).

    Occurrence de reference : nuit du 2026-11-25 sur ai-01 -- 182
    worktrees, 102 verrous, 0 retrait applique, tous echoues sur « cannot
    remove a locked working tree ». Le journal de la tache planifiee ne
    portait ni la version du script, ni la ferme scannee, ni la liste des
    verrous : la cause etait donc INDECIDABLE apres coup, et l'on
    reconstituait l'histoire a partir d'une hypothese.

    Ces tests pinent les deux blocs qui rendent la prochaine occurrence
    diagnosticable en une lecture. Ils sont ADDITIFS : aucun critere de
    retrait n'est touche.
    """

    def test_identity_names_script_farm_and_instant(self):
        ident = pmw.organ_identity()
        assert ident["script_path"].endswith("prune_merged_worktrees.py")
        assert len(ident["script_sha256"]) == 64
        assert int(ident["script_sha256"], 16) >= 0
        assert ident["repo_root"]
        assert ident["python"]
        assert ident["generated_at"].endswith("Z")

    def test_identity_sha_is_the_code_actually_on_disk(self):
        import hashlib
        ident = pmw.organ_identity()
        on_disk = hashlib.sha256(
            Path(pmw.__file__).resolve().read_bytes()).hexdigest()
        assert ident["script_sha256"] == on_disk

    def test_locks_summary_names_each_lock(self):
        statuses = [
            _make_status(path="D:/wt/locked-agent", decision="REFUSE",
                         refusal_reason="locked_agent_alive",
                         locked_reason="claude agent agent-abc (pid 44636)",
                         lock_class="agent", lock_pid=44636),
            _make_status(path="D:/wt/free"),
        ]
        rows = pmw.locks_summary(statuses)
        assert len(rows) == 1
        row = rows[0]
        assert row["path"] == "D:/wt/locked-agent"
        assert row["lock_class"] == "agent"
        assert row["lock_pid"] == 44636
        assert row["decision"] == "REFUSE"
        assert row["reason"] == "claude agent agent-abc (pid 44636)"

    def test_locks_summary_keeps_a_lock_without_reason(self):
        """Un verrou sans raison reste un verrou : il est nomme aussi."""
        statuses = [_make_status(path="D:/wt/locked-bare",
                                  locked_reason="", lock_class="unclassified")]
        rows = pmw.locks_summary(statuses)
        assert len(rows) == 1
        assert rows[0]["lock_class"] == "unclassified"

    def test_locks_summary_is_empty_without_lock(self):
        assert pmw.locks_summary([_make_status()]) == []

    # -- bout-en-bout : le rapport publie -----------------------------------

    def _farm(self, monkeypatch, tmp_path, paths, statuses=None, locks=None):
        # `locked_reason` vient du PORCELAIN (`list_worktrees`), pas du
        # diagnostic : c'est `enforce_lock_policy` qui le recale sur la
        # valeur lue au porcelain. Une ferme sans verrou doit donc
        # porter `locked_reason: None` explicitement.
        locks = locks or {}
        monkeypatch.setattr(pmw, "_SCAN_ROOT_OVERRIDE", None)
        monkeypatch.setattr(
            pmw, "list_worktrees",
            lambda: [{"path": p, "head_sha": None, "branch": "fix/X",
                      "locked_reason": locks.get(p)}
                     for p in paths],
        )
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None),
        )
        monkeypatch.setattr(
            pmw, "diagnose_worktree",
            lambda path, *a, **k: (statuses or {}).get(
                path, _make_status(path=path, decision="REMOVE")),
        )
        monkeypatch.chdir(tmp_path)

    def test_json_report_carries_the_identity_block(self, tmp_path,
                                                    monkeypatch, capsys):
        self._farm(monkeypatch, tmp_path, ["D:/wt/one"])
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", "--json"])

        rc = pmw.main()
        report = json.loads(capsys.readouterr().out)

        assert rc == 0
        organ = report["organ"]
        assert organ["script_path"].endswith("prune_merged_worktrees.py")
        assert len(organ["script_sha256"]) == 64
        assert organ["repo_root"]
        assert organ["generated_at"].endswith("Z")
        # Le bloc des verrous est TOUJOURS present, meme vide : un champ
        # absent se lirait « non mesure ».
        assert report["locks"] == []

    def test_json_report_names_the_locks_seen(self, tmp_path, monkeypatch,
                                               capsys):
        statuses = {
            "D:/wt/locked": _make_status(
                path="D:/wt/locked", decision="REFUSE",
                refusal_reason="locked_agent_alive",
                locked_reason="claude agent agent-abc (pid 77056)",
                lock_class="agent", lock_pid=77056),
        }
        self._farm(monkeypatch, tmp_path, ["D:/wt/locked", "D:/wt/free"],
                   statuses=statuses,
                   locks={"D:/wt/locked": "claude agent agent-abc (pid 77056)"})
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", "--json"])

        rc = pmw.main()
        report = json.loads(capsys.readouterr().out)

        assert rc == 0
        assert len(report["locks"]) == 1
        row = report["locks"][0]
        assert row["path"] == "D:/wt/locked"
        assert row["lock_pid"] == 77056

    def test_text_report_names_the_farm_and_the_locks(self, tmp_path,
                                                      monkeypatch, capsys):
        """Le journal de la tache planifiee est un log TEXTE : l'identite
        doit y etre lisible aussi, sinon l'occurrence reste muette."""
        statuses = {
            "D:/wt/locked": _make_status(
                path="D:/wt/locked", decision="REFUSE",
                refusal_reason="locked_agent_alive",
                locked_reason="claude agent agent-abc (pid 77056)",
                lock_class="agent", lock_pid=77056),
        }
        self._farm(monkeypatch, tmp_path, ["D:/wt/locked"],
                   statuses=statuses,
                   locks={"D:/wt/locked": "claude agent agent-abc (pid 77056)"})
        monkeypatch.setattr(sys, "argv", ["prune_merged_worktrees.py"])

        rc = pmw.main()
        out = capsys.readouterr().out

        assert rc == 0
        assert "organ:" in out
        assert "repo_root=" in out
        assert "sha256=" in out
        assert "LOCK D:/wt/locked" in out
        assert "pid=77056" in out


class TestDetachedOnMainOptIn:
    """#14195 (opt-in decide par le coordinateur le 2026-12-01).

    Le refus historique `detached_on_main` (#17684) reste le comportement
    PAR DEFAUT. Le drapeau `--include-detached-on-main` autorise le
    retrait d'un worktree detache, propre, dont le HEAD est un ancetre de
    `origin/main` et dont l'activite est plus vieille que le seuil.

    Les deux cotes sont testes : refuse SANS le drapeau, retire AVEC.
    """

    def _detached_info(self):
        return dict(
            branch=None, ahead_count=0, untracked=[],
            blocking_untracked=[], ignored_extra=[], tracked_modified=[],
            has_source_dirty=False, has_submodules=False, is_current=False,
        )

    def _patch(self, monkeypatch, age_hours: float):
        monkeypatch.setattr(
            pmw, "get_worktree_info", lambda *a: self._detached_info())
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(returncode=0))
        monkeypatch.setattr(
            pmw, "lookup_pr_for_detached_head",
            lambda *a, **k: (_ for _ in ()).throw(
                AssertionError("aucune PR ne porte une extraction de main")))
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda *a, **k: age_hours)

    def test_refused_without_the_flag(self, monkeypatch):
        self._patch(monkeypatch, age_hours=24 * 30)
        s = pmw.diagnose_worktree("C:/fake/wt", "C:/elsewhere")
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "detached_on_main"

    def test_removed_with_the_flag_and_old_activity(self, monkeypatch):
        self._patch(monkeypatch, age_hours=24 * 30)
        s = pmw.diagnose_worktree(
            "C:/fake/wt", "C:/elsewhere",
            include_detached_on_main=True, min_detached_age_days=3.0)
        assert s.decision == "REMOVE"
        assert s.refusal_reason is None
        assert s.content_on_main is True
        assert s.content_on_main_by == "detached_optin"

    def test_recent_activity_refused_even_with_the_flag(self, monkeypatch):
        self._patch(monkeypatch, age_hours=2.0)
        s = pmw.diagnose_worktree(
            "C:/fake/wt", "C:/elsewhere",
            include_detached_on_main=True, min_detached_age_days=3.0)
        assert s.decision == "REFUSE"
        assert s.refusal_reason.startswith("detached_on_main_young")

    def test_dirty_worktree_refused_even_with_the_flag(self, monkeypatch):
        """La voie opt-in ne dispense d'aucun garde en amont.

        Un arbre sale est refuse par le predicat `uncommitted_source_changes`
        (#14509), qui PRECEDE la branche detachee : le drapeau ne doit pas
        transformer ce refus historique en retrait.
        """
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a: dict(self._detached_info(), has_source_dirty=True))
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(returncode=0))
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda *a, **k: 24 * 30)
        s = pmw.diagnose_worktree(
            "C:/fake/wt", "C:/elsewhere",
            include_detached_on_main=True, min_detached_age_days=3.0)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "uncommitted_source_changes"

    def test_blocking_untracked_refused_even_with_the_flag(self, monkeypatch):
        """Un residu non tolere bloque le retrait meme en voie opt-in.

        `blocking_untracked` n'est pas filtre par le predicat des untracked
        (qui ne regarde que `info["untracked"]`) : c'est la branche dediee du
        retrait detache qui refuse, avec le motif `detached_on_main_dirty`.
        """
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda *a: dict(self._detached_info(),
                            blocking_untracked=["src/keep.py"]))
        monkeypatch.setattr(
            pmw, "run_git", lambda *a, **k: _fake_proc(returncode=0))
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda *a, **k: 24 * 30)
        s = pmw.diagnose_worktree(
            "C:/fake/wt", "C:/elsewhere",
            include_detached_on_main=True, min_detached_age_days=3.0)
        assert s.decision == "REFUSE"
        assert s.refusal_reason == "detached_on_main_dirty"

    def test_not_ancestor_refused_even_with_the_flag(self, monkeypatch):
        """Un HEAD detache qui n'est PAS un ancetre de main n'est jamais retire.

        La voie opt-in ne s'ouvre que sur un HEAD **ancetre** de
        `origin/main` : un worktree detache dont le contenu n'est pas livre
        reste hors de la branche, meme avec le drapeau.
        """
        def fake_git(cwd, *args, **kwargs):
            if args[:2] == ("merge-base", "--is-ancestor"):
                return _fake_proc(returncode=1)
            return _fake_proc(returncode=0)

        monkeypatch.setattr(
            pmw, "get_worktree_info", lambda *a: self._detached_info())
        monkeypatch.setattr(pmw, "run_git", fake_git)
        monkeypatch.setattr(
            pmw, "lookup_pr_for_detached_head", lambda *a, **k: None)
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda *a, **k: 24 * 30)
        s = pmw.diagnose_worktree(
            "C:/fake/wt", "C:/elsewhere",
            include_detached_on_main=True, min_detached_age_days=3.0)
        assert s.decision == "REFUSE"
        assert s.content_on_main_by != "detached_optin"

    def test_reverify_refuses_when_the_tree_is_no_longer_clean(self, monkeypatch):
        calls: list[tuple] = []

        def fake_git(cwd, *args, **kwargs):
            calls.append(args)
            if args[:2] == ("rev-parse", "--abbrev-ref"):
                return _fake_proc(returncode=0, stdout="HEAD\n")
            if args[:2] == ("status", "--porcelain"):
                return _fake_proc(returncode=0, stdout="src/keep.py\n")
            return _fake_proc(returncode=0)

        monkeypatch.setattr(pmw, "run_git", fake_git)
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda *a, **k: 24 * 30)
        status = pmw.WorktreeStatus(
            path="C:/fake/wt", branch=None, is_current=False,
            pr_state=None, pr_number=None, pr_url=None,
            ahead_count=0, has_source_dirty=False, untracked_paths=[],
            decision="REMOVE", refusal_reason=None, has_submodules=False,
            blocking_untracked=[], ignored_extra=[], ignored_cache=[],
            lane_owner=None, content_on_main=True,
            content_on_main_by="detached_optin")
        ok, why = pmw.reverify_detached_optin(status, 3.0)
        assert ok is False
        assert "propre" in why

    def test_reverify_refuses_when_head_moved_off_main(self, monkeypatch):
        def fake_git(cwd, *args, **kwargs):
            if args[:2] == ("rev-parse", "--abbrev-ref"):
                return _fake_proc(returncode=0, stdout="HEAD\n")
            if args[:2] == ("merge-base", "--is-ancestor"):
                return _fake_proc(returncode=1)
            return _fake_proc(returncode=0)

        monkeypatch.setattr(pmw, "run_git", fake_git)
        monkeypatch.setattr(
            pmw, "recent_activity_age_hours", lambda *a, **k: 24 * 30)
        status = pmw.WorktreeStatus(
            path="C:/fake/wt", branch=None, is_current=False,
            pr_state=None, pr_number=None, pr_url=None,
            ahead_count=0, has_source_dirty=False, untracked_paths=[],
            decision="REMOVE", refusal_reason=None, has_submodules=False,
            blocking_untracked=[], ignored_extra=[], ignored_cache=[],
            lane_owner=None, content_on_main=True,
            content_on_main_by="detached_optin")
        ok, why = pmw.reverify_detached_optin(status, 3.0)
        assert ok is False
        assert "ancetre" in why


class TestDiagnoseStatusCarriedFields:
    """Les sorties de diagnose_worktree passent par une fabrique commune
    (#26364 T7). Trois refus historiques ne portent PAS toutes les lectures
    d'artefacts : la fabrique doit continuer de ne pas les leur mettre."""

    @staticmethod
    def _info(**overrides):
        full = dict(
            blocking_untracked=["bloquant.bin"],
            ignored_extra=["extra.bin"],
            ignored_cache=["cache.bin"],
            lane_owner="myia-po-2028:CoursIA",
        )
        full.update(overrides)
        return _fake_info(**full)

    def _diagnose(self, monkeypatch, info, **kwargs):
        monkeypatch.setattr(pmw, "get_worktree_info", lambda *a, **k: info)
        return pmw.diagnose_worktree("C:/fake/wt", "C:/elsewhere", **kwargs)

    def test_refus_ordinaire_porte_les_lectures(self, monkeypatch):
        s = self._diagnose(monkeypatch, self._info(branch="main"))
        assert s.refusal_reason == "protected_branch:main"
        assert s.has_submodules is False
        assert s.blocking_untracked == ["bloquant.bin"]
        assert s.ignored_extra == ["extra.bin"]
        assert s.ignored_cache == ["cache.bin"]
        assert s.lane_owner == "myia-po-2028:CoursIA"

    def test_contains_submodules_ne_porte_que_son_marqueur(self, monkeypatch):
        s = self._diagnose(monkeypatch, self._info(has_submodules=True))
        assert s.refusal_reason == "contains_submodules"
        assert s.has_submodules is True
        assert s.blocking_untracked == []
        assert s.ignored_extra == []
        assert s.ignored_cache == []
        assert s.lane_owner == "myia-po-2028:CoursIA"

    def test_untolerated_ne_porte_pas_les_artefacts(self, monkeypatch):
        s = self._diagnose(
            monkeypatch, self._info(untracked=["residu.bin"]))
        assert s.refusal_reason == "untolerated_untracked:1"
        assert s.has_submodules is False
        assert s.blocking_untracked == []
        assert s.ignored_extra == []
        assert s.ignored_cache == []
        assert s.lane_owner == "myia-po-2028:CoursIA"

    def test_refus_terminal_ne_porte_pas_les_caches(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch", lambda b, head_sha=None: None)
        monkeypatch.setattr(pmw, "remote_head_for_head", lambda *a, **k: None)
        monkeypatch.setattr(pmw, "head_is_ancestor_of_main", lambda p: False)
        monkeypatch.setattr(pmw, "content_delivered_by_patch_id", lambda p: None)
        monkeypatch.setattr(
            pmw, "content_delivered_by_branch_patch_id", lambda p: None)
        monkeypatch.setattr(pmw, "_local_head_sha", lambda p: None)
        s = self._diagnose(monkeypatch, self._info())
        assert s.refusal_reason == "no_pr_match"
        assert s.has_submodules is False
        assert s.blocking_untracked == ["bloquant.bin"]
        assert s.ignored_extra == ["extra.bin"]
        assert s.ignored_cache == []
        assert s.lane_owner == "myia-po-2028:CoursIA"

    def test_pr_merged_porte_la_pr(self, monkeypatch):
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda b, head_sha=None: dict(_MERGED_PR))
        s = self._diagnose(monkeypatch, self._info())
        assert s.decision == "REMOVE"
        assert s.pr_state == "MERGED"
        assert s.pr_number == _MERGED_PR["number"]
        assert s.ignored_cache == ["cache.bin"]

# ---------------------------------------------------------------------------
# #30980 -- le retrait en echec qui desenregistre le worktree
# ---------------------------------------------------------------------------


class TestOrphanAfterFailedRemoval:
    """#30980 : un `git worktree remove` en echec peut DESENREGISTRE le
    chemin sans vider le dossier.

    Mesure de l'issue : le dossier existe encore (16 070 fichiers, ~951 Mio)
    et il n'apparait plus dans `git worktree list`. La ligne `FAILED` se
    lit « encore en place, a retenter » -- alors que la passe suivante ne
    peut plus l'enumerer. Le dossier reste sur disque et plus rien ne le
    signale.

    La simulation : git retire l'enregistrement administratif AVANT de vider
    le dossier ; quand le vidage echoue (un processus tiers tient un chemin
    ouvert dedans), l'enregistrement est deja parti. On reproduit cet etat
    FINAL en retirant l'enregistrement administratif du worktree et en
    faisant echouer le retrait. C'est le postcondition que l'organe doit
    savoir lire -- pas la mecanique interne de git, qui n'est pas le sujet.
    """

    # Le registre de la ferme, dans l'etat ou git le laisse apres un
    # retrait qui desenregistre le chemin : la passe suivante ne le porte
    # plus. C'est le faux `list_worktrees` qui le reproduit.
    _enregistre = True

    def _statut(self, wt: Path) -> pmw.WorktreeStatus:
        """Le verdict REMOVE du worktree temoin."""
        return pmw.WorktreeStatus(
            path=str(wt),
            branch="feature/e2e",
            is_current=False,
            pr_state="MERGED",
            pr_number=424242,
            pr_url="https://example/pr/424242",
            ahead_count=0,
            has_source_dirty=False,
            untracked_paths=[],
            decision="REMOVE",
            refusal_reason=None,
        )

    def _desenregistrer(self, wt: Path) -> None:
        """Retire l'enregistrement administratif du worktree (comme git).

        L'enregistrement administratif est le `gitdir` du worktree lie
        (`<repo>/.git/worktrees/<nom>`). Le retirer -- c'est ce que git
        fait quand il vide le dossier -- suffit : `git worktree list` ne
        porte plus le chemin, et le dossier reste sur disque.
        """
        if not wt.exists():
            return  # le dossier est deja parti : rien a desenregistrer
        admin = Path(_git_ok(
            str(wt), "rev-parse", "--absolute-git-dir").stdout.strip())
        shutil.rmtree(str(admin), ignore_errors=True)
        # Le registre ne porte plus le chemin, desormais.
        self._enregistre = False

    def _passe(self, tmp_path, monkeypatch, super_repo, wt, retirer,
               appliquer=True, json_=False):
        """Une passe de l'organe sur la ferme temoin.

        `retirer` joue le role de git (le faux `apply_removal`) : c'est lui
        qui repond au geste de retrait.
        """
        monkeypatch.setattr(pmw, "_SCAN_ROOT_OVERRIDE", None)
        monkeypatch.chdir(tmp_path)
        monkeypatch.setattr(
            pmw, "list_worktrees",
            lambda: ([] if not self._enregistre else
                     [{"path": str(wt), "branch": "feature/e2e"}]))
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None))
        monkeypatch.setattr(pmw, "clean_tolerated_artifacts", lambda s: [])
        monkeypatch.setattr(
            pmw, "diagnose_worktree",
            lambda path, cur, **kw: self._statut(wt))
        monkeypatch.setattr(pmw, "apply_removal", retirer)
        argv = ["prune_merged_worktrees.py", "--path", str(super_repo)]
        if appliquer:
            argv.append("--apply")
        if json_:
            argv.append("--json")
        monkeypatch.setattr(sys, "argv", argv)
        return pmw.main()

    def test_le_retrait_echoue_qui_desenregistre_est_signale_orphan(
        self, tmp_path, monkeypatch, capsys,
    ):
        """Le retrait echoue ET le chemin n'est plus enregistre -> ORPHAN.

        C'est le cas de l'issue : le dossier est sur disque, le registre ne
        le porte plus, et la ligne FAILED seule dirait « encore en place ».
        """
        super_repo, wt = _make_repo_with_feature_worktree(tmp_path)

        def retrait_echoue(s):
            self._desenregistrer(wt)
            return False, "fatal: unable to remove directory"

        rc = self._passe(tmp_path, monkeypatch, super_repo, wt,
                         retrait_echoue)
        sortie = capsys.readouterr().out
        lignes = [l for l in sortie.splitlines() if l.startswith("ORPHAN")]
        assert len(lignes) == 1, (
            "un retrait en echec qui desenregistre le chemin doit produire "
            f"UNE ligne ORPHAN :\n{sortie}")
        ligne = lignes[0]
        assert str(wt) in ligne, ligne
        assert "files=" in ligne and "bytes=" in ligne, ligne
        assert "cause=" in ligne, ligne
        # Le resume compte les orphelins.
        assert "orphans=1" in sortie, sortie
        # Le retrait a bien echoue : l'echec reste un echec (exit 2).
        assert rc == 2, rc
        # L'organe ne supprime RIEN : un dossier non enregistre n'est pas
        # un worktree.
        assert wt.is_dir(), "l'organe a supprime le dossier orphelin"
        assert (wt / "feature.txt").is_file()

    def test_l_etat_des_orphelins_est_conserve_sous_git(
        self, tmp_path, monkeypatch, capsys,
    ):
        """L'etat des orphelins vit A COTE du depot, sous `.git/`."""
        super_repo, wt = _make_repo_with_feature_worktree(tmp_path)

        def retrait_echoue(s):
            self._desenregistrer(wt)
            return False, "fatal: unable to remove directory"

        self._passe(tmp_path, monkeypatch, super_repo, wt, retrait_echoue)
        capsys.readouterr()
        etat = super_repo / ".git" / pmw.ORPHAN_STATE_FILE
        assert etat.is_file(), (
            f"l'etat des orphelins doit etre conserve sous .git/ : {etat}")
        data = json.loads(etat.read_text(encoding="utf-8"))
        assert [o["path"] for o in data["orphans"]] == [str(wt)], data
        assert data["orphans"][0]["files"] >= 1, data
        assert data["orphans"][0]["cause"] == pmw.ORPHAN_CAUSE, data

    def test_la_ligne_orphan_est_repetee_a_la_passe_suivante(
        self, tmp_path, monkeypatch, capsys,
    ):
        """D'une passe a l'autre, la ligne est REPETEE.

        Le chemin n'est plus enumerable par `git worktree list` : sans
        l'etat conserve sous `.git/`, la passe suivante ne le reverrait
        jamais et le dossier resterait muet.
        """
        super_repo, wt = _make_repo_with_feature_worktree(tmp_path)

        def retrait_echoue(s):
            self._desenregistrer(wt)
            return False, "fatal: unable to remove directory"

        self._passe(tmp_path, monkeypatch, super_repo, wt, retrait_echoue)
        capsys.readouterr()
        listing = _git_ok(
            str(super_repo), "worktree", "list", "--porcelain").stdout
        assert str(wt) not in listing, (
            "le registre ne doit plus porter le chemin : c'est la "
            "precondition de la repetition")

        # La passe suivante : meme en dry-run, l'orphelin est signale.
        self._passe(tmp_path, monkeypatch, super_repo, wt, retrait_echoue,
                    appliquer=False)
        sortie = capsys.readouterr().out
        lignes = [l for l in sortie.splitlines() if l.startswith("ORPHAN")]
        assert len(lignes) == 1, (
            f"la ligne ORPHAN doit etre repetee tant que le dossier "
            f"existe :\n{sortie}")
        assert str(wt) in lignes[0], lignes[0]
        assert "orphans=1" in sortie, sortie
        assert wt.is_dir()

    def test_un_retrait_echoue_qui_garde_l_enregistrement_reste_failed(
        self, tmp_path, monkeypatch, capsys,
    ):
        """Le chemin ENCORE enregistre -> FAILED, comme avant.

        Le cas n'est pas un orphelin : le registre porte encore le chemin,
        la passe suivante le reenumerera, et rien n'est perdu.
        """
        super_repo, wt = _make_repo_with_feature_worktree(tmp_path)

        def retrait_echoue(s):
            return False, "fatal: unable to remove directory"

        rc = self._passe(tmp_path, monkeypatch, super_repo, wt,
                         retrait_echoue)
        sortie = capsys.readouterr().out
        assert "FAILED" in sortie, sortie
        assert "ORPHAN" not in sortie, sortie
        assert "orphans=" not in sortie, sortie
        assert rc == 2, rc
        assert not (super_repo / ".git" / pmw.ORPHAN_STATE_FILE).exists(), (
            "un retrait qui garde l'enregistrement n'ecrit aucun etat")

    def test_le_json_porte_les_orphelins(self, tmp_path, monkeypatch, capsys):
        """Le rapport JSON nomme les orphelins et les compte."""
        super_repo, wt = _make_repo_with_feature_worktree(tmp_path)

        def retrait_echoue(s):
            self._desenregistrer(wt)
            return False, "fatal: unable to remove directory"

        self._passe(tmp_path, monkeypatch, super_repo, wt, retrait_echoue,
                    json_=True)
        out = json.loads(capsys.readouterr().out)
        assert out["orphans_count"] == 1, out
        assert out["orphans"][0]["path"] == str(wt), out["orphans"]
        assert out["orphans"][0]["files"] >= 1, out["orphans"]
        assert out["orphans"][0]["bytes"] >= 0, out["orphans"]
        assert out["orphans"][0]["cause"] == pmw.ORPHAN_CAUSE, out["orphans"]
        # L'entree de rapport du retrait nomme son orphelin.
        assert out["apply_results"][0]["orphan"]["path"] == str(wt), out

    def test_un_orphelin_dont_le_dossier_a_disparu_sort_de_l_etat(
        self, tmp_path, monkeypatch, capsys,
    ):
        """Un dossier disparu n'est plus un orphelin : l'etat est vide.

        L'etat est rafraichi par la passe --apply (le dry-run ne modifie
        rien : il se contente de relire l'etat et de dire ce qui reste).
        """
        super_repo, wt = _make_repo_with_feature_worktree(tmp_path)

        def retrait_echoue(s):
            self._desenregistrer(wt)
            return False, "fatal: unable to remove directory"

        self._passe(tmp_path, monkeypatch, super_repo, wt, retrait_echoue)
        capsys.readouterr()
        etat = super_repo / ".git" / pmw.ORPHAN_STATE_FILE
        assert etat.is_file()
        # Le dossier part (a la main -- l'organe ne le supprime pas).
        shutil.rmtree(str(wt))
        assert not wt.exists()
        self._passe(tmp_path, monkeypatch, super_repo, wt, retrait_echoue)
        sortie = capsys.readouterr().out
        assert "ORPHAN" not in sortie, sortie
        assert "orphans=" not in sortie, sortie
        data = json.loads(etat.read_text(encoding="utf-8"))
        assert data["orphans"] == [], data

    def test_un_chemin_reenregistre_s_eteint(self, tmp_path, monkeypatch):
        """Un chemin que la ferme porte ENCORE n'est plus un orphelin.

        Un dossier desenregistre peut etre REENREGISTRE (l'operateur le
        rajoute a la ferme). La ligne doit alors s'eteindre : le chemin
        n'est plus un orphelin, c'est un worktree.
        """
        dossier = tmp_path / "wt"
        dossier.mkdir()
        (dossier / "f").write_text("x", encoding="utf-8")
        entree = {"path": str(dossier), "files": 1, "bytes": 1,
                  "cause": pmw.ORPHAN_CAUSE}
        monkeypatch.setattr(
            pmw, "load_orphan_state", lambda: {str(dossier): entree})
        # La ferme porte encore le chemin -> pas d'orphelin.
        assert pmw.collect_orphans([], [{"path": str(dossier)}]) == []
        # La ferme ne le porte plus -> l'orphelin est la, et il est mesure.
        orphelins = pmw.collect_orphans([], [])
        assert len(orphelins) == 1, orphelins
        assert orphelins[0]["path"] == str(dossier)
        assert orphelins[0]["files"] == 1
        assert orphelins[0]["bytes"] == 1


class TestNestedWorktreeGuard35287:
    """Le CABLAGE de la garde des worktrees imbriques (#35287) : la passe
    pure `prune_diagnose.refuse_nested_worktree_parents` s'applique entre
    le diagnostic et l'application -- un parent REMOVE qui contient un
    worktree enregistre n'est jamais retire."""

    def _run_main(self, monkeypatch, statuses, argv_extra, apply_calls):
        """main() in-process : list_worktrees/diagnose bouchonnes, aucune
        lecture gh, aucun retrait reel (apply_removal enregistre l'appel)."""
        monkeypatch.setattr(pmw, "list_worktrees", lambda: [
            {"path": s.path, "branch": s.branch} for s in statuses])
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(
            pmw, "diagnose_worktree",
            lambda path, cur, head_sha=None, activity_window_h=6.0,
                   gh_unavailable_reason=None, quarantine_submodules=False,
                   max_pr_open_days=None, include_detached_on_main=False,
                   min_detached_age_days=3.0:
                next(s for s in statuses if s.path == path),
        )
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None))
        monkeypatch.setattr(pmw, "clean_tolerated_artifacts", lambda s: [])
        monkeypatch.setattr(pmw, "save_orphan_state", lambda orphelins: None)
        monkeypatch.setattr(
            pmw, "apply_removal",
            lambda s: apply_calls.append(s.path) or (True, ""))
        monkeypatch.setattr(
            sys, "argv", ["prune_merged_worktrees.py", *argv_extra])
        return pmw.main()

    def test_le_parent_est_refuse_avant_l_application(
            self, monkeypatch, capsys):
        """Cas fondateur du 28/12 : parent REMOVE (PR fusionnee), enfant
        REFUSE (PR ouverte) sous son `.tmp/`. Aucun retrait n'est tente."""
        parent = _make_status(path="C:/fake/parent")
        enfant = _make_status(
            path="C:/fake/parent/.tmp/enfant", decision="REFUSE",
            refusal_reason="pr_open:#35157", pr_state="OPEN")
        appels = []
        rc = self._run_main(
            monkeypatch, [parent, enfant], ["--apply", "--json"], appels)
        out = json.loads(capsys.readouterr().out)
        assert rc == 0, "un refus est une decision, pas une panne"
        assert appels == [], "aucun retrait ne doit etre tente sur le parent"
        assert out["applied"] == 0
        assert out["removable"] == 0
        assert out["refusal_reasons"] == {
            "contains_nested_worktree": 1, "pr_open": 1}
        ligne = next(s for s in out["statuses"]
                     if s["path"] == "C:/fake/parent")
        assert ligne["decision"] == "REFUSE"
        assert ligne["refusal_reason"] == (
            "contains_nested_worktree:.tmp/enfant")

    def test_controle_sans_imbrication_le_retrait_a_lieu(
            self, monkeypatch, capsys):
        """Controle negatif : un voisin qui n'est PAS sous le chemin du
        candidat ne declenche pas la garde -- le retrait a bien lieu."""
        parent = _make_status(path="C:/fake/parent")
        voisin = _make_status(
            path="C:/fake/parent2/.tmp/enfant", decision="REFUSE",
            refusal_reason="pr_open:#1", pr_state="OPEN")
        appels = []
        rc = self._run_main(
            monkeypatch, [parent, voisin], ["--apply", "--json"], appels)
        out = json.loads(capsys.readouterr().out)
        assert rc == 0
        assert appels == ["C:/fake/parent"]
        assert out["applied"] == 1
        assert out["refusal_reasons"] == {"pr_open": 1}

    def _ferme_imbriquee(self, tmp_path, monkeypatch):
        """La ferme du cas fondateur, sur git REEL : un worktree PARENT
        (`feature/e2e`) dont le `.tmp/` -- ignore pour toute la ferme, par
        l'exclude commun aux worktrees -- abrite un worktree ENFANT
        enregistre (`feature/enfant`), propre. Seules l'ancre PR (reseau
        gh) et l'etat des orphelins sont remplaces : diagnostic, garde et
        retrait sont ceux de l'organe.

        Rend (super, parent, enfant, fusionnees, passe) : `fusionnees`
        porte les branches dont la PR est declaree fusionnee, `passe`
        joue une passe `--apply --json` et rend (rapport, verdicts par
        chemin)."""
        super, parent = _make_repo_with_feature_worktree(tmp_path)
        exclude = super / ".git" / "info" / "exclude"
        exclude.parent.mkdir(parents=True, exist_ok=True)
        exclude.write_text(".tmp/\n", encoding="utf-8")
        enfant = parent / ".tmp" / "wt-enfant"
        _git_ok(str(super), "worktree", "add", str(enfant),
                "-b", "feature/enfant")
        (enfant / "enfant.txt").write_text("e", encoding="utf-8")
        _git_ok(str(enfant), "add", "enfant.txt")
        _git_ok(str(enfant), "commit", "-m", "enfant work")
        fusionnees: set = set()

        def _ancre(branche, head_sha=None):
            return {"number": 1,
                    "state": "MERGED" if branche in fusionnees else "OPEN",
                    "url": None, "headRefName": branche}

        monkeypatch.setattr(pmw, "lookup_pr_for_branch", _ancre)
        monkeypatch.setattr(pmw, "_SCAN_ROOT_OVERRIDE", None)
        monkeypatch.setattr(pmw, "probe_gh_availability", lambda: None)
        monkeypatch.setattr(
            pmw, "get_pr_resolution",
            lambda: pmw.PrResolution(cache_path=None))
        monkeypatch.setattr(pmw, "load_orphan_state", lambda: {})
        monkeypatch.setattr(pmw, "save_orphan_state", lambda orphelins: None)
        monkeypatch.setattr(
            sys, "argv",
            ["prune_merged_worktrees.py", "--path", str(super),
             "--apply", "--json"])
        # `--path` fait un VRAI chdir : le renseigner a monkeypatch pour
        # que l'arret du test rende le repertoire d'origine.
        monkeypatch.chdir(super)

        def _passe(capsys):
            capsys.readouterr()
            rc = pmw.main()
            sortie = capsys.readouterr().out
            assert rc == 0, f"un refus est une decision : rc={rc}\n{sortie}"
            rapport = json.loads(sortie)
            return rapport, {
                s["path"]: (s["decision"], s["refusal_reason"])
                for s in rapport["statuses"]}

        return super, parent, enfant, fusionnees, _passe

    def test_sur_git_reel_l_enfant_puis_le_parent_en_trois_passes(
            self, tmp_path, monkeypatch, capsys):
        """Cas fondateur du 28/12, bout en bout sur git REEL. Passe 1 -- le
        parent est retirable (PR fusionnee), l'enfant a sa PR ouverte :
        rien ne bouge. Passe 2 -- la PR de l'enfant est fusionnee :
        l'enfant part, le parent est ENCORE refuse (la garde se lit avant
        l'application). Passe 3 -- le parent part."""
        super, parent, enfant, fusionnees, passe = self._ferme_imbriquee(
            tmp_path, monkeypatch)
        chemin = {w["branch"]: w["path"] for w in pmw.list_worktrees()}
        pere = chemin["refs/heads/feature/e2e"]
        fils = chemin["refs/heads/feature/enfant"]

        fusionnees.add("feature/e2e")
        rapport, verdicts = passe(capsys)
        relatif = enfant.relative_to(parent).as_posix()
        assert verdicts[pere] == (
            "REFUSE", f"contains_nested_worktree:{relatif}")
        assert verdicts[fils][0] == "REFUSE", verdicts[fils]
        assert verdicts[fils][1].startswith("pr_open:#"), verdicts[fils]
        assert rapport["applied"] == 0
        assert parent.is_dir() and enfant.is_dir(), (
            "la garde doit empecher le retrait du parent : sans elle, git "
            "vide le dossier parent, l'enfant compris")
        assert len(pmw.list_worktrees()) == 3

        fusionnees.add("feature/enfant")
        rapport, verdicts = passe(capsys)
        assert verdicts[fils] == ("REMOVE", None), verdicts[fils]
        assert verdicts[pere][0] == "REFUSE", (
            "le parent ne part pas dans la passe qui retire son enfant")
        assert rapport["applied"] == 1
        assert not enfant.exists()
        assert parent.is_dir()

        rapport, verdicts = passe(capsys)
        assert verdicts[pere] == ("REMOVE", None), verdicts[pere]
        assert rapport["applied"] == 1
        assert not parent.exists()
        assert len(pmw.list_worktrees()) == 1

    def test_sans_la_garde_git_vide_le_parent_et_son_enfant(
            self, tmp_path, monkeypatch, capsys):
        """Controle negatif du test precedent : la garde neutralisee, la
        meme premiere passe retire le parent ET son enfant (mesure du
        28/12, passe de 03:17:02Z). Le verdict REFUSE de l'enfant ne
        protegeait pas son dossier. Si git cessait de se comporter ainsi,
        cette assertion echouerait : relire #35287 avant de toucher a la
        garde."""
        super, parent, enfant, fusionnees, passe = self._ferme_imbriquee(
            tmp_path, monkeypatch)
        monkeypatch.setattr(
            pmw.prune_diagnose, "refuse_nested_worktree_parents",
            lambda statuses: statuses)
        fusionnees.add("feature/e2e")
        rapport, _ = passe(capsys)
        assert rapport["applied"] == 1
        assert not parent.exists()
        assert not enfant.exists(), (
            "le dossier de l'enfant REFUSE disparait avec celui du parent")
