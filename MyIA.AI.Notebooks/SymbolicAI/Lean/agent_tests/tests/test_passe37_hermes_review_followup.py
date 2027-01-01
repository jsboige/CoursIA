"""Suite de la review Hermes de #35676 (#1453, passe 37) : trois points, un test chacun.

Points releves en review (commentaire 6549338180), relus au source a la tete
``f58e84aab7d8`` :

* ``parsed_errors_sink`` n'etait rempli que sur la sortie « retour a
  l'original » de ``_build_check_or_revert`` ; sur la sortie du veto
  ``LOST_PROGRESS``, les diagnostics etaient analyses et pas verses, et la
  sonde de ``file_insert_lines`` repondait ``not_evaluated`` (« aucun
  diagnostic lu ») alors que le build en avait rendu ;
* ``comment_guard_refusal`` levait ``IndexError`` sur une liste vide ;
* ``disarm()`` annulait le minuteur du mur sans en lacher la reference, et
  ``arm()`` ne disait pas qu'il est inerte sur un mur desarme.

La scene et le verificateur sont reduits au strict necessaire : la cible
compte un ``sorry``, le verificateur sert des verdicts tout faits. Aucun
Lean n'est lance.
"""

from __future__ import annotations

import importlib.util
import json
import sys
import types
from pathlib import Path
from types import SimpleNamespace
from typing import List, Sequence

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from prover import insert_lines_policy  # noqa: E402
from prover.lean_utils import count_real_sorries  # noqa: E402
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402

SORRY_LINE = 4
SCENE = """\
namespace RepeatedGames

theorem cible : True := by
  sorry

end RepeatedGames
"""
# L'edition qui declenche le veto : elle ouvre un commentaire de bloc qui
# n'est jamais ferme, et met ainsi le ``sorry`` de la cible en commentaire.
SWALLOWING_BLOCK = "private lemma ouverture : True := True\n/-\n"
# Une erreur propre au fichier, rendue avant les lignes de sonde.
OWN_ERROR = {"success": False,
             "raw_output": "./RepeatedGames/Folk.lean:3:22: error: unknown identifier 'foo'"}


class _Trace:
    """Trace en memoire : les evenements sont gardes, rien n'est ecrit."""

    def __init__(self) -> None:
        self.events: list = []

    def log(self, *args, **kwargs) -> None:
        self.events.append(kwargs)


class _Verifier:
    """Verificateur remplace : il sert des verdicts tout faits, un par build."""

    def __init__(self, outcomes: Sequence[dict]) -> None:
        self.outcomes = [dict(outcome) for outcome in outcomes]
        self.calls: List[str] = []

    def verify_project_file(self, relative_path: str, force: bool = False) -> dict:
        self.calls.append(relative_path)
        return self.outcomes.pop(0)


def _text(target: Path) -> str:
    return target.read_text(encoding="utf-8")


def _organ(tmp_path, monkeypatch, outcomes: Sequence[dict] = ()) -> SimpleNamespace:
    """La scene sur disque, un ``TacticTools`` reel, le verificateur remplace."""
    target = tmp_path / "RepeatedGames" / "Folk.lean"
    target.parent.mkdir()
    target.write_bytes(SCENE.encode("utf-8"))
    context = SorryContext(filepath=str(target), sorry_line=SORRY_LINE,
                           indentation=2, indent_str="  ", full_file=SCENE)
    trace = _Trace()
    tools = TacticTools(ProofState(theorem_statement="t"), str(target), context, "", trace)
    # Ce que ``run_session`` fait apres avoir construit les outils.
    tools._original_sorry_count = count_real_sorries(SCENE)
    verifier = _Verifier(outcomes)
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = lambda *args, **kwargs: verifier
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)
    # Le garde de taille compare le fichier charge a lui-meme plus l'insertion :
    # sans objet sur une scene de six lignes.
    monkeypatch.setattr(TacticTools, "_check_file_size_guard",
                        lambda self, new_content, operation: None)
    # Les instantanes du veto vont au dossier du test, pas au TMP du siege.
    monkeypatch.setattr("prover.tools.tempfile.gettempdir", lambda: str(tmp_path))
    return SimpleNamespace(target=target, tools=tools, verifier=verifier, trace=trace)


# --- Point 1 : les diagnostics sont verses des leur analyse ----------------------


def test_le_veto_perdu_verse_ses_diagnostics_des_l_analyse(tmp_path, monkeypatch) -> None:
    """Sur la sortie du veto ``LOST_PROGRESS``, la liste recoit le build echoue."""
    org = _organ(tmp_path, monkeypatch, [OWN_ERROR])
    # Sur le disque : la scene amputee de son sorry, mis en commentaire par l'edition.
    Path(org.target).write_text(SCENE.replace("  sorry", "  /-"), encoding="utf-8")
    sink: List = []
    verdict = org.tools._build_check_or_revert(
        SCENE, "file_insert_lines", parsed_errors_sink=sink)
    assert verdict["sorry_progress"] is True
    assert sink == [{"line": 3, "message": "unknown identifier 'foo'"}]
    # Le veto rend le fichier a un contenu qui compile.
    assert _text(org.target) == SCENE


def test_sur_le_chemin_du_veto_la_sonde_rapporte_un_verdict_lu(tmp_path, monkeypatch) -> None:
    """La sonde dit « le fichier a ses propres erreurs », plus « rien n'a ete lu »."""
    org = _organ(tmp_path, monkeypatch, [OWN_ERROR])
    verdict = json.loads(org.tools.file_insert_lines(3, SWALLOWING_BLOCK))
    assert verdict["sorry_progress"] is True and verdict["reverted"] is True
    assert verdict["insert_after_line"] == 3
    assert verdict["environment_check"] == {
        "checked": ["RepeatedGames.ouverture"], "result": "build_failed"}
    # Une erreur propre au fichier : la sonde ne demande pas un second build.
    assert org.verifier.calls == ["RepeatedGames/Folk.lean"]
    assert _text(org.target) == SCENE
    logged = [event for event in org.trace.events if event.get("role") == "environment_check"]
    assert len(logged) == 1
    assert json.loads(logged[0]["tool_result"])["result"] == "build_failed"


def test_le_retour_a_l_original_verse_toujours_ses_diagnostics(tmp_path, monkeypatch) -> None:
    """La sortie « retour a l'original » : le versement d'avant, inchange."""
    org = _organ(tmp_path, monkeypatch, [OWN_ERROR])
    Path(org.target).write_text(SCENE.replace("theorem cible", "theorem cible ERR"), encoding="utf-8")
    sink: List = []
    verdict = org.tools._build_check_or_revert(
        SCENE, "file_insert_lines", parsed_errors_sink=sink)
    assert "sorry_progress" not in verdict and verdict["reverted"] is True
    assert sink == [{"line": 3, "message": "unknown identifier 'foo'"}]
    assert _text(org.target) == SCENE


def test_un_build_accepte_ne_verse_rien(tmp_path, monkeypatch) -> None:
    """Build reussi, ou echoue par ``sorry`` seul : la liste reste vide."""
    passing = {"success": True, "raw_output": ""}
    sorry_only = {"success": False,
                  "raw_output": "./RepeatedGames/Folk.lean:4:9: warning: declaration uses 'sorry'"}
    org = _organ(tmp_path, monkeypatch, [passing, sorry_only])
    Path(org.target).write_text(SCENE, encoding="utf-8")
    sink: List = []
    first = org.tools._build_check_or_revert(
        SCENE, "file_insert_lines", parsed_errors_sink=sink)
    second = org.tools._build_check_or_revert(
        SCENE, "file_insert_lines", parsed_errors_sink=sink)
    assert first is None and second is None
    assert sink == []


# --- Point 2 : la garde de commentaire sur une liste vide ------------------------


@pytest.mark.parametrize("after_line", [0, 1, 7])
def test_la_garde_ne_leve_rien_sur_une_liste_vide(after_line: int) -> None:
    """Sans ligne, aucune frontiere ne tombe dans un commentaire."""
    assert insert_lines_policy.comment_guard_refusal([], after_line) is None


def test_la_garde_refuse_toujours_une_frontiere_en_commentaire() -> None:
    """Controle : hors du cas vide, le refus porte les memes lignes qu'avant."""
    refusal = json.loads(
        insert_lines_policy.comment_guard_refusal([False, True, True, False], 2, "Folk.lean"))
    assert refusal["refused"] == "comment_guard"
    assert refusal["after_line"] == 2
    assert (refusal["comment_opens_on_line"], refusal["comment_closes_on_line"],
            refusal["nearest_free_after_line"]) == (1, 3, 0)


# --- Point 3 : le mur desarme -----------------------------------------------------


_LAUNCHER = None


def _launcher():
    """``prover/run_prover_bg.py`` charge une fois par son chemin."""
    global _LAUNCHER
    if _LAUNCHER is None:
        spec = importlib.util.spec_from_file_location(
            "prover_run_prover_bg_hermes_suite", ROOT / "prover" / "run_prover_bg.py")
        module = importlib.util.module_from_spec(spec)
        sys.modules[spec.name] = module
        spec.loader.exec_module(module)
        _LAUNCHER = module
    return _LAUNCHER


def _wall(launcher, seconds: float):
    return launcher._Wall(seconds, name="custom_Foo_L1", filepath="inexistant.lean",
                          mode="multi", provider="local", coordinator_provider=None,
                          iterations=10)


def test_un_mur_desarme_lache_son_minuteur_et_ne_se_rearme_pas(monkeypatch) -> None:
    """``disarm()`` annule le minuteur et n'en garde pas la reference ; ``arm()`` reste inerte."""
    launcher = _launcher()
    exits: List[int] = []
    hooks: List[str] = []
    monkeypatch.setattr(launcher, "_wall_hard_exit", exits.append)
    wall = _wall(launcher, 3600)
    wall.on_exit(lambda: hooks.append("exit hook"))
    wall.arm()
    timer = wall._timer
    assert timer is not None
    armed_at = wall._armed_at
    wall.disarm()
    assert timer.finished.is_set()
    assert wall._timer is None
    wall.arm()
    wall.fire()
    assert wall._timer is None and wall._armed_at == armed_at
    assert exits == [] and hooks == []


def test_un_mur_jamais_arme_se_desarme_sans_rien_laisser(monkeypatch) -> None:
    """Controle : desarme sans avoir ete arme, le mur n'a jamais eu de minuteur."""
    launcher = _launcher()
    exits: List[int] = []
    monkeypatch.setattr(launcher, "_wall_hard_exit", exits.append)
    wall = _wall(launcher, 3600)
    wall.disarm()
    wall.arm()
    wall.fire()
    assert wall._timer is None
    assert exits == []


def test_arm_dit_qu_il_est_inerte_sur_un_mur_desarme(monkeypatch) -> None:
    """La docstring de ``arm()`` nomme les trois cas ou elle ne fait rien."""
    launcher = _launcher()
    docstring = launcher._Wall.arm.__doc__
    for word in ("inerte", "armé", "désarmé"):
        assert word in docstring
