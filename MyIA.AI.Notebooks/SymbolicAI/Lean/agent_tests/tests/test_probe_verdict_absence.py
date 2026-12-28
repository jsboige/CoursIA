"""Un build sans verdict n'est jamais une sonde compilante (#24581).

Mesure fondatrice (banc de la flotte #24581, passe c6d du 29/11, DEMO 55) :
l'organe ``lean_exec`` (#15666) refusait chaque build d'un lake porte sans
epingle de backend. La sortie vide du refus ne porte aucun ``error:``, et
``verify_sorry_replacement`` lisait « aucune erreur » comme « la tactique
compile ». Le rebuild reel de l'etape de persistance avait le meme trou (par
lecture de code pour celui-la : ses trois controles rendent tous « faux » sur
une sortie vide, donc ``persisted=True``).

Ces tests montent ``lean_utils.py`` sous un paquet synthetique dont le
sous-module ``verifier`` est un stub (meme strategie que
``test_persist_writeback.py``) : aucune stack LLM, aucun toolchain Lean, et
aucune interference avec les suites qui importent le vrai ``prover.verifier``.

Depuis ``agent_tests/`` :
    python -m pytest tests/test_probe_verdict_absence.py -q

En CI, le fichier est collecte depuis la racine du depot par
``scripts-tests.yml`` (garde ``testpaths vs CI coverage``, #25366).

See #24581, See #15666.
"""

from __future__ import annotations

import importlib.util
import json
import sys
import types
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

# ``prover`` importable quel que soit le repertoire d'appel : la jambe de CI
# qui collecte ce fichier lance pytest depuis la racine du depot
# (``scripts-tests.yml``), pas depuis ``agent_tests/`` -- meme geste que
# ``test_prover_guards.py``. ``prover/__init__.py`` est paresseux (PEP 562) :
# inscrire le chemin ne tire ni la pile LLM ni le vrai ``prover.verifier``.
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

# ── Paquet synthetique + stub de verifier ───────────────────────────────────
_PKG = "prover_probe_absence_under_test"

if f"{_PKG}.lean_utils" not in sys.modules:
    _pkg = types.ModuleType(_PKG)
    _pkg.__path__ = [str(ROOT / "prover")]  # real dir, unused imports land here
    sys.modules[_PKG] = _pkg

    _verifier_stub = types.ModuleType(f"{_PKG}.verifier")
    _ACTIVE = {"verifier": None}

    def _fake_get_verifier(project_dir):
        return _ACTIVE["verifier"]

    _verifier_stub.get_verifier = _fake_get_verifier
    sys.modules[f"{_PKG}.verifier"] = _verifier_stub

    _spec = importlib.util.spec_from_file_location(
        f"{_PKG}.lean_utils", ROOT / "prover" / "lean_utils.py",
    )
    lu = importlib.util.module_from_spec(_spec)
    sys.modules[f"{_PKG}.lean_utils"] = lu
    _spec.loader.exec_module(lu)
else:
    lu = sys.modules[f"{_PKG}.lean_utils"]


class _ScriptedVerifier:
    """Reponse scriptee : la sonde d'abord, le module reel ensuite."""

    def __init__(self, probe: dict, real: dict | None = None):
        self.probe = probe
        self.real = probe if real is None else real
        self.calls: list[str] = []

    def verify_project_file(self, relpath: str, force: bool = False) -> dict:
        self.calls.append(relpath)
        return dict(self.probe if relpath.endswith("_SorryVerify.lean") else self.real)

    def check_axioms(self, *args, **kwargs) -> dict:
        # Polarite a preuve positive (#21298) : sonde non conclusive = pas de veto.
        return {"success": False, "error": "not_run_by_the_stub"}


# ── Reponses de build ───────────────────────────────────────────────────────
_CLEAN = {"success": True, "raw_output": "info: build succeeded",
          "errors": "", "time_s": 0, "backend": "fake"}
_REFUSED = {"success": False,
            "errors": "lean_exec refused build: cache .lake/build present "
                      "sans epingle connue (See #15666)",
            "raw_output": "", "organ_refused": True,
            "organ_refused_reason": "cache .lake/build present sans epingle connue",
            "time_s": 0, "backend": ""}
_TIMEOUT = {"success": False, "errors": "wall-clock timeout", "raw_output": "",
            "wall_clock_timeout": True, "timeout_s": 120, "time_s": 120,
            "backend": "wsl"}
_NO_OUTPUT = {"success": False, "errors": "killed", "raw_output": "",
              "time_s": 3, "backend": "native"}
_TACTIC_ERROR = {
    "success": False,
    "raw_output": "error: Knots/_SorryVerify.lean:4:6: unknown identifier 'rfl'",
    "errors": "unknown identifier 'rfl'", "time_s": 1, "backend": "fake",
}


# ── Fixture : projet Lake minimal, un sorry en ligne 4 ───────────────────────
_SOURCE = (
    "def IsNice (n : Nat) : Prop := n = n\n"
    "\n"
    "theorem nice_zero : IsNice 0 := by\n"
    "  sorry\n"
)


@pytest.fixture
def lake_project(tmp_path):
    (tmp_path / "lakefile.toml").write_text('name = "probeabs"\n', encoding="utf-8")
    knots = tmp_path / "Knots"
    knots.mkdir()
    f = knots / "SameFile.lean"
    f.write_text(_SOURCE, encoding="utf-8")
    return f


def _run(f, probe=_CLEAN, real=None, persist=True):
    verifier = _ScriptedVerifier(probe, real)
    _ACTIVE["verifier"] = verifier
    result = lu.verify_sorry_replacement(
        str(f), 4, "rfl", persist_on_success=persist,
    )
    return result, verifier


# ── 1. Le detecteur d'absence ───────────────────────────────────────────────

class TestBuildVerdictAbsence:
    @pytest.mark.parametrize("result,kind", [
        (_REFUSED, "organ_refused"),
        (_TIMEOUT, "wall_clock_timeout"),
        (_NO_OUTPUT, "no_verdict"),
    ])
    def test_trois_causes_reconnues(self, result, kind):
        found, detail = lu.build_verdict_absence(dict(result))
        assert found == kind
        assert isinstance(detail, str) and detail

    def test_refus_rend_sa_raison(self):
        _found, detail = lu.build_verdict_absence(dict(_REFUSED))
        assert "epingle" in detail

    @pytest.mark.parametrize("result", [
        _CLEAN,                                   # build reussi
        _TACTIC_ERROR,                            # echec reel, avec diagnostics
        {"raw_output": "info: legacy"},           # pas de cle success (ancien verifier)
        {"success": True, "raw_output": ""},      # verdict par code de sortie seul
    ])
    def test_un_verdict_est_un_verdict(self, result):
        assert lu.build_verdict_absence(dict(result)) == (None, "")

    def test_refus_l_emporte_sur_une_sortie_partielle(self):
        # Un refus peut laisser une sortie tronquee : le refus prime.
        assert lu.build_verdict_absence(
            {"organ_refused": True, "raw_output": "warning: truncated"}
        )[0] == "organ_refused"


# ── 2. La sonde echoue fermee ───────────────────────────────────────────────

class TestProbeFailClosed:
    @pytest.mark.parametrize("probe,error_type,cause", [
        (_REFUSED, "probe_organ_refused", "organ_refused"),
        (_TIMEOUT, "probe_wall_clock_timeout", "wall_clock_timeout"),
        (_NO_OUTPUT, "probe_no_verdict", "no_verdict"),
    ])
    def test_sans_verdict_la_sonde_ne_compile_pas(
            self, lake_project, probe, error_type, cause):
        result, verifier = _run(lake_project, probe=probe)

        assert result["success"] is False
        assert result["error_type"] == error_type
        assert result["verdict_absent"] == cause
        assert "NO COMPILE VERDICT" in result["errors"]
        assert "neither confirmed nor refuted" in result["errors"]
        # Rien n'est persiste, la sonde est retiree, le fichier est intact.
        assert result["persisted"] is False
        assert result["real_build_ok"] is None
        assert result["resolved_sorry_line"] == 4
        assert verifier.calls == ["Knots/_SorryVerify.lean"]
        assert lake_project.read_text(encoding="utf-8") == _SOURCE
        assert not (lake_project.parent / "_SorryVerify.lean").exists()

    def test_refus_renvoie_la_raison_de_l_organe(self, lake_project):
        result, _verifier = _run(lake_project, probe=_REFUSED)

        assert result["organ_refused"] is True
        assert result["organ_refused_reason"] == _REFUSED["organ_refused_reason"]

    def test_timeout_n_est_pas_un_refus(self, lake_project):
        result, _verifier = _run(lake_project, probe=_TIMEOUT)

        assert result["organ_refused"] is False
        assert result["organ_refused_reason"] is None

    def test_une_vraie_erreur_de_tactique_reste_un_echec_de_tactique(
            self, lake_project):
        result, _verifier = _run(lake_project, probe=_TACTIC_ERROR)

        assert result["success"] is False
        assert result["error_type"] == "tactic_failed"
        assert result["verdict_absent"] is None
        assert "unknown identifier" in result["errors"]


# ── 3. Le rebuild reel echoue ferme et restaure ─────────────────────────────

class TestPersistFailClosed:
    @pytest.mark.parametrize("real,error_type", [
        (_REFUSED, "persist_organ_refused"),
        (_TIMEOUT, "persist_wall_clock_timeout"),
        (_NO_OUTPUT, "persist_no_verdict"),
    ])
    def test_rebuild_sans_verdict_restaure_l_original(
            self, lake_project, real, error_type):
        result, verifier = _run(lake_project, probe=_CLEAN, real=real)

        assert result["success"] is False
        assert result["error_type"] == error_type
        assert result["persisted"] is False
        assert result["real_build_ok"] is False
        assert result["verdict_absent"] is not None
        # Restaure octet pour octet : le remplacement ne reste jamais sur disque.
        assert lake_project.read_text(encoding="utf-8") == _SOURCE
        assert verifier.calls == [
            "Knots/_SorryVerify.lean", "Knots/SameFile.lean",
        ]

    def test_refus_du_rebuild_est_dans_le_payload(self, lake_project):
        result, _verifier = _run(lake_project, probe=_CLEAN, real=_REFUSED)

        assert result["organ_refused"] is True
        assert result["organ_refused_reason"] == _REFUSED["organ_refused_reason"]
        assert "Original restored" in result["errors"]

    def test_temoin_rebuild_propre_persiste(self, lake_project):
        # Controle : un verdict de reussite persiste comme avant (#21323).
        result, _verifier = _run(lake_project, probe=_CLEAN, real=_CLEAN)

        assert result["success"] is True
        assert result["persisted"] is True
        assert result["real_build_ok"] is True
        assert result["verdict_absent"] is None
        assert result["organ_refused"] is False
        assert result["organ_refused_reason"] is None
        assert "rfl" in lake_project.read_text(encoding="utf-8")

    def test_une_vraie_erreur_du_rebuild_garde_son_type(self, lake_project):
        result, _verifier = _run(
            lake_project, probe=_CLEAN,
            real={"success": False,
                  "raw_output": "error: Knots/SameFile.lean:4:6: unknown identifier 'rfl'",
                  "errors": "unknown identifier 'rfl'"})

        assert result["error_type"] == "persist_build_failed"
        assert result["verdict_absent"] is None
        assert lake_project.read_text(encoding="utf-8") == _SOURCE

    def test_relocalisation_refuse_un_sorry_d_une_autre_declaration(
            self, lake_project):
        source = (
            "theorem premier : True := by\n"
            "  exact True.intro\n"
            "theorem second : True := by\n"
            "  sorry\n"
        )
        lake_project.write_text(source, encoding="utf-8")
        verifier = _ScriptedVerifier(_CLEAN, _CLEAN)
        _ACTIVE["verifier"] = verifier

        result = lu.verify_sorry_replacement(
            str(lake_project), 2, "trivial", persist_on_success=True,
        )

        assert result["success"] is False
        assert result["error_type"] == "p5_anchor_moved"
        assert result["persisted"] is False
        assert verifier.calls == []
        assert lake_project.read_text(encoding="utf-8") == source

    def test_relocalisation_reste_dans_la_meme_declaration(self, lake_project):
        source = "theorem t : True := by\n  exact True.intro\n  sorry\n"
        lake_project.write_text(source, encoding="utf-8")
        verifier = _ScriptedVerifier(_CLEAN, _CLEAN)
        _ACTIVE["verifier"] = verifier

        result = lu.verify_sorry_replacement(
            str(lake_project), 2, "trivial", persist_on_success=True,
        )

        assert result["success"] is True
        assert result["resolved_sorry_line"] == 3
        assert verifier.calls == ["Knots/_SorryVerify.lean", "Knots/SameFile.lean"]
        assert "sorry" not in lake_project.read_text(encoding="utf-8")


# ── 4. Le payload de l'agent porte l'absence ────────────────────────────────

class TestTacticToolsPayload:
    def test_le_payload_dit_l_absence_de_verdict(self, lake_project, monkeypatch):
        from prover.state import ProofState, SorryContext
        from prover.tools import TacticTools

        # Le vrai ``prover.lean_utils`` resout ``from .verifier import
        # get_verifier`` a l'appel : un stub dans ``sys.modules`` suffit, sans
        # importer le vrai ``prover.verifier`` (qui tire la stack LLM).
        stub = types.ModuleType("prover.verifier")
        verifier = _ScriptedVerifier(_REFUSED)
        _ACTIVE["verifier"] = verifier
        stub.get_verifier = _fake_get_verifier
        monkeypatch.setitem(sys.modules, "prover.verifier", stub)

        outils = TacticTools(
            ProofState(theorem_statement="nice_zero"), str(lake_project),
            SorryContext(filepath=str(lake_project), sorry_line=4,
                         indentation=0, indent_str="", full_file=_SOURCE))
        payload = json.loads(outils.verify_sorry_replacement("rfl"))

        assert payload["success"] is False
        assert payload["probe_compiles"] is False
        assert payload["error_type"] == "probe_organ_refused"
        assert payload["verdict_absent"] == "organ_refused"
        assert payload["organ_refused"] is True
        assert payload["organ_refused_reason"] == _REFUSED["organ_refused_reason"]
        assert "NO COMPILE VERDICT" in payload["note"]
        assert verifier.calls == ["Knots/_SorryVerify.lean"]
        assert lake_project.read_text(encoding="utf-8") == _SOURCE

    def test_payload_avec_verdict_ne_porte_pas_d_absence(self, lake_project, monkeypatch):
        from prover.state import ProofState, SorryContext
        from prover.tools import TacticTools

        stub = types.ModuleType("prover.verifier")
        verifier = _ScriptedVerifier(_TACTIC_ERROR)
        _ACTIVE["verifier"] = verifier
        stub.get_verifier = _fake_get_verifier
        monkeypatch.setitem(sys.modules, "prover.verifier", stub)

        outils = TacticTools(
            ProofState(theorem_statement="nice_zero"), str(lake_project),
            SorryContext(filepath=str(lake_project), sorry_line=4,
                         indentation=0, indent_str="", full_file=_SOURCE))
        payload = json.loads(outils.verify_sorry_replacement("rfl"))

        assert payload["success"] is False
        assert payload["probe_compiles"] is False
        assert payload["error_type"] == "tactic_failed"
        assert payload["verdict_absent"] is None
        assert payload["organ_refused"] is False
        assert payload["organ_refused_reason"] is None
        assert payload["note"] is None
