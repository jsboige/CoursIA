"""#1453 passe 40 : la relocalisation P5 ne vise jamais une ligne de docstring.

Mesure de la passe 39 (trace folk discounted) : la prose « sorry » d'une
docstring (lignes 812/817) passait pour le jeton. Le test historique
``strip_lean_comments(sorry_text)`` ligne par ligne perd l'etat d'un bloc
``/-- ... -/`` ouvert plus haut : la ligne de prose reste avec son ``sorry``
et P5 ne relocalise pas -- le remplacement etait splice DANS la docstring.

Le correctif mesure l'ancre et les candidates sur ``find_real_sorry_lines``
(scanner de commentaires du fichier entier). Ces tests rejouent le cas hors
ligne, verificateur simule.
"""

from __future__ import annotations

import sys
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from prover import lean_utils  # noqa: E402
from prover.lean_utils import (  # noqa: E402
    _SORRY_TOKEN_RE,
    find_real_sorry_lines,
    strip_lean_comments,
)
from prover.replace_sorry_policy import nearest_sorry_line  # noqa: E402
from prover.state import ProofState, SorryContext  # noqa: E402
from prover.tools import TacticTools  # noqa: E402

# Docstring multi-ligne : la prose « sorry » est sur la 3e ligne, le VRAI
# jeton sur la 5e, meme declaration (en-tete ligne 1).
DOCSTRING_FILE = (
    "theorem t : True := by\n"
    "  /-- This proof is delicate.\n"
    "      Do not use sorry on this goal. -/\n"
    "  trivial\n"
    "  sorry\n"
)

_CLEAN = {"success": True, "raw_output": "info: build succeeded",
          "errors": "", "time_s": 0, "backend": "fake"}


class _CaptureVerifier:
    """Verificateur simule : garde le contenu de la sonde, rend un build vert."""

    def __init__(self, probe_path: Path, probe_result=None):
        self.probe_path = probe_path
        self.probe_result = probe_result or _CLEAN
        self.captured: list[str] = []
        self.calls: list[str] = []

    def verify_project_file(self, rel, force=False):
        self.calls.append(rel)
        if self.probe_path.exists():
            self.captured.append(self.probe_path.read_text(encoding="utf-8"))
        return dict(self.probe_result)

    def check_axioms(self, *args, **kwargs):
        return {"success": True, "has_sorry": False, "axioms": []}


def _patch_lean_verifier(monkeypatch, verifier):
    stub = types.ModuleType("prover.verifier")
    stub.get_verifier = lambda project_dir: verifier
    monkeypatch.setitem(sys.modules, "prover.verifier", stub)


def _tools_on_disk(tmp_path, body: str, anchor: int):
    fake = tmp_path / "Fake.lean"
    fake.write_text(body, encoding="utf-8")
    state = ProofState(theorem_statement="t")
    sctx = SorryContext(filepath=str(fake), sorry_line=anchor,
                        indentation=2, indent_str="  ", full_file=body)
    return fake, TacticTools(state, str(fake), sctx)


def test_the_old_per_line_test_was_fooled_by_the_docstring():
    """Controle negatif : le test d'avant le correctif lit la prose comme un jeton."""
    lines = DOCSTRING_FILE.split("\n")
    assert _SORRY_TOKEN_RE.search(strip_lean_comments(lines[2]))
    assert find_real_sorry_lines(DOCSTRING_FILE) == [5]


def test_p5_relocates_off_the_docstring_to_the_real_sorry(monkeypatch, tmp_path):
    """L'ancre vise la prose : P5 relocalise vers le vrai sorry de la declaration."""
    fake = tmp_path / "D.lean"
    fake.write_text(DOCSTRING_FILE, encoding="utf-8")
    verifier = _CaptureVerifier(tmp_path / "_SorryVerify.lean")
    _patch_lean_verifier(monkeypatch, verifier)

    result = lean_utils.verify_sorry_replacement(str(fake), 3, "trivial")

    assert result["success"] is True
    assert result["resolved_sorry_line"] == 5
    assert len(verifier.captured) == 1
    probe_lines = verifier.captured[0].split("\n")
    # La docstring est intacte ; le remplacement est au vrai sorry (ligne 5).
    assert probe_lines[2] == "      Do not use sorry on this goal. -/"
    assert probe_lines[4] == "  trivial"


def test_p5_never_splices_into_a_docstring_without_candidate(
        monkeypatch, tmp_path):
    """Prose visee, aucun vrai sorry dans la declaration : refus, pas de splice."""
    source = (
        "theorem t : True := by\n"
        "  /-- This proof is delicate.\n"
        "      Do not use sorry on this goal. -/\n"
        "  trivial\n"
        "theorem u : True := by\n"
        "  sorry\n"
    )
    fake = tmp_path / "D.lean"
    fake.write_text(source, encoding="utf-8")
    verifier = _CaptureVerifier(tmp_path / "_SorryVerify.lean")
    _patch_lean_verifier(monkeypatch, verifier)

    result = lean_utils.verify_sorry_replacement(str(fake), 3, "trivial")

    assert result["success"] is False
    assert result["error_type"] == "p5_anchor_moved"
    assert verifier.calls == []  # aucune sonde construite ni compilee
    assert fake.read_text(encoding="utf-8") == source


def test_nearest_sorry_line_ignores_docstring_prose_when_given_real_lines():
    """Avec l'ensemble reel, la prose « sorry » n'est jamais candidate."""
    lines = DOCSTRING_FILE.split("\n")
    real = set(find_real_sorry_lines(DOCSTRING_FILE))

    assert nearest_sorry_line(lines, 3, real_sorry_lines=real) == 5
    # Sans l'ensemble (appelants 2-arguments), le comportement historique reste.
    assert nearest_sorry_line(lines, 3) == 3


def test_file_replace_sorry_aimed_at_docstring_prose_targets_the_real_sorry(
        tmp_path):
    """Rejoue la passe 39 : l'agent vise la prose, l'outil doit atteindre 855-shaped."""
    fake, tt = _tools_on_disk(tmp_path, DOCSTRING_FILE, anchor=5)

    result = tt.file_replace_sorry(3, "trivial", build_check=False)

    content = fake.read_text(encoding="utf-8")
    lines = content.split("\n")
    assert "error" not in result[:120].lower()
    assert lines[2] == "      Do not use sorry on this goal. -/"
    assert lines[4] == "  trivial"
    assert find_real_sorry_lines(content) == []


def test_file_replace_sorry_refuses_when_only_prose_looks_like_sorry(tmp_path):
    """Prose seule, aucun vrai jeton : le refus tombe au lieu de splier la docstring."""
    source = (
        "theorem t : True := by\n"
        "  /-- This proof is delicate.\n"
        "      Do not use sorry on this goal. -/\n"
        "  trivial\n"
    )
    fake, tt = _tools_on_disk(tmp_path, source, anchor=3)
    before = fake.read_text(encoding="utf-8")

    result = tt.file_replace_sorry(3, "trivial", build_check=False)

    assert "doesn't contain 'sorry'" in result
    assert fake.read_text(encoding="utf-8") == before
