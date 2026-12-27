"""Vacuite de la porte d'axiomes au niveau du LAC (#29362, option D).

Le garde-fou « lake-level non-vacuity » disait « la porte n'a rien
inspecte » des qu'AUCUN module n'enumerait de declaration. C'etait vrai
tant que la vacuite venait d'un defaut de resolution -- et faux pour un
lac qui n'a rien a inspecter.

Mesure fondatrice (2026-11-30, jambe `Proof integrity (differential_lean)`
de la PR #29472, job 141663954786) : apres l'option D, `differential_lean`
ne garde que `DifferentialTour` et `DifferentialTour_en` -- 3 imports et
**zero declaration** chacun, par conception. Le lac est un temoin de
construction, sa porte est vide par construction. L'ancienne regle
laissait la jambe rouge pour TOUTE PR touchant le gate (le self-cover
dispatch tous les lacs).

Le correctif distingue deux vacuitees, en s'appuyant sur la
classification POSITIVE que la boucle calcule deja par module
(`empty_reason == "declaration_free_module"`, mesuree sur le module
parse, pas une liste d'exclusions) :

  - tous les modules declaration-free par conception -> NOTE, non fatal ;
  - liste de modules VIDE -> rouge (la porte n'a reellement rien
    inspecte) ;
  - un zero que la classification n'explique pas -> rouge.

Ce fichier fixe ces trois cas, plus un controle negatif (un lac qui
declare garde sa porte active, et n'imprime aucune NOTE de vacuite).
Le harnais est celui de `test_axiom_check_step_i18n_display.py` : le
VRAI step tourne en sous-processus sur un GITHUB_WORKSPACE fabrique,
avec un `lean_server` stub -- aucun Lean dans la boucle.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
STEP = REPO_ROOT / "scripts" / "lean" / "axiom_check_step.py"

# Verificateur factice, pilote par l'environnement : nombre de
# declarations enumerees et raison d'un zero. Le step ne consomme que
# `LeanVerifier.check_axioms` et les champs de son dictionnaire.
_LEAN_SERVER_STUB = '''
import os


class LeanVerifier:
    """Verificateur factice : la forme de reponse du vrai, sans Lean."""

    def __init__(self):
        self.project_dir = None

    def check_axioms(self, module, whitelist=None, fail_on_sorry=False):
        n = int(os.environ.get("STUB_DECLS", "0"))
        reason = os.environ.get("STUB_EMPTY_REASON", "") or None
        return {
            "declarations": [f"{module}.stubDecl{i}" for i in range(n)],
            "axioms": [],
            "forbidden": [],
            "has_sorry": False,
            "success": True,
            "error": None,
            "empty_reason": None if n else reason,
            "raw_output": "",
        }
'''


def _build_workspace(root: Path) -> Path:
    """Fabrique un GITHUB_WORKSPACE minimal pour le step."""
    agent_tests = root / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests"
    agent_tests.mkdir(parents=True)
    (agent_tests / "lean_server.py").write_text(_LEAN_SERVER_STUB, encoding="utf-8")

    # Les deux modules importes depuis `scripts/lean/` sont COPIES du
    # depot : on exerce le vrai filtre `_en`, pas une reecriture.
    lean_dir = root / "scripts" / "lean"
    lean_dir.mkdir(parents=True)
    for name in ("check_target_coverage.py", "allow_list.py"):
        shutil.copy2(REPO_ROOT / "scripts" / "lean" / name, lean_dir / name)

    lake = root / "MyIA.AI.Notebooks" / "fake_lake"
    lake.mkdir(parents=True)
    (lake / "Alpha.lean").write_text("-- stub\n", encoding="utf-8")
    (lake / "Alpha_en.lean").write_text("-- stub\n", encoding="utf-8")
    return root


def _run(root: Path, modules: str, decls: int = 0,
         empty_reason: str = "") -> subprocess.CompletedProcess:
    """Execute le vrai step et rend le processus (rc + stdout)."""
    env = dict(os.environ)
    env.update({
        "GITHUB_WORKSPACE": str(root),
        "PROJECT_PATH": "MyIA.AI.Notebooks/fake_lake",
        "MODULES": modules,
        "DISPLAY_NAME": "fake_lake",
        "ALLOW": "",
        # Reglage de la CI (lean-axiom : fail-on-sorry par defaut a true).
        "FAIL_ON_SORRY": "true",
        "INCLUDE_I18N_SIBLINGS": "true",
        "STUB_DECLS": str(decls),
        "STUB_EMPTY_REASON": empty_reason,
    })
    return subprocess.run(
        [sys.executable, str(STEP)],
        env=env, cwd=str(root), capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )


def _lines(out: str, prefix: str) -> list[str]:
    return [ln for ln in out.splitlines() if ln.startswith(prefix)]


def test_un_lac_entierement_declaration_free_est_vacuite_par_conception(
        tmp_path: Path) -> None:
    """Le cas mesure : tous les modules declaration-free par conception.

    C'est l'etat de `differential_lean` apres l'option D. La porte n'a
    rien a inspecter et le dit -- elle ne fait plus echouer la jambe.
    """
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha,Alpha_en",
                empty_reason="declaration_free_module")

    assert proc.returncode == 0, (
        f"rc={proc.returncode} -- un lac entierement declaration-free ne "
        f"doit plus rougir\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}")
    notes = _lines(proc.stdout, "NOTE: lake-level vacuity by design")
    assert len(notes) == 1, proc.stdout
    assert "2 module(s)" in notes[0], notes[0]
    assert not _lines(proc.stdout, "FAIL: lake-level non-vacuity"), proc.stdout
    # Le detail par module reste dit : le lac est vide, pas muet.
    assert len(_lines(proc.stdout, "NOTE: 2 module(s) declaration-free")) == 1
    assert "OK: no forbidden axioms" in proc.stdout


def test_un_zero_non_classe_reste_rouge(tmp_path: Path) -> None:
    """Controle negatif du correctif : le cas d'origine reste rouge.

    Un zero que la classification n'explique pas (`source_not_found`,
    `no_declarations_enumerated`, ...) est un trou de resolution : la
    porte n'a rien inspecte et doit hurler. Le correctif ne blanchit que
    ce qui est POSITIVEMENT classe.
    """
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha", empty_reason="source_not_found")

    assert proc.returncode == 1, (
        f"rc={proc.returncode} -- un zero non classe doit rester rouge\n"
        f"stdout:\n{proc.stdout}")
    assert "source gap" in proc.stdout, proc.stdout
    assert "empty_reason=source_not_found" in proc.stdout, proc.stdout
    assert not _lines(proc.stdout, "NOTE: lake-level vacuity by design")


def test_une_liste_de_modules_vide_est_rouge(tmp_path: Path) -> None:
    """Une liste explicite vide : la porte n'a reellement rien inspecte.

    Ce cas n'est pas la vacuite par conception -- c'est un manifeste qui
    ne nomme aucun module. (La derivation `*` s'arrete plus tot, sur son
    propre message ; ce test vise la branche liste explicite.)
    """
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "")

    assert proc.returncode == 1, proc.stdout
    assert _lines(proc.stdout, "FAIL: lake-level non-vacuity"), proc.stdout
    assert "list is EMPTY" in proc.stdout, proc.stdout
    assert not _lines(proc.stdout, "NOTE: lake-level vacuity by design")


def test_un_lac_qui_declare_garde_sa_porte_active(tmp_path: Path) -> None:
    """Controle negatif : un module qui declare n'est pas concerne.

    Aucune NOTE de vacuite ne doit apparaitre -- sinon le correctif
    aurait rendu le message inconditionnel et perdu son sens.
    """
    root = _build_workspace(tmp_path / "ws")
    proc = _run(root, "Alpha,Alpha_en", decls=3)

    assert proc.returncode == 0, proc.stdout
    assert not _lines(proc.stdout, "NOTE: lake-level vacuity"), proc.stdout
    assert _lines(proc.stdout, "  declarations: 3 enumerated"), proc.stdout
