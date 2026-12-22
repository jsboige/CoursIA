"""merge_ready et le lot de tests (#25510) : eteint, rien ne change ; allume, il attend."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_merge_ready as base  # noqa: E402

JAMBES_DE_LA_TETE = f"commits/{base.HEAD}/check-runs"


def _jambes(*lourdes: tuple[str, str]) -> str:
    """Un `PR gate` vert et ces jambes de la suite lourde, au format de `gh api`."""
    return "\n".join(
        json.dumps({"name": nom, "conclusion": conclusion, "status": "completed",
                    "started_at": "2026-12-22T10:00:00Z", "id": numero})
        for numero, (nom, conclusion) in enumerate((("PR gate", "success"), *lourdes), start=4)
    )


SAUTEE = _jambes(("Scripts Tests (CPU)", "skipped"))
JOUEE = _jambes(("Scripts Tests (CPU) (1)", "success"), ("Scripts Tests (CPU) (2)", "success"))
ANNULEE = _jambes(("Scripts Tests (CPU) (1)", "success"), ("Scripts Tests (CPU) (2)", "cancelled"))
ROUGE = _jambes(("Scripts Tests (CPU) (1)", "success"), ("Scripts Tests (CPU) (2)", "failure"))


class RunnerDeLot(base.ScriptedRunner):
    """`variable` et `statut` : ce que GitHub rend ; None = lecture en echec."""

    def __init__(self, variable: str | None = "true\n", statut: str | None = "", **kw):
        super().__init__(**kw)
        self.variable, self.statut = variable, statut

    def run(self, cmd, *args, **kw):
        if cmd[:2] == ["gh", "api"]:
            chemin = cmd[2].split("?")[0]
            for fin, rendu in (("/actions/variables", self.variable), ("/status", self.statut)):
                if chemin.endswith(fin):
                    self.calls.append((list(cmd), None))
                    return base.mr.RunResult(int(rendu is None), rendu or "", "")
        return super().run(cmd, *args, **kw)

    def lectures(self, morceau: str) -> int:
        return sum(morceau in f for f in self.flat())


def _verdict(tmp_path, runner) -> tuple[str, str | None]:
    rc, lignes, _ = base.run_organ(tmp_path, runner, extra=("--apply",))
    assert rc == 0
    return lignes[-1]["verdict"], lignes[-1].get("reason")


@pytest.fixture(autouse=True)
def _pile_vide(monkeypatch):
    monkeypatch.setattr(base.mr.gate, "default_stack_index", base._index_de_pile_vide)


@pytest.mark.parametrize("variable", ["", "false\n"])
@pytest.mark.parametrize("jambes", [JOUEE, SAUTEE], ids=["jouee", "sautee"])
def test_eteint_rien_n_est_lu_a_la_tete(tmp_path, variable, jambes):
    """Le comportement de `main` : ni jambes, ni statut, ni attente."""
    runner = RunnerDeLot(variable, None, check_runs=jambes, prs=(123, 124))
    assert _verdict(tmp_path, runner)[0] == "merged"
    assert runner.lectures(JAMBES_DE_LA_TETE) == 0 and runner.lectures("/status?") == 0
    # L'interrupteur se lit une fois par passe, pas une fois par PR.
    assert runner.lectures("/actions/variables") == 1


@pytest.mark.parametrize("statut, verdict, motif", [
    ("", "skipped", "lot:en-attente"),
    ("failure\n", "skipped", "lot:rouge"),
    (None, "skipped", "lot:illisible"),
    ("success\n", "merged", None),
])
def test_allume_une_suite_sautee_attend_le_verdict_du_lot(tmp_path, statut, verdict, motif):
    runner = RunnerDeLot(statut=statut, check_runs=SAUTEE)
    rendu, raison = _verdict(tmp_path, runner)
    assert rendu == verdict
    if motif:
        assert raison == motif
        # Le motif tombe avant les organes couteux.
        assert runner.lectures("check_unaddressed_nits.py") == 0


@pytest.mark.parametrize("variable", ["true\n", None])
def test_une_suite_qui_a_tourne_passe_sans_le_statut_du_lot(tmp_path, variable):
    """Un statut illisible ne refuse pas une PR deja testee."""
    runner = RunnerDeLot(variable, None, check_runs=JOUEE)
    assert _verdict(tmp_path, runner)[0] == "merged" and runner.lectures("/status?") == 0


def test_interrupteur_illisible_une_suite_sautee_attend(tmp_path):
    """Dans le doute, une PR que personne n'a testee ne fusionne pas."""
    runner = RunnerDeLot(None, check_runs=SAUTEE)
    assert _verdict(tmp_path, runner) == ("skipped", "lot:en-attente")


# --- jambes annulees : la lecture finale suit le `PR gate` ---------------------------------


@pytest.mark.parametrize("jambes, statut, verdict, motif", [
    (ANNULEE, "success\n", "merged", "unstable-accepted:0 advisory/cancelled-superseded+1 par-le-lot"),
    (ANNULEE, "", "skipped", "mergeable-state:unstable:Scripts Tests (CPU) (2):cancelled"),
    (ANNULEE, None, "skipped", "mergeable-state:unstable:Scripts Tests (CPU) (2):cancelled"),
    # Une jambe rouge a mesure quelque chose : le lot ne l'efface pas.
    (ROUGE, "success\n", "skipped", "mergeable-state:unstable:Scripts Tests (CPU) (2):failure"),
], ids=["annulee-lot-vert", "annulee-sans-lot", "annulee-lot-illisible", "rouge-lot-vert"])
def test_un_lot_vert_remplace_une_jambe_annulee(tmp_path, jambes, statut, verdict, motif):
    runner = RunnerDeLot(
        "", statut, check_runs=jambes,
        pulls=[{"mergeable_state": "unstable", "head": {"sha": base.HEAD}}])
    assert _verdict(tmp_path, runner) == (verdict, motif)
    assert runner.lectures("/status?") == (jambes is ANNULEE)
