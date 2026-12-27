"""merge_ready et le lot de tests (#25510) : eteint, rien ne change ; allume, il attend."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_merge_ready as base  # noqa: E402

JAMBES_DE_LA_TETE = f"commits/{base.HEAD}/check-runs"
# Les lectures du VERDICT (`lot_reel.statut_du_lot`, avec `--jq`). L'etape de l'arbre
# combine lit le meme statut sans `--jq` (`lot_a_la_tete`, #33584) : elle ne compte pas ici.
STATUTS = "/statuses?per_page=100 --jq"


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


def _statut(etat: str, auteur: str = base.mr.lot_reel.COORDINATEUR) -> str:
    """Un statut de lot, au format demande a `gh api`."""
    return json.dumps({"context": base.mr.lot_reel.CONTEXTE, "state": etat,
                       "auteur": auteur}) + "\n"


class RunnerDeLot(base.ScriptedRunner):
    """`variable` et `statut` : ce que GitHub rend ; None = lecture en echec.

    `tete_du_statut` : le commit qui porte `statut` ; les autres n'en ont aucun.
    """

    def __init__(self, variable: str | None = "true\n", statut: str | None = "",
                 tete_du_statut: str = base.HEAD, **kw):
        super().__init__(**kw)
        self.variable, self.statut, self.tete_du_statut = variable, statut, tete_du_statut

    def run(self, cmd, *args, **kw):
        if cmd[:2] == ["gh", "api"]:
            chemin = cmd[2].split("?")[0]
            statut = self.statut if f"/commits/{self.tete_du_statut}/" in chemin else ""
            for fin, rendu in (("/actions/variables", self.variable), ("/statuses", statut)):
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
    assert runner.lectures(JAMBES_DE_LA_TETE) == 0 and runner.lectures(STATUTS) == 0
    # L'interrupteur se lit une fois par passe, pas une fois par PR.
    assert runner.lectures("/actions/variables") == 1


@pytest.mark.parametrize("statut, verdict, motif", [
    ("", "skipped", "lot:en-attente"),
    (_statut("failure"), "skipped", "lot:rouge"),
    (None, "skipped", "lot:illisible"),
    (_statut("success", "quelquun"), "skipped", "lot:en-attente"),
    (_statut("success"), "merged", None),
], ids=["sans-statut", "rouge", "illisible", "autre-compte", "vert"])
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
    assert _verdict(tmp_path, runner)[0] == "merged" and runner.lectures(STATUTS) == 0


def test_interrupteur_illisible_une_suite_sautee_attend(tmp_path):
    """Dans le doute, une PR que personne n'a testee ne fusionne pas."""
    runner = RunnerDeLot(None, check_runs=SAUTEE)
    assert _verdict(tmp_path, runner) == ("skipped", "lot:en-attente")


# --- jambes annulees : la lecture finale suit le `PR gate` ---------------------------------
#
# Exception declaree dans `unstable_state_reason` : le `PR gate` lit le statut du lot quel que
# soit l'interrupteur (#33645), et un lot joue a la main le pose variable eteinte. Ces temoins
# tournent donc variable ABSENTE ("").

REFUS = "mergeable-state:unstable:Scripts Tests (CPU) (2):cancelled"
ACCEPTE = "unstable-accepted:0 advisory/cancelled-superseded+1 par-le-lot"


def _instable(variable: str, statut: str | None, jambes: str, **kw) -> RunnerDeLot:
    return RunnerDeLot(
        variable, statut, check_runs=jambes,
        pulls=[{"mergeable_state": "unstable", "head": {"sha": base.HEAD}}], **kw)


@pytest.mark.parametrize("variable", ["", "true\n"], ids=["absente", "allumee"])
def test_un_lot_vert_du_coordinateur_remplace_une_jambe_annulee(tmp_path, variable):
    runner = _instable(variable, _statut("success"), ANNULEE)
    assert _verdict(tmp_path, runner) == ("merged", ACCEPTE)
    # Une lecture, a la tete exacte ; aucun lot n'est lance.
    assert runner.lectures(f"commits/{base.HEAD}{STATUTS}") == runner.lectures(STATUTS) == 1
    assert runner.lectures("dispatches") == 0


def test_le_lot_ne_juge_que_les_jobs_qu_il_joue(tmp_path):
    """Une garde annulee hors du lot reste bloquante, lot vert ou pas."""
    runner = _instable("", _statut("success"), _jambes(("Lean Build", "cancelled")))
    assert _verdict(tmp_path, runner) == (
        "skipped", "mergeable-state:unstable:Lean Build:cancelled")
    assert runner.lectures(STATUTS) == 0


@pytest.mark.parametrize("statut, tete", [
    ("", base.HEAD),
    (None, base.HEAD),
    (_statut("failure"), base.HEAD),
    (_statut("success", "quelquun"), base.HEAD),
    (_statut("success"), "0" * 40),
], ids=["sans-statut", "illisible", "lot-rouge", "autre-compte", "autre-tete"])
def test_eteint_une_jambe_annulee_sans_lot_vert_reste_refusee(tmp_path, statut, tete):
    runner = _instable("", statut, ANNULEE, tete_du_statut=tete)
    assert _verdict(tmp_path, runner) == ("skipped", REFUS)
    assert runner.lectures(STATUTS) == 1 and runner.lectures("dispatches") == 0


@pytest.mark.parametrize("jambes, verdict", [
    (JOUEE, "merged"),
    (SAUTEE, "merged"),
    # Une jambe rouge a mesure quelque chose : le lot ne l'efface pas.
    (ROUGE, "skipped"),
], ids=["jouee", "sautee", "rouge"])
def test_eteint_sans_jambe_annulee_le_statut_n_est_pas_lu(tmp_path, jambes, verdict):
    runner = _instable("", _statut("success"), jambes)
    assert _verdict(tmp_path, runner)[0] == verdict
    assert runner.lectures(STATUTS) == 0
