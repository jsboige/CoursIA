"""Contrat du mode mono-PR de `merge_ready` (#31048).

La voie manuelle du coordinateur fusionnait a la main les PRs que la passe
normale ne peut pas servir : PR signees `myia-ai-01` (HTTP 422 sur son propre
APPROVE), PRs de harnais, passes de rattrapage. Chaque cycle ecrivait sa
boucle, et chaque boucle rejouait une partie des portes -- ou aucune. Le
07/12, le script du cycle c0284 a recu la porte 5bis.ter a la main, hors
depot ; le correctif mourait au nettoyage de `.tmp/`.

Ces tests sont le CONTRAT du mode `--pr N` :
  * le cas fondateur (#28532, base `a1ac0f60`, tete `a81dc552`) est REFUSE par
    la porte 5bis.ter, avec la commande de re-attestation dans le motif ;
  * une paire conforme passe, et son verdict n'est PAS `would-merge` : un
    replay ne fusionne jamais ;
  * sans `--self-signed`, l'approbation reste exigee ; avec, elle est levee
    ET journalisee ;
  * chaque ligne du mode nomme son mode et ses levees ;
  * la sentinelle main rouge vaut aussi en mono-PR ;
  * les combinaisons d'arguments qui trahiraient l'intention sont refusees.

Temoin negatif : sans le cablage `mode` dans `evaluate_pr`, le replay d'une PR
fusionnee s'arrete a `not-open:merged` et le premier test echoue.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "coordination"))
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import merge_ready as mr  # noqa: E402

#: Le cas fondateur, verifie sur `main` : #28532 atteste `python_sha
#: 47311f4120b6` pour sa BRANCHE ; entre-temps `main` a avance sur le meme
#: carnet et le squash pose `45868ebb5b`. La paire est rejouable ici parce que
#: les deux commits sont dans l'histoire du depot.
FOUNDER_PR = 28532
FOUNDER_HEAD = "a81dc552"
FOUNDER_BASE = "a1ac0f60"

GRAIN_BODY = "Grain: MED/notebook -- lane myia-po-2026:CoursIA -- prev: MED/notebook #1"

FILES = [
    {
        "path": (
            "scripts/notebook_tools/twin_pairs.d/"
            "constructeur-01-laws-as-possible-or-impossible-tasks/"
            "0004-2026-11-25-myia-po-2026-CoursIA-2.yaml"
        )
    },
    {
        "path": (
            "MyIA.AI.Notebooks/Physique/Constructeur/"
            "Constructeur-01-Lois-Comme-Taches-Python.ipynb"
        )
    },
]


def _commit_present(sha: str) -> bool:
    res = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "cat-file", "-e", f"{sha}^{{commit}}"],
        capture_output=True,
    )
    return res.returncode == 0


pytestmark = pytest.mark.skipif(
    not (_commit_present(FOUNDER_HEAD) and _commit_present(FOUNDER_BASE)),
    reason=(
        "les commits du cas fondateur de #28532 ne sont pas dans ce clone : "
        "le temoin se rejoue depuis un clone qui les a vus passer"
    ),
)


class WitnessRunner:
    """Runner de test : delegue la SEULE porte mesuree a l'organe reel.

    Tout le reste est repondu par des stubs, mais la porte 5bis.ter lance le
    vrai `check_twin_attestation_squash.py` sur les vrais commits : c'est elle
    que ce contrat garde, et un stub sur elle ne prouverait rien.
    """

    def __init__(self, view: dict | None = None) -> None:
        self.calls: list[list[str]] = []
        self.view = view or _view()

    def run(self, cmd, env=None):
        self.calls.append([str(part) for part in cmd])
        joined = " ".join(str(part) for part in cmd)
        if "gh pr view" in joined:
            return mr.RunResult(0, json.dumps(self.view), "")
        if any("check_twin_attestation_squash.py" in str(part) for part in cmd):
            proc = subprocess.run(
                [str(part) for part in cmd],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                cwd=str(REPO_ROOT),
            )
            return mr.RunResult(proc.returncode, proc.stdout, proc.stderr)
        return mr.RunResult(0, "", "")

    def sleep(self, seconds):  # pragma: no cover - jamais appele ici
        return None

    def twin_calls(self) -> list[list[str]]:
        return [
            call for call in self.calls
            if any("check_twin_attestation_squash.py" in part for part in call)
        ]


def _view(state: str = "MERGED", head: str = FOUNDER_HEAD) -> dict:
    return {
        "number": FOUNDER_PR,
        "state": state,
        "title": "Constructeur : trois taches possibles ou impossibles",
        "isDraft": False,
        "body": GRAIN_BODY,
        "headRefName": "fix/28520-constructeur-01",
        "headRefOid": head,
        "baseRefName": "main",
        "baseRefOid": FOUNDER_BASE,
        "files": list(FILES),
        "changedFiles": len(FILES),
        "comments": [],
        "reviews": [],
    }


@pytest.fixture()
def portes_coutues(monkeypatch):
    """Court-circuite les portes qui ne sont pas sous contrat ici.

    Elles ont leurs propres tests ; les laisser joindre git ou le reseau
    rendrait ce contrat dependant de l'environnement au lieu des commits
    rejoues.
    """
    monkeypatch.setattr(mr, "lean_build_attestation_reason",
                        lambda *a, **k: None)
    monkeypatch.setattr(mr, "run_nits", lambda *a, **k: 0)
    monkeypatch.setattr(mr, "twin_collision_reason", lambda *a, **k: None)
    monkeypatch.setattr(mr, "slot_reservation_reason", lambda *a, **k: None)


def test_replay_founder_refuse_twin_attestation_mismatch(portes_coutues):
    """#28532 rejoue sur sa paire refusee : 5bis.ter la voit, et le dit."""
    runner = WitnessRunner()
    mode = mr.PrMode(self_signed=True, base=FOUNDER_BASE)

    verdict = mr.evaluate_pr(_view(), FOUNDER_PR, runner, {}, mode=mode)

    assert verdict.verdict == "skipped", verdict
    assert verdict.reason is not None
    assert verdict.reason.startswith("twin-attestation-mismatch"), verdict.reason
    # La mesure du cas fondateur, telle que le journal du 27/11 la portait.
    assert "47311f4120b6" in verdict.reason
    # Le motif porte le GESTE : sans lui, la lane lit « atteste X / arbre Y »
    # et n'a pas la commande de re-attestation (#28892).
    assert "check_twin_parity.py --update" in verdict.reason
    # Le mode et la levee sont journalises, pas seulement appliques.
    assert verdict.mode == "replay"
    assert verdict.lifts == ("self-signed:coordinator-approval",)
    # La prelecture REST de l'etape 3bis est hors du chemin replay : une PR
    # fusionnee n'a plus d'etat de mergeabilite a lire.
    assert not any("check-runs" in " ".join(call) for call in runner.calls)
    # Et la porte a bien recu la BASE rejouee, pas `origin/main`.
    twin = runner.twin_calls()
    assert len(twin) == 1, twin
    assert FOUNDER_BASE in twin[0], twin[0]


def test_replay_paire_conforme_passe_sans_promettre_un_merge(portes_coutues):
    """Tete contre elle-meme : l'attestation decrit l'arbre. Verdict nomme."""
    runner = WitnessRunner()
    mode = mr.PrMode(self_signed=True, base=FOUNDER_HEAD)

    verdict = mr.evaluate_pr(_view(), FOUNDER_PR, runner, {}, mode=mode)

    assert verdict.verdict == "replay-ok", verdict
    assert verdict.merged is False
    assert verdict.mode == "replay"


def test_sans_self_signed_l_approbation_reste_exigee(portes_coutues, monkeypatch):
    """Le drapeau est la SEULE levee : sans lui, la porte reste jouee."""
    appels: list[int] = []

    def _approbation(*a, **k):
        appels.append(1)
        return "no-coordinator-approval"

    monkeypatch.setattr(mr, "coordinator_approval_reason", _approbation)
    runner = WitnessRunner()

    sans = mr.evaluate_pr(_view(), FOUNDER_PR, runner, {},
                          mode=mr.PrMode(base=FOUNDER_HEAD))
    assert sans.verdict == "skipped"
    assert sans.reason == "no-coordinator-approval"
    assert sans.lifts is None
    assert appels == [1]

    avec = mr.evaluate_pr(_view(), FOUNDER_PR, runner, {},
                          mode=mr.PrMode(self_signed=True, base=FOUNDER_HEAD))
    assert avec.verdict == "replay-ok", avec
    assert avec.lifts == ("self-signed:coordinator-approval",)
    assert appels == [1], "la porte levee ne doit pas avoir ete rejouee"


def test_journal_nomme_le_mode_et_les_levees():
    """Une porte levee sans trace serait un saut silencieux (#31048)."""
    verdict = mr.PRVerdict(
        FOUNDER_PR, FOUNDER_HEAD, "skipped", "twin-attestation-mismatch:x",
        False, mode="single-pr",
        lifts=("self-signed:coordinator-approval", "harness:scope-exclusions"),
    )

    ligne = verdict.journal_dict()

    assert ligne["mode"] == "single-pr"
    assert ligne["lifts"] == [
        "self-signed:coordinator-approval", "harness:scope-exclusions",
    ]
    # La ligne d'une passe normale reste inchangee : le mode n'ajoute rien
    # quand il n'y en a pas.
    ordinaire = mr.PRVerdict(1, "sha", "would-merge", None, False).journal_dict()
    assert "mode" not in ordinaire and "lifts" not in ordinaire


def test_le_mode_mono_pr_ecrit_sa_ligne_de_journal(tmp_path, portes_coutues):
    """Le chemin complet `--pr` : lecture de la vue, evaluation, une ligne."""
    journal = tmp_path / "journal.jsonl"
    args = argparse.Namespace(
        pr=FOUNDER_PR, self_signed=True, harness=False, base=FOUNDER_BASE,
        apply=False, json=True, max=1, pr_deadline_s=60.0,
    )

    code = mr.run_single_pr(args, WitnessRunner(), {}, journal, {})

    assert code == 1, "le cas fondateur est un refus, pas un feu vert"
    lignes = [
        json.loads(ligne)
        for ligne in journal.read_text(encoding="utf-8").splitlines()
        if ligne.strip()
    ]
    assert len(lignes) == 1, lignes
    ligne = lignes[0]
    assert ligne["pr"] == FOUNDER_PR
    assert ligne["verdict"] == "skipped"
    assert ligne["reason"].startswith("twin-attestation-mismatch")
    assert ligne["mode"] == "replay"
    assert ligne["lifts"] == ["self-signed:coordinator-approval"]


def test_sentinelle_main_rouge_vaut_aussi_en_mono_pr(tmp_path):
    """La voie manuelle ne contournait pas la retenue ; le mode non plus."""
    journal = tmp_path / "journal.jsonl"
    args = argparse.Namespace(
        pr=FOUNDER_PR, self_signed=False, harness=False, base=None,
        apply=False, json=True, max=1, pr_deadline_s=60.0,
    )

    code = mr.run_single_pr(
        args, WitnessRunner(), {}, journal,
        {mr.MAIN_RED_HOLD_NUMBER: "main rouge: test x"},
    )

    assert code == 1
    ligne = json.loads(journal.read_text(encoding="utf-8").strip())
    assert ligne["verdict"] == "skipped"
    assert ligne["reason"].startswith("hold:")
    assert ligne["mode"] == "single-pr"


def test_cli_refuse_les_combinaisons_qui_trahissent_l_intention():
    """Un replay ne fusionne pas ; un drapeau sans `--pr` n'a pas de sens."""
    with pytest.raises(SystemExit):
        mr._parse_args(["--pr", "28532", "--base", "a1ac0f60", "--apply"])
    with pytest.raises(SystemExit):
        mr._parse_args(["--self-signed"])
    with pytest.raises(SystemExit):
        mr._parse_args(["--harness"])

    args = mr._parse_args(["--pr", "28532", "--self-signed", "--harness"])
    assert args.pr == FOUNDER_PR
    assert args.self_signed is True
    assert args.harness is True
    assert args.base is None
