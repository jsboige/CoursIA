"""La cascade du mode degrade sur l'etape arbre combine (#32336).

LE DEFAUT MESURE (journal `%LOCALAPPDATA%/CoursIA/merge_ready/journal.jsonl`,
passe du 15/12, 16:57Z -> 19:37Z) :

| Passage | Fenetre | Ce qui s'y passe |
|---|---|---|
| 5065 | 16:57:54Z -> 17:41:20Z | PR #32273 : `combined-tree-unreadable`, 11 min 14 s. PR #32289 : `combined-tree-timeout`, 4 min 35 s. |
| 5066 | 18:16:09Z -> 18:43:14Z | 5 PRs en `combined-tree-timeout`, chacune a 4 min 35 s : #32263, #32307, #32310, #32273, #32289. |

Les 4 min 35 s valent exactement `PR_DEADLINE_DEGRADED_S = 275 s`. Ce n'est
pas une coincidence : c'est l'echeance DEGRADEE qui tue l'etape arbre
combine, dont le delai PROPRE est `COMBINED_TREE_TIMEOUT_S = 900 s`.

LE MECANISME (lu dans `scripts/coordination/merge_ready.py`) :

1. `SubprocessRunner.run` donne au sous-processus le delai
   `min(delai_propre, reste)`, ou `reste` est le reliquat de l'echeance de
   PR ;
2. en mode degrade, l'echeance de PR vaut 275 s (l. 5466) -- donc
   SOUS le delai propre de l'etape (900 s) : l'etape est tronquee, son rc
   vaut 124, et le motif rendu est `combined-tree-timeout` ;
3. le mode degrade est un verrou a sens unique : une fois arme, il l'est
   pour le reste de la passe. Les PRs qui atteignent l'etape sont saisies
   en cascade -- approuvees et `clean` ou non.

LE CORRECTIF, en deux pieces :

- une etape qui a SON delai le GARDE : le reliquat de l'echeance de PR ne
  la tronque plus, et le temps qu'elle consomme est mis en PAUSE pour le
  budget de la PR (les etapes suivantes de la meme PR retrouvent leur
  reliquat) ;
- le depassement d'une etape a delai PROPRE n'ARME plus le mode degrade :
  c'est le budget de l'etape qui a expire, pas l'evaluation.

LE FAIL-CLOSED EST INTACT : une etape qui depasse SON delai rend toujours
`combined-tree-timeout`, et rien n'est fusionne sur une mesure expiree.

ECHELLE

Les temoins sont a l'ECHELLE de l'echelle de production : une etape de
900 s ne se joue pas dans une suite. Les bornes sont ramenees : delai
propre de l'etape 5 s, echeance degradee 0,3 s, etape reelle 1 s. La
falsification est la meme dans les deux echelles : sans le raccordement au
delai propre, l'etape herite de l'echeance degradee (0,3 s), expire, et le
motif `combined-tree-timeout` revient.

Aucun reseau : les lectures `gh` passent par le runner scripte de
`test_merge_ready.py`, et l'etape arbre combine est un script Python
local qui dort.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

import merge_ready as mr
from scripts.tests.test_merge_ready import ScriptedRunner, default_view


# --- l'echelle ----------------------------------------------------------------

#: Le delai PROPRE de l'etape (900 s en production).
DELAI_ETAPE_S = 5.0
#: L'echeance DEGRADEE de la PR (275 s en production).
ECHEANCE_DEGRADEE_S = 0.3
#: La duree REELLE de l'etape (246-327 s mesurees ; 674 s sur le timeout
#: interne de l'organe).
DUREE_ETAPE_S = 1.0

#: Les PRs saisies en cascade le 15/12 APRES l'ouverture (journal, passage
#: 5066 : 18:16:09Z -> 18:43:14Z).
VICTIMES = (32263, 32289, 32307, 32310)
#: La PR qui a ARME le mode degrade : son arbre combine a rendu le timeout
#: INTERNE de l'organe (`combined-tree-unreadable:timeout`, 11 min 14 s).
#: Elle figure aussi parmi les saisies du passage 5066 -- elle a ete
#: reevaluee sous l'echeance degradee, et saisie une seconde fois.
OUVERTURE = 32273
#: Une PR qui expire sur une LECTURE (pas sur une etape) : c'est le
#: declencheur classique du mode degrade. Son numero est inferieur a celui
#: des victimes, pour qu'elle soit evaluee AVANT elles.
OUVERTURE_LECTURE = 31000

#: Les options de la passe rejouee : echeance degradee a l'echelle, budget
#: de passe large (les etapes dorment), plafond de timeout bas (un timeout
#: suffit a armer le mode degrade).
PASS_ARGS = (
    "--pr-deadline-degraded-s", "0.3",
    "--pass-budget-s", "60",
    "--timeout-budget-s", "0.05",
)


def _env_complet() -> dict[str, str]:
    """L'environnement herite : un sous-processus sans `PATH` n'est pas un
    sous-processus de test, c'est un incident d'environnement."""
    return dict(os.environ)


def _ecrire_combined_factice(tmp_path: Path, duree_s: float,
                              prs_timeout: tuple[int, ...] = ()) -> Path:
    """Un script qui JOUE l'etape : il dort, puis repond.

    L'etape reelle (`premerge_combined_check.py`) dort LONGtemps (246-327 s
    mesures). Le factice en fait de meme, a l'echelle du temoin. Pour les PRs
    de `prs_timeout`, l'organe rend son propre timeout interne : c'est ce
    qui arme le mode degrade le 15/12.
    """
    script = tmp_path / "combined_factice.py"
    script.write_text(
        "import sys, time, json\n"
        f"time.sleep({duree_s!r})\n"
        "args = sys.argv\n"
        "pr = int(args[args.index('--pr') + 1])\n"
        f"if pr in {set(prs_timeout)!r}:\n"
        "    sys.stdout.write(json.dumps({'verdict': 'UNREADABLE', "
        "'reason': 'timeout'}) + '\\n')\n"
        "    sys.exit(3)\n"
        "sys.stdout.write(json.dumps({'verdict': 'GREEN', 'failed': [], "
        "'output_tail': ''}) + '\\n')\n"
        "sys.exit(0)\n",
        encoding="utf-8",
    )
    return script


def _brancher_combined(monkeypatch, script: Path) -> None:
    """Fait pointer l'etape vers le script factice (les autres organes
    gardent leur chemin relatif)."""
    def _repo_relative(path):
        if path == mr.COMBINED_PATH:
            return str(script)
        return str(path)

    monkeypatch.setattr(mr, "_repo_relative", _repo_relative)


# --- temoin 1 : le delai propre n'est pas tronque ----------------------------


def test_le_delai_propre_de_l_etape_n_est_pas_tronque_par_l_echeance_de_pr(
    monkeypatch,
):
    """L'etape garde SON delai : 5 s sous une echeance de PR de 0,3 s.

    Sans le raccordement au delai PROPRE, le sous-processus herite du
    reliquat de l'echeance de PR (0,3 s) -- et expire, comme le 15/12 ou
    l'arbre combine a ete coupe a 275 s.
    """
    captures: list[float | None] = []

    class _Proc:
        returncode = 0
        stdout = ""
        stderr = ""

    def _run_factice(cmd, **kw):
        captures.append(kw.get("timeout"))
        return _Proc()

    monkeypatch.setattr(mr.subprocess, "run", _run_factice)

    runner = mr.SubprocessRunner()
    runner.set_pr_budget(ECHEANCE_DEGRADEE_S)
    mr._set_cmd_own_deadline(runner, DELAI_ETAPE_S)
    runner.run(["echo", "etape"])

    assert captures == [DELAI_ETAPE_S], captures


def test_un_delai_de_commande_ordinaire_reste_tronque_par_l_echeance_de_pr(
    monkeypatch,
):
    """Le contraste : un delai ORDINAIRE reste tronque par l'echeance de PR.

    C'est le contrat d'avant, inchange : `set_cmd_timeout` pose un delai de
    commande, pas un delai d'ETAPE. Seule l'etape a delai propre echappe a
    la troncature.
    """
    captures: list[float | None] = []

    class _Proc:
        returncode = 0
        stdout = ""
        stderr = ""

    def _run_factice(cmd, **kw):
        captures.append(kw.get("timeout"))
        return _Proc()

    monkeypatch.setattr(mr.subprocess, "run", _run_factice)

    runner = mr.SubprocessRunner()
    runner.set_pr_budget(ECHEANCE_DEGRADEE_S)
    mr._set_cmd_timeout(runner, DELAI_ETAPE_S)
    runner.run(["echo", "etape"])

    assert len(captures) == 1, captures
    assert captures[0] <= ECHEANCE_DEGRADEE_S, captures
    assert captures[0] < DELAI_ETAPE_S, (
        "un delai ordinaire est tronque par l'echeance de PR : %s" % captures
    )


# --- temoin 2 : le temps de l'etape est mis en pause ------------------------


def test_le_temps_de_l_etape_est_mis_en_pause_pour_le_budget_de_pr(tmp_path):
    """L'etape ne vide pas le budget de la PR.

    L'etape dort 1 s sous une echeance de PR de 0,3 s. Sans la pause, le
    budget est epuise : la commande suivante de la meme PR ne part plus
    (`echeance de PR atteinte`). Avec la pause, elle part -- les etapes
    suivantes de l'evaluation retrouvent leur reliquat.
    """
    script = tmp_path / "dort.py"
    script.write_text("import time\ntime.sleep(1.0)\n", encoding="utf-8")

    runner = mr.SubprocessRunner()
    runner.set_pr_budget(ECHEANCE_DEGRADEE_S)
    mr._set_cmd_own_deadline(runner, DELAI_ETAPE_S)
    res_etape = runner.run([sys.executable, str(script)])
    assert res_etape.returncode == 0, res_etape

    res_suivant = runner.run([sys.executable, "-c", "pass"])
    assert res_suivant.returncode == 0, (
        "le budget de la PR a ete vide par l'etape : il ne doit pas l'etre"
    )


# --- temoin 3 : l'etape passe sous une echeance degradee -------------------


def test_une_etape_plus_longue_que_l_echeance_degrade_passe(
    monkeypatch, tmp_path,
):
    """L'etape garde son delai propre EN MODE DEGRADE.

    C'est le temoin central : une etape de 1 s sous une echeance degradee
    de 0,3 s. Sans le raccordement au delai propre, l'etape herite de
    0,3 s, expire, et le motif `combined-tree-timeout` revient -- le
    symptome mesure sur les 5 PRs du 15/12.
    """
    script = _ecrire_combined_factice(tmp_path, DUREE_ETAPE_S)
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", DELAI_ETAPE_S)

    runner = mr.SubprocessRunner()
    runner.set_pr_budget(ECHEANCE_DEGRADEE_S)
    raison, detail = mr._combined_tree(runner, 123, "abc123", _env_complet())

    assert (raison, detail) == (None, None), (
        "l'etape aurait du passer : elle dure 1 s, son delai propre est de 5 s"
    )


def test_une_etape_au_dela_de_son_delai_propre_reste_saisie(
    monkeypatch, tmp_path,
):
    """LE FAIL-CLOSED : au-dela de SON delai, l'etape est SAISIE.

    Ce n'est pas un arbre ROUGE : une mesure impossible ne rougit pas
    l'arbre. Le motif reste `combined-tree-timeout`, et rien n'est
    fusionne.
    """
    script = _ecrire_combined_factice(tmp_path, 30.0)
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", 0.5)

    runner = mr.SubprocessRunner()
    runner.set_pr_budget(ECHEANCE_DEGRADEE_S)
    raison, detail = mr._combined_tree(runner, 123, "abc123", _env_complet())

    assert raison == "combined-tree-timeout", raison
    assert not (raison or "").startswith("combined-tree-red"), (
        "un delai expire n'est pas un arbre rouge"
    )


# --- temoin 4 : le motif d'etape n'arme pas le mode degrade -----------------


def test_un_motif_d_etape_a_delai_propre_est_reconnu():
    """Les motifs d'ETAPE a delai PROPRE sont nommes, les autres non."""
    assert mr._est_un_timeout_d_etape("combined-tree-unreadable:timeout")
    assert mr._est_un_timeout_d_etape("combined-tree-timeout")
    assert mr._est_un_timeout_d_etape("twin-collision-timeout:open-claims")
    assert not mr._est_un_timeout_d_etape("twin-attestation-timeout")
    assert not mr._est_un_timeout_d_etape("timeout:300.0")
    assert not mr._est_un_timeout_d_etape(None)


# --- temoin 5 : la sequence mesuree, rejouee -------------------------------


class RunnerCombineReel(mr.SubprocessRunner):
    """Le runner REEL pour l'etape arbre combine, le runner scripte pour le
    reste.

    L'etape passe par `SubprocessRunner.run` -- c'est la que vit la BORNE
    (le delai effectif du sous-processus). Les lectures `gh` restent
    scriptees : aucun reseau. Les rc 124 scriptes sont signales a
    l'observateur de timeout, comme le fait le runner reel.
    """

    def __init__(self, scripte: ScriptedRunner, script: Path,
                 prs_vues_timeout: tuple[int, ...] = ()) -> None:
        super().__init__()
        self.scripte = scripte
        self.script = script
        self.prs_vues_timeout = set(prs_vues_timeout)
        self.vues_timeout: list[int] = []
        self.delais_vus: list[float | None] = []

    def run(self, cmd, env=None):
        c = list(cmd)
        if len(c) > 1 and c[1] == str(self.script):
            self.delais_vus.append(self._cmd_timeout_s)
            return super().run(cmd, env)
        if c[:3] == ["gh", "pr", "view"] and len(c) > 3 and c[3].isdigit():
            pr = int(c[3])
            if pr in self.prs_vues_timeout:
                self.vues_timeout.append(pr)
                res = mr.RunResult(mr.TIMEOUT_RC, "", "delai depasse")
                if callable(self.timeout_observer):
                    self.timeout_observer(c, res.returncode, 0.0)
                return res
        res = self.scripte.run(cmd, env)
        if res.returncode == mr.TIMEOUT_RC and callable(self.timeout_observer):
            self.timeout_observer(c, res.returncode, 0.0)
        return res

    def run_many(self, cmds, env=None):
        return [self.run(c, env) for c in cmds]

    def sleep(self, seconds: float) -> None:
        pass


@pytest.fixture(autouse=True)
def _porte_stack_mesuree(monkeypatch):
    """Porte STACK injectee : aucun git reel."""
    monkeypatch.setattr(mr.gate, "default_stack_index", lambda: {})


def _passe(tmp_path, runner, extra=()):
    journal = tmp_path / "journal.jsonl"
    hold = tmp_path / "hold.txt"
    hold.write_text("", encoding="utf-8")
    rc = mr.run(
        ["--journal", str(journal), "--hold-file", str(hold), "--max", "1000",
         *extra],
        runner=runner,
    )
    lines = []
    if journal.is_file():
        lines = [
            json.loads(row)
            for row in journal.read_text(encoding="utf-8").splitlines()
            if row.strip()
        ]
    return rc, lines


def test_la_sequence_de_18h16_a_18h43_ne_saisit_plus_les_victimes(
    monkeypatch, tmp_path,
):
    """LE DEFAUT REJOUE : l'ouverture (#32273), puis les PRs saisies.

    Sur le 15/12, l'ouverture a rendu `combined-tree-unreadable:timeout` --
    l'organe de l'arbre combine a rendu son propre timeout interne
    (`DEFAULT_TIMEOUT_S = 600 s`), et l'etape a dure 11 min 14 s. Ce motif
    contient `timeout` : il a ARME le mode degrade, et l'echeance degradee
    (275 s) a tronque l'etape arbre combine (900 s) de toutes les PRs
    suivantes -- cinq d'affilee, a 4 min 35 s chacune, dont quatre
    approuvees et `clean`.

    Apres le correctif, le depassement d'une etape a delai PROPRE n'arme
    plus le mode degrade : l'echeance d'evaluation reste pleine, et aucune
    victime n'est saisie sur `combined-tree-timeout`.
    """
    monkeypatch.setenv(mr.COMBINED_DISABLE_ENV, "1")
    script = _ecrire_combined_factice(
        tmp_path, DUREE_ETAPE_S, prs_timeout=(OUVERTURE,),
    )
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", DELAI_ETAPE_S)

    prs = (OUVERTURE,) + VICTIMES
    scripte = ScriptedRunner(
        prs=prs,
        views={pr: default_view(pr=pr) for pr in prs},
    )
    runner = RunnerCombineReel(scripte, script)

    rc, lines = _passe(tmp_path, runner, extra=PASS_ARGS)

    assert rc == 0, rc
    ouverture = [l for l in lines if l["pr"] == OUVERTURE]
    assert ouverture, "l'ouverture n'a pas ete evaluee"
    assert ouverture[0]["reason"] == "combined-tree-unreadable:timeout", (
        ouverture[0]["reason"]
    )
    saisies = [
        (l["pr"], l["reason"]) for l in lines
        if (l.get("reason") or "").startswith("combined-tree-timeout")
    ]
    assert not saisies, (
        "des PRs ont ete saisies sur le delai de l'etape : %s" % (saisies,)
    )


def test_le_motif_d_etape_n_arme_plus_le_mode_degrade(
    monkeypatch, tmp_path, capsys,
):
    """L'ouverture mesuree n'arme PLUS le mode degrade.

    C'est la seconde piece du correctif : le depassement d'une etape a
    delai PROPRE est un defaut de l'etape, pas une evaluation gaspillee.
    Armer le mode degrade sur ce motif, c'est tronquer l'etape elle-meme --
    et la boucle s'auto-entretient.
    """
    monkeypatch.setenv(mr.COMBINED_DISABLE_ENV, "1")
    script = _ecrire_combined_factice(
        tmp_path, DUREE_ETAPE_S, prs_timeout=(OUVERTURE,),
    )
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", DELAI_ETAPE_S)

    prs = (OUVERTURE,) + VICTIMES
    scripte = ScriptedRunner(
        prs=prs,
        views={pr: default_view(pr=pr) for pr in prs},
    )
    runner = RunnerCombineReel(scripte, script)

    rc, lines = _passe(tmp_path, runner, extra=PASS_ARGS)

    assert rc == 0, rc
    ouverture = [l for l in lines if l["pr"] == OUVERTURE]
    assert ouverture, "l'ouverture n'a pas ete evaluee"
    assert ouverture[0]["reason"] == "combined-tree-unreadable:timeout", (
        ouverture[0]["reason"]
    )
    sortie = capsys.readouterr().out
    assert "MODE DEGRADE" not in sortie, (
        "le motif d'etape a arme le mode degrade : la boucle s'auto-entretient"
    )


def test_les_victimes_ne_sont_plus_saisies_sous_l_echeance_degradee(
    monkeypatch, tmp_path, capsys,
):
    """SOUS l'echeance degradee, les victimes passent l'etape.

    Temoin de la premiere piece du correctif : le mode degrade EST arme --
    ici par une LECTURE de PR qui expire, pas par une etape -- et les
    victimes sont neanmoins evaluees. Avant le correctif, l'etape arbre
    combine de chacune herait de l'echeance degradee (275 s en
    production), expirait, et la PR etait saisie sur
    `combined-tree-timeout` : 4 min 35 s chacune.
    """
    monkeypatch.setenv(mr.COMBINED_DISABLE_ENV, "1")
    script = _ecrire_combined_factice(tmp_path, DUREE_ETAPE_S)
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", DELAI_ETAPE_S)

    prs = (OUVERTURE_LECTURE,) + VICTIMES
    scripte = ScriptedRunner(
        prs=prs,
        views={pr: default_view(pr=pr) for pr in prs},
    )
    runner = RunnerCombineReel(
        scripte, script, prs_vues_timeout=(OUVERTURE_LECTURE,),
    )

    rc, lines = _passe(tmp_path, runner, extra=PASS_ARGS)

    assert rc == 0, rc
    # Le mode degrade EST arme : une lecture de PR a expire.
    assert runner.vues_timeout == [OUVERTURE_LECTURE], runner.vues_timeout
    sortie = capsys.readouterr().out
    assert "MODE DEGRADE" in sortie, (
        "le mode degrade n'a pas ete arme : le temoin ne prouve rien"
    )
    for pr in VICTIMES:
        ligne = [l for l in lines if l["pr"] == pr]
        assert ligne, "la PR #%d n'a pas ete evaluee" % pr
        motif = ligne[0].get("reason") or ""
        assert not motif.startswith("combined-tree-timeout"), (
            "PR #%d saisie sur le delai de l'etape : %s" % (pr, motif)
        )
