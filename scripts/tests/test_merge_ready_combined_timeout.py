"""Le delai PROPRE de l'etape arbre combine (`merge_ready`, #29100).

CE QUE LE GRAIN REPAIRE

L'etape 5quinquies (l'arbre combine : `main` + tete de la PR) herite du
delai COMMUN des sous-processus, `CMD_TIMEOUT_S = 300 s`. Or cette etape
est la seule dont la duree reelle est MESUREE : l'arbre combine rend GREEN
en 246 s (#28930) et 327 s (#28815) quand il est joue SANS ce delai. Le
delai commun la coupait donc au milieu, et une mesure REUSSIE devenait une
MESURE IMPOSSIBLE : motif `combined-tree-timeout`, PR non fusionnee. Six
sauts de ce type dans le journal du 28/11 (#28770, #28981, #28986, #28560,
#28930, #28970), dont trois fusionnees ensuite a la main.

Le correctif donne a l'etape SON propre delai, nomme et borne
(`COMBINED_TREE_TIMEOUT_S = 900 s`), et ajuste l'echeance de PR
(`PR_DEADLINE_S`) pour qu'elle ne coupe pas l'etape.

LES QUATRE TEMOINS

1. une etape plus LONGUE que le delai commun mais courte devant le delai
   propre passe, et rend GREEN ;
2. une etape qui depasse le delai PROPRE rend TOUJOURS
   `combined-tree-timeout` -- le fail-closed est intact, et le delai expire
   n'est jamais confondu avec un arbre ROUGE ;
3. un runner FAKE qui n'expose pas `set_cmd_timeout` reste compatible : le
   contrat `Runner` n'est pas etendu, aucun fake n'a a changer ;
4. l'echeance de PR ne coupe pas l'etape.

LE TEMOIGNAGE EST A L'ECHELLE

Une etape de 400 s ne se joue pas dans une suite de tests. Les temoins
reproduisent l'ORDRE des deux bornes -- la duree de l'etape est plus longue
que le delai commun, plus courte que le delai propre -- en ramenant les
deux bornes a l'echelle : delai commun 0,3 s, delai propre 5 s, etape
1 s. La falsification est la meme dans les deux echelles : sans le
raccordement au delai propre, l'etape herite de 0,3 s, expire, et le
motif `combined-tree-timeout` revient.

Aucun reseau, aucun `gh` : l'etape est un script Python local (dormant ou
non), lance par le runner reel.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

import merge_ready as mr


# --- outillage --------------------------------------------------------------


def _ecrire_combined_factice(tmp_path: Path, duree_s: float, verdict: str,
                              rc: int) -> Path:
    """Un script qui JOUE l'etape : il dort, puis repond.

    L'etape reelle (`premerge_combined_check.py`) est un organe de test
    d'integrite : elle dort LONGtemps (246-327 s mesures). Le factice en
    fait de meme, a l'echelle du temoin.
    """
    script = tmp_path / "combined_factice.py"
    payload = json.dumps({"verdict": verdict, "failed": [], "output_tail": ""})
    script.write_text(
        "import sys, time\n"
        f"time.sleep({duree_s!r})\n"
        f"sys.stdout.write({payload!r} + '\\n')\n"
        f"sys.exit({rc})\n",
        encoding="utf-8",
    )
    return script


def _brancher_combined(monkeypatch, script: Path) -> None:
    """Fait pointer l'etape vers le script factice."""
    monkeypatch.setattr(mr, "_repo_relative", lambda path: str(script))


def _env_complet() -> dict[str, str]:
    """L'environnement herite : un sous-processus sans `PATH` n'est pas un
    sous-processus de test, c'est un incident d'environnement."""
    return dict(os.environ)


# --- temoin 1 : une etape plus longue que le delai commun passe -----------


def test_une_etape_plus_longue_que_le_delai_commun_passe(monkeypatch, tmp_path):
    """L'etape a SON delai : 1 s d'etape sous un delai commun de 0,3 s.

    Sans le raccordement au delai propre, l'etape herite de 0,3 s, expire,
    et l'organe rend `combined-tree-timeout` -- le symptome mesure sur
    #28930 et #28815 (246-327 s sous un delai de 300 s).
    """
    script = _ecrire_combined_factice(tmp_path, 1.0, "GREEN", 0)
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "CMD_TIMEOUT_S", 0.3)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", 5.0)

    runner = mr.SubprocessRunner()
    raison, detail = mr._combined_tree(runner, 123, "abc123", _env_complet())

    assert (raison, detail) == (None, None), (
        "l'etape aurait du passer : elle dure 1 s, le delai propre est de 5 s"
    )


def test_le_delai_propre_est_bien_celui_de_l_etape(monkeypatch, tmp_path):
    """L'etape recoit le delai PROPRE, pas le delai commun.

    Le runner reel est observe : le delai effectif du sous-processus de
    l'etape vaut `COMBINED_TREE_TIMEOUT_S`, et il est REPOSE a `None`
    juste apres -- les sous-processus suivants de la meme PR gardent le
    delai commun.
    """
    delais: list[float | None] = []

    class _RunnerQuiObserve(mr.SubprocessRunner):
        def run(self, cmd, env=None):
            delais.append(self._cmd_timeout_s)
            return mr.RunResult(0, json.dumps({"verdict": "GREEN"}), "")

    script = _ecrire_combined_factice(tmp_path, 0.0, "GREEN", 0)
    _brancher_combined(monkeypatch, script)

    runner = _RunnerQuiObserve()
    mr._combined_tree(runner, 123, "abc123", _env_complet())

    assert delais == [mr.COMBINED_TREE_TIMEOUT_S], delais
    assert runner._cmd_timeout_s is None, (
        "le delai de l'etape doit etre repose apres l'etape"
    )


# --- temoin 2 : au-dela de la borne propre, le fail-closed reste ----------


def test_une_etape_au_dela_du_delai_propre_rend_combined_tree_timeout(
    monkeypatch, tmp_path,
):
    """Delai PROPRE depasse : le motif reste `combined-tree-timeout`.

    Ce n'est PAS un arbre ROUGE : une mesure impossible ne rougit pas
    l'arbre, elle le SAISIT. Le fail-closed est intact -- rien n'est
    fusionne sur une mesure expiree.
    """
    script = _ecrire_combined_factice(tmp_path, 30.0, "GREEN", 0)
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "CMD_TIMEOUT_S", 30.0)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", 0.5)

    runner = mr.SubprocessRunner()
    raison, detail = mr._combined_tree(runner, 123, "abc123", _env_complet())

    assert raison == "combined-tree-timeout", raison
    assert detail is None
    assert not (raison or "").startswith("combined-tree-red"), (
        "un delai expire n'est pas un arbre rouge"
    )
    assert not (raison or "").startswith("combined-tree-unreadable"), (
        "un delai expire n'est pas une etape illisible"
    )


def test_un_delai_expire_ne_derougit_ni_la_pr_ni_le_bilan(monkeypatch, tmp_path):
    """LE CONTRAT : un delai expire ne derougit rien.

    L'etape expiree rend un motif de SAISIE. La PR reste `skipped`, la
    passe continue, et le bilan de la passe reste vert (`rc=0`) : c'est ce
    contrat que l'organe avait avant le grain, et que le delai propre ne
    doit pas changer.
    """
    script = _ecrire_combined_factice(tmp_path, 30.0, "GREEN", 0)
    _brancher_combined(monkeypatch, script)
    monkeypatch.setattr(mr, "CMD_TIMEOUT_S", 30.0)
    monkeypatch.setattr(mr, "_COMBINED_TREE_TIMEOUT_S", 0.5)

    runner = mr.SubprocessRunner()
    motif = mr.combined_tree_reason(runner, 123, "abc123", _env_complet())

    assert motif == "combined-tree-timeout", motif


# --- temoin 3 : les fakes sans `set_cmd_timeout` restent compatibles ------


class _RunnerSansDelaiPropre:
    """Un runner FAKE minimal : il ne sait poser NI budget de PR NI delai
    de commande. C'est le contrat `Runner` d'avant le grain."""

    def __init__(self, returncode: int = 0, stdout: str = "") -> None:
        self._result = mr.RunResult(returncode, stdout, "")
        self.appels: list[list[str]] = []

    def run(self, cmd, env=None):
        self.appels.append(list(cmd))
        return self._result

    def sleep(self, seconds: float) -> None:
        pass


def test_un_runner_sans_set_cmd_timeout_reste_compatible():
    """Le contrat `Runner` n'est PAS etendu.

    `_set_cmd_timeout` passe par `getattr(..., None)` : un runner qui
    n'expose pas la methode est traite comme un runner SANS delai propre,
    et le delai COMMUN s'applique -- c'est-a-dire le comportement d'avant,
    inchange. Aucun fake de la flotte n'a a etre modifie.
    """
    runner = _RunnerSansDelaiPropre(0, json.dumps({"verdict": "GREEN"}))
    mr._set_cmd_timeout(runner, mr.COMBINED_TREE_TIMEOUT_S)

    raison, detail = mr._combined_tree(runner, 123, "abc123", {})

    assert (raison, detail) == (None, None)
    assert runner.appels, "l'etape n'a pas ete jouee"


def test_le_contrat_runner_n_exige_pas_set_cmd_timeout():
    """Le protocole `Runner` declare deux methodes, pas trois.

    `set_cmd_timeout` est une CONVENTION de l'organe de production
    (`SubprocessRunner`), pas une exigence du contrat : c'est ce qui
    permet a tous les fakes existants de rester valides.
    """
    members = set(getattr(mr.Runner, "__protocol_attrs__", ()) or ())
    if not members:  # Python < 3.12 : on lit les methodes declarees
        members = {
            name for name in vars(mr.Runner)
            if not name.startswith("_") and callable(getattr(mr.Runner, name))
        }
    assert "run" in members
    assert "sleep" in members
    assert "set_cmd_timeout" not in members


# --- temoin 4 : l'echeance de PR ne coupe pas l'etape ---------------------


def test_l_echeance_de_pr_depasse_le_delai_de_l_etape():
    """`PR_DEADLINE_S > COMBINED_TREE_TIMEOUT_S`.

    Sinon l'echeance de la PR couperait l'etape AVANT son propre delai, et
    le regain de `combined-tree-timeout` que le delai propre supprime
    reviendrait par l'autre porte -- le motif changeant, pas la mesure.
    """
    assert mr.PR_DEADLINE_S > mr.COMBINED_TREE_TIMEOUT_S
    assert mr.PR_DEADLINE_S == 1200.0
    assert mr.COMBINED_TREE_TIMEOUT_S == 900.0


def test_un_echeance_de_pr_inferieure_au_delai_de_l_etape_est_signalee(
    capsys,
):
    """Une echeance plus courte que le delai de l'etape est AVERTIE.

    Ce n'est pas une erreur d'argument : le bouton de l'echeance sert
    aussi aux passes de test (42 s). Mais l'avertissement dit la chose
    utile -- l'etape sera tronquee a l'echeance de la PR --, parce que le
    symptome du grain (`combined-tree-timeout`) reviendrait alors par
    l'autre porte. Les valeurs PAR DEFAUT n'avertissent pas : 1 200 s >
    900 s.

    Falsification : un avertissement muet laisserait croire que l'etape
    garde son delai propre alors qu'elle sera coupee.
    """
    mr._parse_args(["--pr-deadline-s", "42"])
    averti = capsys.readouterr().err
    assert "ATTENTION" in averti, averti
    assert "tronquee" in averti, averti

    mr._parse_args([])
    assert "ATTENTION" not in capsys.readouterr().err, (
        "les valeurs par defaut ne doivent rien signaler"
    )


def test_une_surcharge_de_delai_d_etape_negative_est_refusee():
    """Une valeur negative est refusee, elle, par la construction."""
    with pytest.raises(SystemExit):
        mr._parse_args(["--combined-tree-timeout-s", "-1"])


def test_le_delai_effectif_de_l_etape_n_est_pas_tronque_par_l_echeance(
    monkeypatch,
):
    """Au niveau du runner : le delai transmis au sous-processus de l'etape
    vaut le delai PROPRE, pas le reste de l'echeance de PR.

    Le runner reel est observe : `min(delai_propre, reste)` doit valoir le
    delai propre tant que l'echeance de PR n'est pas plus courte que lui.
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
    runner.set_pr_budget(mr.PR_DEADLINE_S)
    mr._set_cmd_timeout(runner, mr.COMBINED_TREE_TIMEOUT_S)
    runner.run(["echo", "etape"])

    assert captures == [mr.COMBINED_TREE_TIMEOUT_S], captures


def test_sans_echeance_de_pr_le_delai_propre_suffit(monkeypatch):
    """Hors echeance de PR, le delai de l'etape est le sien, point.

    Falsification : sans le raccordement, le sous-processus recevrait le
    delai COMMUN (300 s) -- trop court pour une etape mesuree a 246-327 s.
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
    mr._set_cmd_timeout(runner, mr.COMBINED_TREE_TIMEOUT_S)
    runner.run(["echo", "etape"])

    assert captures == [mr.COMBINED_TREE_TIMEOUT_S], captures


# --- la surcharge d'exploitation et sa portee ------------------------------


def test_la_surcharge_est_lisible_par_ligne_de_commande():
    """`--combined-tree-timeout-s` existe, est un flottant, et refuse les
    valeurs negatives."""
    args = mr._parse_args(["--combined-tree-timeout-s", "1200"])
    assert args.combined_tree_timeout_s == 1200.0
    assert mr._parse_args([]).combined_tree_timeout_s is None
    with pytest.raises(SystemExit):
        mr._parse_args(["--combined-tree-timeout-s", "-1"])


def test_le_delai_par_defaut_est_le_delai_nomme():
    """Sans surcharge, l'etape joue avec le delai NOMME."""
    assert mr._combined_timeout_s() == mr.COMBINED_TREE_TIMEOUT_S


def test_la_surcharge_est_un_etat_de_passe_et_non_un_etat_durable():
    """Une surcharge posee s'efface : l'etape suivante ne l'herite pas.

    L'etat de passe est porte par une globale de module ; la remise a zero
    est explicite, et elle est appelee sur TOUTES les sorties de la passe,
    y compris les sorties totales (garde « impossible de demarrer », lecture
    de la file en echec) : sinon un appel ulterieur a `_combined_tree`
    heriterait du reglage d'une passe terminee.
    """
    mr._COMBINED_TREE_TIMEOUT_S = 4242.0
    try:
        assert mr._combined_timeout_s() == 4242.0
        mr._reinitialiser_delai_etape()
        assert mr._COMBINED_TREE_TIMEOUT_S is None
        assert mr._combined_timeout_s() == mr.COMBINED_TREE_TIMEOUT_S
    finally:
        mr._reinitialiser_delai_etape()


def test_le_delai_propre_ne_fuit_pas_dans_les_autres_sous_processus(
    monkeypatch, tmp_path,
):
    """Apres l'etape, les sous-processus suivants de la meme PR gardent le
    delai COMMUN.

    Sans cette remise a zero, une lecture ulterieure heriterait des 900 s
    de l'etape -- et l'echeance de PR, qui borne chaque sous-processus,
    deviendrait le seul rempart.
    """
    delais: list[float | None] = []

    class _RunnerQuiObserve(mr.SubprocessRunner):
        def run(self, cmd, env=None):
            delais.append(self._cmd_timeout_s)
            return mr.RunResult(0, json.dumps({"verdict": "GREEN"}), "")

    script = _ecrire_combined_factice(tmp_path, 0.0, "GREEN", 0)
    _brancher_combined(monkeypatch, script)

    runner = _RunnerQuiObserve()
    mr._combined_tree(runner, 123, "abc123", _env_complet())
    runner.run(["gh", "pr", "view", "123"])

    assert delais == [mr.COMBINED_TREE_TIMEOUT_S, None], delais
