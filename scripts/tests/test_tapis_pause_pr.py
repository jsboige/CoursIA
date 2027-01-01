"""La PAUSE qui cite une PR : l'etat de la cible se mesure (#30613).

Une pause explicite (`[RELEASED] ... attend: #N`) tient jusqu'a la **levee** de
sa condition : l'issue ou la PR citee fermee. La regle (`coordination.tapis_attente`)
mesure deja l'etat de la cible -- mais les deux portes qui l'appellent
construisaient une lecture **sans PR** : toute cible paraissait fermee, et une
pause sur une PR ouverte etait donc toujours jugee levee. Le grain etait
resservi a chaque tirage (#30613).

Ce que ces tests prouvent :

- au **tirage**, la lecture porte le numero de la PR ouverte, et la pause
  tient ; si la PR a disparu de la lecture, la pause tombe ;
- un numero nu ne decide **ni MERGEE, ni COUVERTE, ni la cle de service** :
  il ne mesure que la pause ;
- cote **consommateur** (la porte du claim), l'etat des cibles se lit dans la
  lecture **fraiche** du tirage (un fichier local, jamais le reseau) ; sans
  elle, l'etat est INCONNU -- et l'inconnu n'est pas une levee.

Aucun test ne touche le reseau : les lectures sont fabriquees, le fil est
monkeypatche, le cache est local.
"""
import json
import sys
import time
from datetime import UTC, datetime, timedelta
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_lane_claim as clc
from coordination import gh_bulk, gh_cache_fichier, gh_prs_cache, tapis_lot, tapis_rapide
from coordination import tapis_qualification as tq

pytestmark = pytest.mark.usefixtures("forbid_shell_escape", "artefact_simule")

LANE = "myia-po-2024:CoursIA"
AUTRE = "myia-po-2025:CoursIA"
NOW = datetime(2026, 12, 5, 9, 0, tzinfo=UTC)
PR = 30600


@pytest.fixture(autouse=True)
def _cache_isole(tmp_path, monkeypatch):
    """L'etat local du poste est neutralise : le cache du tirage.

    Il vit sous `%LOCALAPPDATA%` (`gh_bulk.dossier_cache_defaut`) : sans cette
    isolation, le test dependrait de ce que le poste a deja tire.
    """
    monkeypatch.setenv("LOCALAPPDATA", str(tmp_path))
    return tmp_path


def _comment(texte: str, jours: int = 1) -> dict:
    """Un commentaire de fil, dans la forme des lecteurs (created_at)."""
    quand = (NOW - timedelta(days=jours)).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {"created_at": quand, "author": "jsboige", "body": texte}


def _issue(n: int, commentaires: list[dict] | None = None) -> dict:
    """Une issue de la lecture, dans la forme des lecteurs."""
    return {"number": n, "title": f"Grain {n}", "body": "",
            "created_at": "2026-11-01T00:00:00Z", "labels": [],
            "comments": list(commentaires or []),
            "comments_total": len(commentaires or [])}


def _pause(lane: str = LANE, condition: str = "#30600") -> str:
    """Le corps d'une remise de main qui porte une condition."""
    return f"[RELEASED] lane {lane} -- en attente de la suite\nattend: {condition}"


def _ecrire_cache(tmp_path, issues=(), prs=()) -> None:
    """Le cache du tirage, dans sa forme reelle (`lecture-45j.json`)."""
    lecture = gh_bulk.Lecture(issues=list(issues), prs=list(prs))
    gh_cache_fichier.ecrire(
        tmp_path / "CoursIA" / "tapis_rapide" / "lecture-45j.json", lecture)


def _payload(commentaires=(), numero: int = 7) -> dict:
    """Un payload `gh issue view --json` minimal (forme du consommateur)."""
    quand = (NOW - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {"number": numero, "title": f"Grain {numero}", "body": "",
            "createdAt": "2026-11-01T00:00:00Z", "labels": [],
            "comments": [{"body": b, "createdAt": quand,
                          "author": {"login": "jsboige"}} for b in commentaires]}


# --- le tirage -----------------------------------------------------------

def test_au_tirage_la_pause_sur_une_pr_ouverte_tient():
    """La PR citee est ouverte : la pause tient, et le motif la nomme."""
    issue = _issue(7, [_comment(_pause())])
    lec = tapis_lot.lec([issue], NOW, 0, prs=[{"number": PR}])
    etats = tapis_rapide.etats(lec, LANE, NOW, 45)
    assert etats[0].ecart == "PAUSE"
    assert "attend #30600" in etats[0].motif


def test_au_tirage_la_pause_tombe_si_la_pr_est_fermee():
    """La PR citee n'est plus ouverte : la condition est levee, le grain
    redevient servable (il etait resservi a chaque tirage, #30613)."""
    issue = _issue(7, [_comment(_pause())])
    lec = tapis_lot.lec([issue], NOW, 0)
    etats = tapis_rapide.etats(lec, LANE, NOW, 45)
    assert etats[0].ecart is None


def test_une_pr_entiere_n_entre_dans_la_lecture_que_par_son_numero():
    """Le numero nu ne cite aucun grain : il ne retire rien de la file.

    La revue du 19/11 (#27242) a interdit de remettre des PRs entieres dans
    la lecture de requalification : elles decideraient MERGEE et COUVERTE.
    La reduction au numero se fait DANS `tapis_lot.lec` : meme une PR qui
    cite le grain n'y pose ni citation ni cle de service.
    """
    issue = _issue(7, [_comment(_pause())])
    pr = {"number": PR, "title": "Couvre le grain", "body": "Closes #7"}
    lec = tapis_lot.lec([issue], NOW, 0, prs=[pr])
    assert lec.prs == [{"number": PR}]
    etats = tapis_rapide.etats(lec, LANE, NOW, 45)
    assert etats[0].cle_service == ""
    assert etats[0].ecart != "COUVERTE"
    assert etats[0].ecart != "MERGEE"


def test_la_requalification_refuse_le_grain_en_pause(monkeypatch):
    """De bout en bout : la requalification ecarte le grain, et l'ecart
    affiche vaut PAUSE (jamais un refus muet)."""
    def faux_qualifier(run, depot, numeros=None):
        return {n: _issue(n, [_comment(_pause())]) for n in (numeros or [])}

    monkeypatch.setattr(tq.tapis_lot.gh_selection, "qualifier", faux_qualifier)
    servis, ecartees, *_ = tq.qualifier([7], LANE, NOW, 45,
                                        [{"number": PR, "title": "PR", "body": ""}],
                                        lambda *a: "[]", preuve=None)
    assert [e.numero for e in servis] == []
    assert ecartees[7]["code"] == "PAUSE"


# --- la porte consommateur -----------------------------------------------

def test_la_porte_consommateur_voit_la_pause_d_une_pr_ouverte(tmp_path):
    """La lecture fraiche dit que la PR est ouverte : la pause tient."""
    _ecrire_cache(tmp_path, prs=[{"number": PR, "title": "PR", "body": ""}])
    code_motif = clc._qualification_grain(_payload(commentaires=[_pause()]),
                                           LANE, NOW)
    assert code_motif is not None
    code, motif = code_motif
    assert code == "PAUSE"
    assert "attend #30600" in motif


def test_la_porte_consommateur_leve_la_pause_d_une_pr_fermee(tmp_path):
    """La lecture fraiche ne contient plus la PR : la condition est levee."""
    _ecrire_cache(tmp_path, prs=[{"number": 30700, "title": "PR", "body": ""}])
    assert clc._qualification_grain(_payload(commentaires=[_pause()]),
                                    LANE, NOW) is None


def test_sans_lecture_fraiche_la_pause_tient_et_le_motif_le_dit(tmp_path):
    """Aucun cache : l'etat de la cible est INCONNU.

    L'inconnu n'est pas une levee (fail-CLOSED) : la pause tient, et le motif
    dit comment la lever (un marqueur posterieur, ou le tirage suivant).
    """
    assert not (tmp_path / "CoursIA" / "tapis_rapide" / "lecture-45j.json").exists()
    code_motif = clc._qualification_grain(_payload(commentaires=[_pause()]),
                                           LANE, NOW)
    assert code_motif is not None
    code, motif = code_motif
    assert code == "PAUSE"
    assert "inconnu" in motif


def test_la_pause_numerotee_d_une_autre_lane_ne_retient_pas(tmp_path):
    """`attend: #N` retient la SEULE lane qui l'a posee (#29540) : pour une
    autre lane, le grain reste servable."""
    _ecrire_cache(tmp_path, prs=[{"number": PR, "title": "PR", "body": ""}])
    assert clc._qualification_grain(
        _payload(commentaires=[_pause(lane=AUTRE)]), LANE, NOW) is None


def test_la_pause_flotte_tient_pour_tout_le_monde(tmp_path):
    """`attend: flotte #N` retablit le gel general : la porte la respecte,
    quelle que soit la lane."""
    _ecrire_cache(tmp_path, prs=[{"number": PR, "title": "PR", "body": ""}])
    code_motif = clc._qualification_grain(
        _payload(commentaires=[_pause(lane=AUTRE, condition="flotte #30600")]),
        LANE, NOW)
    assert code_motif is not None
    assert code_motif[0] == "PAUSE"


# --- la lecture seule du cache du tirage ---------------------------------

_DOSSIER = Path("CoursIA") / "tapis_rapide"


def test_ouverts_du_cache_lit_les_numeros_d_une_lecture_fraiche(tmp_path):
    """Issues ET PRs de la lecture fraiche : c'est l'etat exact des cibles."""
    _ecrire_cache(tmp_path, issues=[{"number": 5}], prs=[{"number": PR}])
    assert gh_prs_cache.ouverts_du_cache(dossier_cache=tmp_path / _DOSSIER) == {5, PR}


def test_ouverts_du_cache_est_inconnu_sans_lecture_fraiche(tmp_path):
    """Absent, perime ou de forme inattendue : l'etat est INCONNU (`None`),
    jamais un ensemble vide -- un vide se lirait « tout est ferme »."""
    dossier = tmp_path / _DOSSIER
    assert gh_prs_cache.ouverts_du_cache(dossier_cache=dossier) is None  # absent
    _ecrire_cache(tmp_path, prs=[{"number": PR}])
    tape = dossier / "lecture-45j.json"
    brut = json.loads(tape.read_text(encoding="utf-8"))
    brut["_epoch"] = time.time() - 400  # plus vieux que les 300 s
    tape.write_text(json.dumps(brut), encoding="utf-8")
    assert gh_prs_cache.ouverts_du_cache(dossier_cache=dossier) is None  # perime
    tape.write_text(json.dumps({"issues": {}, "prs": [], "_epoch": time.time()}),
                    encoding="utf-8")
    assert gh_prs_cache.ouverts_du_cache(dossier_cache=dossier) is None  # forme
