"""Tests hors ligne de ``check_branch_reuse`` (#31955).

Aucun appel réseau, aucun sous-processus : les deux entrées (tête distante,
PRs de la branche) sont des fixtures ou des ``monkeypatch``, et
l'ancestralité est un prédicat injecté.
"""
import json
import urllib.error

import pytest

import check_branch_reuse as cbr

SHA_FRANKEN = "647617c29caedf7c77d5a67c140a5257a5813fbc"
NOM_FRANKEN = "feature/30949-franken-qualification"
NOM_OUVERTE = "feature/26782-frontieres-comment-density"
SHA_OUVERTE = "12df4814eb5f5dad3c094b26e3f277a7318b7a04"

PR_FUSIONNEE = {
    "number": 31399,
    "state": "closed",
    "merged_at": "2026-12-10T05:53:03Z",
    "title": "Add(docs,#30949): qualification des six projets Franken (tranche 1)",
    "head": {"ref": NOM_FRANKEN, "sha": SHA_FRANKEN},
}
PR_FERMEE_SANS_FUSION = {
    "number": 31943,
    "state": "closed",
    "merged_at": None,
    "title": "feat(rust,#30949): qualification des six projets Franken",
    "head": {"ref": NOM_FRANKEN, "sha": SHA_FRANKEN},
}
PR_OUVERTE = {
    "number": 32660,
    "state": "open",
    "merged_at": None,
    "title": "Feature(#26782): densité de commentaires",
    "head": {"ref": NOM_OUVERTE, "sha": SHA_OUVERTE},
}


def _executer(monkeypatch, capsys, nom, tete, prs, ancetre):
    """Lance ``main`` avec les deux entrées et l'ancestralité simulées."""
    appels = {"prs": [], "ancetre": []}
    monkeypatch.setattr(
        cbr, "lire_tete_distante", lambda n, *a, **k: tete)

    def faux_prs(n, *a, **k):
        appels["prs"].append(n)
        if isinstance(prs, BaseException):
            raise prs
        return list(prs)

    monkeypatch.setattr(cbr, "lire_prs_branche", faux_prs)

    def faux_ancetre(sha, *a, **k):
        appels["ancetre"].append(sha)
        if isinstance(ancetre, BaseException):
            raise ancetre
        return ancetre

    monkeypatch.setattr(cbr, "est_ancetre", faux_ancetre)
    code = cbr.main([nom])
    sortie = capsys.readouterr()
    return code, sortie, appels


# --- les trois cas du contrat ------------------------------------------------

def test_nom_inexistant_silence_exit_0(monkeypatch, capsys,
                                       forbid_shell_escape):
    code, sortie, appels = _executer(
        monkeypatch, capsys, "feature/31955-nom-tout-neuf", None, [], False)
    assert code == 0
    assert sortie.out == ""
    assert sortie.err == ""
    assert appels["prs"] == []  # aucune lecture API pour un nom absent
    assert appels["ancetre"] == []


def test_branche_portee_par_une_pr_ouverte_laisse_passer(monkeypatch, capsys,
                                                        forbid_shell_escape):
    code, sortie, appels = _executer(
        monkeypatch, capsys, NOM_OUVERTE, SHA_OUVERTE, [PR_OUVERTE], False)
    assert code == 0
    assert sortie.out == ""
    assert sortie.err == ""
    assert appels["ancetre"] == []  # pas de PR fusionnée : rien à trancher


def test_pr_fusionnee_hors_main_refuse_en_citant_pr_et_tete(monkeypatch,
                                                              capsys,
                                                              forbid_shell_escape):
    code, sortie, appels = _executer(
        monkeypatch, capsys, NOM_FRANKEN, SHA_FRANKEN,
        [PR_FERMEE_SANS_FUSION, PR_FUSIONNEE], False)
    assert code == 2
    assert appels["ancetre"] == [SHA_FRANKEN]
    assert "REFUS" in sortie.out
    assert "PR fusionnée : #31399" in sortie.out
    assert "647617c29caed" in sortie.out
    assert "nom neuf" in sortie.out
    assert "PR ouverte" not in sortie.out
    assert sortie.err == ""


# --- cas voisins --------------------------------------------------------------

def test_pr_fusionnee_dont_la_tete_est_ancetre_laisse_passer(monkeypatch, capsys,
                                                             forbid_shell_escape):
    code, sortie, appels = _executer(
        monkeypatch, capsys, NOM_FRANKEN, SHA_FRANKEN, [PR_FUSIONNEE], True)
    assert code == 0
    assert sortie.out == ""
    assert appels["ancetre"] == [SHA_FRANKEN]


def test_pr_fermee_sans_fusion_ne_refuse_pas(monkeypatch, capsys):
    code, sortie, appels = _executer(
        monkeypatch, capsys, NOM_FRANKEN, SHA_FRANKEN,
        [PR_FERMEE_SANS_FUSION], False)
    assert code == 0
    assert sortie.out == ""
    assert appels["ancetre"] == []


def test_une_pr_ouverte_n_efface_pas_le_risque_de_rejeu(monkeypatch, capsys):
    """Une branche déjà porteuse d'une PR fusionnée hors main rejouerait son
    diff même si une PR neuve l'a rouverte."""
    code, sortie, appels = _executer(
        monkeypatch, capsys, NOM_FRANKEN, SHA_FRANKEN,
        [PR_FUSIONNEE, dict(PR_OUVERTE, head={"ref": NOM_FRANKEN,
                                              "sha": SHA_FRANKEN})], False)
    assert code == 2
    assert "PR fusionnée : #31399" in sortie.out
    assert "#32660" in sortie.out


def test_lecture_incomplete_ne_rend_aucun_verdict(monkeypatch, capsys):
    code, sortie, _ = _executer(
        monkeypatch, capsys, NOM_FRANKEN, SHA_FRANKEN,
        cbr.LectureIncomplete("API 502"), False)
    assert code == 1
    assert sortie.out == ""
    assert "lecture incomplète" in sortie.err
    assert "aucun verdict" in sortie.err


def test_ancestralite_inconnue_ne_conclut_pas(monkeypatch, capsys):
    code, sortie, _ = _executer(
        monkeypatch, capsys, NOM_FRANKEN, SHA_FRANKEN, [PR_FUSIONNEE],
        cbr.LectureIncomplete("objet absent"))
    assert code == 1
    assert sortie.out == ""


def test_json_rend_le_verdict_de_refus(monkeypatch, capsys):
    monkeypatch.setattr(cbr, "lire_tete_distante",
                        lambda n, *a, **k: SHA_FRANKEN)
    monkeypatch.setattr(cbr, "lire_prs_branche",
                        lambda n, *a, **k: [PR_FERMEE_SANS_FUSION,
                                            PR_FUSIONNEE])
    monkeypatch.setattr(cbr, "est_ancetre", lambda sha, *a, **k: False)
    code = cbr.main([NOM_FRANKEN, "--json"])
    data = json.loads(capsys.readouterr().out)
    assert code == 2
    assert data["code"] == 2
    assert data["verdict"] == "refusee"
    assert data["refus"] is True
    assert data["tete"] == SHA_FRANKEN
    assert data["pr_fusionnee"]["numero"] == 31399
    assert data["parade"] == cbr.PARADE_DEFAUT


def test_json_rend_le_verdict_absent(monkeypatch, capsys):
    monkeypatch.setattr(cbr, "lire_tete_distante", lambda n, *a, **k: None)
    code = cbr.main(["feature/31955-nom-tout-neuf", "--json"])
    data = json.loads(capsys.readouterr().out)
    assert code == 0
    assert data["verdict"] == "absente"
    assert data["refus"] is False
    assert data["tete"] is None


def test_nom_prefixe_de_ref_refuse_en_usage(capsys):
    assert cbr.main(["refs/heads/feature/x"]) == 3
    assert cbr.main(["origin/feature/x"]) == 3
    assert cbr.main([""]) == 3
    assert "erreur" in capsys.readouterr().err


# --- lecture de la tête distante ---------------------------------------------

def test_lire_tete_distante_compare_la_ref_exactement():
    def faux_run(argv, timeout):
        assert "ls-remote" in argv and argv[-1] == "foo"
        return ("1111111111111111111111111111111111111111\trefs/heads/autre/foo\n"
                "2222222222222222222222222222222222222222\trefs/heads/foo\n")

    assert cbr.lire_tete_distante("foo", run=faux_run) == (
        "2222222222222222222222222222222222222222")


def test_lire_tete_distante_rend_none_si_absente():
    assert cbr.lire_tete_distante("foo", run=lambda argv, timeout: "") is None
    assert cbr.lire_tete_distante(
        "foo", run=lambda argv, timeout: "111\trefs/heads/autre/foo\n") is None


# --- lecture des PRs par l'API REST ------------------------------------------

class _Reponse:
    def __init__(self, corps: bytes):
        self._corps = corps

    def read(self) -> bytes:
        return self._corps

    def __enter__(self):
        return self

    def __exit__(self, *args):
        return False


def test_lire_prs_branche_appelle_l_api_rest_avec_le_jeton(monkeypatch):
    vues = []

    def faux_urlopen(requete, timeout=None):
        vues.append(requete)
        return _Reponse(json.dumps([PR_OUVERTE]).encode("utf-8"))

    monkeypatch.setattr(cbr.urllib.request, "urlopen", faux_urlopen)
    prs = cbr.lire_prs_branche(NOM_OUVERTE, jeton="jeton-de-test")
    assert [p["number"] for p in prs] == [32660]
    requete = vues[0]
    assert "state=all" in requete.full_url
    assert f"head=jsboige:{NOM_OUVERTE}" in requete.full_url
    assert requete.get_header("Authorization") == "Bearer jeton-de-test"


def test_lire_prs_branche_sans_jeton_est_incomplete(monkeypatch):
    monkeypatch.delenv("GITHUB_TOKEN", raising=False)

    def interdit(*args, **kwargs):
        raise AssertionError("aucun appel réseau sans jeton")

    monkeypatch.setattr(cbr.urllib.request, "urlopen", interdit)
    with pytest.raises(cbr.LectureIncomplete):
        cbr.lire_prs_branche(NOM_OUVERTE)


def test_lire_prs_branche_erreur_http_est_incomplete(monkeypatch):
    def faux_urlopen(requete, timeout=None):
        raise urllib.error.HTTPError(requete.full_url, 502, "Bad Gateway",
                                     {}, None)

    monkeypatch.setattr(cbr.urllib.request, "urlopen", faux_urlopen)
    with pytest.raises(cbr.LectureIncomplete):
        cbr.lire_prs_branche(NOM_OUVERTE, jeton="jeton-de-test")


def test_lire_prs_branche_filtre_une_ref_etrangere(monkeypatch):
    etrangere = dict(PR_OUVERTE, number=99999,
                     head={"ref": "feature/autre", "sha": "0" * 40})

    def faux_urlopen(requete, timeout=None):
        return _Reponse(json.dumps([PR_OUVERTE, etrangere]).encode("utf-8"))

    monkeypatch.setattr(cbr.urllib.request, "urlopen", faux_urlopen)
    prs = cbr.lire_prs_branche(NOM_OUVERTE, jeton="jeton-de-test")
    assert [p["number"] for p in prs] == [32660]


# --- ancestralité -------------------------------------------------------------

class _Proc:
    def __init__(self, rc: int, err: str = ""):
        self.returncode = rc
        self.stderr = err
        self.stdout = ""


def test_est_ancetre_traduit_les_codes(monkeypatch):
    monkeypatch.setattr(cbr, "_exec", lambda argv, timeout: _Proc(0))
    assert cbr.est_ancetre("aaa") is True
    monkeypatch.setattr(cbr, "_exec", lambda argv, timeout: _Proc(1))
    assert cbr.est_ancetre("aaa") is False
    monkeypatch.setattr(
        cbr, "_exec",
        lambda argv, timeout: _Proc(128, "fatal: Not a valid object name"))
    with pytest.raises(cbr.LectureIncomplete):
        cbr.est_ancetre("aaa")
