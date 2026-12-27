"""#29256 -- le repli du tapis est ANNONCE, borne a 12 h, et il ne consomme
pas le tirage unique de la session.

Le defaut mesure (29/11, 02:19Z) : la voie legere servait un cache de
**37,6 h** en SILENCE -- ni la cause de l'echec reseau, ni l'age du cache, ni
sa date de lecture ne paraissaient ; la liste servie listait des PRs fusionnees
comme ouvertes, et le fichier d'erreur standard du tirage etait vide.

Ces tests prouvent les quatre mesures du coordinateur :

1. un repli de **11 h** est servi, et il ANNONCE sa cause, son age et son
   ``lu_a`` sur stderr ;
2. un repli de **13 h** est REFUSE : rien n'est servi, et le rapport dit
   « re-tirez » ;
3. la voie legere ecrit, apres une lecture complete, le cache qu'elle lit ;
4. un tirage rendu en repli ne consume pas le tirage unique de la session.

Une cinquieme mesure s'y ajoute (I6 amendé, #28114, arbitrage ai-01 du
02/12) : le repli est **hors du budget reseau** de la commande -- il sert
apres l'echeance reseau depassee, sa seule borne etant l'AGE du cache.

Deux temoins de plus pinnent les DEUX defauts de composition mesures le
29/11 (#29288) : une lecture VIDE ne doit pas detruire un cache utilisable,
et un grain NON QUALIFIE (non decide) reste un candidat que le repli sert.

Aucun test ne touche le reseau : le `run` de la commande est un faux, et la
garde de fraicheur est forcee (`MAIN_FRESHNESS_FORCE`) ET mesuree sur un
depot sain factice (`main_freshness.run_defaut` remplace par un runner
git qui repond sans lancer de processus) -- sinon son verdict dependait du
runner CI, qui n'a ni reseau ni credentials (#32331).

Ce fichier porte aussi le plafond de lignes du module qu'il livre
(`tapis_service_secours.py`) : le module est NEUF, il n'entre donc pas dans
la liste des plafonds du `test_tapis_rapide.py` (celle des modules deja
livres) -- son plafond vit avec son temoin.
"""
import json
import subprocess
import sys
import time
from datetime import UTC, datetime, timedelta
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from coordination import gh_bulk, main_freshness, tapis_acceptance  # noqa: E402
from coordination import tapis_leger, tapis_leger_fenetre as fenetre  # noqa: E402
from coordination import tapis_rapide, tapis_service_secours  # noqa: E402
from test_tapis_cap_borne import _cache_repli, _run  # noqa: E402

LANE = "myia-ai-01:CoursIA-2"
NOW = datetime(2026, 11, 29, 2, 19, tzinfo=UTC)
JOURS = 45
#: Le plafond du module livre ici (lignes) : le module NEUF entre avec sa
#: premiere livraison, et son plafond est verifie par son propre temoin.
PLAFOND_SECOURS = 168


def _panne_502():
    """Le faux `run` d'une panne transitoire : le bucket REST est epuise.

    Le motif est celui du 29/11 (502 sur la lecture des metadonnees) : la
    cause doit ressortir telle quelle dans l'avertissement du repli.
    """
    def run(argv, timeout):
        raise subprocess.CalledProcessError(1, argv[0],
                                            stderr="HTTP 502: Bad Gateway")
    return run


def _vieillir(monkeypatch, tmp_path, heures: float) -> str:
    """Ecrit un cache de secours, puis le vieilli de `heures` heures.

    Le `lu_a` du cache est celui de la lecture ecrite : il doit ressortir
    dans l'avertissement, avec l'age du cache.
    """
    _cache_repli(tmp_path, monkeypatch, [9201, 9202, 9203], jours=JOURS)
    chemin = tmp_path / f"lecture-{JOURS}j.json"
    brut = json.loads(chemin.read_text(encoding="utf-8"))
    brut["_epoch"] = time.time() - heures * 3600
    chemin.write_text(json.dumps(brut), encoding="utf-8")
    return str(brut.get("lu_a") or "")


def _runner_git_sain(argv, timeout):
    """Un runner git factice : repond sans lancer aucun processus.

    La garde de fraicheur (`main_freshness.garder`) interroge le depot par
    `run_defaut` : en CI, le `git fetch origin main` echoue (ni reseau ni
    credentials dans le checkout), la mesure est IMPOSSIBLE, la garde
    refuse, et le tapis rend **4** -- avant meme d'atteindre la voie de
    repli que ces tests mesurent (#32331 : le meme fichier echouait en CI
    alors qu'il passait en local).

    Ce runner rend un depot **sain** : fetch reussi, ecart nul, aucun
    organe divergent. La garde garde alors sa logique reelle (forcee par
    `MAIN_FRESHNESS_FORCE`), sans dependre du runner de la machine.
    """
    cmd = " ".join(argv)
    if "rev-list" in cmd:
        return 0, "0", ""
    if "rev-parse" in cmd:
        return 0, "main", ""
    return 0, "", ""


@pytest.fixture(autouse=True)
def _etat_neutre(monkeypatch):
    """Aucun etat de lane : ni ancre, ni visitation, ni ecriture."""
    from coordination import tapis_ancre, tapis_etat
    monkeypatch.setattr(tapis_ancre, "lire", lambda lane: tapis_etat.vide())
    monkeypatch.setattr(tapis_ancre, "proposer", lambda *a, **k: {})
    monkeypatch.setattr(tapis_ancre, "ecrire", lambda lane, etat: etat)
    monkeypatch.setenv("MAIN_FRESHNESS_FORCE", "1")
    # La garde est forcee, mais sa MESURE ne doit dependre d'aucun runner
    # reel : un depot sain factice, cout nul (#32331).
    monkeypatch.setattr(main_freshness, "run_defaut", _runner_git_sain)


# --- 1. le repli de 11 h est servi, et il ANNONCE -----------------------------

def test_le_repli_de_11_h_est_servi_avec_son_avertissement(monkeypatch, tmp_path,
                                                             capsys):
    """Sous la borne, le repli est servi -- et il dit ce qu'il sert.

    C'etait le trou : la cause de l'echec reseau, l'age du cache et sa date de
    lecture ne paraissaient nulle part (stderr vide au 29/11).
    """
    lu_a = _vieillir(monkeypatch, tmp_path, 11.0)
    code = tapis_rapide.main(["--lane", LANE, "--grains", "3", "--json"],
                              run=_panne_502())
    capture = capsys.readouterr()
    assert code == 0, "un repli de 11 h doit rester servi"
    rapport = json.loads(capture.out)
    assert rapport["voie"] == "repli"
    assert rapport["grains"], "le repli doit rendre une file"
    # L'avertissement porte la CAUSE, l'AGE et le `lu_a`.
    assert "502/504 ou timeout" in capture.err, capture.err
    assert "cache_age=11.0 h" in capture.err, capture.err
    assert lu_a in capture.err, capture.err
    assert rapport["repli"]["cache_age_h"] == pytest.approx(11.0, abs=0.2)
    assert rapport["repli"]["lu_a"] == lu_a


# --- 2. le repli de 13 h est REFUSE -------------------------------------------

def test_le_repli_de_13_h_est_refuse(monkeypatch, tmp_path, capsys):
    """Au-dela de 12 h, RIEN n'est servi : le rapport dit « re-tirez ».

    Servir un instantane de 13 h quand la voie lourde refuse des 12 h, c'est
    la deux phrases qui se contredisent -- et c'est ce qui a produit la liste
    de 37,6 h.
    """
    _vieillir(monkeypatch, tmp_path, 13.0)
    code = tapis_rapide.main(["--lane", LANE, "--grains", "3", "--json"],
                              run=_panne_502())
    capture = capsys.readouterr()
    assert code == 3, "un repli perime doit rendre la main par l'echec"
    assert "re-tirez" in capture.err, capture.err
    assert "cache_age=13.0 h" in capture.err, capture.err
    assert '"grains"' not in capture.out or not json.loads(capture.out).get("grains"), \
        "rien ne doit etre servi"


# --- 2 bis. le repli est HORS du budget reseau de la commande -----------------

def test_le_repli_est_servi_apres_l_echeance_reseau_depassee(monkeypatch,
                                                              tmp_path):
    """Le repli sert meme quand l'echeance RESEAU est depassee.

    L'echeance de commande borne les lectures RESEAU ; le repli n'en fait
    aucune. L'appliquer au repli le rendait inutile precisement quand il
    sert -- et c'est la panne du reseau qui le declenche, donc le cas le
    plus courant (reseau lent ou epuise).

    Temoin : l'echeance est DEPASSEE (maintenant - 1 s), le reseau ne repond
    pas, le cache est frais : le repli est SERVI.
    """
    _vieillir(monkeypatch, tmp_path, 0.5)
    rapport, code = tapis_leger.tirage(
        LANE, 3, NOW, JOURS, "graine", Path("."), run=_panne_502(),
        echeance=time.monotonic() - 1.0)
    assert code == 0, "un repli dont l'echeance reseau est depassee reste servi"
    assert rapport["voie"] == "repli"
    assert rapport["grains"], "le repli doit rendre une file"


def test_le_repli_annonce_seulement_le_service_quil_a_rendu(monkeypatch, tmp_path,
                                                              capsys):
    """L'annonce « servi » ne peut pas PRECEDER le service.

    Le defaut mesure (02/12, 15:14Z) : stderr disait « repli chronologique
    servi : cause=… ; cache_age=0.1 h » et la commande rendait 3 avec « budget
    de commande epuise » -- rien n'avait ete servi. L'annonce precedait le
    service, et elle n'etait jamais retiree.

    Ici le service REFUSE (le repli leve) : l'annonce doit porter « REFUSE »,
    jamais « servi ».
    """
    from coordination import tapis_repli
    _vieillir(monkeypatch, tmp_path, 0.1)

    def refuse(*args, **kwargs):
        raise gh_bulk.LectureIncomplete("selection", "repli",
                                        "budget de commande epuise")

    monkeypatch.setattr(tapis_repli, "replir", refuse)
    with pytest.raises(gh_bulk.LectureIncomplete):
        tapis_service_secours.repli_borne(LANE, 3, NOW, JOURS, "graine",
                                          Path("."), "panne reseau")
    capture = capsys.readouterr()
    assert "repli chronologique servi" not in capture.err, capture.err
    assert "repli chronologique REFUSE" in capture.err, capture.err
    assert "rien n'est servi" in capture.err, capture.err
    # L'annonce garde ses diagnostics : la cause, l'age du cache, son `lu_a`.
    assert "cache_age=0.1 h" in capture.err, capture.err
    assert "panne reseau" in capture.err, capture.err


def test_la_borne_de_12_h_est_la_meme_dans_les_deux_voies():
    """La borne est PARTAGEE : la voie lourde et la voie legere.

    Deux phrases du meme contrat ne doivent pas dire deux bornes.
    """
    from coordination import tapis_repli, tapis_service
    assert tapis_service.SECOURS_MAX_S == 12 * 3600
    assert tapis_repli.TTL_S == tapis_service.SECOURS_MAX_S
    assert tapis_service_secours.SECOURS_MAX_S == tapis_service.SECOURS_MAX_S


# --- 3. la voie legere ecrit le cache qu'elle lit -----------------------------

def test_la_voie_legere_ecrit_le_cache_quelle_lit(monkeypatch, tmp_path):
    """Apres une lecture complete, la voie legere ecrit le cache qu'elle lit.

    Sans elle, elle ne peut que servir un instantane de plus en plus vieux :
    elle lit un cache qu'aucune de ses lectures ne rafraichit (la mesure du
    29/11 : 37,6 h).
    """
    monkeypatch.setattr(gh_bulk, "dossier_cache_defaut", lambda: tmp_path)
    pool = [{"number": 9301, "title": "Grain 9301",
             "created_at": "2026-11-20T00:00:00Z",
             "updated_at": "2026-11-20T00:00:00Z", "labels": []}]
    tapis_leger.classer(LANE, NOW, JOURS, "graine", Path("."), _run(pool),
                        budget_s=5.0)
    chemin = tmp_path / f"lecture-{JOURS}j.json"
    assert chemin.is_file(), "la voie legere doit ecrire le cache qu'elle lit"
    brut = json.loads(chemin.read_text(encoding="utf-8"))
    assert brut["forme"] == "metadonnees", "le cache porte sa forme"
    assert brut["lu_a"], "le cache porte la date de sa lecture"
    assert brut["_epoch"] > time.time() - 600, "le cache ecrit est frais"
    assert [i["number"] for i in brut["issues"]] == [9301]


def test_le_cache_de_la_voie_legere_est_refuse_par_la_voie_lourde(monkeypatch,
                                                                   tmp_path):
    """Un cache de forme « metadonnees » ne sert pas la lecture complete.

    La voie lourde veut les corps et les commentaires : si elle acceptait ce
    cache, elle mesurerait un fil « complet » sur des issues sans corps --
    une mesure fausse, silencieuse.
    """
    from coordination import gh_cache_fichier
    monkeypatch.setattr(gh_bulk, "dossier_cache_defaut", lambda: tmp_path)
    pool = [{"number": 9302, "title": "Grain 9302",
             "created_at": "2026-11-20T00:00:00Z",
             "updated_at": "2026-11-20T00:00:00Z", "labels": []}]
    tapis_leger.classer(LANE, NOW, JOURS, "graine", Path("."), _run(pool),
                        budget_s=5.0)
    # La voie lourde part sur le reseau : le faux `run` tombe en panne, et
    # l'exception le prouve. Si le cache de forme « metadonnees » avait ete
    # servi, aucune exception ne serait levee.
    with pytest.raises(gh_bulk.LectureIncomplete):
        gh_bulk.lire_tout(Path("."), cache_s=300, run=_panne_502(), jours=JOURS)


# --- 4. le repli ne consomme pas le tirage unique de la session ---------------

def test_un_tirage_en_repli_ne_consomme_pas_le_tirage_de_la_session(monkeypatch,
                                                                    tmp_path):
    """Un tirage rendu en repli n'est PAS journalise comme un tirage servi.

    Il est degrade : son etat est celui du cache, pas celui du fil. Le
    compter comme un tirage du service effectif consommerait le tirage
    unique de la session pour une liste perimee.
    """
    _vieillir(monkeypatch, tmp_path, 11.0)
    rapport, _ = tapis_service_secours.repli_borne(
        LANE, 3, NOW, JOURS, "graine", Path("."), "panne reseau")
    assert rapport["repli"]["tirage_session"] is False
    out = tapis_acceptance.journaliser_service(rapport, LANE)
    assert out["enregistres"] == 0, "un tirage en repli ne se journalise pas"
    assert "repli" in out["motif"]


def test_un_tirage_normal_se_journalise_toujours():
    """Le refus ne mord que le repli : un tirage normal se journalise."""
    rapport = {"voie": "leger", "grains": [{"numero": 9401, "famille": "f",
                                            "rang": 1, "conteneur": False,
                                            "consolidation": False}]}
    out = tapis_acceptance.journaliser_service(rapport, LANE)
    assert out["enregistres"] == 1, out


# --- 5. les deux defauts de composition (#29288) -----------------------------

def test_une_lecture_vide_n_ecrase_pas_un_cache_utilisable(monkeypatch, tmp_path):
    """F1 : le cache n'est ecrit que sur une lecture NON VIDE.

    Une lecture vide -- pool vide, ou lecture coupee qui n'a rien rendu --
    ecrivait un cache VIDE et detruisait le repli chronologique : celui-ci
    n'avait plus rien a servir (« cache local vide »), et le tirage de
    secours disparaissait au moment precis ou il etait appele.

    On ne remplace jamais un cache UTILISABLE par un cache vide.
    """
    monkeypatch.setattr(gh_bulk, "dossier_cache_defaut", lambda: tmp_path)
    pool = [{"number": 9303, "title": "Grain 9303",
             "created_at": "2026-11-20T00:00:00Z",
             "updated_at": "2026-11-20T00:00:00Z", "labels": []}]
    tapis_leger.classer(LANE, NOW, JOURS, "graine", Path("."), _run(pool),
                        budget_s=5.0)
    chemin = tmp_path / f"lecture-{JOURS}j.json"
    avant = json.loads(chemin.read_text(encoding="utf-8"))
    assert [i["number"] for i in avant["issues"]] == [9303], \
        "le cache ecrit par la voie legere est utilisable"

    # La lecture suivante ne rend RIEN : le pool est vide.
    tapis_leger.classer(LANE, NOW, JOURS, "graine", Path("."), _run([]),
                        budget_s=5.0)
    apres = json.loads(chemin.read_text(encoding="utf-8"))
    assert [i["number"] for i in apres["issues"]] == [9303], \
        "une lecture vide ne doit pas detruire un cache utilisable"


def test_le_repli_sert_le_grain_non_qualifie_mais_pas_le_grain_refuse(monkeypatch):
    """F2 : un grain NON QUALIFIE reste un CANDIDAT ; un grain REFUSE sort du pool.

    Les deux etats etaient filtres ensemble : des que la qualification ne
    confirmait rien -- le mur atteint avant tout verdict -- la file du repli
    etait vidait, et le tirage de secours ne rendait plus la main (#29288).

    Le refus explicite (code + motif, ex. « hors flotte ») reste exclu ; un
    grain non qualifie n'a pas ete DECIDE : c'est precisement ce que le
    repli sert.
    """
    monkeypatch.setattr(fenetre, "passer_et_replir",
                        lambda *a, **k: ([], [], False, None))
    monkeypatch.setattr(fenetre, "qualifier",
                        lambda *a, **k: ([], {"candidats": 2, "servis": 0,
                                              "ecartees": [{"numero": 9101,
                                                            "code": "HORSFLOTTE",
                                                            "motif": "hors flotte"}],
                                              "non_qualifies": [9102]}, None))

    def repli(*args, **kwargs):
        return ({"voie": "repli",
                 "grains": [{"numero": 9101}, {"numero": 9102}]}, 0)

    monkeypatch.setattr(fenetre.tapis_service_secours, "repli_borne", repli)
    classe = {"grains": [], "conteneurs": [], "prs": []}
    rapport, code = fenetre.servir(classe, [], {}, {}, LANE, 8, NOW, JOURS,
                                   "graine", Path("."), None, {}, 0, 30,
                                   echeance=100)
    assert code == 0
    servis = [g["numero"] for g in rapport["grains"]]
    assert 9102 in servis, \
        "un grain non qualifie reste un candidat : le repli doit le servir"
    assert 9101 not in servis, \
        "un grain REFUSE est hors du pool : il ne doit pas etre servi"
    assert rapport["qualification"]["repli_filtres"] == 1
    assert rapport["qualification"]["non_qualifies"] == [9102], \
        "le grain non qualifie reste DECLARE dans le rapport"


# --- la garde de fraicheur ne depend d'aucun runner reel ---------------------

def test_la_garde_de_fraicheur_est_mesuree_sur_un_depot_sain_factice():
    """La garde est MESUREE, et sa mesure ne depend d'aucun runner reel.

    C'est leInvariant de #32331 : le verdict de la garde decide du code de
    sortie du tapis (4 = refus), donc un test qui la laisse mesurer sur le
    depot du runner depend de la machine -- en CI, le `git fetch` echoue,
    la garde refuse, et le tapis rend 4 au lieu du repli mesure ici.

    On verifie donc les deux moities : la mesure est REELLE (la garde ne
    renvoie pas son court-circuit « pytest », mais un ecart mesure) et elle
    est factice (le runner git est le faux du module, pas celui du systeme).
    """
    v = main_freshness.garder(".", allow_stale=False)
    assert "passe" not in v, "la garde doit etre mesuree, pas court-circuitee"
    assert v["branche"] == "main", v
    assert v["ecart"] == 0, v
    assert v["ok"] and not v["refuse"], v
    assert main_freshness.run_defaut is _runner_git_sain, \
        "le runner git du module doit rester factice"


# --- le plafond du module livre ici ------------------------------------------

def test_plafond_de_lignes_du_module_de_secours():
    """Le module NEUF entre avec sa premiere livraison : son plafond aussi.

    Le module des organes est verifie comme les autres (une fonction, 60
    lignes) -- le depassement se paie en extraction, jamais en relevant le
    plafond.
    """
    import ast
    chemin = (Path(__file__).resolve().parents[1] / "coordination"
              / "tapis_service_secours.py")
    texte = chemin.read_text(encoding="utf-8")
    assert len(texte.splitlines()) <= PLAFOND_SECOURS, \
        f"{len(texte.splitlines())} lignes > {PLAFOND_SECOURS}"
    for noeud in ast.walk(ast.parse(texte)):
        if isinstance(noeud, ast.FunctionDef | ast.AsyncFunctionDef):
            assert noeud.end_lineno - noeud.lineno + 1 <= 60, noeud.name


def test_le_module_de_secours_est_un_organe_du_tirage():
    """Un module du tirage entre dans `main_freshness.ORGANES` avec sa
    premiere livraison -- sans quoi la garde de fraicheur ne le verrait pas.
    """
    assert "scripts/coordination/tapis_service_secours.py" in main_freshness.ORGANES
