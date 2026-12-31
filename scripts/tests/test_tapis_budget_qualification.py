"""Le BUDGET de la qualification est le sien (arbitrage du 30/12, #35798).

Trois temoins, tous **fails-before / passes-after** :

1. l'echeance de la commande, deja passee, ne coupe plus la qualification --
   elle a sa propre enveloppe, posee a son propre debut ;
2. le refus faute de temps s'affiche « NON MESURE » : il dit ce qui s'est
   passe, au lieu de se lire comme « issue indisponible » ;
3. un grain refuse pour manque de temps reste **candidat** : le repli
   chronologique le repropose, au lieu de le retirer du pool.

Les constantes sont lues par leur NOM PUBLIC (`MUR_QUALIFICATION_S` pour
l'enveloppe, la chaine `"NON_MESURE"` pour le code) : le fichier tourne sur
la regle d'avant sans lever une erreur d'attribut -- il y echoue par une
**affirmation**, comme un temoin doit echouer.
"""
from datetime import datetime, timezone
from pathlib import Path
import sys
import time
from types import SimpleNamespace

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from coordination import gh_bulk, tapis_rapide  # noqa: E402
from coordination import tapis_fil_complet  # noqa: E402
from coordination import tapis_leger_fenetre as fenetre  # noqa: E402
from coordination import tapis_qualification as tq  # noqa: E402

MAINTENANT = datetime(2026, 12, 30, 7, 0, tzinfo=timezone.utc)

#: Le code du refus faute de temps (arbitrage du 30/12).
NON_MESURE = "NON_MESURE"


def _classe(nums):
    return {"grains": [SimpleNamespace(numero=n) for n in nums], "conteneurs": [],
            "prs": [], "metas": [], "etats": [], "occupation": None}


def test_le_refus_faute_de_temps_porte_le_code_non_mesure(monkeypatch):
    """Le refus faute de temps dit que rien n'a ete mesure.

    Ce contrat est isole ici plutot que dans le grand module de la voie
    legere ; le code NON_MESURE reste un refus de lecture, pas une decision.
    """
    def faux_fil(repo, number):
        raise AssertionError("le fil ne doit pas etre lu apres l'echeance")

    monkeypatch.setattr(tq.tapis_fenetre.gh_snapshot, "fetch_issue_comments", faux_fil)
    lec = gh_bulk.Lecture(issues=[{
        "number": 7, "title": "Grain 7", "body": "", "created_at": "2026-11-01T00:00:00Z",
        "updated_at": "2026-11-01T00:00:00Z", "labels": [], "comments_total": 40,
        "comments": []}], prs=[], citations={}, lu_a="2026-11-18T08:00:00Z")
    etats = tapis_rapide.etats(lec, "lane", MAINTENANT)
    confirmes, rejetes, _echecs, _appels = tq.tapis_fil_complet.confirmer(
        etats, lec, "lane", MAINTENANT, 45, echeance=0.0, horloge=lambda: 10.0)
    assert not confirmes
    assert rejetes[0]["code"] == NON_MESURE
    assert "non mesure" in rejetes[0]["motif"]
    assert NON_MESURE in tq.tapis_fil_complet.CODES_REFUS


def test_l_echeance_deja_passee_ne_coupe_plus_la_qualification(monkeypatch):
    """TEMOIN 1 : la qualification a une enveloppe PROPRE.

    Sur la regle d'avant, la fenetre passait l'echeance de la COMMANDE a la
    qualification : des que la selection avait consomme sa part, la
    qualification etait COUPEE et chaque grain non lu etait refuse pour
    `ECHEANCE` -- lu comme « issue indisponible » alors que rien n'avait ete
    mesure. L'echeance de la qualification part maintenant de SON debut.
    """
    vue: dict = {}

    def faux_qualification(candidats, lane, maintenant, jours, prs, run,
                           echeance=None, debut=None, **kw):
        vue["echeance"] = echeance
        vue["debut"] = debut
        return [], {}, [], False, 0, {"secondes": 0.0,
                                     "premier_servable_s": None}

    monkeypatch.setattr(fenetre.tq, "qualifier", faux_qualification)
    monkeypatch.setattr(fenetre, "passer_et_replir",
                        lambda file, *a, **k: (file, [], False, None))
    monkeypatch.setattr(fenetre, "rapport", lambda *a, **k: {})
    monkeypatch.setattr(fenetre.tapis_service_secours, "repli_borne",
                        lambda *a, **k: ({"grains": []}, 0))

    # L'echeance de la commande est DEJA PASSEE : elle ne doit plus couper
    # l'etage de qualification.
    fenetre.servir(_classe([1]), [SimpleNamespace(numero=1)], {}, {}, "lane", 8,
                   MAINTENANT, 45, "g", Path("."), None, {"selection_s": 0},
                   0, 30, echeance=time.monotonic() - 1.0)

    assert vue["echeance"] is not None
    assert vue["echeance"] > time.monotonic(), \
        "la qualification doit avoir une echeance VIVANTE (enveloppe propre)"
    assert vue["echeance"] == pytest.approx(
        vue["debut"] + fenetre.MUR_QUALIFICATION_S - fenetre.RESERVE_REPLI_S)


def test_le_refus_faute_de_temps_est_affiche_comme_non_mesure(monkeypatch):
    """TEMOIN 2 : le refus faute de temps porte son propre code, et il dit
    « non mesure » -- il ne se lit plus comme une issue indisponible."""
    vue: dict = {}

    def faux_qualification(candidats, lane, maintenant, jours, prs, run,
                           echeance=None, debut=None, **kw):
        vue["candidats"] = list(candidats)
        return [], {7: {"numero": 7, "code": NON_MESURE,
                         "motif": "non mesure : l'echeance de la qualification "
                                  "est depassee -- le fil de ce grain n'a pas "
                                  "ete lu ; le grain reste candidat"}}, [], False, 0, {}

    monkeypatch.setattr(fenetre.tq, "qualifier", faux_qualification)
    _file, qualif, erreur = fenetre.qualifier(
        [SimpleNamespace(numero=7)], "lane", MAINTENANT, 45, [], None)
    assert erreur is None
    assert [e["numero"] for e in qualif.get("ecartees") or []] == [], \
        "un refus NON MESURE n'est pas un refus DECIDE"
    assert [e["numero"] for e in qualif.get("non_mesures") or []] == [7]
    lignes = fenetre.texte_qualification(
        {"organe": "o", "quand": "q", "ecarts": "e", **qualif})
    assert any("NON MESURE" in ligne for ligne in lignes), lignes
    assert any("#7" in ligne for ligne in lignes), lignes
    assert NON_MESURE in tapis_fil_complet.CODES_REFUS, \
        "le refus faute de temps est un refus de LECTURE (non terminal)"


def test_un_grain_non_mesure_reste_candidat_dans_le_repli(monkeypatch):
    """TEMOIN 3 : le grain refuse pour manque de temps n'est pas retire du
    pool ; le repli chronologique le repropose. Un refus DECIDE (fil
    illisible) reste, lui, hors du pool."""
    def faux_qualification(candidats, lane, maintenant, jours, prs, run,
                           echeance=None, debut=None, **kw):
        return [], {2: {"numero": 2, "code": NON_MESURE,
                        "motif": "non mesure : le fil de ce grain n'a pas ete lu"},
                    3: {"numero": 3, "code": "FIL_ILLISIBLE",
                        "motif": "fil complet illisible : la decision n'a pas "
                                 "pu etre prise"}}, [], False, 0, {}

    monkeypatch.setattr(fenetre.tq, "qualifier", faux_qualification)
    monkeypatch.setattr(fenetre, "passer_et_replir",
                        lambda file, *a, **k: (file, [], False, None))

    def repli(*args, **kwargs):
        return {"grains": [{"numero": 1}, {"numero": 2}, {"numero": 3}]}, 0

    monkeypatch.setattr(fenetre.tapis_service_secours, "repli_borne", repli)
    r, code = fenetre.servir(_classe([1, 2, 3]),
                             [SimpleNamespace(numero=n) for n in (1, 2, 3)],
                             {}, {}, "lane", 8, MAINTENANT, 45, "g", Path("."),
                             None, {"selection_s": 0}, 0, 30,
                             echeance=time.monotonic() + 30)
    servis = {g["numero"] for g in r["grains"]}
    assert 2 in servis, \
        "un grain NON MESURE reste candidat (il revient au tour suivant)"
    assert 3 not in servis, "un refus DECIDE reste hors du pool"
    assert r["qualification"]["repli_filtres"] == 1


def test_l_enveloppe_de_la_qualification_est_declenchee_une_seule_fois():
    """L'enveloppe de la qualification a une source unique : la borne
    (`tapis_borne`), pas une copie locale dans la fenetre."""
    from coordination import tapis_borne
    assert getattr(tapis_borne, "BUDGET_QUALIFICATION_S", None) == \
        fenetre.MUR_QUALIFICATION_S, \
        "la fenetre ne doit pas porter une copie de l'enveloppe"
