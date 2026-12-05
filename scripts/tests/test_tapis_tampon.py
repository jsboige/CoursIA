"""Tests de `coordination/tapis_tampon.py` : le tampon public (#29540, T2).

Chaque regle est testee avec son cas voisin qui ne s'applique pas. Le dernier
test est un **test de contrat** pour le mandat date du 30/11 : sans tampon,
l'ordre du tapis est exactement celui d'avant (#29509). Aucun test ne touche le
reseau : les fils et la lecture `gh` sont construits en memoire.
"""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_simple as ts
from coordination import tapis_tampon as tt

pytestmark = pytest.mark.usefixtures("forbid_shell_escape")

SIEGE = "myia-ai-01:CoursIA"
WORKER = "myia-po-2026:CoursIA"
MAINTENANT = "2026-12-05T00:00:00Z"


def com(minute: int, corps: str) -> dict:
    """Un commentaire poste le 2026-12-05, a la minute donnee."""
    return {"body": corps, "created_at": f"2026-12-05T06:{minute:02d}:00Z"}


def tampon(corps: str, lane: str = SIEGE, minute: int = 0) -> dict:
    return com(minute, f"[TAMPON] lane {lane} -- {corps}")


def dec(*commentaires: dict, ouverts: set[int] | None = None):
    return tt.decision(tt.evenements(1, list(commentaires)), ouverts=ouverts)


# --- la forme -----------------------------------------------------------------


def test_prochain_et_cadence_sont_lus():
    d, journal = dec(tampon("prochain: 2026-12-07 ; cadence: 7 ; motif: revue hebdomadaire"))
    assert d["prochain"] == "2026-12-07"
    assert d["cadence"] == 7
    assert d["motif"] == "revue hebdomadaire"
    assert d["source"] == "tampon" and d["lane"] == SIEGE
    assert [j["verdict"] for j in journal] == ["lu"]


def test_cadence_courte_est_lue_la_liste_blanche_est_la_seule_garde():
    """Le mainteneur a prevu `cadence: 1` pour les cas chauds (doc D.7) : la
    garde des 7 jours du write-path ne s'applique pas en lecture."""
    d, _ = dec(tampon("cadence: 1 ; motif: cas chaud"))
    assert d == {"source": "tampon", "lane": SIEGE,
                 "quand": "2026-12-05T06:00:00Z", "cadence": 1, "motif": "cas chaud"}


def test_cadence_zero_efface_et_ne_retient_pas():
    d, _ = dec(tampon("cadence: 0 ; motif: retour a la cadence par defaut"))
    assert d is None


def test_decoration_et_majuscules_sont_tolerees():
    d, _ = dec(com(0, f"## **[tampon] lane {SIEGE}** -- prochain: 2026-12-09"))
    assert d["prochain"] == "2026-12-09"


def test_un_marqueur_cite_dans_un_bloc_de_code_n_est_pas_un_tampon():
    d, journal = dec(com(0, "La forme est :\n```\n[TAMPON] lane myia-ai-01:CoursIA -- "
                           "prochain: 2027-01-01\n```\nVoila."))
    assert d is None and journal == []


def test_un_marqueur_au_milieu_d_une_phrase_n_est_pas_un_tampon():
    d, journal = dec(com(0, "J'ai pose [TAMPON] lane myia-ai-01:CoursIA -- prochain: 2027-01-01"))
    assert d is None and journal == []


# --- le dernier marqueur gagnant ----------------------------------------------


def test_le_dernier_marqueur_gagne():
    d, _ = dec(tampon("prochain: 2026-12-07", minute=0), tampon("prochain: 2026-12-10", minute=5))
    assert d["prochain"] == "2026-12-10"


def test_retire_efface_la_retenue():
    d, journal = dec(tampon("prochain: 2026-12-07", minute=0), tampon("retire", minute=5))
    assert d is None
    assert [j["verdict"] for j in journal] == ["retire"]


def test_retire_ne_l_emporte_pas_sur_un_champ_pose():
    """« motif: on retire la date » accompagne encore une date : le champ l'emporte."""
    d, _ = dec(tampon("prochain: 2026-12-07 ; motif: on retire l'ancienne date"))
    assert d["prochain"] == "2026-12-07"


def test_retire_puis_tampon_retient_de_nouveau():
    d, _ = dec(tampon("retire", minute=0), tampon("prochain: 2026-12-20", minute=5))
    assert d["prochain"] == "2026-12-20"


# --- la liste blanche ----------------------------------------------------------


def test_tampon_d_un_worker_est_ignore_et_signale():
    d, journal = dec(tampon("prochain: 2027-01-01", lane=WORKER))
    assert d is None
    assert len(journal) == 1 and journal[0]["verdict"] == "ignore"
    assert "non autorisee" in journal[0]["motif"]


def test_les_trois_sieges_sont_autorises():
    for siege in sorted(tt.LANES_AUTORISEES):
        d, journal = dec(tampon("prochain: 2026-12-08", lane=siege))
        assert d["prochain"] == "2026-12-08", siege
        assert [j["verdict"] for j in journal] == ["lu"], siege


def test_les_trois_sieges_sont_exactement_ceux_de_la_decision_du_30_11():
    assert tt.LANES_AUTORISEES == {
        "myia-ai-01:CoursIA", "myia-po-2025:CoursIA-2", "myia-po-2028:CoursIA-3"}


def test_un_tampon_sans_lane_est_ignore():
    d, journal = dec(com(0, "[TAMPON] -- prochain: 2027-01-01"))
    assert d is None and "illisible" in journal[0]["motif"]


def test_un_tampon_d_un_worker_ne_rattrape_pas_un_tampon_retire():
    """Un worker ne peut ni poser ni lever une retenue."""
    d, _ = dec(tampon("prochain: 2026-12-07", minute=0),
               tampon("retire", lane=WORKER, minute=5))
    assert d is None  # le dernier marqueur (ignore) fait foi : plus de decision


# --- la date et les champs -----------------------------------------------------


def test_une_date_qui_n_existe_pas_est_ignoree_et_signalee():
    d, journal = dec(tampon("prochain: 2026-13-45"))
    assert d is None
    assert journal[0]["verdict"] == "ignore" and "illisible" in journal[0]["motif"]


def test_une_date_sans_chiffres_n_est_pas_une_date():
    d, journal = dec(tampon("prochain: la semaine prochaine"))
    assert d is None and journal[0]["verdict"] == "ignore"


def test_un_marqueur_sans_champ_est_ignore_et_signale():
    d, journal = dec(tampon("motif: on verra"))
    assert d is None
    assert "aucun champ" in journal[0]["motif"]


# --- attend: ------------------------------------------------------------------


def test_attend_une_issue_ouverte_retient():
    d, journal = dec(tampon("attend: #28765 ; motif: arbitrage en cours"), ouverts={28765})
    assert d["prochain"] == tt.JAMAIS
    assert "encore ouverte" in journal[0]["motif"]


def test_attend_une_issue_fermee_est_levee():
    d, journal = dec(tampon("attend: #28765 ; motif: arbitrage en cours"), ouverts=set())
    assert d is None
    assert journal[0]["verdict"] == "lu" and "levee" in journal[0]["motif"]


def test_attend_sans_mesure_des_ouverts_retient_fail_closed():
    d, journal = dec(tampon("attend: #28765"))
    assert d["prochain"] == tt.JAMAIS
    assert "fail-closed" in journal[0]["motif"]


def test_attend_une_question_user_retient_sans_levier():
    d, journal = dec(tampon("attend: Q-142 ; motif: arbitrage du mainteneur"), ouverts=set())
    assert d["prochain"] == tt.JAMAIS
    assert "sans numero" in journal[0]["motif"]


def test_la_sentinelle_est_celle_du_tapis():
    """Le tampon produit l'echeance que `tapis_simple.echeance` sait lire."""
    assert tt.JAMAIS == ts.JAMAIS
    assert ts.echeance({"prochain": tt.JAMAIS}, None) == f"{tt.JAMAIS}T00:00:00Z"
    # un tampon `cadence:` seul remet l'issue a derniere PR + cadence (doc D.2),
    # et ne retient rien sans PR effective : la formule est celle du Projet.
    cadence_seule = dec(tampon("cadence: 7"))[0]
    assert ts.echeance(cadence_seule, "2026-11-30T00:00:00Z") == "2026-12-07T00:00:00Z"
    assert ts.echeance(cadence_seule, None) is None


# --- integration : le tirage honore le tampon ----------------------------------


def _issues() -> list[dict]:
    return [{"number": n, "title": f"Grain {n}", "labels_noms": [],
             "createdAt": f"2026-0{n}-01T00:00:00Z"} for n in (1, 2, 3, 4, 5)]


def test_ordonner_retient_l_issue_dont_le_tampon_est_a_venir():
    decisions, _ = tt.decisions({2: [tampon("prochain: 2027-01-01 ; motif: revue")]},
                                ouverts={1, 2, 3, 4, 5})
    grains, _, retenues = ts.ordonner(_issues(), {}, 5, decisions=decisions,
                                      maintenant=MAINTENANT)
    assert [g["numero"] for g in grains] == [1, 3, 4, 5]
    assert retenues == [2]


def test_ordonner_ne_retient_pas_un_tampon_echu():
    """Le tampon ne donne aucune priorite : echu, l'issue reprend sa place."""
    decisions, _ = tt.decisions({2: [tampon("prochain: 2026-01-02 ; motif: revanche")]},
                                ouverts={1, 2, 3, 4, 5})
    grains, _, retenues = ts.ordonner(_issues(), {}, 5, decisions=decisions,
                                      maintenant=MAINTENANT)
    assert [g["numero"] for g in grains] == [1, 2, 3, 4, 5] and retenues == []


def test_ordre_sans_tampon_identique_a_29509():
    """Test de contrat -- mandat du 30/11 : « Sans tampon, cet ordre est
    exactement celui de #29509 v3. » Un fil sans tampon, meme charge de claims,
    de livraisons et de prose, ne deplace rien."""
    fil = {1: [com(0, "[CLAIMED] lane myia-po-2023:CoursIA -- paths: a/**"),
               com(1, "[DELIVERED] lane myia-po-2023:CoursIA -- PR #30000 -- paths: a/**")],
           4: [com(0, "Le mot tampon revient dans la prose, sans marqueur."),
               com(1, "[RELEASED] lane myia-po-2024:CoursIA -- attend: #99")]}
    decisions, journal = tt.decisions(fil, ouverts={1, 2, 3, 4, 5})
    assert decisions == {} and journal == []
    sans = ts.ordonner(_issues(), {}, 5, decisions={}, maintenant=MAINTENANT)
    avec = ts.ordonner(_issues(), {}, 5, decisions=decisions, maintenant=MAINTENANT)
    assert sans == avec


# --- la lecture reseau et son cache --------------------------------------------

_MARQUEUR = tampon("prochain: 2027-01-01 ; motif: revue")


def _lire_faux(appels: list, *, numeros=(7,), pages=(_MARQUEUR,)):
    def lire(argv: list[str]) -> str:
        appels.append(argv)
        if "search/issues" in argv:
            return json.dumps({"total_count": len(numeros), "items": [
                {"number": n, "state": "open", "updatedAt": "2026-12-05T06:00:00Z"}
                for n in numeros]})
        return json.dumps([list(pages)])
    return lire


def test_decisions_gh_lit_un_fil_et_le_met_en_cache(tmp_path):
    appels: list = []
    issues = [{"number": 7, "updatedAt": "2026-12-05T06:00:00Z"}]
    d1, journal = tt.decisions_gh(issues, tmp_path / "tampons.json", lire=_lire_faux(appels))
    assert d1 == {7: {"source": "tampon", "lane": SIEGE, "quand": "2026-12-05T06:00:00Z",
                      "prochain": "2027-01-01", "motif": "revue"}}
    assert [j["verdict"] for j in journal] == ["lu"]
    assert len([a for a in appels if "search/issues" not in a]) == 1

    d2, journal2 = tt.decisions_gh(issues, tmp_path / "tampons.json", lire=_lire_faux(appels))
    assert d2 == d1 and journal2 == journal
    # second tirage : la recherche seule, le fil n'est pas relu
    assert len([a for a in appels if "search/issues" not in a]) == 1


def test_un_fil_qui_bouge_est_relu(tmp_path):
    appels: list = []
    cache = tmp_path / "tampons.json"
    tt.decisions_gh([{"number": 7, "updatedAt": "2026-12-05T06:00:00Z"}], cache,
                    lire=_lire_faux(appels))
    tt.decisions_gh([{"number": 7, "updatedAt": "2026-12-05T07:00:00Z"}], cache,
                    lire=_lire_faux(appels))
    assert len([a for a in appels if "search/issues" not in a]) == 2


def test_une_retenue_attend_est_recalculee_a_chaque_tirage(tmp_path):
    """La decision n'est PAS cachee : elle depend de l'etat d'une autre issue."""
    appels: list = []
    cache = tmp_path / "tampons.json"
    marque = tampon("attend: #99 ; motif: arbitrage")
    issues = [{"number": 7, "updatedAt": "2026-12-05T06:00:00Z"}]
    d1, _ = tt.decisions_gh(issues + [{"number": 99}], cache,
                            lire=_lire_faux(appels, pages=(marque,)))
    assert d1[7]["prochain"] == tt.JAMAIS
    d2, _ = tt.decisions_gh(issues, cache, lire=_lire_faux(appels, pages=(marque,)))
    assert d2 == {}
    assert len([a for a in appels if "search/issues" not in a]) == 1  # le fil, lui, est cache


def test_une_issue_fermee_n_est_pas_lue(tmp_path):
    appels: list = []

    def lire(argv: list[str]) -> str:
        appels.append(argv)
        return json.dumps({"total_count": 1, "items": [
            {"number": 8, "state": "closed", "updatedAt": "2026-12-05T06:00:00Z"}]})

    d, journal = tt.decisions_gh([{"number": 7, "updatedAt": "x"}], tmp_path / "t.json", lire=lire)
    assert d == {} and journal == []
    assert len(appels) == 1


def test_une_panne_de_recherche_est_signalee_et_ne_retient_rien(tmp_path):
    def lire(argv: list[str]) -> str:
        raise RuntimeError("rate limit")

    d, journal = tt.decisions_gh([{"number": 7}], tmp_path / "t.json", lire=lire)
    assert d == {}
    assert journal[0]["verdict"] == "panne" and "rate limit" in journal[0]["motif"]


def test_le_plafond_de_fils_est_signale(tmp_path):
    appels: list = []
    issues = [{"number": n, "updatedAt": "u"} for n in (7, 8, 9)]
    d, journal = tt.decisions_gh(issues, tmp_path / "t.json",
                                 lire=_lire_faux(appels, numeros=(7, 8, 9)), plafond=2)
    assert sorted(d) == [7, 8]
    assert any("plafond" in j["motif"] for j in journal)


def test_une_page_unique_sans_slurp_est_acceptee(tmp_path):
    def lire(argv: list[str]) -> str:
        if "search/issues" in argv:
            return json.dumps({"items": [{"number": 7, "state": "open", "updatedAt": "u"}]})
        return json.dumps([_MARQUEUR])  # la page elle-meme, pas une liste de pages

    d, _ = tt.decisions_gh([{"number": 7, "updatedAt": "u"}], tmp_path / "t.json", lire=lire)
    assert d[7]["prochain"] == "2027-01-01"


def test_toutes_les_pages_de_la_recherche_sont_lues(tmp_path):
    """Un tampon au-dela du centieme resultat ne doit pas echapper au tirage."""
    appels: list = []

    def lire(argv: list[str]) -> str:
        appels.append(argv)
        if "search/issues" in argv:
            assert "sort=updated" in argv and "--paginate" in argv
            return json.dumps([{"items": [{"number": 7, "state": "open", "updatedAt": "u"}]},
                               {"items": [{"number": 8, "state": "open", "updatedAt": "u"}]}])
        return json.dumps([[_MARQUEUR]])

    d, _ = tt.decisions_gh([{"number": 7, "updatedAt": "u"}, {"number": 8, "updatedAt": "u"}],
                           tmp_path / "t.json", lire=lire)
    assert sorted(d) == [7, 8]


# --- integration : la commande `tirer` elle-meme -------------------------------


def _main(monkeypatch, tmp_path, *, tampons: dict, journal: list[dict], projet, projet_dec):
    """`main()` sans reseau ni store machine : issues, pages de PR et tampons injectes.

    Le patch porte sur le module que `tapis_simple` tient VRAIMENT (`ts.tapis_tampon`),
    pas sur `tt` : le fichier est importable sous deux noms (`tapis_tampon` par chemin,
    `coordination.tapis_tampon` en paquet) et ce sont deux objets distincts -- patchers
    `tt` laissait la vrai lecture reseau partir.
    """
    monkeypatch.setattr(ts, "store_dir", lambda: tmp_path)
    monkeypatch.setattr(ts, "lister_issues", _issues)
    monkeypatch.setattr(ts, "projet_cible", lambda: projet)
    monkeypatch.setattr(ts, "lire_decisions_gh", lambda *a, **k: projet_dec)
    monkeypatch.setattr(ts, "lire_page_gh",
                        lambda *a, **k: ([], {"hasNextPage": False, "endCursor": None}))
    monkeypatch.setattr(ts, "lister_prs_ouvertes_gh", list)
    monkeypatch.setattr(ts.tapis_tampon, "decisions_gh", lambda *a, **k: (tampons, journal))


_LU = {"numero": 2, "quand": MAINTENANT, "lane": SIEGE, "verdict": "lu",
       "motif": "prochain/cadence applique"}


def test_tirer_fait_prevaloir_le_tampon_sur_la_decision_du_projet(monkeypatch, tmp_path, capsys):
    """Le Projet dit « echeance passee » (l'issue serait servie) ; le tampon dit
    « a venir » : c'est le tampon qui fait foi."""
    _main(monkeypatch, tmp_path,
          tampons={2: {"source": "tampon", "lane": SIEGE, "quand": MAINTENANT,
                       "prochain": "2027-01-01", "motif": "revue"}},
          journal=[_LU], projet=("jsboige", 73),
          projet_dec={2: {"source": "projet", "prochain": "2026-01-02"}})
    assert ts.main(["tirer", "--n", "5", "--json"]) == 0
    r = json.loads(capsys.readouterr().out)
    assert [g["numero"] for g in r["grains"]] == [1, 3, 4, 5]
    assert r["en_attente"] == 1 and r["couverture"]["retenues"] == 1
    assert r["tampons"] == {"lus": 1, "journal": [_LU]}
    assert "jsboige/73" in r["decisions"] and "1 tampon(s) [TAMPON], 0 ecarte(s)" in r["decisions"]


def test_tirer_rend_un_tampon_ecarte_sans_retenir(monkeypatch, tmp_path, capsys):
    """Un worker ne retient rien -- et son tampon refuse n'est pas silencieux : le
    tirage en texte porte la ligne du journal, l'issue garde sa place."""
    ecarte = {"numero": 2, "quand": MAINTENANT, "lane": WORKER, "verdict": "ignore",
              "motif": f"lane {WORKER} non autorisee : seuls les trois sieges posent un tampon"}
    _main(monkeypatch, tmp_path, tampons={}, journal=[ecarte], projet=None, projet_dec={})
    assert ts.main(["tirer", "--n", "5"]) == 0
    out = capsys.readouterr().out
    assert "aucun Project configure ; 0 tampon(s) [TAMPON], 1 ecarte(s)" in out
    assert f"Tampon #2 -- ignore (lane {WORKER}, {MAINTENANT}) : lane {WORKER} non autorisee" in out
    assert "  2. #2 attend depuis" in out


def test_tirer_sans_tampon_ne_rapporte_rien(monkeypatch, tmp_path, capsys):
    """Sans tampon ni ecart, ni la ligne d'etat ni le journal ne changent : c'est le
    tirage d'avant, mot pour mot sur la ligne d'etat."""
    _main(monkeypatch, tmp_path, tampons={}, journal=[], projet=None, projet_dec={})
    assert ts.main(["tirer", "--n", "5"]) == 0
    out = capsys.readouterr().out
    assert "decisions : aucun Project configure ; PR ouvertes : 0 lues." in out
    assert "Tampon #" not in out and "[TAMPON]" not in out


# --- la pose : la ligne et son aller-retour par le parseur ----------------------


def test_forme_tampon_est_celle_du_doc_et_se_relit():
    ligne = tt.forme_tampon(SIEGE, prochain="2026-12-19", cadence=14, motif="epic lent")
    assert ligne == f"[TAMPON] lane {SIEGE} -- prochain: 2026-12-19 ; cadence: 14 ; motif: epic lent"
    d, journal = dec(com(0, ligne))
    assert d["prochain"] == "2026-12-19" and d["cadence"] == 14 and d["motif"] == "epic lent"
    assert [j["verdict"] for j in journal] == ["lu"]


def test_les_trois_sieges_produisent_chacun_une_ligne_lue_comme_sienne():
    for siege in sorted(tt.LANES_AUTORISEES):
        ligne = tt.forme_tampon(siege, prochain="2026-12-19", motif="revue")
        d, journal = dec(com(0, ligne))
        assert d["lane"] == siege and [j["verdict"] for j in journal] == ["lu"], siege


def test_cadence_nulle_s_ecrit_absente():
    """Un champ absent du nouveau marqueur efface celui de l'ancien : `cadence: 0`
    du Project s'ecrit ici par l'absence."""
    ligne = tt.forme_tampon(SIEGE, prochain="2026-12-19", cadence=0, motif="sans periodicite")
    assert "cadence:" not in ligne
    d, _ = dec(tampon("prochain: 2026-12-07 ; cadence: 21", minute=0), com(5, ligne))
    assert d["prochain"] == "2026-12-19" and "cadence" not in d


def test_un_retrait_ne_porte_aucun_champ():
    ligne = tt.forme_tampon(SIEGE, retire=True)
    assert ligne == f"[TAMPON] lane {SIEGE} -- retire"
    d, journal = dec(com(0, ligne))
    assert d is None and [j["verdict"] for j in journal] == ["retire"]


def test_un_retrait_avec_motif_reste_un_retrait():
    ligne = tt.forme_tampon(SIEGE, retire=True, motif="retour en queue")
    assert ligne.endswith("-- retire ; motif: retour en queue")
    d, journal = dec(com(0, ligne))
    assert d is None and [j["verdict"] for j in journal] == ["retire"]


def test_la_sentinelle_jamais_se_relit_comme_l_echeance_du_tapis():
    ligne = tt.forme_tampon(SIEGE, prochain=tt.JAMAIS, motif="attend sa fermeture")
    d, _ = dec(com(0, ligne))
    assert d["prochain"] == tt.JAMAIS == ts.JAMAIS


def test_attend_une_issue_se_relit_et_se_leve_a_sa_fermeture():
    ligne = tt.forme_tampon(SIEGE, attend="28765", motif="arbitrage en cours")
    assert ligne == f"[TAMPON] lane {SIEGE} -- attend: #28765 ; motif: arbitrage en cours"
    d, journal = dec(com(0, ligne))
    assert d["prochain"] == tt.JAMAIS and "fail-closed" in journal[0]["motif"]
    d_levee, journal_levee = dec(com(0, ligne), ouverts=set())
    assert d_levee is None and "levee" in journal_levee[0]["motif"]


def test_attend_une_question_user_reste_sans_levier():
    ligne = tt.forme_tampon(SIEGE, attend="Q-142", motif="arbitrage du mainteneur")
    d, journal = dec(com(0, ligne), ouverts=set())
    assert d["prochain"] == tt.JAMAIS and "sans numero" in journal[0]["motif"]


# --- la pose : les refus, avant tout poste ---------------------------------------


@pytest.mark.parametrize("lane", [WORKER, "myia-po-2026:CoursIA-2", "", "  "])
def test_une_lane_hors_des_trois_sieges_ne_produit_aucune_ligne(lane):
    with pytest.raises(ValueError, match="aucune lane|non autorisee"):
        tt.forme_tampon(lane, prochain="2026-12-19", motif="epic lent")


def test_un_tampon_sans_motif_est_refuse():
    """La raison du decalage est ce que le marqueur existe pour garder."""
    with pytest.raises(ValueError, match="motif"):
        tt.forme_tampon(SIEGE, prochain="2026-12-19")


@pytest.mark.parametrize("motif", ["on attend: #12", "prochain: 2027-01-01", "cadence: 14",
                                   "revue ; suite"])
def test_un_motif_qui_porterait_un_champ_est_refuse(motif):
    with pytest.raises(ValueError, match="motif refuse"):
        tt.forme_tampon(SIEGE, prochain="2026-12-19", motif=motif)


def test_avec_attend_le_motif_ne_cite_pas_d_issue():
    """La lecture prend tous les `#N` qui suivent `attend:` : un numero du motif
    deviendrait une condition de la retenue."""
    with pytest.raises(ValueError, match="condition"):
        tt.forme_tampon(SIEGE, attend="#28765", motif="arbitrage de #12")


def test_un_motif_multiligne_est_ecrit_comme_la_lecture_le_rendra():
    ligne = tt.forme_tampon(SIEGE, prochain="2026-12-19", motif="epic\nlent. ")
    assert ligne.endswith("motif: epic lent")


@pytest.mark.parametrize("champ", [{"prochain": "2026-12-19"}, {"cadence": 14}, {"attend": "#12"}])
def test_un_retrait_avec_un_champ_est_refuse(champ):
    with pytest.raises(ValueError, match="retire"):
        tt.forme_tampon(SIEGE, retire=True, **champ)


def test_aucun_champ_est_refuse():
    with pytest.raises(ValueError, match="aucun champ"):
        tt.forme_tampon(SIEGE, motif="on verra")


@pytest.mark.parametrize("champ", [{"prochain": "2026-13-45"}, {"prochain": "la semaine prochaine"},
                                   {"cadence": -1}, {"attend": "#12 ou #13"}])
def test_une_valeur_illisible_est_refusee_avant_d_etre_postee(champ):
    with pytest.raises(ValueError, match="n'existe pas|negative|attend illisible"):
        tt.forme_tampon(SIEGE, motif="epic", **champ)


# --- la pose : `gh issue comment --body-file`, puis relecture -------------------


_LIGNE = "[TAMPON] lane myia-ai-01:CoursIA -- prochain: 2026-12-19 ; motif: epic lent"


def test_poser_tampon_poste_par_body_file_puis_relit_le_corps():
    appels: dict = {}

    def poster(argv: list[str]) -> str:
        appels["poster"] = argv
        appels["corps"] = Path(argv[-1]).read_text(encoding="utf-8")
        return "https://github.com/jsboige/CoursIA/issues/7#issuecomment-123\n"

    def relire(argv: list[str]) -> str:
        appels["relire"] = argv
        return _LIGNE + "\n"

    r = tt.poser_tampon(7, _LIGNE, poster=poster, relire=relire)
    assert r == {"numero": 7, "id": 123,
                 "url": "https://github.com/jsboige/CoursIA/issues/7#issuecomment-123"}
    assert appels["poster"] == ["issue", "comment", "7", "--repo", "jsboige/CoursIA",
                                "--body-file", appels["poster"][-1]]
    assert "-f" not in appels["poster"] and "body=" not in " ".join(appels["poster"])
    assert appels["corps"] == _LIGNE + "\n"
    assert appels["relire"] == ["api", "repos/jsboige/CoursIA/issues/comments/123",
                                "--jq", ".body"]
    assert not Path(appels["poster"][-1]).exists()  # le fichier temporaire est retire


def test_poser_tampon_refuse_un_corps_publie_different():
    with pytest.raises(RuntimeError, match="different"):
        tt.poser_tampon(7, _LIGNE, poster=lambda a: "https://x/issues/7#issuecomment-1",
                        relire=lambda a: "@/tmp/x.md")


def test_poser_tampon_signale_une_sortie_sans_identifiant():
    relus: list = []
    with pytest.raises(RuntimeError, match="introuvable"):
        tt.poser_tampon(7, _LIGNE, poster=lambda a: "", relire=lambda a: relus.append(a) or "")
    assert relus == []  # sans identifiant, aucun corps n'est relu : le fil tranche


# --- la pose : la commande `planifier --tampon` ----------------------------------


def _tampon_sans_reseau(monkeypatch, poses: list) -> None:
    """`poser_tampon` est remplacee dans le module que la commande tient vraiment."""
    def poser(numero: int, ligne: str) -> dict:
        poses.append((numero, ligne))
        return {"numero": numero, "id": 100 + numero, "url": "url"}

    monkeypatch.setattr(ts.tapis_tampon, "poser_tampon", poser)


def test_planifier_tampon_seche_par_defaut(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "8", "--tampon", "--lane", SIEGE, "--dans", "14",
                  "--motif", "epic lent"])
    sortie = capsys.readouterr()
    assert rc == 0 and poses == []
    date = ts.plus_jours(ts.maintenant_iso(), 14)[:10]
    ligne = f"[TAMPON] lane {SIEGE} -- prochain: {date} ; motif: epic lent"
    assert sortie.out == f"#7 : {ligne}\n#8 : {ligne}\n"
    assert "sechage : 2 marqueur(s) a poser" in sortie.err


def test_planifier_tampon_pose_une_ligne_par_issue(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "8", "--tampon", "--lane", SIEGE, "--le", "2026-12-19",
                  "--cadence", "14", "--motif", "epic lent", "--poser"])
    ligne = f"[TAMPON] lane {SIEGE} -- prochain: 2026-12-19 ; cadence: 14 ; motif: epic lent"
    assert rc == 0 and poses == [(7, ligne), (8, ligne)]
    assert "tampon pose (commentaire 107)" in capsys.readouterr().out


def test_planifier_tampon_refuse_une_lane_worker_et_ne_poste_rien(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", WORKER, "--dans", "14",
                  "--motif", "epic lent", "--poser"])
    assert rc == 2 and poses == []
    assert "non autorisee" in capsys.readouterr().err


def test_planifier_tampon_sans_lane_est_refuse(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--dans", "14", "--motif", "epic lent", "--poser"])
    assert rc == 2 and poses == [] and "aucune lane" in capsys.readouterr().err


def test_planifier_tampon_sans_motif_est_refuse(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", SIEGE, "--dans", "14", "--poser"])
    assert rc == 2 and poses == [] and "motif" in capsys.readouterr().err


def test_planifier_tampon_garde_les_sept_jours_du_chemin_d_ecriture(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    argv = ["planifier", "7", "--tampon", "--lane", SIEGE, "--dans", "2", "--motif", "cas chaud"]
    assert ts.main([*argv, "--poser"]) == 2 and poses == []
    assert "moins de 7 j" in capsys.readouterr().err
    assert ts.main([*argv, "--consolidation", "--poser"]) == 0 and len(poses) == 1


def test_planifier_tampon_queue_est_un_retrait(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", SIEGE, "--queue"])
    assert rc == 0
    assert f"#7 : [TAMPON] lane {SIEGE} -- retire" in capsys.readouterr().out


def test_planifier_tampon_queue_avec_une_cadence_est_refuse(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", SIEGE, "--queue", "--cadence", "7",
                  "--poser"])
    assert rc == 2 and poses == [] and "retire" in capsys.readouterr().err


def test_planifier_tampon_jamais_est_la_sentinelle(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", SIEGE, "--jamais", "--motif", "fini"])
    assert rc == 0 and f"prochain: {ts.JAMAIS}" in capsys.readouterr().out


def test_planifier_tampon_refuse_restants(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", SIEGE, "--dans", "14",
                  "--motif", "epic", "--restants", "3", "--poser"])
    assert rc == 2 and poses == [] and "Project" in capsys.readouterr().err


def test_planifier_tampon_attend_une_issue(monkeypatch, capsys):
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", SIEGE, "--attend", "#28765",
                  "--motif", "arbitrage en cours", "--poser"])
    assert rc == 0
    assert poses == [(7, f"[TAMPON] lane {SIEGE} -- attend: #28765 ; motif: arbitrage en cours")]


def test_une_pose_qui_echoue_est_dite_et_arrete(monkeypatch, capsys):
    def poser(numero: int, ligne: str) -> dict:
        raise RuntimeError("corps publie different")

    monkeypatch.setattr(ts.tapis_tampon, "poser_tampon", poser)
    rc = ts.main(["planifier", "7", "--tampon", "--lane", SIEGE, "--dans", "14",
                  "--motif", "epic lent", "--poser"])
    assert rc == 1 and "NON pose" in capsys.readouterr().err


def test_les_options_du_tampon_sans_tampon_sont_refusees(monkeypatch, capsys):
    """Un `--motif` employe sur la voie du Project serait perdu sans un mot."""
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    for argv in (["--dans", "14", "--lane", SIEGE], ["--dans", "14", "--motif", "x"],
                 ["--dans", "14", "--poser"], ["--attend", "#1"]):
        assert ts.main(["planifier", "7", *argv]) == 2, argv
    assert "s'emploie avec --tampon" in capsys.readouterr().err and poses == []


def test_la_voie_du_projet_est_inchangee(monkeypatch, capsys):
    """Sans `--tampon`, ni les arguments ni la sortie ne changent, et aucun marqueur
    n'est poste : c'est le `planifier` d'avant."""
    ecritures: list = []
    poses: list = []
    _tampon_sans_reseau(monkeypatch, poses)
    monkeypatch.setattr(ts, "projet_cible", lambda: ("jsboige", 73))
    monkeypatch.setattr(ts, "planifier_gh", lambda *a: ecritures.append(a))
    assert ts.main(["planifier", "7", "--dans", "14", "--cadence", "21", "--restants", "3"]) == 0
    assert len(ecritures) == 1 and ecritures[0][2] == [7] and ecritures[0][5] == 21
    assert "1 decision(s) posee(s) dans jsboige/73." in capsys.readouterr().out and poses == []


# --- la migration : la commande `migrer` -----------------------------------------


def _migration(monkeypatch, decisions: dict, ouvertes: list[int], *,
               tampons: tuple = ({}, []), poses: list | None = None,
               effacees: list | None = None, projet=("jsboige", 73)) -> dict:
    """Le reseau de `migrer` est remplace : Project, issues ouvertes, tampons, poses."""
    poses = poses if poses is not None else []
    appels = {"projet": 0, "tampons": 0}

    def lire(*_a):
        appels["projet"] += 1
        return decisions

    def lister():
        return [{"number": n, "updatedAt": "", "labels_noms": []} for n in ouvertes]

    def deja(*_a, **_k):
        appels["tampons"] += 1
        return tampons

    def poser(numero: int, ligne: str) -> dict:
        poses.append((numero, ligne))
        return {"numero": numero, "id": 100 + numero, "url": "url"}

    monkeypatch.setattr(ts, "projet_cible", lambda: projet)
    monkeypatch.setattr(ts, "lire_decisions_gh", lire)
    monkeypatch.setattr(ts, "lister_issues", lister)
    monkeypatch.setattr(ts.tapis_tampon, "decisions_gh", deja)
    monkeypatch.setattr(ts.tapis_tampon, "poser_tampon", poser)
    if effacees is not None:
        monkeypatch.setattr(ts, "_projet_et_champs", lambda *a: ("PVT_x", {
            ts.CHAMP_PROCHAIN: "F_DATE", ts.CHAMP_CADENCE: "F_CAD",
            ts.CHAMP_RESTANTS: "F_REST"}))
        monkeypatch.setattr(
            ts, "effacer_decision_gh",
            lambda pid, champs, numero, num, d: effacees.append((pid, num, dict(d))) or True)
    return appels


def _migrer_argv(*extra: str) -> list[str]:
    return ["migrer", "--lane", SIEGE, "--projet", "jsboige/73", *extra]


def test_migrer_seche_une_ligne_par_issue_ouverte(monkeypatch, capsys):
    poses: list = []
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"},
                            8: {"prochain": ts.plus_jours(ts.maintenant_iso(), 30)[:10],
                                "cadence": 14}}, [7, 8], poses=poses)
    rc = ts.main(_migrer_argv())
    sortie = capsys.readouterr()
    assert rc == 0 and poses == []
    assert f"#7 : [TAMPON] lane {SIEGE} -- prochain: 2099-12-31 ; motif: {tt.MOTIF_MIGRATION}" \
        in sortie.out
    assert "#8 : [TAMPON] lane " in sortie.out and "cadence: 14" in sortie.out
    assert f"motif: {tt.MOTIF_MIGRATION}" in sortie.out
    assert "sechage : 2 marqueur(s) a poser" in sortie.err


def test_migrer_un_motif_donne_remplace_celui_de_la_migration(monkeypatch, capsys):
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(_migrer_argv("--motif", "attente d'un arbitrage")) == 0
    out = capsys.readouterr().out
    assert "motif: attente d'un arbitrage" in out and tt.MOTIF_MIGRATION not in out


def test_migrer_une_date_proche_exige_consolidation(monkeypatch, capsys):
    poses: list = []
    _migration(monkeypatch, {7: {"prochain": ts.plus_jours(ts.maintenant_iso(), 2)[:10]}},
               [7], poses=poses)
    assert ts.main(_migrer_argv("--poser")) == 2 and poses == []
    assert "moins de 7 j" in capsys.readouterr().err
    assert ts.main(_migrer_argv("--consolidation", "--poser")) == 0 and len(poses) == 1


def test_migrer_passe_une_issue_fermee(monkeypatch, capsys):
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"},
                             9: {"prochain": "2099-12-31"}}, [7])
    rc = ts.main(_migrer_argv())
    sortie = capsys.readouterr()
    assert rc == 0 and "#9" not in sortie.out and "1 fermee(s)" in sortie.err


def test_migrer_passe_une_issue_dont_le_fil_porte_deja_un_tampon(monkeypatch, capsys):
    """Le marqueur fait foi sur le Project, meme retirees : un tampon migre
    laisserait la date ancienne l'emporter sur la decision d'un siege."""
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7],
               tampons=({7: {"source": "tampon", "prochain": "2026-12-30"}}, []))
    assert ts.main(_migrer_argv()) == 0
    sortie = capsys.readouterr()
    assert "#7 : le fil porte deja un tampon -- passe" in sortie.out
    assert "rien a migrer" in sortie.err
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7],
               tampons=({}, [{"numero": 7, "verdict": "retire", "lane": SIEGE,
                              "quand": MAINTENANT, "motif": "le dernier tampon retire"}]))
    assert ts.main(_migrer_argv()) == 0
    assert "le fil porte deja un tampon" in capsys.readouterr().out


def test_migrer_refuse_une_lane_worker_avant_de_lire_le_projet(monkeypatch, capsys):
    appels = _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(["migrer", "--lane", WORKER, "--projet", "jsboige/73"]) == 2
    assert appels["projet"] == 0 and appels["tampons"] == 0
    assert "non autorisee" in capsys.readouterr().err


def test_migrer_sans_lane_est_refuse(monkeypatch, capsys):
    appels = _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(["migrer", "--projet", "jsboige/73"]) == 2
    assert appels["projet"] == 0 and "aucune lane" in capsys.readouterr().err


def test_migrer_sans_project_configure(monkeypatch, capsys):
    _migration(monkeypatch, {}, [7], projet=None)
    assert ts.main(["migrer", "--lane", SIEGE]) == 1
    assert "aucun Project configure" in capsys.readouterr().err


def test_migrer_un_projet_illisible_est_dit(monkeypatch, capsys):
    _migration(monkeypatch, None, [7])
    assert ts.main(_migrer_argv()) == 1
    assert "illisible" in capsys.readouterr().err


def test_migrer_un_projet_mal_forme_est_refuse(monkeypatch, capsys):
    appels = _migration(monkeypatch, {}, [7])
    assert ts.main(["migrer", "--lane", SIEGE, "--projet", "jsboige"]) == 2
    assert appels["projet"] == 0 and "<proprietaire/numero>" in capsys.readouterr().err


def test_migrer_ne_migre_pas_les_grains_restants_seuls(monkeypatch, capsys):
    """« Grains restants » est une prevision, pas une decision du tapis."""
    appels = _migration(monkeypatch, {7: {"restants": 3}}, [7])
    assert ts.main(_migrer_argv()) == 0
    assert "rien a migrer" in capsys.readouterr().err
    assert appels["tampons"] == 0  # aucun tampon a relire : personne n'est candidat


def test_migrer_limite_aux_numeros_donnes(monkeypatch, capsys):
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"},
                             8: {"prochain": "2099-12-31"}}, [7, 8])
    assert ts.main(_migrer_argv("8", "999")) == 0
    out = capsys.readouterr().out
    assert "#8 : [TAMPON]" in out and "#7 :" not in out
    assert "#999 : aucune decision dans le Project -- rien a migrer" in out


def test_migrer_vider_projet_efface_apres_la_pose(monkeypatch, capsys):
    poses: list = []
    effacees: list = []
    decision = {"prochain": "2099-12-31", "cadence": 21}
    _migration(monkeypatch, {7: decision}, [7], poses=poses, effacees=effacees)
    rc = ts.main(_migrer_argv("--poser", "--vider-projet"))
    assert rc == 0 and len(poses) == 1
    assert effacees == [("PVT_x", 7, decision)]
    assert "Project vide (Prochain tirage, Cadence)" in capsys.readouterr().out


def test_migrer_une_pose_ratee_n_efface_rien(monkeypatch, capsys):
    effacees: list = []
    _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7], effacees=effacees)

    def boom(_numero, _ligne):
        raise RuntimeError("corps publie different")

    monkeypatch.setattr(ts.tapis_tampon, "poser_tampon", boom)
    assert ts.main(_migrer_argv("--poser", "--vider-projet")) == 1
    assert effacees == [] and "NON pose" in capsys.readouterr().err


def test_migrer_vider_projet_sans_poser_est_refuse(monkeypatch, capsys):
    appels = _migration(monkeypatch, {7: {"prochain": "2099-12-31"}}, [7])
    assert ts.main(_migrer_argv("--vider-projet")) == 2
    assert appels["projet"] == 0 and "s'emploie avec --poser" in capsys.readouterr().err


def test_effacer_decision_gh_efface_les_champs_de_l_item(monkeypatch):
    appels: list = []

    def faux(requete: str, variables: dict) -> dict:
        appels.append((requete, dict(variables)))
        if "projectItems" in requete:
            return {"repository": {"issue": {"projectItems": {"nodes": [
                {"id": "PVTI_autre", "project": {"number": 72}},
                {"id": "PVTI_73", "project": {"number": 73}}]}}}}
        return {}

    monkeypatch.setattr(ts, "_graphql", faux)
    champs = {ts.CHAMP_PROCHAIN: "F_DATE", ts.CHAMP_CADENCE: "F_CAD",
              ts.CHAMP_RESTANTS: "F_REST"}
    assert ts.effacer_decision_gh("PVT_x", champs, 73, 7,
                                  {"prochain": "2099-12-31", "cadence": 21, "restants": 3})
    mutations = [v for q, v in appels if q.startswith("mutation")]
    assert [m["f"] for m in mutations] == ["F_DATE", "F_CAD"]
    assert all(m["i"] == "PVTI_73" and m["p"] == "PVT_x" for m in mutations)


def test_effacer_decision_gh_dit_quand_l_issue_n_est_pas_du_projet(monkeypatch):
    appels: list = []

    def faux(requete: str, variables: dict) -> dict:
        appels.append(requete)
        return {"repository": {"issue": {"projectItems": {"nodes": [
            {"id": "PVTI_autre", "project": {"number": 72}}]}}}}

    monkeypatch.setattr(ts, "_graphql", faux)
    assert ts.effacer_decision_gh("PVT_x", {ts.CHAMP_PROCHAIN: "F_DATE"}, 73, 7,
                                  {"prochain": "2099-12-31"}) is False
    assert not [q for q in appels if q.startswith("mutation")]


def test_projet_et_champs_nomme_les_champs_absents(monkeypatch):
    monkeypatch.setattr(ts, "_graphql", lambda q, v: {"user": {"projectV2": {
        "id": "PVT_x", "fields": {"nodes": [{"name": ts.CHAMP_PROCHAIN, "id": "F_DATE"}]}}}})
    with pytest.raises(ValueError, match="champs absents"):
        ts._projet_et_champs("jsboige", 73)


def test_planifier_gh_ecrit_les_champs_du_projet(monkeypatch):
    """La voie du Project, apres extraction des identifiants : memes mutations."""
    vus: list = []

    def faux(requete: str, variables: dict) -> dict:
        vus.append((requete, dict(variables)))
        if "projectV2(number" in requete:
            return {"user": {"projectV2": {"id": "PVT_x", "fields": {"nodes": [
                {"name": ts.CHAMP_PROCHAIN, "id": "F_DATE"},
                {"name": ts.CHAMP_CADENCE, "id": "F_CAD"},
                {"name": ts.CHAMP_RESTANTS, "id": "F_REST"}]}}}}
        if "issue(number" in requete:
            return {"repository": {"issue": {"id": "ISSUE_7"}}}
        if "addProjectV2ItemById" in requete:
            return {"addProjectV2ItemById": {"item": {"id": "PVTI_7"}}}
        return {}

    monkeypatch.setattr(ts, "_graphql", faux)
    ts.planifier_gh("jsboige", 73, [7], "2026-12-19", False, 21, 3)
    mutations = [(q, v) for q, v in vus if q.startswith("mutation")]
    date = [(v["f"], v["v"]) for q, v in mutations if "updateProjectV2ItemFieldValue" in q
            and "Date!" in q]
    nombres = [(v["f"], v["v"]) for q, v in mutations
               if "updateProjectV2ItemFieldValue" in q and "Float!" in q]
    assert date == [("F_DATE", "2026-12-19")]
    assert nombres == [("F_CAD", 21), ("F_REST", 3)]

