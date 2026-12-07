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
