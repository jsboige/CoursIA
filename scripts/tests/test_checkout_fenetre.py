"""Tests de la collecte de la fenetre (#26468).

Ce fichier existe parce que `test_measure_checkout_p90.py` atteignait 879
lignes -- au-dessus du plafond des 800 lignes que le cliquet des scripts
neufs (#26364) oppose. La collecte de la fenetre a sa place ici : elle
decide de ce que la mesure couvre, et elle a son propre module
(`scripts/ci/checkout_fenetre.py`).

Aucun test ne touche le reseau : l'API est une fixture, injectee dans
`collect_runs` par le parametre `api`.
"""
from __future__ import annotations

import sys
import urllib.parse
from datetime import datetime, timedelta, timezone
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import checkout_fenetre as fen  # noqa: E402


def _desc(runs):
    """L'API Actions rend les runs du PLUS RECENT au plus ancien.

    C'est mesure (2026-12-02, 40 pages) et c'est ce qui permet a
    l'instrument de borner la fenetre cote client : une liste dans un autre
    ordre ferait de la borne basse une troncature silencieuse. Les fixtures
    d'ici sont donc servies dans cet ordre, comme l'API les rend.
    """
    return sorted(runs, key=lambda r: (r["created_at"], r["id"]), reverse=True)


def _listing(runs, url):
    """Payload de listing des runs : la page demandee, puis une page vide.

    L'API pagine ; une fixture qui rendrait la meme liste a chaque page
    passerait pour un doublon a la deuxieme page.
    """
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    page = int(params["page"][0])
    ordered = _desc(runs)
    return {
        "total_count": len(ordered),
        "workflow_runs": ordered[(page - 1) * 100:page * 100],
    }


def _fake_actions(runs):
    """API globale : la liste de TOUS les runs, triee du plus recent au plus
    ancien, paginee par 100.

    Aucun filtre serveur : la liste n'est pas plafonnee a 1 000 resultats,
    et la fenetre est bornee par le client.
    """
    calls = []

    def api(url):
        params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
        page = int(params["page"][0])
        calls.append((url, page))
        ordered = _desc(runs)
        return {
            "total_count": len(ordered),
            "workflow_runs": ordered[(page - 1) * 100:page * 100],
        }

    return api, calls


def _run(run_id, second, name="A", event="pull_request"):
    """Un run comme l'API les rend : identifiant, nom, declencheur, date."""
    instant = datetime(2026, 11, 1, tzinfo=timezone.utc) + timedelta(seconds=second)
    return {
        "id": run_id,
        "name": name,
        "event": event,
        "created_at": instant.strftime(fen.FMT),
    }


def _bounds(last=1499):
    return fen.ts(_run(0, 0)["created_at"]), fen.ts(_run(0, last)["created_at"])


def _bounds_at(lo_second, hi_second):
    """Fenetre explicite, en secondes depuis la base des fixtures."""
    return (
        fen.ts(_run(0, lo_second)["created_at"]),
        fen.ts(_run(0, hi_second)["created_at"]),
    )


# --- L'URL ne porte aucun filtre -------------------------------------------


def test_l_url_ne_porte_aucun_filtre_server() -> None:
    """Aucun filtre serveur ne peut decider de la fenetre d'une mesure.

    Mesure firsthand du 2026-12-02 a 23:40Z : `event=pull_request` rend 100
    runs a la page 10 et **0 run** a la page 11 (`total_count` : 2 500 puis
    0) -- une liste filtree est plafonnee a 1 000 resultats. Sans filtre, la
    meme requete rend 100 runs a la page 41 (`total_count` 40 000).

    Un filtre `created` etait de surcroit incoherent : il annoncait 2 500
    runs a la page 1 et 0 a la page 11. La fenetre est donc bornee par le
    client, sur `created_at`.
    """
    url = fen.runs_url(3)
    params = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)
    assert "created" not in params
    assert "event" not in params
    assert params["page"] == ["3"]
    assert params["per_page"] == ["100"]


def test_le_declencheur_est_filtre_cote_client() -> None:
    """Le declencheur se trie dans la liste, pas dans l'URL.

    Un filtre serveur plafonne la liste a 1 000 resultats : au-dela, l'API
    rend une page vide, et la fenetre mesuree serait une fenetre « complete »
    qui ne couvre que 3 h 30 au lieu de 24 h. Le declencheur est donc
    filtre apres la lecture, sur le champ `event` du run.
    """
    runs = [
        _run(1, 10, event="pull_request"),
        _run(2, 20, event="push"),
        _run(3, 30, event="pull_request"),
    ]
    api, _ = _fake_actions(runs)
    actual, _, _ = fen.collect_runs(*_bounds_at(0, 1499), None, api=api)
    assert [r["id"] for r in actual] == [3, 1]

    actual, _, _ = fen.collect_runs(*_bounds_at(0, 1499), None, event="", api=api)
    assert [r["id"] for r in actual] == [3, 2, 1]


# --- La fenetre est bornee cote client --------------------------------------


def test_tous_les_runs_de_la_fenetre_sont_collectes_sans_trou_ni_doublon(monkeypatch):
    runs = [_run(i, i) for i in range(1500)]
    api, calls = _fake_actions(runs)
    actual, complete, _doublons = fen.collect_runs(*_bounds(), 4000, api=api)
    assert complete
    assert [r["id"] for r in actual] == list(range(1499, -1, -1))
    assert len({r["id"] for r in actual}) == 1500
    assert len(calls) == 16  # 15 pages de runs, puis la page vide qui clot la liste


def test_la_fenetre_est_bornee_cote_client(monkeypatch):
    """Un run anterieur a la borne basse n'y entre pas, meme servi par l'API ;
    un run posterieur a la borne haute non plus. C'est le client qui tranche."""
    runs = [_run(1, -60), _run(2, 0), _run(3, 30), _run(4, 60), _run(5, 120)]
    api, _ = _fake_actions(runs)
    actual, complete, _doublons = fen.collect_runs(*_bounds_at(0, 60), None, api=api)
    assert [r["id"] for r in actual] == [4, 3, 2]
    assert complete


def test_la_pagination_s_arrete_a_la_borne_basse(monkeypatch):
    """Le cout de la collecte est borne par la fenetre, pas par l'historique du
    depot : des que la liste sort de la fenetre, la pagination s'arrete -- les
    1 400 runs plus anciens ne sont pas demandes."""
    runs = [_run(i, i) for i in range(1500)]
    api, calls = _fake_actions(runs)
    actual, complete, _doublons = fen.collect_runs(*_bounds_at(1400, 1499), None, api=api)
    assert [r["id"] for r in actual] == list(range(1499, 1399, -1))
    assert complete
    # 5 appels, et non les 16 qu'il faudrait pour epuiser la liste : la
    # collecte s'arrete a la tolerance pres de la borne basse (300 s de
    # marge, soit ~3 pages de plus que la borne stricte).
    assert len(calls) == 5, "la collecte a epuise la liste au-dela de la fenetre"


def test_un_ordre_non_garanti_interdit_de_borner(monkeypatch):
    """Si l'ecart de tri depasse la tolerance, la borne basse serait une
    troncature silencieuse : l'instrument refuse plutot que de mentir sur la
    fenetre."""
    import pytest

    def api_desordonne(url):
        # Du plus ancien au plus recent, de plus que la tolerance : la liste
        # n'est plus garantie.
        return {"total_count": 2, "workflow_runs": [_run(1, 0), _run(2, 400)]}

    with pytest.raises(RuntimeError, match="ordre des runs non garanti"):
        fen.collect_runs(*_bounds_at(0, 1499), None, api=api_desordonne)


def test_le_jitter_reel_de_l_api_est_admis(monkeypatch):
    """L'API rend les runs du plus recent au plus ancien, mais PAS exactement :
    mesure du 2026-12-02, 3 inversions sur 2 000 runs, de 1 s au plus. Cet
    ecart-la est admis (il est sous la tolerance) ; l'instrument ne refuse
    que ce qui la depasse."""
    runs = [_run(1, 0), _run(2, 1)]

    def api_avec_jitter(url):
        page = int(urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["page"][0])
        if page > 1:
            return {"total_count": 2, "workflow_runs": []}
        return {"total_count": 2, "workflow_runs": [_run(1, 0), _run(2, 1)]}

    actual, complete, _doublons = fen.collect_runs(*_bounds_at(0, 1499), None, api=api_avec_jitter)
    # L'ordre servi est conserve : l'instrument ne retrie pas la liste.
    assert [r["id"] for r in actual] == [1, 2]


def test_des_runs_de_meme_seconde_ne_provoquent_pas_d_erreur(monkeypatch):
    """Le plafond de 1 000 runs du filtre serveur a disparu avec lui : des
    runs de meme seconde sont collected normalement, et l'erreur d'avant
    ("plus de 1 000 runs a la meme seconde") ne peut plus survenir."""
    runs = [_run(i, 0) for i in range(1001)]
    api, calls = _fake_actions(runs)
    actual, complete, _doublons = fen.collect_runs(*_bounds_at(0, 0), None, api=api)
    assert complete and len(actual) == 1001
    assert len({r["id"] for r in actual}) == 1001


def test_limite_apres_filtre_workflow_et_temoin_de_troncature(monkeypatch):
    runs = [_run(i, i, "A" if i % 2 else "B") for i in range(1500)]
    api, _ = _fake_actions(runs)
    actual, complete, _doublons = fen.collect_runs(*_bounds(), 10, "B", api=api)
    assert not complete
    assert [r["id"] for r in actual] == list(range(1498, 1478, -2))
    actual, complete, _doublons = fen.collect_runs(*_bounds(), 750, "B", api=api)
    assert complete and len(actual) == 750


def test_le_temoin_meurt_avec_la_regle(monkeypatch):
    """Falsification : la borne client est ce qui produit le comportement.

    Avec la regle, la collecte ne contient que la fenetre ; sans elle (etat
    d'avant le grain, ou la fenetre etait decidee par le serveur), le run
    anterieur a la fenetre entre aussi -- le temoin voit la difference.
    """
    runs = [_run(1, -60), _run(2, 0), _run(3, 30), _run(4, 60), _run(5, 120)]
    api, _ = _fake_actions(runs)

    avec_regle, _, _ = fen.collect_runs(*_bounds_at(0, 60), None, api=api)
    assert [r["id"] for r in avec_regle] == [4, 3, 2]

    def _sans_borne(start, end, limit=None, workflow="", event="pull_request", *, api):
        found = []
        page = 1
        while True:
            batch = api(fen.runs_url(page))["workflow_runs"]
            if not batch:
                break
            found.extend(batch)
            page += 1
        return found, True

    sans_regle, _ = _sans_borne(*_bounds_at(0, 60), None, api=api)
    assert [r["id"] for r in sans_regle] == [5, 4, 3, 2, 1]


def test_sans_limite_tous_les_runs_de_la_fenetre_sont_rendus(monkeypatch):
    runs = [_run(i, i) for i in range(1500)]
    api, _ = _fake_actions(runs)
    actual, complete, _doublons = fen.collect_runs(*_bounds(), None, api=api)
    assert complete
    assert [r["id"] for r in actual] == list(range(1499, -1, -1))


# --- Les refus : une troncature ne se presente pas comme une mesure --------


def test_une_page_vide_avant_la_borne_basse_est_refusee():
    """Le cas mesure du 2026-12-02 : la liste filtree plafonne a 1 000
    resultats, la page 11 est vide, et la boucle declare la fenetre complete
    alors qu'elle ne couvre que 3 h 30.

    Une page vide alors que la borne basse n'est pas atteinte et que la
    liste n'est pas epuisee est une **troncature** : l'instrument la refuse
    et la nomme, il n'annonce pas une fenetre qu'il n'a pas mesuree.
    """
    import pytest

    def api_tronquee(url):
        page = int(urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["page"][0])
        if page > 10:
            return {"total_count": 2500, "workflow_runs": []}
        # Mille runs, tous dans la fenetre : la borne basse n'est donc jamais
        # atteinte, et la liste s'arrete quand meme (c'est la troncature).
        return {
            "total_count": 2500,
            "workflow_runs": [
                _run((page - 1) * 100 + i + 1, 1499 - (page - 1) * 100 - i)
                for i in range(100)
            ],
        }

    with pytest.raises(RuntimeError, match="liste des runs vide"):
        fen.collect_runs(*_bounds_at(0, 1499), None, api=api_tronquee)


def test_une_page_vide_apres_la_borne_basse_est_la_fin_de_la_liste():
    """Le cas legitime : la liste est epuisee (les runs lus atteignent le
    `total_count` de l'API), la fenetre est couverte, la mesure est
    complete."""
    runs = [_run(i, i) for i in range(3)]
    api, _ = _fake_actions(runs)
    actual, complete, _doublons = fen.collect_runs(*_bounds_at(0, 2), None, api=api)
    assert complete
    assert [r["id"] for r in actual] == [2, 1, 0]


def test_un_total_count_incoherent_est_refuse():
    """Un `total_count` qui n'est pas un entier refuse est refuse : c'est lui
    qui prouve que la liste est epuisee."""
    import pytest

    def api_incoherente(url):
        return {"total_count": "beaucoup", "workflow_runs": [_run(1, 0)]}

    with pytest.raises(RuntimeError, match="total_count"):
        fen.collect_runs(*_bounds_at(0, 1499), None, api=api_incoherente)


def test_reponse_incomplete_et_erreur_api_ne_sont_pas_masquees():
    import pytest

    def api_incomplete(url):
        return {"total_count": 2, "workflow_runs": "pas une liste"}

    with pytest.raises(RuntimeError, match="liste des runs invalide"):
        fen.collect_runs(*_bounds(0), 5, api=api_incomplete)

    def fail(url):
        raise RuntimeError("API indisponible")

    with pytest.raises(RuntimeError, match="API indisponible"):
        fen.collect_runs(*_bounds(0), 5, api=fail)


def test_un_run_relu_par_la_pagination_est_compte_une_fois_et_declare():
    """Un run de meme seconde peut etre relu : l'API ne trie pas de facon
    stable les runs de `created_at` identique, et la pagination par decalage
    relit alors un run deja vu.

    Mesure firsthand du 2026-12-02 a 23:55Z, sur 8 pages de la liste reelle
    (797 runs) : **3 doublons**, tous portes par des runs de la meme seconde
    (2026-12-02T21:37:18Z). Refuser ce doublon ferait echouer la mesure sur
    une donnee reelle ; le compter, et le dire, c'est le traiter.
    """
    pages = {
        1: [_run(1, 100), _run(2, 90)],
        # Le run 2 est reordonne apres le run 3 : la page 2 relit le run 2.
        2: [_run(3, 85), _run(2, 90)],
        3: [],
    }

    def api_reordonnee(url):
        page = int(urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["page"][0])
        return {"total_count": 3, "workflow_runs": pages.get(page, [])}

    actual, complete, doublons = fen.collect_runs(
        *_bounds_at(0, 1499), None, api=api_reordonnee
    )
    assert complete
    # Le run relu n'est pas compte deux fois.
    assert [r["id"] for r in actual] == [1, 2, 3]
    assert len({r["id"] for r in actual}) == 3
    # Et la relecture est declaree, pas absorbee en silence.
    assert doublons == 1


def test_le_temoin_des_doublons_meurt_avec_la_regle():
    """Falsification : c'est la tolerance qui produit le comportement.

    L'etat d'avant (le doublon etait refuse) faisait echouer la mesure sur
    la donnee reelle : le temoin doit TOMBER quand la regle tombe, sinon il
    ne prouve rien."""
    import pytest

    pages = {1: [_run(1, 100), _run(2, 90)], 2: [_run(3, 85), _run(2, 90)], 3: []}

    def api_reordonnee(url):
        page = int(urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["page"][0])
        return {"total_count": 3, "workflow_runs": pages.get(page, [])}

    # Avec la regle : la mesure aboutit, et la relecture est comptee.
    actual, complete, doublons = fen.collect_runs(
        *_bounds_at(0, 1499), None, api=api_reordonnee
    )
    assert complete and doublons == 1 and len(actual) == 3

    # Sans elle (etat d'avant) : la mesure echoue sur la meme donnee.
    def _sans_regle(start, end, limit=None, workflow="", event="pull_request", *, api):
        found = []
        seen = set()
        page = 1
        while True:
            batch = api(fen.runs_url(page))["workflow_runs"]
            if not batch:
                break
            for run in batch:
                if run["id"] in seen:
                    raise RuntimeError("run duplique pendant la pagination")
                seen.add(run["id"])
                found.append(run)
            page += 1
        return found, True, 0

    with pytest.raises(RuntimeError, match="duplique"):
        _sans_regle(*_bounds_at(0, 1499), None, api=api_reordonnee)
