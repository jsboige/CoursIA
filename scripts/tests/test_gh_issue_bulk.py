"""Le lecteur en lot rend ce que le lecteur sequentiel rendait (#32177).

Ces tests sont **hors ligne** : la couche GraphQL est remplacee par un
faux qui repond a la requete, ce qui permet de rejouer les cas limites
(pagination des issues ouvertes, debordement de commentaires, lot en echec)
sans toucher le reseau.

Le faux remplace `_graphql`, qui rend le **contenu** de `data` (comme la
vraie fonction, qui decoffe la reponse `{"data": ...}`).
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import gh_issue_bulk as gbulk  # noqa: E402


def _listing(nodes, has_next=False, cursor=None):
    """La reponse de la liste des issues ouvertes."""
    return {"repository": {"issues": {
        "nodes": nodes,
        "pageInfo": {"hasNextPage": has_next, "endCursor": cursor}}}}


def _comment(body, created="1"):
    return {"body": body, "createdAt": created, "url": "u", "author": {"login": "l"}}


def test_les_issues_ouvertes_sont_paginees_jusqu_a_epuisement(monkeypatch):
    """La liste des ouvertes est lue **en entier** : une limite de page
    laisserait une issue ouverte hors de la table (fail-open)."""
    pages = [
        _listing([{"id": "I_1", "number": 1}, {"id": "I_2", "number": 2}], True, "CUR1"),
        _listing([{"id": "I_3", "number": 3}]),
    ]
    appels = []

    def _faux(query, timeout=gbulk.TIMEOUT):
        appels.append(query)
        return pages[len(appels) - 1]

    monkeypatch.setattr(gbulk, "_graphql", _faux)
    gbulk._MEMO.clear()
    noeuds = gbulk._open_issue_nodes()
    assert noeuds == {1: "I_1", 2: "I_2", 3: "I_3"}
    assert len(appels) == 2
    assert "CUR1" in appels[1]


def test_une_issue_fermee_est_rendue_sans_ses_commentaires(monkeypatch):
    """Une issue absente de la liste des ouvertes est CLOSE : le tableau la
    sort de l'assiette sur le seul etat, ses commentaires ne sont pas lus."""
    journal = []

    def _faux(query, timeout=gbulk.TIMEOUT):
        journal.append(query)
        if "issues(states: OPEN" in query:
            return _listing([{"id": "I_10", "number": 10}])
        return {"nodes": [{"number": 10, "state": "OPEN", "comments": {
            "nodes": [_comment("x")],
            "pageInfo": {"hasNextPage": False, "endCursor": None}}}]}

    monkeypatch.setattr(gbulk, "_graphql", _faux)
    gbulk._MEMO.clear()
    payloads, errors = gbulk.fetch_issues([10, 11])
    assert errors == {}
    assert payloads[11]["state"] == "CLOSED"
    assert payloads[11]["comments"] == []
    assert payloads[10]["state"] == "OPEN"
    assert payloads[10]["comments"][0]["body"] == "x"
    # L'issue fermee n'a declenche aucune lecture de commentaires.
    assert sum(1 for q in journal if "nodes(ids" in q) == 1


def test_les_commentaires_qui_debordent_sont_relus_par_rest(monkeypatch):
    """Une issue de plus de 100 commentaires est relue **par REST**, qui
    numerote ses pages : la suite ne coute pas un appel GraphQL par page."""
    journal = []

    def _faux(query, timeout=gbulk.TIMEOUT):
        journal.append(query)
        if "issues(states: OPEN" in query:
            return _listing([{"id": "I_20", "number": 20}])
        return {"nodes": [{"number": 20, "state": "OPEN", "comments": {
            "nodes": [_comment("a")],
            "pageInfo": {"hasNextPage": True, "endCursor": "C2"}}}]}

    def _run(cmd, *args, **kwargs):
        url = cmd[-1]
        journal.append(url)
        page = int(url.rsplit("page=", 1)[1])
        corps = [{"body": "b", "created_at": "2", "html_url": "cu",
                  "user": {"login": "l"}}] if page == 2 else []
        return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(corps), stderr="")

    monkeypatch.setattr(gbulk, "_graphql", _faux)
    monkeypatch.setattr(gbulk.subprocess, "run", _run)
    gbulk._MEMO.clear()
    payloads, errors = gbulk.fetch_issues([20])
    assert errors == {}
    assert [c["body"] for c in payloads[20]["comments"]] == ["a", "b"]
    # La premiere page est lue par GraphQL, la suite par REST (page 2).
    assert any("issues/20/comments" in q and "page=2" in q for q in journal)


def test_le_repli_graphql_relit_la_suite_quand_rest_echoue(monkeypatch):
    """REST indisponible : le repli GraphQL groupe les relances en un appel
    par tour -- une relance par issue coutait plus de temps que tout le
    reste de la lecture en lot."""
    journal = []

    def _faux(query, timeout=gbulk.TIMEOUT):
        journal.append(query)
        if "issues(states: OPEN" in query:
            return _listing([{"id": "I_20", "number": 20}])
        if "nodes(ids" in query:
            return {"nodes": [{"number": 20, "state": "OPEN", "comments": {
                "nodes": [_comment("a")],
                "pageInfo": {"hasNextPage": True, "endCursor": "C2"}}}]}
        # La page suivante, demandee par alias.
        return {"n0": {"comments": {
            "nodes": [_comment("b", "2")],
            "pageInfo": {"hasNextPage": False, "endCursor": None}}}}

    def _run(*args, **kwargs):
        raise subprocess.CalledProcessError(1, "gh", stderr="REST indisponible")

    monkeypatch.setattr(gbulk, "_graphql", _faux)
    monkeypatch.setattr(gbulk.subprocess, "run", _run)
    gbulk._MEMO.clear()
    payloads, errors = gbulk.fetch_issues([20])
    assert errors == {}
    assert [c["body"] for c in payloads[20]["comments"]] == ["a", "b"]
    # La page suivante est demandee par alias : un seul appel pour toutes les
    # issues qui debordent.
    assert sum(1 for q in journal if "n0: node(id" in q) == 1


def test_un_lot_illisible_est_nomme_et_jamais_compté_vide(monkeypatch):
    """Un lot en echec ne rend pas une issue vide : l'issue est **nommee**
    illisible, et le tableau la garde en assiette (fail-closed)."""
    def _faux(query, timeout=gbulk.TIMEOUT):
        if "issues(states: OPEN" in query:
            return _listing([{"id": "I_30", "number": 30}])
        raise gbulk.BulkError("gh rc=1 : timeout")

    monkeypatch.setattr(gbulk, "_graphql", _faux)
    gbulk._MEMO.clear()
    payloads, errors = gbulk.fetch_issues([30])
    assert payloads == {}
    assert 30 in errors
    assert "timeout" in errors[30]


def test_un_timeout_est_nomme_comme_cause(monkeypatch):
    """Un depassement de delai devient une cause **nommee**, pas un silence."""
    def _run(*args, **kwargs):
        raise subprocess.TimeoutExpired(cmd="gh", timeout=kwargs.get("timeout", 90))

    monkeypatch.setattr(gbulk.subprocess, "run", _run)
    gbulk._MEMO.clear()
    payloads, errors = gbulk.fetch_issues([40])
    assert payloads == {}
    assert "timeout" in errors[40]
    assert "90" in errors[40]


def test_les_alias_sont_requetes_graphql_valides():
    """La requete a alias est du GraphQL : un parseur la verifie."""
    try:
        from graphql import parse
    except ImportError:
        pytest.skip("graphql n'est pas installe")
    parts = []
    for i in range(3):
        parts.append(
            "n%d: node(id: \"I_%d\") { ... on Issue { comments(first: 100, after: \"C%d\") { "
            "nodes { body createdAt url author { login } } "
            "pageInfo { hasNextPage endCursor } } } }" % (i, i, i)
        )
    parse("query { %s }" % " ".join(parts))


def test_le_charge_utile_a_la_meme_forme_que_gh_issue_view():
    """La charge utile est celle de `gh issue view --json number,state,comments`
    : le reducteur de claims la lit sans adaptation."""
    issue = {
        "number": 50, "state": "OPEN", "title": "t", "body": "b",
        "createdAt": "2026-01-01T00:00:00Z", "url": "u",
        "comments": {"nodes": [{"body": "c", "createdAt": "2026-01-02T00:00:00Z",
                                "url": "cu", "author": {"login": "someone"}}],
                     "pageInfo": {"hasNextPage": False, "endCursor": None}},
    }
    payload = gbulk._issue_payload(issue)
    assert payload["number"] == 50
    assert payload["state"] == "OPEN"
    assert payload["comments"] == [{"body": "c", "createdAt": "2026-01-02T00:00:00Z",
                                    "url": "cu", "author": {"login": "someone"}}]
    # La forme est celle attendue par le lecteur JSON de `gh` : une liste de
    # commentaires, pas une connexion.
    assert json.loads(json.dumps(payload))["comments"][0]["author"]["login"] == "someone"
