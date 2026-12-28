"""Tests #17315 — la porte REST de l'overlay type de B.0.

L'overlay type (`_typed_author_surfaces`) paie le BUCKET GRAPHQL partage :
une requete par PR analysee (mesures du fil du 2026-11-13 : 0,51 s sur une
surface vide, 0,62 s sur 6 commentaires + 4 reviews). L'option nommee dans le
fil depuis le 16/11 — et jamais implementee — est la porte REST :
`issues/N/comments` + `pulls/N/reviews` + `pulls/N`, avec `user.type` par
ligne.

Ces tests verrouillent trois choses :

1. le **defaut ne change pas** : la voie GraphQL reste le comportement par
   defaut, la voie REST est un opt-in (`COURSIA_B0_TYPED_SURFACES=rest`) —
   une option qui couperait par defaut la detection des reserves portees par
   `reviews[].body` serait une regression silencieuse de B.0 ;
2. la **forme rendue est la meme** (memes clefs, memes champs de date, type
   d'auteur porte par la ligne) ;
3. l'echec reste **fail-closed** : une lecture qui echoue rend un dict vide,
   jamais une surface partielle fabriquee.
"""

import importlib.util
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
CHECK_PATH = HERE.parent / "check_unaddressed_nits.py"

spec = importlib.util.spec_from_file_location(
    "check_unaddressed_nits_17315", CHECK_PATH
)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits_17315"] = mod
spec.loader.exec_module(mod)


PR = 4242


def _rest_payloads(monkeypatch, *, fail_on=None):
    """Faux `gh_json` qui repond en REST : trois surfaces, deux paginees."""
    calls: list[list[str]] = []

    def fake_gh_json(args):
        calls.append(list(args))
        if fail_on and fail_on in args[1]:
            raise RuntimeError("gh muet")
        path = args[1]
        if path.endswith("/comments"):
            return [[{
                "id": 12, "body": "deuxieme", "created_at": "2026-12-11T10:00:00Z",
                "user": {"login": "jsboige", "type": "User"},
            }], [{
                "id": 11, "body": "premier", "created_at": "2026-12-11T09:00:00Z",
                "user": {"login": "coursia-lane-ai-01", "type": "Bot"},
            }]]
        if path.endswith("/reviews"):
            return [{
                "id": 21, "body": "APPROVE", "state": "APPROVED",
                "submitted_at": "2026-12-11T11:00:00Z",
                "user": {"login": "coursia-coord-ai01", "type": "Bot"},
            }]
        if path.endswith("/pulls/" + str(PR)):
            return {"user": {"login": "coursia-lane-ai-01", "type": "Bot"}}
        raise AssertionError(f"chemin inattendu: {path}")

    monkeypatch.setattr(mod, "gh_json", fake_gh_json)
    return calls


def test_le_defaut_est_la_voie_graphql(monkeypatch):
    """Sans variable d'environnement, l'overlay passe par GraphQL."""
    monkeypatch.delenv(mod.TYPED_SURFACES_ENV, raising=False)
    assert mod._typed_surfaces_mode() == "graphql"


def test_une_valeur_inconnue_retombe_sur_le_defaut(monkeypatch):
    """Une valeur illisible ne doit pas choisir une voie par surprise."""
    monkeypatch.setenv(mod.TYPED_SURFACES_ENV, "ceci-nest-pas-une-voie")
    assert mod._typed_surfaces_mode() == "graphql"


def test_le_dispatch_choisit_la_voie_demandee(monkeypatch):
    """`_typed_surfaces` appelle la voie voulue, et elle SEULE."""
    vues: list[str] = []
    monkeypatch.setattr(mod, "_typed_author_surfaces",
                        lambda pr: vues.append("graphql") or {"g": True})
    monkeypatch.setattr(mod, "_typed_author_surfaces_rest",
                        lambda pr: vues.append("rest") or {"r": True})
    monkeypatch.delenv(mod.TYPED_SURFACES_ENV, raising=False)
    assert mod._typed_surfaces(PR) == {"g": True}
    monkeypatch.setenv(mod.TYPED_SURFACES_ENV, "rest")
    assert mod._typed_surfaces(PR) == {"r": True}
    assert vues == ["graphql", "rest"]


def test_la_porte_rest_rend_la_forme_attendue(monkeypatch):
    """ memes clefs que la voie GraphQL, et le type porte par la ligne."""
    _rest_payloads(monkeypatch)
    out = mod._typed_author_surfaces_rest(PR)
    assert set(out) == {"author", "comments", "reviews"}
    assert out["author"] == {"login": "coursia-lane-ai-01", "type": "Bot",
                             "__typename": "Bot"}
    assert [c["body"] for c in out["comments"]] == ["premier", "deuxieme"]
    assert out["comments"][0]["createdAt"] == "2026-12-11T09:00:00Z"
    assert out["comments"][0]["author"]["__typename"] == "Bot"
    assert out["reviews"][0]["submittedAt"] == "2026-12-11T11:00:00Z"
    assert out["reviews"][0]["state"] == "APPROVED"


def test_l_ordre_des_lignes_est_chronologique(monkeypatch):
    """Les deux pages sont aplaties puis ordonnees : id croissant."""
    _rest_payloads(monkeypatch)
    out = mod._typed_author_surfaces_rest(PR)
    dates = [c["createdAt"] for c in out["comments"]]
    assert dates == sorted(dates)


def test_une_lecture_ratee_rend_un_dict_vide(monkeypatch):
    """Fail-closed : une surface illisible ne rend aucun fragment."""
    _rest_payloads(monkeypatch, fail_on="/comments")
    assert mod._typed_author_surfaces_rest(PR) == {}


def test_un_payload_inattendu_rend_un_dict_vide(monkeypatch):
    """Un corps qui n'est pas un objet PR rend un dict vide, pas un crash."""
    monkeypatch.setattr(mod, "gh_json", lambda args: ["pas", "un", "objet"])
    assert mod._typed_author_surfaces_rest(PR) == {}


def test_le_type_bot_est_reconstitue_en_suffixe(monkeypatch):
    """`user.type = Bot` donne la meme orthographe que `__typename = Bot`."""
    _rest_payloads(monkeypatch)
    out = mod._typed_author_surfaces_rest(PR)
    assert mod._author_login({"author": out["author"]}) == \
        "coursia-lane-ai-01[bot]"
    assert mod._author_login({"author": out["comments"][0]["author"]}) == \
        "coursia-lane-ai-01[bot]"
    assert mod._author_login({"author": out["reviews"][0]["author"]}) == \
        "coursia-coord-ai01[bot]"


def test_les_appels_rest_ne_paient_pas_le_bucket_graphql(monkeypatch):
    """Les trois lectures REST sont classees `rest` par le compteur.

    Le faux `gh_json` court-circuite le vrai (qui porte le compteur) : on
    classe donc les ARGV reellement construits par l'implementation, avec le
    vrai classifieur.
    """
    calls = _rest_payloads(monkeypatch)
    mod._typed_author_surfaces_rest(PR)
    mod.API_USAGE["rest"] = 0
    mod.API_USAGE["graphql"] = 0
    for call in calls:
        mod._count_api_call(call)
    assert mod.API_USAGE["rest"] == 3
    assert mod.API_USAGE["graphql"] == 0
    assert all("graphql" not in call for call in calls)
