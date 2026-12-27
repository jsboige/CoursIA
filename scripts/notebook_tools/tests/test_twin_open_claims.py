"""Tests de `twin_open_claims.py` et du verdict OPEN-PR de la porte.

La regle testee, en deux temps :

1. **Qui revendique un ordinal** : une PR qui AJOUTE ou RENOMME le fichier
   qui le porte. Une PR qui MODIFIE une attestation existante garde l'ordinal
   et n'en revendique pas un nouveau -- sinon le registre se signalerait
   lui-meme sur chaque retouche.

2. **Quand y a-t-il collision** : quand deux PRs distinctes revendiquent le
   meme (paire, ordinal). C'est le cas que la porte de base ne voit pas :
   elle juge une PR contre SA base au push, et deux PRs paralleles passent
   donc toutes les deux (mesure #22299 : #24010 vs #23832, `0024`-`0026`).

Le sens du refus est essential : la PR **creee en DERNIER** voit l'autre (une
PR existe des son push), c'est donc elle qui renumerote -- avant qu'aucune des
deux ne merge.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from jumeaux import twin_open_claims as toc  # noqa: E402
from check_twin_index_collisions import open_pr_reasons  # noqa: E402
from jumeaux.twin_open_claims import (  # noqa: E402
    claims_from_files,
    collisions_by_ordinal,
    parse_claim,
)

REPO = Path(__file__).resolve().parents[3]

PREFIX = "scripts/notebook_tools/twin_pairs.d"


def _path(index: str, lane: str = "myia-po-2025-CoursIA") -> str:
    return "%s/app/%s-2026-11-01-%s.yaml" % (PREFIX, index, lane)


# --- 1. qui revendique un ordinal -------------------------------------------


def test_un_chemin_du_registre_revendique_son_ordinal():
    claim = parse_claim(_path("0024"))
    assert claim == {
        "pair": "app",
        "index": "0024",
        "path": _path("0024"),
    }


def test_un_chemin_hors_registre_ne_revendique_rien():
    assert parse_claim("scripts/ci/fast_lane_registry.py") is None
    assert parse_claim("") is None


def test_un_ordinal_non_numerique_ne_revendique_rien():
    """Le nom du fichier porte l'index, pas l'inverse : un fichier du
    registre sans index numerique n'est pas une revendication d'ordinal."""
    assert parse_claim("%s/app/notes-2026-11-01-x.yaml" % PREFIX) is None


def test_seul_un_fichier_ajoute_ou_renomme_revendique_un_ordinal():
    files = [
        {"path": _path("0024"), "status": "added"},
        {"path": _path("0025"), "status": "renamed"},
        {"path": _path("0026"), "status": "modified"},
        {"path": _path("0027"), "status": "removed"},
    ]
    claims = claims_from_files(files)
    assert sorted(c["index"] for c in claims) == ["0024", "0025"]


def test_un_fichier_modifie_ne_revendique_pas_d_ordinal():
    """Une PR qui touche une attestation SANS la deplacer garde l'ordinal de
    la paire : le revendiquer ferait signaler le registre contre lui-meme."""
    assert claims_from_files([{"path": _path("0024"), "status": "modified"}]) == []


def test_un_fichier_sans_statut_ne_revendique_pas_d_ordinal():
    """Information absente != information negative : on ne bloque pas sur ce
    qu'on ne sait pas."""
    assert claims_from_files([{"path": _path("0024")}]) == []


# --- 2. quand y a-t-il collision --------------------------------------------


def test_deux_prs_qui_revendiquent_le_meme_ordinal_collisionnent():
    claims = {
        "23832": [{"pair": "app", "index": "0024", "path": _path("0024")}],
        "24010": [{"pair": "app", "index": "0024",
                   "path": _path("0024", "myia-po-2024-CoursIA")}],
    }
    collisions = collisions_by_ordinal(claims)
    assert len(collisions) == 1
    assert collisions[0]["pair"] == "app"
    assert collisions[0]["index"] == "0024"
    assert collisions[0]["prs"] == [23832, 24010]


def test_une_seule_pr_ne_collisionne_pas_avec_elle_meme():
    claims = {
        "23832": [
            {"pair": "app", "index": "0024", "path": _path("0024")},
            {"pair": "app", "index": "0024", "path": _path("0024")},
        ],
    }
    assert collisions_by_ordinal(claims) == []


def test_des_ordinals_de_paires_differentes_ne_collisionnent_pas():
    claims = {
        "23832": [{"pair": "app", "index": "0024", "path": _path("0024")}],
        "24010": [{"pair": "autre", "index": "0024",
                   "path": "%s/autre/0024-2026-11-01-x.yaml" % PREFIX}],
    }
    assert collisions_by_ordinal(claims) == []


def test_le_meme_nom_revendique_par_deux_prs_nest_pas_un_doublon():
    """Deux PRs qui ajoutent le MEME fichier ne produisent qu'un fichier sur
    `main` : git refuse le merge (`add/add`) et un humain tranche. C'est un
    conflit de merge, pas un doublon d'index -- la regle de l'organe
    historique l'exclut deja (le nom identique vu des deux cotes n'est pas une
    collision)."""
    claims = {
        "23832": [{"pair": "app", "index": "0024", "path": _path("0024")}],
        "24010": [{"pair": "app", "index": "0024", "path": _path("0024")}],
    }
    assert collisions_by_ordinal(claims) == []


# --- 3. le verdict de la porte ----------------------------------------------


def _claims(*pairs):
    """[(pr, pair, index, lane)] -> {'claims': [...]} au format de l'organe."""
    return {"claims": [
        {"pr": pr, "pair": pair, "index": index,
         "path": "%s/%s/%s-2026-11-01-%s.yaml" % (PREFIX, pair, index, lane)}
        for pr, pair, index, lane in pairs
    ]}


def test_la_porte_refuse_l_ordinal_revendique_par_une_autre_pr_ouverte():
    payload = _claims((24010, "app", "0024", "myia-po-2024-CoursIA"),
                      (23832, "app", "0024", "myia-po-2025-CoursIA"))
    by_pr: dict = {}
    for row in payload["claims"]:
        by_pr.setdefault(str(row["pr"]), []).append(row)
    reasons = open_pr_reasons(by_pr, head_pr=24010)
    assert len(reasons) == 1
    assert reasons[0]["kind"] == "open_pr"
    assert reasons[0]["pair"] == "app"
    assert reasons[0]["index"] == "0024"
    assert reasons[0]["prs"] == [23832, 24010]
    # le geste doit etre nommé : un `git mv` PUR, sans re-execution
    assert "git mv" in reasons[0]["gist"]
    assert "23832" in reasons[0]["gist"]


def test_la_porte_ne_juge_pas_une_collision_qui_ne_la_concerne_pas():
    payload = _claims((24010, "app", "0024", "myia-po-2024-CoursIA"),
                      (23832, "app", "0024", "myia-po-2025-CoursIA"))
    by_pr: dict = {}
    for row in payload["claims"]:
        by_pr.setdefault(str(row["pr"]), []).append(row)
    assert open_pr_reasons(by_pr, head_pr=12345) == []


def test_sans_numeros_de_pr_le_verdict_ne_se_prononce_pas():
    assert open_pr_reasons({}, head_pr=None) == []


# --- 4. le contrat de sortie de l'organe -------------------------------------


def _has_ref(ref: str) -> bool:
    return subprocess.run(
        ["git", "-C", str(REPO), "rev-parse", "--verify", "--quiet", ref],
        capture_output=True).returncode == 0


def test_la_porte_en_cli_refuse_le_verdict_open_pr(tmp_path):
    """Contrôle de bout en bout : la porte rend `gate_fail` a cause du SEUL
    verdict OPEN-PR -- la base et la tete ne portent aucune collision (le
    registre de la revision testee est propre). Sans ce controle, une
    integration qui nposerait pas le verdict OPEN-PR passerait quand meme."""
    if not (_has_ref("origin/main") and _has_ref("HEAD")):
        return
    claims = tmp_path / "claims.json"
    claims.write_text(json.dumps(_claims(
        (24010, "app", "0024", "myia-po-2024-CoursIA"),
        (23832, "app", "0024", "myia-po-2025-CoursIA"),
    )), encoding="utf-8")
    proc = subprocess.run(
        [sys.executable,
         "scripts/notebook_tools/check_twin_index_collisions.py",
         "--repo", str(REPO), "--base", "origin/main", "--head", "HEAD",
         "--gate", "--json",
         "--open-claims", str(claims), "--head-pr", "24010"],
        cwd=str(REPO), capture_output=True, text=True, encoding="utf-8")
    report = json.loads(proc.stdout)
    assert report["gate_fail"] is True
    kinds = [r["kind"] for r in report["gate_reasons"]]
    assert "open_pr" in kinds
    assert proc.returncode == 1


# --- 5. la couverture de la lecture -----------------------------------------
#
# Mesure fondatrice (2026-11-04) : le parc comptait 241 PRs ouvertes et
# #24340 se situait au rang 204 -- soit **hors** du lot du plafond
# `--limit 200`. Sa revendication d'ordinal n'etait pas lue, et la couche
# OPEN-PR de la porte rendait un VERT. Un plafond fige est un plafond qui
# expire en silence.


def _stub_gh(monkeypatch, *, counts, rows):
    """Stub de `_gh` : comptes successifs (API search) + liste rendue.

    `counts` : la suite des `total_count` rendues par l'API search ;
    `rows`   : la liste rendue par `gh pr list`.

    Le stub honore `--limit` comme le fait `gh pr list` : c'est ce qui rend
    le scenario de l'index en retard fidele -- sans cela, le stub rendrait
    plus de lignes que demandees et la troncature ne se produirait jamais.
    """
    calls = []
    state = {"i": 0}

    def fake(args, *, cwd=None):
        calls.append(list(args))
        if args[0] == "api":
            idx = min(state["i"], len(counts) - 1)
            state["i"] += 1
            if args[1] == "graphql":
                return json.dumps({"data": {"repository": {
                    "pullRequests": {"totalCount": counts[idx]}}}})
            return json.dumps({"total_count": counts[idx]})
        limit = int(args[args.index("--limit") + 1])
        return json.dumps(rows[:limit])

    monkeypatch.setattr(toc, "_gh", fake)
    return calls


def _pr_rows(numbers, *, registry=False):
    out = []
    for number in numbers:
        path = _path("0024") if registry else "scripts/ci/other.py"
        out.append({"number": number, "files": [{"path": path,
                                                  "status": "added"}]})
    return out


def _limit_of(calls):
    """Le `--limit` passe a `gh pr list`."""
    for call in calls:
        if call[0] == "pr" and "--limit" in call:
            return int(call[call.index("--limit") + 1])
    return None


def test_le_plafond_de_lecture_vient_du_compte_exact_des_prs_ouvertes(monkeypatch):
    """Le plafond vaut le parc mesure **plus la marge**, pas une constante :
    241 PRs ouvertes imposent 241 + la marge, pas 200."""
    calls = _stub_gh(monkeypatch, counts=[241], rows=_pr_rows(range(1, 242)))
    toc.open_prs_touching_registry("jsboige/CoursIA")
    assert _limit_of(calls) == 241 + toc.READ_MARGIN


def test_un_plafond_explicite_ne_petit_jamais_la_lecture(monkeypatch):
    """Un `limit` passe en parametre est un PLANCHER, pas un plafond : il ne
    peut pas re-introduire la troncature qu'on vient de supprimer."""
    calls = _stub_gh(monkeypatch, counts=[241], rows=_pr_rows(range(1, 242)))
    toc.open_prs_touching_registry("jsboige/CoursIA", limit=10)
    assert _limit_of(calls) == 241 + toc.READ_MARGIN


def test_une_liste_tronquee_leve_une_erreur_au_lieu_de_rendre_un_vert(monkeypatch):
    """« je n'ai pas pu tout lire » n'est pas « c'est propre » : fail-closed."""
    _stub_gh(monkeypatch, counts=[500, 500], rows=_pr_rows(range(1, 201)))
    with pytest.raises(toc.GhError) as exc:
        toc.open_prs_touching_registry("jsboige/CoursIA")
    assert "tronquee" in str(exc.value)


def test_une_fermeture_survenue_entre_les_deux_appels_ne_leve_pas_d_erreur(monkeypatch):
    """L'ecart entre le compte et la liste peut venir d'une PR fermee entre
    les deux appels : c'est un alea benign, pas une troncature."""
    _stub_gh(monkeypatch, counts=[500, 499], rows=_pr_rows(range(1, 500)))
    numbers = toc.open_prs_touching_registry("jsboige/CoursIA")
    assert numbers == []  # aucune PR de ce lot ne touche le registre


def test_un_index_qui_sur_compte_est_tranche_par_la_base(monkeypatch):
    """Mesure du 2026-12-02 : l'index de la recherche donnait 243 PRs ouvertes
    pour 241 reelles pendant plus d'une heure, parce qu'il tenait encore pour
    ouvertes des PRs deja fusionnees. Le second compte est lu dans la base
    (GraphQL) : 241 lignes pour 241 PRs ouvertes, la lecture est complete."""
    calls = _stub_gh(monkeypatch, counts=[243, 241],
                     rows=_pr_rows(range(1, 242)))
    assert toc.open_prs_touching_registry("jsboige/CoursIA") == []
    second = [c for c in calls if c[0] == "api"][1]
    assert second[1] == "graphql"
    assert not any("search/issues" in a for a in second)


def test_la_base_qui_confirme_l_ecart_leve_toujours(monkeypatch):
    """Si la base confirme plus de PRs ouvertes que la liste n'en rend, la
    liste est tronquee : fail-closed, comme avant."""
    _stub_gh(monkeypatch, counts=[243, 243], rows=_pr_rows(range(1, 242)))
    with pytest.raises(toc.GhError) as exc:
        toc.open_prs_touching_registry("jsboige/CoursIA")
    assert "tronquee" in str(exc.value)


def test_une_revendication_au_dela_de_l_ancien_plafond_est_vue(monkeypatch):
    """Le cas mesure : une PR au rang 204 sur 241 doit etre lue."""
    rows = _pr_rows(range(1, 242))
    rows[203] = {"number": 99999,
                  "files": [{"path": _path("0027", "myia-po-2028-CoursIA"),
                             "status": "added"}]}
    _stub_gh(monkeypatch, counts=[241], rows=rows)
    assert toc.open_prs_touching_registry("jsboige/CoursIA") == [99999]


def test_un_index_en_retard_ne_peut_pas_trancher_sans_erreur(monkeypatch):
    """L'index de la recherche peut sous-compter : c'est le lot plein qui tranche.

    Scenario : l'index rend `total_count = 241` alors que le parc reel en
    compte 291 (des PRs ouvertes apres la derniere indexation). Sous un
    plafond calcule sur ce compte (`--limit 241`), `gh pr list` rend les 241
    PRs **les plus recentes** et les plus anciennes disparaissent -- c'est la
    PR #24340 au rang 204 qui etait invisible. Aucun ecart ne se voyait :
    `len(rows) == total`, donc aucune erreur n'etait levee.

    Avec la marge, on demande `total + READ_MARGIN` : le lot revient **plein**,
    et un lot plein prouve la troncature, quel que soit le compte de l'index.
    """
    eff = 241 + toc.READ_MARGIN
    _stub_gh(monkeypatch, counts=[241], rows=_pr_rows(range(1, eff + 1)))
    with pytest.raises(toc.GhError) as exc:
        toc.open_prs_touching_registry("jsboige/CoursIA")
    assert "tronquee" in str(exc.value)


# --- 6. le plafond de fichiers d'une PR (#26701) -----------------------------


def _row_with_files(number, count):
    """Une PR qui touche `count` fichiers, tous HORS registre.

    C'est le cas mesure #26701 : le fichier du registre existe bien dans la PR,
    mais il tombe au-dela du prefixe que `gh pr list` rend. La liste telle
    qu'elle arrive ne le contient donc pas -- exactement ce que voyait la
    couche OPEN-PR le 2026-11-15.
    """
    files = [{"path": "scripts/ci/fichier-%04d.py" % i, "status": "modified"}
             for i in range(count)]
    return {"number": number, "files": files}


def test_une_pr_dont_le_lot_de_fichiers_est_plein_est_inclue(monkeypatch):
    """Le cas #26701 : 202 fichiers, un prefixe de 100, registre hors prefixe.

    La liste rendue par `gh pr list` ne porte aucun chemin du registre. La
    conclure « hors registre » est le faux negatif qui a laisse passer le
    doublon du 2026-11-15 : un lot PLEIN ne prouve pas l'absence, donc la PR
    doit etre incluse et relue en pagine.
    """
    rows = [_row_with_files(25612, toc.FILE_LIST_CAP)]
    _stub_gh(monkeypatch, counts=[1], rows=rows)
    assert toc.open_prs_touching_registry("jsboige/CoursIA") == [25612]


def test_une_pr_sous_le_plafond_de_fichiers_reste_exclue(monkeypatch):
    """Contrepartie : sous le plafond, le lot est complet, donc l'absence du
    registre est une vraie absence. Sans ce test, inclure tout le parc
    passerait pour un correctif."""
    rows = [_row_with_files(12345, toc.FILE_LIST_CAP - 1)]
    _stub_gh(monkeypatch, counts=[1], rows=rows)
    assert toc.open_prs_touching_registry("jsboige/CoursIA") == []


# --- 6. la voie GraphQL : equivalence avec la voie REST (#31781) -----------
#
# Le gain de #31781 ne vaut que si la sortie ne change pas : une lecture plus
# rapide qui verrait moins de PRs rendrait des collisions invisibles, ce qui
# serait un VERT fausse. Le test compare donc les DEUX voies sur la MEME
# fixture -- et la fixture porte des cas qui distinguent les voies (statut
# `renamed`, fichier `modified`, PR au lot de fichiers plein).


SLUG = "jsboige/CoursIA"


def _gql_node(number, files, *, has_more=False):
    """Un noeud GraphQL : `{number, files{pageInfo, nodes{path, changeType}}}`.

    Le champ est `changeType` : le type `PullRequestChangedFile` n'a pas de
    champ `status` (verifie sur le schema live le 2026-12-13).
    """
    return {"number": number,
            "files": {"pageInfo": {"hasNextPage": has_more},
                      "nodes": [{"path": p, "changeType": s} for p, s in files]}}


def _gql_page(nodes, *, total=None, has_next=False, cursor=None):
    """Une page GraphQL complete, telle que `gh api graphql` la rend."""
    return json.dumps({"data": {"repository": {"pullRequests": {
        "totalCount": len(nodes) if total is None else total,
        "pageInfo": {"hasNextPage": has_next, "endCursor": cursor},
        "nodes": nodes,
    }}}})


def _two_way_gh(monkeypatch, *, pr_rows, rest_files, pages):
    """Stub de `_gh` qui sert les DEUX voies sur la MEME fixture.

    `pr_rows`   : rendu de `gh pr list` (voie REST).
    `rest_files`: {num: [{"filename", "status"}]} (voie REST, par PR).
    `pages`     : suite des pages GraphQL (voie GraphQL).

    Le stub honore `--limit` comme le fait `gh pr list` : c'est ce qui rend
    la troncature de la voie REST fidele.
    """
    calls = []
    state = {"gql": 0}

    def fake(args, *, cwd=None):
        calls.append(list(args))
        if args[0] == "api" and args[1] == "graphql":
            idx = min(state["gql"], len(pages) - 1)
            state["gql"] += 1
            return pages[idx]
        if args[0] == "api" and args[1].startswith("search/"):
            return json.dumps({"total_count": len(pr_rows)})
        if args[0] == "api":  # --paginate repos/<slug>/pulls/<n>/files
            number = int(args[-1].split("/")[-2])
            return json.dumps(rest_files.get(number, []))
        limit = int(args[args.index("--limit") + 1])
        return json.dumps(pr_rows[:limit])

    monkeypatch.setattr(toc, "_gh", fake)
    return calls


# La fixture : cinq PRs, cinq comportements distincts.
_FIXTURE_FILES = {
    101: [(_path("0024"), "added")],
    102: [(_path("0025"), "renamed")],
    103: [(_path("0026"), "modified")],
    104: [("scripts/ci/pas_registre.py", "added")],
    105: [("%s/other/0007-2026-11-01-x.yaml" % PREFIX, "added")],
}

_GQL_STATUS = {"added": "ADDED", "renamed": "RENAMED", "modified": "MODIFIED"}


def _fixture(monkeypatch, *, files=None):
    """Fixture partagee par les deux voies."""
    files = files or _FIXTURE_FILES
    pr_rows = [{"number": n,
                "files": [{"path": p, "status": s} for p, s in fs]}
               for n, fs in files.items()]
    rest_files = {n: [{"filename": p, "status": s} for p, s in fs]
                  for n, fs in files.items()}
    pages = [_gql_page([_gql_node(n, [(p, _GQL_STATUS[s]) for p, s in fs])
                         for n, fs in files.items()])]
    return _two_way_gh(monkeypatch, pr_rows=pr_rows, rest_files=rest_files,
                       pages=pages)


def test_les_deux_voies_rendent_le_meme_json(monkeypatch):
    """Acceptance #1 de #31781 : meme sortie JSON, memes champs, meme etat.

    La fixture porte les cas qui distinguent les voies : un `renamed` (statut
    GraphQL `RENAMED` contre `renamed` en REST), un `modified` (qui ne
    revendique rien), un fichier hors registre, et une paire differente.
    """
    _fixture(monkeypatch)
    rest = toc.collect_open_claims_rest(SLUG)
    graphql = toc.collect_open_claims(SLUG)
    assert graphql == rest
    # et le resultat n'est pas vide : une equivalence sur du vide ne prouve rien
    assert sorted(graphql["prs"]) == ["101", "102", "105"]
    assert [c["index"] for c in graphql["prs"]["101"]] == ["0024"]
    assert [c["index"] for c in graphql["prs"]["102"]] == ["0025"]
    assert graphql["prs"]["102"][0]["status"] == "renamed"
    assert graphql["prs"]["105"][0]["pair"] == "other"


def test_la_voie_graphql_ne_emploie_qu_un_appel_par_page(monkeypatch):
    """Acceptance #3 : le quota GraphQL est partage par toute la flotte.

    Le compte d'appels doit etre celui des PAGES de 100 PRs, pas celui des
    PRs : 150 PRs lues en 2 pages = 2 appels, pas 150.
    """
    files = {n: [("scripts/ci/f%03d.py" % n, "added")] for n in range(1000, 1150)}
    pr_rows = [{"number": n, "files": [{"path": p, "status": s}]}
               for n, fs in files.items() for p, s in fs]
    rest_files = {n: [{"filename": p, "status": s}] for n, fs in files.items()
                  for p, s in fs}
    pages = [
        _gql_page([_gql_node(n, [("scripts/ci/f%03d.py" % n, "ADDED")])
                   for n in range(1000, 1100)],
                  total=150, has_next=True, cursor="CUR1"),
        _gql_page([_gql_node(n, [("scripts/ci/f%03d.py" % n, "ADDED")])
                   for n in range(1100, 1150)],
                  total=150),
    ]
    calls = _two_way_gh(monkeypatch, pr_rows=pr_rows, rest_files=rest_files,
                        pages=pages)
    payload = toc.collect_open_claims(SLUG)
    graphql_calls = [c for c in calls if c[1] == "graphql"]
    assert len(graphql_calls) == 2
    assert toc.LAST_READ_STATS["pages"] == 2
    assert toc.LAST_READ_STATS["prs_read"] == 150
    # le curseur est transmis a la page suivante
    assert "a=CUR1" in graphql_calls[1]
    assert payload["prs"] == {}


def test_une_pr_au_lot_plein_est_relue_par_la_voie_rest(monkeypatch):
    """Le contrat #26701 survit a la voie GraphQL.

    Une PR dont la connection `files` est pleine est relue en REST pagine :
    son ordinal, cache au-dela du prefixe, doit etre vu quand meme.
    """
    registry = _path("0024")
    # 101 fichiers : le registre est le 101eme, hors du prefixe de 100.
    files = {101: [("scripts/ci/f%03d.py" % i, "added") for i in range(100)]
             + [(registry, "added")]}
    pr_rows = [{"number": 101,
                "files": [{"path": p, "status": s} for p, s in files[101]]}]
    rest_files = {101: [{"filename": p, "status": s} for p, s in files[101]]}
    # GraphQL rend le prefixe : 100 fichiers, aucun registre.
    pages = [_gql_page([_gql_node(101, [("scripts/ci/f%03d.py" % i, "ADDED")
                                        for i in range(100)])],
                        total=1)]
    calls = _two_way_gh(monkeypatch, pr_rows=pr_rows, rest_files=rest_files,
                        pages=pages)
    payload = toc.collect_open_claims(SLUG)
    # le prefixe GraphQL (100 fichiers) ne contenait pas le registre : la PR
    # a bien ete relue en REST, et l'ordinal est vu
    assert "101" in payload["prs"]
    assert payload["prs"]["101"][0]["index"] == "0024"
    assert any(c[0] == "api" and "--paginate" in c for c in calls)


def test_une_lecture_graphql_illisible_leve_gherror(monkeypatch):
    """Acceptance #4 : le fail-closed de `merge_ready` est conserve.

    Une reponse GraphQL en erreur est une lecture IMPOSSIBLE, pas « aucune
    revendication » : l'organe leve, `merge_ready` classe la passe
    `twin-collision-unreadable` comme avant.
    """
    monkeypatch.setattr(toc, "_gh",
                        lambda args, cwd=None: json.dumps(
                            {"errors": [{"message": "boom"}]}))
    with pytest.raises(toc.GhError):
        toc.collect_open_claims(SLUG)


def test_une_page_graphql_incoherente_leve_gherror(monkeypatch):
    """Moins de PRs lues que comptees, compte stable : lecture incomplete.

    C'est le seul cas ou le compte est un temoin : si le compte a bouge
    entre les pages (une PR qui se ferme pendant la lecture), l'ecart est du
    bruit du parc, pas une troncature.
    """
    pages = [_gql_page([_gql_node(101, [("scripts/ci/a.py", "ADDED")])],
                        total=5)]
    calls = _two_way_gh(monkeypatch, pr_rows=[], rest_files={}, pages=pages)
    with pytest.raises(toc.GhError):
        toc.collect_open_claims(SLUG)


def test_un_compte_qui_bouge_entre_les_pages_n_est_pas_une_troncature(monkeypatch):
    """Le parc vit : une PR qui se ferme pendant la lecture fait bouger le
    compte. L'ecart n'est alors pas une troncature, et leger une erreur
    ferait rater la lecture a chaque passage ou la flotte fusionne."""
    pages = [
        _gql_page([_gql_node(101, [("scripts/ci/a.py", "ADDED")])],
                  total=2, has_next=True, cursor="CUR1"),
        _gql_page([_gql_node(102, [("scripts/ci/b.py", "ADDED")])], total=1),
    ]
    calls = _two_way_gh(monkeypatch, pr_rows=[], rest_files={}, pages=pages)
    payload = toc.collect_open_claims(SLUG)
    assert sorted(payload["prs"]) == []


def test_les_statuts_graphql_sont_mappes_vers_le_vocabulaire_rest(monkeypatch):
    """`changeType` est un ENUM GraphQL : sans table de correspondance, un
    fichier `renamed` -- qui revendique un ordinal -- serait invisible."""
    assert toc.GRAPHQL_CHANGE_TYPE_TO_REST["RENAMED"] == "renamed"
    assert toc.GRAPHQL_CHANGE_TYPE_TO_REST["ADDED"] == "added"
    assert toc.GRAPHQL_CHANGE_TYPE_TO_REST["MODIFIED"] == "modified"
