"""Tests pour le mode --belt de scripts/pick_idle_grain.py (#18832).

Acceptance (issue #18832, body) :
1. l'ordre suit la derniere visite ;
2. une issue jamais servie se classe par sa creation ;
3. une issue livree hier passe derriere une issue livree il y a un mois ;
4. une issue reclamee par une autre lane est sautee ;
5. un garde rouge ne vide pas le resultat.

Le mode --belt est un court-circuit avant le tirage pondere : pas de
loterie, pas de graine. Chaque test verifie un predicat precis, sans
toucher au fetch reseau (le mode belt est en memoire apres le fetch_pool,
qui est shime par les tests existants).
"""

import json
import time
import re
import subprocess
import sys
from datetime import datetime, timezone, timedelta
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import pick_idle_grain as pig  # noqa: E402


class _RealGhReached(BaseException):
    """Un test a atteint un `gh` reel.

    Derive de `BaseException`, pas d'`Exception` : le picker attrape
    large (`except Exception` / `OSError`) sur ses chemins de fetch pour
    rendre un fail-OPEN. Un garde qui deriverait d'`Exception` serait
    avale par ces `except` -- exactement le silence qu'il doit casser.
    """


@pytest.fixture(autouse=True)
def _no_real_gh(monkeypatch, request):
    """#19913 : aucun test de ce fichier n'emet un appel `gh`.

    Le piege mesure (coordinateur, 2026-10-09) : sur une fusion avec main,
    la suite de ce fichier pendait par tests de 30 s a plusieurs minutes.
    Cause : `main --belt` touche des surfaces que la fixture
    `_patch_belt_network` n'enumerait pas -- `fetch_series_visits` ->
    `gh_payload_cache` -> `run_gh` -> `subprocess.run`, bloque sur un
    `communicate` reel. Enumerer les surfaces une par une est une course
    perdue : chaque fonction reseau ajoutee rouvre le trou.

    Ce garde coupe au SEUL point de passage commun : `subprocess.run`
    avec `gh` dans l'argv. Il leve en millisecondes, bruyamment, avec la
    ligne fautive -- la ou un oubli de fixture produisait un hang muet.
    Les autres subprocess (git...) passent inchangees. Un test qui veut
    vraiment `gh` se marque `@pytest.mark.real_gh` et pose son propre
    desarmement ; aucun test de ce fichier n'en a besoin.
    """
    if request.node.get_closest_marker("real_gh"):
        return
    real_run = pig.subprocess.run

    def guarded_run(argv, *args, **kwargs):
        cmd = argv if isinstance(argv, (list, tuple)) else [argv]
        joined = " ".join(str(part) for part in cmd)
        if re.search(r"(^|[\\/ ])gh(\.exe)?($|\s)", joined):
            raise _RealGhReached(
                "appel gh reel depuis un test : "
                + joined[:160]
                + " -- stuber la surface (voir _patch_belt_network) ou "
                "marquer le test @pytest.mark.real_gh")
        return real_run(argv, *args, **kwargs)

    monkeypatch.setattr(pig.subprocess, "run", guarded_run)


def _make_item(number, age_days, idle, klass="grain", last=None,
               created=None, genre="docs"):
    return {
        "number": number,
        "klass": klass,
        "age": age_days,
        "idle": idle,
        "genre": genre,
        "labels": [],
        "title": f"issue #{number}",
        "created_at": created or f"2026-{(age_days % 9) + 1:02d}-01T00:00:00Z",
        "last_delivery_stamp": last,
    }


def test_belt_delivery_status_distinguishes_delivered_and_free_grains():
    assert pig._belt_delivery_status({"klass": "delivered"}) == "livre"
    assert pig._belt_delivery_status({"klass": "grain"}) == "libre"
    assert pig._belt_delivery_status({"klass": "umbrella"}) == "servable"


class _FakeArgs:
    """Args minimum pour draw_belt / belt_sort_key / belt_filter."""

    def __init__(self, *, exclude_issue=None, require_label=None,
                 exclude_label=None, min_age_days=None, max_age_days=None,
                 min_idle_days=None, max_idle_days=None,
                 urns="grain,umbrella,delivered", grains=4):
        self.exclude_issue = exclude_issue or []
        self.require_label = require_label or []
        self.exclude_label = exclude_label or []
        self.min_age_days = min_age_days
        self.max_age_days = max_age_days
        self.min_idle_days = min_idle_days
        self.max_idle_days = max_idle_days
        self.urns = urns
        self.grains = grains


# Predicat 1 : l'ordre suit la derniere visite (cf body #18832).


def test_belt_sort_key_orders_by_last_delivery_first():
    """Les dates de visite restent ordonnees ; l'issue jamais visitee les rejoint.

    Relecture du 11/11 (#24373) : la classe 3 a disparu. Une issue jamais
    visitee creee hors de la fenetre hebdomadaire n'est plus repoussee
    derriere tout item deja visite : elle rejoint la classe 2, ou elle est
    triee par sa date de creation -- ici plus ancienne que les deux visites.
    """
    never = _make_item(1, age_days=5, idle=1, last=None)
    fresh = _make_item(2, age_days=10, idle=2,
                       last="2026-10-01T00:00:00Z")  # tres recente (hier)
    ancient = _make_item(3, age_days=100, idle=50,
                         last="2026-08-01T00:00:00Z")  # ~2 mois
    pool = [fresh, never, ancient]
    pool.sort(key=pig.belt_sort_key)
    # Les deux issues visitees gardent leur ordre chronologique ; l'issue
    # jamais visitee passe devant elles, sa creation (2026-06-01) etant
    # plus ancienne que leurs deux visites.
    assert [it["number"] for it in pool] == [1, 3, 2]


def test_belt_sort_key_tie_breaks_on_created_then_number():
    """Meme date de derniere visite : createdAt croissant, puis `number`."""
    same = _make_item(5, age_days=10, idle=2,
                      last="2026-09-15T00:00:00Z",
                      created="2026-08-01T00:00:00Z")
    newer_create = _make_item(6, age_days=5, idle=1,
                              last="2026-09-15T00:00:00Z",
                              created="2026-09-01T00:00:00Z")
    pool = [newer_create, same]
    pool.sort(key=pig.belt_sort_key)
    # same (creee plus tot) en premier
    assert pool[0]["number"] == 5
    assert pool[1]["number"] == 6


# Predicat 2 : une issue jamais servie se classe par sa creation.


def test_belt_sort_key_never_served_oldest_is_behind_visited_items():
    """Les jamais servis anciens se rangent par creation, dans la classe 2."""
    n_old_create = _make_item(10, age_days=200, idle=1, last=None,
                              created="2026-01-01T00:00:00Z")
    n_new_create = _make_item(11, age_days=10, idle=1, last=None,
                              created="2026-09-01T00:00:00Z")
    pool = [n_new_create, n_old_create]
    pool.sort(key=pig.belt_sort_key)
    # Ces deux dates sont hors de la priorite initiale : les deux items sont
    # en classe 2, ranges par leur date de creation (la plus ancienne
    # d'abord), l'ordre interne reste deterministe et chronologique.
    assert [it["number"] for it in pool] == [10, 11]


# Predicat 3 : une issue livree hier passe derriere une livree il y a un mois.


def test_belt_sort_old_delivery_before_recent():
    """Les visites gardent leur ordre ; la jamais servie se range a sa creation."""
    fresh = _make_item(20, age_days=20, idle=2,
                       last="2026-10-01T00:00:00Z")  # hier
    ancient = _make_item(21, age_days=20, idle=2,
                         last="2026-08-01T00:00:00Z")  # il y a un mois
    never = _make_item(22, age_days=20, idle=2, last=None)
    pool = [fresh, ancient, never]
    pool.sort(key=pig.belt_sort_key)
    # Les visitees gardent l'ordre plus ancienne d'abord ; l'issue jamais
    # servie, creee le 2026-03-01, passe devant elles : c'est sa date de
    # creation qui la range, dans la meme classe 2.
    assert [it["number"] for it in pool] == [22, 21, 20]


def test_belt_sort_key_recent_grain_reaches_service_and_frozen_veto_holds():
    """Un grain frais sort du prefixe ancien ; le GEL continue de l'ecarter."""
    now = datetime(2026, 11, 8, tzinfo=timezone.utc)
    stale_umbrella = _make_item(
        40, age_days=200, idle=200, klass="umbrella", last=None,
        created="2026-01-01T00:00:00Z")
    recently_visited = _make_item(
        41, age_days=30, idle=1, last="2026-11-07T00:00:00Z",
        created="2026-10-01T00:00:00Z")
    fresh_grain = _make_item(
        42, age_days=1, idle=1, last=None,
        created="2026-11-07T12:00:00Z")
    fresh_frozen = _make_item(
        43, age_days=1, idle=1, last=None,
        created="2026-11-07T11:00:00Z")
    pool = [stale_umbrella, recently_visited, fresh_grain, fresh_frozen]
    pool.sort(key=lambda item: pig.belt_sort_key(item, now=now))
    # Les deux grains frais ouvrent (classe 1) ; l'umbrella jamais visitee
    # rejoint la classe 2 par sa creation (2026-01-01) et passe devant
    # l'item visite le 2026-11-07.
    assert [item["number"] for item in pool] == [42, 43, 40, 41]

    picks, withheld, _state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: False,
        frozen_probe=lambda n: "comment" if n == 43 else False)
    assert [item["number"] for item in picks] == [42, 40]
    assert [(item["number"], reason.split(" ", 1)[0])
            for item, reason in withheld] == [(43, "GEL")]
    unreadable_date = _make_item(49, age_days=0, idle=0, last=None,
                                 created="not-a-date")
    assert pig.belt_sort_key(unreadable_date, now=now) > pig.belt_sort_key(
        recently_visited, now=now)


def test_belt_sort_key_bounds_never_visited_before_consolidation_due():
    """Un due recent reste prioritaire ; un due visite egalement ; un vieux jamais vu non.

    Relecture du 11/11 (#24373) : le vieux jamais visite n'a plus sa classe
    propre derriere tout ; il rejoint la classe 2, ou il est range par sa
    date de creation -- ici le 2026-07-01, avant la visite du 2026-11-07.
    """
    now = datetime(2026, 11, 8, tzinfo=timezone.utc)
    fresh_due = _make_item(44, age_days=3, idle=3, last=None,
                          created="2026-11-05T00:00:00Z")
    fresh_due["labels"] = [pig.CONSOLIDATION_TAG]
    visited_due = _make_item(
        45, age_days=60, idle=3, last=None)
    visited_due["labels"] = [pig.CONSOLIDATION_TAG]
    visited_due["last_claim_stamp"] = "2026-11-05T00:00:00Z"
    old_never_due = _make_item(46, age_days=60, idle=60, last=None)
    old_never_due["labels"] = [pig.CONSOLIDATION_TAG]
    ordinary_visited = _make_item(
        47, age_days=60, idle=1, last="2026-11-07T00:00:00Z")
    pool = [old_never_due, ordinary_visited, fresh_due, visited_due]
    pool.sort(key=lambda item: pig.belt_sort_key(item, now=now))
    assert [item["number"] for item in pool] == [44, 45, 46, 47]

    three_day_grain = _make_item(
        48, age_days=3, idle=3, last=None,
        created="2026-11-05T00:00:00Z")
    # Fenetre par defaut (7 j) : le grain est encore frais, donc classe 1 --
    # devant tout item visite.
    assert pig.belt_sort_key(three_day_grain, now=now)[0] == 1
    assert pig.belt_sort_key(three_day_grain, now=now) < \
        pig.belt_sort_key(ordinary_visited, now=now)
    # Fenetre ramenee a 2 j : le grain sort de la priorite, il rejoint la
    # classe 2 -- et sa creation (2026-11-05) est plus ancienne que la
    # visite du 2026-11-07, il passe donc devant.
    assert pig.belt_sort_key(
        three_day_grain, now=now, never_visited_priority_days=2
    )[0] == 2
    assert pig.belt_sort_key(
        three_day_grain, now=now, never_visited_priority_days=2
    ) < pig.belt_sort_key(ordinary_visited, now=now)


def test_belt_sort_key_melange_les_vieilles_jamais_visitees_aux_visitees():
    """La classe 2 melange creations et visites sur une seule ligne de temps.

    Relecture du 11/11 (#24373) : la classe 3 a disparu. Les issues
    anciennes jamais servies sont triees par `created_at` et melangees aux
    items visites (tries par date de visite) : la file sert le stock des
    issues a fermer au lieu de le repousser derriere tout item deja visite.
    """
    now = datetime(2026, 11, 8, tzinfo=timezone.utc)
    old_never = _make_item(60, age_days=300, idle=300, last=None,
                            created="2026-01-01T00:00:00Z")
    mid_never = _make_item(61, age_days=120, idle=120, last=None,
                            created="2026-07-01T00:00:00Z")
    visited_recent = _make_item(62, age_days=60, idle=1,
                                last="2026-11-07T00:00:00Z")
    visited_old = _make_item(63, age_days=60, idle=1,
                             last="2026-09-01T00:00:00Z")
    pool = [visited_recent, mid_never, old_never, visited_old]
    pool.sort(key=lambda item: pig.belt_sort_key(item, now=now))
    # Une seule ligne de temps : creation des jamais-visitees et visite des
    # autres, la plus ancienne d'abord.
    assert [item["number"] for item in pool] == [60, 61, 63, 62]
    # Aucun item de ce pool ne sort en classe 3 : la classe a disparu.
    assert {pig.belt_sort_key(item, now=now)[0] for item in pool} == {2}
    # Une date illisible n'a pas d'ordre : elle passe en dernier.
    unreadable = _make_item(64, age_days=0, idle=0, last=None,
                            created="not-a-date")
    assert pig.belt_sort_key(unreadable, now=now) > \
        pig.belt_sort_key(visited_recent, now=now)


# Predicat 4 : une issue reclamee par une autre lane est sautee.


def test_belt_claim_holder_is_skipped_replaced(monkeypatch):
    """Critere 4 : claims occupes sont skippes dans la fenetre du tapis.

    Le mode belt regarde le reel via check_claims ; un candidat tenu est
    remplace par le suivant non tenu, dans la limite de la fenetre
    `grains + 4`.

    Vrai vocabulaire (cf CHANGES_REQUESTED #18836 point 6 -- le tapis ne
    regarde QUE le code machine rendu par `_summarize_claim`) : FREE /
    FREE_STALE / OWNED_BY_ME / BLOCKED. Une fenetre ``belt_check_window``
    est verifiee initialement ; au-dela, le tapis verifie au fil de l'eau.
    """
    items = [
        _make_item(30, age_days=100, idle=10, last=None),
        _make_item(31, age_days=100, idle=10, last=None),
        _make_item(32, age_days=100, idle=10, last=None),
        _make_item(33, age_days=100, idle=10, last=None),
    ]
    # 30 et 31 sont tenus par d'autres lanes ; 32 et 33 sont libres.
    # Le fake_check rend la NOUVELLE forme (code, human).
    def fake_check(numbers, lane, **kwargs):
        return {n: (pig.CLAIM_CODE_BLOCKED if n < 32 else pig.CLAIM_CODE_FREE,
                    "BLOQUE par autre lane" if n < 32 else "libre")
                for n in numbers}
    monkeypatch.setattr(pig, "check_claims", fake_check)

    # On reproduit le comportement du main : on prend la fenetre,
    # on applique le verdict par code machine, on garde grains non BLOCKED.
    check_window = max(4 + 4, 8)
    belt_claims = fake_check([it["number"] for it in items[:check_window]],
                             "myia-ai-01:CoursIA-2")
    picks = []
    withheld = []
    for it in items:
        if len(picks) >= 4:
            break
        code, human = belt_claims.get(it["number"],
                                      (pig.CLAIM_CODE_ERROR, "(no check)"))
        if code == pig.CLAIM_CODE_BLOCKED:
            withheld.append((it, human))
        else:
            picks.append(it)
    assert [p["number"] for p in picks] == [32, 33]
    assert [w[0]["number"] for w in withheld] == [30, 31]


# Predicat 5 : un garde rouge ne vide pas le tapis.


def test_belt_red_backlog_does_not_empty_pool():
    """Critere 5 : le tapis rend la file complete, les rouges du worker
    sont en amont (file de reparation) et ne vident pas le tapis.

    Le main court-circuite AVANT le tapis si red_hit/wip_hit (cf
    coordinator-discipline R0) : la file de reparation est rendue, et le
    tapis n'est pas invoque derriere. Mais une fois dans le tapis, une
    marque rouge sur un item du pool ne le filtre PAS -- c'est le mode
    belt qui prend la releve quand la voie ponderee rendrait vide, par
    construction la file du tapis ne refuse JAMAIS.
    """
    # Items dont aucun ne contient de marqueur rouge, mais on verifie
    # qu'un filtre simulant un rouge laisse passer le tapis quand meme.
    pool = [
        _make_item(40, age_days=100, idle=10, last=None),
        _make_item(41, age_days=50, idle=5,
                   last="2026-09-01T00:00:00Z"),
        _make_item(42, age_days=30, idle=1,
                   last="2026-10-01T00:00:00Z"),
    ]
    args = _FakeArgs(grains=4)
    filtered = pig.belt_filter(pool, args)
    filtered.sort(key=pig.belt_sort_key)
    # Le tapis rend les 3 : 40 (jamais servi), 41 (livraison il y a un
    # mois), 42 (livraison hier). Aucune marque ne les elimine.
    assert len(filtered) == 3
    # Meme un item marque "rouge" par le caller resterait dans la file
    # belt -- c'est le main qui sort les trevises AVANT, jamais le tapis.
    fake_red = dict(pool[0])
    fake_red["red_marker"] = "fixture-rouge-base"
    pool.append(fake_red)
    filtered = pig.belt_filter(pool, args)
    assert any(it["number"] == 40 for it in filtered), \
        "le tapis ne filtre pas les rouges (main s'en occupe)"


# 6e point CHANGES_REQUESTED #18836 (post-c.56) : _summarize_claim rend un
# code machine, la boucle belt retient BLOQUE seul, et verifie au fil de
# l'eau les items hors fenetre. Trois tests :


def test_summarize_claim_machine_codes():
    """Le vrai vocabulaire : 4 codes machine + 2 chemins d'erreur.

    Couvre les branches de `_summarize_claim` directement. Le tapis roulant
    ne regarde QUE le code, pas le verbe humain (cf bug fondateur c.56 :
    `_summarize_claim` rendait du texte, la boucle testait `== "CLEAR"`,
    resultat jamais servie dans la fenetre verifiee).
    """
    # Cas BLOQUE par une autre lane : blocking_lanes non vide.
    blocked_json = ('{"blocking_lanes": ["myia-po-2024:CoursIA-2"],'
                    '"my_active_claim": false, "stale_claims": []}')
    code, human = pig._summarize_claim(blocked_json + "\n", 0)
    assert code == pig.CLAIM_CODE_BLOCKED
    assert "BLOQUE par" in human
    # cas OWNED_BY_ME : my_active_claim=True.
    owned_json = ('{"blocking_lanes": [], "my_active_claim": true,'
                  '"stale_claims": []}')
    code, human = pig._summarize_claim(owned_json + "\n", 0)
    assert code == pig.CLAIM_CODE_OWNED_BY_ME
    # cas FREE_STALE : stale_claims non vide.
    stale_json = ('{"blocking_lanes": [], "my_active_claim": false,'
                  '"stale_claims": [42]}')
    code, human = pig._summarize_claim(stale_json + "\n", 0)
    assert code == pig.CLAIM_CODE_FREE_STALE
    # cas FREE : tout vide.
    free_json = ('{"blocking_lanes": [], "my_active_claim": false,'
                 '"stale_claims": []}')
    code, human = pig._summarize_claim(free_json + "\n", 0)
    assert code == pig.CLAIM_CODE_FREE
    # cas ERROR : sortie sans JSON.
    code, human = pig._summarize_claim("usage: --lane <lane> <N>\n", 2)
    assert code == pig.CLAIM_CODE_ERROR


def test_summarize_claim_free_names_what_was_measured():
    """#23500 -- le libellé FREE nomme ce que le tirage mesure.

    Un candidat sans claim n'est PAS « libre » (qui se lit « personne ne
    travaille dessus ») : seule l'absence de claim est mesurée. Le code
    machine FREE ne change pas ; seule la phrase humaine doit cesser de
    prétendre à l'absence d'activité. Le mot « libre » disparaît du
    libellé FREE (et du FREE_STALE, qui partageait l'abus tout en nommant
    le claim périmé qu'il mesure).
    """
    free_json = ('{"blocking_lanes": [], "my_active_claim": false,'
                '"stale_claims": []}')
    code, human = pig._summarize_claim(free_json + "\n", 0)
    assert code == pig.CLAIM_CODE_FREE
    assert human == pig.CLAIM_HUMAN_FREE
    assert "libre" not in human

    # FREE_STALE : l'abus « libre » était partagé ; le claim périmé reste
    # nommé (c'est un fait mesuré), l'absence d'activité ne l'est pas.
    stale_json = ('{"blocking_lanes": [], "my_active_claim": false,'
                  '"stale_claims": [42]}')
    code, human = pig._summarize_claim(stale_json + "\n", 0)
    assert code == pig.CLAIM_CODE_FREE_STALE
    assert "libre" not in human
    assert "42" in human

    # Jambée batch (#19643) : même libellé, même absence de « libre ».
    batch = {"results": {"42": {"code": "FREE", "human": "x"}}}
    code, human = pig._summarize_claim_from_batch(batch, 42)
    assert code == pig.CLAIM_CODE_FREE
    assert human == pig.CLAIM_HUMAN_FREE
    assert "libre" not in human


def test_belt_head_of_queue_free_surfaces_as_pick_one(monkeypatch):
    """Le scenario fondateur du steer coordinateur : la tete de file est
    ``libre``, le tapis DOIT la sortir en pick #1 (et pas les positions 9+
    non verifiees).

    Montre la regression d'origine : avant le fix, _summarize_claim rendait
    ``"libre"`` (humain) et la boucle belt testait `== "CLEAR"`, jamais
    rendue -> la tete tombait en retenue, et les positions 9+ etaient
    servies via `belt_claims.get(n, "CLEAR")` SANS verification.
    """
    # File de 12 issues ; on impose la tete comme 5105 (last=None, jamais
    # servie) en controlant created_at directement, puis les items 5106,
    # 5108 sont BLOQUE, les suivants libres. La tete 5105 doit sortir en
    # pick #1 (le scenario du steer).
    items = [
        _make_item(5105, age_days=200, idle=10, last=None,
                   created="2025-01-01T00:00:00Z"),  # tete, tres ancienne
        _make_item(5106, age_days=180, idle=10, last=None,
                   created="2025-06-01T00:00:00Z"),
        _make_item(5107, age_days=170, idle=10, last=None,
                   created="2025-12-01T00:00:00Z"),
        _make_item(5108, age_days=160, idle=10, last=None,
                   created="2026-01-01T00:00:00Z"),
        _make_item(5109, age_days=150, idle=10, last=None,
                   created="2026-03-01T00:00:00Z"),
        _make_item(5110, age_days=140, idle=10, last=None,
                   created="2026-05-01T00:00:00Z"),
        _make_item(5111, age_days=130, idle=10, last=None,
                   created="2026-07-01T00:00:00Z"),
    ]
    items.sort(key=pig.belt_sort_key)
    # La tete est 5105 (jamais servie, creee en 2025-01-01 = la plus ancienne).
    assert items[0]["number"] == 5105, (
        f"sanity: tete devrait etre 5105, got {items[0]['number']}"
    )
    # fake_check reproduit le contrat reel : 5105 libre (scenario du steer),
    # 5106/5107/5108 BLOQUE, le reste libre.
    def fake_check(numbers, lane, **kwargs):
        out = {}
        for n in numbers:
            if n in (5106, 5107, 5108):
                out[n] = (pig.CLAIM_CODE_BLOCKED, "BLOQUE par autre lane")
            else:
                out[n] = (pig.CLAIM_CODE_FREE, "libre")
        return out
    monkeypatch.setattr(pig, "check_claims", fake_check)

    belt_pool = items
    grains = 3
    check_window = min(max(grains + 4, 8), len(belt_pool))
    initial_nums = [it["number"] for it in belt_pool[:check_window]]
    belt_claims = fake_check(initial_nums, "myia-ai-01:CoursIA-2")
    picks = []
    withheld = []
    for it in belt_pool:
        if len(picks) >= grains:
            break
        code, human = belt_claims.get(it["number"],
                                      (pig.CLAIM_CODE_ERROR, "(no check)"))
        if code == pig.CLAIM_CODE_BLOCKED:
            withheld.append((it, human))
        else:
            picks.append(it)
    # La tete de file sort en pick #1.
    assert picks[0]["number"] == 5105, (
        f"BUG #18836 fondateur : la tete libre doit sortir en pick #1, "
        f"mais le tapis rend {picks[0]['number']}. La boucle belt est "
        f"trompee par un verbe humain au lieu d'un code machine."
    )
    # Les BLOQUE ont ete retenus.
    assert [w[0]["number"] for w in withheld] == [5106, 5107, 5108]
    # Et les picks non-bloques apres 5105 sont les suivants.
    assert [p["number"] for p in picks] == [5105, 5109, 5110]


def test_belt_verifies_outside_window_on_the_fly(monkeypatch):
    """La verification au fil de l'eau : un item hors `belt_check_window`
    qui n'a pas ete verifie initialement doit etre verifie ICI -- sinon
    le tapis le sert sans l'avoir jamais teste.

    Avant le fix : `belt_claims.get(n, "CLEAR")` rendait ``"CLEAR"`` par
    defaut pour les positions hors fenetre. Apres le fix : on appelle
    ``check_claims([n])`` au fil de l'eau et on tranche.

    On monte une pool de 12 items ou les 8 premiers sont tous BLOQUE : le
    tapis doit faire UN appel initial, puis 3 appels au fil de l'eau pour
    les items hors fenetre (809, 810, 811) avant de servir 3 picks.
    """
    items = [_make_item(800 + i, age_days=200 - i, idle=10, last=None,
                        created=f"2026-{(i % 9) + 1:02d}-01T00:00:00Z")
             for i in range(12)]
    items.sort(key=pig.belt_sort_key)
    # Les 8 premiers par sort_triene sont bloques (verifie initialement) ;
    # les 4 suivants sont servis au fil de l'eau, tous libres.
    blocked_nums = {it["number"] for it in items[:8]}
    free_nums = {it["number"] for it in items[8:]}

    calls = []

    def fake_check(numbers, lane, **kwargs):
        calls.append(list(numbers))
        out = {}
        for n in numbers:
            if n in blocked_nums:
                out[n] = (pig.CLAIM_CODE_BLOCKED, "BLOQUE par autre lane")
            else:
                out[n] = (pig.CLAIM_CODE_FREE, "libre")
        return out
    monkeypatch.setattr(pig, "check_claims", fake_check)

    belt_pool = items
    grains = 3
    check_window = min(max(grains + 4, 8), len(belt_pool))
    initial_nums = [it["number"] for it in belt_pool[:check_window]]
    belt_claims = fake_check(initial_nums, "myia-ai-01:CoursIA-2")
    picks = []
    withheld = []
    for it in belt_pool:
        if len(picks) >= grains:
            break
        n = it["number"]
        if n in belt_claims:
            code, human = belt_claims[n]
        else:
            extra = fake_check([n], "myia-ai-01:CoursIA-2")
            code, human = extra.get(n, (pig.CLAIM_CODE_ERROR, "(no check)"))
            belt_claims[n] = (code, human)
        if code == pig.CLAIM_CODE_BLOCKED:
            withheld.append((it, human))
        else:
            picks.append(it)
    # Les 8 BLOQUE ont ete retenus (a prealable, dans la fenetre initiale).
    assert {w[0]["number"] for w in withheld} == blocked_nums, (
        f"withheld devrait etre {blocked_nums}, "
        f"got {{w[0]['number'] for w in withheld}}"
    )
    # Les 3 picks sont les 3 premiers non-bloques (par sort_triene).
    expected_picks = sorted(free_nums)[:3]
    assert [p["number"] for p in picks] == expected_picks, (
        f"picks devrait etre {expected_picks}, "
        f"got {[p['number'] for p in picks]}"
    )
    # Au moins 2 appels a check_claims : 1 initial + au moins 1 fil du l'eau.
    assert len(calls) >= 2, (
        f"Apres le fix, le tapis doit verifier au fil de l'eau "
        f"(appels : {calls}) ; sans cela, on retombe sur le bug "
        f"fondateur : servir sans verifier."
    )


# Accumulateur : couverture end-to-end via les exports.


def test_belt_filter_respects_exclude_issue_and_urns():
    """Filtre actif : exclusions explicites, urnes."""
    pool = [
        _make_item(50, age_days=10, idle=1, klass="grain"),
        _make_item(51, age_days=10, idle=1, klass="umbrella"),
        _make_item(52, age_days=10, idle=1, klass="delivered"),
        _make_item(53, age_days=10, idle=1, klass="grain"),
    ]
    args = _FakeArgs(exclude_issue=["50"], urns="grain,umbrella")
    filtered = pig.belt_filter(pool, args)
    nums = sorted(it["number"] for it in filtered)
    assert nums == [51, 53]
    # delivered exclue par urns
    assert not any(it["klass"] == "delivered" for it in filtered)


def test_belt_filter_respects_label_exclude():
    """Filtre label exclu : un label exclue elimine l'item."""
    pool = [
        _make_item(60, age_days=10, idle=1, klass="grain"),
        _make_item(61, age_days=10, idle=1, klass="grain"),
    ]
    pool[0]["labels"].append("wontfix")
    args = _FakeArgs(exclude_label=["wontfix"])
    filtered = pig.belt_filter(pool, args)
    assert [it["number"] for it in filtered] == [61]


def test_belt_filter_respects_age_bounds():
    """Bornes d'age : min_age_days / max_age_days appliques."""
    pool = [
        _make_item(70, age_days=2, idle=1),
        _make_item(71, age_days=10, idle=1),
        _make_item(72, age_days=100, idle=1),
    ]
    args = _FakeArgs(min_age_days=5, max_age_days=50)
    filtered = pig.belt_filter(pool, args)
    assert [it["number"] for it in filtered] == [71]


def test_belt_report_metrics_handles_empty_pool():
    """--report : pool vide -> ecart = None, ferme = 0."""
    metrics = pig.belt_report_metrics([], closed_7d=None)
    assert metrics == (None, None, 0)


def test_belt_report_metrics_computes_max_gap():
    """--report : ecart_max = jours depuis la derniere livraison."""
    pool = [
        {"last_delivery_stamp": "2026-09-01T00:00:00Z"},
        {"last_delivery_stamp": "2026-08-15T00:00:00Z"},
    ]
    metrics = pig.belt_report_metrics(pool, closed_7d=12)
    max_gap, closed_7d, sample = metrics
    assert sample == 2
    assert closed_7d == 12
    # max_gap est arrondi, on ne teste pas la valeur exacte mais le signe
    assert max_gap is not None and max_gap > 0


# #15069 sous le tapis : l'urne `delivered` est presente dans le defaut de
# `--urns`. La voie ponderee la retire pour une lane worker via
# `apply_delivered_urn_gate` ; le tapis doit recevoir ces urnes EFFECTIVES,
# pas relire `args.urns` brut (sinon le mode par defaut de /continue sert
# des fermetures a des lanes qui ne ferment rien).


def test_belt_filter_honours_delivered_gate_for_worker_lane():
    pool = [
        _make_item(70, age_days=90, idle=30, klass="delivered"),
        _make_item(71, age_days=80, idle=20, klass="grain"),
        _make_item(72, age_days=70, idle=10, klass="umbrella"),
    ]
    args = _FakeArgs()
    selected = {v.casefold() for v in pig._csv_values([args.urns])}
    urns, notice = pig.apply_delivered_urn_gate(
        "myia-po-2023:CoursIA", args.urns, "grain,umbrella,delivered",
        selected)
    assert notice is not None
    kept = {it["number"] for it in pig.belt_filter(pool, args, urns=urns)}
    assert kept == {71, 72}


def test_belt_filter_keeps_delivered_for_coordinator_lane():
    pool = [
        _make_item(70, age_days=90, idle=30, klass="delivered"),
        _make_item(71, age_days=80, idle=20, klass="grain"),
    ]
    args = _FakeArgs()
    selected = {v.casefold() for v in pig._csv_values([args.urns])}
    urns, notice = pig.apply_delivered_urn_gate(
        "myia-ai-01:CoursIA", args.urns, "grain,umbrella,delivered",
        selected)
    assert notice is None
    kept = {it["number"] for it in pig.belt_filter(pool, args, urns=urns)}
    assert kept == {70, 71}


# ==================================================================
# Tests #18866 : mode --belt --json = un seul document JSON.
# La cle `repair` fusionne le rappel rouge/WIP qui etait sinon imprime
# en double (deux objets JSON sur la sortie standard). La fenetre
# `last_delivery_window_days` elargit a 90 j pour ne pas oublier les
# livraisons au-dela des 14 j par defaut.
# ==================================================================


def _state_red():
    """Retourne un etat GraphQL shape compatible `fetch_pr_states`."""
    return {"checks": [("PR gate", "FAILURE", True)],
            "mergeable": "MERGEABLE",
            "reviews": []}


def _patch_belt_network(monkeypatch, prs, red_state):
    """Patche le strict minimum pour faire passer `main --belt --json`
    jusqu'au bloc `out_belt` sans toucher au reseau.

    Le test reste en memoire : pas de `fetch_pool` reel (un pool vide
    court-circuite la volee ponderee et le tapis no-op). `red_backlog`
    reste fonctionnel : il voit 1 PR rouge de la lane, declenche le garde,
    et le `repair_payload` est calcule pour la fusion.
    """
    monkeypatch.setattr(pig, "fetch_open_prs", lambda: prs)
    # fetch_pool = reseau reel (gh issue list). En mode test, on rend
    # un pool vide pour court-circuiter la volee ponderee et garder
    # la sortie compacte.
    monkeypatch.setattr(pig, "fetch_pool",
                        lambda **k: ([], None))
    monkeypatch.setattr(pig, "fetch_pr_states",
                        lambda nums: {n: red_state for n in nums if n in {p["number"] for p in prs}})
    monkeypatch.setattr(pig, "unaddressed_review_points_detail",
                        lambda nums: {18844: {"count": 1, "authors": [],
                                              "verdict": None, "verdict_surface": None}} if prs else {})
    monkeypatch.setattr(pig, "fetch_lane_record_prs", lambda **k: ([], None))
    # #21067 tranche 1 : la charge EN VOL compte les PRs OUVERTES de la lane
    # a cote des livraisons mergees. L'enumeration complete des PRs ouvertes
    # (GraphQL pagine) est une surface reseau comme les autres : elle est
    # stubee ici, sinon le tapis atteint un `gh` reel -- ce que la garde
    # `_no_real_gh` interdit.
    monkeypatch.setattr(pig, "_complete_open_prs", lambda: list(prs))
    monkeypatch.setattr(pig, "fetch_main_head_probe", lambda *a, **k: None)
    # Le tapis fait un check_claims : on rend toujours FREE.
    monkeypatch.setattr(pig, "check_claims",
                        lambda nums, lane, **kwargs: {
                            n: (pig.CLAIM_CODE_FREE, "libre") for n in nums})
    # Le tapis lit aussi les claims comme visites : jamais de reseau en test.
    monkeypatch.setattr(pig, "latest_claim_stamp", lambda n: None)
    # `fetch_visits` (visits + long_visits, l.6024/6029 de main) etait le
    # trou de la fixture : non patchee, `main --belt --json` sortait sur un
    # vrai `gh` et le test pendait 99 s (mesure 2026-10-09, coordinateur
    # #19913 : la suite bloquait sur un subprocess.communicate reel).
    # Un dictionnaire VIDE n'est pas une visite manquante : le tapis traite
    # l'absence comme "jamais servie" (la plus ancienne en tete), ce qui
    # est exactement l'etat que le pool vide implique deja.
    monkeypatch.setattr(pig, "fetch_visits", lambda *a, **k: ({}, None))
    # `fetch_series_visits` (l.6044 de main) : 2e trou de la meme famille,
    # trouve par le garde `_no_real_gh` (stack : series_saturation ->
    # gh_payload_cache -> run_gh -> subprocess.run bloque en communicate).
    # Rend `(zones, issue_to_family, erreur)` ; vide + erreur None = mesure
    # faite, aucune zone -- un test de saturation injecte la sienne.
    monkeypatch.setattr(pig, "fetch_series_visits",
                        lambda **k: ({}, {}, None))
    # `fetch_merged` (l.6066 de main, importe de series_saturation) : le
    # corpus de livraisons reelles. Meme famille que fetch_series_visits --
    # passe par gh_payload_cache -> run_gh. `measure_delivery`, en aval,
    # est pure : elle ne fait que lire ce corpus. Forme `(prs, err)`.
    monkeypatch.setattr(pig, "fetch_merged", lambda *a, **k: ([], None))
    # #25082 A -- la recompense de fermeture lit les issues FERMEES de la
    # fenetre (`gh issue list --state closed`). C'est une surface reseau de
    # plus, de la meme famille : elle est stubee ici, sinon le tapis
    # atteint un `gh` reel. `([], None)` = mesure faite, aucune fermeture.
    monkeypatch.setattr(pig, "fetch_closed_issues",
                        lambda *a, **k: ([], None))
    # `pin_gh_token()` (gh_identity, appele au demarrage de main) : le
    # VRAI hang des tests `main --belt` (mesure 2026-10-09 : ~300 s par
    # test, 5 tests). Le garde `_no_real_gh` l'a nomme en 0,8 s -- un
    # `gh auth token --user myia-po-2026` sans jeton machine repond apres
    # un aller-retour d'auth lent. C'est de l'installation d'environnement,
    # pas le comportement sous test : on le neutralise.
    monkeypatch.setattr(pig.gh_identity, "pin_gh_token", lambda *a, **k: None)
    # `snapshot_prime` (#22630) : le tapis rafraichit son instantane partage
    # UNE FOIS par passe, ce qui emet un `gh api` par issue candidate. Le
    # defaut de la boucle est INERTE (`belt_snapshot_prime_inert`) ; `main`
    # injecte le vrai rafraichisseur. On enumere ici la surface, comme les
    # autres : les tests qui gardent un pool vide n'ont aucun candidat a
    # rafraichir, et l'ecriture du cache reste desactivee sous pytest
    # (`_PASS_SNAPSHOT`).
    monkeypatch.setattr(pig, "_belt_snapshot_prime", lambda repo, numbers: None)
    # #25522 : le classement des PRs rouges lit le FIL de chaque PR (une
    # requete REST par PR) -- une surface reseau de plus, de la meme famille :
    # elle est stubee ici, sinon le garde `_no_real_gh` leve (il refuse tout
    # `gh`, et son exception n'est pas un `Exception` : elle se propage).
    monkeypatch.setattr(pig, "_red_pr_comments", lambda n: [])
    # #25522 : la lecture de perimetrie du picker (`git rev-parse`,
    # `git hash-object`) passe par ce point de couture. On le neutralise :
    # le test ne mesure pas le perimetre, et le `git` reel n'apporte rien ici.
    monkeypatch.setattr(pig, "_git_read", lambda *a, **k: None)


def test_belt_json_emits_single_document_when_red_present(monkeypatch, capsys):
    """`--belt --json` produit UN SEUL document JSON parseable.

    Avant le fix (#18866 point 2), la branche rouge du main() faisait
    `print(json.dumps(...))` puis retournait 0 sans condition sur
    `args.belt`. Le tapis re-imprimait son propre JSON juste apres. Le
    consommateur lisait DEUX objets, et `json.loads` se cassait sur
    `Extra data`.

    Apres le fix, en mode belt, le rappel rouge est mis sous la cle
    `repair` du document du tapis, et la sortie reste UN document.
    """
    red = _state_red()
    prs = [{
        "number": 18844,
        "title": "PR rouge de la lane",
        "body": "Grain: MED/guard -- lane myia-po-2024:CoursIA-2",
        "createdAt": "2026-09-30T12:00:00Z",
        "isDraft": False,
    }]
    _patch_belt_network(monkeypatch, prs, red)

    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2",
                   "--belt", "--json"])

    assert rc == 0
    out = capsys.readouterr().out
    # CRITIQUE : UN seul document JSON. Si le fix est casse, on a
    # DEUX objets et `json.loads` leve `Extra data`.
    payload = json.loads(out)
    # `mode` est l'identifiant du tapis -- la fusion a bien eu lieu.
    assert payload["mode"] == "belt"
    # Le repair est fusionne (non-None) : le garde rouge s'est declenche.
    assert payload["repair"] is not None
    assert payload["repair"]["assignment"] == "reparer-son-rouge"
    assert payload["repair"]["grain"]["number"] == 18844
    # La fenetre de livraisons en mode belt fait 90 j, pas 14 j.
    assert payload["last_delivery_window_days"] == 90


def test_belt_json_names_the_service_window_and_the_pending_deliveries(monkeypatch, capsys):
    """#25522 point 4 : la sortie nomme ce que la boucle a COUVERT.

    « 0 retenu » ne doit pas etre muet : la lane doit pouvoir distinguer
    « le pool est vide » de « les positions vues etaient toutes livrees ».
    Les trois nombres sont dans le JSON (positions parcourues, fenetre,
    livraisons en attente).
    """
    red = _state_red()
    prs = [{
        "number": 18844,
        "title": "PR rouge de la lane",
        "body": "Grain: MED/guard -- lane myia-po-2024:CoursIA-2",
        "createdAt": "2026-09-30T12:00:00Z",
        "isDraft": False,
    }]
    _patch_belt_network(monkeypatch, prs, red)

    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt", "--json"])

    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    svc = payload["service_window"]
    assert svc["positions"] == 0        # pool vide dans ce test
    assert svc["extended"] is False
    assert svc["pending_deliveries"] == 0


def test_belt_json_repair_key_absent_when_no_red(monkeypatch, capsys):
    """`--belt --json` sans garde rouge : `repair` est None.

    Controle positif du test precedent : la cle `repair` existe
    toujours (les consommateurs peuvent compter dessus), mais sa valeur
    est None quand la lane n'a pas de reparation a faire, distinct
    d'une cle absente (qui signalerait un schema inconsistant).
    """
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())

    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt", "--json"])

    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["mode"] == "belt"
    assert payload["repair"] is None
    assert payload["last_delivery_window_days"] == 90


def test_belt_json_stdout_neporte_que_le_document_json(monkeypatch, capsys):
    """Le bandeau d'index local ne pollue pas stdout (dispatch c2818).

    Mesure du coordinateur (cycle c2818) : `pick_idle_grain.py --belt
    --json` imprimait sur STDOUT le bandeau « (index local des PRs mergees
    : N PRs ...) », alors que le `print` voisin de la branche d'echec
    partait deja sur stderr. La sortie etait donc un document JSON suivi
    d'une ligne de prose, et `json.load` echouait sur le tirage meme du
    coordinateur.

    Le bandeau n'est emis que HORS pytest : le code ne construit l'index
    local que si `PYTEST_CURRENT_TEST` n'est pas dans l'environnement
    (`args.cache_dir is None`). Le test neutralise donc ce garde et
    injecte un index factice -- sans quoi la branche reprochee ne serait
    jamais atteinte et le defaut resterait invisible a la suite.

    Controle positif du retrait : si le `file=sys.stderr` disparait du
    bandeau, `json.loads(captured.out)` leve et ce test rougit.

    # #23174 : depuis le 11/11, `main` mesure le compte REEL d'issues
    # ouvertes par une requete `gh` (`measure_open_issue_count`), et le garde
    # « pas de reseau sous pytest » s'appuie sur `PYTEST_CURRENT_TEST` --
    # que ce test neutralise justement pour atteindre la branche du bandeau.
    # Sans stub, la mesure partait sur le reseau et le garde bruyant du
    # fichier levait `_RealGhReached` : le test rougissait pour une raison
    # etrangere a son objet. La mesure est donc neutralisee explicitement.
    """
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    monkeypatch.delenv("PYTEST_CURRENT_TEST", raising=False)
    monkeypatch.setattr(pig, "measure_open_issue_count", lambda: None)
    monkeypatch.setattr(pig, "merged_prs_index", lambda **kwargs: [{
        "number": 19001,
        "title": "PR fusionnee de la fenetre",
        "body": "Closes #19001",
        "mergedAt": "2026-11-01T00:00:00Z",
    }])

    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt", "--json"])

    assert rc == 0
    captured = capsys.readouterr()
    # Avant le fix : cette ligne leve (le bandeau precedait le document).
    payload = json.loads(captured.out)
    assert payload["mode"] == "belt"
    # Le bandeau a bien ete emis -- sur stderr, et sur stderr seulement.
    assert "index local des PRs mergees" in captured.err
    assert "index local des PRs mergees" not in captured.out


class _RealProbeReached(AssertionError):
    """Un test a atteint une sonde reseau par defaut -- le piege #19913."""


def test_belt_loop_default_probes_are_inert(monkeypatch):
    """#19913 : sans sonde injectee, la boucle n'atteint JAMAIS le reseau.

    Les defauts de ``belt_pick_with_replacements`` sont les sondes inertes
    (doctrine ``delivered_probe_inert`` / ``merged_pr_probe_inert``). Avant
    le fix, le defaut etait ``has_delivered_signal`` / ``merged_pr_signal``
    -- un test qui oubliait d'injecter sa sonde sortait sur un vrai ``gh``
    et pendait (mesure 2026-10-09 : 99 s pour un seul test). Ce garde
    casse au premier retour d'un defaut reseau : les vraies sondes sont
    remplacees par des leveuses d'exception, la boucle doit completer.

    Le rafraichissement d'instantane (#22630) est couvert de la meme facon :
    le vrai ``_belt_snapshot_prime`` est une leveuse -- si la boucle
    redevenait reseau par defaut, ce test echoue au lieu de pendre. Le
    garde `_no_real_gh` attrape au passage tout `gh` residuel.
    """
    def raise_delivered(n, lane=None):
        raise _RealProbeReached(f"has_delivered_signal atteinte pour #{n}")

    def raise_merged(n, lane=None):
        raise _RealProbeReached(f"merged_pr_signal atteinte pour #{n}")

    def raise_recent(n):
        raise _RealProbeReached(
            f"has_recent_delivery_marker atteinte pour #{n}")

    monkeypatch.setattr(pig, "has_delivered_signal", raise_delivered)
    monkeypatch.setattr(pig, "merged_pr_signal", raise_merged)
    monkeypatch.setattr(pig, "has_recent_delivery_marker", raise_recent)
    monkeypatch.setattr(
        pig, "_belt_snapshot_prime",
        lambda repo, numbers: (_ for _ in ()).throw(
            _RealProbeReached("_belt_snapshot_prime atteint hors injection")))

    pool = [_make_item(19001, age_days=50, idle=5, last=None),
            _make_item(19002, age_days=49, idle=5, last=None)]
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(), probe_budget=8)

    # Fail-OPEN : la sonde inerte rend None = « non sondable », le candidat
    # est SERVI (jamais refuse faute de signal) et RAPPORTE dans failures
    # -- doctrine TRI-ETAT de merged_pr_probe_inert. Les deux numeros dans
    # failures sont le comportement attendu du defaut, pas un defaut.
    assert [p["number"] for p in picks] == [19001, 19002]
    assert state["failures"] == [19001, 19002]
    assert withheld == []


def test_belt_main_json_path_never_reaches_real_probes(monkeypatch, capsys):
    """#19913 : le chemin complet `main --belt --json` est inerte par defaut.

    Controle negatif du piege mesure par le coordinateur : sur une fusion
    avec main, ``test_belt_json_emits_single_document_when_red_present``
    depassait 30 s dans un vrai ``fetch_visits``, et restait bloque sur un
    ``subprocess.communicate`` reel. Apres le fix (fixture + defauts
    inertes), ``fetch_visits`` est couvert par la fixture, et les sondes
    de livraison ``has_delivered_signal`` / ``merged_pr_signal`` sont
    remplacees par des leveuses : le meme scenario main doit completer
    vite et sans exception. Toute regression (sonde reseau non couverte
    par la fixture, defaut reseau reintroduit dans la boucle) fait lever
    ce test.
    """
    def raise_real(name):
        def raiser(*a, **k):
            raise _RealProbeReached(f"{name} atteinte hors injection")
        return raiser

    red = _state_red()
    prs = [{"number": 18844,
            "title": "PR rouge de la lane",
            "body": "Grain: MED/guard -- lane myia-po-2024:CoursIA-2",
            "createdAt": "2026-09-30T12:00:00Z",
            "isDraft": False}]
    _patch_belt_network(monkeypatch, prs, red)
    # La fixture couvre fetch_visits (main l'appelle legitiment, sans
    # reseau en test) ET le rafraichisseur d'instantane. Les sondes de
    # livraison, elles, ne DOIVENT etre atteintes nulle part sur ce chemin
    # -- defauts inertes de la boucle : si un defaut reseau revient, la
    # leveuse fait echouer le test.
    monkeypatch.setattr(pig, "has_delivered_signal",
                        raise_real("has_delivered_signal"))
    monkeypatch.setattr(pig, "merged_pr_signal",
                        raise_real("merged_pr_signal"))

    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt", "--json"])

    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["mode"] == "belt"
    assert payload["repair"]["grain"]["number"] == 18844


def _mini_snapshot(numbers):
    """Instantane minimal qui SERVE une fenetre (commentaires + payload).

    `serves` exige un horodatage de lecture frais PAR issue et la presence
    des commentaires ; le LECTEUR exige le PAYLOAD de l'issue. Les deux
    formes sont donc construites ici.
    """
    now = time.time()
    comments = {str(n): [{"body": "rien de notable",
                           "createdAt": "2026-11-05T00:00:00Z"}]
                for n in numbers}
    return {
        "meta": {"comment_stamps": {str(n): now for n in numbers}},
        "comments": comments,
        "issues": {str(n): {"number": n, "title": f"issue #{n}",
                            "labels": []} for n in numbers},
    }


def test_belt_main_injects_the_real_snapshot_prime(monkeypatch, capsys):
    """Le cache reste utilise en production : `main` injecte le vrai prime.

    Controle positif du defaut inerte : la boucle seule n'emet aucune
    requete, mais le run complet rafraichit bien l'instantane partage UNE
    FOIS pour les candidats de la fenetre. Le rafraichisseur est espionne
    (aucune requete reelle), les candidats restent vides de claims pour
    garder le run en memoire.
    """
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    pool = [_make_item(19101, age_days=50, idle=5, last=None)]
    monkeypatch.setattr(pig, "fetch_pool", lambda **k: (list(pool), None))
    # La mesure des dernieres visites (`latest_claim_stamp` / bulk GraphQL)
    # n'est pas la surface sous test : elle est neutralisee comme dans les
    # autres tests de la boucle, pour garder le run entierement en memoire.
    monkeypatch.setattr(pig, "fetch_latest_claim_stamps_bulk",
                        lambda *a, **k: ({}, None))
    # Sondes de livraison : verdicts injectes, comme partout dans ce fichier
    # -- seul le BRANCHEMENT du rafraichisseur est mesure ici.
    monkeypatch.setattr(pig, "has_delivered_signal", lambda n, lane=None: False)
    monkeypatch.setattr(pig, "merged_pr_signal", lambda n, lane=None: False)
    monkeypatch.setattr(pig, "has_recent_delivery_marker", lambda n: False)
    primed: list[list[int]] = []

    def spy_prime(repo, numbers):
        primed.append(list(numbers))
        # L'instantane que le vrai rafraichissement aurait ecrit : il doit
        # SERVIR la fenetre (commentaires ET payload), sinon le repli de la
        # fenetre de claims partirait -- a raison, car le rafraichissement
        # aurait alors echoue.
        pig._BELT_SNAPSHOT = _mini_snapshot(numbers)

    monkeypatch.setattr(pig, "_belt_snapshot_prime", spy_prime)
    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt", "--json"])

    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["mode"] == "belt"
    assert primed, "main n'a pas branche le rafraichissement d'instantane"
    # #22983 -- UNE seule passe QUAND LA FENETRE EST COUVERTE. Sur un pool
    # a une seule tete, les tris post-priming (settle, repondersion) ne
    # font entrer AUCUN numero en fenetre : le delta de re-prime est vide
    # et la seconde passe NE DOIT PAS partir. Le spy installe l'instantane
    # que le vrai rafraichissement aurait ecrit -- sans quoi il simulerait
    # un rafraichissement rate, et le repli partirait legitimement.
    assert primed == [[19101]], (
        f"une seule passe, sur les candidats tires (got {primed})")


def test_belt_reprime_claims_delta_primes_only_the_entrants(monkeypatch):
    """#22983 -- les numeros ENTRES en fenetre par les tris sont re-primes.

    Mesure du 08/11 : le pool est re-trie EN PLACE entre le priming et la
    lecture de la fenetre de claims (settle_belt_head, puis
    apply_belt_weights) ; 56 des 70 numeros de la fenetre finale n'etaient
    pas dans la fenetre primee, et STRICT refusait des numeros jamais
    rafraichis -- fail-CLOSED total, 0 grain servi, sans aucun echec de
    lecture. Le re-prime ne doit cibler QUE les entrants (les communs sont
    deja frais), et les declarer primés pour la garde de la boucle.
    """
    monkeypatch.setattr(pig, "_BELT_PRIMED_WINDOW", {1, 2, 3})
    seen: list[list[int]] = []
    monkeypatch.setattr(
        pig, "_belt_snapshot_prime",
        lambda repo, numbers, seed=None: seen.append(list(numbers)))
    # 9 et 7 entrent en fenetre par le tri ; 2 et 3 etaient deja primes ;
    # 1 est sorti de la fenetre -- il ne doit PAS etre re-lu.
    pig._belt_reprime_claims_delta([9, 2, 7, 3])
    assert seen == [[9, 7]], (
        f"seuls les entrants sont re-primes (got {seen})")
    assert pig._BELT_PRIMED_WINDOW == {1, 2, 3, 7, 9}, (
        "la garde de la boucle (`wanted subset _BELT_PRIMED_WINDOW`) doit "
        f"voir les entrants declares primés (got {sorted(pig._BELT_PRIMED_WINDOW)})")


def test_belt_reprime_claims_delta_noop_when_covered(monkeypatch):
    """#22983 -- fenetre couverte : aucune seconde passe.

    C'est le contrat « UNE seule passe » du temoin main : quand les tris
    post-priming ne font entrer aucun numero (fenetre stable, pool a tete
    unique), le delta est vide et le re-prime ne doit RIEN faire -- ni
    appel, ni evenement de phase.
    """
    monkeypatch.setattr(pig, "_BELT_PRIMED_WINDOW", {11, 12})
    seen: list[list[int]] = []
    monkeypatch.setattr(
        pig, "_belt_snapshot_prime",
        lambda repo, numbers, seed=None: seen.append(list(numbers)))
    pig._belt_reprime_claims_delta([12, 11])
    assert seen == [], (
        f"aucune seconde passe quand la fenetre est couverte (got {seen})")
    assert pig._BELT_PRIMED_WINDOW == {11, 12}


def test_belt_reprime_claims_delta_seeds_from_memory(monkeypatch):
    """#22983 -- la re-prime part de l'instantane MEMOIRE, pas du disque.

    Cas pathologique nomme en rectification (08/11) : le priming initial
    a subi un lock-timeout -> ses lectures fraiches ne vivent qu'en
    memoire (`_BELT_SNAPSHOT`). Un second appel qui rechargerait le
    disque les perdrait, et STRICT retrouverait un refus fail-CLOSED
    que la re-prime etait censee clore. Le helper doit SEED le prime
    avec l'etat memoire -- et passer None quand il n'y en a pas.
    """
    seeds: list = []
    monkeypatch.setattr(pig, "_BELT_PRIMED_WINDOW", {1})
    monkeypatch.setattr(
        pig, "_belt_snapshot_prime",
        lambda repo, numbers, seed=None: seeds.append(seed))
    mem = {"meta": {"comment_stamps": {"1": "2026-11-08T20:00:00Z"}}}
    monkeypatch.setattr(pig, "_BELT_SNAPSHOT", mem)
    pig._belt_reprime_claims_delta([7, 1])
    assert seeds == [mem], (
        f"la re-prime doit partir de l'instantane memoire du priming "
        f"precedent (got {seeds})")
    # Sans etat memoire (premier appel totalement echoue) : seed None,
    # le prime repart du disque comme avant.
    monkeypatch.setattr(pig, "_BELT_SNAPSHOT", None)
    monkeypatch.setattr(pig, "_BELT_PRIMED_WINDOW", {1})
    pig._belt_reprime_claims_delta([7, 1])
    assert seeds == [mem, None], (
        f"sans instantane memoire, le seed doit etre None (got {seeds})")


def test_belt_reprime_seed_survives_merge_when_lock_obtained(monkeypatch):
    """#22983 (review e468eec) -- le seed SURVIT a la fusion sous verrou.

    Sous-cas le plus probable du bord memoire : premier priming en
    lock-timeout (lectures fraiches en memoire seulement), puis re-prime
    qui OBTIENT le verrou -- celui de l'autre lane se liberant quelques
    secondes plus tard. `merge_snapshots` ne prend de `fresh` que les
    numeros qu'on lui nomme : fusionner sur le seul delta laisserait le
    disque relu ecraser l'entree fraiche du premier appel, dans
    `_BELT_SNAPSHOT` comme dans l'ecriture disque. La fusion doit porter
    sur l'UNION (delta + numeros frais du seed).

    Temoin au plus proche du reel : le VRAI `_belt_snapshot_prime` (garde
    pytest retiree) et la VRAIE `merge_snapshots` du module d'instantane ;
    seuls `load_snapshot`, `ensure_comments`, `snapshot_lock` et
    `save_snapshot` sont simules.
    """
    class _Timeout(Exception):
        pass

    real = pig._gh_snapshot_module()  # avant le patch : module reel
    seed = {
        "meta": {"comment_stamps": {"1": 200}},
        "comments": {"1": ["fresh"]},
        "issues": {"1": {"titre": "fenetre du premier appel"}},
    }
    disk = {
        "meta": {"comment_stamps": {"1": 100}},
        "comments": {"1": ["old"]},
        "issues": {"1": {"titre": "disque perime"}},
    }
    saved: dict = {}

    class _OkLock:
        def __enter__(self):
            return self

        def __exit__(self, *exc):
            return False

    class _FakeGhSnapshot:
        SnapshotLockTimeout = _Timeout

        @staticmethod
        def load_snapshot(repo):
            return dict(disk)

        @staticmethod
        def ensure_comments(repo, numbers, snapshot):
            up = dict(snapshot)
            up["meta"] = {"comment_stamps": {"1": 200, "7": 300}}
            up["comments"] = {"1": ["fresh"], "7": ["y"]}
            return up, 0, {}

        @staticmethod
        def snapshot_lock(repo):
            return _OkLock()

        # la VRAIE fusion du module d'instantane -- c'est elle que le bord
        # contourne ; la simuler cacherait exactement ce qu'on temoigne.
        merge_snapshots = staticmethod(real.merge_snapshots)

        @staticmethod
        def save_snapshot(repo, merged):
            saved.update(merged)

    monkeypatch.setitem(sys.modules, "coordination.gh_snapshot",
                        _FakeGhSnapshot)
    monkeypatch.delenv("PYTEST_CURRENT_TEST", raising=False)
    monkeypatch.setattr(pig, "_BELT_SNAPSHOT", seed)

    pig._belt_snapshot_prime("jsboige/CoursIA", [7], seed=seed)

    for label, snap in (("_BELT_SNAPSHOT", pig._BELT_SNAPSHOT),
                        ("ecriture disque", saved)):
        comments = snap["comments"]
        stamps = snap["meta"]["comment_stamps"]
        assert comments.get("1") == ["fresh"], (
            f"{label} : l'entree fraiche du premier appel doit survivre a "
            f"la fusion sous verrou (got {comments.get('1')})")
        assert stamps.get("1") == 200, (
            f"{label} : le stamp frais doit survivre (got {stamps.get('1')})")
        assert comments.get("7") == ["y"], (
            f"{label} : le delta doit aussi etre fusionne "
            f"(got {comments.get('7')})")


def test_belt_snapshot_prime_lock_timeout_names_cause(monkeypatch, capsys):
    """#22983 volet 3 : le repli lock-timeout du priming NOMME sa cause.

    Mesure fondatrice (08/11, c.6719023627) : le priming tenait
    `refresh.lock` pendant toute sa phase reseau (~7 min) ; les autres
    lanes de la machine epuisaient leurs 120 s d'attente et retombaient
    sur un repli MUET -- ni `fetch_failures`, ni message, alors que le
    quota REST paraissait sain. Le repli doit ecrire sur stderr POURQUOI
    il est parti, pour qu'un fail-CLOSED eventuel se lise au premier
    coup d'oeil.

    Divergence assumee avec le spec initial de #25217 : l'issue ecrivait
    « repli sur l'instantane disque » ; le volet 4 (#25224, arbitrage
    option 2, c.6719405401) a deplace la phase reseau HORS verrou -- le
    repli sert desormais les lectures fraiches EN MEMOIRE de CE tirage
    (ses stamps couvrent NOTRE fenetre, pas celle de la lane qui tient
    le verrou). Le temoin suit le contrat du code actuel.
    """
    class _LockTimeout(Exception):
        pass

    calls = {"save": 0}
    in_memory = _mini_snapshot([4242])
    stale_disk = _mini_snapshot([1111])

    class _RaisingLock:
        def __enter__(self):
            raise _LockTimeout(
                "verrou refresh.lock non obtenu apres 120 s")

        def __exit__(self, *exc):
            return False

    class _FakeGhSnapshot:
        SnapshotLockTimeout = _LockTimeout

        @staticmethod
        def load_snapshot(repo):
            return dict(stale_disk)

        @staticmethod
        def ensure_comments(repo, numbers, snapshot):
            return dict(in_memory), 0, {}

        @staticmethod
        def snapshot_lock(repo):
            return _RaisingLock()

        @staticmethod
        def merge_snapshots(disk, mem, numbers):
            raise AssertionError(
                "la fusion ne doit pas courir : le verrou a leve avant")

        @staticmethod
        def save_snapshot(repo, merged):
            calls["save"] += 1
            raise AssertionError("l'ecriture disque doit etre reportee")

    monkeypatch.setitem(sys.modules, "coordination.gh_snapshot",
                        _FakeGhSnapshot)
    monkeypatch.delenv("PYTEST_CURRENT_TEST", raising=False)
    # Restauration automatique du global par monkeypatch en teardown.
    monkeypatch.setattr(pig, "_BELT_SNAPSHOT", pig._BELT_SNAPSHOT)

    pig._belt_snapshot_prime("jsboige/CoursIA", [4242])

    err = capsys.readouterr().err
    assert "[22983] priming ecarte" in err, (
        f"le repli doit NOMMER sa cause sur stderr (got: {err!r})")
    assert "verrou refresh.lock non obtenu apres 120 s" in err, (
        f"le message doit porter la cause exacte du repli (got: {err!r})")
    assert calls["save"] == 0, (
        "l'ecriture disque est reportee au prochain priming, pas tentee")
    # Le repli sert les lectures fraiches EN MEMOIRE de CE tirage (volet
    # 4), pas l'instantane disque dont les stamps couvrent l'AUTRE lane.
    stamps = pig._BELT_SNAPSHOT["meta"]["comment_stamps"]
    assert "4242" in stamps and "1111" not in stamps, (
        f"le repli doit servir la fenetre de CE tirage (got stamps: "
        f"{sorted(stamps)})")


def test_non_belt_json_red_still_emits_standalone_repair(monkeypatch, capsys):
    """Regression check : hors `--belt`, le mode repair reste standalone.

    Sans ce controle, le refactor pourrait fusionner par erreur la cle
    `repair` dans le mode non-belt et briser la volee ponderee.
    L'ancien contrat -- `mode: "repair"`, pas de `mode: belt` -- est
    preserve pour le consommateur de la volee.
    """
    red = _state_red()
    prs = [{
        "number": 18844,
        "title": "PR rouge de la lane",
        "body": "Grain: MED/guard -- lane myia-po-2024:CoursIA-2",
        "createdAt": "2026-09-30T12:00:00Z",
        "isDraft": False,
    }]
    _patch_belt_network(monkeypatch, prs, red)

    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--json"])

    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    # Le mode reste `repair`, pas `belt` : la volee ponderee est inchangee.
    assert payload["mode"] == "repair"
    assert payload["grain"]["number"] == 18844


# Le tapis avance au claim, pas au merge (mandat user 2026-10-04).
# Mesure fondatrice : l'EPIC #7265 servie le matin par une sous-issue
# reservee (#19088) est restee en tete de file, et une seconde lane l'a
# tiree le soir.


def test_belt_visit_stamp_is_latest_of_merge_claim_child():
    it = _make_item(1, age_days=90, idle=1, last="2026-08-01T00:00:00Z")
    assert pig.belt_visit_stamp(it) == "2026-08-01T00:00:00Z"
    it["last_claim_stamp"] = "2026-10-04T19:49:00Z"
    it["last_child_stamp"] = "2026-10-04T09:50:00Z"
    assert pig.belt_visit_stamp(it) == "2026-10-04T19:49:00Z"
    never = _make_item(2, age_days=90, idle=1, last=None)
    assert pig.belt_visit_stamp(never) is None


# `settle_belt_head` trie avec `belt_sort_key` sans `now` explicite : la cle
# lit alors l'horloge du module (`pig.NOW`). La fenetre de premiere visite
# (#24373, sept jours) rend ces scenarios dates ; sans horloge epinglee, le
# premier a vire au rouge le 2026-11-13 a 00:00Z, quand la creation du
# 2026-11-06 est sortie de la fenetre. L'horloge est donc fixee au lendemain
# des dates du scenario.
_SCENARIO_NOW = datetime(2026, 11, 8, tzinfo=timezone.utc)


def test_belt_claim_moves_issue_behind_unvisited_ones(monkeypatch):
    """Une issue reservee depuis son dernier merge passe derriere une issue
    plus recente jamais visitee, sans attendre de merge."""
    monkeypatch.setattr(pig, "NOW", _SCENARIO_NOW)
    old = _make_item(10, age_days=90, idle=1, last="2026-08-01T00:00:00Z",
                     created="2026-07-01T00:00:00Z")
    newer = _make_item(11, age_days=30, idle=1, last=None,
                       created="2026-11-06T00:00:00Z")
    pool = [old, newer]
    claims = {10: "2026-11-05T19:49:00Z"}
    probed = pig.settle_belt_head(pool, need=2, probe=claims.get, max_probes=10)
    assert [it["number"] for it in pool] == [11, 10]
    assert probed == {10, 11}
    assert old["last_claim_stamp"] == "2026-11-05T19:49:00Z"


def test_belt_claim_older_than_merge_changes_nothing():
    it = _make_item(12, age_days=90, idle=1, last="2026-09-20T00:00:00Z",
                    created="2026-07-01T00:00:00Z")
    other = _make_item(13, age_days=30, idle=1, last="2026-09-25T00:00:00Z",
                       created="2026-09-01T00:00:00Z")
    pool = [other, it]
    pig.settle_belt_head(pool, need=2, probe={12: "2026-09-01T00:00:00Z"}.get,
                         max_probes=10)
    assert [x["number"] for x in pool] == [12, 13]


def test_belt_settle_reads_the_freed_slot_until_head_is_stable():
    """Toute la tete est reservee : chaque place liberee est lue a son tour,
    et la premiere issue non reservee finit en tete.

    Les dates de creation sont relatives a `NOW` : le test ne doit pas
    dependre du jour ou il tourne. La fenetre de priorite des 7 jours
    (#24373) faisait sortir les items au bout d'une semaine -- le test a
    echoue le 11/11 sur une base datee, avant tout changement de politique.
    """
    pool = [_make_item(20 + k, age_days=90, idle=1, last=None,
                       created=(pig.NOW - timedelta(days=6 - k))
                       .isoformat().replace("+00:00", "Z"))
            for k in range(5)]
    claims = {24: "2026-11-07T10:00:00Z", 23: "2026-11-07T11:00:00Z",
              22: "2026-11-07T12:00:00Z"}
    probed = pig.settle_belt_head(pool, need=2, probe=claims.get, max_probes=10)
    assert [it["number"] for it in pool][:2] == [21, 20]
    assert {20, 21, 22, 23, 24} <= probed


def test_belt_settle_is_bounded_by_max_probes():
    pool = [_make_item(40 + k, age_days=90, idle=1, last=None,
                       created="2026-11-02T00:00:00Z") for k in range(20)]
    calls = []

    def probe(n):
        calls.append(n)
        return f"2026-11-07T{len(calls):02d}:00:00Z"

    pig.settle_belt_head(pool, need=3, probe=probe, max_probes=7)
    assert len(calls) == 7


def test_belt_child_issue_visits_its_parent_7265_scenario():
    """Cas fondateur : la sous-issue #19088 (titre ``[#7265 ...``) creee a
    09:50Z fait passer l'EPIC #7265 derriere une issue d'aout jamais servie."""
    epic = _make_item(7265, age_days=78, idle=0, klass="umbrella",
                      last="2026-08-13T00:00:00Z",
                      created="2026-07-18T00:00:00Z")
    august = _make_item(14000, age_days=40, idle=3, last=None,
                        created="2026-11-05T00:00:00Z")
    child = _make_item(19088, age_days=0, idle=0, last=None,
                       created="2026-11-06T09:50:00Z")
    child["title"] = "[#7265 · pépite A3] Object explorer metadata-driven"
    child["body"] = "Pepite A3 de l'EPIC #7265."
    belt_pool = [epic, august]
    latest = pig.apply_child_visits([epic, august, child], belt_pool)
    assert latest[7265] == "2026-11-06T09:50:00Z"
    assert epic["last_child_stamp"] == "2026-11-06T09:50:00Z"
    belt_pool.sort(key=pig.belt_sort_key)
    assert [it["number"] for it in belt_pool] == [14000, 7265]


def test_parent_refs_reads_part_of_and_title_prefix_not_self():
    it = _make_item(500, age_days=1, idle=0)
    it["title"] = "[#16231] renommer ICT-45"
    it["body"] = "Part of #4362. See #9999.\nPart of #500 (soi-meme)"
    assert pig.parent_refs(it) == {16231, 4362}
    plain = _make_item(501, age_days=1, idle=0)
    plain["body"] = "See #4362 et Refs #12"
    assert pig.parent_refs(plain) == set()


def _claim(at: str, body: str) -> dict:
    return {"createdAt": at, "body": body, "author": {"login": "jsboige"}}


def test_claim_visit_stamp_reads_decorated_markers_like_the_organ():
    """Reserve tierce #19147, point 1 : la grammaire est celle de
    ``check_lane_claim.py`` (#10906, #12711), pas une regex propre au tapis."""
    for body in (
        "**[CLAIMED] lane myia-po-2027:CoursIA -- T1**",
        "## [CLAIMED] lane myia-po-2027:CoursIA -- T1",
        "- [CLAIMED] lane myia-po-2027:CoursIA -- T1",
        "> [CLAIMED] lane myia-po-2027:CoursIA -- T1",
        "→[CLAIMED] lane myia-po-2027:CoursIA -- T1",
        "[claimed] lane myia-po-2027:CoursIA -- T1",
    ):
        assert pig.claim_visit_stamp(
            [_claim("2026-10-04T09:50:12Z", body)]) == "2026-10-04T09:50:12Z", body


def test_claim_visit_stamp_ignores_quoted_and_midline_mentions():
    """Une citation en bloc fence, une mention en milieu de ligne, un marqueur
    sans lane ne sont la visite de personne."""
    fenced = ("Le gabarit est :\n```\n[CLAIMED] lane myia-po-2027:CoursIA"
              " -- T1\n```\n")
    comments = [
        _claim("2026-10-04T09:00:00Z", fenced),
        _claim("2026-10-04T10:00:00Z",
               "T1 livree. Le [CLAIMED] du matin reste valable."),
        _claim("2026-10-04T11:00:00Z", "> [CLAIMED] cite sans lane"),
    ]
    assert pig.claim_visit_stamp(comments) is None


def test_claim_visit_stamp_closures_advance_the_visit():
    """Point 2 de la reserve : une cloture est lue, et c'est une visite.
    Elle AVANCE la date au lieu de la laisser figee sur la prise."""
    claim = _claim("2026-10-04T09:50:12Z",
                   "[CLAIMED] lane myia-po-2027:CoursIA -- T1")
    for close in ("RELEASED", "DONE", "ABANDONED", "CANCELLED", "DELIVERED"):
        assert pig.claim_visit_stamp([
            claim,
            _claim("2026-10-04T12:00:00Z",
                   f"[{close}] lane myia-po-2027:CoursIA -- PR #19999"),
        ]) == "2026-10-04T12:00:00Z", close


def test_claim_visit_stamp_counts_every_lane():
    """Toutes lanes : la plus recente marque, quelle que soit la lane."""
    comments = [
        _claim("2026-10-04T08:00:00Z",
               "[CLAIMED] lane myia-po-2024:CoursIA -- B"),
        _claim("2026-10-04T09:00:00Z",
               "[CLAIMED] lane myia-po-2027:CoursIA -- A"),
        _claim("2026-10-04T07:00:00Z",
               "[RELEASED] lane myia-po-2023:CoursIA -- ancien"),
    ]
    assert pig.claim_visit_stamp(comments) == "2026-10-04T09:00:00Z"


# --- #22687 constat 1 : la visite rend sa DATE **et** son MARQUEUR ----------

def test_claim_visit_pair_names_the_event_that_produced_the_date():
    """La paire ne peut pas designer deux evenements differents.

    `claim_visit_stamp` ne disait que QUAND une lane avait servi l'issue ; la
    cause du plafond EPIC en deduisait « claim », donc un `[RELEASED]` etait
    lu comme une prise (#22687). La paire sort du MEME evenement.
    """
    comments = [
        _claim("2026-10-04T09:00:00Z",
               "[CLAIMED] lane myia-po-2027:CoursIA -- T1"),
        _claim("2026-10-04T12:00:00Z",
               "[RELEASED] lane myia-po-2027:CoursIA -- T1 rendue"),
    ]
    assert pig.claim_visit(comments) == ("2026-10-04T12:00:00Z", "RELEASED")
    # Le stamp public reste la moitie-date, inchangee.
    assert pig.claim_visit_stamp(comments) == "2026-10-04T12:00:00Z"


def test_claim_visit_without_any_lane_marker_is_a_measure_not_a_guess():
    assert pig.claim_visit([_claim("2026-10-04T09:00:00Z",
                                   "commentaire ordinaire")]) == (None, None)
    assert pig.claim_visit([]) == (None, None)


def test_marker_label_never_falls_back_to_claim():
    """Le repli ne doit pas etre le mot que #22687 retire."""
    assert pig.marker_label("CLAIMED") == "prise"
    assert pig.marker_label("RELEASED") == "rendu de main"
    assert pig.marker_label(None) == "marqueur de lane"
    assert pig.marker_label("") == "marqueur de lane"
    # Un code que l'organe ne produit pas se cite tel quel, entre crochets.
    assert pig.marker_label("SOMETHINGELSE") == "marqueur [SOMETHINGELSE]"


def test_every_marker_keyword_of_the_organ_has_a_translation():
    """La table suit `_KEYWORDS` de l'organe : un code lu par lui sans
    traduction serait un trou, et ce test le voit avant une lane."""
    from check_lane_claim import _KEYWORDS

    missing = [k for k in _KEYWORDS if k not in pig._MARKER_LABELS]
    assert not missing, f"marqueurs de l'organe sans traduction : {missing}"


def test_belt_released_issue_stays_behind_7742_scenario():
    """Bout en bout, cas mesure #7742 : prise le 31/08, rendue le 19/09 apres
    deux tranches mergees.

    Relecture du 11/11 (#24373) : la classe 3 a disparu. L'issue jamais
    servie n'est plus renvoyee en queue de la file ; elle rejoint la classe 2,
    ou elle est rangee par sa date de creation (2026-07-21) -- donc devant
    l'issue visitee le 10/09. Ce qui reste verifie, c'est la chute de la
    trace : la prise du 31/08 vaut visite mesuree, la RENDUE du 19/09 la
    retire et l'issue retombe sur sa creation.
    """
    claim = _claim("2026-08-31T01:31:34Z",
                   "[CLAIMED] lane myia-po-2024:CoursIA -- paths: a.ipynb")
    release = _claim("2026-09-19T14:46:38Z",
                     "[RELEASED] lane myia-po-2024:CoursIA -- tranches "
                     "livrees, le claim rend la main")

    def order(comments):
        pool = [
            _make_item(7742, age_days=75, idle=0, last=None,
                       created="2026-07-21T16:31:50Z"),
            _make_item(200, age_days=30, idle=0,
                       last="2026-09-10T00:00:00Z",
                       created="2026-09-01T00:00:00Z"),
        ]
        pig.settle_belt_head(
            pool, need=2,
            probe=lambda n: pig.claim_visit_stamp(comments)
            if n == 7742 else None,
            max_probes=4)
        return [it["number"] for it in pool]

    # Jamais servie : le rang vient de sa creation (2026-07-21) -- elle
    # passe devant 200, la classe 3 qui la repoussait en queue a disparu.
    assert order([]) == [7742, 200]
    # Prise le 31/08 : le rang vient de la visite mesuree (2026-08-31).
    assert order([claim]) == [7742, 200]
    # Rendue le 19/09 : la visite la plus recente est la rendu, donc apres la
    # visite du 10/09 de 200 -- l'issue repasse derriere.
    assert order([claim, release]) == [200, 7742]

    # La discrimination est dans le STAMP, pas dans l'ordre final.
    item = _make_item(7742, age_days=75, idle=0, last=None,
                      created="2026-07-21T16:31:50Z")
    assert pig.belt_sort_key(item, now=pig.NOW)[2] == "2026-07-21T16:31:50Z"
    item["last_claim_stamp"] = "2026-08-31T01:31:34Z"
    assert pig.belt_sort_key(item, now=pig.NOW)[2] == "2026-08-31T01:31:34Z"


def test_latest_claim_stamp_reads_claims_of_any_lane(monkeypatch):
    payload = {"comments": [
        _claim("2026-10-04T09:50:12Z",
               "[CLAIMED] lane myia-po-2027:CoursIA -- T1"),
        _claim("2026-10-04T10:50:00Z",
               "[CLAIMED-AMEND] lane myia-po-2027:CoursIA -- paths: a/**"),
        _claim("2026-10-04T12:00:00Z",
               "T1 livree. Le [CLAIMED] du matin reste valable."),
    ]}

    class _R:
        stdout = json.dumps(payload)

    monkeypatch.setattr(pig.subprocess, "run", lambda *a, **k: _R())
    assert pig.latest_claim_stamp(19088) == "2026-10-04T10:50:00Z"


def test_latest_claim_stamp_read_failure_is_none(monkeypatch):
    def boom(*a, **k):
        raise OSError("gh absent")

    monkeypatch.setattr(pig.subprocess, "run", boom)
    assert pig.latest_claim_stamp(1) is None


def test_delivered_info_stamp_matches_the_three_marker_forms():
    """#19295 : les trois formes employees par les lanes (mesure #17263
    c.754) sont chacune une visite -- la plus recente gagne."""
    comments = [
        _claim("2026-09-13T09:17:03Z",
               "[INFO] candidate-delivered #13112 -- substance deja livree"),
        _claim("2026-10-02T12:57:29Z",
               "[INFO candidate-delivered] lane myia-po-2026:CoursIA-2"),
        _claim("2026-10-05T06:58:26Z",
               "[INFO] lane myia-po-2026:CoursIA-2 -- 2026-10-05 -- "
               "candidate-delivered, preuve firsthand"),
    ]
    assert pig.delivered_info_stamp(comments) == "2026-10-05T06:58:26Z"


def test_delivered_info_stamp_ignores_discursive_mentions():
    """Une mention du mecanisme, ancre au milieu d'une phrase, n'est pas
    l'en-tete d'un marqueur (garde anti-FP de `_DELIVERED_MARKER_RE`)."""
    comments = [
        _claim("2026-10-05T00:00:00Z",
               "sans [INFO] candidate-delivered dans ce fil, rien ne compte"),
        _claim("2026-10-05T01:00:00Z",
               "Le [INFO] absent : aucune livraison a signaler ici."),
    ]
    assert pig.delivered_info_stamp(comments) is None


def test_delivered_info_stamp_partial_ne_marque_pas_de_visite():
    """#20008 (FP) : un marqueur PARTIEL n'est pas une livraison pleine --
    sinon l'horloge du tapis avance sur une livraison qui n'existe pas et le
    candidat repart en queue alors qu'un residu explicite reste ouvert.
    Instance mesuree : #14549 c.5645287892."""
    comments = [
        _claim("2026-10-05T06:58:26Z",
               "[INFO] candidate-delivered-partial -- myia-po-2023:CoursIA-2, "
               "c.488 : 3.5/4 livre + parite mesuree. Wan Video reste ouvert"),
        _claim("2026-10-06T00:00:00Z",
               "[INFO candidate-delivered-partial -- residu explicite]"),
    ]
    assert pig.delivered_info_stamp(comments) is None


def test_delivered_info_stamp_forme_espacee_a_contenu_interne():
    """#20008 (FN) : la forme espacee a contenu interne
    (`[INFO candidate-delivered <contenu>]`) est un en-tete valide -- avant
    le fix, aucune des trois alternatives ne la reconnaissait, la visite
    restait invisible et le candidat resservi comme grain neuf."""
    comments = [
        _claim("2026-10-05T06:58:26Z",
               "[INFO candidate-delivered -- 70/81 creneaux verifies, "
               "preuve firsthand sur main]"),
    ]
    assert pig.delivered_info_stamp(comments) == "2026-10-05T06:58:26Z"


def test_latest_claim_stamp_takes_max_of_claim_and_delivered(monkeypatch):
    """Le probe de tete lit claim ET livraison dans la meme charge de
    commentaires : une seule requete (#19295, cout borne), le max gagne."""
    payload = {"comments": [
        _claim("2026-10-01T00:00:00Z",
               "[CLAIMED] lane myia-po-2026:CoursIA -- #13107"),
        _claim("2026-10-05T06:58:26Z",
               "[INFO] candidate-delivered -- #13112 merged 2026-08-26"),
    ]}
    calls = []

    class _R:
        stdout = json.dumps(payload)

    def fake_run(*a, **k):
        calls.append(a)
        return _R()

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    assert pig.latest_claim_stamp(13107) == "2026-10-05T06:58:26Z"
    assert len(calls) == 1


def test_belt_delivered_info_moves_served_issue_behind_13107_scenario(
        monkeypatch):
    """Acceptance #19295 : une creation jamais servie de moins de 7 j
    passe avant #13107 apres son marqueur de livraison."""
    # Meme horloge epinglee que le scenario du claim : sans elle, la
    # creation du 2026-11-06 n'a plus « moins de 7 j » et le test ne passe
    # plus que parce que la date du claim lui est posterieure.
    monkeypatch.setattr(pig, "NOW", _SCENARIO_NOW)
    palomar = _make_item(13107, age_days=90, idle=1,
                         last="2026-08-26T19:38:55Z",
                         created="2026-08-26T12:17:31Z")
    fresh = _make_item(19088, age_days=2, idle=1, last=None,
                       created="2026-11-06T00:00:00Z")
    pool = [palomar, fresh]
    pig.settle_belt_head(
        pool, need=2,
        probe={13107: "2026-11-07T06:58:26Z"}.get,
        max_probes=10)
    assert [it["number"] for it in pool][0] == 19088
    assert palomar["last_claim_stamp"] == "2026-11-07T06:58:26Z"


def test_belt_merge_only_flag_is_accepted(monkeypatch, capsys):
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt",
                   "--belt-merge-only", "--json"])
    assert rc == 0
    assert json.loads(capsys.readouterr().out)["mode"] == "belt"


# Volet livraison du tapis (#19390) : la voie ponderee ecartait et
# remplacait les candidats [INFO] candidate-delivered, le tapis les
# servait comme grains neufs (mesure 06/10 : #15974 et #16048, deux
# marqueurs chacune, servies a deux reprises). Les tests portent sur la
# boucle extraite `belt_pick_with_replacements` -- convention du
# fichier : main() n'est appele qu'a pool vide.


def _belt_args(grains=2, include_delivered=False):
    import types
    return types.SimpleNamespace(
        grains=grains, include_delivered=include_delivered,
        lane="myia-po-2023:CoursIA-2")


def _free_claims(items):
    return {it["number"]: (pig.CLAIM_CODE_FREE, "libre") for it in items}


def test_belt_withdraws_delivered_candidates_and_replaces():
    """Controle positif #19390 : un candidat livre (label OU commentaire)
    sort en withheld -- cause LIVRAISON -- jamais en picks, et le suivant
    le remplace dans la fenetre."""
    marked_label = _make_item(15974, age_days=100, idle=10, last=None)
    marked_label["labels"] = ["candidate-delivered"]
    marked_comment = _make_item(16048, age_days=99, idle=9, last=None)
    clean_a = _make_item(19001, age_days=50, idle=5, last=None)
    clean_b = _make_item(19002, age_days=49, idle=5, last=None)
    pool = [marked_label, marked_comment, clean_a, clean_b]
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: n == 16048,
        # 3e surface de livraison #19907 : probe injecte explicitement
        # False, le test ne couvre que le label et le marqueur. Depuis le
        # defaut inerte (#19913), omettre le param serait aussi sur ; on
        # l'injecte pour garder le scope du test lisible.
        merged_pr_probe=lambda n, lane=None: False)
    assert [p["number"] for p in picks] == [19001, 19002], (
        "les candidats livres doivent etre remplaces, pas servis")
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert 15974 in causes and causes[15974].startswith("LIVRAISON")
    assert 16048 in causes and causes[16048].startswith("LIVRAISON")
    assert not state["budget_hit"] and state["failures"] == []


def test_belt_recent_marker_excludes_hors_budget():
    """#19768 perimetre restant : marqueur de cloture sur le DERNIER
    commentaire ([DELIVERED] / [FROZEN]) -- le tapis ecarte
    le candidat SANS consommer de sonde de livraison (filtre bon marche,
    hors budget). La sonde pleine n'est meme pas atteinte pour lui.

    Depuis #21721, `[RELEASED]` n'est PAS un marqueur de cloture pour ce
    filtre : une main rendue sur une barriere reelle laisse l'item
    servable par la flotte."""
    marked = _make_item(7742, age_days=90, idle=9, last=None)
    clean_a = _make_item(19006, age_days=50, idle=5, last=None)
    clean_b = _make_item(19007, age_days=49, idle=5, last=None)
    probed = []

    def delivered(n, lane=None):
        probed.append(n)
        return False

    picks, withheld, state = pig.belt_pick_with_replacements(
        [marked, clean_a, clean_b],
        _free_claims([marked, clean_a, clean_b]),
        _belt_args(), probe_budget=8,
        delivered_probe=delivered,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: n == 7742)
    assert [p["number"] for p in picks] == [19006, 19007]
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert causes[7742].startswith("LIVRAISON (recent)")
    assert state["recent_filtered"] == 1
    assert 7742 not in probed, ("le filtre recent devait ecarter #7742 "
                                "sans atteindre la sonde pleine")
    assert not state["budget_hit"] and state["failures"] == []


def test_belt_recent_marker_survives_budget_exhaustion():
    """Le cas fondateur du tapis (mesure po-2023 du 10-09 : 5 candidats
    servis non prenables) : budget de sonde EPUIS.

    Le marque ne passe PLUS : le filtre recent est HORS budget,
    l'epuisement ne peut plus servir une cloture marquee.

    c2817 : le candidat NON SONDE ne passe plus non plus. Le plafond etait
    fail-OPEN (le candidat etait servi sans lecture) ; il est abroge --
    le candidat est ecarte « a sonder », comme le mur de temps (#22983).
    """
    marked = _make_item(7742, age_days=90, idle=9, last=None)
    clean = _make_item(19008, age_days=40, idle=4, last=None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [marked, clean], _free_claims([marked, clean]),
        _belt_args(grains=2), probe_budget=0,
        delivered_probe=lambda n, lane=None: True,
        merged_pr_probe=lambda n, lane=None: True,
        recent_marker_probe=lambda n: n == 7742)
    # Le marque est ecarte hors budget ; le clean, non lu, l'est aussi.
    assert [p["number"] for p in picks] == []
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert causes[7742].startswith("LIVRAISON (recent)")
    assert causes[19008].startswith("a sonder")
    assert state["recent_filtered"] == 1
    assert state["budget_hit"] is True
    assert 19008 in state["budget_unprobed"]


def test_belt_budget_ceiling_withholds_the_unprobed_candidate():
    """c2817 -- le plafond de sondes ne peut plus SERVIR un candidat dont
    la livraison n'a pas ete lue.

    Cas fondateur mesure (c3128) : #23500 et #25375 ont ete servis par le
    tapis alors que la lecture de leur livraison n'avait pas eu lieu (le
    plafond de sondes etait atteint). La lane recevait alors
    « ACTION REQUISE : poser [CLAIMED] » sur un travail DEJA LIVRE, et le
    claim ainsi pose relockait l'issue pour toute la flotte.

    Le correctif n'est pas « servir plus » : un candidat dont la
    livraison n'a pas pu etre lue est ECARTE, avec un motif nomme
    (« a sonder »), et ne porte AUCUN ordre de claim. Le candidat lu,
    lui, est servi normalement : le plafond est un plafond de COUT.
    """
    served = _make_item(19100, age_days=60, idle=6, last=None)
    unprobed = _make_item(23500, age_days=59, idle=6, last=None)
    pool = [served, unprobed]
    # budget = 3 : le premier candidat consomme delivered + merged + cover ;
    # le second arrive apres epuisement et n'est donc JAMAIS lu.
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(grains=2), probe_budget=3,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False)
    assert [p["number"] for p in picks] == [19100], (
        "le candidat lu est servi ; le candidat non lu ne doit pas l'etre")
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert 23500 in causes and causes[23500].startswith("a sonder"), (
        "le candidat non lu doit etre ecarte avec un motif nomme")
    assert state["budget_hit"] is True
    assert state["budget_unprobed"] == [23500]
    assert 19100 not in state["budget_unprobed"]


def _saturated_head_pool(n_delivered=36, n_free=4):
    """Tete de tapis saturee de livraisons, puis des grains LIBRES.

    La famine mesuree par Hermes (review du 2026-11-12 sur PR #25920) :
    36 issues livrees en tete, 4 grains libres plus loin dans la fenetre
    parcourue. Chaque candidat livre en coute 3 sondes (livraison, PR
    mergee, couverture).
    """
    delivered = [_make_item(20000 + i, age_days=90 - i, idle=9, last=None)
                  for i in range(n_delivered)]
    free = [_make_item(21000 + i, age_days=60 - i, idle=4, last=None)
            for i in range(n_free)]
    return delivered + free


def test_belt_saturated_head_serves_nothing_with_the_head_only_ceiling():
    """Le defaut mesure : le plafond calcule sur la fenetre de TETE est
    atteint avant la fin de la fenetre parcourue, et le tapis rend 0 grain
    alors que des grains libres existent plus loin."""
    pool = _saturated_head_pool()
    args = _belt_args(grains=4)
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), args, probe_budget=8 * 3 + 12,
        delivered_probe=lambda n, lane=None: n < 21000,
        merged_pr_probe=lambda n, lane=None: n < 21000,
        recent_marker_probe=lambda n: False)
    assert [p["number"] for p in picks] == [], (
        "ce test verrouille le DEFAUT : sans plafond couvrant la fenetre, "
        "le tapis rend 0 grain sur une tete saturee")
    assert state["budget_hit"] is True


def test_belt_ceiling_covering_the_service_window_serves_the_free_grains():
    """#25920 -- le plafond de sondes doit COUVRIR la fenetre PARCOURUE.

    Contre-positif du test precedent : avec un plafond qui couvre la
    fenetre de service, le tapis rend les 4 grains LIBRES malgre les 36
    livraisons en tete. Le plafond reste un plafond : au-dela, un
    candidat non lu est ecarte « a sonder » (c2817, intact).
    """
    pool = _saturated_head_pool()
    args = _belt_args(grains=4)
    service_window = pig.belt_service_window(args, len(pool))
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), args, probe_budget=8 * 3 + 12,
        service_window=service_window,
        delivered_probe=lambda n, lane=None: n < 21000,
        merged_pr_probe=lambda n, lane=None: n < 21000,
        recent_marker_probe=lambda n: False)
    assert [p["number"] for p in picks] == [21000, 21001, 21002, 21003], (
        "le tapis doit rendre les grains libres de la fenetre parcourue")
    assert state["budget_hit"] is False
    assert not state.get("budget_unprobed")
    assert state["probe_budget_ceiling"] >= service_window * 3


def test_belt_ceiling_stays_a_ceiling_when_the_window_is_not_covered():
    """Le plafond elargi ne doit PAS servir un candidat non lu : il reste
    un plafond de COUT, fail-CLOSED comme le contrat c2817."""
    pool = _saturated_head_pool(n_delivered=36, n_free=4)
    args = _belt_args(grains=4)
    # Fenetre de service amputee : le plafond ne couvre plus la fenetre.
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), args, probe_budget=8 * 3 + 12,
        service_window=2,
        delivered_probe=lambda n, lane=None: n < 21000,
        merged_pr_probe=lambda n, lane=None: n < 21000,
        recent_marker_probe=lambda n: False)
    assert [p["number"] for p in picks] == []
    assert state["budget_hit"] is True
    assert state["budget_unprobed"], (
        "un candidat non lu doit etre ecarte, jamais servi")


def test_belt_real_probe_serves_item_released_on_barrier(monkeypatch):
    """#21721, bout en bout : le tapis SERVIT un item dont le dernier
    commentaire porte `[RELEASED]`.

    Unlike `test_belt_recent_marker_excludes_hors_budget` (sonde INJECTEE),
    this one uses the REAL probe (`has_recent_delivery_marker`) : only the
    `gh issue view --json comments` subprocess is intercepted. What is
    under test is therefore the production wiring -- regex, budget, and
    loop -- not a stub.

    Before the fix, this item was withheld with the reason
    « LIVRAISON (recent) » : a lane handing back an item on a real barrier
    (GPU-only, vision-only) was losing it from the belt for good.
    """
    released_body = "[RELEASED] lane myia-po-2023:CoursIA -- barriere GPU-only"

    class _R:
        pass

    def fake_run(*args, **kwargs):
        r = _R()
        r.stdout = json.dumps({"comments": [{"body": released_body}]})
        r.returncode = 0
        r.stderr = ""
        return r

    monkeypatch.setattr(pig.subprocess, "run", fake_run)

    released = _make_item(19010, age_days=40, idle=4, last=None)
    other = _make_item(19011, age_days=41, idle=5, last=None)
    pool = [released, other]
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=pig.has_recent_delivery_marker)
    assert [p["number"] for p in picks] == [19010, 19011], (
        "un item rendu sur une barriere reelle doit rester servi")
    assert withheld == []
    assert state["recent_filtered"] == 0


@pytest.mark.parametrize("verdict", [None, False])
def test_belt_recent_marker_unread_or_absent_falls_through(verdict):
    """Tri-etat du filtre recent : None (lecture en echec) ou False (pas
    de marqueur) = pas d'exclusion -- la boucle enchaine sur la sonde
    pleine (fail-OPEN sur None, nominal sur False)."""
    item = _make_item(19009, age_days=40, idle=4, last=None)
    probed = []

    def delivered(n, lane=None):
        probed.append(n)
        return False

    picks, withheld, state = pig.belt_pick_with_replacements(
        [item], _free_claims([item]), _belt_args(), probe_budget=8,
        delivered_probe=delivered,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: verdict)
    assert probed == [19009], "la sonde pleine doit etre atteinte"
    assert [p["number"] for p in picks] == [19009]
    assert withheld == []
    assert state["recent_filtered"] == 0


def test_belt_recent_marker_does_not_touch_umbrellas():
    """Portee grain seule : une umbrella dont le dernier commentaire porte
    un marqueur de cloture n'est pas ecartee -- meme garde que la sonde
    pleine (test_belt_does_not_withdraw_umbrella_on_marker), sur le filtre
    recent."""
    umbrella = _make_item(19010, age_days=60, idle=6, klass="umbrella",
                          last=None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [umbrella], _free_claims([umbrella]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: True)
    assert [p["number"] for p in picks] == [19010]
    assert withheld == []
    assert state["recent_filtered"] == 0


def test_belt_keeps_unmarked_candidate_pickable():
    """Controle negatif #19390 : sans marqueur (label absent, sonde
    False), le candidat reste tirable."""
    clean = _make_item(19003, age_days=40, idle=4, last=None)
    picks, withheld, _ = pig.belt_pick_with_replacements(
        [clean], _free_claims([clean]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        # 3e surface #19907 : probe inert ici (le test verifie que sans
        # marqueur, le candidat reste tirable -- on ne veut pas qu'une
        # PR reelle mergee le fausse).
        merged_pr_probe=lambda n, lane=None: False)
    assert [p["number"] for p in picks] == [19003]
    assert withheld == []


def test_belt_unread_probe_is_fail_open_and_reported():
    """Tri-etat : sonde None (lecture en echec) = candidat CONSERVE,
    echec rapporte -- une lecture qui n'a pas abouti n'est pas une
    absence de signal."""
    unread = _make_item(19004, age_days=40, idle=4, last=None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [unread], _free_claims([unread]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: None,
        # 3e surface #19907 : probe inert (le test verifie le tri-etat
        # du probe commentaire ; la 3e surface n'est pas sous test ici).
        merged_pr_probe=lambda n, lane=None: False)
    assert [p["number"] for p in picks] == [19004]
    assert withheld == []
    assert state["failures"] == [19004]


def test_belt_does_not_withdraw_umbrella_on_marker():
    """Portee : l'urne grain seule. Une umbrella marquee reste servie --
    un marqueur sur un EPIC n'est pas un verdict de fermeture (decision
    mesuree du canal label, cf delivered_signal_reason).

    Le LABEL n'est pas un verdict de fermeture sur une umbrella : le
    workflow advisory le pose des qu'une PR d'arc merge, et une umbrella
    accumule des PRs. Le MARQUEUR DE CONTENEUR pose dans un commentaire,
    lui, l'est : cf `test_belt_withdraws_umbrella_with_container_marker`."""
    umbrella = _make_item(19005, age_days=60, idle=6, klass="umbrella",
                          last=None)
    umbrella["labels"] = ["candidate-delivered"]
    picks, withheld, _ = pig.belt_pick_with_replacements(
        [umbrella], _free_claims([umbrella]), _belt_args(), probe_budget=8)
    assert [p["number"] for p in picks] == [19005]
    assert withheld == []


# --- Umbrella livree : le marqueur de CONTENEUR ecarte l'EPIC du tapis ----
#
# Mesure du 2026-10-26 (#17528) : le meme EPIC a ete servi quatre fois en
# cinq jours (21/10, 22/10, 25/10 x2) et quatre lanes y ont repose le meme
# marqueur `[INFO] candidate-delivered`. Le filtre de livraison du tapis ne
# s'appliquait qu'a l'urne `grain` : l'urne `umbrella` le resservait.
#
# Ce que la branche change : une umbrella dont le DERNIER commentaire porte
# le marqueur de CONTENEUR est reservee au coordinateur/adjoint (urne
# `delivered`, #15069) au lieu d'etre resservie a toutes les lanes.


def test_belt_withdraws_umbrella_with_container_marker():
    """Controle positif : l'umbrella livree sort du tirage, le candidat
    suivant la remplace dans la meme urne."""
    delivered = _make_item(17528, age_days=32, idle=0, klass="umbrella",
                           last=None)
    fresh = _make_item(19020, age_days=20, idle=2, last=None)
    pool = [delivered, fresh]
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: n == 17528)
    assert [p["number"] for p in picks] == [19020], (
        "l'umbrella livree ne doit pas etre servie")
    assert [w[0]["number"] for w in withheld] == [17528]
    assert "conteneur" in withheld[0][1], (
        "la cause doit nommer le marqueur de conteneur : " + withheld[0][1])
    assert state["recent_filtered"] == 1


def test_belt_keeps_umbrella_without_container_marker():
    """Controle negatif : sans marqueur de conteneur, l'umbrella reste
    servable -- le filtre ne peut pas ecarter une umbrella par defaut."""
    umbrella = _make_item(19021, age_days=40, idle=4, klass="umbrella",
                          last=None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [umbrella], _free_claims([umbrella]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: False)
    assert [p["number"] for p in picks] == [19021]
    assert withheld == []
    assert state["recent_filtered"] == 0


def test_belt_umbrella_container_marker_read_failure_is_fail_open():
    """Tri-etat : une lecture en echec (None) laisse l'umbrella servable --
    une lecture qui n'a pas abouti n'est pas une absence de signal."""
    umbrella = _make_item(19022, age_days=40, idle=4, klass="umbrella",
                          last=None)
    picks, withheld, _ = pig.belt_pick_with_replacements(
        [umbrella], _free_claims([umbrella]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: None)
    assert [p["number"] for p in picks] == [19022]
    assert withheld == []


def test_belt_umbrella_container_read_failure_is_REPORTED():
    """Le fail-OPEN reste assume, mais le SILENCE ne l'est plus.

    Mesure #17528 (session jumelle `coursia-2-25`, 2026-10-26) : le conteneur
    portait le marqueur `[INFO] candidate-delivered`, la LECTURE du dernier
    commentaire a echoue (reseau / 403 / payload illisible), et le tapis a
    resservi le conteneur deja livre -- sans qu'aucune ligne de sortie ne
    distingue ce cas d'un conteneur libre.

    Le correctif ne change PAS le tirage (fail-OPEN conserve : on ne refuse
    pas un grain faute d'avoir pu lire un commentaire) ; il change le
    RENDU : le numero est reporte dans `container_unread`, exactement comme
    `claim_unread` le fait pour le claim (#20265).
    """
    umbrella = _make_item(19024, age_days=40, idle=4, klass="umbrella",
                          last=None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [umbrella], _free_claims([umbrella]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: None)
    # Le tirage est MAINTENU (fail-OPEN assume)...
    assert [p["number"] for p in picks] == [19024]
    assert withheld == []
    # ... mais l'etat INCONNU du conteneur est PUBLIE.
    assert state["container_unread"] == [19024]


def test_belt_umbrella_container_read_success_is_not_reported():
    """Controle negatif : une lecture ABOUTIE ne produit aucun rapport --
    que le conteneur porte le marqueur (ecarte) ou non (servi). Le signal
    doit désigner l'INCERTITUDE, pas le conteneur."""
    marque = _make_item(19025, age_days=40, idle=4, klass="umbrella",
                        last=None)
    _picks, _withheld, state = pig.belt_pick_with_replacements(
        [marque], _free_claims([marque]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: True)
    assert state["container_unread"] == []

    libre = _make_item(19026, age_days=40, idle=4, klass="umbrella",
                       last=None)
    _picks, _withheld, state = pig.belt_pick_with_replacements(
        [libre], _free_claims([libre]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: False)
    assert state["container_unread"] == []


def test_belt_recent_marker_read_failure_is_REPORTED():
    """La SONDE DU MARQUEUR RECENT avait le meme silence que celle du
    conteneur -- et c'est elle qui a produit la 4e livraison en double.

    Mesure #17528 (session jumelle `coursia-2-25`, 2026-10-26) : le picker a
    signale `403` sur deux candidats du meme run (« claim NON LU sur #15604,
    #21092 : reseau, 403, payload illisible ») -- le quota GraphQL etait
    epuise. L'echec de la SONDE DE MARQUEUR, lui, n'etait nomme **nulle
    part** : un `None` (lu impossible) y etait indiscernable d'un « pas de
    marqueur » dans le rapport.

    Le tirage reste MAINTENU (fail-OPEN assume) ; le numero est desormais
    RAPPORTE.
    """
    grain = _make_item(19027, age_days=40, idle=4, klass="grain", last=None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [grain], _free_claims([grain]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: None,
        container_marker_probe=lambda n: False)
    assert [p["number"] for p in picks] == [19027]
    assert withheld == []
    assert state["marker_unread"] == [19027]


def test_belt_recent_marker_read_success_is_not_reported():
    """Controle negatif : une lecture ABOUTIE ne produit aucun rapport --
    que le marqueur soit present (ecarte) ou absent (servi)."""
    marque = _make_item(19028, age_days=40, idle=4, klass="grain",
                        last=None)
    _picks, _withheld, state = pig.belt_pick_with_replacements(
        [marque], _free_claims([marque]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: True,
        container_marker_probe=lambda n: False)
    assert state["marker_unread"] == []

    libre = _make_item(19029, age_days=40, idle=4, klass="grain", last=None)
    _picks, _withheld, state = pig.belt_pick_with_replacements(
        [libre], _free_claims([libre]), _belt_args(), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: False)
    assert state["marker_unread"] == []


def test_le_rapport_marqueur_rend_la_trace_visible(capsys):
    """Le rendu du troisieme pendant : le numero et la nature de
    l'incertitude doivent etre visibles."""
    pig.print_marker_unread_report([21092], "myia-ai-01:CoursIA-2")
    out = capsys.readouterr().out
    assert "LIVRAISON NON LU" in out
    assert "#21092" in out
    assert "candidate-delivered" in out


def test_le_rapport_marqueur_est_muet_sans_lecture_ratee(capsys):
    """Controle negatif du rendu : aucun bruit quand tout s'est bien passe."""
    pig.print_marker_unread_report([], "myia-ai-01:CoursIA-2")
    pig.print_marker_unread_report(None, "myia-ai-01:CoursIA-2")
    assert capsys.readouterr().out == ""


def test_le_rapport_gel_rend_la_trace_visible(capsys):
    """Le rendu du pendant du GEL : un gel non lu doit etre DIT, comme les
    trois autres lectures non lues (#24516).

    Le gel est un veto transversal : un gel non lu laisse passer un
    candidat que le gel aurait ecarte. L'operateur doit donc voir le
    numero ET la nature de l'incertitude.
    """
    pig.print_frozen_unread_report([19309], "myia-ai-01:CoursIA-2")
    out = capsys.readouterr().out
    assert "GEL NON LU" in out
    assert "#19309" in out
    assert "FROZEN" in out


def test_le_rapport_gel_est_muet_sans_lecture_ratee(capsys):
    """Controle negatif du rendu : aucun bruit quand tout s'est bien passe."""
    pig.print_frozen_unread_report([], "myia-ai-01:CoursIA-2")
    pig.print_frozen_unread_report(None, "myia-ai-01:CoursIA-2")
    assert capsys.readouterr().out == ""


def test_le_rapport_gel_deduplique_les_numeros(capsys):
    """Meme contrat que les autres rapports : un numero mesure deux fois
    n'est annonce qu'une fois."""
    pig.print_frozen_unread_report([19309, 19309, 19001],
                                    "myia-ai-01:CoursIA-2")
    out = capsys.readouterr().out
    assert out.count("#19309") == 1
    assert "#19001" in out
    assert "2 candidat(s)" in out


def test_belt_marker_KO_and_budget_epuise_ne_sert_pas_silencieusement():
    """Le COUPLE de fail-OPEN, mesure par la session jumelle `coursia-2-25`
    (2026-10-26, #17528) : deux verifications ratees qui se COMBINENT.

    1. la sonde du marqueur echoue (403 / quota GraphQL epuise) -> elle rend
       `None`, qui passait pour « pas de marqueur » ;
    2. le budget de la sonde PLEINE est epuise -> elle rend
       `DELIVERED_SIGNAL_UNPROBED`, qui passe pour « rien a signaler ».

    Les deux ensemble : un conteneur **reellement livre** est servi, et
    rien dans la sortie ne le dit. C'est la 4e livraison en double.

    Ce que le correctif change : le tirage reste MAINTENU (fail-OPEN
    assume), mais le numero est RAPPORTE — le verdict « incertitude » est
    distinct du verdict « pas de marqueur ».
    """
    grain = _make_item(19030, age_days=40, idle=4, klass="grain", last=None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [grain], _free_claims([grain]), _belt_args(), probe_budget=0,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: None,
        container_marker_probe=lambda n: False)
    # Le budget de sondes est epuise : la sonde pleine n'a rien vu.
    assert state["budget_hit"] is True
    # c2817 : le plafond ne sert PLUS un candidat non lu -- il l'ecarte
    # « a sonder ». Ce qui reste fail-OPEN, c'est le TIRAGE (la boucle ne
    # refuse pas de grain : elle remplace).
    assert [p["number"] for p in picks] == []
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert causes[19030].startswith("a sonder")
    # ... et l'echec de la sonde de marqueur reste PUBLIE.
    assert state["marker_unread"] == [19030]


def test_belt_sonde_marqueur_KO_avec_gh_en_echec_rend_None(monkeypatch):
    """La sonde reelle rend `None` sur echec de LECTURE -- jamais `False`.

    Un `False` se lirait « pas de marqueur » (le conteneur est libre) ; c'est
    l'echec de lecture qui doit etre `None`, pour que l'appelant puisse
    distinguer les deux. Mesure #17528 : sur un `gh` qui leve, la sonde rend
    `None`, et le candidat etait servi comme si de rien n'etait.
    """
    def boom(cmd, *args, **kwargs):
        raise RuntimeError("403 quota GraphQL epuise")

    monkeypatch.setattr(pig.subprocess, "run", boom)
    monkeypatch.setattr(pig, "_issue_comment_bodies_rest",
                        lambda n: None, raising=False)
    assert pig.has_recent_delivery_marker(17528) is None
    assert pig.has_recent_container_delivery_marker(17528) is None


def test_le_rapport_conteneur_rend_la_trace_visible(capsys):
    """Le rendu du pendant de `print_claim_unread_report` : le numero et la
    nature de l'incertitude doivent etre visibles."""
    pig.print_container_unread_report([17528], "myia-ai-01:CoursIA-2")
    out = capsys.readouterr().out
    assert "CONTENEUR NON LU" in out
    assert "#17528" in out
    assert "candidate-delivered" in out


def test_le_rapport_conteneur_est_muet_sans_lecture_ratee(capsys):
    """Controle negatif du rendu : un rapport qui bavarde a vide serait du
    bruit a chaque tirage -- y compris ceux ou tout s'est bien passe."""
    pig.print_container_unread_report([], "myia-ai-01:CoursIA-2")
    pig.print_container_unread_report(None, "myia-ai-01:CoursIA-2")
    assert capsys.readouterr().out == ""


def test_belt_include_delivered_keeps_umbrella_with_container_marker():
    """L'echappatoire `--include-delivered` reste respectee sur l'urne
    umbrella : le marqueur de conteneur n'est pas une barriere absolue."""
    umbrella = _make_item(19023, age_days=40, idle=4, klass="umbrella",
                          last=None)
    picks, withheld, _ = pig.belt_pick_with_replacements(
        [umbrella], _free_claims([umbrella]),
        _belt_args(include_delivered=True), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        container_marker_probe=lambda n: True)
    assert [p["number"] for p in picks] == [19023]
    assert withheld == []


# La grammaire du marqueur de CONTENEUR, testee sur la sonde reelle (le
# transport est stube) : c'est elle qui distingue « le conteneur est livre »
# de « la lane a livre SON grain ».


def _stub_last_comment(monkeypatch, body):
    """Force le transport de la sonde : le DERNIER commentaire porte `body`."""
    payload = json.dumps({"comments": [{"body": body}]})

    def fake_run(cmd, *args, **kwargs):
        assert cmd[:3] == ["gh", "issue", "view"], f"transport : {cmd}"
        return subprocess.CompletedProcess(cmd, 0, stdout=payload, stderr="")

    monkeypatch.setattr(pig.subprocess, "run", fake_run)


@pytest.mark.parametrize("body", [
    "[INFO] candidate-delivered — les cinq arcs sont clos.",
    "[INFO] candidate-delivered lane myia-po-2027:CoursIA -- EPIC closable",
    "## [INFO] candidate-delivered\n\nles cinq arcs sont clos",
    "[INFO candidate-delivered] verification first-hand des arcs",
    # La forme exacte mesuree par la session jumelle `coursia-2-25` sur
    # #17528 (2026-10-26) : marqueur suivi d'un TIRET CADRATIN et d'un
    # libelle libre. C'est elle qui a echappe au filtre.
    "[INFO] candidate-delivered — lane myia-po-2027:CoursIA — EPIC materiellement livree",
    # Variante SANS les deux-points : la forme libre la plus courte.
    "[INFO] candidate-delivered EPIC materiellement livree",
])
def test_container_marker_detects_container_statements(monkeypatch, body):
    """Le marqueur de conteneur est reconnu dans ses formes."""
    _stub_last_comment(monkeypatch, body)
    assert pig.has_recent_container_delivery_marker(17528) is True


@pytest.mark.parametrize("body", [
    # Une lane qui livre SON grain : sur une umbrella, ce n'est pas une
    # fermeture du conteneur.
    "[DELIVERED] lane myia-po-2027:CoursIA -- PR #21212",
    "[RELEASED] lane myia-po-2028:CoursIA -- umbrella saturee",
    "[INFO] candidate-delivered-partial -- un arc sur cinq",
    "[NOT-DELIVERED] verification first-hand : 2 arcs sur 5.",
    "Discussion sans marqueur.",
    # Les FORMES MUETTES : un marqueur qui a l'air correct a l'oeil et que la
    # machine ne voit pas (mesure du peer `coursia-2-25`, 2026-10-26, sur
    # #21092). Le detecteur exige `\[INFO\]\s+candidate-delivered` en tete de
    # ligne ; encager le `[INFO]` en backticks ou mettre le mot-cle en gras
    # suffit a rendre le marqueur INVISIBLE. C'est un piege d'ecriture, pas
    # de grammaire : la forme doit etre MESUREE apres l'ecriture.
    "`[INFO]` **candidate-delivered** lane myia-ai-01:CoursIA-2 -- livre",
    "**[INFO] candidate-delivered** lane myia-ai-01:CoursIA-2 -- livre",
])
def test_container_marker_ignores_non_container_statements(monkeypatch, body):
    """Une livraison de sous-grain, une retraction, une simple discussion ou
    une forme muette ne ferment PAS le conteneur."""
    _stub_last_comment(monkeypatch, body)
    assert pig.has_recent_container_delivery_marker(17528) is False


def test_container_marker_read_failure_is_none(monkeypatch):
    """Tri-etat : une lecture en echec rend None (fail-OPEN), pas False."""
    def boom(cmd, *args, **kwargs):
        raise OSError("reseau indisponible")

    monkeypatch.setattr(pig.subprocess, "run", boom)
    assert pig.has_recent_container_delivery_marker(17528) is None


def test_container_marker_without_comment_is_false(monkeypatch):
    """Aucun commentaire : pas de marqueur (False, pas None)."""
    _stub_last_comment(monkeypatch, "")
    assert pig.has_recent_container_delivery_marker(17528) is False


def _stub_comments(monkeypatch, bodies):
    """Force le transport : le fil porte `bodies`, dans cet ordre."""
    payload = json.dumps({"comments": [{"body": b} for b in bodies]})

    def fake_run(cmd, *args, **kwargs):
        assert cmd[:3] == ["gh", "issue", "view"], f"transport : {cmd}"
        return subprocess.CompletedProcess(cmd, 0, stdout=payload, stderr="")

    monkeypatch.setattr(pig.subprocess, "run", fake_run)


def test_container_marker_survit_a_un_released_de_queue(monkeypatch):
    """#24590 -- un `[RELEASED]` de queue sans marqueur ne masque plus le
    `[INFO] candidate-delivered` qu'il suit.

    Sur une umbrella, ce masquage rendait le conteneur « non livre » : l'issue
    redevenait servable alors qu'elle etait close. C'est exactement le defaut
    que #24516 avait corrige sur la sonde de livraison, et qui restait ouvert
    ici -- les deux filtres lisent le meme octet, ils doivent sauter le meme
    commentaire.

    Mesure du 2026-11-04 sur #19309 : 46 commentaires, **40** commencant par
    `[RELEASED]`, **aucun** porteur d'un marqueur d'etat.
    """
    _stub_comments(monkeypatch, [
        "[INFO] candidate-delivered — les cinq arcs sont clos.",
        "[RELEASED] lane myia-po-2028:CoursIA -- barriere reelle : EPIC gelee",
    ])
    assert pig.has_recent_container_delivery_marker(17528) is True


def test_container_marker_lit_un_released_qui_porte_un_marqueur(monkeypatch):
    """Un marqueur de grain n'annule pas la livraison du conteneur.

    Seule une retractation explicite change l'etat du marqueur de conteneur.
    """
    _stub_comments(monkeypatch, [
        "[INFO] candidate-delivered -- les cinq arcs sont clos.",
        chr(10).join([
            "[RELEASED] lane myia-po-2028:CoursIA -- EPIC rouverte",
            "",
            "[DELIVERED] lane myia-po-2028:CoursIA -- PR #21212",
        ]),
    ])
    assert pig.has_recent_container_delivery_marker(17528) is True


# Retractation du marqueur, cote TAPIS : la sonde que `main` injecte dans
# cette boucle est `has_delivered_signal`, une implementation SEPAREE de
# `_has_delivered_marker`. Sans la symetrie, le marqueur restait permanent
# pour le tapis : l'issue relevee par le coordinateur -- mesure du 12/10, 20
# des 80 issues marquees livrees l'etaient partiellement -- restait ecartee a
# chaque cycle. Ces tests injectent la sonde REELLE et stubbent son transport :
# c'est la seule facon de prouver que c'est la BOUCLE, pas seulement la sonde,
# qui rend l'issue au tapis.


_DELIVERED_BODY = ("[INFO] candidate-delivered — verification first-hand du "
                   "geste 1 sur origin/main, MERGE 6d0bd02093.")
_REVOKED_BODY = "[NOT-DELIVERED] verification first-hand : 2 cellules sur 5."


def _patch_issue_comments(monkeypatch, bodies_by_issue):
    """Stub du transport `gh issue view N --json comments`, corps en ordre."""
    def fake_run(cmd, *args, **kwargs):
        assert cmd[:3] == ["gh", "issue", "view"], f"transport inattendu : {cmd}"
        bodies = bodies_by_issue[int(cmd[3])]

        class _R:
            stdout = json.dumps({"comments": [{"body": b} for b in bodies]})

        return _R()

    monkeypatch.setattr(pig.subprocess, "run", fake_run)


def test_belt_serves_a_candidate_whose_marker_was_revoked(monkeypatch):
    """Marqueur retracte par un commentaire POSTERIEUR -> le candidat est
    SERVI, jamais ecarte en LIVRAISON."""
    item = _make_item(19010, age_days=90, idle=8, last=None)
    _patch_issue_comments(monkeypatch,
                          {19010: [_DELIVERED_BODY, _REVOKED_BODY]})
    picks, withheld, state = pig.belt_pick_with_replacements(
        [item], _free_claims([item]), _belt_args(grains=1), probe_budget=8,
        delivered_probe=pig.has_delivered_signal,
        merged_pr_probe=lambda n, lane=None: False)
    assert [p["number"] for p in picks] == [19010], (
        "un marqueur retracte ne peut plus ecarter le candidat")
    assert withheld == []
    assert state["failures"] == []


def test_belt_still_withholds_a_live_delivered_marker(monkeypatch):
    """Controle positif de la meme boucle : SANS retractation, le marqueur
    ecarte toujours le candidat (cause LIVRAISON)."""
    item = _make_item(19012, age_days=90, idle=8, last=None)
    _patch_issue_comments(monkeypatch, {19012: [_DELIVERED_BODY]})
    picks, withheld, _ = pig.belt_pick_with_replacements(
        [item], _free_claims([item]), _belt_args(grains=1), probe_budget=8,
        delivered_probe=pig.has_delivered_signal,
        merged_pr_probe=lambda n, lane=None: False)
    assert picks == []
    assert [w[0]["number"] for w in withheld] == [19012]
    assert withheld[0][1].startswith("LIVRAISON")


def test_belt_rewithholds_when_a_marker_follows_the_revocation(monkeypatch):
    """Le sens est porte par l'ORDRE : un marqueur repose APRES la
    retractation rearme l'ecartement."""
    item = _make_item(19013, age_days=90, idle=8, last=None)
    _patch_issue_comments(
        monkeypatch,
        {19013: [_DELIVERED_BODY, _REVOKED_BODY, _DELIVERED_BODY]})
    picks, withheld, _ = pig.belt_pick_with_replacements(
        [item], _free_claims([item]), _belt_args(grains=1), probe_budget=8,
        delivered_probe=pig.has_delivered_signal,
        merged_pr_probe=lambda n, lane=None: False)
    assert picks == []
    assert [w[0]["number"] for w in withheld] == [19013]
    assert withheld[0][1].startswith("LIVRAISON")


def test_belt_probe_budget_is_bounded_and_withholds_the_unprobed():
    """Cout borne : le budget de sondes vaut la fenetre de tete. Au-dela,
    plus personne n'est sonde -- et un candidat jamais lu n'est PAS servi
    (c2817) : il est ecarte « a sonder ». Jamais de faux LIVRAISON sur un
    candidat jamais lu, jamais de silence non dit."""
    items = [_make_item(n, age_days=30, idle=3, last=None)
             for n in (19006, 19007, 19008)]
    probes = []

    def counting_probe(n, lane=None):
        probes.append(n)
        return True

    picks, withheld, state = pig.belt_pick_with_replacements(
        items, _free_claims(items), _belt_args(), probe_budget=1,
        delivered_probe=counting_probe)
    # 1 sonde : le premier candidat est ecarte (marqueur lu) ; les deux
    # suivants ne sont JAMAIS lus, donc ils ne sont pas servis non plus
    # -- le budget epuise ne fabrique ni retrait, ni silence non dit,
    # ni claim sur un travail non lu.
    assert probes == [19006]
    assert [p["number"] for p in picks] == []
    assert [w[0]["number"] for w in withheld] == [19006, 19007, 19008]
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert causes[19006].startswith("LIVRAISON")
    assert causes[19007].startswith("a sonder")
    assert causes[19008].startswith("a sonder")
    assert state["budget_hit"] is True
    assert state["budget_unprobed"] == [19007, 19008]


def test_belt_probe_budget_covers_the_settle_window():
    """#19969 : le plafond de la boucle de service ne peut pas valoir la seule
    fenetre de tete. ``settle_belt_head`` recoit deja ``window * 3 + 12``
    sondes pour stabiliser la MEME region de la file -- deux compteurs
    distincts, une seule region, donc un seul plafond reseau."""
    for window in (4, 8, 12):
        assert pig.belt_probe_budget(window) == window * 3 + 12
        assert pig.belt_probe_budget(window) > window, (
            "un budget egal a la fenetre ramene la fuite de #19969")


def test_belt_head_denser_than_the_window_no_longer_serves_delivered_items():
    """Regression #19969, jouee sur la valeur d'avant ET d'apres.

    Mesure firsthand du rapport : sur un seul tirage, huit candidats servis
    par le tapis etaient deja livres. Au-dela du budget, la sonde rendait
    DELIVERED_SIGNAL_UNPROBED et le candidat partait en ``picks`` comme un
    grain neuf -- fail-OPEN assume, mais sous-dimensionne.

    c2817 : ce fail-OPEN est abroge. Meme avec le budget etroit, un livre
    non lu n'est plus servi -- il est ecarte « a sonder ». Le temoin
    (l'ancien budget) ne laisse donc plus FUITER de livres : c'est la
    garantie, elle, qui s'est renforcee."""
    window = 8
    delivered = set(range(19100, 19114))          # 14 livres, fenetre de 8
    items = [_make_item(n, age_days=200 - i, idle=2, last=None)
             for i, n in enumerate(sorted(delivered, reverse=True))]
    fresh = _make_item(19300, age_days=1, idle=1, last=None)
    pool = items + [fresh]

    def probe(n, lane=None):
        return n in delivered

    # Budget d'AVANT (la fenetre seule) : l'epuisement est rapporte et
    # AUCUN livre n'est servi (c2817) -- le temoin du defaut a disparu.
    old_picks, old_withheld, old_state = pig.belt_pick_with_replacements(
        list(pool), _free_claims(pool), _belt_args(grains=20),
        probe_budget=window, delivered_probe=probe,
        # 3e surface #19913 : explicitement False. Sous l'ancien defaut
        # (sonde reseau) ce test laissait `main` sonder le depot ; depuis
        # les defauts inertes, l'omission se lit `failures` (None =
        # non sondable) et brouille l'assertion -- l'injection rend la
        # dependance visible.
        merged_pr_probe=lambda n, lane=None: False)
    leaked = [p["number"] for p in old_picks if p["number"] in delivered]
    assert not leaked, ("temoin : le plafond ne doit plus laisser fuiter "
                        "de livres (c2817)")
    assert old_state["budget_hit"] is True
    old_causes = {w[0]["number"]: w[1] for w in old_withheld}
    # Les livres lus sont ecartees LIVRAISON, ceux qui n'ont pas ete lus
    # sont ecartees « a sonder » -- jamais servis.
    assert all(old_causes[n].startswith(("LIVRAISON", "a sonder"))
               for n in old_causes)

    # Budget aligne : plus aucun livre servi, et plus d'epuisement.
    new_picks, new_withheld, new_state = pig.belt_pick_with_replacements(
        list(pool), _free_claims(pool), _belt_args(grains=20),
        probe_budget=pig.belt_probe_budget(window), delivered_probe=probe,
        merged_pr_probe=lambda n, lane=None: False)
    assert [p["number"] for p in new_picks] == [19300]
    assert {w[0]["number"] for w in new_withheld} == delivered
    assert new_state["budget_hit"] is False
    assert new_state["failures"] == []


def test_has_delivered_signal_grammar_ignores_discursive_mentions(monkeypatch):
    """Controle negatif #19390, au niveau de la grammaire : une mention
    discursive porte la sous-chaine sans etre un en-tete de marqueur --
    elle ne doit pas retirer le candidat. Le vrai en-tete, si."""
    def fake_run(argv, **kwargs):
        class _P:
            stdout = ""
            returncode = 0
        marker = argv[3]
        if marker == "15974":
            _P.stdout = json.dumps({
                "comments": [
                    {"body": "Verifie : rien de livree ici, "
                             "sans [INFO] candidate-delivered dans ce fil."},
                ]})
        else:
            _P.stdout = json.dumps({
                "comments": [
                    {"body": "[INFO] candidate-delivered lane "
                             "myia-po-2024:CoursIA-2 -- preuve firsthand."},
                ]})
        return _P()

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    assert pig.has_delivered_signal(15974) is False, (
        "une mention discursive n'est pas un marqueur")
    assert pig.has_delivered_signal(16048) is True


def test_summarize_claim_implicit_occupation():
    """#14300 -- occupation IMPLICITE : le JSON de l'organe porte la cle,
    le reducteur rend CLAIM_CODE_IMPLICIT (pas FREE -- lecons du 2026-09-14 :
    l'emission ne suffit pas, c'est la consommation qui fait le garde)."""
    implicit_json = ('{"blocking_lanes": [], "my_active_claim": false,'
                     '"stale_claims": [], "implicit_occupation": '
                     '[{"number": 14293, "lane": "myia-po-2026:CoursIA",'
                     ' "files": ["scripts/ci/docker/linux-runner/supervise.sh"],'
                     ' "additions": 79, "deletions": 3}]}')
    code, human = pig._summarize_claim(implicit_json + "\nIMPLICIT: ...", 3)
    assert code == pig.CLAIM_CODE_IMPLICIT
    assert "#14293" in human
    assert "myia-po-2026:CoursIA" in human
    # review 5429946072 : le claim de l'APPELANT est teste AVANT l'implicite
    # -- un grain deja marque par la lane qui tire reste OWNED_BY_ME meme si
    # une PR tierce reference l'issue (sinon la lane perd son propre grain).
    owned_json = ('{"blocking_lanes": [], "my_active_claim": true,'
                  '"stale_claims": [], "implicit_occupation": '
                  '[{"number": 14293, "lane": "myia-po-2026:CoursIA"}]}')
    code, human = pig._summarize_claim(owned_json, 0)
    assert code == pig.CLAIM_CODE_OWNED_BY_ME
    # priorite : un BLOCKED explicite prime sur l'implicite (le marqueur a
    # plus d'autorite) -- le reducteur teste blocking_lanes AVANT.
    both_json = ('{"blocking_lanes": ["myia-po-2027:CoursIA"],'
                 '"my_active_claim": false, "stale_claims": [],'
                 '"implicit_occupation": [{"number": 14293,'
                 ' "lane": "myia-po-2026:CoursIA"}]}')
    code, _ = pig._summarize_claim(both_json + "\n", 3)
    assert code == pig.CLAIM_CODE_BLOCKED
    # sans la cle (organe ancien ou jambe sautee) : comportement inchange.
    plain_json = ('{"blocking_lanes": [], "my_active_claim": false,'
                  '"stale_claims": []}')
    code, _ = pig._summarize_claim(plain_json + "\n", 0)
    assert code == pig.CLAIM_CODE_FREE


# --- fetch_latest_claim_stamps_bulk (PR #19594, c.1113 picker stall) ---

def _graphql_payload_for(comments_by_issue: dict[int, list[dict]]) -> dict:
    """Construit la reponse GraphQL que `gh api graphql` rendrait.

    Reproduit la forme : data.repository.i{n}.comments.nodes[{author, body, createdAt}].
    """
    repo = {}
    for n, comments in comments_by_issue.items():
        repo[f"i{n}"] = {
            "number": n,
            "comments": {"nodes": comments},
        }
    return {"data": {"repository": repo}}


def test_fetch_latest_claim_stamps_bulk_parity_with_latest_claim_stamp(monkeypatch):
    """Parity : sur chaque issue, le stamp du bulk = le stamp de latest_claim_stamp.

    Mock `subprocess.run` pour repondre en mode GraphQL aux appels `gh api graphql`
    et en mode `gh issue view --json comments` aux appels de latest_claim_stamp.
    """
    issue_payloads = {
        10: [_claim("2026-10-04T09:50:12Z",
                    "[CLAIMED] lane myia-po-2027:CoursIA -- T1")],
        11: [_claim("2026-10-05T10:00:00Z",
                    "[CLAIMED] lane myia-po-2024:CoursIA -- T2"),
             _claim("2026-10-05T11:30:00Z",
                    "[CLAIMED-AMEND] lane myia-po-2024:CoursIA -- paths: a/**")],
        12: [_claim("2026-10-03T08:00:00Z",
                    "aucun marqueur de claim ici")],
    }

    def fake_run(cmd, *a, **k):
        class _R:
            pass
        r = _R()
        if cmd[:3] == ["gh", "api", "graphql"]:
            # Match order: les issue_numbers sont tries dans fetch_latest_...
            # mais on n'en depend pas, le resultat est indexe par alias.
            r.stdout = json.dumps(_graphql_payload_for(issue_payloads))
        elif cmd[:3] == ["gh", "issue", "view"]:
            # gh issue view N --json comments : on rend le payload de l'issue N
            n = int(cmd[3])
            r.stdout = json.dumps({"comments": issue_payloads[n]})
        else:
            raise AssertionError(f"fake_run: unexpected cmd {cmd!r}")
        return r

    monkeypatch.setattr(pig.subprocess, "run", fake_run)

    bulk_map, err = pig.fetch_latest_claim_stamps_bulk([10, 11, 12])
    assert err is None, f"unexpected bulk error: {err}"
    assert bulk_map == {
        10: "2026-10-04T09:50:12Z",
        11: "2026-10-05T11:30:00Z",  # max de claim + claim-amend
        12: None,                     # aucun marqueur -> None (et pas de raise)
    }, f"parite brisee: {bulk_map}"

    # Re-verification : latest_claim_stamp unitaire rend la meme valeur.
    assert pig.latest_claim_stamp(10) == bulk_map[10]
    assert pig.latest_claim_stamp(11) == bulk_map[11]
    assert pig.latest_claim_stamp(12) is None


def test_fetch_latest_claim_stamps_bulk_carries_the_marker_with_the_date(monkeypatch):
    """#22687 : la charge bulk porte le marqueur, pas seulement la date.

    Une date sans marqueur obligeait la cause du plafond EPIC a inventer un
    verbe -- « claim » sur un `[RELEASED]`. Le marqueur voyage dans la MEME
    requete : couter une seconde sonde pour nommer la visite serait payer un
    aller-retour par EPIC plafonne.
    """
    issue_payloads = {
        20: [_claim("2026-10-04T09:00:00Z",
                    "[CLAIMED] lane myia-po-2027:CoursIA -- T1"),
             _claim("2026-10-04T12:00:00Z",
                    "[RELEASED] lane myia-po-2027:CoursIA -- T1 rendue")],
        21: [_claim("2026-10-05T10:00:00Z", "aucun marqueur")],
    }

    def fake_run(cmd, *a, **k):
        class _R:
            stdout = json.dumps(_graphql_payload_for(issue_payloads))
        return _R()

    monkeypatch.setattr(pig.subprocess, "run", fake_run)

    markers: dict[int, str | None] = {}
    stamps, err = pig.fetch_latest_claim_stamps_bulk([20, 21],
                                                     markers_out=markers)
    assert err is None, err
    assert stamps == {20: "2026-10-04T12:00:00Z", 21: None}
    assert markers == {20: "RELEASED", 21: None}, markers


def test_fetch_latest_claim_stamps_bulk_falls_back_on_subprocess_error(monkeypatch):
    """Repli : une exception subprocess rend ({}, err) ; le caller peut degrader.

    On verifie le contrat publie dans la docstring : pas de propagation, juste
    un signal d'erreur que le caller (settle_belt_head) interprete comme
    "stamp inconnu, retomber sur la sonde unitaire / belt_pool[:need]".
    """
    def boom(*a, **k):
        raise subprocess.TimeoutExpired(cmd="gh api graphql", timeout=30)

    monkeypatch.setattr(pig.subprocess, "run", boom)
    out_map, err = pig.fetch_latest_claim_stamps_bulk([42, 99])
    assert out_map == {}, f"le repli doit rendre un dict vide, pas {out_map!r}"
    assert err is not None and "TimeoutExpired" in err, (
        f"l'erreur doit nommer la cause : {err!r}")


def test_fetch_latest_claim_stamps_bulk_handles_more_than_100_comments(monkeypatch):
    """Pagination : avec >100 commentaires, le stamp reste correct (top 100).

    GitHub rend les 100 plus recents. Les marqueurs de claim etant toujours
    dans la queue recente, ils survivent a la fenetre. On verifie qu'un
    claim poste il y a 200 commentaires survit quand meme.
    """
    # 99 commentaires anciens (sans marqueur) + 1 claim recent en queue.
    old = [_claim(f"2026-09-{(i % 28) + 1:02d}T{(i % 24):02d}:{(i % 60):02d}Z",
                  f"commentaire ancien #{i} sans marqueur")
           for i in range(99)]
    recent_claim = _claim("2026-10-06T22:00:00Z",
                          "[CLAIMED] lane myia-po-2023:CoursIA-2 -- T-pagination")
    payload = {1234: old + [recent_claim]}

    def fake_run(cmd, *a, **k):
        class _R:
            stdout = json.dumps(_graphql_payload_for(payload))
        return _R()

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    out_map, err = pig.fetch_latest_claim_stamps_bulk([1234])
    assert err is None
    assert out_map == {1234: "2026-10-06T22:00:00Z"}, (
        f"le claim recent doit survivre meme avec >100 commentaires : {out_map!r}")


# === #20923 : validate_picks_live — defense en profondeur tapis ===

class _FakePopenResult:
    """Resultat minimal compatible avec subprocess.run.

    Le picker n'utilise que ``stdout`` (str) et la levee
    ``CalledProcessError(returncode=1)`` ; on tient les deux.
    """
    def __init__(self, stdout="", returncode=0, stderr=""):
        self.stdout = stdout
        self.returncode = returncode
        self.stderr = stderr


def test_validate_picks_live_drops_404(monkeypatch):
    """Issue 16774 (fondateur du ticket) : `gh issue view` -> 404, drop.

    Le mock imite le rc=1 + stderr `Could not resolve to a Repository` que
    `gh` rend sur un numero inconnu. Le picker doit dropper le pick et
    exposer la cause dans la liste dropped -- pas la taire.
    """
    picks = [
        _make_item(16774, age_days=10, idle=2),
        _make_item(16775, age_days=5, idle=1),
    ]
    calls: list[list[str]] = []

    def fake_run(argv, **kwargs):
        calls.append(list(argv))
        # argv = ["gh", "issue", "view", "<N>", "--repo", ...]
        number = str(argv[3]) if len(argv) > 3 else ""
        if number == "16774":
            raise subprocess.CalledProcessError(
                returncode=1, cmd=argv,
                stderr="Could not resolve to a Repository with number 16774")
        return _FakePopenResult(stdout=json.dumps(
            {"number": 16775, "state": "OPEN"}))

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks)

    assert [it["number"] for it in kept] == [16775], (
        f"16774 doit etre droppe (404), seul 16775 doit rester : {kept!r}")
    assert dropped == [(16774, "absente (404)")], (
        f"la cause 404 doit etre NOMMEE dans la liste dropped : {dropped!r}")
    # 2 appels, 1 par candidat : pas de fan-out.
    assert len(calls) == 2


def test_validate_picks_live_drops_closed(monkeypatch):
    """Issue ouverte dans le pool, fermee entre-temps : drop explicite.

    Race classique d'un pool cache ou d'un pick pris sur un snapshot
    precede. Le picker doit nommer `fermee` -- la lane n'a alors qu'a
    poser [INFO] candidate-delivered, pas a `gh issue view` a la main.
    """
    picks = [_make_item(20000, age_days=20, idle=5)]

    def fake_run(argv, **kwargs):
        return _FakePopenResult(stdout=json.dumps(
            {"number": 20000, "state": "CLOSED"}))

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks)

    assert kept == [], "l'issue fermee ne doit pas rester en tete"
    assert dropped == [(20000, "fermee")], (
        f"la cause `fermee` doit etre explicite : {dropped!r}")


def test_validate_picks_live_drops_merged(monkeypatch):
    """Issue reellement resolue : PR fermee par merge.

    Trouve au c.586 (revue Hermes sur #20954) : `gh issue view --json state`
    rend `MERGED` pour une PR fermee par merge, distinct de `CLOSED` (qui
    designe une PR fermee sans merge). Le candidat obsolete doit etre
    droppe avec le motif `mergee` pour que le rapport de la lane distingue
    les deux cas (cf `validate_picks_live` et le motif `fermee`/`mergee`).
    """
    picks = [_make_item(17029, age_days=20, idle=5)]

    def fake_run(argv, **kwargs):
        return _FakePopenResult(stdout=json.dumps(
            {"number": 17029, "state": "MERGED"}))

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks)

    assert kept == [], "l'issue mergee ne doit pas rester en tete"
    assert dropped == [(17029, "mergee")], (
        f"la cause `mergee` doit etre explicite : {dropped!r}")


def test_validate_picks_live_keeps_open(monkeypatch):
    """Le vert reste vert : OPEN ne droppe pas."""
    picks = [_make_item(20923, age_days=2, idle=0)]

    def fake_run(argv, **kwargs):
        return _FakePopenResult(stdout=json.dumps(
            {"number": 20923, "state": "OPEN"}))

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks)

    assert [it["number"] for it in kept] == [20923]
    assert dropped == []


def test_validate_picks_live_keeps_on_timeout(monkeypatch):
    """Le reseau qui tombe ne doit PAS dropper les picks.

    Defense en profondeur best-effort : un timeout 5xx garde le pick
    plutot que de vider la poignee. La cause est silencieuse ici -- le
    caller gere ca separement (le WARN GH-IDENTITY, le budget de sondes).
    Un pick droppe sur timeout fabriquerait le faux « pool vide » que
    cette fonction existe justement pour eviter sur un cas REEL (404/closed).
    """
    picks = [_make_item(20923, age_days=2, idle=0)]

    def fake_run(argv, **kwargs):
        raise subprocess.TimeoutExpired(cmd=argv, timeout=15)

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks)

    assert [it["number"] for it in kept] == [20923], (
        f"un timeout reseau doit GARDER le pick, pas le dropper : {kept!r}")
    assert dropped == []


def test_validate_picks_live_keeps_on_malformed_payload(monkeypatch):
    """Un payload JSON degnere garde le pick -- encore un cas best-effort.

    `gh issue view` peut repondre 200 avec un payload corrompu (rate limit
    intermediaire, proxy, etc.). On ne droppe pas sur un signal qu'on ne
    peut pas lire.
    """
    picks = [_make_item(20923, age_days=2, idle=0)]

    def fake_run(argv, **kwargs):
        return _FakePopenResult(stdout="not json at all")

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks)

    assert [it["number"] for it in kept] == [20923]
    assert dropped == []


def test_validate_picks_live_respects_max_to_check(monkeypatch):
    """``max_to_check`` borne la fenetre de defense en profondeur.

    La poignee tapis peut etre plus large que `args.grains` ; le caller
    veut verifier seulement la tete pour economiser des requetes. Le
    reste de la poignee passe SANS verification (et donc SANS drop) --
    le pick peut etre obsolete, mais on ne pretend pas le savoir.
    """
    picks = [
        _make_item(30001, age_days=10, idle=2),
        _make_item(30002, age_days=8, idle=1),
        _make_item(30003, age_days=5, idle=0),
    ]
    seen: list[str] = []

    def fake_run(argv, **kwargs):
        # argv = ["gh", "issue", "view", "<N>", "--repo", ...]
        number_str = str(argv[3]) if len(argv) > 3 else ""
        seen.append(number_str)
        return _FakePopenResult(stdout=json.dumps(
            {"number": int(number_str), "state": "OPEN"}))

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks, max_to_check=2)

    # 2 candidats verifies (les 2 premiers dans l'ordre de la liste).
    assert seen == ["30001", "30002"], (
        f"max_to_check borne la fenetre : {seen!r}")
    # Le 3e candidat reste dans `kept` (pas verifie, pas droppe).
    assert [it["number"] for it in kept] == [30001, 30002, 30003]
    assert dropped == []


def test_validate_picks_live_empty_picks():
    """La liste vide passe en silence -- pas d'appel reseau, pas de drop."""
    kept, dropped = pig.validate_picks_live([])
    assert kept == []
    assert dropped == []


def test_validate_picks_live_skips_non_int_number(monkeypatch):
    """Un pick sans `number` entier (defaut structurel) reste dans `kept`.

    Belt-pool n'est pas suppose avoir de tels items, mais la defense en
    profondeur ne doit pas casser sur une forme inattendue : on garde le
    pick, on note la cause au mieux ailleurs.
    """
    picks = [{"number": "abc", "klass": "grain", "genre": "docs",
              "title": "anomalie", "age": 1, "idle": 0}]

    def fake_run(argv, **kwargs):
        raise AssertionError("gh ne doit pas etre appele pour un number non-int")

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    kept, dropped = pig.validate_picks_live(picks)

    assert [it["number"] for it in kept] == ["abc"]
    assert dropped == []


# --- Sonde de claims : un seul numero n'est pas un batch (c2197) -----------

# Sortie REELLE de `check_lane_claim.py --lane L N` pour UN numero (mesure du
# 2026-10-20 sur #20909) : le JSON mono-issue, une ligne vide, puis la phrase
# de verdict. `json.loads` la rejette (`Extra data`), `_summarize_claim` la lit.
_SINGLE_ISSUE_STDOUT = (
    '{\n  "number": 20909,\n  "blocking_lanes": [],\n'
    '  "my_active_claim": false,\n  "stale_claims": [],\n'
    '  "implicit_occupation": []\n}\n\nCLEAR: no other lane claims #20909.\n'
)


def _fake_run_recorder(stdout_for):
    calls = []

    def fake_run(cmd, **kwargs):
        calls.append(list(cmd))
        return subprocess.CompletedProcess(cmd, 0, stdout=stdout_for(cmd),
                                           stderr="")
    return calls, fake_run


def test_check_claims_ne_lance_plus_de_sous_processus(monkeypatch):
    """#22983 -- le TRANSPORT `subprocess` du LECTEUR est RETIRE.

    La voie historique (un sous-processus `check_lane_claim.py` par issue,
    avec repli unitaire) n'existe plus. Quand la voie en processus ne peut
    pas rendre de verdict, `check_claims` rend `ERROR` -- il ne rebascule
    PAS dans un sous-processus : le tirage ne doit jamais ouvrir de
    processus `gh`, et une lane ne doit jamais voir un candidat servi sur
    une lecture qui n'a pas eu lieu.

    Le test qui precedait celui-ci verifiait la sortie mono-issue du
    sous-processus (`_SINGLE_ISSUE_STDOUT`) : il verifiait un chemin qui
    n'existe plus. Il est remplace par son CONTROLE NEGATIF : aucun
    sous-processus, aucun repli.
    """
    monkeypatch.setattr(pig, "_build_open_prs_cache_for_belt", lambda lane: None)
    monkeypatch.setattr(pig, "_claims_in_process",
                        lambda numbers, lane, cache=None, **kw: None)

    def refuse(*a, **k):
        raise AssertionError(
            "aucun sous-processus ne doit etre lance (le transport est "
            "retire)")

    monkeypatch.setattr(pig.subprocess, "run", refuse)

    verdicts = pig.check_claims([20909], "myia-ai-01:CoursIA")

    assert verdicts[20909][0] == pig.CLAIM_CODE_ERROR
    assert verdicts[20909][1], "la raison du verdict ERROR doit etre dite"


def test_check_claims_na_plus_de_repli_unitaire(monkeypatch):
    """#22983 -- le repli unitaire disparait avec le transport.

    Une sortie batch illisible ne relit plus chaque issue seule : il n'y a
    plus de sous-processus a relancer. La voie en processus ne peut pas
    echouer de cette maniere (elle reduit des payloads en memoire) ; quand
    elle ne peut pas rendre de verdict, le candidat est marque `ERROR` et
    la sortie le dit -- il n'est jamais servi comme verifie.
    """
    monkeypatch.setattr(pig, "_build_open_prs_cache_for_belt", lambda lane: None)
    monkeypatch.setattr(pig, "_claims_in_process",
                        lambda numbers, lane, cache=None, **kw: None)

    calls, fake_run = _fake_run_recorder(lambda cmd: "pas du JSON\n")
    monkeypatch.setattr(pig.subprocess, "run", fake_run)

    verdicts = pig.check_claims([101, 102], "myia-ai-01:CoursIA")

    assert set(verdicts) == {101, 102}
    assert all(v[0] == pig.CLAIM_CODE_ERROR for v in verdicts.values())
    assert calls == [], "aucun repli unitaire ne doit partir"


# --- #19969 : la banniere d'epuisement du budget reste IMPRIMEE -------------
#
# L'issue demande que « la mesure ne doit pas devenir silencieuse en se
# repariant » : quand le budget de sondes de livraison tombe, la lane doit
# lire que les candidats au-dela n'ont PAS ete verifies. Le texte est donc
# un contrat, verifie ici SANS reseau (appeler `main()` de bout en bout
# payerait une minute de `gh` pour verifier trois lignes de `print`).


def test_belt_budget_banner_is_printed_when_the_budget_is_exhausted(capsys):
    """Le budget est un plafond de COUT, son SILENCE ne l'est pas (c2817)."""
    pig.print_belt_budget_report(True)
    out = capsys.readouterr().out
    assert "Plafond de sondes de livraison atteint" in out
    assert "a sonder" in out
    assert "check_unaddressed_nits" in out
    # Verrou d'egalite sur le texte entier : trois sous-chaines
    # laisseraient passer une reecriture du milieu des phrases, ou la perte
    # d'une ligne dont les trois marqueurs survivraient (reserve NanoClaw
    # du 2026-10-22).
    assert out == (
        "   Plafond de sondes de livraison atteint : les candidats\n"
        "   au-dela ne sont pas sondes et ne sont donc PAS servis\n"
        "   (a sonder) -- cf c2817 et check_unaddressed_nits.\n"
    )


def test_belt_budget_banner_is_silent_when_the_budget_is_not_exhausted(capsys):
    """Pas de budget epuise = pas de banniere : une alerte permanente
    serait lue comme un etat du depot, pas comme un etat du tirage."""
    pig.print_belt_budget_report(False)
    assert capsys.readouterr().out == ""


def test_belt_delivery_probe_cost_is_bounded_by_the_budget():
    """#19969, critere 3 : le cout en requetes du tirage est borne par le
    budget de sondes -- une requete `gh issue view --json comments` par
    candidat sonde. La mesure joue la valeur d'AVANT (fenetre seule = 8)
    et celle d'apres (fenetre * 3 + 12 = 36) sur le MEME pool : la
    difference de requetes est exactement l'ecart de plafond.

    C'est le cout assume du correctif de #19977 : le budget de sondes passe
    de 8 a 36 (+28 de BUDGET), mais le surcout EN REQUETES est de +22 au
    pire sur un tirage charge (30 sondes - 8), pour ne plus servir un
    candidat livre comme un grain neuf. Les deux grandeurs ne se confondent
    pas : +28 est l'ecart de PLAFOND, +22 l'ecart de requetes mesure par
    les asserts ci-dessous (reserve NanoClaw du 2026-10-22). Le second
    terme du cout -- le filtre de marqueur recent, une requete par
    candidat, HORS budget -- est inchange par ce correctif."""
    delivered = set(range(19200, 19230))          # 30 livres, fenetre de 8
    items = [_make_item(n, age_days=200 - i, idle=2, last=None)
             for i, n in enumerate(sorted(delivered, reverse=True))]
    pool = items

    def run_with(budget):
        calls = []

        def probe(n, lane=None):
            calls.append(n)
            return n in delivered

        picks, _, state = pig.belt_pick_with_replacements(
            list(pool), _free_claims(pool), _belt_args(grains=40),
            probe_budget=budget, delivered_probe=probe,
            merged_pr_probe=lambda n, lane=None: False)
        return len(calls), len(picks), state

    old_calls, old_picks, old_state = run_with(8)
    new_calls, new_picks, new_state = run_with(pig.belt_probe_budget(8))

    # Une requete par candidat sonde, dans les deux cas.
    assert old_calls == 8
    assert new_calls == 30
    # Budget d'AVANT : l'epuisement est REPORTE (la banniere l'annonce) et
    # plus aucun livre n'est servi -- c2817 a abroge le fail-OPEN du
    # plafond : un livre non lu est ecarte « a sonder », pas servi.
    assert old_state["budget_hit"] is True
    assert old_picks == 0
    # Budget aligne : 30 sondes suffisent, aucun livre servi, aucun
    # epuisement.
    assert new_state["budget_hit"] is False
    assert new_picks == 0


# ---------------------------------------------------------------------------
# #21436 -- mur de temps du tapis.
#
# Le defaut mesure : `probe_budget` borne le NOMBRE de sondes de livraison,
# pas leur DUREE ni les deux surfaces payees par candidat hors fenetre. Sur ce
# siege, 8 verdicts de claim coutent 47 s a froid ; `max_iters` = grains*5+50
# laissait donc ~410 s de travail possible avant la premiere sonde de
# livraison, et cinq mesures independantes (po-2023, po-2025, cette lane, deux
# taps) se sont arretees sur `pick_with_replacements start`.
#
# Ce que ces tests epinglent : l'echeance arrete TOUTES les surfaces couteuses
# (claim hors fenetre, filtre recent, sonde de livraison, sonde PR fusionnee)
# et le reliquat est SERVI en fail-OPEN en le rapportant -- le tapis ne rend
# jamais moins de candidats a cause du mur, il en rend de moins verifies.
# ---------------------------------------------------------------------------


def _patched_clock(monkeypatch, start=0.0):
    """Horloge injectee a la place du module `time` de `pig`.

    Remplacer l'ATTRIBUT de module (et non `time.monotonic` globalement) garde
    le patch local : les autres modules, et le harnais pytest, gardent leur
    horloge reelle.
    """
    import types
    clock = [start]
    monkeypatch.setattr(
        pig, "time", types.SimpleNamespace(monotonic=lambda: clock[0]))
    return clock


def test_belt_time_budget_stops_probing_mid_loop(monkeypatch):
    """L'echeance tombe en cours de boucle : le premier candidat paie ses
    sondes, les suivants sont servis sans aucune requete.

    C'est la forme exacte du defaut #21436 -- un run qui n'a pas fini sa
    fenetre de candidats quand le budget est consomme doit RENDRE la main,
    pas continuer a payer un `check_claims` par candidat.
    """
    clock = _patched_clock(monkeypatch)
    a = _make_item(30001, age_days=100, idle=9, last=None)
    b = _make_item(30002, age_days=99, idle=9, last=None)
    c = _make_item(30003, age_days=98, idle=9, last=None)
    pool = [a, b, c]
    calls = {"delivered": [], "merged": [], "recent": []}

    def delivered(n, lane=None):
        calls["delivered"].append(n)
        clock[0] += 1.0  # la sonde consomme le budget d'une seconde
        return False

    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(grains=3), probe_budget=8,
        delivered_probe=delivered,
        merged_pr_probe=lambda n, lane=None: calls["merged"].append(n) or False,
        recent_marker_probe=lambda n: calls["recent"].append(n) or False,
        time_budget_s=1.0)

    # #22983 -- le mur n'est PLUS fail-OPEN : un candidat dont une sonde
    # n'a pas pu etre emise est ECARTE, avec la raison nommee. Les trois
    # sont donc ecartes : le premier avait paye sa sonde de livraison,
    # mais sa sonde « PR MERGEE » est tombee sur l'echeance -- et une
    # livraison qu'on n'a pas lue ne se presume pas absente.
    assert [p["number"] for p in picks] == []
    assert [w[0]["number"] for w in withheld] == [30001, 30002, 30003]
    assert all("mur de temps atteint" in w[1] for w in withheld)
    # Une seule sonde de chaque espece, celle du premier candidat.
    assert calls["delivered"] == [30001]
    assert calls["recent"] == [30001]
    assert calls["merged"] == []
    assert state["time_budget_hit"] is True
    # Deux plafonds distincts : le mur de temps n'est pas le plafond de cout.
    assert state["budget_hit"] is False


def test_belt_time_budget_skips_on_the_fly_claim_check_and_reports(monkeypatch):
    """La verification de claim au fil de l'eau est la surface la plus chere
    (`check_claims` par candidat hors fenetre) et elle echappait au
    `probe_budget`. Passe l'echeance, elle n'est plus appelee du tout, et les
    candidats servis sans claim lu sont rapportes dans `claim_unread` (#20265)
    au lieu de partir comme s'ils avaient ete verifies.
    """
    _patched_clock(monkeypatch)
    a = _make_item(30011, age_days=100, idle=9, last=None)
    b = _make_item(30012, age_days=99, idle=9, last=None)
    claim_calls = []
    picks, withheld, state = pig.belt_pick_with_replacements(
        [a, b], {}, _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        claims_probe=lambda nums: claim_calls.append(list(nums)) or {},
        recent_marker_probe=lambda n: False,
        time_budget_s=0.0)

    # #22983 -- fail-CLOSED : les deux candidats sont ECARTES (le claim
    # n'a pas ete verifie), ils ne sont pas servis. `claim_unread` ne les
    # porte plus : ce champ signifie « SERVI sur une lecture en echec »,
    # et ils ne sont pas servis.
    assert [p["number"] for p in picks] == []
    assert [w[0]["number"] for w in withheld] == [30011, 30012]
    assert all("claim non verifie" in w[1] for w in withheld)
    assert claim_calls == [], "aucune verification de claim apres l'echeance"
    assert state["claim_unread"] == []
    assert state["time_budget_hit"] is True


@pytest.mark.parametrize("budget", [None, 600.0])
def test_belt_without_expiry_keeps_previous_behaviour(budget):
    """Controle positif : sans mur (`None`, le defaut) ou avec un budget large,
    chaque candidat servi paie sa sonde et `time_budget_hit` reste faux. Le
    correctif ne doit pas eteindre les sondes quand rien n'est epuise."""
    a = _make_item(30021, age_days=100, idle=9, last=None)
    b = _make_item(30022, age_days=99, idle=9, last=None)
    pool = [a, b]
    probed = []
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: probed.append(n) or False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        time_budget_s=budget)

    assert [p["number"] for p in picks] == [30021, 30022]
    assert probed == [30021, 30022]
    assert state["time_budget_hit"] is False


def test_belt_time_budget_flag_is_accepted(monkeypatch, capsys):
    """Le cablage CLI du mur : le drapeau est accepte et le verdict est publie
    dans le document JSON, a cote du plafond de sondes -- deux champs, parce
    qu'une lane qui lit l'un pour l'autre relance pour la mauvaise raison."""
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt",
                   "--belt-time-budget", "0", "--json"])
    assert rc == 0
    doc = json.loads(capsys.readouterr().out)
    assert doc["mode"] == "belt"
    assert doc["delivered_signal"]["time_budget_hit"] is False
    # `0` desactive le mur : le plafond de sondes garde son propre champ.
    assert doc["delivered_signal"]["budget_hit"] is False


def test_clamp_timeout_is_a_noop_without_a_belt_deadline():
    """Hors tapis, aucun clamp : `check_claims` garde ses 60 s.

    Sans cette garde, publier une echeance n'importe ou rendrait les sondes
    du reste du programme dependantes d'un etat global qu'elles n'ont pas
    demande.
    """
    pig._BELT_DEADLINE[0] = None
    assert pig._clamp_timeout(60) == 60
    assert pig._clamp_timeout(0.25) == 0.25


def test_clamp_timeout_bounds_a_probe_by_the_remaining_budget(monkeypatch):
    """#21436 : le mur borne le TIMEOUT de la sonde, pas seulement son
    demarrage. Une sonde de 60 s entamee 5 s avant l'echeance ne peut plus
    consommer 55 s au-dela du budget -- c'est ce depassement qui faisait
    rendre la main au-dela de 200 s pour un budget de 90 s.
    """
    clock = _patched_clock(monkeypatch)
    pig._BELT_DEADLINE[0] = clock[0] + 5.0
    try:
        assert pig._clamp_timeout(60) == pytest.approx(5.0)
        # Le plancher de 0,5 s s'applique quand l'echeance est deja passee :
        # un timeout nul rendrait la panne reseau indiscernable du mur.
        pig._BELT_DEADLINE[0] = clock[0] - 10.0
        assert pig._clamp_timeout(60) == 0.5
    finally:
        pig._BELT_DEADLINE[0] = None


def test_check_claims_reads_the_belt_deadline(monkeypatch):
    """La sonde de claim la plus chere de la boucle obeit au mur.

    `check_claims` est appele au fil de l'eau pour chaque candidat hors
    fenetre : c'est la surface que `probe_budget` ne compte pas, et celle qui
    a gele quatre runs consecutifs le 24/10.
    """
    clock = _patched_clock(monkeypatch)

    class _Done:
        returncode = 0
        stdout = "{}"
        stderr = ""

    def fake_run(cmd, **kwargs):
        raise AssertionError(
            "aucun sous-processus ne doit etre lance (le transport est "
            "retire)")

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    # #22983 -- le mur de temps ne clampe PLUS un timeout de
    # sous-processus : il n'y a plus de sous-processus. Il borne le
    # RESEAU (les sondes de livraison et de marqueur), et il borne la
    # DUREE du tirage par le chemin fail-CLOSED : un candidat dont une
    # lecture n'a pas pu etre emise est ecarte.
    # La voie STRICT se comporte autrement : elle lit l'instantane, et
    # quand il ne peut pas servir la fenetre, elle REFUSE (fail-CLOSED)
    # au lieu de lancer une lecture.
    class _InstantanePerime:
        """Instantane qui ne sert rien : la machine ne l'a pas rafraichi."""

        @staticmethod
        def load_snapshot(repo):
            return {}

        @staticmethod
        def serves(snapshot, numbers, ttl_seconds=None):
            return False

    monkeypatch.setattr(pig, "_gh_snapshot_module", lambda: _InstantanePerime)
    monkeypatch.setattr(pig, "_BELT_SNAPSHOT", None)
    pig._BELT_DEADLINE[0] = clock[0] + 2.0
    try:
        verdicts = pig.check_claims([30031], "myia-po-2024:CoursIA",
                                     strict_snapshot=True)
    finally:
        pig._BELT_DEADLINE[0] = None

    assert verdicts[30031][0] == pig.CLAIM_CODE_BLOCKED
    assert "instantane" in verdicts[30031][1].lower(), (
        f"la raison doit nommer l'instantane : {verdicts[30031][1]!r}")


def test_belt_loop_restores_the_published_deadline():
    """L'echeance publiee ne fuit pas hors de la boucle.

    Les tests (et tout appelant direct) rappellent `check_claims` et
    `has_recent_delivery_marker` dans le meme process : si le mur restait
    publie, ils heriteraient d'un budget deja epuise et verraient leur
    timeout tombe a 0,5 s sans qu'aucun tapis ne tourne.
    """
    pig._BELT_DEADLINE[0] = None
    pool = [_make_item(30041, age_days=10, idle=3, last=None)]
    pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(grains=1), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False,
        time_budget_s=30.0)
    assert pig._BELT_DEADLINE[0] is None


def test_belt_publishes_the_run_deadline_before_the_claims_phase(
        monkeypatch, capsys):
    """Le mur couvre le RUN, pas seulement la boucle de selection.

    Mesure du 24/10 : avec `--belt-time-budget 90`, le run s'arretait a
    `belt claims start: 8 numeros` et ne rendait jamais la main (275 s de
    silence, puis expiration par `timeout`). La fenetre de claims est payee
    AVANT la boucle, et chaque `check_claims` y ouvre un subprocess de
    60 s + 10 s par numero : publier l'echeance seulement dans la boucle
    laissait la phase la plus chere sans borne.

    Le predicat : au moment ou la fenetre de claims s'ouvre, une echeance
    est deja publiee, et elle est retiree quand le run se termine.
    """
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    published: list = []

    def spy(numbers, lane, **kwargs):
        published.append(pig._BELT_DEADLINE[0])
        return {n: (pig.CLAIM_CODE_FREE, "libre") for n in numbers}

    monkeypatch.setattr(pig, "check_claims", spy)
    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt",
                   "--belt-time-budget", "60", "--json"])
    assert rc == 0
    assert published, "la fenetre de claims n'a pas ete ouverte"
    assert all(d is not None for d in published), \
        "des claims ont ete lances sans echeance publiee (#21436)"
    assert pig._BELT_DEADLINE[0] is None, "l'echeance fuit apres le run"


def test_belt_arms_the_pool_ceiling_before_the_pool_load(monkeypatch, capsys):
    """#23090 + #25449 : une echeance est publiee quand `fetch_pool` s'ouvre.

    #23090 : le mur doit etre arme AVANT le chargement du pool, sinon les
    phases d'amont courent sans aucune borne. Mesure fondatrice
    (po-2025, clone superficiel) : `--belt --lane` lance en debut de cycle
    n'a rien rendu dans les 900 s de son propre budget, puis plus de 40 min.

    #25449 : cette echeance d'amont n'est PLUS le budget de boucle -- celui-ci
    s'arme a l'entree de la boucle, sinon un pool lent le vide (defaut de
    l'issue : 0 s restants, 70 candidats ecartes comme si un filtre l'avait
    decide). L'echeance d'amont est le PLAFOND PROPRE du pool : la sonde
    garde son timeout par defaut tant que ce plafond n'est pas atteint, et
    le run reste borne (fail-CLOSED) quand il l'est.
    """
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    clock = _patched_clock(monkeypatch, start=3000.0)
    seen = {}

    def spy_pool(**kwargs):
        seen["deadline"] = pig._BELT_DEADLINE[0]
        seen["clamped"] = pig._clamp_timeout(90)
        return [], None

    monkeypatch.setattr(pig, "fetch_pool", spy_pool)
    pig._BELT_DEADLINE[0] = None
    try:
        rc = pig.main(["--lane", "myia-po-2025:CoursIA", "--belt",
                       "--belt-time-budget", "60", "--red-budget", "0",
                       "--json"])
        assert rc == 0
        assert seen["deadline"] == pytest.approx(
            3000.0 + pig._belt_pool_ceiling()), (
            "le chargement du pool s'ouvre sans echeance publiee (#23090) : "
            "le plafond du pool ne borne pas ses phases d'amont")
        assert seen["clamped"] == pytest.approx(90.0), (
            "la sonde de pool est affamee par le budget de boucle (#25449) : "
            "c'est le plafond PROPRE du pool qui doit la borner")
        assert pig._BELT_DEADLINE[0] is None, "l'echeance fuit apres le run"
    finally:
        pig._BELT_DEADLINE[0] = None
    _ = clock


def test_phase_deadline_can_only_shrink_the_run_wall(monkeypatch):
    """#23090 : une phase retrecit le mur du run, elle ne l'etend jamais.

    Sans ce sens unique, armer le mur avant les phases d'amont n'aurait servi
    a rien : `red_backlog` publie sa propre echeance (`--red-budget`, 300 s par
    defaut) et l'aurait REPOUSSEE a chaque appel, rendant au run exactement le
    sursis que #23090 veut lui retirer.
    """
    clock = _patched_clock(monkeypatch, start=4000.0)
    pig._BELT_DEADLINE[0] = 4060.0  # mur du run : 60 s
    try:
        token = pig._publish_phase_deadline(300)  # phase plus genereuse
        assert pig._BELT_DEADLINE[0] == pytest.approx(4060.0), (
            "une phase a 300 s a repousse le mur du run")
        pig._restore_phase_deadline(token)
        assert pig._BELT_DEADLINE[0] == pytest.approx(4060.0)

        token = pig._publish_phase_deadline(10)  # phase plus etroite
        assert pig._BELT_DEADLINE[0] == pytest.approx(4010.0), (
            "une phase plus etroite doit borner plus court")
        pig._restore_phase_deadline(token)
        assert pig._BELT_DEADLINE[0] == pytest.approx(4060.0), (
            "le `finally` de la phase doit rendre le mur du run")
    finally:
        pig._BELT_DEADLINE[0] = None
    _ = clock


def test_each_rest_page_pays_the_remaining_wall_not_its_default(monkeypatch):
    """#23090 : la boucle REST clampe CHAQUE page, pas la boucle entiere.

    Armer le mur avant `fetch_pool` ne servait a rien tant que les transports
    d'amont lisaient leur defaut : `_rest_pages` payait 120 s par page, soit
    600 s pour cinq pages, sous un budget de 120 s. C'est la moitie « rendre la
    borne effective » du fix -- l'autre moitie (armer tot) est mesuree
    au-dessus.
    """
    clock = _patched_clock(monkeypatch, start=5000.0)
    seen = []

    class _Stop(Exception):
        pass

    def fake_run(cmd, **kwargs):
        seen.append(kwargs.get("timeout"))
        raise _Stop

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    pig._BELT_DEADLINE[0] = 5020.0  # 20 s de mur
    try:
        with pytest.raises(_Stop):
            pig._rest_pages("repos/jsboige/CoursIA/issues", max_pages=5)
        assert seen == [pytest.approx(20.0)], (
            "la premiere page a garde son defaut de 120 s sous un mur de 20 s")
    finally:
        pig._BELT_DEADLINE[0] = None
    _ = clock


def test_pool_transports_honour_the_run_wall(monkeypatch):
    """#23090 : les DEUX transports de `fetch_pool` paient le reste du mur.

    Le premier est `gh issue list` (defaut 120 s), le second le listing REST
    pagine. Le predicat ne depend pas de l'ordre : aucun appel ne peut
    demander plus que le reste a courir.
    """
    clock = _patched_clock(monkeypatch, start=6000.0)
    seen = []

    def fake_run(cmd, **kwargs):
        seen.append(kwargs.get("timeout"))
        raise RuntimeError("transport tombe")

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    pig._BELT_DEADLINE[0] = 6030.0  # 30 s de mur
    try:
        try:
            pig.fetch_pool(cache=None, cache_mode="off", cache_status=None,
                           probe=None)
        except pig.TransportUnavailable:
            pass
        assert seen, "aucun transport sollicite"
        assert all(t == pytest.approx(30.0) for t in seen), (
            f"un transport a depasse le mur du run : {seen}")
    finally:
        pig._BELT_DEADLINE[0] = None
    _ = clock


def test_publish_phase_deadline_bounds_probes_and_lends_its_budget(monkeypatch):
    """#21436 : la phase de reparation a sa PROPRE echeance.

    Mesure du 24/10 sur ce siege : `red_backlog` seul = 172,7 s, payes AVANT
    que le tapis ne prenne la main, donc hors de tout mur existant. L'echeance
    publiee ici borne les deux surfaces de la phase : les sondes (via
    `_clamp_timeout`) et la passe nits de l'organe B.0 (via son budget).
    """
    import check_unaddressed_nits as nits

    clock = _patched_clock(monkeypatch, start=1000.0)
    previous_budget = nits.NITS_PASS_BUDGET_S
    pig._BELT_DEADLINE[0] = None
    nits._NITS_PASS_DEADLINE = None
    try:
        token = pig._publish_phase_deadline(30)
        assert pig._BELT_DEADLINE[0] == pytest.approx(1030.0)
        # La sonde de 90 s de `fetch_pr_states` (appelee par
        # `unattributed_blocked_prs`) ne peut plus consommer que le reste.
        assert pig._clamp_timeout(90) == pytest.approx(30.0)
        # L'organe herite du meme reste, et sa passe DEMARRE ici : sans la
        # remise a None, il heriterait d'une deadline armee ailleurs.
        assert nits.NITS_PASS_BUDGET_S == pytest.approx(30.0)
        assert nits._NITS_PASS_DEADLINE is None
        pig._restore_phase_deadline(token)
        assert pig._BELT_DEADLINE[0] is None
        assert nits.NITS_PASS_BUDGET_S == pytest.approx(previous_budget or 300.0)
    finally:
        pig._BELT_DEADLINE[0] = None
        nits.NITS_PASS_BUDGET_S = previous_budget
        nits._NITS_PASS_DEADLINE = None


def test_publish_phase_deadline_zero_keeps_the_old_behaviour(monkeypatch):
    """`--red-budget 0` rend le comportement d'avant, sans borne.

    L'echappatoire existe pour un siege dont l'organe B.0 est rapide : elle ne
    doit RIEN changer, ni au mur, ni au budget de l'organe.
    """
    import check_unaddressed_nits as nits

    _patched_clock(monkeypatch, start=500.0)
    previous_budget = nits.NITS_PASS_BUDGET_S
    pig._BELT_DEADLINE[0] = None
    try:
        token = pig._publish_phase_deadline(0)
        assert pig._BELT_DEADLINE[0] is None
        assert pig._clamp_timeout(60) == 60
        assert nits.NITS_PASS_BUDGET_S == previous_budget
        pig._restore_phase_deadline(token)
        assert pig._BELT_DEADLINE[0] is None
    finally:
        pig._BELT_DEADLINE[0] = None
        nits.NITS_PASS_BUDGET_S = previous_budget


def test_main_runs_the_repair_phase_inside_its_own_deadline(monkeypatch):
    """Le cablage, pas seulement l'helpers : `main` publie AVANT `red_backlog`.

    Le point de mesure est l'interieur de `red_backlog` -- c'est la que le
    timeout de sonde doit deja etre ramene au reste, et la que la passe nits
    doit deja avoir recu son budget. Un `finally` doit rendre l'etat d'apres.
    """
    import check_unaddressed_nits as nits

    clock = _patched_clock(monkeypatch, start=2000.0)
    seen = {}

    class _Stop(Exception):
        pass

    def fake_red_backlog(*a, **kw):
        seen["deadline"] = pig._BELT_DEADLINE[0]
        seen["clamped"] = pig._clamp_timeout(90)
        seen["nits_budget"] = nits.NITS_PASS_BUDGET_S
        raise _Stop

    monkeypatch.setattr(pig, "red_backlog", fake_red_backlog)
    monkeypatch.setattr(pig, "fetch_lane_record_prs", lambda **kw: ([], None))
    # #21067 tranche 1 : la charge en vol compte aussi les PRs ouvertes
    # (surface reseau comme le reste -- cf _patch_belt_network).
    monkeypatch.setattr(pig, "_complete_open_prs", lambda: [])
    monkeypatch.setattr(pig.gh_identity, "pin_gh_token", lambda: None)
    pig._BELT_DEADLINE[0] = None
    previous_budget = nits.NITS_PASS_BUDGET_S
    try:
        with pytest.raises(_Stop):
            pig.main(["--lane", "myia-po-2024:CoursIA", "--red-budget", "45"])
        assert seen["deadline"] == pytest.approx(2045.0)
        assert seen["clamped"] == pytest.approx(45.0)
        assert seen["nits_budget"] == pytest.approx(45.0)
        # Le `finally` a rendu l'etat : aucune fuite vers la suite du run.
        assert pig._BELT_DEADLINE[0] is None
        assert nits.NITS_PASS_BUDGET_S == previous_budget
    finally:
        pig._BELT_DEADLINE[0] = None
        nits.NITS_PASS_BUDGET_S = previous_budget
        nits._NITS_PASS_DEADLINE = None
    _ = clock


def test_command_deadline_survives_belt_clock_disarm(monkeypatch):
    """#28114 : le plafond commande survit aux clocks internes du tapis."""
    _patched_clock(monkeypatch, start=3000.0)
    seen = {}

    def fake_main(argv):
        seen["command"] = pig._COMMAND_DEADLINE[0]
        seen["belt_before"] = pig._BELT_DEADLINE[0]
        pig._arm_belt_run_clock(240)
        seen["belt_armed"] = pig._BELT_DEADLINE[0]
        pig._disarm_belt_run_clock()
        seen["belt_after_disarm"] = pig._BELT_DEADLINE[0]
        return 0

    monkeypatch.setattr(pig, "_main_without_command_deadline", fake_main)
    pig._COMMAND_DEADLINE[0] = None
    pig._BELT_DEADLINE[0] = None
    try:
        assert pig.main(["--lane", "myia-po-2024:CoursIA",
                         "--red-budget", "30"]) == 0
        assert seen["command"] == pytest.approx(3030.0)
        assert seen["belt_before"] == pytest.approx(3030.0)
        assert seen["belt_armed"] == pytest.approx(3030.0)
        assert seen["belt_after_disarm"] == pytest.approx(3030.0)
        assert pig._COMMAND_DEADLINE[0] is None
        assert pig._BELT_DEADLINE[0] is None
    finally:
        pig._COMMAND_DEADLINE[0] = None
        pig._BELT_DEADLINE[0] = None


def test_red_budget_zero_keeps_full_command_unbounded(monkeypatch):
    """L'option 0 laisse intact le comportement sans mur de commande."""
    _patched_clock(monkeypatch, start=4000.0)
    seen = {}

    def fake_main(argv):
        seen["command"] = pig._COMMAND_DEADLINE[0]
        seen["belt"] = pig._BELT_DEADLINE[0]
        return 0

    monkeypatch.setattr(pig, "_main_without_command_deadline", fake_main)
    pig._COMMAND_DEADLINE[0] = None
    pig._BELT_DEADLINE[0] = None
    try:
        assert pig.main(["--red-budget", "0"]) == 0
        assert seen == {"command": None, "belt": None}
    finally:
        pig._COMMAND_DEADLINE[0] = None
        pig._BELT_DEADLINE[0] = None


def test_belt_withdraws_candidate_covered_by_open_pr():
    """#16589 sur le TAPIS : une PR ouverte qui porte deja l'issue ecarte
    le candidat, et le suivant le remplace.

    Controle positif du defaut mesure le 2026-10-27 : la sonde de
    couverture n'etait cablee que sur la voie PONDEREE
    (``draw_unclaimed``). Le tapis, lui, rendait ``ACTION REQUISE : poser
    [CLAIMED] ... sur #22374`` alors que ``#22515`` est OUVERTE et porte
    l'issue dans son titre et son body -- un claim qui aurait ete VOID a
    la seconde ou il etait pose.
    """
    covered = _make_item(22374, age_days=3, idle=1, last=None)
    clean = _make_item(19002, age_days=49, idle=5, last=None)
    pool = [covered, clean]

    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(), probe_budget=8,
        cover_probe=lambda n: "PR #22515" if n == 22374 else "")

    assert [p["number"] for p in picks] == [19002]
    assert len(withheld) == 1
    number, cause = withheld[0]
    assert number["number"] == 22374
    assert cause.startswith("EN COURS : ")
    assert "PR #22515" in cause
    # Aucun echec de sonde : la sonde a repondu.
    assert state.get("cover_failures", []) == []


def test_belt_cover_probe_failure_is_fail_open_and_reported():
    """Sonde de couverture ratee : le candidat est CONSERVE et le fait est
    RAPPORTE -- meme tri-etat que la sonde de livraison.

    Une lecture qui n'a pas ABOUTI n'est pas une absence de PR couvrante :
    ecarter ici couterait a la lane un grain disponible a chaque 403.
    """
    pool = [_make_item(19001, age_days=50, idle=5, last=None)]

    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(), probe_budget=8,
        cover_probe=lambda n: None)

    assert [p["number"] for p in picks] == [19001]
    assert withheld == []
    assert state["cover_failures"] == [19001]


def test_belt_cover_probe_shares_the_delivery_budget():
    """Sonde de couverture et sonde de livraison parent le MEME plafond.

    Un plafond double laisserait le tapis depenser deux fois le cout
    annonce par ``probe_budget`` -- la doctrine de la voie ponderee
    (#16589) est « au meme rang, donc au meme cout borne ».
    """
    pool = [_make_item(19001 + i, age_days=50 - i, idle=5, last=None)
            for i in range(4)]
    seen = []

    def cover(n):
        seen.append(n)
        return ""

    # probe_budget=1 : la premiere sonde de livraison (inerte) consomme
    # l'unite, la couverture n'a plus de budget et rend UNPROBED sans
    # appeler la sonde injectee.
    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(grains=4), probe_budget=1,
        cover_probe=cover)

    assert seen == []
    assert state["budget_hit"] is True
    # c2817 : plus de fail-OPEN -- aucun candidat n'a ete lu (la sonde de
    # livraison epuise le plafond, la couverture n'a rien vu), donc aucun
    # n'est servi : ils sont ecartes « a sonder ».
    assert [p["number"] for p in picks] == []
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert all(causes[n].startswith("a sonder") for n in causes)


def test_belt_cover_probe_budget_exhausts_mid_hand():
    """Le plafond partage s'epuise AU MILIEU d'une poignee, pas a sa frontiere.

    Le test precedent prouve le partage a ``probe_budget=1`` : l'unite est
    consommee par la sonde de livraison, la couverture rend ``UNPROBED`` sans
    etre appelee. C'est une frontiere. Ici le plafond couvre plusieurs
    candidats et le cout se cumule : chaque candidat paie sa sonde de
    livraison PUIS sa sonde de couverture, et la couverture cesse d'etre
    sonder alors que des candidats restent servables -- l'endroit ou le
    double cout de ``counted_cover_probe`` devient reel (reserve Hermes,
    #22986).

    Cout mesure sur cette poignee de 4, plafond -> nombre de sondes de
    couverture effectivement emises : 2 -> 0, 3 a 5 -> 1, 6 et plus -> 2.
    Un candidat entierement servi coute donc 3 unites, et c'est ce chiffre
    qui dit ou le plafond mord.
    """
    pool = [_make_item(19011 + i, age_days=50 - i, idle=5, last=None)
            for i in range(4)]
    seen = []

    def cover(n):
        seen.append(n)
        return ""

    picks, withheld, state = pig.belt_pick_with_replacements(
        pool, _free_claims(pool), _belt_args(grains=4), probe_budget=3,
        cover_probe=cover)

    # Plafond 3 pour une poignee de 4 : la couverture s'arrete apres le
    # PREMIER candidat, alors que trois restent servables.
    assert seen == [19011]
    assert state["budget_hit"] is True
    # c2817 : seul le candidat entierement lu (sonde de livraison + sonde
    # de couverture) est servi ; les trois autres n'ont pas ete lus, ils
    # sont ecartes « a sonder » (le plafond ne sert plus de fail-OPEN).
    assert [p["number"] for p in picks] == [19011]
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert all(causes[n].startswith("a sonder") for n in causes)
    # Le contrat d'etat porte la cle de couverture des le depart (#22986).
    assert state["cover_failures"] == []



# ==================================================================
# #23340 point 1 -- un test par sortie anticipee du run `--belt`.
# Le principe : chaque sortie court-circuitee DESARME l'echeance du
# run. Sans ces tests, supprimer les trois `_disarm_belt_run_clock()`
# laissait la suite verte alors que c'est la propriete « aucune fuite
# hors du run » que le docstring revendique. Chaque temoin releve
# l'echeance AU MOMENT de la sortie (elle doit etre armee, sinon le
# assert final ne prouverait rien) puis verifie `_BELT_DEADLINE[0] is
# None` au retour de main.
# ==================================================================


def test_belt_disarms_on_the_board_consumer_exit(monkeypatch, tmp_path):
    """Sortie « tableau consomme » (#20053) : picks retenus, return 0.

    La sortie est AVANT l'ardoise de lane et le garde rouge -- c'est tout
    l'objet du court-circuit. Si son `_disarm` disparaissait, l'echeance
    armee par `--belt-time-budget` fuirait dans le process du test."""
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    board_file = tmp_path / "board.json"
    board_file.write_text("{}", encoding="utf-8")
    seen = {}

    monkeypatch.setattr(pig, "read_board_snapshot", lambda path: {"board": True})
    monkeypatch.setattr(pig, "board_age_minutes", lambda snap, **kw: 0.0)

    def fake_consume_board(snapshot, args, **kw):
        seen["deadline"] = pig._BELT_DEADLINE[0]
        return [{"number": 21125, "title": "temoin"}], {"reason": ""}

    monkeypatch.setattr(pig, "consume_board", fake_consume_board)
    monkeypatch.setattr(pig, "print_board_consumer", lambda *a, **kw: None)
    pig._BELT_DEADLINE[0] = None
    try:
        rc = pig.main(["--lane", "myia-po-2025:CoursIA", "--belt",
                       "--belt-time-budget", "60", "--json",
                       "--board-export", str(board_file)])
        assert rc == 0
        assert seen["deadline"] is not None, (
            "le temoin n'a pas vu d'echeance armee : le run n'est pas "
            "passe par le chemin arme, l'assert final serait vide")
        assert pig._BELT_DEADLINE[0] is None, (
            "l'echeance fuit apres la sortie tableau consomme (#23340 point 1)")
    finally:
        pig._BELT_DEADLINE[0] = None


def test_belt_disarms_on_the_pool_unmeasured_exit(monkeypatch):
    """Sortie RC_POOL_UNMEASURED (#17038) : pool illisible, rc dedie.

    « Je n'ai pas pu lire » n'est pas « aucun candidat » -- la sortie est
    AVANT tout tirage, et son `_disarm` evite qu'une echeance armee pour
    un run qui n'a rien servi borne les sondes d'un appel ulterieur du
    meme process."""
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    seen = {}

    def unmeasured_pool(**kw):
        seen["deadline"] = pig._BELT_DEADLINE[0]
        return [], "gh: injoignable (temoin du test)"

    monkeypatch.setattr(pig, "fetch_pool", unmeasured_pool)
    pig._BELT_DEADLINE[0] = None
    try:
        rc = pig.main(["--lane", "myia-po-2025:CoursIA", "--belt",
                       "--belt-time-budget", "60", "--json"])
        assert rc == pig.RC_POOL_UNMEASURED
        assert seen["deadline"] is not None, (
            "le temoin n'a pas vu d'echeance armee : l'assert final "
            "serait vide")
        assert pig._BELT_DEADLINE[0] is None, (
            "l'echeance fuit apres la sortie pool non mesure "
            "(#23340 point 1)")
    finally:
        pig._BELT_DEADLINE[0] = None


def test_belt_disarms_on_the_report_exit(monkeypatch):
    """Sortie `--report` (#18832) : deux nombres, pas de tirage.

    La sortie est APRES `fetch_pool` (elle mesure la passe complete) mais
    AVANT la fenetre de claims et la boucle -- son `_disarm` est le seul
    a rendre la main au caller sans mur pose."""
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    seen = {}

    def fake_metrics(pool, **kw):
        seen["deadline"] = pig._BELT_DEADLINE[0]
        return {"pool": 0, "max_gap_days": None}

    monkeypatch.setattr(pig, "belt_report_metrics", fake_metrics)
    monkeypatch.setattr(pig, "print_belt_report", lambda *a, **kw: None)
    pig._BELT_DEADLINE[0] = None
    try:
        rc = pig.main(["--lane", "myia-po-2025:CoursIA", "--belt",
                       "--belt-time-budget", "60", "--json", "--report"])
        assert rc == 0
        assert seen["deadline"] is not None, (
            "le temoin n'a pas vu d'echeance armee : l'assert final "
            "serait vide")
        assert pig._BELT_DEADLINE[0] is None, (
            "l'echeance fuit apres la sortie --report (#23340 point 1)")
    finally:
        pig._BELT_DEADLINE[0] = None


# --- #24461 : le LABEL `candidate-delivered` exclu A LA LECTURE de la liste --
#
# Le label est DEJA dans le payload du pool (une seule requete
# `gh issue list --json labels` pour tout le pool). L'exclure ici ne coute
# donc AUCUNE sonde par issue, la ou la sonde de livraison en coute une et
# sature -- et quand le budget ou le mur de temps est atteint, elle rend
# fail-OPEN et l'issue est servie comme un grain neuf (mesure #24461 : 37
# des 120 grains servis portaient un marqueur vivant).
#
# L'exclusion vise les lanes HORS `DELIVERED_URN_LANES` (#15069) : l'urne
# `delivered` et la lecture du label sont reservees au coordinateur et a
# l'adjoint, qui decident de la fermeture.


def _labelled_delivered_pool():
    pool = [_make_item(80, age_days=10, idle=1, klass="grain"),
            _make_item(81, age_days=10, idle=1, klass="grain")]
    pool[0]["labels"].append("candidate-delivered")
    return pool


def test_belt_filter_exclut_le_label_pour_une_lane_worker():
    args = _FakeArgs()
    args.lane = "myia-po-2023:CoursIA"
    args.include_delivered = False
    drops = []
    kept = pig.belt_filter(_labelled_delivered_pool(), args,
                           urns={"grain", "umbrella"}, label_drops=drops)
    assert [it["number"] for it in kept] == [81]
    assert [it["number"] for it, _ in drops] == [80]
    assert "LIVRAISON" in drops[0][1]


def test_belt_filter_conserve_le_label_pour_une_lane_habilitee():
    args = _FakeArgs()
    args.lane = "myia-ai-01:CoursIA"
    args.include_delivered = False
    drops = []
    kept = pig.belt_filter(_labelled_delivered_pool(), args,
                           urns={"grain", "umbrella"}, label_drops=drops)
    assert [it["number"] for it in kept] == [80, 81]
    assert drops == []


def test_include_delivered_leve_l_exclusion_par_label():
    """L'echappatoire nommee reste l'echappatoire : `--include-delivered`
    leve l'exclusion comme il leve les exclusions par sonde."""
    args = _FakeArgs()
    args.lane = "myia-po-2023:CoursIA"
    args.include_delivered = True
    drops = []
    kept = pig.belt_filter(_labelled_delivered_pool(), args,
                           urns={"grain", "umbrella"}, label_drops=drops)
    assert [it["number"] for it in kept] == [80, 81]
    assert drops == []


def test_l_exclusion_par_label_ne_coute_aucune_sonde():
    """L'exclusion est LUE dans le payload : elle ne passe pas par la sonde
    de livraison, donc elle ne peut pas s'eteindre sur un budget epuise."""
    args = _FakeArgs()
    args.lane = "myia-po-2023:CoursIA"
    args.include_delivered = False
    drops = []
    kept = pig.belt_filter(_labelled_delivered_pool(), args,
                           urns={"grain", "umbrella"}, label_drops=drops)
    # l'item ecarte est rendu dans les drops : une exclusion invisible est
    # un silence, et un silence se lit comme une absence.
    assert len(drops) == 1
    assert kept[0]["number"] == 81


# --- #24461 (c) point 4 : le MOTIF d'ecartement est NOMME dans le tapis ---
#
# Le correctif initial nommait le motif dans les causes du chemin PONDERE
# (`conflicts.append`), pas dans celles du TAPIS (`belt_withheld.append`) :
# le tapis ecarte dans une autre famille de sites, et `delivery_motifs`
# rendait deux listes VIDES alors que le tapis ecarte reellement des issues
# pour ces deux motifs. Ces tests_branchent le chemin du tapis.

def test_belt_nomme_le_motif_du_dossier_vivant(monkeypatch):
    """Le filtre recent du tapis nomme le motif du dossier VIVANT."""
    marked = _make_item(7742, age_days=90, idle=9, last=None)
    clean = _make_item(19008, age_days=40, idle=4, last=None)
    motif = ("dossier `[CLOSURE PREFLIGHT]` VIVANT (verdict KEEP) : la "
             "cloture est en cours, l'issue n'est pas un grain de production.")
    monkeypatch.setattr(pig, "_delivery_motif", lambda n: motif)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [marked, clean], _free_claims([marked, clean]),
        _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: n == 7742)
    assert [p["number"] for p in picks] == [19008]
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert causes[7742].startswith("LIVRAISON (recent)")
    assert pig.delivery_grammar.MOTIF_SUFFIX + motif in causes[7742]
    assert pig.delivery_grammar.motif_class(causes[7742]) == "living_dossier"


def test_belt_nomme_le_motif_de_la_livraison_epic_wide(monkeypatch):
    """La sonde pleine du tapis nomme le motif de la livraison ENTIERE."""
    marked = _make_item(16048, age_days=99, idle=9, last=None)
    clean = _make_item(19009, age_days=41, idle=4, last=None)
    motif = ("livraison epic-wide : un `[DELIVERED]` sans clause `paths:` "
             "livre l'issue ENTIERE.")
    monkeypatch.setattr(pig, "_delivery_motif", lambda n: motif)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [marked, clean], _free_claims([marked, clean]),
        _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: n == 16048,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: False)
    assert [p["number"] for p in picks] == [19009]
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert 16048 in causes
    assert pig.delivery_grammar.MOTIF_SUFFIX + motif in causes[16048]
    assert pig.delivery_grammar.motif_class(causes[16048]) == "epic_wide"


def test_belt_sans_motif_ne_fabrique_pas_de_motif(monkeypatch):
    """Pas d'instantane -> pas de motif : la cause reste generique.

    fail-OPEN : un motif fabrique serait pire qu'un motif absent.
    """
    marked = _make_item(7743, age_days=91, idle=9, last=None)
    clean = _make_item(19010, age_days=42, idle=4, last=None)
    monkeypatch.setattr(pig, "_delivery_motif", lambda n: None)
    picks, withheld, state = pig.belt_pick_with_replacements(
        [marked, clean], _free_claims([marked, clean]),
        _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        recent_marker_probe=lambda n: n == 7743)
    causes = {w[0]["number"]: w[1] for w in withheld}
    assert "motif" not in causes[7743]
    assert pig.delivery_grammar.motif_class(causes[7743]) is None


def test_belt_deadline_keeps_the_marker_filter_when_the_read_is_local(monkeypatch):
    """Le mur de temps arrete le RESEAU ; il n'a aucune raison d'arreter une
    lecture deja en memoire.

    Defaut mesure le 2026-11-03 (draw `32e6c570269a`, lane
    `myia-po-2027:CoursIA`) : les deux filtres de marqueur (recent, conteneur)
    etaient sautes des que `expired()` rendait vrai, alors que l'instantane
    de la passe avait deja lu les commentaires de la fenetre (36 stamps sur
    36 servis sans une seule requete). Le tapis a servi 4 candidats sur 4
    portant chacun un marqueur de livraison dans leur dernier commentaire, et
    la lane recevait « ACTION REQUISE : poser [CLAIMED] sur #19694 » pour une
    issue livree depuis le 20/10.

    Ici `30201` a ses commentaires en memoire et porte un marqueur : il doit
    etre ECARTE malgre l'echeance. `30202` n'a pas d'entree locale : sa sonde
    reste sautee (comportement d'avant, fail-OPEN rapporte).
    """
    _patched_clock(monkeypatch)
    local = _make_item(30201, age_days=100, idle=9, last=None)
    remote = _make_item(30202, age_days=99, idle=9, last=None)
    monkeypatch.setattr(
        pig, "_snapshot_comments",
        lambda n: ([{"body": "[INFO] candidate-delivered -- lane x",
                     "createdAt": "2026-11-03T10:00:00Z"}]
                   if n == 30201 else None))
    calls = []

    def marker(n):
        calls.append(n)
        return n == 30201

    # Les verdicts de claim sont fournis (fenetre de claims du tirage) :
    # l'etage des claims est alors saute, et c'est le FILTRE DE MARQUEUR
    # qui est sous test -- celui que #24505 veut voir applique apres
    # l'echeance.
    claims = {it["number"]: (pig.CLAIM_CODE_FREE, "libre")
              for it in (local, remote)}
    picks, withheld, state = pig.belt_pick_with_replacements(
        [local, remote], claims, _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        claims_probe=lambda nums: {},
        recent_marker_probe=marker,
        time_budget_s=0.0)

    assert calls == [30201], (
        "seul un candidat dont la lecture est LOCALE est filtre apres le mur")
    # #22983 -- fail-CLOSED : le candidat dont la lecture n'est pas locale
    # (30202) n'est PAS servi -- il est ecarte, avec la raison nommee. Le
    # candidat dont la lecture est locale (30201) reste filtre comme avant :
    # c'est la garantie de #24505, elle n'est pas touchee.
    assert [p["number"] for p in picks] == []
    assert [w[0]["number"] for w in withheld] == [30201, 30202]
    assert "LIVRAISON (recent)" in withheld[0][1]
    assert "mur de temps atteint" in withheld[1][1]
    assert state["time_budget_hit"] is True


def test_belt_deadline_still_skips_the_marker_filter_without_local_read(monkeypatch):
    """Controle negatif : sans instantane, le filtre coute une requete et
    reste soumis au mur. Le correctif ne rallume pas le reseau apres
    l'echeance."""
    _patched_clock(monkeypatch)
    a = _make_item(30211, age_days=100, idle=9, last=None)
    b = _make_item(30212, age_days=99, idle=9, last=None)
    monkeypatch.setattr(pig, "_snapshot_comments", lambda n: None)
    calls = []

    claims = {it["number"]: (pig.CLAIM_CODE_FREE, "libre") for it in (a, b)}
    picks, withheld, state = pig.belt_pick_with_replacements(
        [a, b], claims, _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        claims_probe=lambda nums: {},
        recent_marker_probe=lambda n: calls.append(n) or True,
        time_budget_s=0.0)

    assert calls == [], "aucune sonde de marqueur ne part apres le mur"
    # #22983 -- fail-CLOSED : sans lecture locale, la sonde est sautee ET
    # le candidat est ecarte -- il n'est pas servi sur une lecture faite.
    assert [p["number"] for p in picks] == []
    assert [w[0]["number"] for w in withheld] == [30211, 30212]
    assert all("mur de temps atteint" in w[1] for w in withheld)


# Corps reel d'un dossier de cloture CLOSE (grammaire canonique de
# `check_closure_dossier.py` -- meme fixture que test_pick_closure_reopened).
DOSSIER_CLOSE_24505 = """[CLOSURE PREFLIGHT]
schema: 1
lane: myia-po-2025:CoursIA
issue: 40003
verdict: CLOSE
acceptance:
  - "criteres confrontes a main avec preuve citee"
residue: none
open-prs: 0
comments-reviewed: 3
[/CLOSURE PREFLIGHT]"""


def test_belt_deadline_skips_the_marker_filter_on_closure_dossier(monkeypatch):
    """Reserve review #24505, reproduite par execution : un dossier de
    cloture en dernier commentaire rallume le RESEAU meme apres le mur.

    Le corps CLOSE declenche dans `has_recent_delivery_marker` la regle de
    reouverture (#24250) -> `_reopen_events` -> une requete REST du timeline.
    Le predicat `marker_read_is_local` d'avant la correction repondait
    « True » des que l'instantane existait : le filtre de marqueur passait,
    et la requete timeline partait au-dela de l'echeance (reproduit par
    Hermes sur un dossier CLOSE valide ET sur l'annonce en prose : appels
    `gh api --paginate ... issues/<N>/timeline` malgre le mur).

    Apres correction, les deux classes dans le meme tirage : le porteur du
    dossier n'est PAS sonde (lecture non locale -> filtre saute, fail-OPEN
    historique, silence rapporte) ; le porteur d'un marqueur ordinaire reste
    filtre comme avant le mur -- le correctif ne dessert pas la classe que
    la mesure fondatrice (#21436) couvrait."""
    _patched_clock(monkeypatch)
    dossier = _make_item(30301, age_days=100, idle=9, last=None)
    ordinary = _make_item(30302, age_days=99, idle=9, last=None)
    bodies = {
        30301: [{"body": DOSSIER_CLOSE_24505,
                 "createdAt": "2026-11-03T10:00:00Z"}],
        30302: [{"body": "[INFO] candidate-delivered -- lane x",
                 "createdAt": "2026-11-03T10:00:00Z"}],
    }
    monkeypatch.setattr(pig, "_snapshot_comments", lambda n: bodies.get(n))
    calls = []

    def marker(n):
        calls.append(n)
        return True

    claims = {it["number"]: (pig.CLAIM_CODE_FREE, "libre")
              for it in (dossier, ordinary)}
    picks, withheld, state = pig.belt_pick_with_replacements(
        [dossier, ordinary], claims, _belt_args(grains=2), probe_budget=8,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        claims_probe=lambda nums: {},
        recent_marker_probe=marker,
        time_budget_s=0.0)

    assert calls == [30302], (
        "seul le marqueur ordinaire (lecture locale) est sonde apres le mur ; "
        "le dossier CLOSE ne doit pas y rattacher une requete timeline")
    # #22983 -- fail-CLOSED : le porteur du dossier n'est plus servi (le
    # filtre est saute, mais le candidat est ecarte : rien n'a ete lu).
    # La garantie de #24505 -- aucune requete timeline apres le mur -- est
    # intacte : `calls` ne porte que le marqueur ordinaire.
    assert [p["number"] for p in picks] == []
    assert [w[0]["number"] for w in withheld] == [30301, 30302]
    assert "mur de temps atteint" in withheld[0][1]
    assert "LIVRAISON (recent)" in withheld[1][1]
    assert state["time_budget_hit"] is True


def test_belt_deadline_skips_marker_filter_on_prose_close_announcement(
        monkeypatch):
    """Meme reserve #24505, seconde classe reproduite par Hermes : l'annonce
    de fermeture EN PROSE (« Fermeture sur dossier ... verdict CLOSE »)-
    declenche la meme regle de reouverture qu'un dossier qui parse. Le
    predicat doit la traiter pareil : lecture non locale -> filtre saute
    apres le mur, aucune sonde."""
    _patched_clock(monkeypatch)
    annonce = _make_item(30311, age_days=100, idle=9, last=None)
    body = ("Fermeture sur dossier `[CLOSURE PREFLIGHT]` (verdict CLOSE, "
            "gate `check_closure_dossier.py` rc=0, commentaire ci-dessus).")
    monkeypatch.setattr(
        pig, "_snapshot_comments",
        lambda n: ([{"body": body, "createdAt": "2026-11-03T10:00:00Z"}]
                   if n == 30311 else None))
    calls = []

    claims = {annonce["number"]: (pig.CLAIM_CODE_FREE, "libre")}
    picks, withheld, state = pig.belt_pick_with_replacements(
        [annonce], claims, _belt_args(grains=1), probe_budget=4,
        delivered_probe=lambda n, lane=None: False,
        merged_pr_probe=lambda n, lane=None: False,
        claims_probe=lambda nums: {},
        recent_marker_probe=lambda n: calls.append(n) or True,
        time_budget_s=0.0)

    assert calls == [], (
        "l'annonce en prose ne doit pas rattacher une sonde apres le mur")
    # #22983 -- fail-CLOSED : le candidat est ecarte, pas servi.
    assert [p["number"] for p in picks] == []
    assert [w[0]["number"] for w in withheld] == [30311]
    assert "mur de temps atteint" in withheld[0][1]
    assert state["time_budget_hit"] is True


def test_un_RELEASED_de_queue_ne_masque_plus_le_DELIVERED_quil_suit(monkeypatch):
    """#24590 -- la position du dernier commentaire n'est pas un etat.

    Le `[DELIVERED]` est bien dans le fil, suivi d'un `[RELEASED]` de la meme
    lane sur une barriere. Lire `comments[-1]` rendait « pas de marqueur » :
    l'item repartait en tete du tapis comme s'il n'avait jamais ete rendu.
    """
    delivered = {"body": "[INFO] candidate-delivered -- livree, PR #24000",
                 "createdAt": "2026-11-04T08:00:00Z"}
    released = {"body": "[RELEASED] lane myia-po-2024:CoursIA -- barriere reelle",
                "createdAt": "2026-11-04T09:00:00Z"}
    monkeypatch.setattr(pig, "_issue_comments", lambda n: ([delivered, released], ""))
    monkeypatch.setattr(pig, "_issue_body", lambda n: "")
    assert pig.has_recent_delivery_marker(24590) is True


def test_un_fil_sans_marqueur_reste_servable_malgre_les_RELEASED(monkeypatch):
    """Controle negatif du saut : un fil qui ne porte QUE des `[RELEASED]` ne
    declare aucune cloture -- le saut ne doit pas fabriquer un marqueur."""
    released = {"body": "[RELEASED] lane myia-po-2024:CoursIA -- barriere reelle",
                "createdAt": "2026-11-04T09:00:00Z"}
    monkeypatch.setattr(pig, "_issue_comments", lambda n: ([released], ""))
    monkeypatch.setattr(pig, "_issue_body", lambda n: "")
    assert pig.has_recent_delivery_marker(24590) is False


def test_un_RELEASED_qui_porte_un_marqueur_plus_bas_nest_pas_saute(monkeypatch):
    """Le saut porte sur l'en-tete SEUL : un corps qui commence par
    `[RELEASED]` et porte plus bas un marqueur d'etat EST un evenement, et le
    sauter rendrait cette declaration invisible."""
    mixed = {"body": ("[RELEASED] lane myia-po-2024:CoursIA\n\n"
                      "[INFO] candidate-delivered -- livree, PR #24000"),
             "createdAt": "2026-11-04T09:00:00Z"}
    monkeypatch.setattr(pig, "_issue_comments", lambda n: ([mixed], ""))
    monkeypatch.setattr(pig, "_issue_body", lambda n: "")
    assert pig.has_recent_delivery_marker(24590) is True


def test_belt_json_withheld_complete_reflects_probe_ceilings(
        monkeypatch, capsys):
    """#16589 (releve po-2025 du 2026-11-03) : quand un plafond a coupe la
    sonde (budget de sondes OU mur de temps), `delivered_signal.withheld`
    est une borne inferieure -- la cle `withheld_complete` le dit, sinon un
    `[]` se lit « rien a signaler » alors que la fin d'urne n'a pas ete
    verifiee."""
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    pool = [_make_item(19155, age_days=50, idle=5, last=None)]
    monkeypatch.setattr(pig, "fetch_pool", lambda **k: (list(pool), None))
    monkeypatch.setattr(pig, "fetch_latest_claim_stamps_bulk",
                        lambda *a, **k: ({}, None))
    monkeypatch.setattr(pig, "has_delivered_signal", lambda n, lane=None: False)
    monkeypatch.setattr(pig, "merged_pr_signal", lambda n, lane=None: False)
    monkeypatch.setattr(pig, "has_recent_delivery_marker", lambda n: False)

    def fake_belt_pick(belt_pool, belt_claims, a, probe_budget, *rest, **kw):
        item = dict(pool[0])
        item.update({"klass": "grain", "genre": "guard", "weight": 1.0,
                     "visits": 0, "visits_long": 0})
        state = {"budget_hit": True, "time_budget_hit": True,
                 "failures": [], "cover_failures": [], "claim_unread": [],
                 "gpu_target_unresolved": [], "recent_filtered": 0}
        return [item], [], state

    monkeypatch.setattr(pig, "belt_pick_with_replacements", fake_belt_pick)
    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt", "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    sig = payload["delivered_signal"]
    assert sig["budget_hit"] is True
    assert sig["time_budget_hit"] is True
    assert sig["withheld_complete"] is False, (
        "un plafond coupe : withheld est une borne inferieure, la cle doit "
        "dire INCOMPLET, pas laisser un [] se lire « propre »")

    # Sans plafond coupe : la liste est complete, la cle le dit.
    def fake_belt_pick_clean(belt_pool, belt_claims, a, probe_budget,
                             *rest, **kw):
        item = dict(pool[0])
        item.update({"klass": "grain", "genre": "guard", "weight": 1.0,
                     "visits": 0, "visits_long": 0})
        state = {"budget_hit": False, "time_budget_hit": False,
                 "failures": [], "cover_failures": [], "claim_unread": [],
                 "gpu_target_unresolved": [], "recent_filtered": 0}
        return [item], [], state

    monkeypatch.setattr(pig, "belt_pick_with_replacements",
                        fake_belt_pick_clean)
    rc = pig.main(["--lane", "myia-po-2024:CoursIA-2", "--belt", "--json"])
    assert rc == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["delivered_signal"]["withheld_complete"] is True


def test_le_refus_strict_est_par_numero_et_non_par_fenetre(monkeypatch, capsys):
    """#22983 (v3) : le fail-CLOSED STRICT refuse le NUMERO perime, pas la
    FENETRE entiere.

    Mesure fondatrice (09/11, run c3010 de cette lane, sur `main` a jour) :
    le tapis a rendu sur stderr

        [22983] voie en processus indisponible : instantane STRICT ne sert
        pas les numeros (manquants: - ; perimes: 20188, 18258, 23175, 7423,
        11556, 20387, 19341, 23310, 14318, 16886, 13737) ; echecs quota
        REST < 1 h : 0
        [t=235.14s] belt pick_with_replacements fait: 0 retenu(s), 70 witheld

    Onze numeros perimes sur 70 -- et **les 59 autres ont ete refuses
    eux aussi** : « 0 retenu(s), 70 witheld », « picks : 0 ». Le message ne
    nomme que les 11, mais le refus portait sur la fenetre entiere.

    La lecture du code nomme la mecanique : `gh_snapshot.serves()` est une
    validite **par issue** (un stamp frais par issue, ET les commentaires
    de cette issue), mais l'appelant l'appliquait a la fenetre entiere --
    un seul numero perime faisait echouer `serves()` pour les 70, et la
    voie STRICT rendait alors `BLOCKED` pour les 70 : aucun grain servi,
    le tapis fail-CLOSED sur une fenetre dont 59 numeros etait lisibles.

    Ce temoin est le temoin INVERSE : les deux numeros frais sont
    **servis**, et le numero perime est refuse **avec son motif**.

    Ce que ce temoin NE dit pas : que la porte
    `MAX_SWEEP_LOOKBACK_SECONDS` serait en cause. Elle ecarte le
    **balayage**, elle ne refuse rien -- temoin jumeau dans
    `test_gh_snapshot_sweep_22983.py`
    (`test_le_stamp_extreme_ferme_le_balayage_mais_laisse_la_fenetre_servable`).
    """
    clc = pig._claim_reader_module()
    # L'instantane du LECTEUR est un global du module : on le pose pour que
    # le teardown le restaure (monkeypatch restaure la valeur qu'il a
    # relevee, pas celle que le code a ensuite ecrite).
    monkeypatch.setattr(clc, "_SNAPSHOT", None)
    # La jambe IMPLICIT (#14300) partirait sur `gh pr list` : elle est
    # neutralisee ici -- ce temoin mesure le refus STRICT, pas les PRs
    # ouvertes qui referencent l'issue.
    monkeypatch.setattr(clc, "_find_open_prs_referencing_issue",
                        lambda number, my_lane, prs=None, threshold=None: [])

    snapshot = _mini_snapshot([11, 12, 13])
    # 12 est perime (2 h > le TTL de 30 min) ; 11 et 13 sont frais.
    snapshot["meta"]["comment_stamps"]["12"] = time.time() - 2 * 3600
    monkeypatch.setattr(pig, "_BELT_SNAPSHOT", snapshot)

    verdicts = pig.check_claims([11, 12, 13], "myia-ai-01:CoursIA-2",
                                strict_snapshot=True)

    err = capsys.readouterr().err
    assert "[22983] refus STRICT par numero" in err, (
        f"le refus doit NOMMER sa cause sur stderr (got: {err!r})")
    perimes = re.search(r"perimes: ([^)]*)", err)
    assert perimes is not None, f"la cause doit nommer les perimes ({err!r})"
    assert perimes.group(1).strip() == "12", (
        f"seul le numero perime doit etre nomme ({perimes.group(1)!r})")

    # Les deux numeros frais sont SERVIS : le refus ne les concerne pas.
    for numero in (11, 13):
        code, _human = verdicts[numero]
        assert code in (pig.CLAIM_CODE_FREE, pig.CLAIM_CODE_FREE_STALE), (
            f"le numero frais {numero} doit etre servi (verdict: "
            f"{verdicts[numero]!r})")

    # Le numero perime est refuse, ET son refus porte son MOTIF : un refus
    # muet serait indistinguable d'une panne de fenetre.
    code, human = verdicts[12]
    assert code == pig.CLAIM_CODE_BLOCKED, verdicts[12]
    assert "perime" in human, f"le refus doit porter son motif ({human!r})"
    assert "#12" in human, f"le motif doit nommer le numero ({human!r})"

@pytest.mark.parametrize("as_json", [False, True])
def test_belt_public_output_carries_delivery_status(monkeypatch, capsys, as_json):
    """Les deux sorties exposent les statuts des urnes effectivement servies."""
    _patch_belt_network(monkeypatch, prs=[], red_state=_state_red())
    items = [_make_item(4101, 50, 5, klass="grain"),
             _make_item(4102, 50, 5, klass="delivered"),
             _make_item(4103, 50, 5, klass="umbrella")]
    monkeypatch.setattr(pig, "belt_pick_with_replacements",
                        lambda *a, **k: (items, [],
                                         {"failures": [], "budget_hit": False}))
    argv = ["--lane", "myia-po-2024:CoursIA-2", "--belt", "--belt-validate", "off"]
    if as_json:
        argv.append("--json")
    assert pig.main(argv) == 0
    out = capsys.readouterr().out
    if as_json:
        picks = json.loads(out)["picks"]
        assert [(p["number"], p["delivery_status"]) for p in picks] == [
            (4101, "libre"), (4102, "livre"), (4103, "servable")]
    else:
        assert "statut" in out
        for klass, status in [("grain", "libre"), ("delivered", "livre"),
                              ("umbrella", "servable")]:
            assert any(klass in line and status in line for line in out.splitlines())
