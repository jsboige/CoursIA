#!/usr/bin/env python3
"""La reprise sur quota de `scripts/ci/measure_runner_demand.py` (#17397).

Ce que ces temoins verrouillent, et pourquoi chacun correspond a un vrai mode
d'echec mesure :

1. **quota epuise, reset proche** : l'organe attend le reset et rejoue le
   MEME appel. Mesure fondatrice (20/12) : la collecte 24 h est morte a
   04:19:26Z sur `HTTP 403 -- API rate limit exceeded for user ID`, apres
   ~50 min de collecte, sans rien ecrire (code 2). Le travail etait perdu ;
2. **le seau lu est celui qui a refuse** : l'heure du reset vient des
   EN-TETES de la reponse refusee, pas de `gh api rate_limit`. Mesure du
   20/12 a 04:32Z, meme jeton et meme seconde : la reponse refusee annonce
   `X-Ratelimit-Remaining: 0` et un reset a 04:43:25Z, pendant que
   `gh api rate_limit` rend 200 avec `core remaining=4380` et un reset a
   04:54:47Z. Les deux lectures decrivent deux fenetres differentes
   (ecart de 682 s) : lire le seau dans `/rate_limit` revient a attendre
   une fenetre qui n'est pas celle qui bloque ;
3. **la collecte ne perd pas son travail** : un 403 au milieu de la
   pagination des jobs ne doit pas interrompre la collecte -- c'est le meme
   defaut, vu du point de vue de l'appelant ;
4. **reset hors de la borne** : l'echec **nomme l'heure du reset**. Un
   abandon nu n'est pas rejouable ; un abandon nomme l'est ;
5. **quota revenu** : on rejoue sans attendre -- le reset est passe, un essai
   suffit ;
6. **5xx transitoire** : le comportement d'avant est conserve -- un 5xx se
   rejoue, il ne dit rien des donnees ;
7. **repli** : un `gh` qui n'ecrirait pas d'en-tetes fait retomber l'organe
   sur la lecture `/rate_limit`.

Aucun test ne touche le reseau : l'appel, la lecture du quota et l'attente
sont injectes ; l'horloge est fixe.

Run: python -m pytest scripts/tests/test_measure_runner_demand_rate_limit.py
"""
from __future__ import annotations

import importlib.util
from datetime import datetime, timezone
from pathlib import Path

import pytest

MODULE_PATH = Path(__file__).resolve().parents[1] / "ci" / "measure_runner_demand.py"
SPEC = importlib.util.spec_from_file_location(
    "measure_runner_demand_rate_limit", MODULE_PATH
)
mod = importlib.util.module_from_spec(SPEC)
assert SPEC.loader
SPEC.loader.exec_module(mod)

wqr = mod.wqr

MAINTENANT = 1_796_000_000.0
RATE_LIMIT_STDERR = (
    "gh: API rate limit exceeded for user ID 3159389. (HTTP 403)"
)
CORPS_403 = '{"message": "API rate limit exceeded for user ID 3159389."}'


def _lecture(restant: int, delai: float) -> "wqr.Lecture":
    """Un seau lu a la source : `remaining` et un reset a `delai` secondes."""
    return wqr.Lecture(ok=True, restant=restant, reset=MAINTENANT + delai)


def _instant() -> str:
    return datetime.fromtimestamp(MAINTENANT, tz=timezone.utc).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )


def _refuse(restant: int, reset: float, corps: str = CORPS_403) -> str:
    """La sortie de `gh api --include` pour une reponse refusee.

    C'est la forme reelle : les en-tetes, une ligne vide, puis le corps.
    Les en-tetes portent le seau qui a refuse -- c'est la seule source
    autoritee pour l'heure du reset.
    """
    entetes = (
        "HTTP/2.0 403 Forbidden\r\n"
        "Content-Type: application/json; charset=utf-8\r\n"
        f"X-Ratelimit-Remaining: {restant}\r\n"
        f"X-Ratelimit-Reset: {int(reset)}\r\n"
        "X-Ratelimit-Resource: core\r\n"
    )
    return entetes + "\r\n" + corps


def _executeur(reponses: list[tuple[int, str, str]]):
    """Rend un faux appel `gh api` qui consomme la reponse suivante."""
    appels: list[str] = []

    def _run(endpoint: str) -> tuple[int, str, str]:
        appels.append(endpoint)
        if len(appels) > len(reponses):
            raise AssertionError(f"appel inattendu : {endpoint}")
        return reponses[len(appels) - 1]

    _run.appels = appels  # type: ignore[attr-defined]
    return _run


def test_un_quota_epuise_proche_du_reset_attend_puis_rejoue_le_meme_appel():
    """Le cas de reference : 403 de quota, reset dans 60 s, puis reussite.

    L'organe doit attendre la duree decidee par `wait_quota_reset` (le delai
    plus la marge de 5 s), rejouer le MEME endpoint, et rendre la charge utile.
    """
    executer = _executeur(
        [
            (1, _refuse(0, MAINTENANT + 60.0), RATE_LIMIT_STDERR),
            (0, '{"workflow_runs": []}', ""),
        ]
    )
    dormis: list[float] = []

    resultat = mod.gh_api(
        "repos/o/r/actions/runs?page=1",
        executer=executer,
        lire=lambda: _lecture(0, 60.0),
        dormir=dormis.append,
        maintenant=lambda: MAINTENANT,
    )

    assert resultat == {"workflow_runs": []}
    assert len(executer.appels) == 2, "le meme endpoint doit etre rejoue"
    assert executer.appels[0] == executer.appels[1]
    assert dormis == [pytest.approx(65.0)], (
        "l'attente est celle decidee par l'organe de reset (60 s + 5 s de marge)"
    )


def test_le_seau_de_la_reponse_refusee_prime_sur_la_lecture_rate_limit():
    """Le seau lu est celui qui a refuse, pas celui annonce par `/rate_limit`.

    Mesure du 20/12 a 04:32Z : la reponse refusee annonce un seau epuise
    (reset dans 60 s) pendant que `gh api rate_limit` rend un seau sain
    (4 380 restantes). Lire `/rate_limit` ferait croire que rien ne bloque :
    l'organe rejouerait immediatement, sans attendre, et perdrait la
    collecte -- c'est exactement le defaut du 20/12.

    Ce temoin verrouille donc que la lecture `/rate_limit` est un REPLI, et
    qu'en presence des en-tetes elle n'est pas consultee.
    """
    executer = _executeur(
        [
            (1, _refuse(0, MAINTENANT + 60.0), RATE_LIMIT_STDERR),
            (0, '{"workflow_runs": []}', ""),
        ]
    )
    dormis: list[float] = []

    def _lire_rate_limit() -> "wqr.Lecture":
        raise AssertionError(
            "`/rate_limit` ne doit pas etre consulte quand la reponse "
            "refusee porte les en-tetes du seau"
        )

    resultat = mod.gh_api(
        "repos/o/r/actions/runs?page=1",
        executer=executer,
        lire=_lire_rate_limit,
        dormir=dormis.append,
        maintenant=lambda: MAINTENANT,
    )

    assert resultat == {"workflow_runs": []}
    assert dormis == [pytest.approx(65.0)], (
        "l'attente doit venir du reset annonce par la reponse refusee"
    )


def test_la_collecte_ne_perd_pas_son_travail_apres_un_403():
    """Le 403 survient au milieu de la pagination des jobs.

    C'est le defaut de la mesure du 20/12, vu de l'appelant : la collecte
    doit se terminer, pas abandonner la page en cours.
    """
    executer = _executeur(
        [
            (1, _refuse(0, MAINTENANT + 60.0), RATE_LIMIT_STDERR),
            (
                0,
                '{"jobs": [{"id": 1, "name": "build"}], "total_count": 1}',
                "",
            ),
        ]
    )
    dormis: list[float] = []

    jobs = mod.collect_jobs(
        "o/r",
        42,
        fetch=lambda endpoint: mod.gh_api(
            endpoint,
            executer=executer,
            lire=lambda: _lecture(0, 60.0),
            dormir=dormis.append,
            maintenant=lambda: MAINTENANT,
        ),
    )

    assert [job["id"] for job in jobs] == [1]
    assert dormis == [pytest.approx(65.0)]


def test_un_reset_hors_de_la_borne_nomme_l_heure_du_reset():
    """Reset a deux heures : l'organe abandonne, mais en nommant l'heure.

    L'heure rend le message REJOUABLE ; un abandon nu laisse l'operateur
    deviner. C'est le second defaut corrige par cette tranche.
    """
    executer = _executeur(
        [(1, _refuse(0, MAINTENANT + 7200.0), RATE_LIMIT_STDERR)]
    )
    attendu = datetime.fromtimestamp(
        MAINTENANT + 7200.0, tz=timezone.utc
    ).strftime("%Y-%m-%dT%H:%M:%SZ")

    with pytest.raises(mod.RateLimitError) as echec:
        mod.gh_api(
            "repos/o/r/actions/runs?page=1",
            executer=executer,
            lire=lambda: _lecture(0, 7200.0),
            dormir=lambda _s: pytest.fail("aucune attente attendue hors borne"),
            maintenant=lambda: MAINTENANT,
        )

    message = str(echec.value)
    assert attendu in message, (
        f"l'echec doit nommer l'heure du reset ({attendu}) : {message}"
    )
    assert "rejouer" in message


def test_un_quota_revenu_rejoue_sans_attendre():
    """Quota libre : un essai suffit, le runner n'est pas immobilise."""
    executer = _executeur(
        [
            (1, _refuse(4123, MAINTENANT + 60.0), RATE_LIMIT_STDERR),
            (0, '{"workflow_runs": []}', ""),
        ]
    )
    dormis: list[float] = []

    resultat = mod.gh_api(
        "repos/o/r/actions/runs?page=1",
        executer=executer,
        lire=lambda: _lecture(4123, 60.0),
        dormir=dormis.append,
        maintenant=lambda: MAINTENANT,
    )

    assert resultat == {"workflow_runs": []}
    assert dormis == [], "un quota libre ne doit immobiliser personne"


def test_un_gh_sans_entetes_retombe_sur_la_lecture_rate_limit():
    """Repli : sans en-tetes, l'organe lit le seau par `/rate_limit`.

    Le repli doit rester fonctionnel : c'est lui qui sert quand la reponse
    refusee ne porte pas les en-tetes du seau.
    """
    executer = _executeur(
        [
            (1, CORPS_403, RATE_LIMIT_STDERR),
            (0, '{"workflow_runs": []}', ""),
        ]
    )
    dormis: list[float] = []

    resultat = mod.gh_api(
        "repos/o/r/actions/runs?page=1",
        executer=executer,
        lire=lambda: _lecture(0, 60.0),
        dormir=dormis.append,
        maintenant=lambda: MAINTENANT,
    )

    assert resultat == {"workflow_runs": []}
    assert dormis == [pytest.approx(65.0)], (
        "le repli doit attendre le reset annonce par la lecture du seau"
    )


def test_un_5xx_transitoire_se_rejoue_sans_changer_le_contrat():
    """Le comportement d'avant est conserve : un 5xx se rejoue."""
    executer = _executeur(
        [
            (1, "", "gh: server error (HTTP 502)"),
            (0, '{"workflow_runs": []}', ""),
        ]
    )
    dormis: list[float] = []

    resultat = mod.gh_api(
        "repos/o/r/actions/runs?page=1",
        executer=executer,
        lire=lambda: _lecture(0, 60.0),
        dormir=dormis.append,
        maintenant=lambda: MAINTENANT,
    )

    assert resultat == {"workflow_runs": []}
    assert len(executer.appels) == 2
    assert dormis, "le backoff du 5xx reste en place"


def test_un_echec_de_collecte_non_related_au_quota_n_est_pas_reattendu():
    """Un 404 n'est pas un quota : il echoue sans attendre ni rejouer."""
    executer = _executeur([(1, "", "gh: Not Found (HTTP 404)")])

    with pytest.raises(mod.MeasurementError):
        mod.gh_api(
            "repos/o/r/actions/runs?page=1",
            executer=executer,
            lire=lambda: _lecture(0, 60.0),
            dormir=lambda _s: pytest.fail("aucune attente attendue hors quota"),
            maintenant=lambda: MAINTENANT,
        )

    assert len(executer.appels) == 1
