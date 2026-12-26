#!/usr/bin/env python3
"""Saturation par ZONE D'ATTERRISSAGE -- l'axe que le picker n'avait pas.

Contexte (#13420, mandat user 2026-08-28, cinquieme rappel sur la monoculture).

Le picker `pick_idle_grain.py` amortit deja l'affluence de flotte, mais son
compteur est indexe par **issue** (`fetch_visits`). C'est precisement ce que la
monoculture du 2026-08-22..28 a defait : l'EPIC #12373 a ete decoupe en NEUF
issues filles (une par paire d'algorithmes), donc chaque fille n'a recu que 1
ou 2 PRs et n'a subi AUCUN amortissement -- pendant que la flotte deposait sept
notebooks `MGS-2x-<Algo>-vs-Mealpy` dans le MEME repertoire.

Le compteur par issue **recompense donc le partitionnement fin** : plus une
veine est decoupee, plus elle est invisible. La zone d'atterrissage ferme ce
trapdoor parce qu'elle n'est pas partitionnable -- on peut eclater un EPIC en
cent issues, on ne peut pas eclater un repertoire.

Mesure fondatrice du 2026-08-28 (fenetre 14 j, 400 PRs mergees) :

    13 neufs / 22 PRs   MyIA.AI.Notebooks/ML/DataScienceWithAgents
     7 neufs /  9 PRs   MyIA.AI.Notebooks/GenAI/Texte
     5 neufs / 16 PRs   MyIA.AI.Notebooks/Search/Part4-Metaheuristics

Aucune de ces trois zones n'etait visible d'aucun garde. La premiere n'avait
ete nommee par personne.

Usage
-----
    python scripts/coordination/series_saturation.py --json
    python scripts/coordination/series_saturation.py --days 7

Depuis #26364 (tranche T7), la couche de DECISION (rattachements, zones,
polarite, age de livraison) vit dans `series_saturation_decision.py`, un
module pur -- ni disque, ni reseau, ni horloge. Ce fichier-ci reste
l'organe de MESURE et re-exporte les noms extraits.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

# #13737 tranche 2 : gh_payload_cache est reloge dans scripts/ci/. L'insert
# passe AVANT l'import : l'invocation documentee
# (``python scripts/coordination/series_saturation.py``) echouait avant lui
# (ModuleNotFoundError) -- ordre corrige au passage.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
from gh_payload_cache import PayloadCache, cache_key  # noqa: E402

# Le fetcher par **tranches de dates** (`ci/`, meme depot). Ce module
# reproduisait a la main la classe de defaut que ce fichier resout : un
# `--search` unique passe par l'API de recherche, qui plafonne le jeu de
# resultats, et la troncature emporte les plus **anciennes** -- exactement les
# livraisons qu'une fenetre longue existe pour voir (#19209). Le helper
# retrecit une tranche saturee et **leve** plutot que de rendre un corpus
# tronque. Import par chemin de dossier, comme `variation_adjacency_guard.py`.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
from fetch_merged_prs_since import (  # noqa: E402
    SLICE_ANCHOR,
    SLICE_DAYS,
    aligned_boundaries,
    fetch as fetch_merged_window,
    fetch_rest as fetch_merged_rest,
    run_gh as fetch_slice_raw,
)


# #26364 tranche T7 : la couche de DECISION de la saturation vit dans
# `series_saturation_decision.py` (pure : ni disque, ni reseau, ni horloge).
# L'organe la RE-EXPORTE sous ses anciens noms : le comportement observable
# et les appelants (`pick_idle_grain`, `check_epic_charter`, les tests) ne
# changent pas.
from series_saturation_decision import (  # noqa: E402
    BALANCED,
    CONSOLIDATION,
    DELIVERY_DELIVERED,
    DELIVERY_EMPTY_CORPUS,
    DELIVERY_NONE_IN_WINDOW,
    DELIVERY_UNAVAILABLE,
    EXPANSION,
    IMBALANCED,
    NEUTRAL,
    NEW_NB_MIN_ADDITIONS,
    NO_REMEDY,
    REPO,
    RUNAWAY,
    RUNAWAY_MIN_LANDED,
    RUNAWAY_RATIO,
    _CAMEL_RE,
    _CONSOLIDATION_RE,
    _DECL_RE,
    _EPIC_PARENT_HEAD_LINES,
    _EPIC_PARENT_RE,
    _EXPANSION_RE,
    _PARENT_RE,
    _PREV_RE,
    _REF_RE,
    _TRACKER_TRANCHES_RE,
    _informative,
    _is_distinctive,
    _is_series,
    _rest_slice_key,
    cited_issues,
    delivery_factor,
    enrich_parent_families,
    family_from_text,
    family_of,
    is_area_umbrella,
    is_runaway,
    last_delivery_per_issue,
    measure_delivery,
    parent_issue,
    polarity,
    resolve_family,
    saturation,
    zone_balance,
    zone_umbrellas,
    zone_verdict,
)


# Fenetre. Le compteur par issue du picker tourne sur 1 jour -- correct pour
# une lane qui pilonne une issue, aveugle a un rollout qui avance d'un
# notebook par jour pendant une semaine. La monoculture MGS a couru du 22 au
# 28 aout : chaque jour, pris seul, avait l'air calme.
DEFAULT_WINDOW_DAYS = 14

# Mode --belt (cf #18832, #18866) : la fenetre par defaut (14 j) oublie les
# livraisons au-dela, et `belt_sort_key` reclasse alors l'issue a sa date
# de creation (comme si elle n'avait jamais ete servie). Une vieille issue
# servie il y a 15 a 30 jours passe devant une issue de juin-aout que
# personne n'a jamais servie, ce qui contredit la regle du tapis. La
# fenetre doit etre nettement plus longue qu'un tour complet de la file :
# avec ~100 grains/jour et ~500 issues ouvertes, un tour fait ~5 j, et
# une lane a regime lent (10-20 grains/jour) complete un tour en 25-50 j.
# 90 j couvrent les deux regimes. Le corpus n'est PAS borne par la fenetre :
# il est ramene par tranches de dates (#19209), donc une fenetre longue rend
# bien tout ce qui a ete merge dessus.
BELT_WINDOW_DAYS = 90

# Amortissement plus mordant que celui par issue : une zone qui a deja recu
# quatre notebooks neufs dans la quinzaine n'a pas besoin du cinquieme.
SERIES_SCALE_DEFAULT = 2.0

# Champs demandes aux PRs mergees. `files` est necessaire au tapis
# (`family_of` en derive la zone d'atterrissage) et c'est le champ le plus
# cher : il est demande une fois, pas par tranche supplementaire.
MERGED_FIELDS = "number,title,body,files,mergedAt"

# Meme jeu SANS `files`. L'API REST `/pulls` ne porte pas ce champ : un
# appelant qui ne lit que le numero, le titre, le corps et la date de merge
# peut donc etre servi par l'API de BASE, qui n'est pas saturee comme
# l'API de recherche (cf `fetch_merged`).
MERGED_FIELDS_NO_FILES = "number,title,body,mergedAt"

# TTL des tranches de dates CLOSES (#19236). Une PR mergee est immuable ; seul
# un edit de body apres merge peut faire devier une tranche close, et la
# fenetre du tapis est de 90 j. 30 j bornent cette derive tout en rendant les
# tranches passees effectivement permanentes a l'echelle d'un tour de file --
# sans quoi chaque lane repayait le corpus entier a l'expiration du cache
# global (mesure #19236 : 7 min 25 s a froid, toutes les heures).
PAST_SLICE_TTL_SECONDS = 30 * 24 * 3600


def fetch_merged(
    days: int,
    now: dt.datetime | None = None,
    *,
    fields: str = MERGED_FIELDS,
    cache: PayloadCache | None = None,
    cache_mode: str = "off",
    cache_status: dict[str, dict[str, Any]] | None = None,
    cache_ttl_seconds: float = 60 * 60,
    slice_stats: dict[str, int] | None = None,
    transport_out: dict[str, str] | None = None,
) -> tuple[list[dict], str | None]:
    """PRs mergees sur la fenetre, avec leurs fichiers.

    Le filtre de date est **serveur** (`--search "merged:>=..."`). `gh pr list
    --state merged --limit N` trie par date de CREATION : couper a N puis
    filtrer sur `mergedAt` cote client laisse tomber toute PR creee avant la
    coupe mais mergee dans la fenetre (mesure du 2026-08-23 : 101 pechees
    contre 181 reelles, 44 % de la population absente). Cle de tri != cle de
    filtre est un faux silencieux.

    Depuis #19236, la fenetre est cachee **par tranche de dates** en plus de
    l'entree globale : une tranche close (`until <= jour courant`) a une TTL
    longue (`PAST_SLICE_TTL_SECONDS`) et n'est plus re-telechargee, seule la
    tranche vive qui contient aujourd'hui repaie une requete. C'est ce qui
    ramene le tapis a UN appel reseau a chaud au lieu des ~30 tranches.

    ## Le transport depend des CHAMPS demandes (#24823)

    Deux voies, deux API, deux plafonds :

    - **recherche** (`gh pr list --search`) : c'est la SEULE voie qui
      produit `files` -- et elle est saturee pour le compte partage
      (30 requetes/minute, 1000 resultats par jeu).
    - **base** (`gh api repos/<owner>/<repo>/pulls`) : 5000 requetes/heure,
      mais `/pulls` ne porte PAS `files`.

    Le choix se fait donc sur les champs demandes : `files` dans le jeu ->
    recherche ; `files` absent -> base d'abord, recherche en SECOURS.
    L'echec des deux LEVE (corpus vide + erreur) : jamais un corpus
    tronque qui dirait complet.
    """
    now = now or dt.datetime.now(dt.timezone.utc)
    start = (now - dt.timedelta(days=days)).date()
    # `files` est le champ que l'API REST `/pulls` ne sait pas produire :
    # c'est lui qui decide du transport.
    needs_files = "files" in {f.strip() for f in fields.split(",")}
    # Cle de cache : elle DOIT changer avec la methode de fetch. Les payloads
    # deja en cache ont ete ramenes par l'appel unique plafonne ; les rejouer
    # rendrait le corpus tronque que ce changement supprime (#19209).
    identity = [
        "gh", "pr", "list", "--repo", REPO, "--state", "merged",
        "--sliced-days", str(days),
        "--json", MERGED_FIELDS,
    ]
    if not needs_files:
        # Un espace de cache distinct : le corpus REST et le corpus recherche
        # n'ont ni les memes champs ni la meme provenance -- les melanger
        # sous une meme cle rendrait l'origine d'une tranche illisible.
        identity = [
            "gh", "api", "pulls", "--repo", REPO,
            "--window-days", str(days),
            "--json", fields,
        ]
    counter_snapshot = {"hits": 0, "fetches": 0, "slices": 0}

    def slice_run(since: str, until: str) -> list[dict]:
        """Une tranche servie par le cache, ou telechargee si elle est vive.

        La cle est le couple `(since, until)` de la tranche -- stable d'un
        jour a l'autre depuis que la grille est ancree (#19236). Une tranche
        servie en `stale` (refresh en echec) LEVE : composer un corpus melant
        des tranches fraiches et une tranche d'il y a 30 j, puis le cacher
        comme neuf au niveau global, rendrait la provenance illisible.
        """
        ttl = (PAST_SLICE_TTL_SECONDS
               if dt.date.fromisoformat(until) <= now.date()
               else cache_ttl_seconds)
        ident = [
            "gh", "pr", "list", "--repo", REPO, "--state", "merged",
            "--slice", since, until,
            "--json", fields,
        ]
        result = cache.get_or_fetch(
            cache_key(REPO, "series-slice", ident),
            ttl,
            lambda: fetch_slice_raw(since, until, fields),
            mode=cache_mode,
        )
        counter_snapshot["slices"] += 1
        if result.status == "hit":
            counter_snapshot["hits"] += 1
        else:
            # `bypass` n'est PAS un hit : `get_or_fetch` ne rend ce statut
            # qu'APRES avoir appele `fetch()` (mode `off`, ou echec
            # d'ecriture disque au moment de poser l'entree) -- la tranche
            # est telechargee. La compter comme hit faisait dire a la ligne
            # de synthese « N servie(s) depuis le cache » d'un corpus qui
            # venait de partir integralement en reseau (reserve Hermes
            # #19246 : en mode off, 4 appels reseau affiches « 4 servies,
            # 0 telechargee » au head ec761a4989).
            counter_snapshot["fetches"] += 1
        if result.status == "stale":
            raise RuntimeError(
                f"tranche {since}..{until} servie en cache stale apres echec "
                f"du refresh: {result.error or 'erreur inconnue'}"
            )
        return result.payload

    def fetch_raw_search() -> list[dict]:
        # Tranches de dates plutot qu'un `--search` unique : le corpus rendu
        # atteint le cutoff au lieu de s'arreter au plafond de l'API de
        # recherche, qui emportait les livraisons les plus anciennes (#19209).
        # Une tranche indecoupable LEVE -- jamais un corpus partiel qui aurait
        # l'air complet.
        return fetch_merged_window(
            since=start.isoformat(), fields=fields, today=now.date(),
            run=slice_run if cache is not None else None,
        )

    def fetch_raw_rest() -> list[dict]:
        """Le corpus REST, par TRANCHES DE DATES comme la voie recherche.

        L'API de base ne sait pas filtrer sur une date : la marche part
        de la page la plus RECENTE et s'arrete des que la page courante
        porte un item plus vieux que le debut de la tranche froide la
        plus ancienne. Une PR mergee apres le debut d'une tranche a son
        `updated_at` au plus tard a l'instant du merge -- donc
        `updated_at >= merged_at` -- la marche VOIT donc toutes les PRs
        de toutes les tranches qu'elle couvre.

        L'amortissement est le meme que la voie recherche (#19236) : les
        tranches closes sont servies par le cache, seule la tranche VIVE
        repart en reseau. Mesure du 2026-12-11 : la fenetre de 90 j vaut
        133 pages de l'API de base (~2,2 s la page, 189 s la fenetre
        entiere) -- sans amortissement, chaque tirage paierait la fenetre
        entiere ; avec, il paie les pages de la seule tranche froide.

        ## Les bornes sont ANCREES, sinon l'amortissement ne tient pas

        Une fenetre glissante (`now - days`) a un bord OLDEST qui bouge
        chaque jour : la tranche la plus ancienne change de clef tous les
        jours, donc elle est TOUJOURS froide, donc la marche repart du
        debut de la fenetre -- 189 s tous les jours (mesure du
        2026-12-11 : la fenetre de 90 j vaut 133 pages de l'API de
        base, ~2,2 s la page). Les bornes sont donc posees sur la GRILLE
        ancree (cf `SLICE_ANCHOR`) : la fenetre commence a la borne
        alignee ANTERIEURE au cutoff, donc la tranche la plus ancienne
        est un SURPLUS de moins de `SLICE_DAYS` jours, elimine ensuite
        par le filtre de fenetre. Toutes les clefs sont alors stables
        d'un jour a l'autre, et la marche ne couvre plus que la tranche
        VIVE.

        Deux invariants completent le dispositif :

        - la tranche VIVE est TOUJOURS remarche (une entree de cache
          d'une heure peut deja etre perimee, et son contenu change
          d'heure en heure) -- son contenu vient donc de la marche, pas
          d'une entree de cache plus recente qu'elle ;
        - le mode `refresh` remesure TOUT (comme la voie recherche) : il
          ne sert ni les tranches froides du cache, ni leurs contenus.
        """

        end_date = now.date() + dt.timedelta(days=1)
        offset = (start - SLICE_ANCHOR).days % SLICE_DAYS
        grid_start = start - dt.timedelta(days=offset)
        slices = [(a.isoformat(), b.isoformat())
                  for a, b in aligned_boundaries(grid_start, end_date, SLICE_DAYS)]
        if not slices:
            return []
        # La tranche VIVE est TOUJOURS froide : son entree de cache peut
        # etre perime (TTL d'une heure) et son contenu changer d'heure en
        # heure -- la servir sans la re-mesurer laisserait un trou.
        live_start = slices[-1][0]
        # La plus ANCIENNE tranche froide : c'est elle qui arrete la
        # marche. Une tranche close encore fraiche (entree presente et
        # age <= PAST_SLICE_TTL_SECONDS) est servie par le cache.
        #
        # Sans cache (ou cache desactive), TOUTES les tranches sont
        # froides : la marche couvre la fenetre entiere. Couvrir moins
        # laisserait un trou SILENCIEUX -- un corpus partiel qui dirait
        # complet.
        cached_payloads: dict[str, list[dict]] = {}
        if cache is None or cache_mode in {"off", "refresh"}:
            # `refresh` REMESURE TOUT, comme la voie recherche : il ne
            # sert ni les tranches froides du cache, ni leurs contenus.
            # Le servir quand meme donnerait un corps melange -- une
            # tranche d'il y a 30 j et une tranche d'hier -- dont la
            # provenance serait illisible.
            cold_from = grid_start.isoformat()
        else:
            cold_from = live_start
            # Les tranches CLOSES seulement : la tranche VIVE est remarche
            # a chaque fois (son contenu change d'heure en heure et son
            # entree de cache peut avoir plus d'une heure) -- la consulter
            # ici la ferait passer pour fraiche alors qu'elle ne l'est pas.
            for slice_since, slice_until in slices[:-1]:
                ttl = (PAST_SLICE_TTL_SECONDS
                       if dt.date.fromisoformat(slice_until) <= now.date()
                       else cache_ttl_seconds)
                entry = cache.peek(_rest_slice_key(slice_since, slice_until,
                                                    fields))
                if entry is None:
                    cold_from = min(cold_from, slice_since)
                    break
                payload, fetched_at = entry
                age = max(0.0, cache.clock() - fetched_at)
                if age > ttl:
                    cold_from = min(cold_from, slice_since)
                    break
                # La tranche est FRAICHE : son contenu fait foi, et il ne
                # vient pas de la marche. C'est ce qui permet a la marche
                # de s'arreter ici -- et ce qui garantit qu'un mode de
                # cache qui rafraichit quand meme (`refresh`) ne remplace
                # pas une tranche servie par une tranche vide.
                cached_payloads[slice_since] = list(payload or [])
        # La marche : elle s'arrete au debut de la plus ancienne tranche
        # froide, donc elle couvre TOUTES les tranches froides.
        walked = fetch_merged_rest(
            since=cold_from,
            until=end_date.isoformat(),
            repo=REPO,
        )
        if cache is None:
            return walked
        # Repartition par tranche : une PR va dans la tranche qui porte
        # sa date de MERGE (`merged_at`), pas celle de son `updated_at` --
        # une PR mergee avant la fenetre et editee apres ne doit pas
        # deplacer la tranche qui la contient.
        buckets: dict[str, list[dict]] = {s: [] for s, _ in slices}
        for pr in walked:
            day = (pr.get("mergedAt") or "")[:10]
            for slice_since, slice_until in slices:
                if slice_since <= day < slice_until:
                    buckets[slice_since].append(pr)
                    break
        corpus: list[dict] = []
        for slice_since, slice_until in slices:
            ttl = (PAST_SLICE_TTL_SECONDS
                   if dt.date.fromisoformat(slice_until) <= now.date()
                   else cache_ttl_seconds)
            # La charge utile d'une tranche : son contenu en cache s'il
            # est frais, sinon ce que la marche a rapporté. Jamais l'inverse
            # -- un cache vide remplace par la marche ne doit pas vider une
            # tranche deja mesuree.
            payload = cached_payloads.get(slice_since)
            if payload is None:
                payload = buckets[slice_since]
            # La tranche VIVE est REMESUREE a chaque fois : son contenu
            # change d'heure en heure et son entree de cache peut avoir
            # plus d'une heure -- la servir en `auto` laisserait passer
            # une entree plus ancienne que la marche qui vient de la
            # mesurer. `refresh` sur cette seule tranche force la
            # reecriture avec le contenu fraichement marche.
            mode = cache_mode
            if slice_since == live_start and cache_mode == "auto":
                mode = "refresh"
            result = cache.get_or_fetch(
                _rest_slice_key(slice_since, slice_until, fields),
                ttl,
                lambda p=payload: p,
                mode=mode,
            )
            if result.status == "stale":
                raise RuntimeError(
                    f"tranche REST {slice_since}..{slice_until} servie en cache "
                    f"stale apres echec du refresh: {result.error or 'erreur inconnue'}"
                )
            corpus.extend(result.payload or [])
        return corpus

    def fetch_raw() -> list[dict]:
        """Le corpus, par le transport que les CHAMPS demandes permettent.

        `files` absent -> l'API de BASE d'abord (elle n'est pas saturee
        comme l'API de recherche), la RECHERCHE en secours. `files`
        present -> la recherche SEULE (l'API de base ne le produit pas).
        """
        if needs_files:
            if transport_out is not None:
                transport_out["transport"] = "search"
            return fetch_raw_search()
        try:
            corps = fetch_raw_rest()
            used = "rest"
        except (subprocess.CalledProcessError, json.JSONDecodeError,
                subprocess.TimeoutExpired, OSError, RuntimeError, ValueError):
            # Le secours : l'echec de la voie de base ne laisse pas le
            # corpus vide -- la recherche sait produire `files` et le meme
            # corpus. Si elle echoue aussi, l'exception remonte et le
            # contrat fail-CLOSED d'en bas s'applique.
            corps = fetch_raw_search()
            used = "rest->search"
        if used == "rest":
            # Les tranches sont ANCREES : la tranche la plus ancienne est
            # un SURPLUS de moins de SLICE_DAYS jours devant le cutoff.
            # Le surplus est elimine ici -- sinon le corpus REST serait
            # plus large que la fenetre annoncee.
            corps = [pr for pr in corps
                     if (pr.get("mergedAt") or "")[:10] >= start.isoformat()]
        if transport_out is not None:
            transport_out["transport"] = used
        return corps

    try:
        cache_err = None
        cache_read_status = None
        if cache is None:
            prs = fetch_raw()
        else:
            result = cache.get_or_fetch(
                cache_key(REPO, "series" if needs_files else "series-rest",
                          identity),
                cache_ttl_seconds,
                fetch_raw,
                mode=cache_mode,
            )
            prs = result.payload
            cache_read_status = result.status
            if cache_status is not None:
                cache_status["series"] = result.as_dict()
            # Le resume de tranches ne va PAS dans `cache_status` : ce dict est
            # le contrat `nom -> verdict de cache` (une entree = un
            # CacheResult serialise), et ses consommateurs lisent
            # `entry["status"]`. Un compteur de tranches s'y lirait comme un
            # verdict de plus.
            if slice_stats is not None and counter_snapshot["slices"]:
                slice_stats.update(counter_snapshot)
            if result.status == "stale":
                cache_err = "cache stale apres echec du refresh: {}".format(
                    result.error or "erreur inconnue"
                )
        if cache_read_status in {"hit", "stale"}:
            prs = [
                pr for pr in prs
                if pr.get("mergedAt")
                and dt.datetime.fromisoformat(
                    pr["mergedAt"].replace("Z", "+00:00")
                ) >= now - dt.timedelta(days=days)
            ]
        return prs, cache_err
    except (subprocess.CalledProcessError, json.JSONDecodeError,
            subprocess.TimeoutExpired, OSError, RuntimeError) as exc:
        # `RuntimeError` vient du fetcher par tranches : une tranche
        # indecoupable refuse de rendre un corpus partiel. On rend l'ERREUR
        # (corpus vide + message), jamais un corpus tronque qui aurait l'air
        # complet -- c'est l'acceptance 3 de #19209.
        return [], "{}: {}".format(type(exc).__name__, exc)


def fetch_series_visits(
    days: int = DEFAULT_WINDOW_DAYS,
    *,
    cache: PayloadCache | None = None,
    cache_mode: str = "off",
    cache_status: dict[str, dict[str, Any]] | None = None,
    cache_ttl_seconds: float = 60 * 60,
) -> tuple[dict[str, dict], dict[int, str], str | None]:
    """``(zones, issue_to_family, erreur)``.

    En cas d'echec les deux structures sont vides ET l'erreur est non nulle :
    l'appelant doit dire que la saturation n'a pas ete MESUREE, jamais laisser
    un zero d'absence de mesure se lire comme un zero de saturation.
    """
    prs, err = fetch_merged(
        days,
        cache=cache,
        cache_mode=cache_mode,
        cache_status=cache_status,
        cache_ttl_seconds=cache_ttl_seconds,
    )
    if err and not prs:
        return {}, {}, err
    zones, i2f = saturation(prs)
    return zones, i2f, err


def main() -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--days", type=int, default=DEFAULT_WINDOW_DAYS)
    ap.add_argument("--top", type=int, default=12)
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()

    zones, i2f, err = fetch_series_visits(args.days)
    if err:
        payload = {"error": err, "measured": False}
        print(json.dumps(payload, ensure_ascii=False, indent=2) if args.json
              else "saturation NON MESUREE : " + err)
        return 1

    ranked = sorted(zones.items(),
                    key=lambda kv: (-kv[1]["new_notebooks"], -kv[1]["prs"]))
    if args.json:
        print(json.dumps(
            {"measured": True, "window_days": args.days,
             "zones": [{"family": f, **z} for f, z in ranked[:args.top]],
             "issues_mapped": len(i2f)},
            ensure_ascii=False, indent=2))
        return 0

    print("zones d'atterrissage -- fenetre {} j".format(args.days))
    for fam, z in ranked[:args.top]:
        print("  {:3d} notebooks neufs / {:3d} PRs   {}".format(
            z["new_notebooks"], z["prs"], fam))
    print("\n{} issues rattachees a une zone".format(len(i2f)))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
