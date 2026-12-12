#!/usr/bin/env python3
"""La couche de DECISION de la file de consommation du gate de prevalidation
d'adjoint.

Le gate ``scripts/check_adjoint_prevalidation.py`` parle au reseau (les
lectures ``gh``, les lotissements paralleles) et a l'horloge (le budget de
passage, le chrono du run). Sa fonction ``build_queue`` melangeait les deux :
la LECTURE, qui est un effet (le reseau, les fils, le chrono), et la
DECISION, qui est la file elle-meme (la deduplication des demandes, le tri
oldest-first, le nommage des trous, le compte par verdict, les projections
consomme, la forme du payload publie).

Ce module ne parle a PERSONNE : il calcule des DECISIONS a partir de donnees
recues en parametre et rend le meme payload, au meme octet, qu'avant
l'extraction. La lecture et l'horloge restent dans l'organe.

Ce qui est decide ici
---------------------
* la DEDUPLICATION des PRs demandees : l'ordre de la demande est preserve
  (la lecture suit la demande), la liste publiee est triee par numero ;
* le TRI de la file : la plus ancienne d'abord (l'horodatage de creation), le
  numero de PR en departage -- l'ordre est STABLE ;
* le TRI des trous : par numero de PR, pour que deux passages sur le meme
  pool produisent le meme fichier ;
* les METRIQUES : le compte par verdict, la projection consomme (tentatives,
  succes, rejets par cause) et les chronometries (age du dossier, delai
  dossier -> merge) ;
* la FORME du payload publie, bloc ``run`` compris ;
* la POLITIQUE de relecture d'une PR : ce qui est transitoire (donc
  reessayable), combien de tentatives, et le recul entre deux tentatives ;
* la FORME de la ligne de suivi d'une PR classee.

Ce module porte aussi la DECISION de la PORTE PILE, c'est-a-dire le second
panneau de la file : la LECTURE de l'index pile (ce qu'une PR ouverte
apporte par rapport a `main`) est une MESURE, mais la porte elle-meme -- le
critere de sommet de pile, sa corroboration par le contenu des commits, le
partenaire recursif, la forme des raisons nommees -- est une DECISION. Elle
vit ici, avec le meme contrat : le module ne lit ni git ni le reseau, les
deux MESURES dont il a besoin (le patch-id d'un commit, le lien d'ancetre
entre deux refs) lui sont INJECTEES en parametre, resolues AU MOMENT DE
L'APPEL.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN code de
sortie et ne lit AUCUNE PR ; il DECIDE, l'organe LIT et rend.
``build_queue`` reste le seul point d'entree de la file, et le seul a parler
au reseau et a l'horloge ; ``build_stack_index`` reste le seul point d'entree
de la porte pile, et le seul a parler a git.
"""
from __future__ import annotations

import json
from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Callable, Mapping, Sequence

#: Motif porte par les PRs non lues parce que le budget de temps est epuise.
BUDGET_EXHAUSTED_MARKER = "budget de temps depasse"

#: Version du schema publie par la file.
SCHEMA = "1"

#: Signatures transitoires pour la relecture d'une PR. Meme famille que celle
#: de ``check_lane_claim.py`` et ``pr_gate.py`` : ce qui est MOTIF
#: D'ENVIRONNEMENT (reseau, quota, erreur de serveur) se relit, tout le
#: reste (PR introuvable, schema casse) echoue aussitot. Une erreur inconnue
#: n'est PAS transitoire : le defaut reste fatal.
TRANSIENT_READ_MARKERS = (
    "timed out",
    "timeout",
    "could not resolve host",
    "connection",
    "dial tcp",
    "temporary failure",
    "network",
    "rate limit",
    "http 429",
    "http 500",
    "http 502",
    "http 503",
    "http 504",
    "server error",
    "unexpected eof",
    "tls handshake",
)

#: Relectures consecutives permises pour UNE PR. Trois absorbent un hoquet ;
#: une panne de quota d'installation ne se franchit pas en quelques
#: secondes -- la PR reste illisible et la queue la nomme dans ``unknown``.
TRANSIENT_READ_ATTEMPTS = 3

#: Les reculs entre deux tentatives, en secondes.
TRANSIENT_READ_BACKOFF = (2.0, 5.0)


def parse_ts(value: Any) -> datetime | None:
    """ISO-8601 GitHub (``...Z``) vers datetime UTC aware, ou None.

    Lecture pure : une chaine illisible ne vaut pas d'horodatage, elle ne
    vaut pas non plus d'erreur -- l'appelant decide ce qu'il en fait.
    """
    if not value or not isinstance(value, str):
        return None
    try:
        return datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None


def is_transient_read_error(exc: BaseException) -> bool:
    """L'echec de lecture est-il transitoire (donc reessayable) ?

    Le motif decide : une erreur permanente est relancee aussitot, une
    erreur transitoire est reessayee avec un recul.
    """
    text = str(exc).lower()
    return any(marker in text for marker in TRANSIENT_READ_MARKERS)


def read_backoff(attempt: int) -> float:
    """Le recul a appliquer apres un echec de tentative, en secondes.

    Le recul ne croit pas au-dela de la derniere valeur : une panne de
    quota ne se franchit pas en quelques secondes.
    """
    return TRANSIENT_READ_BACKOFF[min(attempt, len(TRANSIENT_READ_BACKOFF) - 1)]


def dedupe_requested(prs: Sequence[int]) -> list[int]:
    """Les PRs demandees, sans doublon, dans l'ordre de la demande.

    L'ordre de la demande est preserve : la lecture suit la demande, et
    l'ordre de publication est decide ailleurs (par numero).
    """
    seen: set[int] = set()
    unique: list[int] = []
    for pr in prs:
        if pr in seen:
            continue
        seen.add(pr)
        unique.append(pr)
    return unique


def missing_after_budget(
    requested: Sequence[int], attempted: set[int]
) -> list[int]:
    """Les PRs demandees que le budget de temps a laisse de cote.

    L'ordre de la demande est conserve ; l'appelant nomme chaque trou.
    """
    return [pr for pr in requested if pr not in attempted]


def entry_sort_key(entry: Mapping[str, Any]) -> tuple[datetime, int]:
    """La cle de tri de la file : la plus ancienne d'abord, le numero en
    departage.

    Un horodatage illisible ne fait pas echouer la file : l'entree part a la
    fin, a la borne haute, comme avant l'extraction.
    """
    return (
        parse_ts(entry.get("created_at"))
        or datetime.max.replace(tzinfo=timezone.utc),
        entry.get("pr") or 0,
    )


def order_entries(
    entries: Sequence[Mapping[str, Any]],
) -> list[Mapping[str, Any]]:
    """La file, la plus ancienne d'abord, le numero de PR en departage.

    Le tri est STABLE : a age egal, l'ordre de la demande decide.
    """
    return sorted(entries, key=entry_sort_key)


def order_unknown(
    unknown: Sequence[Mapping[str, Any]],
) -> list[Mapping[str, Any]]:
    """Les trous de la file, par numero de PR.

    La lecture en parallele les rend dans l'ordre d'arrivee : deux passages
    sur le meme pool doivent produire le meme fichier.
    """
    return sorted(unknown, key=lambda item: item.get("pr") or 0)


def summarize_stats(values: Sequence[float]) -> dict[str, Any]:
    """Min/max/mean/median/count d'un echantillon.

    Vide = ``count: 0`` + ``None`` pour les autres champs, jamais une
    division par zero ni une cle absente. L'echantillon est derive des
    horodatages deja lus, et le contrat d'interface reste stable que
    l'echantillon soit vide ou non.
    """
    if not values:
        return {"count": 0, "min": None, "max": None, "mean": None, "median": None}
    ordered = sorted(values)
    n = len(ordered)
    total = sum(ordered)
    median = (
        ordered[n // 2]
        if n % 2 == 1
        else (ordered[n // 2 - 1] + ordered[n // 2]) / 2
    )
    return {
        "count": n,
        "min": ordered[0],
        "max": ordered[-1],
        "mean": total / n,
        "median": median,
    }


def queue_metrics(
    entries: Sequence[Mapping[str, Any]],
    *,
    ready_verdict: str,
) -> dict[str, Any]:
    """Les metriques de la file, derivees des entrees deja classees.

    Trois mesures, sans aucun stockage : le COMPTE par verdict (sur la
    racine), la PROJECTION consomme (tentatives, succes, rejets par cause --
    groupes par verdict, la phrase descriptive reste par entree) et les
    CHRONOMETRIES (age du dossier au moment de la queue, delai dossier ->
    merge). Le delai dossier -> merge se mesure sur l'historique, pas sur le
    verdict courant : un PR fusionne dont le gate derive aujourd'hui un refus
    reste un PR dont le merge a ete declenche apres la pose du dossier.
    """
    metrics: dict[str, Any] = {}
    consume: dict[str, Any] = {
        "attempts": len(entries),
        "success": 0,
        "rejects_by_cause": {},
    }
    dossier_ages: list[float] = []
    merge_delays: list[float] = []
    for item in entries:
        verdict = item["verdict"]
        metrics[verdict] = metrics.get(verdict, 0) + 1
        if verdict == ready_verdict:
            consume["success"] += 1
        else:
            bucket = verdict or "UNKNOWN"
            consume["rejects_by_cause"][bucket] = (
                consume["rejects_by_cause"].get(bucket, 0) + 1
            )
        if item.get("dossier_age_minutes") is not None:
            dossier_ages.append(float(item["dossier_age_minutes"]))
        if item.get("merged_at") and item.get("dossier_created_at"):
            merged_ts = parse_ts(item["merged_at"])
            dossier_ts = parse_ts(item["dossier_created_at"])
            if merged_ts is not None and dossier_ts is not None:
                diff_minutes = (merged_ts - dossier_ts).total_seconds() / 60.0
                if diff_minutes >= 0:
                    merge_delays.append(diff_minutes)
    metrics["consume"] = consume
    metrics["timing"] = {
        "dossier_age_minutes": summarize_stats(dossier_ages),
        "merged_after_dossier_minutes": summarize_stats(merge_delays),
    }
    return metrics


def progress_item(
    pr: int, verdict: str | None, elapsed_seconds: float
) -> dict[str, Any]:
    """La ligne de suivi d'une PR classee : une par PR, sur le flux de suivi.

    La forme est FIXE : le lecteur du suivi reconnait les trois champs, et
    le payload publie sur la sortie principale reste complet et analysable.
    """
    return {
        "pr": pr,
        "verdict": verdict,
        "elapsed_seconds": elapsed_seconds,
    }


def build_queue_payload(
    *,
    requested: Sequence[int],
    entries: Sequence[Mapping[str, Any]],
    unknown: Sequence[Mapping[str, Any]],
    stale_after_minutes: int,
    workers: int,
    time_budget_seconds: float | None,
    elapsed_seconds: float,
    api_calls: Mapping[str, int],
    ready_verdict: str,
) -> dict[str, Any]:
    """Le payload publie par la file, au meme octet qu'avant l'extraction.

    Les entrees sont classees (la plus ancienne d'abord) et les trous nommes
    (par numero de PR) ; les metriques sont derivees des memes entrees, donc
    le compte par verdict suit l'ordre publie.
    """
    ordered = order_entries(entries)
    holes = order_unknown(unknown)
    return {
        "schema": SCHEMA,
        "stale_after_minutes": stale_after_minutes,
        "requested": sorted(requested),
        "queue": [dict(item) for item in ordered],
        "unknown": [dict(item) for item in holes],
        "metrics": queue_metrics(ordered, ready_verdict=ready_verdict),
        "run": {
            "workers": workers,
            "elapsed_seconds": elapsed_seconds,
            "time_budget_seconds": time_budget_seconds,
            "budget_exhausted": any(
                item.get("error") == BUDGET_EXHAUSTED_MARKER for item in holes
            ),
            "prs_requested": len(requested),
            "prs_classified": len(entries),
            "api_calls": {
                "rest": api_calls.get("rest", 0),
                "graphql": api_calls.get("graphql", 0),
            },
        },
    }


# ---------------------------------------------------------------------------
# LA PORTE PILE : la DECISION de la pile, sans la mesure.
# ---------------------------------------------------------------------------

#: Sujets de re-declenchement : ils ne portent aucun contenu, et ne doivent
#: pas, a eux seuls, faire passer une PR pour un sommet de pile.
STACK_NOISE_SUBJECTS = ("empty commit", "regenerer", "render-list")


@dataclass
class StackEntry:
    """Ce qu'une PR ouverte apporte par rapport a `main`.

    La forme est celle de l'organe : les MEMES champs, les MEMES valeurs par
    defaut. Une entree construite hors enumeration (tests) garde ses noms
    vides -- l'exemption qui s'y appuie reste INERTE : une mesure absente ne
    fabrique ni refus ni passage.
    """

    number: int
    ref: str
    commits: list[str]
    # sha -> sujet. Le sujet est ce qui s'apparie entre deux versions d'une PR
    # rebatie ; le sha, lui, ne survit pas au rebase.
    subjects: dict[str, str]
    # #20641 -- SHA d'auteur (au-dela des fusions de rafraichissement de base
    # prouvees content-free). Recouvre `ref` quand la tete est elle-meme le
    # commit d'auteur, et un ancetre de `ref` quand un update-branch a
    # prepende une fusion content-free depuis `main`.
    author_ref: str = ""
    # #23100 -- noms de branches lus dans la meme enumeration que `number`
    # (aucun appel supplementaire). `head_name` = headRefName de la PR,
    # `base_name` = base.ref. Portent l'exemption « partenaire enfant » de
    # la porte pile : vides (entrees construites hors enumeration, tests),
    # l'exemption est INERTE et la porte garde son comportement d'avant --
    # une mesure absente ne fabrique ni refus ni pass.
    head_name: str = ""
    base_name: str = ""
    # #23100 (seconde moitie, 2026-11-11) -- etat de fusion de la PR, mesure
    # par une passe GraphQL : "MERGEABLE", "CONFLICTING" ou "UNKNOWN".
    # Vide = mesure absente : l'exemption qui s'appuie dessus reste INERTE
    # (une mesure absente ne deroge a rien).
    mergeable: str = ""


@dataclass(frozen=True)
class StackMeasures:
    """Les MESURES de l'organe, injectees dans la decision de la pile.

    Le module ne lit ni git ni le reseau : il CONSOMME deux mesures que
    l'organe sait faire -- le patch-id d'un commit, et le lien d'ancetre
    entre deux refs. Elles lui sont INJECTEES en parametre, resolues AU
    MOMENT DE L'APPEL : un test qui remplace une mesure sur l'organe voit
    la decision suivre le remplacement.
    """

    #: Le patch-id d'un commit (`git patch-id --stable`), ou `None` si la
    #: mesure est impossible (diff vide, fusion, SHA absent).
    patch_id: Callable[[str], str | None]
    #: `ancestor` est-il un ancetre de `descendant` (`git merge-base
    #: --is-ancestor`) ?
    is_ancestor: Callable[[str, str], bool]


@dataclass(frozen=True)
class OpenPrEnumeration:
    """L'enumeration des PRs ouvertes, lue et DEGRADEE ligne a ligne.

    Une ligne illisible ne fait pas tomber la passe : elle est IGNOREE, et
    l'incident est DIT -- sans fabriquer de refus (fail-open, convention du
    gate).
    """

    #: Les numeros de PR lus, dans l'ordre de l'enumeration.
    numbers: list[int]
    #: Les noms de branches (tete, base) par numero de PR.
    names: dict[int, tuple[str, str]]
    #: Les identifiants de noeud par numero de PR (etat de fusion).
    node_ids: dict[int, str]
    #: Les incidents nommes, ligne par ligne.
    incidents: list[str]


def parse_open_pr_enumeration(lines: Sequence[str]) -> OpenPrEnumeration:
    """L'enumeration des PRs ouvertes, ligne par ligne.

    #23100 : l'enumeration rend le numero, le nom de tete, le nom de base et
    l'identifiant de noeud, dans le MEME appel (aucun cout supplementaire) :
    c'est ce qui permet a la porte de reconnaitre le partenaire ENFANT de la
    cible (sa base est la tete de la cible) et de ne pas bloquer le bas
    d'une vraie pile. Une ligne COURTE (champ absent) degrade en noms vides
    et l'exemption reste inerte. Une ligne MALFORMEE (non-JSON : warning gh
    interleave, troncature) ne peut garder ni son numero ni ses noms, tout
    est dans le JSON : l'entree sort de la passe -- ni porte ni exemption
    pour cette PR seule. La degradation est PAR LIGNE, et l'incident se DIT
    sans fabriquer de refus.
    """
    numbers: list[int] = []
    names: dict[int, tuple[str, str]] = {}
    node_ids: dict[int, str] = {}
    incidents: list[str] = []
    for line in lines:
        try:
            row = json.loads(line)
            number = int(row[0])
        except Exception as exc:  # noqa: BLE001 -- ligne isolee, pas la passe
            incidents.append(
                f"ligne d'enumeration ignoree ({exc}) : {line[:60]!r}"
            )
            continue
        numbers.append(number)
        names[number] = (
            row[1] if len(row) > 1 else "",
            row[2] if len(row) > 2 else "",
        )
        node_ids[number] = row[3] if len(row) > 3 else ""
    return OpenPrEnumeration(
        numbers=numbers,
        names=names,
        node_ids=node_ids,
        incidents=incidents,
    )


def detect_head_collisions(index: Mapping[int, StackEntry]) -> list[str]:
    """Les collisions de `head_name` dans l'index, nommees.

    #23100 : deux entrees de meme `head_name` (branche recreee apres
    renommage, fork duplique) s'ecrasent silencieusement dans le `by_head`
    de la porte pile, et le gagnant depend de l'ordre (parallele) de l'index :
    l'incident rend la collision OBSERVABLE, il ne change pas le verdict.
    """
    first_owner: dict[str, int] = {}
    collisions: list[str] = []
    for number in sorted(index):
        head = index[number].head_name
        if not head:
            continue
        if head in first_owner:
            collisions.append(
                f"head_name '{head}' porte par #{first_owner[head]} et #{number} : "
                "collision dans les remontees de pile, le gagnant depend de "
                "l'ordre de l'index"
            )
        else:
            first_owner[head] = number
    return collisions


def subjects_of(entry: StackEntry) -> set[str]:
    """Les sujets des commits d'une entree, sans doublon."""
    return set(entry.subjects.values())


def is_stack_noise(subject: str) -> bool:
    """Le sujet porte-t-il du BRUIT (fusion, re-declenchement) ?

    Un sujet bruyant ne prouve rien : ni la parente, ni l'apport reel.
    """
    return subject.startswith("Merge ") or any(
        token in subject for token in STACK_NOISE_SUBJECTS
    )


def subjects_corroborated(
    mine: StackEntry,
    other: StackEntry,
    shared_subjects: set[str],
    *,
    measures: StackMeasures,
) -> bool:
    """Le repli par sujets est-il corrobore par le CONTENU des commits ?

    Sujets partages seul = collision de titres, pas une pile : deux branches
    independantes depuis `main` portent souvent le meme prefixe canonique
    (« Fix: validation ... »). Un sujet ne compte que si AU MOINS une paire
    de commits (un de chaque cote, meme sujet) partage le meme patch-id --
    l'egalite qui survit au rebase. Un rebase a conflits resolu change le
    patch : ce cas tres particulier n'est plus vu par la porte par sujets
    (il est indiscernable d'une collision fortuite a ce niveau d'information ;
    l'organe exact-head du dossier reste le filet). `None` (mesure
    impossible) ne corrobore JAMAIS : echec de mesure => pas de blocage
    fabrique.
    """
    other_by_subject: dict[str, list[str]] = {}
    for sha, subject in other.subjects.items():
        other_by_subject.setdefault(subject, []).append(sha)
    for sha, subject in mine.subjects.items():
        if subject not in shared_subjects:
            continue
        mine_pid = measures.patch_id(sha)
        if mine_pid is None:
            continue
        for other_sha in other_by_subject.get(subject, []):
            if measures.patch_id(other_sha) == mine_pid:
                return True
    return False


def is_stack_descendant(
    other: StackEntry, entry: StackEntry, index: Mapping[int, StackEntry]
) -> bool:
    """`other` a-t-il pour base la tete de `entry` ou d'un de ses descendants ?

    Suit les liens `base_name` -> `head_name` de l'index (un graphe de
    piles, sans appel git) : chaque pas remonte d'une PR a celle qu'elle
    etend. Le filtre d'arret est le nom de tete de `entry` ; un cycle de
    noms (donnees incoherentes) s'eteint par la borne de visites.
    """
    if not other.base_name or not entry.head_name:
        return False
    by_head: dict[str, StackEntry] = {
        e.head_name: e for e in index.values() if e.head_name
    }
    seen: set[str] = set()
    current = other
    while current.base_name and current.base_name not in seen:
        if current.base_name == entry.head_name:
            return True
        seen.add(current.base_name)
        parent = by_head.get(current.base_name)
        if parent is None:
            return False
        current = parent
    return False


def pair_blocks(
    entry: StackEntry,
    other: StackEntry,
    index: Mapping[int, StackEntry],
    *,
    measures: StackMeasures,
) -> bool:
    """`other` fait-il de `entry` un sommet de pile perime ?

    Predicat d'UNE paire, dans UN sens. `stack_partners` l'applique dans
    les deux sens pour reconnaitre la fourche soeur reciproque (#23100,
    troisieme angle).
    """
    if not entry.commits or not other.commits:
        return False
    mine = subjects_of(entry)
    # #23100 (seconde moitie, 2026-11-11) -- un partenaire qui NE PEUT
    # PAS ATTERRIR ne doit pas bloquer la cible. Une PR soeur en conflit
    # avec `main` (`mergeable == "CONFLICTING"`) sera rebassee par son
    # porteur avant d'atterrir : exiger de la cible qu'elle attende
    # cette PR-la rend la cible inmergeable par une PR qui n'a pas
    # d'aliance -- c'est le titre de l'issue ("un fork de base commune
    # dont la PR soeur ne peut pas atterrir"). Mesure absente
    # ("UNKNOWN", passe GraphQL indisponible) : l'exemption est INERTE,
    # la porte garde son comportement d'avant. Le controle negatif
    # (une soeur rebassee et MERGEABLE reste bloquante) est preserve.
    if other.mergeable == "CONFLICTING":
        return False
    if not set(entry.commits) & set(other.commits):
        # #20263 -- un rebase reecrit les SHA : une intersection vide
        # ne prouve PAS l'independance, elle est exactement la
        # signature du sommet de pile rebati que la porte existe pour
        # attraper. Repli sur les SUJETS partages (hors bruit), comme
        # le contrat publie le promet : « par sujet, jamais par SHA ».
        # #20263 (controle negatif de l'adjoint, dossier c6105057753)
        # -- un sujet partage seul ne prouve pas non plus la parente :
        # deux branches INDEPENDANTES depuis main portent souvent le
        # meme prefixe canonique, et la porte les appariait en BlocAGE
        # mutuel. Le repli exige la corroboration de CONTENU : au moins
        # un sujet partage dont les commits des deux cotes ont le MEME
        # patch-id (egalite qui survit au rebase). Les controles aval
        # (ancetre lineaire, apport reel) restent appliques.
        shared = [
            s for s in (mine & subjects_of(other))
            if not is_stack_noise(s)
        ]
        if not shared:
            return False
        if not subjects_corroborated(
            entry, other, set(shared), measures=measures
        ):
            return False
    # Bas de pile lineaire : la tete d'AUTEUR (au-dela d'un eventuel
    # rafraichissement content-free, #20641) de `target` est un
    # ancetre de celle de `other`, donc merger `target` d'abord est
    # l'ordre correct. On utilise `author_ref`, pas `ref` : un
    # `gh pr update-branch` content-free prepende une fusion de
    # rafraichissement a `entry.ref` (et potentiellement a
    # `other.ref`), et la comparer brute faisait croire a un
    # sommet de pile la ou il y a un bas lineaire.
    if measures.is_ancestor(entry.author_ref, other.author_ref):
        return False
    # #23100 -- l'enfant retarde de la cible. Le partenaire a pour BASE
    # la tete de la cible (ou la tete d'un descendant de la cible : la
    # chaine suit les liens base -> head a travers l'index, des piles de
    # trois existent -- instance fondatrice #19548 -> #19556 -> #19567).
    # La cible est alors le BAS d'une vraie pile : la merger d'abord est
    # l'ordre correct, l'enfant retombera par update-branch -- aucun
    # « sommet de pile perime » a signaler. La fausse instance qui a
    # fonde l'issue : #22811 basee sur la tete de #22741, enfant retarde
    # (le parent a avance apres le fork), et la porte bloquait le seul
    # merge executable de la paire. Noms absents (entrees construites
    # hors enumeration) : l'exemption est inerte, comportement d'avant.
    if is_stack_descendant(other, entry, index):
        return False
    if not [
        s for s in (subjects_of(other) - mine) if not is_stack_noise(s)
    ]:
        return False
    return True


def stack_partners(
    target: int,
    index: Mapping[int, StackEntry],
    *,
    measures: StackMeasures,
) -> list[int]:
    """PRs ouvertes dont `target` est un sommet de pile (cf `stack_reasons`).

    Predicat unique, partage par la porte et par `--stack-index` : deux
    enonces du meme critere divergeraient au premier amendement.
    """
    entry = index.get(target)
    if entry is None or not entry.commits:
        return []
    partners: list[int] = []
    for number in sorted(index):
        if number == target:
            continue
        other = index[number]
        if not pair_blocks(entry, other, index, measures=measures):
            continue
        # #23100 (troisieme angle, 2026-11-16) -- la fourche soeur
        # RECIPROQUE. Deux PRs parties d'un meme commit non merge, dont
        # chacune porte ensuite un travail propre absent de l'autre : le
        # predicat tire dans les DEUX sens, chacune est le « sommet perime »
        # de l'autre, et aucune ne peut jamais atterrir. Instance fondatrice :
        # #26321 (SC-10) et #26323 (SC-11), forkees de `c2a6c7d54c3`,
        # MERGEABLE toutes deux, skippees en boucle par merge_ready
        # (`stack-top:26323` / `stack-top:26321`). Aucune des deux n'est la
        # version anterieure de l'autre : l'ordre se tranche, il ne se
        # deduit pas. La plus ANCIENNE (numero le plus bas) passe ; la plus
        # recente reste bloquee par elle, et se libere des que la premiere
        # a atterri (elle sort alors de l'index des PRs ouvertes). Le blocage
        # a sens unique -- la soeur qui porte des corrections absentes ici,
        # sans travail propre de notre cote -- reste inchange.
        if target < number and pair_blocks(other, entry, index, measures=measures):
            continue
        partners.append(number)
    return partners


def stack_reason_lines(
    target: int,
    index: Mapping[int, StackEntry],
    partners: Sequence[int],
) -> list[str]:
    """La FORME des raisons nommees pour une PR au sommet d'une pile.

    Une raison par partenaire, dans l'ordre des partenaires.

    `target` partage des commits avec une PR ouverte `p` qui en porte
    d'autres, absents de `target`, et sa tete n'est PAS un ancetre de celle
    de `p`. Deux cas :

    - **bas de pile lineaire** (tete de `target` ancetre de celle de `p`) :
      merger `target` d'abord est l'ordre correct -- aucune raison, et c'est
      le controle negatif qui distingue la porte d'un simple « deux PRs se
      ressemblent » ;
    - **partenaire enfant** (#23100) : `p` a pour base la tete de `target`
      ou celle d'un de ses descendants -- `target` est le bas d'une vraie
      pile, la merger d'abord est l'ordre correct, aucune raison ;
    - **sommet de pile** : `p` porte des corrections que `target` n'a pas.
      Merger `target` d'abord ferait atterrir sur `main` la version
      anterieure.
    """
    entry = index.get(target)
    if entry is None:
        return []
    mine = subjects_of(entry)
    reasons: list[str] = []
    for number in partners:
        other = index[number]
        shared = set(entry.commits) & set(other.commits)
        missing = sorted(
            s for s in (subjects_of(other) - mine) if not is_stack_noise(s)
        )
        reasons.append(
            f"stack top: shares {len(shared)} commit(s) with OPEN #{number}, which "
            f"carries {len(missing)} commit(s) absent here -- merging this one first "
            f"would land the earlier version on main (e.g. {missing[0][:90]!r})"
        )
    return reasons
