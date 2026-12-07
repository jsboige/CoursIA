"""Le SECOURS borne du tapis : un repli annonce, et refuse au-dela de 12 h (#29256).

Le repli chronologique sert le cache local quand la lecture reseau echoue ;
avant #29256 il le servait en SILENCE (mesure du 29/11 : 37,6 h, un fil de PRs
mergees) -- ni la cause de l'echec, ni l'age du cache, ni sa date ne paraissaient.

Ce module porte les quatre mesures du coordinateur : le repli ANNONCE sa cause,
l'age du cache et son ``lu_a`` -- mais il ne l'annonce qu'apres l'avoir rendu ;
au-dela de 12 h il est REFUSE, la voie legere ecrit le cache qu'elle lit, et un
tirage rendu en repli ne consomme pas le tirage unique de la session.

La borne est PARTAGEE : `tapis_service.lecture_de_secours` (voie lourde) et
`tapis_repli` (voie legere) portent la meme limite ; l'ecriture porte sa FORME :
un cache « metadonnees » est refuse par le lecteur qui attend les corps et les
commentaires -- il relit le reseau, il ne sert jamais une lecture amputee.

Un module du tirage entre dans `main_freshness.ORGANES` avec sa premiere
livraison ; son plafond de lignes est verifie par son propre fichier de tests.
"""
from __future__ import annotations

import json
import sys
import time
from datetime import UTC, datetime
from pathlib import Path

from coordination import gh_bulk, gh_cache_fichier

#: La borne du secours : au-dela, le cache ne vaut plus rien pour un tirage.
SECOURS_MAX_S = 12 * 3600

#: Le marqueur d'un tirage rendu en repli : il ne consomme pas le tirage
#: unique de la session (mesure du coordinateur, #29256).
NOTE_REPLI = "repli chronologique"

#: La forme du cache ecrit par la voie legere : elle l'annonce, et le lecteur
#: qui attend l'autre forme (la voie lourde, qui veut les corps et les
#: commentaires) la refuse -- il relit le reseau, jamais une lecture amputee.
FORME_LEGERE = "metadonnees"


def chemin_cache(jours: int, dossier: Path | None = None) -> Path:
    """Le fichier du cache machine : le MEME que le repli chronologique lit."""
    return (dossier or gh_bulk.dossier_cache_defaut()) / f"lecture-{jours}j.json"


def age_cache(jours: int, dossier: Path | None = None) -> tuple[float, str]:
    """L'age du cache en heures, et la date de sa lecture (``lu_a``).

    Un cache absent, illisible ou sans horodatage rend ``(inf, "inconnu")`` :
    il ne vaut rien pour un tirage, et le repli doit le dire.
    """
    try:
        brut = json.loads(chemin_cache(jours, dossier).read_text(encoding="utf-8"))
        age_h = max(0.0, time.time() - float(brut["_epoch"])) / 3600
        return age_h, str(brut.get("lu_a") or "inconnu")
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return float("inf"), "inconnu"


def ecrire_lecture(metas: list[dict], prs: list[dict], citations: dict,
                   jours: int, secondes: float) -> None:
    """La voie legere ecrit le cache qu'elle vient de lire (mesure 3).

    Sans elle, la voie legere ne peut que servir un instantane de plus en
    plus vieux : elle lit un cache qu'aucune de ses lectures ne rafraichit.
    L'ecriture porte sa forme : ``metadonnees`` ; une lecture VIDE n'ecrit rien.
    """
    if not metas:
        return
    lecture = gh_bulk.Lecture(issues=metas, prs=prs, citations=citations,
                               lu_a=datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
                               secondes=round(secondes, 1))
    gh_cache_fichier.ecrire(chemin_cache(jours), lecture, {"forme": FORME_LEGERE})


def motif_de(cause: object) -> str:
    """Le motif d'un repli : l'exception de lecture, la cause NOMMEE, ou un texte."""
    if isinstance(cause, gh_bulk.LectureIncomplete):
        return (f"lecture incomplete ({cause.lecture}, page {cause.page}) : "
                f"{cause.cause}")
    return str(cause.get("motif") or cause) if isinstance(cause, dict) else str(cause)


def repli_borne(lane: str, grains: int, maintenant: datetime, jours: int,
                graine: str, depot, cause: object) -> tuple[dict, int]:
    """Le repli chronologique : il ANNONCE son age, et il REFUSE au-dela de 12 h.

    En deca de la borne, le repli reste servi -- et il le dit (stderr). Au
    dela, rien n'est servi : le rapport dit « re-tirez ». Un tirage rendu en
    repli ne consomme pas le tirage unique de la session.
    #28114 (I6 amendé) : hors du budget reseau ; borne unique, l'AGE du cache.
    """
    from coordination import tapis_repli
    age_h, lu_a = age_cache(jours)
    motif = motif_de(cause)
    if age_h >= SECOURS_MAX_S / 3600:
        print(f"{NOTE_REPLI} REFUSE : cause={motif}; cache_age={age_h:.1f} h; "
              f"lu_a={lu_a}; rien n'est servi, re-tirez", file=sys.stderr)
        raise gh_bulk.LectureIncomplete(
            "selection", "repli",
            f"cache de secours perime ({age_h:.1f} h > {SECOURS_MAX_S // 3600} h) : "
            f"rien n'est servi, re-tirez")
    try:
        rapport, code = tapis_repli.replir(
            lane, grains, maintenant, jours, graine, depot,
            cause=cause if isinstance(cause, dict) else None)
    except gh_bulk.LectureIncomplete as exc:
        print(f"{NOTE_REPLI} REFUSE : cause={motif}; cache_age={age_h:.1f} h; "
              f"lu_a={lu_a}; rien n'est servi ({exc.cause})", file=sys.stderr)
        raise
    print(f"{NOTE_REPLI} servi : cause={motif}; cache_age={age_h:.1f} h; "
          f"lu_a={lu_a}", file=sys.stderr)
    repli = rapport.setdefault("repli", {})
    repli.update({"cache_age_h": round(age_h, 1), "lu_a": lu_a,
                  "tirage_session": False, "cause": motif})
    return rapport, code


def est_repli(draw: dict) -> bool:
    """Le tirage est-il rendu en repli ?

    Alors il ne consomme pas le tirage unique de la session : il est degrade,
    et sa qualite est celle du cache -- pas celle d'une lecture du fil.
    """
    if (draw.get("voie") or "") == "repli":
        return True
    lu = draw.get("lecture") or {}
    return NOTE_REPLI in str(lu.get("fetch_note") or "")


def lecture_de_secours(jours: int, exc: gh_bulk.LectureIncomplete,
                       dossier: Path | None = None) -> gh_bulk.Lecture | None:
    """La lecture de secours de la voie LOURDE : une lecture complete de moins de 12 h.

    Elle sert le cache machine en annonçant sa cause, l'age du cache et son
    ``lu_a`` ; au-dela de la borne, elle rend None (rien n'est servi).
    """
    from coordination import gh_cache_fichier
    try:
        cache = json.loads(chemin_cache(jours, dossier).read_text(encoding="utf-8"))
        epoch = float(cache.pop("_epoch"))
        age_s = max(0.0, time.time() - epoch)
        lu_a = str(cache.get("lu_a") or "inconnu")
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        cache, age_s, lu_a = None, float("inf"), "inconnu"
    if cache is None or age_s >= SECOURS_MAX_S:
        print(f"{NOTE_REPLI} refuse (voie lourde) : cause={exc.lecture}/{exc.page}: "
              f"{exc.cause}; cache_age={age_s / 3600:.1f} h; lu_a={lu_a}; "
              f"rien n'est servi", file=sys.stderr)
        return None
    try:
        cache["citations"] = {int(k): v for k, v in cache["citations"].items()}
        lecture = gh_bulk.Lecture(**{**cache, "depuis_cache": True})
    except (KeyError, TypeError, ValueError, AttributeError):
        print(f"{NOTE_REPLI} refuse (voie lourde) : cache illisible "
              f"({chemin_cache(jours, dossier)}), cause={exc.lecture}/{exc.page}: "
              f"{exc.cause}", file=sys.stderr)
        return None
    lecture.fetch_note = (f"{NOTE_REPLI} : lecture reseau en echec "
                          f"({exc.lecture}, page {exc.page} : {str(exc.cause)[:80]}) ; "
                          f"tirage sur la lecture complete du {lecture.lu_a or '?'}, "
                          f"verifiez chaque grain avant d'editer")
    print(f"{NOTE_REPLI} servi (voie lourde) : cause={exc.lecture}/{exc.page}: "
          f"{exc.cause}; cache_age={age_s / 3600:.1f} h; lu_a={lu_a}",
          file=sys.stderr)
    return lecture
