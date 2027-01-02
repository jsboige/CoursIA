#!/usr/bin/env python3
"""Tirage central du tapis : le coordinateur tire ~50 issues par tour et compose les files.

Le tapis (``pick_idle_grain.py --belt``) range l'ouvert par derniere visite. Quand
chaque lane le tire seule, elle le tire APRES sa file de dispatch, et une file
remplie au fil de l'actualite ne contient que du recent : la tete du tapis ne
recoit que les restes (mesure du 2026-10-06 : la nuit, 8 merges sur des issues de
plus de 30 j ; le matin, aucun).

Le coordinateur tire donc une fois par tour et compose lui-meme, issues sous les
yeux, une file par lane : un arc progressif et coherent, que la lane enchaine en
multi-grain jusqu'au tour suivant en gardant son contexte d'une tache a l'autre.
**La repartition est un jugement, pas un calcul** : cet organe ne la fait pas. Il
prepare ce que le coordinateur regarde, et il mesure apres coup.

``board``  -- le tableau de decision :
  * les issues tirees, regroupees par famille (serie de notebooks, etiquette de
    titre, label, genre), avec leurs jours sans visite et leurs contraintes
    reperees (``vision``, ``vllm-local``) ;
  * l'assiette de chaque lane depuis la repartition precedente : une issue y reste
    tant qu'elle est ouverte et que la lane n'y a pas rendu la main
    (``[DELIVERED]``, ``[RELEASED]``, ``[DONE]``) -- le ``[CLAIMED]`` pose au
    dispatch ne compte pas ;
  * le tour de recette hebdomadaire de chaque lane (``recette_due.py``).

``record`` -- enregistre la repartition decidee par le coordinateur (horodatee),
pour que le ``board`` suivant mesure les assiettes.

    python scripts/coordination/tapis_rapide.py --lane myia-ai-01:CoursIA --grains 60 --json > belt.json
    python scripts/coordination/belt_queues.py board --belt-json belt.json --previous latest \\
        --lanes myia-po-2023:CoursIA,myia-po-2027:CoursIA-2
    python scripts/coordination/belt_queues.py record --assignment files.json --belt-json belt.json

**L'equite du dispatch est MESUREE** (19/11, ``equite_dispatch``) : la
repartition est un jugement, mais l'organe nomme les grains **deja servis**
qu'une file place devant des issues **jamais servies** -- le cas reel #27338
(huit PRs dans la journee sur une issue creee le matin, pendant que des issues
anciennes n'attendaient aucune PR). Deux exceptions, nommees : le mandat
explicite d'une lane et le grain deja dans sa file (correction en cours).

**Deux sources de tirage sont lues** (mesure du 2026-11-14) : le tapis lourd
(``pick_idle_grain.py --belt --json``, cle ``picks``) et le tapis rapide
(``tapis_rapide.py --json``, cle ``grains``). Le second ecarte les grains deja
livres -- le premier non : 34 des 40 grains du tirage coordinateur etaient
livres, et une partie est partie dans les files des workers. ``record``
refuse donc un grain ``delivered`` dans la file d'une lane worker, et un
grain deja porte par une PR OUVERTE d'une autre lane (27/11).

``files.json`` (ecrit par le coordinateur) :
``{"lanes": {"myia-po-2023:CoursIA": {"arc": "Search, du diagnostic au correctif",
"queue": [15639, 16034, 17315]}}}``. Les repartitions vivent hors depot, sous
``%LOCALAPPDATA%/CoursIA/belt_queues/``.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
# #13737 tranche 2 : gh_identity est reloge dans scripts/ci/.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import belt_cap as bc  # noqa: E402
import belt_equite as be  # noqa: E402
import belt_occupation as bo  # noqa: E402
import belt_queues_render as bqr  # noqa: E402
import check_lane_claim as clc  # noqa: E402
import gh_issue_bulk as gbulk  # noqa: E402
import gh_identity  # noqa: E402
import grain_tag as gt  # noqa: E402
import recette_due as rd  # noqa: E402
import tapis_flux as tf  # noqa: E402
import tirage_journal as tj  # noqa: E402

#: Le rendu du tableau des files est un module a part entier
#: (`belt_queues_render`) ; l'organe garde ce nom pour son API publique.
render_board = bqr.render_board

_SERIES_RE = re.compile(r"MyIA\.AI\.Notebooks/([A-Za-z][\w.-]*)(?:/([A-Za-z][\w.-]*))?")
_TAG_RE = re.compile(r"^\s*\[([^\]]{1,30})\]")
_VISION_RE = re.compile(r"\b(QA visuel|rendu visuel|slides?|galerie|capture|screenshot|image[s]? g[ée]n[ée]r)", re.I)
_VLLM_RE = re.compile(r"(192\.168\.0\.47|:5002\b|vLLM local|inf[ée]rence locale)", re.I)
#: Reference a une issue dans le TITRE d'une PR : la convention des lanes
#: est `Type(scope,#N): ...` ou `Type(#N): ...`. Le numero est le sujet
#: traite, pas un renvoi de PR (celles-ci sont citees en toutes lettres).
_TITLE_ISSUE_RE = re.compile(r"#(\d+)")

#: Lanes qui peuvent porter un grain ``delivered`` (label ``candidate-delivered``) :
#: le coordinateur, son adjoint et le secretaire. Toute autre lane est un worker :
#: elle rend la main au lieu de servir le grain (mandat user 2026-09-07, #15069).
LANES_URNE_DELIVERED = frozenset({
    "myia-ai-01:CoursIA",      # coordinateur
    "myia-po-2025:CoursIA-2",  # adjoint du coordinateur
    "myia-po-2028:CoursIA-3",  # secretaire
})

#: G5 (#29540 T6, decision du 30/11, sign-off mainteneur) : une lane ne
#: reclame que ses ``NB_CLAIMS`` premiers grains du tirage ; le reste de sa
#: file est inscrit en ``reservations`` dans le fichier de tirage.
NB_CLAIMS = 2
#: Une reservation expire apres ``RESERVATION_TTL_CYCLES`` cycles sans PR.
RESERVATION_TTL_CYCLES = 2
#: Duree d'un cycle de coordination (cadence du coordinateur) : l'expiration
#: d'une reservation compte le TEMPS ECoule depuis ``reserve_le``, jamais le
#: nombre d'appels a ``record`` (le coordinateur enregistre souvent deux ou
#: trois fois de suite -- une file corrigee, un refus leve).
DUREE_CYCLE_H = 4


def grains_de_la_file(info: dict) -> list[dict]:
    """La file d'une lane dans la forme ENREGISTREE : claims puis reservations.

    Les lecteurs du tirage precedent (assiettes, adherence, equite,
    ``lanes_en_file``) lisent cette fonction, jamais ``queue`` seul : une lane
    de 12 grains dont les deux premiers sont servis n'est pas vide, ses 10
    reservations restent en file.
    """
    return list(info.get("queue") or []) + list(info.get("reservations") or [])


def store_dir() -> Path:
    base = os.environ.get("LOCALAPPDATA") or str(Path.home() / ".local" / "share")
    return Path(base) / "CoursIA" / "belt_queues"


def normaliser_grains_tapis(belt: dict) -> list[dict]:
    """Les grains du tapis rapide, mis dans la forme que le tableau consomme.

    ``tapis_rapide.py --json`` rend ses grains sous la cle ``grains``, avec des
    noms de champs differents (``numero``, ``titre``, ``famille``) et **sans** le
    corps de l'issue. Ce que le tableau lit de chaque grain -- numero, titre,
    famille, date de derniere visite -- y est entier.

    Ce qui n'y est pas : le corps. La detection des contraintes (``vision``,
    ``vllm-local``) ne lit donc que le titre sur cette source : elle est plus
    aveugle ici que sur le tapis lourd, ou elle lisait titre + corps.

    ``parent`` est recopie (#21067, revue du 07/12) : la cle de FAMILLE du cap
    le lit sur l'item, et sans lui elle s'eteignait en silence sur cette
    source -- un avertissement de depassement par famille n'aurait jamais pu
    se declencher.
    """
    grains = []
    for g in belt.get("grains") or []:
        famille = g.get("famille")
        grains.append({
            "number": int(g["numero"]),
            "parent": g.get("parent"),
            "title": g.get("titre") or "",
            "body": "",
            "labels": [],
            "created_at": "",
            "tapis_famille": f"#{famille}" if famille else None,
            "derniere_visite": g.get("derniere_visite"),
            "visites": g.get("visites"),
            "visites_total": g.get("visites_total"),
            "consolidation": bool(g.get("consolidation")),
            "conteneur": bool(g.get("conteneur")),
            "klass": g.get("klass"),
        })
    return grains


def grains_du_belt(belt: dict | None) -> list[dict]:
    """Les grains lus dans le JSON du tirage, quelle que soit sa source.

    Deux sources existent : le tapis lourd (``pick_idle_grain.py --belt --json``,
    cle ``picks``) et le tapis rapide (``tapis_rapide.py --json``, cle
    ``grains``). Elles ne se ressemblent pas : la seconde ne porte ni le corps
    de l'issue ni le champ ``klass``.
    """
    belt = belt or {}
    if "picks" in belt:
        return list(belt.get("picks") or [])
    if "grains" in belt:
        return normaliser_grains_tapis(belt)
    return []


def family_of(pick: dict) -> str:
    """Cle de regroupement : famille du tapis > serie de notebooks > etiquette > label > genre."""
    famille = pick.get("tapis_famille")
    if famille:
        return famille
    text = f"{pick.get('title') or ''}\n{pick.get('body') or ''}"
    m = _SERIES_RE.search(text)
    if m:
        return "/".join(p for p in m.groups() if p)
    t = _TAG_RE.match(pick.get("title") or "")
    if t:
        return t.group(1).strip()
    labels = [lb.get("name") if isinstance(lb, dict) else lb for lb in pick.get("labels") or []]
    if labels:
        return sorted(labels)[0]
    return pick.get("genre") or "divers"


def needs_of(pick: dict) -> list[str]:
    text = f"{pick.get('title') or ''}\n{pick.get('body') or ''}"
    out = []
    if _VISION_RE.search(text):
        out.append("vision")
    if _VLLM_RE.search(text):
        out.append("vllm-local")
    return out


def visit_age_days(pick: dict, now: datetime) -> float | None:
    """Jours depuis la derniere visite au sens du tapis : merge citant l'issue ou claim attribue.

    Le champ ``idle`` du picker mesure l'activite quelconque (``updated_at``) : un commentaire
    de bot le remet a zero sans que personne ait servi l'issue. Ce n'est pas la cle du tapis.
    """
    stamps = [s for s in (pick.get("last_delivery_stamp"), pick.get("last_claim_stamp"),
                          pick.get("derniere_visite")) if s]
    ref = max(stamps) if stamps else pick.get("created_at")
    if not ref:
        return None
    return round((now - datetime.fromisoformat(ref.replace("Z", "+00:00"))).total_seconds() / 86400.0, 1)


def group_picks(picks: list[dict], now: datetime) -> list[dict]:
    """Familles dans l'ordre du tapis (rang du premier membre)."""
    groups: dict[str, dict] = {}
    for rank, p in enumerate(picks):
        fam = family_of(p)
        g = groups.setdefault(fam, {"family": fam, "rank": rank, "items": []})
        g["items"].append({"number": p["number"], "title": p.get("title"),
                           "since_visit": visit_age_days(p, now), "needs": needs_of(p)})
    return sorted(groups.values(), key=lambda g: g["rank"])


def lane_served_since(payload: dict, lane: str, since: str,
                      pr_states: dict[int, str] | None = None) -> bool:
    """La lane a rendu la main depuis la repartition (``[DELIVERED]``, ``[RELEASED]``, ``[DONE]``).

    Un ``[CLAIMED]`` seul ne vide pas l'assiette : le coordinateur le pose lui-meme
    au dispatch, et une issue prise mais pas rendue reste a servir.

    La main rendue se lit par le reducteur v2 (#12386), le meme que
    ``recette_due.held_by`` : un ``[DELIVERED]`` dont la PR est encore OUVERTE
    garde l'issue dans l'assiette, car la substance est en vol et la lane la tient.
    Une PR MERGED (claim verrouille) ou fermee, un ``[DELIVERED]`` sans PR, un
    ``[RELEASED]`` ou un ``[DONE]`` la rendent. ``pr_states`` injecte l'etat des
    PRs (tests) ; absent, le reducteur le lit par ``gh``.
    """
    events = clc._sort_events(payload)
    if not any(ev.lane == lane and ev.get("action") == "close" and (ev.created_at or "") >= since
               for ev in events):
        return False
    active, _ = clc.compute_active_claims(events, pr_states=pr_states)
    held = active.get(lane)
    return held is None or bool(held.get("locked"))


def _read_payloads(numbers: list[int], fetch_issue) -> tuple[dict[int, dict], dict[int, str]]:
    """Les issues demandees, lues **en lot** quand le lecteur par defaut est utilise.

    Le lecteur par defaut (``gh_issue_state``) est **sequentiel** : sur une
    affectation de 15 lanes et ~370 issues, le tableau de decision ne
    s'affichait pas en 30 minutes (#32177). Le lecteur en lot
    (``gh_issue_bulk``) rend la meme charge utile en une vingtaine d'appels.

    Un lecteur **injecte** (les tests) reste appele issue par issue : c'est
    lui qui porte le contrat de mesure.
    """
    if fetch_issue is _DEFAULT_ISSUE_READER:
        return gbulk.fetch_issues(numbers)
    payloads: dict[int, dict] = {}
    errors: dict[int, str] = {}
    for n in numbers:
        try:
            payloads[n] = fetch_issue(n)
        except (subprocess.CalledProcessError, json.JSONDecodeError) as exc:
            errors[n] = error_label(exc)
    return payloads, errors


def measure_plates(previous: dict, fetch_issue, pr_states: dict[int, str] | None = None) -> dict[str, dict]:
    """Ce qui reste dans l'assiette de chaque lane depuis la repartition precedente.

    Une issue **illisible** n'interrompt pas la mesure (#23115) : l'echec est
    consigne et nomme, l'issue **reste en assiette** (fail-closed — une issue
    qu'on n'a pas pu lire ne peut pas etre declaree servie), et les autres
    items sont mesures normalement. Seul le binaire ``gh`` absent remonte
    (c'est un incident global, pas un incident de lecture).

    Les issues sont lues **en lot** (#32177) quand le lecteur par defaut est
    utilise ; un lecteur injecte reste appele issue par issue.
    """
    since = previous["assigned_at"]
    plates = {}
    numbers = [it["number"] for info in previous["lanes"].values()
               for it in grains_de_la_file(info)]
    payloads, errors = _read_payloads(numbers, fetch_issue)
    for lane, info in previous["lanes"].items():
        remaining = []
        unreadable = []
        for it in grains_de_la_file(info):
            number = it["number"]
            if number in errors:
                unreadable.append({"number": number, "error": errors[number]})
                remaining.append(it)
                continue
            payload = payloads.get(number)
            if payload is None:
                unreadable.append({"number": number, "error": "issue absente de la lecture"})
                remaining.append(it)
                continue
            if payload.get("state", "OPEN").upper() != "OPEN" or lane_served_since(payload, lane, since, pr_states):
                continue
            remaining.append(it)
        plates[lane] = {"assigned": len(grains_de_la_file(info)),
                        "claims": len(info.get("queue") or []),
                        "reservations": len(info.get("reservations") or []),
                        "remaining": remaining,
                        "arc": info.get("arc"), "unreadable": unreadable}
    return plates


def error_label(exc: BaseException) -> str:
    """Cause courte et nommable d'un echec de lecture (#23115).

    Le message doit permettre de reconnaitre l'incident sans ouvrir les
    journaux : numero de l'issue cote appelant, cause ici.
    """
    if isinstance(exc, subprocess.CalledProcessError):
        stderr = (exc.stderr or "").strip().splitlines()
        tail = stderr[-1][:160] if stderr else ""
        return f"gh rc={exc.returncode}" + (f" : {tail}" if tail else "")
    if isinstance(exc, json.JSONDecodeError):
        return f"json illisible ({exc.msg})"
    if isinstance(exc, FileNotFoundError):
        return "binaire gh introuvable"
    return type(exc).__name__


# --- adherence au tapis (issue #25082, point D) ------------------------------
#
# Mesure du 2026-11-07 (issue #25082, mesure 1) : sur 67 PRs ouvertes
# depuis le 06/11 16:00Z, **16** traitaient une issue de la file de leur
# lane. Le chiffre ne distinguait pas trois provenances que le coordinateur
# a ensuite precises (commentaire du 07/11 16:30Z) :
#
#   1. issue de la file ASSIGNEE (tirage enregistre par `belt_queues.py
#      record`) ;
#   2. issue TIREE par la lane elle-meme au tapis (son propre tirage) ;
#   3. HORS tapis (dispatch nominatif, reparation de PR, initiative).
#
# La provenance 2 n'innocente pas le tirage : c'est le tapis lui-meme qui
# ne met pas la consolidation en tete (mesures 3 a 6). Elle se distingue de
# 1 pour savoir si une lane travaille SA file ou le tapis, et de 3 pour
# voir le travail hors tapis.

ADHERENCE_ASSIGNED = "file"
ADHERENCE_SELF_DRAWN = "tapis"
ADHERENCE_OFF_BELT = "hors_tapis"
# 4e provenance (#25082, revue du 07/11) : le journal de tirage est PAR
# MACHINE ; pour une lane d'une autre machine, la part tapis/hors d'une PR
# hors file est NON MESURABLE localement. Ces PRs tombent dans ce seau --
# jamais dans hors_tapis, qui se lirait « la lane n'a rien fait du tapis »
# alors que c'est la lecture qui est impossible.
ADHERENCE_NON_MEASURED = "non_mesure"
ADHERENCE_PROVENANCES = (ADHERENCE_ASSIGNED, ADHERENCE_SELF_DRAWN,
                          ADHERENCE_OFF_BELT, ADHERENCE_NON_MEASURED)


def _local_machine() -> str:
    """La machine locale, au format du segment machine d'une lane.

    Reutilise la normalisation de ``gh_identity.machine_hostname``
    (``COMPUTERNAME`` prime sur Windows, cf #17418) -- une fonction locale
    substituable en test plutot qu'un appel direct a l'import.
    """
    import gh_identity as ghi
    return ghi.machine_hostname()


def gh_open_prs() -> list[dict]:
    """Les PRs OUVERTES du depot, avec leur corps et leur date de creation.

    Le corps porte le tag `Grain:` (l'attribution de lane -- le login
    GitHub est partage) et les references d'issues ; la date de creation
    borne la fenetre « depuis le tirage precedent ».
    """
    out = subprocess.run(
        ["gh", "pr", "list", "--repo", rd.REPO, "--state", "open",
         "--limit", "500", "--json",
         "number,title,body,createdAt,closingIssuesReferences"],
        capture_output=True, text=True, encoding="utf-8", check=True,
        env=gh_identity.read_env())
    return json.loads(out.stdout)


def pr_issue_refs(pr: dict) -> set[int]:
    """Les issues qu'une PR traite.

    Trois sources, par ordre de fidelite :

    - `closingIssuesReferences` : la parse de GitHub lui-meme ;
    - les references NON fermantes du body (`See #N`, `Part of #N`) : la
      livraison d'une lane passe majoritairement par elles -- elles ne
      ferment pas, et le commit les ecrit ;
    - le numero du titre : la convention des lanes est `Type(scope,#N): ...`.

    On ne lit PAS les references fermantes en prose : leur detecteur scanne
    le texte entier, et une citation (`voir #12345` dans une explication)
    se lirait comme une issue traitee.
    """
    refs: set[int] = set()
    for ref in pr.get("closingIssuesReferences") or []:
        n = ref.get("number")
        if n:
            refs.add(int(n))
    for hit in gt.find_non_closing_refs(pr.get("body") or ""):
        refs.add(int(hit["number"]))
    for m in _TITLE_ISSUE_RE.finditer(pr.get("title") or ""):
        refs.add(int(m.group(1)))
    return refs


def pr_lane(pr: dict) -> str | None:
    """La lane qui porte la PR, lue dans son tag `Grain:`.

    Le login GitHub est partage (`jsboige`) : le tag est la seule source
    d'attribution par lane (spec #18832, reprise par
    `coordination.belt.belt_service_balance.attribute_service`). Une PR sans tag n'est pas
    attribuee : elle est comptee a part, jamais repartie au hasard.
    """
    tag = gt.parse_grain_tag(pr.get("body") or "")
    if not tag:
        return None
    return tag.get("lane") or None


def belt_draw_numbers(lane: str) -> set[int] | None:
    """Les issues que la lane a RETENUES d'un tirage au tapis (journal local).

    La provenance « tiree par la lane » est l'issue RETENUE du tirage
    (``retained``), pas les candidates montrees : le tapis montre jusqu'a 50
    issues par tour, la lane n'en prend qu'une. Compter les candidates
    gonflerait l'adherence -- toute PR traitant une issue simplement MONTREE
    par un tirage passerait pour du tapis (#25082, revue du 07/11).

    Le journal est PAR MACHINE (`%LOCALAPPDATA%/CoursIA/tirage_journal`) :
    une mesure prise sur ai-01 ne voit que les tirages d'ai-01. Pour une
    lane dont la machine n'est pas la machine locale, on retourne donc
    ``None`` (non mesure) -- jamais un ensemble vide, qui se lirait « la
    lane n'a rien tire » alors que c'est la lecture qui est impossible.
    """
    if lane.split(":", 1)[0] != _local_machine():
        return None
    try:
        records = tj.read_journal()
    except (OSError, json.JSONDecodeError):
        return set()
    out: set[int] = set()
    for rec in records:
        if rec.lane != lane or rec.mode != "belt":
            continue
        if rec.retained is not None:
            out.add(int(rec.retained))
    return out


def measure_adherence(previous: dict | None, lanes: list[str], *,
                       open_prs: list[dict] | None = None,
                       belt_draws: dict[str, set[int] | None] | None = None,
                       measured: bool = True) -> dict:
    """La part des PRs d'une lane qui traite une issue de SON tapis.

    La fenetre est celle du tour : les PRs creees depuis la repartition
    precedente (`previous["assigned_at"]`). Une PR sans date de creation
    n'entre pas dans la mesure : elle est comptee a part, jamais imputee.

    Trois provenances disjointes, chacune Named (cf. les constantes) :
    `file`, `tapis`, `hors_tapis` -- plus `non_mesure` : le journal de
    tirage est PAR MACHINE ; quand ``belt_draws[lane]`` vaut ``None``, la
    part tapis/hors des PRs hors file de cette lane est inconnue ICI.
    Elles tombent dans ce seau (jamais dans `hors_tapis`, qui se lirait
    « la lane n'a rien fait du tapis »), `self_drawn` rend ``None`` et
    l'adherence n'est pas calculee. Le taux d'adherence est
    `(file + tapis) / total` : il dit si une lane travaille le tapis ou
    autre chose, sans pretendre que le tapis lui-meme est bien oriente.
    """
    out: dict[str, dict] = {}
    if not previous:
        return {"measured": False, "reason": "aucune repartition precedente",
                "lanes": out, "sans_lane": 0}
    since = previous.get("assigned_at") or ""
    queue_by_lane = {
        lane: {int(it["number"]) for it in grains_de_la_file(info)}
        for lane, info in (previous.get("lanes") or {}).items()
    }
    draws = belt_draws or {}
    # None (cle absente comprise) = le journal local ne couvre pas la
    # machine de la lane : echec-clos sur la non-mesure, jamais un zero
    # qui se lirait « la lane n'a rien tire au tapis ».
    journal_covers = {lane: draws.get(lane) is not None for lane in lanes}
    buckets: dict[str, dict[str, list[int]]] = {}
    sans_lane: list[int] = []
    for pr in open_prs or []:
        created = pr.get("createdAt") or ""
        if since and created and created < since:
            continue
        lane = pr_lane(pr)
        if not lane:
            sans_lane.append(int(pr.get("number") or 0))
            continue
        if lane not in lanes:
            continue
        refs = pr_issue_refs(pr)
        queue = queue_by_lane.get(lane, set())
        drawn = draws.get(lane) or set()
        if refs & queue:
            kind = ADHERENCE_ASSIGNED
        elif not journal_covers.get(lane, False):
            kind = ADHERENCE_NON_MEASURED
        elif refs & drawn:
            kind = ADHERENCE_SELF_DRAWN
        else:
            kind = ADHERENCE_OFF_BELT
        buckets.setdefault(lane, {k: [] for k in ADHERENCE_PROVENANCES})
        buckets[lane][kind].append(int(pr.get("number") or 0))
    for lane in lanes:
        b = buckets.get(lane) or {k: [] for k in ADHERENCE_PROVENANCES}
        total = sum(len(v) for v in b.values())
        covers = journal_covers.get(lane, False)
        adhere = (len(b[ADHERENCE_ASSIGNED]) + len(b[ADHERENCE_SELF_DRAWN]))
        out[lane] = {
            "measured": measured,
            "assigned": len(b[ADHERENCE_ASSIGNED]),
            "self_drawn": len(b[ADHERENCE_SELF_DRAWN]) if covers else None,
            "off_belt": len(b[ADHERENCE_OFF_BELT]),
            "non_mesure": len(b[ADHERENCE_NON_MEASURED]),
            "total": total,
            "adherence": round(adhere / total, 3) if (total and covers) else None,
            "prs": b,
        }
    return {"measured": measured, "since": since, "lanes": out,
            "sans_lane": len(sans_lane),
            "draw_journal_scope": "machine locale"}


def gh_issue_state(number: int) -> dict:
    out = subprocess.run(["gh", "issue", "view", str(number), "--repo", rd.REPO,
                          "--json", "number,state,comments"],
                         capture_output=True, text=True, encoding="utf-8", check=True,
                         env=gh_identity.read_env())
    return json.loads(out.stdout)


#: Le lecteur par defaut **au chargement du module**. La lecture en lot ne
#: s'applique qu'a ce lecteur-la : un lecteur **injecte** (les tests, qui
#: remplacent `gh_issue_state`) reste appele issue par issue -- c'est lui qui
#: porte le contrat de mesure.
_DEFAULT_ISSUE_READER = gh_issue_state


def board(belt: dict, lanes: list[str], previous: dict | None, now: datetime,
          fetch_issue=None, recette=None, open_prs=None, belt_draws=None,
          adherence_measured: bool = True, avec_cap: bool = False) -> dict:
    # `fetch_issue` est resolu a l'appel (et non a la definition) pour que le
    # defaut reste le vrai lecteur `gh` tout en restant substituable en test.
    fetch_issue = fetch_issue or gh_issue_state
    plates = measure_plates(previous, fetch_issue) if previous else {}
    on_plate = {it["number"] for p in plates.values() for it in p["remaining"]}
    grains = grains_du_belt(belt)
    picks = [p for p in grains if int(p["number"]) not in on_plate]
    incidents: list[dict] = []
    out_lanes = {}
    all_lanes = list(dict.fromkeys(lanes + list(plates)))
    # #25082 point D -- l'adherence au tapis, mesuree par lane.
    adherence = measure_adherence(previous, all_lanes, open_prs=open_prs,
                                   belt_draws=belt_draws,
                                   measured=adherence_measured)
    # Le fetteur du cap est **memoise sur la fenetre** : le creer une fois
    # pour le tableau entier evite de relire les livraisons fusionnees une
    # fois PAR LANE (mesure : ~16 s par lane, 15 lanes -- #32177).
    fetteur_cap = bc.fetteur_memoise()
    for lane in all_lanes:
        plate = plates.get(lane)
        for inc in (plate["unreadable"] if plate else []):
            incidents.append({"kind": "issue", "lane": lane, **inc})
        rec = None
        if recette:
            try:
                rec = recette(lane)
            except (subprocess.CalledProcessError, json.JSONDecodeError) as exc:
                # La recette d'une lane ne doit pas tuer le tableau des autres
                # (#23115) : elle est declaree illisible, elle est nommee.
                rec = {"verdict": "UNKNOWN", "reason": error_label(exc)}
                incidents.append({"kind": "recette", "lane": lane, "number": None,
                                  "error": error_label(exc)})
        out_lanes[lane] = {
            "assigned": plate["assigned"] if plate else 0,
            "remaining": plate["remaining"] if plate else [],
            "arc": plate["arc"] if plate else None,
            "recette": rec,
            "adherence": adherence["lanes"].get(lane),
        }
        if avec_cap:
            # #21067 (revue du 07/12) : la charge par lane est une LIGNE
            # D'AVERTISSEMENT, pas un filtre -- le tableau la montre pour que
            # le coordinateur decide, il ne refuse rien.
            charge, etat = bc.charge_de_lane(lane, now, open_prs, run=fetteur_cap)
            out_lanes[lane]["cap"] = {
                "etat": etat,
                "charge": sum(charge.values()) if charge else None,
            }
    # #24373 : les EPICs Origami dont le pli suivant n'est pas deplie ne sont
    # pas servis aux lanes. Le tableau les montre : c'est la que le
    # coordinateur voit ce qui attend SON geste.
    origami = belt.get("origami_parking")
    if origami is None:
        # Le tapis rapide ne porte pas d'etat origami : le dire plutot que
        # laisser croire qu'aucun EPIC n'est parque (mesure nulle != mesure).
        origami = {"measured": False,
                   "reason": "le tirage ne porte pas d'etat origami"}
    parked = []
    for item in origami.get("details") or []:
        if item.get("parked"):
            parked.append({"number": item.get("epic"),
                           "title": item.get("title"),
                           "next_pli": item.get("next_pli"),
                           "reason": item.get("reason")})
    return {"drawn": len(grains), "families": group_picks(picks, now), "lanes": out_lanes,
            "previous_at": previous["assigned_at"] if previous else None,
            "adherence": adherence,
            "equite_pool": be.etat_du_pool(grains),
            "origami_parked": parked,
            "origami_parking": {"measured": bool(origami.get("measured")),
                                "reason": origami.get("reason"),
                                "count": len(parked)},
            "unreadable": incidents}



def etat_de_visite(p: dict) -> str:
    """L'etat de visite d'un grain : `servie`, `jamais`, `inconnu`.

    Delegué a `belt_equite` (extraction du 19/11).
    """
    return be.etat_de_visite(p)


def equite_dispatch(assignment: dict, belt: dict | None,
                    previous: dict | None = None) -> dict:
    """L'equite du DISPATCH : une racine deja servie ne passe pas devant les
    premieres visites. Voir `belt_equite` (extraction du 19/11).
    """
    return be.equite_dispatch(assignment, grains_du_belt(belt), previous)


def statut_hors_tirage(numero: int, declarations: dict[int, dict] | None,
                       non_mesures: frozenset[int] = frozenset()) -> dict:
    """L'etat d'un grain hors du tirage au regard des flux declares (D.4 point 3).

    Trois etats, jamais un refus : le mandat du 30/11 interdit un troisieme
    refus dans le tirage (deux seulement : label ``candidate-delivered`` et
    occupation par une PR ouverte). La file profonde est donc **annotee**,
    pas filtree : un flux declare la couvre, son absence avertit, un fil
    illisible est une **non mesure** -- jamais une absence de flux.
    """
    if numero in non_mesures:
        return {"numero": numero, "etat": "non mesuree"}
    d = (declarations or {}).get(numero)
    if not d:
        return {"numero": numero, "etat": "sans flux declare"}
    base = {"numero": numero, "part": d.get("part"),
            "echeance": d.get("echeance"), "lane_flux": d.get("lane")}
    if d.get("expire"):
        return {**base, "etat": "flux expire"}
    return {**base, "etat": "flux declare"}


def record(assignment: dict, belt: dict | None, now: datetime,
           previous: dict | None = None,
           open_prs: list[dict] | None = None,
           run=None, avec_cap: bool = False,
           declarations_flux: dict[int, dict] | None = None,
           flux_non_mesures: frozenset[int] = frozenset()) -> dict:
    """Valide et horodate la repartition decidee par le coordinateur.

    **Un AVERTISSEMENT, jamais un troisieme refus** (#21067, revu le 07/12).
    La greffe du 07/12 refusait un grain dont la charge en vol de la lane
    atteignait le cap (K = 2 sur l'item, K = 4 sur la famille) ; le mandat user
    du 30/11 interdit une exclusion de plus dans le tirage -- deux seulement,
    par label (``candidate-delivered``, ``pause``), et un desequilibre se
    corrige par une decision datee, pas par un filtre. Le cap reste donc
    MESURE et il AVERTIT : la charge est ecrite sous ``charge`` et chaque
    depassement sous ``avertissements_cap`` (lane, numero, motif), la
    repartition n'echoue jamais pour un cap. La decision appartient au
    coordinateur.

    Conséquence directe : le refus tout-ou-rien disparait. Un seul grain
    plafonne faisait auparavant echouer l'enregistrement de TOUTE la
    repartition (exit 1, aucun fichier de tirage) -- mesure du 07/12 : la lane
    ``myia-po-2025:CoursIA`` etait refusee alors que ``main`` l'accepte.

    Le cablage vit dans ``belt_cap`` : item bati sur le numero de la FILE (un
    grain hors tirage n'a pas d'entree et doit avertir), labels traduits
    (l'exemption de consolidation n'est pas aveugle), une seule passe reseau
    pour toutes les lanes, et l'etat de la mesure ecrit sous ``charge``
    (``mesuree`` / ``partielle`` / ``non mesuree``) : le cap est fail-OPEN, un
    cap inactif ne doit pas se lire comme respecte.
    ``avec_cap`` est la boucle du CLI (toujours vrai) ; les appels unitaires
    gardent le comportement d'avant, sans reseau.

    **Un grain ``delivered`` (label ``candidate-delivered``) n'entre pas dans la
    file d'une lane worker** (mesure du 2026-11-14 : 34 des 40 grains du tirage
    coordinateur etaient livres, et une partie etait partie dans les files des
    workers le 13/11). L'urne de cloture appartient au coordinateur, a son
    adjoint et au secretaire (``LANES_URNE_DELIVERED``) ; une worker qui la
    rencontre rend la main au lieu de la servir.

    Le refus porte sur les grains **visibles dans le tirage** : une issue que le
    tirage ne porte pas passe (le coordinateur compose ses files a partir du
    tirage ; une composition hors tirage n'est pas verifiable ici).

    **La file profonde est mesuree, jamais refusee** (T3-c seconde moitie,
    D.4 point 3) : quand ``declarations_flux`` est fourni (lecture des fils
    faite par le CLI), chaque grain absent du tirage est annote dans
    ``hors_tirage`` -- ``flux declare`` (couvert, la profondeur est
    autorisee), ``sans flux declare`` ou ``flux expire`` (l'avertissement
    ``avertissements_flux`` dit que la file profonde n'est servie que sous
    flux declare ; la repartition est enregistree quand meme) ou ``non
    mesuree`` (fil illisible). Sans ``declarations_flux``, le comportement
    d'avant est conserve : aucun champ ``hors_tirage``.

    **Un grain deja porte par une PR OUVERTE d'une autre lane** n'entre pas
    non plus (27/11, ``belt_occupation``). ``open_prs`` est la lecture des PRs
    ouvertes ; ``None`` quand elle n'a pas pu etre faite -- une absence de
    mesure, ecrite dans la repartition, jamais un ensemble vide.

    **Claims et reservations (G5, #29540 T6)** : la file d'une lane ne porte
    que ses ``NB_CLAIMS`` premiers grains, ce que la lane peut reclamer au
    tirage. Les suivants sont des ``reservations`` inscrites dans le tirage
    (visibles de toutes les lanes, jamais reclamees). Une reservation porte
    ``reserve_le`` (date de premiere inscription, reprise du tirage
    precedent) et ``cycles_sans_pr`` compte le TEMPS ECoule depuis cette
    date, en cycles de ``DUREE_CYCLE_H`` heures -- jamais le nombre d'appels
    a ``record``. A ``RESERVATION_TTL_CYCLES`` cycles sans PR ouverte, elle
    expire : elle sort du tirage et figure sous ``reservations_expirees``
    (le grain revient au tapis), que le CLI imprime. Un champ facultatif par
    lane dans l'assignation, ``jusqu_au: AAAA-MM-JJ``, suspend l'expiration
    tant que la date n'est pas passee (programme long). Sans lecture des PRs
    ouvertes (``open_prs is None``), l'expiration n'est pas mesuree : la date
    precedente est conservee telle quelle, jamais devinee.
    """
    titles = {int(p["number"]): p for p in grains_du_belt(belt)}
    index = (bo.index_par_issue(open_prs, pr_lane, pr_issue_refs)
             if open_prs is not None else None)
    seen: dict[int, str] = {}
    lanes = {}
    charges: dict[str, str] = {}
    avertissements: list[dict] = []
    hors_tirage: list[dict] = []
    avertissements_flux: list[dict] = []
    reservations_expirees: list[dict] = []
    fetteur = run if run is not None else bc.fetteur_memoise()
    for lane, info in assignment["lanes"].items():
        if avec_cap:
            charge, etat = bc.charge_de_lane(lane, now, open_prs, run=fetteur)
        else:
            charge, etat = None, bc.ETAT_NON_MESUREE
        charges[lane] = etat
        queue = []
        for n in info["queue"]:
            n = int(n)
            if n in seen:
                raise ValueError(bqr.refus_attribuee_deux_fois(n, seen[n], lane))
            seen[n] = lane
            p = titles.get(n, {})
            if p.get("klass") == "delivered" and lane not in LANES_URNE_DELIVERED:
                raise ValueError(
                    bqr.refus_grain_delivered(n, lane, LANES_URNE_DELIVERED))
            if index is not None:
                motif = bo.refus(n, lane, p, index)
                if motif:
                    raise ValueError(motif)
            motif_cap = bc.avertissement_cap(charge, lane, bc.item_du_belt(p, n),
                                             etat=etat)
            if motif_cap:
                # Jamais un refus : la repartition est enregistree, l'avertit.
                avertissements.append({"lane": lane, "number": n,
                                       "motif": motif_cap})
            if n not in titles and (declarations_flux is not None
                                    or flux_non_mesures):
                statut = statut_hors_tirage(n, declarations_flux,
                                             flux_non_mesures)
                hors_tirage.append({"lane": lane, **statut})
                if statut["etat"] == "sans flux declare":
                    avertissements_flux.append(
                        {"lane": lane, "number": n,
                         "motif": "grain hors du tirage sans flux declare "
                                  "(D.4 point 3) : la file profonde n'est servie "
                                  "que sous flux declare ; la repartition est "
                                  "enregistree, le coordinateur decide"})
                elif statut["etat"] == "flux expire":
                    avertissements_flux.append(
                        {"lane": lane, "number": n,
                         "motif": f"flux declare expire le "
                                  f"{statut.get('echeance')} : la profondeur "
                                  "n'est plus couverte ; la repartition est "
                                  "enregistree, le coordinateur decide"})
            queue.append({"number": n, "title": p.get("title"), "family": family_of(p) if p else None})
        claims, restes = queue[:NB_CLAIMS], queue[NB_CLAIMS:]
        reservations = []
        for item in restes:
            statut = _reservation_statut(previous, lane, item["number"], index,
                                         now, info.get("jusqu_au"))
            if statut["expire"]:
                reservations_expirees.append({"lane": lane, **item, **statut})
            else:
                reservations.append({**item, **statut})
        bloc = {"arc": info.get("arc"), "queue": claims,
                "reservations": reservations}
        if info.get("jusqu_au"):
            bloc["jusqu_au"] = info["jusqu_au"]
        lanes[lane] = bloc
    result = {"assigned_at": now.strftime("%Y-%m-%dT%H:%M:%SZ"), "lanes": lanes,
              "occupation": "mesuree" if index is not None else "non mesuree",
              "equite": equite_dispatch(assignment, belt, previous)}
    if avec_cap:
        result["charge"] = charges
        result["avertissements_cap"] = avertissements
    if hors_tirage:
        result["hors_tirage"] = hors_tirage
    if avertissements_flux:
        result["avertissements_flux"] = avertissements_flux
    if reservations_expirees:
        result["reservations_expirees"] = reservations_expirees
    return result


def _precedent_reservation(previous: dict | None, lane: str, numero: int) -> dict | None:
    for item in (previous or {}).get("lanes", {}).get(lane, {}).get("reservations", []):
        if int(item.get("number", -1)) == numero:
            return item
    return None


def _reservation_statut(previous: dict | None, lane: str, numero: int,
                        index: dict | None, now: datetime,
                        jusqu_au: str | None = None) -> dict:
    """Etat d'une reservation : date d'inscription, cycles ecoules, expiration.

    ``reserve_le`` est repris du tirage precedent quand la reservation y
    figurait deja (un tirage suivant ne redate pas une inscription ancienne).
    ``cycles_sans_pr`` compte le TEMPS ECoule depuis cette date, en cycles de
    ``DUREE_CYCLE_H`` heures : deux ``record`` a cinq minutes d'ecart
    n'avancent rien. Sans lecture des PRs ouvertes (``index`` absent), rien
    n'est expire : la date precedente est conservee, jamais devinee. Un
    numero porte par une PR ouverte ne pere pas. ``jusqu_au`` (AAAA-MM-JJ)
    suspend l'expiration tant que la date n'est pas passee.
    """
    precedent = _precedent_reservation(previous, lane, numero)
    reserve_le = precedent.get("reserve_le") if precedent else None
    if not reserve_le and precedent and precedent.get("cycles_sans_pr") is not None:
        # Tirage ancien, sans date : reconstruire la date depuis le compteur
        # porte (migration, jamais une invention d'expiration).
        reserve_le = (now - timedelta(
            hours=int(precedent["cycles_sans_pr"]) * DUREE_CYCLE_H)).strftime(
            "%Y-%m-%dT%H:%M:%SZ")
    if not reserve_le:
        reserve_le = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    try:
        debut = datetime.fromisoformat(reserve_le.replace("Z", "+00:00"))
    except ValueError:
        debut = now
    cycles = int((now - debut).total_seconds() // 3600 // DUREE_CYCLE_H)
    if index is None or numero in index:
        return {"reserve_le": reserve_le, "cycles_sans_pr": 0, "expire": False}
    if jusqu_au:
        try:
            limite = datetime.fromisoformat(jusqu_au).replace(tzinfo=timezone.utc)
        except ValueError:
            limite = None
        if limite is not None and now < limite:
            return {"reserve_le": reserve_le, "cycles_sans_pr": cycles,
                    "expire": False}
    return {"reserve_le": reserve_le, "cycles_sans_pr": cycles,
            "expire": cycles >= RESERVATION_TTL_CYCLES}


def _load_previous(arg: str | None) -> dict | None:
    if not arg:
        return None
    if arg == "latest":
        files = sorted(store_dir().glob("draw-*.json"))
        return json.loads(files[-1].read_text(encoding="utf-8")) if files else None
    return json.loads(Path(arg).read_text(encoding="utf-8"))


def _read_json(path: str | None):
    return json.loads(Path(path).read_text(encoding="utf-8")) if path else None


def main(argv: list[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("board")
    b.add_argument("--belt-json", required=True)
    b.add_argument("--previous", help="fichier d'une repartition precedente, ou 'latest'")
    b.add_argument("--lanes", default="", help="lanes a afficher, separees par des virgules")
    b.add_argument("--no-recette", action="store_true")
    b.add_argument("--json", action="store_true")
    r = sub.add_parser("record")
    r.add_argument("--assignment", required=True)
    r.add_argument("--belt-json")
    r.add_argument("--previous", help="repartition precedente ('latest') : la file "
                                         "en cours n'est pas penalisee")
    args = ap.parse_args(argv)
    now = datetime.now(timezone.utc)

    if args.cmd == "record":
        # Les PRs ouvertes : un grain porte par une autre lane est refuse. Une
        # lecture impossible est une ABSENCE DE MESURE : elle est dite, et la
        # repartition l'ecrit -- jamais un ensemble vide qui laisserait tout
        # passer en se lisant « aucune PR ouverte ».
        open_prs = None
        try:
            open_prs = gh_open_prs()
        except (subprocess.CalledProcessError, FileNotFoundError,
                json.JSONDecodeError) as exc:
            print(bqr.msg_prs_non_mesurees(error_label(exc)), file=sys.stderr)
        assignment = _read_json(args.assignment)
        belt = _read_json(args.belt_json)
        # La file profonde (T3-c seconde moitie) : les grains hors du tirage
        # sont mesures au regard des flux declares de leur fil. Une lecture
        # impossible est une NON MESURE, jamais une absence de flux.
        titres = {int(p["number"]) for p in grains_du_belt(belt)}
        hors = sorted({int(n) for info in assignment["lanes"].values()
                       for n in info["queue"]} - titres)
        declarations_flux, flux_non_mesures = {}, set()
        if hors:
            par_issue: dict[int, list[dict]] = {}
            for n in hors:
                try:
                    par_issue[n] = tf.commentaires_gh(n)
                except (RuntimeError, ValueError, subprocess.SubprocessError,
                        OSError) as exc:
                    flux_non_mesures.add(n)
                    print(bqr.msg_flux_non_mesure(f"#{n} : {error_label(exc)}"),
                          file=sys.stderr)
            declarations_flux, _journal = tf.decisions(par_issue, now)
        try:
            result = record(assignment, belt,
                            now, _load_previous(args.previous), open_prs=open_prs,
                            avec_cap=True,
                            declarations_flux=declarations_flux,
                            flux_non_mesures=frozenset(flux_non_mesures))
        except (ValueError, KeyError) as exc:
            print(bqr.msg_refus(exc))
            return 1
        store_dir().mkdir(parents=True, exist_ok=True)
        out = store_dir() / f"draw-{result['assigned_at'].replace(':', '')}.json"
        out.write_text(json.dumps(result, ensure_ascii=False, indent=1), encoding="utf-8")
        print(bqr.msg_repartition_enregistree(
            out, sum(len(v['queue']) for v in result['lanes'].values())))
        # Jamais un refus : le cap AVERTIT, et l'avertissement le dit a l'ecran
        # et dans le fichier de tirage (#21067, revue du 07/12).
        for av in result.get("avertissements_cap") or []:
            print(bqr.msg_avertissement_cap(av['lane'], av['number'], av['motif']))
        # Jamais un refus non plus : un grain hors du tirage sans flux declare
        # est enregistre et AVERTI (D.4 point 3, T3-c seconde moitie).
        for av in result.get("avertissements_flux") or []:
            print(bqr.msg_avertissement_flux(av['lane'], av['number'], av['motif']))
        # Les reservations expirees se voient a l'ecran, comme les autres
        # avertissements : au record suivant, le grain revient a zero sans
        # que personne l'ait su (revue de la tranche G5).
        for ex in result.get("reservations_expirees") or []:
            print(bqr.msg_reservation_expiree(ex['lane'], ex['number'],
                                              ex.get("cycles_sans_pr", 0)))
        return 0

    lanes = [x.strip() for x in args.lanes.split(",") if x.strip()]
    recette = None
    try:
        if not args.no_recette and lanes:
            listed = rd.gh_list()
            # Le tour de recette lisait chaque issue une fois par lane (#32177) :
            # la lecture est faite EN LOT, une fois pour toutes.
            recettes, recette_errors = gbulk.fetch_issues(
                [it["number"] for it in listed], with_body=True)

            def fetch(n: int) -> dict:
                payload = recettes.get(n)
                if payload is None:
                    raise subprocess.CalledProcessError(
                        1, "gh", output="",
                        stderr=recette_errors.get(n, "issue illisible"))
                return payload

            def recette(lane: str) -> dict:
                return rd.run(lane, rd.DEFAULT_WINDOW_DAYS, now, list_issues=lambda: listed, fetch_issue=fetch)
        # #25082 point D -- les PRs ouvertes de la flotte (attribution par le
        # tag `Grain:`) et les tirages que chaque lane a faits au tapis.
        # Une lecture impossible est une ABSENCE DE MESURE : elle est
        # nommee, jamais convertie en un zero qui se lirait « la lane n'a
        # rien fait du tapis ».
        open_prs = None
        adherence_measured = True
        try:
            open_prs = gh_open_prs()
        except (subprocess.CalledProcessError, FileNotFoundError,
                json.JSONDecodeError) as exc:
            adherence_measured = False
            print(bqr.msg_adherence_non_mesuree(error_label(exc)), file=sys.stderr)
        belt_draws = {lane: belt_draw_numbers(lane) for lane in lanes}
        result = board(_read_json(args.belt_json), lanes, _load_previous(args.previous), now, recette=recette,
                       open_prs=open_prs, belt_draws=belt_draws,
                       adherence_measured=adherence_measured, avec_cap=True)
    except (subprocess.CalledProcessError, FileNotFoundError, json.JSONDecodeError) as exc:
        print(bqr.msg_injoignable(type(exc).__name__, error_label(exc)))
        return 2
    unreadable_issues = [i for i in result.get("unreadable") or [] if i["kind"] == "issue"]
    assigned = sum(info.get("assigned", 0) for info in result["lanes"].values())
    if assigned and len(unreadable_issues) >= assigned:
        # Toutes les assiettes sont illisibles : le tableau ne mesurerait rien.
        # UNKNOWN honnete, nomme — plutot qu'un tableau vide qui se lit comme
        # « aucune issue servie » (#23115).
        first = unreadable_issues[0]
        print(bqr.msg_illisible(len(unreadable_issues), assigned,
                                first['number'], first['error']))
        return 2
    print(bqr.render_board_json(result) if args.json else bqr.render_board(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
