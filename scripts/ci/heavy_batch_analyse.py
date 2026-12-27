#!/usr/bin/env python3
"""Analyse et selection du lot lourd -- module NEUF et PUR (#26364, tranche T7).

La couche d'ANALYSE sort de l'organe `scripts/ci/heavy_batch.py` vers ce
module : tout ce qui DECIDE a partir de structures deja lues -- creneaux,
fiches de PR, selection du lot, porte du coordinateur, verdict de bissection,
resume et rendu -- vit ici, sans toucher au monde.

Le module est PUR : il recoit du texte ou des structures deja lues et rend
des structures. Aucune lecture de fichier, aucun appel reseau, aucune
ecriture, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun `print`. L'organe garde la COLLECTE (reseau, fichiers,
horloge, sous-processus, sortie) et reexporte les noms extraits dans son
espace de noms : le comportement observable de l'organe ne change pas.

`pool_review_verdicts.classify_pr` est appele par `build_entry` : c'est le
classifieur PUR des verdicts de revue, deja lu par l'organe.
"""
from __future__ import annotations

import re
from datetime import datetime, timezone
from typing import Any

import pool_review_verdicts as pool

#: Le coordinateur : son APPROVE est la porte d'entree des PRs de fork.
COORDINATOR_LOGIN = "myia-ai-01"


class Slot:
    """Un creneau de lot : une heure de depart et une echeance de fin (UTC)."""

    def __init__(self, name: str, start: tuple[int, int], deadline: tuple[int, int]) -> None:
        self.name = name
        self.start = start
        self.deadline = deadline

    @property
    def start_minutes(self) -> int:
        return self.start[0] * 60 + self.start[1]

    @property
    def deadline_minutes(self) -> int:
        return self.deadline[0] * 60 + self.deadline[1]

    def as_dict(self) -> dict[str, Any]:
        return {
            "nom": self.name,
            "debut_utc": f"{self.start[0]:02d}:{self.start[1]:02d}",
            "echeance_utc": f"{self.deadline[0] % 24:02d}:{self.deadline[1]:02d}",
        }


#: Les quatre creneaux du plan (UTC). L'echeance du dernier creneau est
#: celle du lendemain 00:00.
SLOTS: tuple[Slot, ...] = (
    Slot("creneau-1", (4, 30), (10, 0)),
    Slot("creneau-2", (10, 30), (13, 0)),
    Slot("creneau-3", (16, 30), (21, 30)),
    Slot("creneau-4", (21, 30), (24, 0)),
)


def active_slot(now: datetime) -> Slot | None:
    """Creneau actif a l'instant donne.

    Fonction pure : elle ne lit pas l'horloge, elle raisonne sur l'instant
    qu'on lui donne -- c'est ce qui la rend testable. Les quatre fenetres
    pavent la journee, la derniere a cheval sur minuit (21:30 -> 04:30).
    """
    minutes = now.hour * 60 + now.minute
    for index, slot in enumerate(SLOTS):
        following = SLOTS[(index + 1) % len(SLOTS)]
        if index == len(SLOTS) - 1:
            # fenetre a cheval sur minuit
            if minutes >= slot.start_minutes or minutes < following.start_minutes:
                return slot
        elif slot.start_minutes <= minutes < following.start_minutes:
            return slot
    return None


def build_entry(
    node: dict[str, Any],
    *,
    verdict: str | None = None,
    approved_by_coordinator: bool | None = None,
) -> dict[str, Any]:
    """Normalise une PR en fiche de lot (fonction pure).

    `verdict` et `approved_by_coordinator` peuvent etre fournis : la lecture
    en ligne les calcule depuis le noeud complet, la lecture par phases les
    fournit deja calcules (c'est plus econome sur l'API).

    L'approbation du coordinateur vaut **pour la tete** : une APPROVE posee
    sur une tete qui a bouge depuis ne couvre pas le contenu qui mergera.
    """
    reviews = node.get("reviews") or []
    comments = node.get("comments") or []
    head_sha = node.get("headRefOid") or ""
    if verdict is None:
        verdict = pool.classify_pr(
            {
                "number": node.get("number"),
                "title": node.get("title") or "",
                "createdAt": node.get("createdAt") or "",
                "mergeStateStatus": node.get("mergeStateStatus") or "",
                "reviewDecision": node.get("reviewDecision"),
                "reviews": {"nodes": reviews},
                "comments": {"nodes": comments},
            }
        )["verdict"]
    if approved_by_coordinator is None:
        approved_by_coordinator = bool(head_sha) and any(
            (review.get("author") or {}).get("login") == COORDINATOR_LOGIN
            and (review.get("state") or "") == "APPROVED"
            and (review.get("commit_id") or review.get("commitId") or "") == head_sha
            for review in reviews
        )
    return {
        "number": node.get("number"),
        "title": node.get("title") or "",
        "created_at": node.get("createdAt") or "",
        "head_sha": head_sha,
        "fork": bool(node.get("isCrossRepository")),
        "approved_by_coordinator": approved_by_coordinator,
        "verdict": verdict,
        "merge_state_status": node.get("mergeStateStatus") or "",
    }


def select_batch(
    entries: list[dict[str, Any]], max_prs: int
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Choisit les PRs du lot et nomme l'exclusion de chacune des autres.

    **La porte est l'APPROVE du coordinateur a la tete exacte.** C'est la
    meme porte que le merge franchit, donc le lot mesure la duree du lot
    **reel** -- celui qui mergera. Un `LGTM` dans le corps d'une review
    Hermes n'est pas une approbation : c'est un avis, pas la porte. Le
    verdict de revue est lu et affiche (il informe le rapport), mais il ne
    selectionne plus.

    **`max_prs <= 0` ne plafonne pas.** Le lot n'a pas de taille maximale
    par defaut : c'est la porte qui decide de ce qui entre, et un plafond
    applique APRES la porte ne fait que retrancher des PRs que le merge
    mergera (mesure du 2026-11-09 : 15 PRs inspectees, 1 selectionnee sous
    un plafond de 4 -- le plafond decideait du lot, pas la porte).

    Fonction pure : elle raisonne sur des fiches deja normalisees, sans lire
    l'API. L'ordre est l'anciennete (la plus ancienne d'abord) -- une PR qui
    vieillit passe avant les autres.
    """
    ordered = sorted(entries, key=lambda e: (e.get("created_at") or "", e.get("number") or 0))
    selected: list[dict[str, Any]] = []
    excluded: list[dict[str, Any]] = []
    for entry in ordered:
        if max_prs > 0 and len(selected) >= max_prs:
            excluded.append({**entry, "motif": "lot plein (taille maximale atteinte)"})
            continue
        if entry["fork"] and not entry["approved_by_coordinator"]:
            excluded.append({**entry, "motif": "PR de fork sans l'APPROVE du coordinateur"})
            continue
        if not entry["approved_by_coordinator"]:
            excluded.append(
                {
                    **entry,
                    "motif": (
                        "pas d'APPROVE du coordinateur a la tete exacte "
                        f"(verdict de revue : {entry['verdict']})"
                    ),
                }
            )
            continue
        selected.append(entry)
    return selected, excluded


def coordinator_approval(reviews: object, head_sha: str | None) -> bool:
    """Verdict d'approbation du coordinateur sur une liste de reviews lue.

    Coeur PUR de `has_coordinator_approval` : l'organe lit les reviews par
    REST, ce module decide. **Latest-wins** : sur une meme tete, c'est la
    DERNIERE review du coordinateur qui fait foi. Une APPROVE suivie d'une
    CHANGES_REQUESTED a la meme tete n'est plus une approbation -- la porte
    s'est refermee. Les reviews sont renvoyees par ordre de soumission : on
    prend donc la DERNIERE qui porte la tete.

    **Fail-closed** : une tete inconnue, un payload qui n'est pas une liste
    ne valent pas approbation -- on ne verifie pas ce qu'on n'a pas lu.
    """
    if not head_sha:
        return False
    if not isinstance(reviews, list):
        return False
    latest_state: str | None = None
    for review in reviews:
        login = (review.get("user") or {}).get("login")
        commit = review.get("commit_id") or review.get("commitId") or ""
        if login != COORDINATOR_LOGIN or commit != head_sha:
            continue
        latest_state = review.get("state") or ""
    return latest_state == "APPROVED"


def pr_dispatched_autorise(entry: dict[str, Any]) -> tuple[bool, str]:
    """Une PR designee par le coordinateur entre-t-elle dans le lot ?

    La garde fork n'est pas negociable : le lot execute du code de PR sur
    nos runners, et une PR de fork n'y entre qu'apres l'APPROVE du
    coordinateur. **Une designation ne leve pas cette garde** -- la
    designation autorise le test, elle n'autorise pas l'execution d'un code
    de fork.

    La regle de verdict, elle, est couverte par la designation : le
    coordinateur demande *ce* test-la.

    Fonction pure : elle raisonne sur la fiche, sans lire l'API.
    """
    if entry.get("fork") and not entry.get("approved_by_coordinator"):
        return False, "PR de fork sans l'APPROVE du coordinateur"
    return True, ""


def summarize(results: dict[str, Any], now: datetime) -> dict[str, Any]:
    """Mesure d'un lot : duree, fin dans les temps, etat par PR.

    Fonction pure : elle lit un resultat de lot deja produit et le rend. Le
    creneau de reference est celui du lot lui-meme (son heure de **debut**),
    pas celui de l'instant de la lecture : un lot lance a 04:30 qui se termine
    a 11:00 doit etre juge sur l'echeance de 10:00, pas sur celle du creneau
    suivant. La comparaison se fait en **ecart au debut du creneau**, ce qui
    rend le cas du dernier creneau (echeance a minuit le lendemain) correct.
    """
    started = results.get("started_at")
    finished = results.get("finished_at")
    duration_s = results.get("duration_s")

    anchor: datetime | None = None
    if started:
        try:
            anchor = _parse_iso(started)
        except ValueError:
            anchor = None
    slot = active_slot(anchor) if anchor is not None else active_slot(now)

    if duration_s is None and started and finished:
        try:
            delta = _parse_iso(finished) - _parse_iso(started)
            duration_s = delta.total_seconds()
        except ValueError:
            duration_s = None
    within = None
    if slot is not None and finished and anchor is not None:
        try:
            end = _parse_iso(finished)
        except ValueError:
            end = None
        if end is not None:
            elapsed = (end.hour * 60 + end.minute - slot.start_minutes) % (24 * 60)
            allowed = (slot.deadline_minutes - slot.start_minutes) % (24 * 60)
            within = elapsed <= allowed
    prs = results.get("prs") or []
    integration = results.get("integration") or {}
    arbre = integration.get("arbre") or {}
    bissection = integration.get("bissection") or {}
    return {
        "creneau": slot.as_dict() if slot else None,
        "duree_lot_s": duration_s,
        "fin_avant_echeance": within,
        "prs_concernes": len(prs),
        "prs_rouges": sum(1 for p in prs if (p.get("statut") or "") == "rouge"),
        "prs": prs,
        "arbre_integration": {
            "statut": integration.get("statut"),
            "prs_integrees": arbre.get("prs_integrees") or [],
            "conflits": arbre.get("conflits") or [],
            "pr_coupable": bissection.get("pr_coupable"),
            "bissection": bissection.get("statut"),
        },
    }


def _parse_iso(value: str) -> datetime:
    """Lit un horodatage ISO ; sans fuseau, on suppose UTC."""
    parsed = datetime.fromisoformat(value)
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed


#: Codes de sortie de `git bisect run` : 0 = bon, 1 = mauvais, 125 =
#: indetermine (ce commit ne se teste pas). Tout autre code >= 126 annule la
#: bissection.
BISECT_GOOD = 0
BISECT_BAD = 1
BISECT_SKIP = 125

#: Marqueurs d'une sortie pytest qui rend la mesure **impossible** (pas
#: rouge) : une dependance absente n'est pas une regression.
UNMEASURABLE_MARKERS = ("ModuleNotFoundError", "ImportError while importing")


def bisect_verdict(returncode: int, output: str) -> int:
    """Code de sortie que `git bisect run` attend pour une passe mesuree.

    Coeur PUR de `bisect_run` : l'organe verifie les cibles et lance la
    suite, ce module traduit le resultat. Un delai depasse (124) ou une
    dependance absente rendent la mesure **indeterminee** (125), jamais
    « mauvais » : la bissection n'accuse pas un commit qui n'a jamais ete
    teste.
    """
    if returncode == 0:
        return BISECT_GOOD
    if any(marker in output for marker in UNMEASURABLE_MARKERS):
        return BISECT_SKIP
    if returncode == 124:
        return BISECT_SKIP
    return BISECT_BAD


def pr_number_from_subject(subject: str | None) -> int | None:
    """Numero de la PR que porte le commit d'une fusion.

    Fonction pure : elle lit le **sujet** du commit. Un sujet qui ne porte
    pas la marque rend `None` -- un commit qui n'est pas un des nôtres n'est
    jamais designe comme coupable.
    """
    match = re.search(r"lot: PR #(\d+)", subject or "")
    return int(match.group(1)) if match else None


def _render_slot(payload: dict[str, Any]) -> str:
    lines = [f"maintenant (UTC) : {payload['maintenant_utc']}"]
    slot = payload.get("creneau")
    if slot:
        lines.append(f"creneau actif : {slot['nom']} ({slot['debut_utc']} -> {slot['echeance_utc']})")
    else:
        lines.append("creneau actif : aucun (hors creneau)")
    for entry in payload["creneaux"]:
        lines.append(f"  - {entry['nom']} : {entry['debut_utc']} -> {entry['echeance_utc']}")
    return "\n".join(lines) + "\n"


def _render_batch(payload: dict[str, Any]) -> str:
    lines = ["## Lot en ombre", ""]
    lines.append(f"- PRs inspectees : **{payload['pool_inspecte']}**")
    lines.append(f"- PRs selectionnees : **{len(payload['selectionnees'])}**")
    lines.append("")
    lines.append("| PR | titre | fork | verdict |")
    lines.append("|---|---|---|---|")
    for entry in payload["selectionnees"]:
        lines.append(
            f"| #{entry['number']} | {entry['title'][:60]} | "
            f"{'oui' if entry['fork'] else 'non'} | {entry['verdict']} |"
        )
    if payload["exclues"]:
        lines.append("")
        lines.append("### Exclues")
        lines.append("")
        for entry in payload["exclues"]:
            lines.append(f"- #{entry['number']} — {entry['motif']}")
    return "\n".join(lines) + "\n"


def _render_summary(payload: dict[str, Any]) -> str:
    lines = ["## Mesure du lot", ""]
    slot = payload.get("creneau")
    if slot:
        lines.append(f"- creneau : **{slot['nom']}** ({slot['debut_utc']} -> {slot['echeance_utc']})")
    duration = payload.get("duree_lot_s")
    lines.append(f"- duree du lot : **{duration if duration is not None else 'inconnue'}** s")
    within = payload.get("fin_avant_echeance")
    lines.append(
        f"- fin dans les temps : **{'oui' if within else ('non' if within is False else 'indetermine')}**"
    )
    lines.append(f"- PRs concernees : **{payload['prs_concernes']}** (dont {payload['prs_rouges']} rouges)")
    arbre = payload.get("arbre_integration")
    if arbre:
        lines.append("")
        lines.append("### Arbre d'integration")
        lines.append("")
        lines.append(f"- statut : **{arbre.get('statut')}**")
        lines.append(f"- PRs integrees : **{arbre.get('prs_integrees')}**")
        if arbre.get("conflits"):
            lines.append(
                "- conflits : "
                + ", ".join(f"#{c.get('pr')}" for c in arbre["conflits"])
            )
        lines.append(f"- bissection : **{arbre.get('bissection')}**")
        if arbre.get("pr_coupable"):
            lines.append(f"- **PR coupable : #{arbre['pr_coupable']}**")
    return "\n".join(lines) + "\n"
