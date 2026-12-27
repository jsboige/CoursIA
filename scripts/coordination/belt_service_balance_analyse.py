#!/usr/bin/env python3
"""La couche d'ANALYSE et de RENDU de l'équilibre du service du tapis (T7 de #26364).

Extrait de `belt_service_balance.py` : ce module porte la DÉCISION pure et la
mise en forme. Il reçoit des structures déjà lues (services, issues ouvertes,
statistiques) et rend des structures ou du texte.

Le module est PUR : aucune lecture de fichier, aucun appel réseau, aucune
écriture, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun `print`. La lecture GitHub et l'horloge restent dans
l'organe, qui mesure puis délègue ici (`count_famine_progression_at` reçoit
l'instant courant en paramètre).

La frontière est vérifiée sur l'arbre syntaxique par
`scripts/tests/test_belt_service_balance_analyse.py`, et l'équivalence avec
l'organe d'avant est prouvée hors dépôt par le harnais
`/workspace/eq_t7_134/harnais.py`.
"""
from __future__ import annotations

import json
from collections import Counter as CounterType
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
from typing import Iterable

import grain_tag as gt


# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

COURANT_MAX_DAYS = 7       # age < 7j -> "courant" (mandat user 07/10)
ANCIEN_MIN_DAYS = 30       # age > 30j -> "ancien"
COURANT_CEILING_FRAC = 1 / 3   # plafond de 1/3 du service hebdo par lane


# ---------------------------------------------------------------------------
# Data classes
# ---------------------------------------------------------------------------


@dataclass
class Service:
    """Une issue servie dans la fenetre."""
    issue_number: int
    issue_created_at: str          # ISO8601
    service_date: str              # ISO8601 (close date ou PR merge date)
    service_kind: str              # "issue_close" | "pr_merge"
    pr_number: int | None = None
    pr_body: str | None = None
    lane: str | None = None        # attribution via Grain tag
    attribution_kind: str = "unknown"  # "grain" | "manuel" | "sans-lane" | "unknown"

    @property
    def age_days(self) -> float:
        """Age au service = service_date - createdAt, en jours."""
        try:
            d_serv = _parse_iso(self.service_date)
            d_crea = _parse_iso(self.issue_created_at)
            return (d_serv - d_crea).total_seconds() / 86400.0
        except Exception:
            return float("nan")

    @property
    def is_courant(self) -> bool:
        """age < 7 j."""
        a = self.age_days
        return a >= 0 and a < COURANT_MAX_DAYS

    @property
    def is_tapis(self) -> bool:
        """age >= 7 j (inclut ancien)."""
        return self.age_days >= COURANT_MAX_DAYS

    @property
    def is_ancien(self) -> bool:
        """age > 30 j (sous-classe de tapis)."""
        return self.age_days > ANCIEN_MIN_DAYS


@dataclass
class LaneStats:
    """Statistiques agregees par lane."""
    lane: str
    services: int = 0
    courant: int = 0
    tapis: int = 0
    ancien: int = 0
    sans_lane: int = 0
    warn: bool = False

    @property
    def courant_pct(self) -> float:
        if self.services == 0:
            return 0.0
        return self.courant / self.services

    @property
    def ancien_pct(self) -> float:
        if self.services == 0:
            return 0.0
        return self.ancien / self.services

    def finalize(self, threshold: float = COURANT_CEILING_FRAC) -> None:
        self.warn = self.courant_pct > threshold


# ---------------------------------------------------------------------------
# Pure helpers (testables without network)
# ---------------------------------------------------------------------------


def _parse_iso(s: str) -> datetime:
    """Parse ISO 8601 (avec ou sans Z)."""
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    return datetime.fromisoformat(s)


def classify_service(s: Service) -> str:
    """Classifie un service en 'courant', 'tapis' ou 'ancien' (mutuellement exclusif).

    Spec : courant (<7j) / tapis (>=7j) / ancien (>30j, sous-classe de tapis).
    On retourne l'age_class de plus haute specificite, pour les sorties
    individuelles (un service est toujours l'un des trois ; ancien est un
    cas particulier de tapis).
    """
    if s.is_courant:
        return "courant"
    if s.is_ancien:
        return "ancien"
    return "tapis"


def attribute_service(s: Service) -> None:
    """Remplit `s.lane` et `s.attribution_kind` a partir du body PR.

    Utilise le parseur canonique de `grain_tag.py`. Si pas de PR, classe
    `manuel`. Si PR sans tag lisible, `sans-lane` (a lister).
    """
    if not s.pr_body:  # None or empty string -> closure without PR body
        s.attribution_kind = "manuel"
        s.lane = None
        return

    tag = gt.parse_grain_tag(s.pr_body)
    if tag and tag.get("lane"):
        s.attribution_kind = "grain"
        s.lane = tag["lane"]
        return

    # Body present but tag absent or lane absent
    s.attribution_kind = "sans-lane"
    s.lane = None


def aggregate_by_lane(services: Iterable[Service]) -> dict[str, LaneStats]:
    """Agrege les services par lane attribution.

    Spec : un service est `courant` (<7j) ou `tapis` (>=7j). `ancien` est
    une sous-classe de `tapis` (>30j). Donc un service avec age=60 est
    tapis ET ancien, un service avec age=15 est tapis seulement.

    L'aggregation par lane incremente :
    - `courant` (mutuellement exclusif) OU `tapis` (mutuellement exclusif)
    - `ancien` (en supplement, sous-classe de tapis)

    Les services `sans-lane` sont agreges sous `_sans-lane`, les `manuel`
    sous `_manuel`, etc.
    """
    by_lane: dict[str, LaneStats] = {}
    for s in services:
        # Ensure attribution is computed before bucketing
        if s.attribution_kind == "unknown":
            attribute_service(s)
        if s.lane:
            key = s.lane
        else:
            key = f"_{s.attribution_kind or 'unknown'}"
        if key not in by_lane:
            by_lane[key] = LaneStats(lane=key)
        st = by_lane[key]
        st.services += 1
        if s.is_courant:
            st.courant += 1
            # Pas de tapis, pas de ancien
        elif s.is_tapis:
            st.tapis += 1
            if s.is_ancien:
                st.ancien += 1
        if s.attribution_kind == "sans-lane":
            st.sans_lane += 1
    for st in by_lane.values():
        st.finalize()
    return by_lane


def stock_open_by_month(open_issues: Iterable[dict]) -> dict[str, int]:
    """Stock d'issues ouvertes groupees par mois de creation (YYYY-MM)."""
    out: CounterType[str] = CounterType()
    for issue in open_issues:
        created = issue.get("createdAt", "")
        if not created:
            continue
        try:
            d = _parse_iso(created)
            out[d.strftime("%Y-%m")] += 1
        except Exception:
            continue
    return dict(sorted(out.items()))


def count_famine_progression_at(
    open_issues: Iterable[dict],
    now: datetime,
    threshold_weeks: int = 4,
) -> dict[str, int | list[int]]:
    """Compte les issues en famine de progression a l'instant `now` (#21067 item 4).

    Coeur PUR de `belt_service_balance.count_famine_progression` : l'organe
    lit l'horloge et passe `now` (timezone-aware), ce module decide.

    Une issue en famine = ouverte + creee il y a plus de N semaines.
    C'est un proxy : la fetcheuse ne ramene pas `updatedAt`, donc on
    mesure l'age de creation comme signal de stagnation. Une issue
    mergee (PR qui la ferme) sort de `open_issues` par construction.

    Args:
        open_issues: liste d'issues ouvertes (sortie de `fetch_open_issues`).
        now: instant de reference, timezone-aware.
        threshold_weeks: seuil en semaines (defaut 4).

    Returns:
        dict avec `count` (int) et `examples` (list[int] -- numeros des
        5 plus vieilles issues en famine, pour le diagnostic).
    """
    if not open_issues:
        return {"count": 0, "examples": []}
    threshold_days = threshold_weeks * 7
    in_famine: list[tuple[int, float]] = []
    for issue in open_issues:
        created_str = issue.get("createdAt", "")
        if not created_str:
            continue
        try:
            d = _parse_iso(created_str)
        except Exception:
            continue
        if d.tzinfo is None:
            d = d.replace(tzinfo=timezone.utc)
        age_days = (now - d).total_seconds() / 86400.0
        if age_days > threshold_days:
            in_famine.append((int(issue.get("number", 0)), age_days))
    in_famine.sort(key=lambda x: -x[1])  # oldest first
    return {
        "count": len(in_famine),
        "examples": [n for n, _ in in_famine[:5]],
    }


def deduplicate_services(services: list[Service]) -> list[Service]:
    """Dedoublonne les services sur `issue_number` seul.

    Une issue fermee par PR est dans `pr_merge` (via closingIssuesReferences,
    service_date = mergedAt) ET dans `manuel` (via closedAt, service_date =
    closedAt). GitHub ferme l'issue quelques secondes apres le merge, donc
    `mergedAt != closedAt` -- la cle (issue_number, service_date) ne marche
    pas et chaque fermeture via PR etait comptee deux fois. Le dedup sur
    `issue_number` seul resout le probleme.

    On garde le `pr_merge` (attribution par tag `Grain:` de la PR, plus
    precise) et on retire le `manuel`.

    En cas d'egalite (deux services pour le meme issue_number mais ni
    pr_merge ni manuels -- defensif), on garde le premier.
    """
    seen: dict[int, Service] = {}
    for s in services:
        key = s.issue_number
        if key in seen:
            # Preferer pr_merge (attribution par tag)
            if seen[key].service_kind == "pr_merge":
                continue
            if s.service_kind == "pr_merge":
                seen[key] = s
        else:
            seen[key] = s
    return list(seen.values())


# ---------------------------------------------------------------------------
# Rendering
# ---------------------------------------------------------------------------


MANUEL_RESIDUAL_MOTIVE = (
    "aucune visite lisible "
    "(aucun marqueur de la famille claim portant une lane dans les commentaires lus)"
)


def manuel_residual_section(manuel_services: list[Service]) -> list[str]:
    """Lignes de sortie du residuel `_manuel`, compte ET motif (#19804 acc. 1).

    Une fermeture reste en `_manuel` quand aucun marqueur de la famille
    claim (`CLAIMED`, `DELIVERED`, `RELEASED`, `DONE` ...) ne porte de lane
    dans le fil : c'est un seul motif par construction, mais il doit etre
    ECRIT dans la sortie -- un compte sans motif se lit comme une mesure
    inachevee (cf. contrainte du coordinateur du 12/10 sur #19804).

    Un `[INFO] candidate-delivered` SEUL ne suffit pas a attribuer : ce
    marqueur ne nomme pas de lane pour le lecteur de l'organe
    (`check_lane_claim._MARKER_RE`), il documente l'etat de l'issue, pas la
    visite. Les deux temoins vivent dans `--explain`.
    """
    lines = []
    n = len(manuel_services)
    lines.append("")
    lines.append(f"Fermetures sans PR restant en _manuel : {n}")
    if n:
        lines.append(f"  motif : {MANUEL_RESIDUAL_MOTIVE}")
        nums = sorted(s.issue_number for s in manuel_services)
        lines.append(f"  issues : {', '.join(f'#{x}' for x in nums)}")
    else:
        lines.append("  motif : sans objet (toute fermeture sans PR est attribuee)")
    return lines


def render_text(
    by_lane: dict[str, LaneStats],
    fleet_total: int,
    fleet_courant: int,
    fleet_ancien: int,
    stock: dict[str, int],
    famine: dict[str, int | list[int]] | None = None,
    manuel_services: list[Service] | None = None,
) -> str:
    """Tableau texte par lane + ligne flotte + ligne stock."""
    lines = []
    lines.append("Belt service balance (7 j)")
    lines.append("-" * 72)
    lines.append(f"{'lane':<32} {'svc':>4} {'courant':>8} {'tapis':>6} {'ancien':>7} {'warn':>5}")
    for lane in sorted(by_lane.keys()):
        st = by_lane[lane]
        warn = "[WARN]" if st.warn else ""
        lines.append(
            f"{lane:<32} {st.services:>4} {st.courant_pct:>7.0%} "
            f"{st.tapis:>6} {st.ancien_pct:>6.0%} {warn:>5}"
        )
    fleet_courant_pct = fleet_courant / fleet_total if fleet_total else 0
    fleet_ancien_pct = fleet_ancien / fleet_total if fleet_total else 0
    fleet_warn = "[WARN]" if fleet_courant_pct > COURANT_CEILING_FRAC else ""
    lines.append("-" * 72)
    lines.append(
        f"{'FLEET':<32} {fleet_total:>4} {fleet_courant_pct:>7.0%} "
        f"{'':>6} {fleet_ancien_pct:>6.0%} {fleet_warn:>5}"
    )
    if manuel_services is not None:
        lines.extend(manuel_residual_section(manuel_services))
    lines.append("")
    lines.append("Stock (issues ouvertes par mois de creation) :")
    if stock:
        for k in sorted(stock):
            lines.append(f"  {k} : {stock[k]}")
    else:
        lines.append("  (vide)")
    if famine:
        lines.append("")
        lines.append(
            f"Issues ouvertes creees > {famine['threshold_weeks']} sem. (proxy famine) : {famine['count']}"
        )
        if famine.get("examples"):
            lines.append(f"  plus vieilles : {', '.join(f'#{n}' for n in famine['examples'])}")
    return "\n".join(lines)


def render_json(
    services: list[Service],
    by_lane: dict[str, LaneStats],
    fleet_total: int,
    fleet_courant: int,
    fleet_ancien: int,
    stock: dict[str, int],
    famine: dict[str, int | list[int]] | None = None,
    manuel_services: list[Service] | None = None,
) -> str:
    out = {
        "services": [
            asdict(s) | {
                "age_days": s.age_days,
                "is_courant": s.is_courant,
                "is_tapis": s.is_tapis,
                "is_ancien": s.is_ancien,
            }
            for s in services
        ],
        "by_lane": {k: asdict(v) | {"courant_pct": v.courant_pct, "ancien_pct": v.ancien_pct} for k, v in by_lane.items()},
        "fleet": {
            "total": fleet_total,
            "courant": fleet_courant,
            "ancien": fleet_ancien,
            "courant_pct": fleet_courant / fleet_total if fleet_total else 0,
            "ancien_pct": fleet_ancien / fleet_total if fleet_total else 0,
            "warn": (fleet_courant / fleet_total if fleet_total else 0) > COURANT_CEILING_FRAC,
        },
        "stock": {"open_by_month": stock},
    }
    if manuel_services is not None:
        out["manuel_closure"] = {
            "count": len(manuel_services),
            "motive": MANUEL_RESIDUAL_MOTIVE if manuel_services else None,
            "issues": sorted(s.issue_number for s in manuel_services),
        }
    if famine:
        out["famine"] = famine
    return json.dumps(out, indent=2, ensure_ascii=False)


def render_dashboard_line(
    by_lane: dict[str, LaneStats],
    fleet_total: int,
    fleet_courant: int,
    famine: dict[str, int | list[int]] | None = None,
) -> str:
    """Une ligne compacte d'environ 200 chars pour le [DONE] du coordinateur."""
    fleet_pct = (fleet_courant / fleet_total * 100) if fleet_total else 0
    parts = []
    for lane in sorted(by_lane.keys()):
        st = by_lane[lane]
        if st.services > 0:
            tag = "[WARN] " if st.warn else ""
            parts.append(f"{lane}:{st.courant_pct:.0%}")
    summary = " ".join(parts)
    famine_str = ""
    if famine and famine.get("count", 0) > 0:
        famine_str = f" famine={famine['count']}>{famine['threshold_weeks']}w"
    line = f"belt-balance[7j]: fleet={fleet_total}s {fleet_pct:.0f}%courant{famine_str} -- {summary}"
    return line[:240]
