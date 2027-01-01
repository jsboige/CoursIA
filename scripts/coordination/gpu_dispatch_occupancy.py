from __future__ import annotations

import json
from collections import defaultdict
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Iterable, Sequence

try:
    from .gpu_dispatch_data import FLEET_FILE, Observation, TERMINAL_STATES, LATE_RELEASE_GRACE_H
except ImportError:
    from gpu_dispatch_data import FLEET_FILE, Observation, TERMINAL_STATES, LATE_RELEASE_GRACE_H

# --------------------------------------------------------------------------
# Fenetres d'occupation
# --------------------------------------------------------------------------

@dataclass
class Window:
    """Une fenetre d'occupation : [start, end). ``end is None`` = encore ouverte."""

    device: str
    start: datetime
    end: datetime | None = None
    workload: str = ""
    holder: str = ""
    closed_by: str = ""

    def clip(self, since: datetime, until: datetime) -> tuple[datetime, datetime] | None:
        end = self.end or until
        start = max(self.start, since)
        stop = min(end, until)
        if stop <= start:
            return None
        return start, stop


def build_windows(observations: Iterable[Observation]) -> list[Window]:
    """Les fenetres d'occupation d'un device.

    Regles, dans cet ordre :
    - un `held` **ouvre** une fenetre ; un second `held` sur la meme fenetre
      ne la rouvre pas (la fenetre continue, elle n'est pas recomptee) ;
    - un etat terminal (`released`, `stale`) **ferme** la fenetre ouverte, a
      l'horodatage de l'observation qui ferme ;
    - un `held` jamais ferme reste **ouvert** : il occupe jusqu'a la fin de la
      fenetre demandee, et il est signale (c'est la reservation perimee que la
      purge hebdomadaire doit poursuivre).

    Temoin negatif : une observation `released` **sans** `held` qui la precede
    ne ferme aucune fenetre et n'en ouvre aucune -- un device jamais tenu n'a
    pas d'occupation a compter.
    """
    by_device: dict[str, list[Observation]] = defaultdict(list)
    for observation in observations:
        by_device[observation.device].append(observation)

    windows: list[Window] = []
    for device, items in by_device.items():
        items = sorted(items, key=lambda o: (o.observed_at or datetime.min.replace(tzinfo=timezone.utc)))
        current: Window | None = None
        for observation in items:
            state = observation.state.lower()
            if state == "held":
                if current is None:
                    start = observation.started_at or observation.observed_at
                    if start is None:
                        continue
                    current = Window(device=device, start=start,
                                     workload=observation.workload, holder=observation.holder)
                else:
                    # Re-annonce sur une fenetre deja ouverte : la fenetre
                    # continue, on garde le debut le plus ancien.
                    if observation.started_at and observation.started_at < current.start:
                        current.start = observation.started_at
                continue
            if state in TERMINAL_STATES and current is not None:
                end = observation.observed_at or current.end
                # Une liberation publiee **tardivement** (au-dela de la fin
                # annoncee, plus d'une grace) est une correction : la fenetre
                # se ferme a la fin annoncee. Le delai de publication n'est
                # pas de l'occupation, et le device paraitrait pris 43 jours.
                expected = observation.expected_end
                if (state == "released" and end is not None and expected is not None
                        and end > expected
                        and (end - expected).total_seconds() > LATE_RELEASE_GRACE_H * 3600.0):
                    end = expected
                    current.closed_by = "released-late"
                if end is not None:
                    current.end = end
                    current.closed_by = current.closed_by or state
                    windows.append(current)
                    current = None
        if current is not None:
            windows.append(current)
    return windows


def union_seconds(windows: Iterable[Window], since: datetime, until: datetime) -> float:
    """La duree **union** des fenetres : deux fenetres qui se recouvrent ne
    comptent qu'une fois. Sans cela, un device qui se reclame deux fois en
    parallele compterait double, et le taux d'occupation depasserait 100 %."""
    intervals: list[tuple[datetime, datetime]] = []
    for window in windows:
        clipped = window.clip(since, until)
        if clipped is not None:
            intervals.append(clipped)
    if not intervals:
        return 0.0
    intervals.sort()
    merged: list[tuple[datetime, datetime]] = [intervals[0]]
    for start, end in intervals[1:]:
        last_start, last_end = merged[-1]
        if start <= last_end:
            merged[-1] = (last_start, max(last_end, end))
        else:
            merged.append((start, end))
    return sum((end - start).total_seconds() for start, end in merged)


def daily_series(windows: Iterable[Window], since: datetime, until: datetime) -> dict[str, float]:
    """Les heures occupees par jour UTC, sur l'**union** des fenetres."""
    intervals: list[tuple[datetime, datetime]] = []
    for window in windows:
        clipped = window.clip(since, until)
        if clipped is not None:
            intervals.append(clipped)
    if not intervals:
        return {}
    intervals.sort()
    merged: list[tuple[datetime, datetime]] = [intervals[0]]
    for start, end in intervals[1:]:
        last_start, last_end = merged[-1]
        if start <= last_end:
            merged[-1] = (last_start, max(last_end, end))
        else:
            merged.append((start, end))
    per_day: dict[str, float] = {}
    for start, end in merged:
        cursor = start
        while cursor < end:
            next_day = datetime.combine(
                cursor.date() + timedelta(days=1), datetime.min.time(), tzinfo=timezone.utc
            )
            stop = min(end, next_day)
            per_day[cursor.date().isoformat()] = (
                per_day.get(cursor.date().isoformat(), 0.0) + (stop - cursor).total_seconds()
            )
            cursor = stop
    return per_day


# --------------------------------------------------------------------------
# Devices : etat vivant, fraicheur, occupation
# --------------------------------------------------------------------------

@dataclass
class DeviceState:
    """L'etat d'un device, tel que le registre le dit -- et ce qu'il ne dit pas."""

    device: str
    machine: str
    gpu_index: int
    state: str = "unknown"
    holder: str = ""
    workload: str = ""
    started_at: datetime | None = None
    last_observed_at: datetime | None = None
    evidence_age_h: float | None = None
    busy_seconds: float = 0.0
    occupancy_pct: float = 0.0
    windows: int = 0
    open_windows: int = 0
    vram_gib: float | None = None
    #: VRAM libre **mesuree** au moment de la derniere observation publiee
    #: par la machine qui porte le device. `None` = marge non mesuree : le
    #: plan ne juge alors que la capacite, et le dit.
    vram_free_gib: float | None = None
    #: Niveau de la porte de RAM de l'hote distant ("VERT"/"ORANGE"/"ROUGE").
    ram_level: str = ""
    role: str = ""
    source: str = ""
    lane: str = ""

    @property
    def evidence_is_fresh(self) -> bool:
        return self.evidence_age_h is not None


def device_states(
    observations: Sequence[Observation],
    windows: Sequence[Window],
    since: datetime,
    until: datetime,
) -> list[DeviceState]:
    """L'etat vivant de chaque device vu par le registre.

    L'etat vivant = la **derniere** observation publiee pour le device. Une
    observation qui n'a jamais ete suivie d'une autre ne dit rien de l'etat
    actuel : sa fraicheur est mesuree, pour que le plan puisse la refuse.
    """
    latest: dict[str, Observation] = {}
    for observation in observations:
        device = observation.device
        previous = latest.get(device)
        if previous is None or (observation.observed_at or datetime.min.replace(tzinfo=timezone.utc)) >= (
            previous.observed_at or datetime.min.replace(tzinfo=timezone.utc)
        ):
            latest[device] = observation

    by_device_windows: dict[str, list[Window]] = defaultdict(list)
    for window in windows:
        by_device_windows[window.device].append(window)

    states: list[DeviceState] = []
    for device, observation in sorted(latest.items()):
        device_windows = by_device_windows.get(device, [])
        busy = union_seconds(device_windows, since, until)
        span = (until - since).total_seconds()
        state = DeviceState(
            device=device,
            machine=observation.machine,
            gpu_index=observation.gpu_index,
            state=observation.state or "unknown",
            holder=observation.holder,
            workload=observation.workload,
            started_at=observation.started_at,
            last_observed_at=observation.observed_at,
            busy_seconds=busy,
            occupancy_pct=round(100.0 * busy / span, 2) if span > 0 else 0.0,
            windows=len(device_windows),
            open_windows=sum(1 for w in device_windows if w.end is None),
            vram_free_gib=observation.vram_free_gib,
            ram_level=observation.ram_level,
        )
        if observation.observed_at is not None:
            state.evidence_age_h = round((until - observation.observed_at).total_seconds() / 3600.0, 2)
        states.append(state)
    return states


def load_fleet(path: Path = FLEET_FILE) -> dict[str, dict[str, Any]]:
    """Le roster des devices : capacite VRAM, role, **source** de la capacite.

    Une capacite declaree sans source serait une invention : chaque entree
    porte la ligne qui l'etablit (une mesure locale, ou une observation
    publiee de la machine concernee).
    """
    if not path.exists():
        return {}
    payload = json.loads(path.read_text(encoding="utf-8"))
    roster: dict[str, dict[str, Any]] = {}
    for entry in payload.get("devices", []):
        device = f"{entry.get('machine')}#gpu{entry.get('gpu')}"
        roster[device] = entry
    return roster
