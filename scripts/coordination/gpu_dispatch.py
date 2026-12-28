#!/usr/bin/env python3
"""Dispatch GPU de la flotte : occupation mesuree dans la duree, plan de routage.

Ce module ne reimplemente ni le registre ni le lanceur :

- l'**etat** des devices appartient a `scripts/coordination/ledger/debt_ledger.py`
  (ledger `gpu-reservation`, reference `jsboige/coursia-gpu-ledger`, branche
  `ops/gpu-ledger`) ;
- l'**admission** d'un lancement appartient a `scripts/ci/gpu_register.py`
  (charge de commit de l'hote < 90 %, marge disque, VRAM libre) et au lanceur
  `scripts/ci/run_guarded.py` ;
- la **preuve** que le run est passe par les trois etages appartient a
  `scripts/ci/gpu_stage_proof.py`.

Ce que ce module ajoute, et qui n'existait nulle part :

1. **L'occupation dans la duree.** Le registre dit *qui tient la carte
   maintenant* ; il ne dit pas *combien de temps la carte a ete tenue*. On
   reconstruit les fenetres `held` -> `released` par device, on prend leur
   **union** (deux fenetres qui se recouvrent ne comptent pas deux fois) et on
   rend un taux par device, par jour, sur la fenetre demandee.

2. **La fraicheur de la preuve.** Une observation vieille de 27 jours dit
   "released" sans dire rien de l'etat du device aujourd'hui. Le registre la
   prend pourtant pour un etat vivant : c'est un **angle mort**, mesure sur la
   flotte (les deux autres machines qui publient n'ont que 2 et 3 observations,
   les dernieres datant de 25 et 27 jours). Un plan de routage qui ignore ce
   fait route a l'aveugle. Ici, la fraicheur est une **porte** : au-dela de
   `--max-evidence-age-hours`, le device n'est pas une cible.

3. **Le plan de routage.** Des jobs declares (JSON) sont associes aux devices
   admissibles, avec pour chaque choix la **raison ecrite** et la commande de
   reservation a executer. Un job qui ne trouve pas de device admissible sort
   avec le motif (pas un silence).

Temoins negatifs (ils sont dans les tests, pas seulement dans la prose) :

- une observation `released` **sans** `held` qui la precede ne compte **aucune**
  occupation : un device qui n'a jamais ete tenu n'a pas de taux qui derive
  d'une liberation ;
- deux fenetres qui se recouvrent ne sont comptees **qu'une fois** ;
- un job dont le besoin de VRAM depasse **tous** les devices sort `NO_DEVICE` ;
- un device dont l'etat est `held`, `stale`, ou sans observation, **n'est jamais**
  une cible de routage.

Usage :

    python scripts/coordination/gpu_dispatch.py occupancy --since 2026-11-01
    python scripts/coordination/gpu_dispatch.py occupancy --since 2026-11-01 --json
    python scripts/coordination/gpu_dispatch.py plan --jobs .tmp/gpu-jobs.json
    python scripts/coordination/gpu_dispatch.py plan --jobs .tmp/gpu-jobs.json --json
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Iterable, Sequence

REPO_ROOT = Path(__file__).resolve().parents[2]
FLEET_FILE = Path(__file__).resolve().parent / "gpu_fleet.json"

#: Branche de reference du registre GPU (depot prive `jsboige/coursia-gpu-ledger`).
LEDGER_BRANCH = "ops/gpu-ledger"
LEDGER_REMOTE = "gpu-ledger"
LEDGER_PREFIX = "gpu-reservation"

#: Etats terminaux d'une observation : ils ferment une fenetre d'occupation.
TERMINAL_STATES = ("released", "stale")

#: Plafond de charge de commit de l'hote (mandat user 2026-10-29 : 85 % etait
#: le regime nominal, 90 % le plafond).
COMMIT_CEILING_PCT = 90.0

#: Fraicheur maximale d'une preuve d'etat, en heures, pour qu'un device soit
#: une cible de routage. Au-dela, l'etat est inconnu, pas "libre".
DEFAULT_MAX_EVIDENCE_AGE_H = 24.0

#: La machine de cette lane : elle est seule a lancer sur son GPU, et c'est
#: la seule ou l'admission locale est mesurable (`gpu_register.py`).
LOCAL_MACHINE = "myia-ai-01"

#: La porte de **RAM** de l'hote, qui vit dans le workspace Maintenance (pas
#: dans le clone CoursIA) : c'est elle qui dit si un lot lourd peut tourner.
#:
#: Mesure du 28/12 : `check_memory_headroom.ps1 -NeedGB 16` rend ORANGE alors
#: que la charge de commit est a 67 % (sous le plafond de 90 %) -- la RAM
#: disponible ne laisse pas la place du lot. La cause : `vmmemWslCommitGB` a
#: 162,2 Go engages par les runners CI de la flotte, qui partagent l'hote avec
#: la carte. **Le facteur limitant de l'occupation GPU est la RAM de l'hote**,
#: pas la carte.
MEMORY_GATE_DEFAULT = r"D:\Maintenance\monitoring\memory\check_memory_headroom.ps1"

#: Grace au-dela de laquelle une liberation publiee tardivement est traitee
#: comme une **correction** : la fenetre se ferme a la fin annoncee
#: (`expected_end`), pas a l'horodatage de publication.
#:
#: Mesure (28/12, reference `ops/gpu-ledger`) : `myia-po-2023#gpu1` publie sa
#: liberation le 2026-12-03 pour un run annonce le 2026-10-21 de 16:41 a 20:00
#: ("run termine depuis, aucun processus de cette lane sur le device"). Sans
#: cette regle, la fenetre vaut 43 jours et le device parait occupe a 55,7 % du
#: temps alors qu'il ne l'a ete que 3 h 19.
LATE_RELEASE_GRACE_H = 1.0


# --------------------------------------------------------------------------
# Dates
# --------------------------------------------------------------------------

def parse_ts(value: str | None) -> datetime | None:
    """Un ISO-8601 UTC (``Z`` ou offset) -> datetime aware. ``None`` si illisible."""
    if not value:
        return None
    text = str(value).strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        moment = datetime.fromisoformat(text)
    except ValueError:
        return None
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment.astimezone(timezone.utc)


def iso(moment: datetime) -> str:
    return moment.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def human_hours(hours: float) -> str:
    return f"{hours:.1f} h"


# --------------------------------------------------------------------------
# Journal : lecture de la reference
# --------------------------------------------------------------------------

@dataclass(frozen=True)
class Observation:
    """Une observation du registre, lue telle que publiee."""

    machine: str
    gpu_index: int
    state: str
    holder: str
    workload: str
    started_at: datetime | None
    expected_end: datetime | None
    observed_at: datetime | None
    issue: str
    observation_id: str
    evidence: str

    @property
    def device(self) -> str:
        return f"{self.machine}#gpu{self.gpu_index}"


def parse_observation(payload: dict[str, Any]) -> Observation | None:
    """Un envelope `[OBS] {json}` -> Observation. ``None`` si illisible."""
    entity = payload.get("entity") or {}
    fields = payload.get("fields") or {}
    machine = str(entity.get("machine") or "").strip()
    if not machine:
        return None
    try:
        gpu_index = int(entity.get("gpu_index"))
    except (TypeError, ValueError):
        return None
    return Observation(
        machine=machine,
        gpu_index=gpu_index,
        state=str(fields.get("state") or ""),
        holder=str(fields.get("holder") or ""),
        workload=str(fields.get("workload") or ""),
        started_at=parse_ts(fields.get("started_at")),
        expected_end=parse_ts(fields.get("expected_end")),
        observed_at=parse_ts(payload.get("observed_at")),
        issue=str(fields.get("issue") or ""),
        observation_id=str(payload.get("observation_id") or ""),
        evidence=str(payload.get("evidence") or ""),
    )


def parse_journal(text: str) -> list[Observation]:
    """Un journal JSONL publie -> observations. Une ligne illisible est ignoree,
    pas fatale : le registre est append-only, une ligne abimee ne doit pas
    rendre les 319 autres illisibles."""
    observations: list[Observation] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped.startswith("[OBS] "):
            continue
        try:
            payload = json.loads(stripped[6:])
        except json.JSONDecodeError:
            continue
        observation = parse_observation(payload)
        if observation is not None:
            observations.append(observation)
    return observations


def _git(repo: Path, args: Sequence[str]) -> tuple[int, str, str]:
    completed = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    return completed.returncode, completed.stdout, completed.stderr


def ensure_ref(repo: Path, remote: str = LEDGER_REMOTE, branch: str = LEDGER_BRANCH) -> str:
    """Assure la presence locale de la branche de reference ; rend le ref lu.

    Le ref lu est `refs/remotes/<remote>/<branch>` quand il existe, sinon
    `FETCH_HEAD` apres un fetch. Un fetch qui echoue n'est pas silencieux : il
    remonte, parce qu'un registre non lu se confond avec un registre vide.
    """
    tracking = f"refs/remotes/{remote}/{branch}"
    code, _, _ = _git(repo, ["rev-parse", "--verify", "--quiet", tracking])
    if code == 0:
        return tracking
    code, _, stderr = _git(repo, ["fetch", remote, f"refs/heads/{branch}:{tracking}"])
    if code != 0:
        code, _, stderr = _git(repo, ["fetch", remote, branch])
        if code != 0:
            raise RuntimeError(
                f"lecture du registre GPU impossible : fetch {remote}/{branch} "
                f"echoue ({stderr.strip()[:200]})"
            )
        return "FETCH_HEAD"
    return tracking


def read_reference(repo: Path, ref: str) -> dict[str, list[Observation]]:
    """Les journaux de la reference, par machine. ``{}`` si la branche ne porte
    aucun journal -- un registre vide est un etat mesurable, pas une erreur."""
    code, out, _ = _git(repo, ["ls-tree", "-r", "--name-only", ref])
    if code != 0:
        return {}
    journals: dict[str, list[Observation]] = {}
    for path in out.splitlines():
        path = path.strip()
        if not path.startswith(f"{LEDGER_PREFIX}/") or not path.endswith(".jsonl"):
            continue
        machine = Path(path).stem
        code, text, _ = _git(repo, ["show", f"{ref}:{path}"])
        if code != 0:
            continue
        journals[machine] = parse_journal(text)
    return journals


def read_journal_dir(directory: Path) -> dict[str, list[Observation]]:
    """Des journaux locaux (mode hors-ligne, tests) : `<machine>.jsonl`."""
    journals: dict[str, list[Observation]] = {}
    for path in sorted(directory.glob("*.jsonl")):
        journals[path.stem] = parse_journal(path.read_text(encoding="utf-8"))
    return journals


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
    role: str = ""
    source: str = ""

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


# --------------------------------------------------------------------------
# Plan de routage
# --------------------------------------------------------------------------

@dataclass
class Job:
    """Un job GPU en attente, declare."""

    job_id: str
    vram_gib: float = 0.0
    ram_gib: float = 0.0
    est_minutes: int = 0
    priority: int = 0
    issue: str = ""
    cmd: str = ""
    note: str = ""
    preferred_machine: str = ""
    actor: str = "myia-ai-01:CoursIA-2"
    tags: list[str] = field(default_factory=list)


@dataclass
class Assignment:
    """L'issue du plan pour un job."""

    job: Job
    device: str = ""
    verdict: str = "NO_DEVICE"
    reasons: list[str] = field(default_factory=list)
    reservation: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "job": self.job.job_id,
            "vram_gib": self.job.vram_gib,
            "est_minutes": self.job.est_minutes,
            "issue": self.job.issue,
            "device": self.device,
            "verdict": self.verdict,
            "reasons": self.reasons,
            "reservation": self.reservation,
        }


#: Motifs de refus, nommes : un plan qui refuse doit dire pourquoi.
VERDICT_ASSIGNED = "ASSIGNED"
VERDICT_NO_DEVICE = "NO_DEVICE"
VERDICT_HELD = "HELD"
VERDICT_STALE = "STALE"
VERDICT_EVIDENCE_STALE = "EVIDENCE_STALE"
VERDICT_TOO_SMALL = "TOO_SMALL"
VERDICT_MEMORY = "MEMORY_GATE"


def _device_admissibility(
    device: DeviceState,
    job: Job,
    max_evidence_age_h: float,
    local_admission: dict[str, Any] | None,
    memory_gate: dict[str, Any] | None = None,
) -> tuple[bool, str, list[str]]:
    """Les portes d'admission d'un device pour un job : (ok, motif, raisons)."""
    reasons: list[str] = []
    if device.state == "held":
        return False, VERDICT_HELD, [f"{device.device} est tenu par {device.holder or '?'}"]
    if device.state == "stale":
        return False, VERDICT_STALE, [f"{device.device} est en reservation perimee"]
    if device.state not in ("released", "unknown"):
        return False, VERDICT_STALE, [f"{device.device} : etat '{device.state}' non reconnu"]
    if device.evidence_age_h is None:
        return False, VERDICT_EVIDENCE_STALE, [f"{device.device} : aucune observation publiee"]
    if device.evidence_age_h > max_evidence_age_h:
        return False, VERDICT_EVIDENCE_STALE, [
            f"{device.device} : preuve d'etat perimee ({device.evidence_age_h:.1f} h "
            f"> {max_evidence_age_h:.0f} h)"
        ]
    reasons.append(
        f"preuve d'etat fraiche ({device.evidence_age_h:.1f} h), etat {device.state}"
    )
    if device.vram_gib is not None and device.vram_gib < job.vram_gib:
        return False, VERDICT_TOO_SMALL, [
            f"{device.device} : {device.vram_gib} Go < {job.vram_gib} Go demandes"
        ]
    if local_admission is not None and device.machine == local_admission.get("machine"):
        if local_admission.get("blocked"):
            return False, VERDICT_EVIDENCE_STALE, [
                f"{device.device} : admission locale refusee ({local_admission.get('reason')})"
            ]
        free_gib = local_admission.get("free_gib")
        if free_gib is not None and job.vram_gib and free_gib < job.vram_gib:
            return False, VERDICT_TOO_SMALL, [
                f"{device.device} : {free_gib:.1f} Go libres < {job.vram_gib} Go demandes"
            ]
        # La porte de RAM : elle ne bloque que les jobs qui declarent un besoin
        # de RAM, et elle est interrogee **avec ce besoin** (`-NeedGB`) : sans
        # lui, la porte ne verrait que l'etat courant de la machine, pas la
        # place qui resterait apres le lot. Un job sans besoin declare n'est
        # pas refuse sur un seuil invente -- le verdict est **rapporte**.
        memory = memory_gate or local_admission.get("memory")
        if memory:
            level = str(memory.get("level") or "UNKNOWN")
            if job.ram_gib and level != "VERT":
                return False, VERDICT_MEMORY, [
                    f"{device.device} : porte de RAM de l'hote {level} "
                    f"({memory.get('available_gb')} Go disponibles, "
                    f"vmmem WSL {memory.get('vmmem_wsl_commit_gb')} Go engages) "
                    f"pour un besoin declare de {job.ram_gib} Go"
                ]
            reasons.append(
                f"{device.device} : porte de RAM {level} "
                f"({memory.get('available_gb')} Go disponibles, "
                f"charge {memory.get('commit_pct')} %)"
            )
        reasons.append(
            f"{device.device} : admission locale mesuree "
            f"(charge hote {local_admission.get('commit_pct')} %, "
            f"{free_gib:.1f} Go libres)"
            if free_gib is not None else
            f"{device.device} : admission locale mesuree "
            f"(charge hote {local_admission.get('commit_pct')} %)"
        )
    return True, "", reasons


def measure_local_admission(
    gpu_index: int,
    repo: Path,
    memory_gate: dict[str, Any] | None = None,
) -> dict[str, Any] | None:
    """L'admission **locale**, mesuree par l'organe de mesure de la machine.

    Elle est reprise telle quelle (`scripts/ci/gpu_register.py`) : cet organe
    ne recalcule pas la charge de commit ni la VRAM, il les **lit** de
    l'instrument qui les mesure. Une mesure absente donne ``None`` -- et donc
    aucune porte supplementaire, pas une porte inventee.
    """
    organ = repo / "scripts" / "ci" / "gpu_register.py"
    if not organ.exists():
        return None
    completed = subprocess.run(
        [sys.executable, str(organ), "--gpu-index", str(gpu_index),
         "--disque", "D:/", "--json"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if completed.returncode != 0:
        return None
    try:
        payload = json.loads(completed.stdout)
    except json.JSONDecodeError:
        return None
    commit_pct = float(payload.get("pct") or 0.0)
    total_mib = float(payload.get("gpu_total_mib") or 0.0)
    used_mib = float(payload.get("gpu_used_mib") or 0.0)
    free_gib = (total_mib - used_mib) / 1024.0
    blocked = commit_pct >= COMMIT_CEILING_PCT
    reason = (
        f"charge de commit de l'hote {commit_pct:.1f} % >= plafond {COMMIT_CEILING_PCT:.0f} %"
        if blocked else ""
    )
    return {
        "machine": LOCAL_MACHINE,
        "gpu_index": gpu_index,
        "commit_pct": commit_pct,
        "free_gib": round(free_gib, 2),
        "disk_free_gib": payload.get("disk_free_gib"),
        "blocked": blocked,
        "reason": reason,
        "memory": memory_gate,
    }


def measure_memory_gate(
    path: str | Path = MEMORY_GATE_DEFAULT,
    need_gb: float = 0.0,
) -> dict[str, Any] | None:
    """Le verdict de la porte de **RAM** de l'hote.

    L'instrument est celui du workspace Maintenance
    (`monitoring/memory/check_memory_headroom.ps1`) : il lit un verdict ecrit
    toutes les 5 minutes, et rend `0` VERT, `1` ORANGE, `2` ROUGE, `3` non
    mesure. Cet organe ne le reimplemente pas -- il l'**invoque** et lit son
    JSON. Un instrument absent rend `None` : aucune porte, pas une porte
    inventee.
    """
    script = Path(path)
    if not script.exists():
        return None
    command = [
        "powershell", "-NoProfile", "-ExecutionPolicy", "Bypass",
        "-File", str(script), "-Json",
    ]
    if need_gb:
        command += ["-NeedGB", str(need_gb)]
    completed = subprocess.run(
        command, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    stdout = (completed.stdout or "").strip()
    start = stdout.find("{")
    if start < 0:
        return None
    try:
        payload = json.loads(stdout[start:])
    except json.JSONDecodeError:
        return None
    return {
        "level": str(payload.get("level") or "UNKNOWN"),
        "available_gb": payload.get("availableGB"),
        "commit_pct": payload.get("commitPct"),
        "vmmem_wsl_commit_gb": payload.get("vmmemWslCommitGB"),
        "age_minutes": payload.get("ageMinutes"),
        "heavy_allowed": bool(payload.get("heavyJobsAllowed")),
        "reason": str(payload.get("reason") or ""),
        "exit_code": completed.returncode,
    }


def plan_jobs(
    jobs: Sequence[Job],
    devices: Sequence[DeviceState],
    *,
    max_evidence_age_h: float = DEFAULT_MAX_EVIDENCE_AGE_H,
    local_admission: dict[str, Any] | None = None,
    memory_gates: dict[str, dict[str, Any]] | None = None,
) -> list[Assignment]:
    """Associe chaque job a un device admissible.

    Politique de choix, dans cet ordre :
    1. la preference explicite du job (`preferred_machine`), si elle est
       admissible ;
    2. sinon le device admissible dont le **taux d'occupation recent est le
       plus bas** : on decharge la carte deja la plus chargee ;
    3. a taux egal, celui qui a le plus de marge VRAM.

    Un job qui ne trouve **aucun** device admissible sort en `NO_DEVICE` avec
    le motif de chaque device ecarte : un refus sans raison n'est pas un plan.
    """
    assignments: list[Assignment] = []
    ordered = sorted(jobs, key=lambda j: (-j.priority, -j.vram_gib, j.job_id))
    for job in ordered:
        refusals: list[str] = []
        admissible: list[tuple[DeviceState, list[str]]] = []
        for device in devices:
            if job.preferred_machine and device.machine != job.preferred_machine:
                refusals.append(
                    f"{device.device} : ecarte par la preference de machine "
                    f"({job.preferred_machine})"
                )
                continue
            ok, verdict, reasons = _device_admissibility(
                device, job, max_evidence_age_h, local_admission,
                (memory_gates or {}).get(job.job_id),
            )
            if ok:
                admissible.append((device, reasons))
            else:
                refusals.extend(reasons)
        if not admissible:
            assignments.append(Assignment(
                job=job, verdict=VERDICT_NO_DEVICE,
                reasons=refusals or ["aucun device connu du registre"],
            ))
            continue
        chosen, chosen_reasons = sorted(
            admissible,
            key=lambda item: (item[0].occupancy_pct, -(item[0].vram_gib or 0.0), item[0].device),
        )[0]
        reasons = list(chosen_reasons) + [
            f"{chosen.device} : taux d'occupation {chosen.occupancy_pct:.1f} % sur la fenetre",
        ]
        if chosen.vram_gib is not None:
            reasons.append(f"{chosen.device} : {chosen.vram_gib} Go de VRAM")
        # Les devices ecarte restent traces : un plan qui ne dit pas ce qu'il a
        # refuse laisse croire que le choix etait le seul possible.
        reasons.extend(f"ecarte : {refusal}" for refusal in refusals)
        assignments.append(Assignment(
            job=job, device=chosen.device, verdict=VERDICT_ASSIGNED, reasons=reasons,
            reservation=reservation_command(chosen, job),
        ))
    return assignments


def reservation_command(device: DeviceState, job: Job) -> str:
    """La commande de reservation a executer **avant** le premier appel CUDA.

    Elle passe par l'organe du registre : c'est lui qui calcule l'identifiant
    d'observation (un id ecrit a la main est rejete au fold).
    """
    fields = {
        "state": "held",
        "holder": job.actor,
        "workload": job.job_id,
        "started_at": iso(datetime.now(timezone.utc)),
    }
    if job.issue:
        fields["issue"] = job.issue
    payload = json.dumps(fields, ensure_ascii=False)
    return (
        "python scripts/coordination/ledger/debt_ledger.py append --ledger gpu-reservation "
        f"--entity {device.device} --fields-json '{payload}' "
        f"--actor \"{job.actor}\" --confidence high --evidence \"<mesure d'admission>\" "
        "--json"
    )


# --------------------------------------------------------------------------
# Rendu
# --------------------------------------------------------------------------

def render_occupancy(
    states: Sequence[DeviceState],
    windows: Sequence[Window],
    since: datetime,
    until: datetime,
    daily: dict[str, float] | None = None,
) -> str:
    """Le bloc publie sur le dashboard : occupation, fraicheur, reserves ouvertes."""
    span_h = (until - since).total_seconds() / 3600.0
    lines = [
        f"**Occupation GPU mesuree** — fenetre {iso(since)} -> {iso(until)} "
        f"({span_h:.0f} h)",
        "",
        "| device | etat | preuve | occupe | taux | fenetres | ouvertes |",
        "|---|---|---|---|---|---|---|",
    ]
    for state in states:
        age = "inconnue" if state.evidence_age_h is None else f"{state.evidence_age_h:.1f} h"
        lines.append(
            f"| `{state.device}` | {state.state} | {age} | "
            f"{human_hours(state.busy_seconds / 3600.0)} | {state.occupancy_pct:.1f} % | "
            f"{state.windows} | {state.open_windows} |"
        )
    open_windows = [w for w in windows if w.end is None]
    if open_windows:
        lines += ["", "**Reservations ouvertes (a poursuivre)** :"]
        for window in open_windows:
            lines.append(
                f"- `{window.device}` depuis {iso(window.start)} — {window.workload or 'sans libelle'}"
            )
    late = [w for w in windows if w.closed_by == "released-late"]
    if late:
        lines += ["", "**Liberations publiees tardivement** (fenetre close a la fin annoncee) :"]
        for window in late:
            lines.append(
                f"- `{window.device}` : {iso(window.start)} -> {iso(window.end)} "
                f"— {window.workload or 'sans libelle'}"
            )
    if daily:
        lines += ["", "**Par jour (heures occupees)** :"]
        for day, seconds in sorted(daily.items()):
            lines.append(f"- {day} : {seconds / 3600.0:.2f} h")
    return "\n".join(lines)


def render_plan(assignments: Sequence[Assignment]) -> str:
    """Le plan de dispatch, lisible en un coup d'oeil."""
    lines = ["| job | VRAM | device | verdict | motifs |", "|---|---|---|---|---|"]
    for assignment in assignments:
        motifs = " ; ".join(assignment.reasons) if assignment.reasons else "-"
        lines.append(
            f"| `{assignment.job.job_id}` | {assignment.job.vram_gib} Go | "
            f"{assignment.device or '-'} | **{assignment.verdict}** | {motifs} |"
        )
    return "\n".join(lines)


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------

def _load_jobs(path: Path) -> list[Job]:
    payload = json.loads(path.read_text(encoding="utf-8"))
    entries = payload.get("jobs") if isinstance(payload, dict) else payload
    jobs: list[Job] = []
    for entry in entries or []:
        jobs.append(Job(
            job_id=str(entry.get("id") or entry.get("job") or ""),
            vram_gib=float(entry.get("vram_gib") or 0.0),
            ram_gib=float(entry.get("ram_gib") or 0.0),
            est_minutes=int(entry.get("est_minutes") or 0),
            priority=int(entry.get("priority") or 0),
            issue=str(entry.get("issue") or ""),
            cmd=str(entry.get("cmd") or ""),
            note=str(entry.get("note") or ""),
            preferred_machine=str(entry.get("preferred_machine") or ""),
            actor=str(entry.get("actor") or "myia-ai-01:CoursIA-2"),
            tags=[str(t) for t in (entry.get("tags") or [])],
        ))
    return jobs


def _load_journals(args: argparse.Namespace) -> tuple[dict[str, list[Observation]], str]:
    if args.journal_dir:
        return read_journal_dir(Path(args.journal_dir)), str(args.journal_dir)
    repo = Path(args.repo) if args.repo else REPO_ROOT
    ref = args.ref or ensure_ref(repo, args.remote, args.branch)
    return read_reference(repo, ref), ref


def _apply_fleet(states: Sequence[DeviceState], roster: dict[str, dict[str, Any]]) -> None:
    for state in states:
        entry = roster.get(state.device)
        if not entry:
            continue
        state.vram_gib = float(entry.get("vram_gib") or 0.0) or None
        state.role = str(entry.get("role") or "")
        state.source = str(entry.get("source") or "")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Occupation GPU dans la duree et plan de routage (reference ops/gpu-ledger)."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("--repo", help="racine du depot de travail (defaut : le depot de ce script)")
    common.add_argument("--remote", default=LEDGER_REMOTE)
    common.add_argument("--branch", default=LEDGER_BRANCH)
    common.add_argument("--ref", help="ref lu directement (evite un fetch)")
    common.add_argument("--journal-dir", help="dossier de journaux .jsonl locaux (mode hors-ligne)")
    common.add_argument("--fleet", default=str(FLEET_FILE))
    common.add_argument("--since", help="debut de la fenetre (ISO UTC)")
    common.add_argument("--until", help="fin de la fenetre (ISO UTC, defaut : maintenant)")
    common.add_argument("--json", action="store_true")
    common.add_argument("--no-daily", action="store_true",
                        help="omet la serie journaliere (fenetres longues : 57 lignes)")

    occupancy = sub.add_parser("occupancy", parents=[common], help="taux d'occupation par device et par jour")
    plan = sub.add_parser("plan", parents=[common], help="associe les jobs declares aux devices admissibles")
    plan.add_argument("--jobs", required=True, help="fichier JSON des jobs en attente")
    plan.add_argument("--max-evidence-age-hours", type=float, default=DEFAULT_MAX_EVIDENCE_AGE_H)
    plan.add_argument("--local-admission", action="store_true",
                      help="mesure l'admission de la machine locale (gpu_register.py) et "
                           "l'applique comme porte sur le device local")
    plan.add_argument("--local-gpu", type=int, default=2, help="index du GPU local")
    plan.add_argument("--memory-gate", default=MEMORY_GATE_DEFAULT,
                      help="porte de RAM de l'hote (workspace Maintenance)")
    plan.add_argument("--no-memory-gate", action="store_true",
                      help="n'invoque pas la porte de RAM (elle est alors absente, "
                           "pas verte)")

    args = parser.parse_args(argv)

    until = parse_ts(args.until) or datetime.now(timezone.utc)
    if args.since:
        since = parse_ts(args.since)
        if since is None:
            print(f"ERROR: --since illisible : {args.since}", file=sys.stderr)
            return 2
    else:
        since = until - timedelta(days=30)
    if since >= until:
        print("ERROR: la fenetre est vide (since >= until)", file=sys.stderr)
        return 2

    try:
        journals, ref = _load_journals(args)
    except RuntimeError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    observations = [o for items in journals.values() for o in items]
    windows = build_windows(observations)
    states = device_states(observations, windows, since, until)
    _apply_fleet(states, load_fleet(Path(args.fleet)))

    if args.command == "occupancy":
        daily = daily_series(windows, since, until)
        if args.no_daily:
            daily = {}
        if args.json:
            payload = {
                "ref": ref,
                "since": iso(since),
                "until": iso(until),
                "devices": [
                    {
                        "device": s.device, "state": s.state, "holder": s.holder,
                        "evidence_age_h": s.evidence_age_h, "busy_h": round(s.busy_seconds / 3600.0, 3),
                        "occupancy_pct": s.occupancy_pct, "windows": s.windows,
                        "open_windows": s.open_windows, "vram_gib": s.vram_gib,
                        "role": s.role, "source": s.source,
                    }
                    for s in states
                ],
                "daily_h": {day: round(seconds / 3600.0, 3) for day, seconds in sorted(daily.items())},
                "open_windows": [
                    {"device": w.device, "since": iso(w.start), "workload": w.workload}
                    for w in windows if w.end is None
                ],
            }
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        else:
            print(render_occupancy(states, windows, since, until, daily))
        return 0

    if args.command == "plan":
        jobs = _load_jobs(Path(args.jobs))
        local_admission = None
        memory_gates: dict[str, dict[str, Any]] = {}
        if args.local_admission:
            repo = Path(args.repo) if args.repo else REPO_ROOT
            memory_gate = None
            if not args.no_memory_gate:
                memory_gate = measure_memory_gate(args.memory_gate)
                # La porte est interrogee **par lot** : c'est le besoin declare
                # qui la fait basculer (un lot de 16 Go laisse 17 Go, sous le
                # plancher de 24,9 Go, alors que l'etat courant est VERT).
                for job in jobs:
                    if job.ram_gib:
                        verdict = measure_memory_gate(args.memory_gate, job.ram_gib)
                        if verdict is not None:
                            memory_gates[job.job_id] = verdict
            local_admission = measure_local_admission(args.local_gpu, repo, memory_gate)
        assignments = plan_jobs(
            jobs, states,
            max_evidence_age_h=args.max_evidence_age_hours,
            local_admission=local_admission,
            memory_gates=memory_gates,
        )
        if args.json:
            print(json.dumps(
                {"since": iso(since), "until": iso(until), "assignments": [a.to_dict() for a in assignments]},
                ensure_ascii=False, indent=2,
            ))
        else:
            print(render_plan(assignments))
        return 0 if any(a.verdict == VERDICT_ASSIGNED for a in assignments) else 1

    return 2


if __name__ == "__main__":
    sys.exit(main())
