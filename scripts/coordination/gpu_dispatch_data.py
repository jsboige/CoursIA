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
    #: VRAM **libre mesuree** sur le device au moment de l'observation (Go).
    #: Publiee par la machine qui porte la carte ; absente = marge non mesuree.
    vram_free_gib: float | None = None
    #: Niveau de la porte de RAM de l'hote au moment de l'observation
    #: ("VERT" / "ORANGE" / "ROUGE"), calcule par la porte de CE hote.
    ram_level: str = ""

    @property
    def device(self) -> str:
        return f"{self.machine}#gpu{self.gpu_index}"


def _opt_float(value: Any) -> float | None:
    """Un nombre opcional, lu sans faire echouer la lecture de l'observation.

    Une observation publiee par une machine tierce peut porter un champ
    absent, vide ou mal forme : elle reste lisible, le champ devient `None`.
    """
    if value is None or isinstance(value, bool):
        return None
    try:
        return float(value)
    except (TypeError, ValueError):
        return None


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
        vram_free_gib=_opt_float(fields.get("vram_free_gib")),
        ram_level=str(fields.get("ram_level") or "").strip().upper(),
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
        ["git", "-C", str(repo), "-c", "core.quotePath=false", *args],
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
