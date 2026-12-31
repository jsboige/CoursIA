from __future__ import annotations

import json
import subprocess
import sys
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Sequence

try:
    from .gpu_dispatch_data import COMMIT_CEILING_PCT, DEFAULT_MAX_EVIDENCE_AGE_H, LOCAL_MACHINE, MEMORY_GATE_DEFAULT, human_hours, iso
    from .gpu_dispatch_occupancy import DeviceState, Window
except ImportError:
    from gpu_dispatch_data import COMMIT_CEILING_PCT, DEFAULT_MAX_EVIDENCE_AGE_H, LOCAL_MACHINE, MEMORY_GATE_DEFAULT, human_hours, iso
    from gpu_dispatch_occupancy import DeviceState, Window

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
    blocked: str = ""


@dataclass
class Assignment:
    """L'issue du plan pour un job."""

    job: Job
    device: str = ""
    verdict: str = "NO_DEVICE"
    reasons: list[str] = field(default_factory=list)
    reservation: str = ""
    launch: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "job": self.job.job_id,
            "vram_gib": self.job.vram_gib,
            "est_minutes": self.job.est_minutes,
            "issue": self.job.issue,
            "blocked": self.job.blocked,
            "device": self.device,
            "verdict": self.verdict,
            "reasons": self.reasons,
            "reservation": self.reservation,
            "launch": self.launch,
        }


#: Motifs de refus, nommes : un plan qui refuse doit dire pourquoi.
VERDICT_ASSIGNED = "ASSIGNED"
VERDICT_NO_DEVICE = "NO_DEVICE"
VERDICT_HELD = "HELD"
VERDICT_STALE = "STALE"
VERDICT_EVIDENCE_STALE = "EVIDENCE_STALE"
VERDICT_TOO_SMALL = "TOO_SMALL"
VERDICT_MEMORY = "MEMORY_GATE"
VERDICT_BLOCKED = "BLOCKED"


def _effective_margin(device: DeviceState) -> float:
    """La marge reellement disponible sur un device (Go).

    La marge **mesuree** prime sur la capacite : une carte de 24 Go dont il
    reste 1 Go libres n'accueille pas mieux un job qu'une carte de 8 Go
    libre. Quand la marge n'est pas mesuree, la capacite est la seule chose
    que l'on sache -- et le plan le dit dans ses motifs.
    """
    if device.vram_free_gib is not None:
        return device.vram_free_gib
    return device.vram_gib or 0.0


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
    # La **marge** mesuree prime sur la capacite : une carte de 24 Go dont il
    # reste 8 Go libres n'accueille pas un job de 8 Go si la porte de RAM de
    # l'hote n'est pas verte. La marge et le niveau de RAM sont publies par
    # la machine qui porte la carte -- une reservation qui dit "released"
    # prouve qu'aucune lane ne tient la carte, pas qu'elle est libre.
    # Sur la machine locale, la mesure vive (gpu_register + porte de RAM)
    # reste la reference : elle est plus recente que l'observation publiee.
    is_local = local_admission is not None and device.machine == local_admission.get("machine")
    if not is_local:
        if device.vram_free_gib is not None:
            if job.vram_gib and device.vram_free_gib < job.vram_gib:
                return False, VERDICT_TOO_SMALL, [
                    f"{device.device} : marge libre mesuree {device.vram_free_gib:.2f} Go "
                    f"< {job.vram_gib} Go demandes"
                ]
            reasons.append(
                f"marge libre mesuree {device.vram_free_gib:.2f} Go "
                f"(capacite {device.vram_gib} Go)"
                if device.vram_gib is not None else
                f"marge libre mesuree {device.vram_free_gib:.2f} Go"
            )
        else:
            reasons.append(
                "marge libre NON mesuree (observation sans vram_free_gib) : "
                "le plan ne juge que la capacite"
            )
        if device.ram_level and job.ram_gib and device.ram_level != "VERT":
            return False, VERDICT_MEMORY, [
                f"{device.device} : porte de RAM de l'hote {device.ram_level} "
                f"pour un besoin declare de {job.ram_gib} Go"
            ]
        if device.ram_level:
            reasons.append(f"porte de RAM de l'hote {device.ram_level}")
    if is_local:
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
        if job.blocked:
            assignments.append(Assignment(
                job=job,
                verdict=VERDICT_BLOCKED,
                reasons=[f"condition bloquante : {job.blocked}"],
            ))
            continue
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
            key=lambda item: (
                item[0].occupancy_pct,
                -_effective_margin(item[0]),
                item[0].device,
            ),
        )[0]
        reasons = list(chosen_reasons) + [
            f"{chosen.device} : taux d'occupation {chosen.occupancy_pct:.1f} % sur la fenetre",
        ]
        if chosen.vram_gib is not None:
            reasons.append(f"{chosen.device} : {chosen.vram_gib} Go de VRAM")
        if chosen.lane and chosen.lane != job.actor:
            # Un device distant se reserve par la lane qui porte la machine :
            # la commande lui est destinee, elle n'est pas copiee-collee par le
            # demandeur. Le motif le dit, pour que le plan ne laisse croire
            # que le demandeur execute lui-meme.
            reasons.append(
                f"{chosen.device} : reservation a publier par {chosen.lane} "
                f"(sur {chosen.machine}), demandeur {job.actor}"
            )
        # Les devices ecarte restent traces : un plan qui ne dit pas ce qu'il a
        # refuse laisse croire que le choix etait le seul possible.
        reasons.extend(f"ecarte : {refusal}" for refusal in refusals)
        assignments.append(Assignment(
            job=job, device=chosen.device, verdict=VERDICT_ASSIGNED, reasons=reasons,
            reservation=reservation_command(chosen, job),
            launch=launch_command(chosen, job),
        ))
    return assignments


def reservation_command(device: DeviceState, job: Job) -> str:
    """La commande de reservation a executer **avant** le premier appel CUDA.

    Elle passe par l'organe du registre : c'est lui qui calcule l'identifiant
    d'observation (un id ecrit a la main est rejete au fold).

    **Qui publie la reservation.** Le registre est un etat **par machine** : la
    reservation d'un device distant est publiee par la lane de la machine qui
    porte ce device, pas par celle qui demande le job. Une reservation publiee
    par une lane qui ne peut pas mesurer la carte attribue l'evidence a
    quelqu'un qui ne l'a pas vue -- exactement l'angle mort que la porte de
    fraicheur est lavee pour corriger. La commande nomme donc la lane
    proprietaire du device (`--actor`, `holder`), et le **demandeur** dans le
    `workload`.

    **Quand le device est distant**, l'heure de depart est un gabarit et non
    une valeur : la commande est produite sur la machine du demandeur et
    executee plus tard, sur l'autre. Un `started_at` fige a l'heure du plan
    ouvrirait la fenetre d'occupation avant le debut reel du job -- une
    occupation comptee qui n'a pas eu lieu. Le gabarit est refuse par le
    registre s'il n'est pas remplace (echec ferme).
    """
    owner = device.lane or job.actor
    remote = owner != job.actor
    started_at = "<UTC_DEPART: heure de depart reelle du job>" if remote \
        else iso(datetime.now(timezone.utc))
    workload = job.job_id if not remote else f"{job.job_id} (demande {job.actor})"
    fields = {
        "state": "held",
        "holder": owner,
        "workload": workload,
        "started_at": started_at,
    }
    if job.issue:
        fields["issue"] = job.issue
    payload = json.dumps(fields, ensure_ascii=False)
    evidence = (f"<mesure d'admission sur {device.machine}>" if remote
                else "<mesure d'admission>")
    return (
        "python scripts/coordination/ledger/debt_ledger.py append --ledger gpu-reservation "
        f"--entity {device.device} --fields-json '{payload}' "
        f"--actor \"{owner}\" --confidence high --evidence \"{evidence}\" "
        "--json"
    )


def launch_command(device: DeviceState, job: Job) -> str:
    """La commande de lancement, avec le device **epingle sur la commande**.

    `CUDA_VISIBLE_DEVICES` n'est pas un detail d'environnement : c'est la
    commande qui designe la carte. Un job lance sans epinglage risque de
    prendre la carte du vLLM (GPU 0/1) au lieu de celle qui lui est
    reservee. Le numero de device vient du device choisi par le plan, jamais
    d'un choix de l'executable.

    Une commande vide = un job qui ne declare pas de commande : le plan ne
    l'invente pas.
    """
    if not job.cmd:
        return ""
    return (
        f"CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES={device.gpu_index} "
        f"{job.cmd}"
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
        f"**Occupation GPU** — fenetre {iso(since)} -> {iso(until)} "
        f"({span_h:.0f} h)",
        "",
        "> Ce que le registre enregistre, ce sont des **reservations** : une fenetre "
        "compte jusqu'a sa liberation publiee, et jusqu'a la fin de la fenetre "
        "demandee si elle reste ouverte. Le taux ci-dessous est donc un **taux de "
        "reservation** (« la part du temps ou la carte etait reservee »), pas une "
        "mesure de calcul sur la carte.",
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
        lines += ["", "**Par jour (heures reserves)** :"]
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
    commands = [a for a in assignments if a.verdict == VERDICT_ASSIGNED and a.reservation]
    if commands:
        lines += ["", "## Commandes (par job routé)", ""]
        for assignment in commands:
            lines += [
                f"### `{assignment.job.job_id}` → {assignment.device}",
                "",
                "Réservation (avant le premier appel CUDA) :",
                "",
                "```bash",
                assignment.reservation,
                "```",
                "",
            ]
            if assignment.launch:
                lines += ["Lancement (device épinglé sur la commande) :", "",
                          "```bash", assignment.launch, "```", ""]
    return "\n".join(lines)
