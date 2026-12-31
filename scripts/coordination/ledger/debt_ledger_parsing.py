#!/usr/bin/env python3
"""La couche de LECTURE du registre de dette, en fonctions PURES.

`scripts/coordination/ledger/debt_ledger.py` garde ce qui parle au monde -- le
disque, le depot git, l'horloge, le journal. Ce module garde ce qui se
LIT : la FORME d'une enveloppe, la VALIDATION d'une observation, et la
LECTURE d'un export de journal.

Chaque fonction ici est une fonction de ses arguments : ni reseau, ni
disque, ni horloge implicite, sans `sys.exit` et sans ecriture. Un test
les appelle sur des donnees enregistrees, une par une ; un autre test
verifie, sur l'ARBRE SYNTAXTIQUE du module, qu'il ne parle a personne.

CE QUE LA LECTURE DECIDE NE CHANGE PAS : une enveloppe inconnue est
refusee, un horodatage sans suffixe UTC est refuse, un horodatage qui
porte un autre fuseau est refuse, une entite hors du roster de la flotte
est refusee, un identifiant dont l'empreinte ne correspond pas au
contenu est refuse, une prose de tableau de bord est IGNOREE et comptee,
et un export qui ne declare pas sa fenetre est traite comme une queue
(fail-CLOSED). Ce module ne pose aucune politique nouvelle : il nomme
les regles que la lecture prenait deja, pour qu'elles soient testables
une par une.

L'organe propose, il ne fait pas autorite : ce module ne LIT aucun etat
externe et n'ecrit rien ; `debt_ledger.parse_observation` et
`debt_ledger.parse_journal_export` restent les seuls points d'entree, et
les seuls a parler du monde.

LE CANONICALISEUR DE MACHINE
=============================

`canonical_machine` (le nom canonique d'une machine, #21580) est applique
a la LECTURE d'une entite GPU. L'organe l'injecte dans `parse_observation`
et `parse_journal_export` : c'est une COUTURE historique
(`debt_ledger.canonical_machine` est remplace par les tests pour
reproduire l'empreinte d'avant la canonicalisation). Le module garde sa
propre implementation, utilisee quand aucun canonicaliseur n'est injecte.
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, field as dataclass_field
from datetime import datetime, timezone
from typing import Any, Callable, Iterable


# ---------------------------------------------------------------------------
# 1. LE VOCABULAIRE DE LA LECTURE -- ce que l'on sait lire
# ---------------------------------------------------------------------------

OBSERVATION_SCHEMA = "debt-ledger-observation/v1"
EXPORT_SCHEMA = "debt-ledger-journal-export/v1"


ISSUE_DEBT = "issue-debt"
GPU_RESERVATION = "gpu-reservation"


#: Tag prefix of a one-line observation envelope posted as dashboard content.
ENVELOPE_PREFIX = "[OBS]"

#: Encoding of that envelope. Declared by the producer (``append --json``) and
#: enforced by the reducer (``UNSUPPORTED_EXPORT_FORMAT``) so a future encoding
#: cannot be silently misread as this one.
ENVELOPE_FORMAT = "json"


CONFIDENCE_LEVELS: tuple[str, ...] = ("low", "medium", "high")

STATE_CLASSES: tuple[str, ...] = (
    "open-actionable",
    "open-blocked",
    "open-stale",
    "deferred",
    "closed",
    "unknown",
)
CLOSEABILITY_VALUES: tuple[str, ...] = (
    "closeable-now",
    "closeable-after-followup",
    "not-closeable",
    "unknown",
)
DEPENDENCY_KINDS: tuple[str, ...] = ("issue", "pr", "external")
FOLLOWUP_KINDS: tuple[str, ...] = ("issue", "waiver", "none")


#: Entity fields per ledger. ``repo`` is always the first component of the key.
ENTITY_FIELDS: dict[str, tuple[str, ...]] = {
    ISSUE_DEBT: ("repo", "issue"),
    GPU_RESERVATION: ("machine", "gpu_index"),
}

_REPO_RE = re.compile(r"^[\w.-]+/[\w.-]+$")
_MACHINE_RE = re.compile(r"^[A-Za-z0-9._-]+$")
_ACTOR_RE = re.compile(r"^[A-Za-z0-9._-]+(:[A-Za-z0-9._-]+)?$")
_ISSUE_REF_RE = re.compile(r"^[\w.-]+/[\w.-]+#\d+$")


#: Roster des machines de la flotte (#21580). La liste est FIGEE ici : un organe
#: appele en CI ne peut pas deriver une liste de fichiers au runtime. Une machine
#: hors de ce roster est REFUSEE, jamais acceptee telle quelle -- c'est la seule
#: garantie qu'une faute de frappe ne cree pas une ligne fantome dans le registre.
#:
#: Contenu = la flotte MyIA entiere (9 machines), et non seulement les sept
#: machines que portent les deux listes internes (``gh_identity.HOST_ACCOUNTS`` et
#: ``secrets/agent_keyring.FLEET_MACHINES``, qui n'ont pas encore ``po-2028`` ni
#: ``web2``) : le ledger doit pouvoir accepter une observation de *n'importe*
#: machine reelle de la flotte, y compris une lane qui travaille hors CoursIA.
#: Les listes internes rattraperont ce decalage ; le gesture ici est de ne pas
#: refuser une machine qui existe.
FLEET_MACHINES: frozenset[str] = frozenset(
    {
        "myia-ai-01",
        "myia-po-2023",
        "myia-po-2024",
        "myia-po-2025",
        "myia-po-2026",
        "myia-po-2027",
        "myia-po-2028",
        "myia-web1",
        "myia-web2",
    }
)

#: Alias acceptes -> nom canonique. Le nom court (prefixe ``myia-`` retire) est
#: derive MECANIQUEMENT du roster : c'est la seule forme d'alias verifiable, et
#: c'est celle que la regle de protocole demande ("le nom du roster"). Les
#: formes sans tiret sont ajoutees a la main.
MACHINE_ALIASES: dict[str, str] = {
    **{
        name[len("myia-") :]: name
        for name in FLEET_MACHINES
        if name.startswith("myia-")
    },
    "ai01": "myia-ai-01",
    "ai-1": "myia-ai-01",
    "web-1": "myia-web1",
    "web-2": "myia-web2",
}


#: Top-level keys allowed in an observation envelope. Anything else is a
#: rejection (``unknown_key``): a typo that silently creates a phantom field is
#: worse than a loud refusal, because a phantom field never merges with the real
#: one and two lanes then read two different truths.
OBSERVATION_KEYS: frozenset[str] = frozenset(
    {
        "schema",
        "observation_id",
        "ledger",
        "actor",
        "observed_at",
        "confidence",
        "evidence",
        "entity",
        "head_transition",
        "fields",
        "message_id",
        "note",
    }
)



# ---------------------------------------------------------------------------
# 2. LES REFUS -- ce que la lecture refuse de lire
# ---------------------------------------------------------------------------

class LedgerError(Exception):
    """Fatal, non-recoverable: nothing is written and the CLI exits 1."""

    def __init__(self, reason: str, detail: str = "") -> None:
        self.reason = reason
        self.detail = detail
        super().__init__(f"{reason}: {detail}" if detail else reason)


class ObservationError(Exception):
    """One observation refused; the rest of the ledger still reduces."""

    def __init__(self, reason: str, detail: str = "") -> None:
        self.reason = reason
        self.detail = detail
        super().__init__(f"{reason}: {detail}" if detail else reason)



# ---------------------------------------------------------------------------
# 3. LE MODELE -- la forme d'une ligne
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FieldSpec:
    """One field of one ledger's row.

    ``kind`` selects both the validator and the normalisation applied before the
    observation id is computed (so a re-append of the same raw file is
    byte-identical, see ``canonical_json``).
    """

    name: str
    kind: str
    values: tuple[str, ...] = ()
    description: str = ""


ISSUE_DEBT_FIELDS: tuple[FieldSpec, ...] = (
    FieldSpec(
        "state_class",
        "enum",
        values=STATE_CLASSES,
        description="What the issue is doing right now; 'closed' is terminal.",
    ),
    FieldSpec(
        "closeability",
        "enum",
        values=CLOSEABILITY_VALUES,
        description="Whether the issue can be closed as-is, after a follow-up, or not.",
    ),
    FieldSpec(
        "remaining_atomic_prs",
        "int",
        description="Remaining atomic PRs before the issue is genuinely done.",
    ),
    FieldSpec(
        "eat_hours",
        "hours",
        description="Estimated atomic-task hours still owed (EAT).",
    ),
    FieldSpec(
        "dependencies",
        "dependencies",
        description="Issues/PRs/external items this issue waits on.",
    ),
    FieldSpec(
        "followup",
        "followup",
        description="Named follow-up issue carrying real residuals, or a waiver.",
    ),
)


GPU_RESERVATION_STATES: tuple[str, ...] = ("held", "released", "stale")

#: Verdicts de la porte de RAM de l'hote, tels que les rend le workspace
#: Maintenance (`monitoring/memory/check_memory_headroom.ps1`). ``NON_MESURE``
#: est le verdict de l'organe lui-meme quand il ne peut pas mesurer : il est
#: un niveau a part entière, pas une absence de champ.
GPU_RESERVATION_RAM_LEVELS: tuple[str, ...] = ("VERT", "ORANGE", "ROUGE", "NON_MESURE")

GPU_RESERVATION_FIELDS: tuple[FieldSpec, ...] = (
    FieldSpec(
        "state",
        "enum",
        values=GPU_RESERVATION_STATES,
        description="'held' while the workload runs, 'released' when it ends; released is terminal.",
    ),
    FieldSpec(
        "holder",
        "lane",
        description="The lane holding the device ('machine:workspace').",
    ),
    FieldSpec(
        "workload",
        "text",
        description="What is running on the device, in one line.",
    ),
    FieldSpec(
        "started_at",
        "utc-timestamp",
        description="When the hold began (UTC ISO-8601, normalised).",
    ),
    FieldSpec(
        "expected_end",
        "utc-timestamp",
        description="When the hold is expected to end; the basis for a stale-hold sweep.",
    ),
    FieldSpec(
        "issue",
        "issue-ref",
        description="The execution issue this hold serves ('owner/repo#N'), when one exists.",
    ),
    FieldSpec(
        "vram_free_gib",
        "decimal",
        description=(
            "Free VRAM measured on the device (GiB), published by the machine that "
            "carries the card. Absent = not measured : a released reservation does "
            "not prove the card is free."
        ),
    ),
    FieldSpec(
        "ram_level",
        "enum",
        values=GPU_RESERVATION_RAM_LEVELS,
        description=(
            "Verdict of the host RAM gate at publication time (VERT/ORANGE/ROUGE/"
            "NON_MESURE). Absent = not measured."
        ),
    ),
)

LEDGER_FIELD_SPECS: dict[str, dict[str, FieldSpec]] = {
    ISSUE_DEBT: {spec.name: spec for spec in ISSUE_DEBT_FIELDS},
    GPU_RESERVATION: {spec.name: spec for spec in GPU_RESERVATION_FIELDS},
}



# ---------------------------------------------------------------------------
# 4. L'HORLOGE LUE -- le registre ne garde qu'une seule horloge
# ---------------------------------------------------------------------------

_TS_RE = re.compile(
    r"^(?P<date>\d{4}-\d{2}-\d{2})[Tt ](?P<time>\d{2}:\d{2}:\d{2})"
    r"(?P<frac>\.\d+)?(?P<off>Z|z|[+-]\d{2}:?\d{2})$"
)
_NAIVE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}[Tt ]\d{2}:\d{2}:\d{2}(\.\d+)?$")


def parse_utc_timestamp(raw: Any, *, where: str = "observed_at") -> datetime:
    """Parse an explicit-UTC ISO-8601 stamp, or refuse it.

    A NAIVE stamp is refused (``naive_timestamp``) because local time read as UTC
    is indistinguishable from UTC and silently reorders the merge -- the trap
    that inverted the cross-lane claim order of #9764. A non-UTC OFFSET is
    refused too (``non_utc_timestamp``): the ledger stores one clock, UTC.
    """
    if not isinstance(raw, str) or not raw.strip():
        raise ObservationError("invalid_timestamp", f"{where} must be a non-empty string")
    text = raw.strip()
    match = _TS_RE.match(text)
    if match is None:
        if _NAIVE_RE.match(text):
            raise ObservationError(
                "naive_timestamp",
                f"{where}={text!r} has no UTC offset; write UTC with a 'Z' suffix",
            )
        raise ObservationError(
            "invalid_timestamp", f"{where}={text!r} is not ISO-8601 with an offset"
        )
    offset = match.group("off")
    if offset not in ("Z", "z", "+00:00", "+0000", "-00:00", "-0000"):
        raise ObservationError(
            "non_utc_timestamp",
            f"{where}={text!r} carries offset {offset!r}; the ledger clock is UTC",
        )
    fraction = match.group("frac") or ""
    microsecond = int((fraction[1:] + "000000")[:6]) if fraction else 0
    try:
        parsed = datetime.strptime(
            f"{match.group('date')}T{match.group('time')}", "%Y-%m-%dT%H:%M:%S"
        )
    except ValueError as exc:  # pragma: no cover - regex already constrains shape
        raise ObservationError("invalid_timestamp", f"{where}={text!r} ({exc})") from exc
    return parsed.replace(tzinfo=timezone.utc, microsecond=microsecond)


def format_utc(moment: datetime) -> str:
    """Render an aware datetime as UTC ISO-8601 with a ``Z`` suffix."""
    moment = moment.astimezone(timezone.utc)
    if moment.microsecond:
        return moment.strftime("%Y-%m-%dT%H:%M:%S.%fZ")
    return moment.strftime("%Y-%m-%dT%H:%M:%SZ")



# ---------------------------------------------------------------------------
# 5. LA FORME CANONIQUE -- l'empreinte et l'identifiant
# ---------------------------------------------------------------------------

def canonical_json(payload: Any) -> str:
    """Sorted, compact, ASCII-preserving JSON: the digest input, always."""
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def digest_of(payload: Any) -> str:
    return hashlib.sha256(canonical_json(payload).encode("utf-8")).hexdigest()


_OBSERVATION_DIGEST_ID_RE = re.compile(r"^obs-[0-9a-f]{16}$")


def observation_id_for(observation: dict[str, Any]) -> str:
    """Content-derived stable id -- the same observation always gets the same id.

    This is what makes an append-only journal replay-safe: a re-post is
    recognisable, and a duplicate is a no-op rather than a second contribution.
    ``observation_id`` and ``message_id`` are excluded from the digest (the
    first is the output, the second is transport metadata).
    """
    body = {
        key: value
        for key, value in observation.items()
        if key not in ("observation_id", "message_id")
    }
    return "obs-" + digest_of(body)[:16]


def envelope_line(observation: dict[str, Any]) -> str:
    """The exact one-line dashboard ``content`` for one observation."""
    return f"{ENVELOPE_PREFIX} {canonical_json(observation)}"


def parse_envelope(text: Any) -> dict[str, Any]:
    """Inverse of ``envelope_line``; tolerant of a missing ``[OBS]`` prefix."""
    if isinstance(text, dict):
        return text
    if not isinstance(text, str):
        raise ObservationError("unparsable_envelope", "content is neither a dict nor a string")
    stripped = text.strip()
    if stripped.startswith(ENVELOPE_PREFIX):
        stripped = stripped[len(ENVELOPE_PREFIX) :].strip()
    if not stripped:
        raise ObservationError("unparsable_envelope", "empty content")
    try:
        decoded = json.loads(stripped)
    except json.JSONDecodeError as exc:
        raise ObservationError("unparsable_envelope", f"content is not JSON ({exc})") from exc
    if not isinstance(decoded, dict):
        raise ObservationError("unparsable_envelope", "content JSON is not an object")
    return decoded


def looks_like_observation(content: Any) -> bool:
    """Is this message content an observation, or dashboard prose?

    The journal dashboard also carries the ai-01 status snapshot and human notes.
    Those are not malformed observations, and counting them as rejections would
    paint a healthy ledger red on every cycle it is read. A message DECLARING
    itself an observation (``[OBS]``) stays a rejection when it fails to parse:
    a producer that lies about its own format is a defect, not chatter.
    """
    if isinstance(content, dict):
        return True
    if not isinstance(content, str):
        return False
    text = content.strip()
    return text.startswith(ENVELOPE_PREFIX) or text.startswith("{")



# ---------------------------------------------------------------------------
# 6. LA VALIDATION -- normaliser, puis juger
# ---------------------------------------------------------------------------

def _collapse(text: str) -> str:
    return " ".join(text.split())


def _require_str(value: Any, where: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ObservationError("invalid_field_value", f"{where} must be a non-empty string")
    return _collapse(value)


def _validate_issue_entity(
    raw: dict[str, Any], canonicaliser: Callable[[Any], str] | None = None
) -> dict[str, Any]:
    # Le `canonicaliser` est recu pour que l'appel des validateurs soit
    # UNIFORME : seule l'entite GPU en a besoin (le nom de la machine).
    repo = raw["repo"]
    if not isinstance(repo, str) or not _REPO_RE.match(repo.strip()):
        raise ObservationError("entity_mismatch", f"repo={repo!r} is not 'owner/name'")
    entity: dict[str, Any] = {"repo": repo.strip()}
    number = raw["issue"]
    if isinstance(number, bool) or not isinstance(number, int) or number <= 0:
        raise ObservationError("entity_mismatch", f"issue={number!r} is not a positive int")
    entity["issue"] = number
    return entity


def canonical_machine(raw: Any) -> str:
    """The canonical machine name of the fleet, or an explicit refusal (#21580).

    The machine part of a reservation key was free text: two spellings of the
    same machine (``ai-01`` and ``myia-ai-01``) produced two rows that never
    locked against each other -- and the lock is the whole point of a GPU
    reservation. The refusal is explicit rather than lenient: a name outside
    the roster is a typo, not a new machine.
    """
    if not isinstance(raw, str):
        raise ObservationError("entity_mismatch", f"machine={raw!r} is not a machine name")
    name = raw.strip().lower()
    if name in FLEET_MACHINES:
        return name
    canonical = MACHINE_ALIASES.get(name)
    if canonical is not None:
        return canonical
    raise ObservationError(
        "entity_mismatch",
        f"machine={raw!r} is not a fleet machine "
        f"(known: {', '.join(sorted(FLEET_MACHINES))})",
    )


def _validate_gpu_entity(
    raw: dict[str, Any], canonicaliser: Callable[[Any], str] | None = None
) -> dict[str, Any]:
    machine = raw["machine"]
    if not isinstance(machine, str) or not _MACHINE_RE.match(machine.strip()):
        raise ObservationError("entity_mismatch", f"machine={machine!r} is not a machine name")
    # 0-based: a device index is not a number you count from one.
    index = raw["gpu_index"]
    if isinstance(index, bool) or not isinstance(index, int) or index < 0:
        raise ObservationError(
            "entity_mismatch", f"gpu_index={index!r} is not a non-negative int"
        )
    # Canonical machine name (#21580): the row identity must not depend on the
    # spelling, or two lanes reserve the same card without ever colliding.
    if canonicaliser is None:
        canonicaliser = canonical_machine
    return {"machine": canonicaliser(machine), "gpu_index": index}


#: One entity validator per ledger -- the entity IS the row identity, so a kind
#: without its own validator would validate every row against another kind's shape.
ENTITY_VALIDATORS: dict[str, Any] = {
    ISSUE_DEBT: _validate_issue_entity,
    GPU_RESERVATION: _validate_gpu_entity,
}

#: How the row key reads in the generated schema, per ledger.
ENTITY_KEY_FORMATS: dict[str, str] = {
    ISSUE_DEBT: "owner/repo#N",
    GPU_RESERVATION: "<machine>#gpu<n>",
}


def _validate_entity(
    raw: Any, ledger: str, canonicaliser: Callable[[Any], str] | None = None
) -> dict[str, Any]:
    if not isinstance(raw, dict):
        raise ObservationError("entity_mismatch", "entity must be an object")
    expected = set(ENTITY_FIELDS[ledger])
    unknown = sorted(set(raw) - expected)
    missing = sorted(expected - set(raw))
    if unknown:
        raise ObservationError("entity_mismatch", f"unknown entity key(s): {', '.join(unknown)}")
    if missing:
        raise ObservationError("entity_mismatch", f"missing entity key(s): {', '.join(missing)}")
    validator = ENTITY_VALIDATORS.get(ledger)
    if validator is None:  # pragma: no cover - every declared ledger has one
        raise LedgerError("UNKNOWN_ENTITY_KIND", ledger)
    if canonicaliser is None:
        canonicaliser = canonical_machine
    return validator(raw, canonicaliser)


_PULL_URL_RE = re.compile(r"/pull/([1-9][0-9]*)")


def _entity_is_pr(evidence: str, entity: dict[str, Any]) -> bool:
    """True si l'evidence cite une URL ``/pull/<N>`` pour le N de l'entite.

    Issues et PRs partagent l'espace de numerotation GitHub : un ``/pull/<N>``
    portant le numero de l'entite prouve que l'entite EST une PR. Le ledger
    ``issue-debt`` s'est fait coloniser par des etats de PR (#17956 point 6) --
    l'etat d'une PR vit dans son dossier exact-head, pas ici.
    """
    if "issue" not in entity:
        return False
    n = entity["issue"]
    return any(int(m) == n for m in _PULL_URL_RE.findall(evidence))


def entity_key(entity: dict[str, Any]) -> str:
    """The row identity: ``owner/repo#N``, or ``<machine>#gpu<n>``.

    A head is NOT part of the row key. The dispatch is on the entity's own shape,
    which ``_validate_entity`` has already reduced to exactly one kind's fields.
    """
    if "machine" in entity:
        return f"{entity['machine']}#gpu{entity['gpu_index']}"
    number = entity.get("issue", entity.get("pr"))
    return f"{entity['repo']}#{number}"


def _validate_dependencies(value: Any, entity: dict[str, Any]) -> list[dict[str, Any]]:
    if not isinstance(value, list):
        raise ObservationError("invalid_field_value", "dependencies must be a list")
    out: list[dict[str, Any]] = []
    for index, item in enumerate(value):
        where = f"dependencies[{index}]"
        if isinstance(item, int) and not isinstance(item, bool):
            if item <= 0:
                raise ObservationError("invalid_field_value", f"{where} must be a positive int")
            out.append({"kind": "issue", "repo": entity["repo"], "number": item, "note": None})
            continue
        if not isinstance(item, dict):
            raise ObservationError(
                "invalid_field_value", f"{where} must be an int or an object"
            )
        unknown = sorted(set(item) - {"kind", "repo", "number", "note"})
        if unknown:
            raise ObservationError(
                "invalid_field_value", f"{where} has unknown key(s): {', '.join(unknown)}"
            )
        kind = item.get("kind", "issue")
        if kind not in DEPENDENCY_KINDS:
            raise ObservationError(
                "invalid_field_value",
                f"{where}.kind={kind!r} not in {'/'.join(DEPENDENCY_KINDS)}",
            )
        repo = item.get("repo", entity["repo"])
        if not isinstance(repo, str) or not _REPO_RE.match(repo.strip()):
            raise ObservationError(
                "invalid_field_value", f"{where}.repo={repo!r} is not 'owner/name'"
            )
        number = item.get("number")
        if kind == "external":
            number = None
        elif isinstance(number, bool) or not isinstance(number, int) or number <= 0:
            raise ObservationError(
                "invalid_field_value", f"{where}.number={number!r} is not a positive int"
            )
        note = item.get("note")
        if note is not None:
            note = _require_str(note, f"{where}.note")
        out.append({"kind": kind, "repo": repo.strip(), "number": number, "note": note})
    return out


def _validate_followup(value: Any) -> dict[str, Any] | None:
    if value is None:
        return None
    if not isinstance(value, dict):
        raise ObservationError("invalid_field_value", "followup must be null or an object")
    unknown = sorted(set(value) - {"kind", "repo", "number", "reason"})
    if unknown:
        raise ObservationError(
            "invalid_field_value", f"followup has unknown key(s): {', '.join(unknown)}"
        )
    kind = value.get("kind", "none")
    if kind not in FOLLOWUP_KINDS:
        raise ObservationError(
            "invalid_field_value", f"followup.kind={kind!r} not in {'/'.join(FOLLOWUP_KINDS)}"
        )
    if kind == "issue":
        repo = value.get("repo")
        number = value.get("number")
        if not isinstance(repo, str) or not _REPO_RE.match(repo.strip()):
            raise ObservationError(
                "invalid_field_value", f"followup.repo={repo!r} is not 'owner/name'"
            )
        if isinstance(number, bool) or not isinstance(number, int) or number <= 0:
            raise ObservationError(
                "invalid_field_value", f"followup.number={number!r} is not a positive int"
            )
        return {"kind": "issue", "repo": repo.strip(), "number": number}
    if kind == "waiver":
        # A waiver with no stated reason is an unexplained drop: refuse it.
        return {"kind": "waiver", "reason": _require_str(value.get("reason"), "followup.reason")}
    return {"kind": "none"}


def normalize_field_value(spec: FieldSpec, value: Any, entity: dict[str, Any]) -> Any:
    """Validate and normalise one field value; raise ``ObservationError``."""
    if spec.kind == "enum":
        if not isinstance(value, str) or value not in spec.values:
            raise ObservationError(
                "invalid_field_value",
                f"{spec.name}={value!r} not in {'/'.join(spec.values)}",
            )
        return value
    if spec.kind == "bool":
        if not isinstance(value, bool):
            raise ObservationError("invalid_field_value", f"{spec.name}={value!r} is not a bool")
        return value
    if spec.kind == "int":
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            raise ObservationError(
                "invalid_field_value", f"{spec.name}={value!r} is not a non-negative int"
            )
        return value
    if spec.kind == "hours":
        if isinstance(value, bool) or not isinstance(value, (int, float)) or value < 0:
            raise ObservationError(
                "invalid_field_value", f"{spec.name}={value!r} is not a non-negative number"
            )
        return round(float(value), 3)
    if spec.kind == "decimal":
        # Nombre non signe, arrondi a trois decimales : la meme normalisation
        # que "hours", sans la semantique d'heures.
        if isinstance(value, bool) or not isinstance(value, (int, float)) or value < 0:
            raise ObservationError(
                "invalid_field_value", f"{spec.name}={value!r} is not a non-negative number"
            )
        return round(float(value), 3)
    if spec.kind == "text":
        return _require_str(value, spec.name)
    if spec.kind == "lane":
        if not isinstance(value, str) or not _ACTOR_RE.match(value.strip()):
            raise ObservationError(
                "invalid_field_value",
                f"{spec.name}={value!r} is not a lane ('machine:workspace')",
            )
        return value.strip()
    if spec.kind == "utc-timestamp":
        # Same clock rules as ``observed_at``: naive and non-UTC stamps are refused,
        # and the stored value is the normalised UTC rendering.
        return format_utc(parse_utc_timestamp(value, where=spec.name))
    if spec.kind == "issue-ref":
        if not isinstance(value, str) or not _ISSUE_REF_RE.match(value.strip()):
            raise ObservationError(
                "invalid_field_value", f"{spec.name}={value!r} is not 'owner/repo#N'"
            )
        return value.strip()
    if spec.kind == "dependencies":
        return _validate_dependencies(value, entity)
    if spec.kind == "followup":
        return _validate_followup(value)
    raise LedgerError("UNKNOWN_FIELD_KIND", f"{spec.name}: {spec.kind}")  # pragma: no cover



# ---------------------------------------------------------------------------
# 7. L'OBSERVATION -- une enveloppe, validee
# ---------------------------------------------------------------------------

def parse_observation(
    raw: Any,
    ledger: str,
    *,
    defaults: dict[str, Any] | None = None,
    warnings: list[str] | None = None,
    canonicaliser: Callable[[Any], str] | None = None,
) -> dict[str, Any]:
    """Validate one observation envelope and return its canonical form.

    ``defaults`` supplies the fields a journal message carries outside the
    envelope (``actor`` from the message author, ``observed_at`` from its
    timestamp, ``message_id`` from its id) and the baseline header defaults.
    Un identifiant manuscrit est re-clé sur l'empreinte du contenu ; lorsque
    ``warnings`` est fourni, le re-cléage y est consigné au lieu de passer
    inaperçu. Une empreinte déclarée mais différente reste refusée.

    ``canonicaliser`` est le nom canonique d'une machine : l'organe y
    injecte le sien, pour que la COUTURE historique
    (``debt_ledger.canonical_machine`) reste effective -- les tests le
    remplacent pour reproduire l'empreinte d'avant la canonicalisation
    (#21580). Absent, le module applique le sien.
    """
    defaults = defaults or {}
    if canonicaliser is None:
        canonicaliser = canonical_machine
    if not isinstance(raw, dict):
        raise ObservationError("invalid_record", "observation is not an object")
    unknown = sorted(set(raw) - OBSERVATION_KEYS)
    if unknown:
        raise ObservationError("unknown_key", f"unknown top-level key(s): {', '.join(unknown)}")

    schema = raw.get("schema", OBSERVATION_SCHEMA)
    if schema != OBSERVATION_SCHEMA:
        raise ObservationError(
            "unsupported_schema_version",
            f"schema={schema!r} (this reducer speaks {OBSERVATION_SCHEMA})",
        )
    declared_ledger = raw.get("ledger", defaults.get("ledger", ledger))
    if declared_ledger != ledger:
        raise ObservationError(
            "ledger_mismatch", f"ledger={declared_ledger!r} but target ledger is {ledger!r}"
        )

    actor = raw.get("actor", defaults.get("actor"))
    if not isinstance(actor, str) or not _ACTOR_RE.match(actor.strip()):
        raise ObservationError(
            "missing_actor", f"actor={actor!r} must be a lane ('machine:workspace') or an agent name"
        )
    actor = actor.strip()

    observed_at = parse_utc_timestamp(raw.get("observed_at", defaults.get("observed_at")))

    confidence = raw.get("confidence", defaults.get("confidence", "medium"))
    if confidence not in CONFIDENCE_LEVELS:
        raise ObservationError(
            "invalid_confidence",
            f"confidence={confidence!r} not in {'/'.join(CONFIDENCE_LEVELS)}",
        )

    evidence = raw.get("evidence", defaults.get("evidence"))
    if not isinstance(evidence, str) or not evidence.strip():
        raise ObservationError(
            "missing_evidence",
            "evidence must name where the observation was read (url, command, file:line)",
        )
    evidence = _collapse(evidence)

    entity = _validate_entity(raw.get("entity"), ledger, canonicaliser)

    if ledger == ISSUE_DEBT and _entity_is_pr(evidence, entity):
        raise ObservationError(
            "entity_is_pr",
            f"entity {entity_key(entity)} is a pull request -- PR state lives in its "
            "exact-head dossier, not in the issue-debt ledger (#17956 point 6)",
        )

    fields = raw.get("fields")
    if not isinstance(fields, dict) or not fields:
        raise ObservationError("invalid_record", "fields must be a non-empty object")
    specs = LEDGER_FIELD_SPECS[ledger]
    unknown_fields = sorted(set(fields) - set(specs))
    if unknown_fields:
        raise ObservationError(
            "unknown_field", f"unknown field(s) for {ledger}: {', '.join(unknown_fields)}"
        )
    normalized_fields = {
        name: normalize_field_value(specs[name], value, entity)
        for name, value in fields.items()
    }

    head_transition = raw.get("head_transition", False)
    if not isinstance(head_transition, bool):
        raise ObservationError("invalid_record", "head_transition must be a bool")

    note = raw.get("note")
    if note is not None:
        note = _require_str(note, "note")

    message_id = raw.get("message_id", defaults.get("message_id"))
    if message_id is not None:
        message_id = _require_str(message_id, "message_id")

    observation: dict[str, Any] = {
        "schema": OBSERVATION_SCHEMA,
        "ledger": ledger,
        "actor": actor,
        "observed_at": format_utc(observed_at),
        "confidence": confidence,
        "evidence": evidence,
        "entity": entity,
        "head_transition": head_transition,
        "fields": normalized_fields,
    }
    if note is not None:
        observation["note"] = note
    if message_id is not None:
        observation["message_id"] = message_id
    declared_id = raw.get("observation_id")
    computed = observation_id_for(observation)
    if declared_id is not None and declared_id != computed:
        # An observation posted BEFORE the machine-name canonicalisation (#21580)
        # carries the digest of its RAW entity ("ai-01#gpu2"); the canonical
        # entity now digests differently. That is not a tampered journal -- it
        # is the same content, re-keyed -- so the raw digest is accepted and
        # the CANONICAL entity is kept: the row identity converges and the
        # historical observation is not silently discarded by the fail-closed
        # check below.
        legacy = _legacy_observation_id(observation, raw.get("entity"), ledger)
        if legacy is not None and declared_id == legacy:
            observation["observation_id"] = computed
            return observation
        if not isinstance(declared_id, str) or not _OBSERVATION_DIGEST_ID_RE.fullmatch(
            declared_id
        ):
            # Un libellé manuscrit ne prétend pas être une empreinte : le contenu
            # reste vérifiable et sa nouvelle clé converge entre toutes les lanes.
            # Conserver le re-cléage dans les avertissements évite qu'il soit muet.
            observation["observation_id"] = computed
            if warnings is not None:
                warnings.append(
                    "observation_id_rekeyed: "
                    f"declared {declared_id!r} is not digest-shaped; "
                    f"re-keyed to {computed!r}"
                )
            return observation
        # Une empreinte bien formée mais différente accuse un autre contenu :
        # c'est le cas de falsification que la garantie append-only refuse.
        raise ObservationError(
            "observation_id_mismatch",
            f"declared {declared_id!r} but content digests to {computed!r}",
        )
    observation["observation_id"] = computed
    return observation


def _legacy_observation_id(
    observation: dict[str, Any], raw_entity: Any, ledger: str
) -> str | None:
    """The digest an observation would have had BEFORE canonicalisation (#21580).

    Only the GPU ledger has a canonicalised field (the machine name); for every
    other ledger the answer is ``None`` -- there is no legacy form to accept, so
    the fail-closed check stays exactly as strict as it was.
    """
    if ledger != GPU_RESERVATION or not isinstance(raw_entity, dict):
        return None
    machine = raw_entity.get("machine")
    index = raw_entity.get("gpu_index")
    if not isinstance(machine, str) or not isinstance(index, int) or isinstance(index, bool):
        return None
    legacy = dict(observation)
    legacy["entity"] = {"machine": machine.strip(), "gpu_index": index}
    if legacy["entity"] == observation["entity"]:
        return None
    return observation_id_for(legacy)



# ---------------------------------------------------------------------------
# 8. L'ENREGISTREMENT -- l'unite de fusion
# ---------------------------------------------------------------------------

@dataclass
class Record:
    """One (entity, field-set) contribution: an observation, or a folded one."""

    entity: dict[str, Any]
    key: str
    actor: str
    observed_at: datetime
    confidence: str
    evidence: str
    observation_id: str
    message_id: str | None
    source: str
    fields: dict[str, Any] = dataclass_field(default_factory=dict)

    def sort_key(self) -> tuple[datetime, str, str]:
        return (self.observed_at, self.actor, self.observation_id)


def record_from_observation(observation: dict[str, Any], source: str) -> Record:
    return Record(
        entity=dict(observation["entity"]),
        key=entity_key(observation["entity"]),
        actor=observation["actor"],
        observed_at=parse_utc_timestamp(observation["observed_at"]),
        confidence=observation["confidence"],
        evidence=observation["evidence"],
        observation_id=observation["observation_id"],
        message_id=observation.get("message_id"),
        source=source,
        fields=dict(observation["fields"]),
    )



# ---------------------------------------------------------------------------
# 9. L'EXPORT DE JOURNAL -- des messages en, des observations hors
# ---------------------------------------------------------------------------

_MESSAGE_LIST_KEYS = ("messages", "entries", "events", "items", "journal", "content")
_MESSAGE_ID_KEYS = ("messageId", "message_id", "id", "uuid")
_MESSAGE_AUTHOR_KEYS = ("author", "actor", "lane", "from", "sender")
_MESSAGE_TIME_KEYS = ("createdAt", "created_at", "observedAt", "observed_at", "timestamp", "ts")
_MESSAGE_CONTENT_KEYS = ("content", "body", "message", "text")
#: How deep the adapter walks the producer envelope. A RooSync read wraps its
#: payload (``data.intercom.messages``), so a top-level-only reader sees
#: "no messages" on a perfectly good export -- the shape is the producer's, and
#: the adapter's job is to find the journal in it, not to demand one shape.
_EXPORT_WALK_DEPTH = 3


def _first_present(source: dict[str, Any], keys: Iterable[str]) -> Any:
    for key in keys:
        if key in source and source[key] not in (None, ""):
            return source[key]
    return None


#: Descriptor declarations live at the DOCUMENTED paths only: the root of the
#: export and its ``data`` envelope. A key-by-key BFS would also read any stray
#: ``window``/``format`` nested deeper (e.g. a UI pagination window inside the
#: payload) in place of the producer's own declaration -- more permissive than
#: the README contract, and silent about it.
def _declared_at(raw: Any, keys: Iterable[str]) -> Any:
    data_envelope = raw.get("data") if isinstance(raw, dict) else None
    for source in (raw, data_envelope):
        if isinstance(source, dict):
            found = _first_present(source, keys)
            if found is not None:
                return found
    return None


def _message_list(raw: Any) -> tuple[list[Any], str]:
    """``(messages, path)`` -- the journal inside whatever envelope wraps it."""
    if isinstance(raw, list):
        return raw, "<list>"
    queue: list[tuple[Any, str, int]] = [(raw, "", 0)]
    while queue:
        node, path, level = queue.pop(0)
        if not isinstance(node, dict):
            continue
        for key in _MESSAGE_LIST_KEYS:
            value = node.get(key)
            if isinstance(value, list):
                return value, f"{path}.{key}".lstrip(".")
        if level >= _EXPORT_WALK_DEPTH:
            continue
        for key, value in node.items():
            if isinstance(value, dict):
                queue.append((value, f"{path}.{key}".lstrip("."), level + 1))
    raise LedgerError(
        "UNSUPPORTED_EXPORT_SHAPE",
        "export must be a list of messages, or an object wrapping one under "
        f"{'/'.join(_MESSAGE_LIST_KEYS)} (a RooSync read nests them under data.intercom)",
    )


def _actor_from(value: Any) -> str | None:
    """Normalise an author, whichever shape the transport hands us.

    A RooSync message carries ``author`` as an OBJECT whose machine key is
    ``machineId`` -- ``{"machineId": "myia-ai-01", "workspace": "CoursIA"}`` --
    not the ``machine:workspace`` lane string the ledger speaks. Reading it as a
    string, or looking only for a ``machine`` key, refuses every real
    observation with ``missing_actor``: the failure is silent at the producer
    and total at the reducer.
    """
    if isinstance(value, str):
        return value.strip() or None
    if not isinstance(value, dict):
        return None
    for left in ("machineId", "machine_id", "machine", "host"):
        for right in ("workspace", "workspaceId", "workspace_id", "lane"):
            first, second = value.get(left), value.get(right)
            if not isinstance(first, str) or not isinstance(second, str):
                continue
            if first.strip() and second.strip():
                return f"{first.strip()}:{second.strip()}"
    for key in ("lane", "login", "name", "actor", "author", "id"):
        candidate = value.get(key)
        if isinstance(candidate, str) and candidate.strip():
            return candidate.strip()
    return None


def parse_journal_export(
    raw: Any,
    ledger: str,
    *,
    warnings: list[str] | None = None,
    canonicaliser: Callable[[Any], str] | None = None,
) -> tuple[dict[str, Any], list[Record], list[dict]]:
    """Parse an export into ``(window, records, rejections)``.

    ``warnings`` reçoit notamment les re-cléages d'identifiants manuscrits ;
    le tuple de retour et la politique de rejet restent inchangés.

    ``canonicaliser`` est transmis à ``parse_observation`` : l'organe y
    injecte le sien (cf. ``parse_observation``).
    """
    window_declared: dict[str, Any] = {}
    if isinstance(raw, dict):
        declared = raw.get("schema")
        if declared is not None and declared != EXPORT_SCHEMA:
            raise LedgerError(
                "UNSUPPORTED_EXPORT_SCHEMA",
                f"export schema={declared!r} (expected {EXPORT_SCHEMA})",
            )
        declared_ledger = raw.get("ledger")
        if declared_ledger is not None and declared_ledger != ledger:
            raise LedgerError(
                "EXPORT_LEDGER_MISMATCH",
                f"export ledger={declared_ledger!r} but target is {ledger!r}",
            )
        declared_format = _declared_at(raw, ("format", "content_format"))
        if declared_format is not None and declared_format != ENVELOPE_FORMAT:
            raise LedgerError(
                "UNSUPPORTED_EXPORT_FORMAT",
                f"export format={declared_format!r} (this reducer reads {ENVELOPE_FORMAT!r})",
            )
        window_declared = _declared_at(raw, ("window",))
        if isinstance(window_declared, dict):
            window_declared = dict(window_declared)
        else:
            window_declared = {}
    # Fail-closed: an export that does not declare what it covers is treated as a
    # TAIL, because assuming 'full' would let a condensed journal rebuild state
    # from a fragment and silently drop everything the archives hold. This holds
    # for a producer-shaped export too: the adapter finds the journal, it never
    # guesses the coverage.
    kind = window_declared.get("kind", "incremental")
    if kind not in ("full", "incremental"):
        raise LedgerError("UNSUPPORTED_WINDOW_KIND", f"window.kind={kind!r}")
    archives = window_declared.get("archives") or []
    if not isinstance(archives, list) or any(not isinstance(item, str) for item in archives):
        raise LedgerError("UNSUPPORTED_WINDOW_KIND", "window.archives must be a list of strings")
    messages, path = _message_list(raw)
    window = {
        "kind": kind,
        "archives": [str(item) for item in archives],
        "messages": len(messages),
        "path": path,
    }

    records: list[Record] = []
    rejections: list[dict[str, Any]] = []
    ignored = 0
    for index, message in enumerate(messages):
        label = f"message[{index}]"
        message_id = None
        if isinstance(message, dict):
            message_id = _first_present(message, _MESSAGE_ID_KEYS)
        if message_id:
            label = f"message[{index}] id={message_id}"
        if not isinstance(message, dict):
            rejections.append(
                {"source": label, "reason": "invalid_record", "detail": "message is not an object"}
            )
            continue
        content = _first_present(message, _MESSAGE_CONTENT_KEYS)
        if content is None:
            rejections.append(
                {
                    "source": label,
                    "reason": "unparsable_envelope",
                    "detail": f"no content key ({'/'.join(_MESSAGE_CONTENT_KEYS)})",
                }
            )
            continue
        if not looks_like_observation(content):
            # Dashboard prose (an ai-01 status snapshot, a human note) is not a
            # malformed observation: refusing it would turn a healthy ledger red
            # on every cycle it is read.
            ignored += 1
            continue
        defaults: dict[str, Any] = {"ledger": ledger}
        author = _actor_from(_first_present(message, _MESSAGE_AUTHOR_KEYS))
        if author is not None:
            defaults["actor"] = author
        created = _first_present(message, _MESSAGE_TIME_KEYS)
        if created is not None:
            defaults["observed_at"] = created
        if message_id is not None:
            defaults["message_id"] = str(message_id)
        try:
            observation = parse_observation(
                parse_envelope(content),
                ledger,
                defaults=defaults,
                warnings=warnings,
                canonicaliser=canonicaliser,
            )
        except ObservationError as exc:
            rejections.append({"source": label, "reason": exc.reason, "detail": exc.detail})
            continue
        records.append(record_from_observation(observation, f"journal:{label}"))
    window["ignored"] = ignored
    return window, records, rejections
