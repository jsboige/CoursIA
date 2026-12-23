#!/usr/bin/env python
# -*- coding: utf-8 -*-


# Copy of `argumentation_analysis/orchestration/invoke_callables.py` from
# the 2025-Epita-Intelligence-Symbolique project
# (https://github.com/jsboigeEpita/2025-Epita-Intelligence-Symbolique),
# Copyright (c) 2025 jsboigeEpita, MIT License.
# Source commit: 9a7cb6b2d (2026-12-22, #16457 lot 5).
# Upstream git blob: aa845b7c9c1dfefd7169da58202d92e9180cfb8f.
# Import rationale: the literal `argumentation_analysis.*` imports resolve
# through `_epita_vendor_shim.py` -- see NOTICE-EPITA in this directory.
#
# NOT-VERBATIM, declared extract: the output-ceiling helpers the funnel imports,
# upstream L440-L461, L558-L565, L615-L779, copied unchanged. The rest of the module
# (the EPITA invoke layer) is not carried: a name absent here raises an
# ImportError, never a stand-in.
"""How many tokens a call may write, and the spelling an endpoint accepts."""

from __future__ import annotations

import logging
import os
from typing import Any, Awaitable, Callable, Dict, List, Optional, TypeVar

logger = logging.getLogger(__name__)

_N = TypeVar("_N", int, float)


def _env_number(key: str, default: _N, kind: Callable[[str], _N]) -> _N:
    """Read a numeric knob from the environment.

    Unset or blank means *default*. Any other value must parse with *kind*: a
    typo such as ``LLM_CALL_TIMEOUT_S=thirty`` raises, naming the key and the
    value, instead of running on a default the operator did not ask for
    (#2344). Every numeric knob of this module is read here.
    """
    raw = os.environ.get(key)
    if raw is None or not str(raw).strip():
        return default
    try:
        return kind(raw)
    except (TypeError, ValueError) as exc:
        expected = "an integer" if kind is int else "a number"
        raise ValueError(
            f"{key}={raw!r} is not {expected}; unset it to use the default "
            f"({default})"
        ) from exc


# #3658 follow-up (R1203) - the calls that send NO explicit cap get claudish's
# ingress default (4096): on the measured doc_J pass, DeLP, ASPIC and Act II
# stopped at exactly 4 096, and the route rewrites enable_thinking:false to
# adaptive, so the cap must size thinking PLUS the JSON. One named ceiling,
# shared by every call site that had none (translator + acts), MEASURED from
# the phases that carried our configured cap (8192). Override via
# PHASE_MAX_TOKENS; 0 omits the param (the pre-fix behaviour, never advised).
_PHASE_MAX_TOKENS = _env_number("PHASE_MAX_TOKENS", 8192, int)

# The declared fields that can carry the cap, in the order a settings class
# spells them (OpenAIChatPromptExecutionSettings has max_tokens; some
# reasoning-classes spell it max_completion_tokens).
_CAP_FIELDS = ("max_tokens", "max_completion_tokens")
_cap_barren_types: List[str] = []


def _name_cap_barren_type(type_name: str, reason: Any) -> None:
    if type_name not in _cap_barren_types:
        _cap_barren_types.append(type_name)
        logger.warning(
            "#3658: settings class %s cannot carry the phase cap (%s) — "
            "its calls run with the route's default ceiling",
            type_name,
            reason,
        )


def _with_phase_max_tokens(settings: Any, cap: Optional[int] = None) -> Any:
    """Pin a cap on an act's SK settings — on the DECLARED field (#3658).

    On the real ``OpenAIChatPromptExecutionSettings`` a key added to
    ``extension_data`` after construction is never serialised (measured SK
    1.44, coordinator review R1204): the cap rides the declared
    ``max_tokens`` field — or ``max_completion_tokens`` on a class that
    spells it that way, named once. An explicit per-call cap always wins;
    a limit of 0 adds nothing. A settings class carrying neither field is
    named once and left as it was.

    ``cap`` (#3658 item 46b) is the site's OWN ceiling; ``None`` keeps the
    shared ``PHASE_MAX_TOKENS``. The three acts pass ``_ACT_MAX_TOKENS``, so
    the value that is sized for prose-after-reasoning is read at the call site
    rather than inferred from the phase name here.
    """
    limit = _PHASE_MAX_TOKENS if cap is None else cap
    if not limit or settings is None:
        return settings
    for field in _CAP_FIELDS:
        if getattr(settings, field, None):
            return settings
    type_name = type(settings).__name__
    for field in _CAP_FIELDS:
        if not hasattr(settings, field):
            continue
        try:
            setattr(settings, field, limit)
        except (ValueError, AttributeError) as exc:
            _name_cap_barren_type(type_name, exc)
        return settings
    _name_cap_barren_type(type_name, "no declared cap field")
    return settings


# The words a provider puts in a refusal that names the cap's spelling, rather
# than in a failure about its VALUE (measured 08/12, #3936: ``Error code: 400 -
# … "Unsupported parameter: 'max_tokens' is not supported with this model. Use
# 'max_completion_tokens' instead."``). The word test only decides when the
# exception carries no HTTP status of its own.
_CAP_REFUSAL_WORDS = ("400", "unsupported", "not supported", "unknown", "unrecognized")


def names_rejected_cap(exc: BaseException) -> bool:
    """Does this call's refusal name the cap's spelling? (#3936)

    Both spellings are read, because an endpoint may refuse either one. A
    timeout message quoting the prompt, or a reply that happens to contain
    "max_tokens", names neither condition: the status is 400 (or the words are
    a 400's) AND the spelling is there, or the refusal is not this refusal.
    """
    message = str(exc).lower()
    if "max_tokens" not in message and "max_completion_tokens" not in message:
        return False
    if getattr(exc, "status_code", None) == 400:
        return True
    return any(word in message for word in _CAP_REFUSAL_WORDS)


def flip_cap_spelling(settings: Any) -> Optional[str]:
    """Move the cap to the settings' other DECLARED spelling; None if it cannot.

    ``None`` means nothing moved — a class that declares only ``max_tokens``
    (SK's ``OpenAIPromptExecutionSettings``, measured 1.44) cannot carry the
    other name at all, and an attribute added to it never serialises (#3658).
    The caller must not count a flip it did not get: an unanswered refusal is
    still a refusal (#1019).
    """
    if settings is None:
        return None
    carried = next(
        (field for field in _CAP_FIELDS if getattr(settings, field, None)), None
    )
    if carried is None:
        return None
    other = next(field for field in _CAP_FIELDS if field != carried)
    if not hasattr(settings, other):
        return None
    cap = getattr(settings, carried)
    try:
        setattr(settings, carried, None)
        setattr(settings, other, cap)
    except (ValueError, AttributeError) as exc:  # pragma: no cover - duck-typed
        _name_cap_barren_type(type(settings).__name__, exc)
        return None
    return other


async def call_with_cap_refusal(
    call: Callable[[Any], Awaitable[Any]],
    settings: Any,
    *,
    label: str = "",
    logger: Optional[logging.Logger] = None,
    flipped: Optional[Dict[str, Any]] = None,
) -> Any:
    """Run ``call(settings)``; a cap-spelling refusal is retried ONCE per call (#3936).

    ``flipped`` is the caller's per-instance record. Once a refusal has been
    answered it carries ``{"field": <the spelling the endpoint took>}``, and a
    workflow that builds a fresh settings object per call reads it back and
    pins that spelling from the start — so the calls that follow a settled
    refusal do not pay it again.

    The record says which spelling to land on; the retry belongs to the CALL.
    Calls travel together (the wide net's chunks, Phase 2's branches sharing
    one settings object), so the refusals sent before the first one was
    answered arrive after it. A retry bounded per instance re-raised them as
    they came: 1 call of 4 was answered (measured 08/12, #3947). Hence:

    - nothing recorded: this call moves its own cap and records the spelling;
    - a spelling recorded and this call's settings not on it: the cap is moved
      onto the recorded spelling — or the call is retried as is, when a
      concurrent call already moved the settings object they share.

    Each call makes at most two requests: a refusal on the recorded spelling
    travels to the caller, never a loop. A shared settings object needs a
    shared record — without one, two concurrent calls can each flip it back.

    Any other exception, and a refusal this call cannot answer (no other
    declared spelling), traverses unchanged: the caller's own handler keeps
    deciding what a failed call means.
    """
    try:
        return await call(settings)
    except Exception as exc:
        if not names_rejected_cap(exc):
            raise
        target = (flipped or {}).get("field")
        if target:
            # Sent before the spelling was recorded: land this call on it.
            if not getattr(settings, target, None):
                if flip_cap_spelling(settings) != target:
                    raise
        else:
            target = flip_cap_spelling(settings)
            if target is None:
                raise
            if flipped is not None:
                flipped["field"] = target
        if logger is not None:
            logger.info(
                "%s: the endpoint refused the cap's spelling — retried once with %s (#3936)",
                label or "llm call",
                target,
            )
        return await call(settings)  # once; a second refusal travels to the caller
