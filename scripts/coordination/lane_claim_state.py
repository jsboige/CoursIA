"""Pure reduction of ordered lane claim events."""


def compute_active_claims(events_with_actions, *, claim_scope_effectively_epic_wide,
                          scopes_intersect):
    """Return active claims and unattributed events, preserving event identity."""
    state = {}
    unattributed = []
    for ev, action in events_with_actions:
        if ev.lane is None:
            unattributed.append(ev)
        elif ev.is_override:
            scope = ev.get("paths")
            if not scope:
                state = {ev.lane: ev}
            else:
                state = {
                    lane: claim for lane, claim in state.items()
                    if lane == ev.lane or (
                        claim.get("paths") is not None
                        and not claim_scope_effectively_epic_wide(claim)
                        and not scopes_intersect(scope, claim.get("paths") or [])
                    )
                }
                state[ev.lane] = ev
        elif ev.is_open:
            state[ev.lane] = ev
        elif ev.is_delivered:
            if action in ("open", "open_locked"):
                state[ev.lane] = ev
            else:
                state.pop(ev.lane, None)
        else:
            state.pop(ev.lane, None)
    return state, unattributed
