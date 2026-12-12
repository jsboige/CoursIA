"""Tests of the extracted CLI layer of the adjoint prevalidation gate (#26364 T7).

The layer under test is ``scripts/ci/adjoint_prevalidation_cli.py``: the argv
surface (parser, mode routing), the rendering of every output and the exit
codes. Two families of tests live here:

- the ISOLATED ones (a stub organ) pin the rendering contract byte for byte:
  what each mode prints on stdout, what it prints on stderr, and the exit
  code it returns;
- the INTEGRATED ones (the real organ) pin the wiring: the layer resolves the
  organ's collaborators at call time, so the patches the existing tests apply
  to the organ reach the layer, and the parser still describes the organ's
  own contract.
"""

import importlib.util
import json
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
ORGAN_PATH = SCRIPTS_DIR / "check_adjoint_prevalidation.py"
CLI_PATH = SCRIPTS_DIR / "ci" / "adjoint_prevalidation_cli.py"

_spec = importlib.util.spec_from_file_location(
    "check_adjoint_prevalidation_cli_organ", ORGAN_PATH
)
mod = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = mod
_spec.loader.exec_module(mod)

#: The argv surface of the gate, frozen: an option that disappears or changes
#: its name is a break of the CLI contract, not a detail of the refactor.
EXPECTED_DESTS = [
    "pr",
    "queue",
    "consume",
    "queue_workers",
    "queue_time_budget",
    "queue_progress",
    "stale_after_minutes",
    "json",
    "lane",
    "fingerprint",
    "template",
    "derive_verdict",
    "emit",
    "stack_index",
]
EXPECTED_FLAGS = [
    "--queue",
    "--consume",
    "--queue-workers",
    "--queue-time-budget",
    "--queue-progress",
    "--stale-after-minutes",
    "--json",
    "--lane",
    "--fingerprint",
    "--template",
    "--derive-verdict",
    "--emit",
    "--stack-index",
]


class _FakeGhIdentity:
    """The rate-limit classifier of the gate, reduced to its two calls."""

    def __init__(self, rate_limited: bool = False):
        self.rate_limited = rate_limited

    def is_rate_limit_error(self, message: str) -> bool:
        return self.rate_limited

    def rate_limit_banner(self, message: str) -> str:
        return "[RATE-LIMIT] banner"


class _FakeItem:
    """The candidate of the --consume mode."""

    def __init__(self, verdict: str = "READY", reject_cause: str = ""):
        self.verdict = verdict
        self.reject_cause = reject_cause

    def to_json(self) -> dict:
        return {"pr": 5, "verdict": self.verdict}


class _FakeDossier:
    """The dossier of the gate: the CLI only reads its fields."""

    def __init__(self, **fields: str):
        self.fields = dict(fields)


class _StubOrgan:
    """A minimal organ: the CLI layer must render what the organ decides.

    Every decision the layer consumes is a canned value, and every call the
    layer makes is recorded -- the layer decides NOTHING.
    """

    ADJOINT_LANE = "lane-a"
    QUALIFYING_LANES = frozenset({"lane-a", "lane-b"})
    QUEUE_WORKERS_DEFAULT = 12
    STALE_AFTER_MINUTES_DEFAULT = 1440
    EXIT_READY = 0
    EXIT_NO_DOSSIER = 1
    EXIT_UNKNOWN = 2
    EXIT_BLOCKED_WITH_SUBSTANCE = 3
    VERDICT_READY = "READY"
    VERDICT_BLOCKED = "BLOCKED"
    API_USAGE = {"rest": 3, "graphql": 1}
    BLOCKING_FIELDS = (
        ("checks", ("latest-wins-green",)),
        ("b0", ("clear",)),
    )

    def __init__(self):
        self.calls: list[tuple] = []
        self.gh_identity = _FakeGhIdentity()
        self.snapshot = {
            "headRefOid": "abc123",
            "title": "PR title",
            "body": "PR body",
            "headRefName": "main",
        }
        self.verdict = self.VERDICT_READY
        self.errors: list[str] = []
        self.dossier = _FakeDossier(checks="latest-wins-green", b0="clear")
        self.frozen_reason: str | None = None
        self.ready = True
        self.queue = {"queue": [{"pr": 1}], "unknown": []}
        self.stack_index = None
        self.stack_incidents: list[str] = []
        self.consume_item = _FakeItem()
        self.consume_error: Exception | None = None
        self.snapshot_error: Exception | None = None

    # -- the calls the CLI layer makes -------------------------------------

    def load_snapshot(self, pr: int) -> dict:
        self.calls.append(("load_snapshot", pr))
        if self.snapshot_error is not None:
            raise self.snapshot_error
        return self.snapshot

    def derive_verdict(self, snapshot: dict) -> tuple[str, list[str]]:
        self.calls.append(("derive_verdict",))
        return self.verdict, ["reason one"]

    def render_emitted_dossier(self, snapshot: dict, lane: str) -> tuple:
        self.calls.append(("render_emitted_dossier", lane))
        return "BLOCK", self.verdict, ["derived reason"]

    def render_template(self, snapshot: dict, lane: str) -> str:
        self.calls.append(("render_template", lane))
        return "template body"

    def restamp_warning(self, snapshot: dict) -> str | None:
        self.calls.append(("restamp_warning",))
        return "restamp me"

    def surfaces_fingerprint(self, snapshot: dict) -> str:
        self.calls.append(("surfaces_fingerprint",))
        return "fingerprint"

    def evaluate_pull_request(self, pr: int, snapshot: dict) -> tuple:
        self.calls.append(("evaluate_pull_request", pr))
        return self.verdict, self.errors, self.dossier

    def build_pull_request_result(
        self, pr: int, snapshot: dict, verdict: str, errors: list, dossier
    ) -> tuple:
        self.calls.append(("build_pull_request_result", pr))
        result = {
            "pr": pr,
            "ready": self.ready,
            "verdict": verdict,
            "errors": list(errors),
            "api_usage": dict(self.API_USAGE),
        }
        if self.frozen_reason is not None:
            result["frozen"] = self.frozen_reason
        return self.frozen_reason, self.ready, result

    def blocking_fields(self, dossier) -> list[str]:
        self.calls.append(("blocking_fields",))
        return ["checks", "b0"]

    def is_out_of_fleet(self, snapshot: dict) -> bool:
        self.calls.append(("is_out_of_fleet",))
        return False

    def stack_measurement_state(self) -> str:
        self.calls.append(("stack_measurement_state",))
        return "measured"

    def build_stack_index(self) -> tuple:
        self.calls.append(("build_stack_index",))
        return self.stack_index, self.stack_incidents

    def _stack_partners(self, target: int, index: dict) -> list[int]:
        self.calls.append(("_stack_partners", target))
        return [42]

    def stack_reasons(self, target: int, index: dict) -> list[str]:
        self.calls.append(("stack_reasons", target))
        return ["because"]

    def build_queue(self, prs: list, **kwargs) -> dict:
        self.calls.append(("build_queue", tuple(prs), kwargs))
        return self.queue

    def consume_pr(self, pr: int, **kwargs) -> _FakeItem:
        self.calls.append(("consume_pr", pr, kwargs))
        if self.consume_error is not None:
            raise self.consume_error
        return self.consume_item


@pytest.fixture
def stub():
    """A CLI layer wired to a stub organ (its own instance, no shared state)."""
    spec = importlib.util.spec_from_file_location(
        "adjoint_prevalidation_cli_stub", CLI_PATH
    )
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    organ = _StubOrgan()
    module.wire(organ)
    return module, organ


# --------------------------------------------------------------------------
# The wiring: the layer reads the organ, it never imports it.
# --------------------------------------------------------------------------


def test_la_couche_cli_est_cablee_sur_l_organ():
    """The organ's own instance of the layer is wired on the organ."""
    assert mod.adjoint_prevalidation_cli._O().load_snapshot is mod.load_snapshot


def test_le_cable_est_live_les_patches_de_l_organ_atteignent_la_couche(monkeypatch):
    """A collaborator replaced on the organ is seen by the layer.

    The layer resolves its collaborators at CALL time (the `wire()` proxy):
    a test that patches ``mod.load_snapshot`` must reach the layer, or the
    extraction would freeze the calls the tests rely on.
    """
    monkeypatch.setattr(mod, "load_snapshot", lambda pr: {"patched": pr})
    assert mod.adjoint_prevalidation_cli._O().load_snapshot(7) == {"patched": 7}


def test_le_point_d_entree_delegue_a_la_couche_cli(monkeypatch):
    """The organ's entry point is a dispatch shell: it delegates."""
    seen: list = []
    monkeypatch.setattr(
        mod.adjoint_prevalidation_cli, "run", lambda *a, **k: seen.append(a) or 0
    )
    monkeypatch.setattr(mod.gh_identity, "pin_gh_token", lambda: None)
    assert mod.main() == 0
    assert seen == [()]


def test_le_point_d_entree_pose_l_identite_avant_de_deleguer(monkeypatch):
    """The identity is pinned BEFORE the layer runs (unchanged order)."""
    order: list[str] = []
    monkeypatch.setattr(
        mod.gh_identity, "pin_gh_token", lambda: order.append("identity")
    )
    monkeypatch.setattr(
        mod.adjoint_prevalidation_cli, "run", lambda *a, **k: order.append("cli") or 0
    )
    assert mod.main() == 0
    assert order == ["identity", "cli"]


# --------------------------------------------------------------------------
# The argv surface: the contract of --help.
# --------------------------------------------------------------------------


def test_la_surface_argv_du_gate_est_inchangee():
    """The options of the gate are the frozen list, in the frozen order."""
    parser = mod.adjoint_prevalidation_cli.build_parser()
    actions = [a for a in parser._actions if a.dest != "help"]
    assert [a.dest for a in actions] == EXPECTED_DESTS
    assert [a.option_strings for a in actions][1:] == [[f] for f in EXPECTED_FLAGS]


def test_le_help_decrit_le_contrat_de_l_organ():
    """--help is built from the ORGAN's docstring, not from the layer's."""
    parser = mod.adjoint_prevalidation_cli.build_parser()
    assert parser.description == mod.__doc__


def test_le_help_rend_le_usage_et_sort_en_zero(capsys):
    """--help renders the usage and exits 0."""
    parser = mod.adjoint_prevalidation_cli.build_parser()
    with pytest.raises(SystemExit) as exc:
        parser.parse_args(["--help"])
    assert exc.value.code == 0
    out = capsys.readouterr().out
    assert out.startswith("usage: ")
    for option in EXPECTED_FLAGS:
        assert option in out


def test_les_defauts_du_parser_sont_ceux_du_gate():
    """The defaults are the organ's constants, not copies that could drift."""
    parser = mod.adjoint_prevalidation_cli.build_parser()
    args = parser.parse_args([])
    assert args.queue_workers == mod.QUEUE_WORKERS_DEFAULT
    assert args.stale_after_minutes == mod.STALE_AFTER_MINUTES_DEFAULT
    assert args.lane == mod.ADJOINT_LANE
    lane = sorted(mod.QUALIFYING_LANES)[0]
    assert parser.parse_args(["--lane", lane]).lane == lane


def test_le_refus_de_deux_modes_sort_en_deux(stub, capsys):
    """Two modes at once are refused with the usage error (exit 2)."""
    module, _ = stub
    with pytest.raises(SystemExit) as exc:
        module.run(["123", "--consume", "456"])
    assert exc.value.code == 2
    err = capsys.readouterr().err
    assert "exactly one of <pr>, --queue <PRs...>, --consume <PR> is required" in err


def test_le_refus_d_aucun_mode_sort_en_deux(stub, capsys):
    """No mode at all is refused the same way."""
    module, _ = stub
    with pytest.raises(SystemExit) as exc:
        module.run([])
    assert exc.value.code == 2
    assert "exactly one of" in capsys.readouterr().err


# --------------------------------------------------------------------------
# The rendering contract, mode by mode.
# --------------------------------------------------------------------------


def test_le_mode_pr_unique_rend_le_verdict_ready(stub, capsys):
    """A READY dossier renders the verdict line, and rc 0."""
    module, organ = stub
    rc = module.run(["123"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_READY
    assert out.out == "READY -- PR #123 prevalidated by adjoint at abc123\n"
    assert out.err == "API usage: 3 REST, 1 GraphQL operation(s)\n"


def test_le_mode_pr_unique_rend_le_no_dossier_et_les_erreurs(stub, capsys):
    """Without a dossier: the NO-DOSSIER line and the reasons, rc 1."""
    module, organ = stub
    # Un dossier absent porte le verdict vide ("") -- c'est ce que
    # evaluate_with_dossier rend quand aucun dossier ne vaut quoi que ce soit.
    organ.verdict = ""
    organ.errors = ["first reason", "second reason"]
    organ.dossier = None
    organ.ready = False
    rc = module.run(["123"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_NO_DOSSIER
    assert out.out == (
        "NO-DOSSIER -- PR #123 is not adjoint-prevalidated\n"
        "  - first reason\n"
        "  - second reason\n"
    )


def test_le_mode_pr_unique_rend_le_motif_atteste_du_blocked(stub, capsys):
    """A BLOCKED dossier names the attested reason, rc 3."""
    module, organ = stub
    organ.verdict = module._O().VERDICT_BLOCKED
    organ.errors = ["a reason"]
    organ.ready = False
    rc = module.run(["123"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_BLOCKED_WITH_SUBSTANCE
    assert out.out == (
        "BLOCKED-WITH-SUBSTANCE -- PR #123 has an intact adjoint dossier at "
        "abc123 attesting it is NOT mergeable.\n"
        "  Do not open its surfaces: dispatch from the dossier's stated reason.\n"
        "  attested reason: checks=latest-wins-green, b0=clear "
        "(blocking: checks,b0)\n"
    )


def test_le_gel_complète_le_verdict_sans_l_inverser(stub, capsys):
    """A frozen campaign refuses the merge without inverting the verdict."""
    module, organ = stub
    organ.frozen_reason = "frozen:#11601(veto #17040)"
    organ.ready = False
    rc = module.run(["123"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_BLOCKED_WITH_SUBSTANCE
    assert out.out == (
        "FROZEN -- PR #123 belongs to a frozen campaign "
        "(frozen:#11601(veto #17040)); do not merge, dispatch to the lane author.\n"
    )


def test_le_gel_sur_un_no_dossier_garde_rc1(stub, capsys):
    """A frozen PR without dossier stays rc 1, with the mention of the gel."""
    module, organ = stub
    organ.verdict = ""
    organ.errors = ["a reason"]
    organ.dossier = None
    organ.frozen_reason = "frozen:#1"
    organ.ready = False
    rc = module.run(["123"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_NO_DOSSIER
    assert out.out == (
        "NO-DOSSIER -- PR #123 is not adjoint-prevalidated\n"
        "  - a reason\n"
        "  note: PR also belongs to a frozen campaign (frozen:#1); "
        "do not merge even if a dossier is added later.\n"
    )


def test_le_mode_json_publie_le_payload_de_l_organ(stub, capsys):
    """--json publishes the organ's payload, and nothing else."""
    module, organ = stub
    rc = module.run(["123", "--json"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_READY
    payload = json.loads(out.out)
    assert payload["pr"] == 123
    assert payload["verdict"] == "READY"
    assert payload["api_usage"] == {"rest": 3, "graphql": 1}


def test_le_mode_derive_verdict_rend_le_verdict_et_ses_motifs(stub, capsys):
    """--derive-verdict prints the verdict on stdout and the reasons on stderr."""
    module, organ = stub
    rc = module.run(["123", "--derive-verdict"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_READY
    assert out.out == "READY\n"
    assert out.err == "- reason one\n"


def test_le_mode_emit_rend_le_bloc_et_les_motifs_derives(stub, capsys):
    """--emit prints the block on stdout and the derived reasons on stderr."""
    module, organ = stub
    rc = module.run(["123", "--emit"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_READY
    assert out.out == "BLOCK\n"
    assert out.err == "# derived-blocked: derived reason\n"


def test_le_mode_template_rend_le_gabarit_et_l_avertissement(stub, capsys):
    """--template prints the template and warns about the restamp."""
    module, organ = stub
    rc = module.run(["123", "--template"])
    out = capsys.readouterr()
    assert rc == 0
    assert out.out == "template body\n"
    assert out.err == "WARNING: restamp me\n"


def test_le_mode_fingerprint_rend_le_doigt_et_les_deux_notes(stub, capsys):
    """--fingerprint prints the fingerprint and what it does not certify."""
    module, organ = stub
    rc = module.run(["123", "--fingerprint"])
    out = capsys.readouterr()
    assert rc == 0
    assert out.out == "fingerprint\n"
    assert "certifies:" in out.err
    assert "does NOT certify: check-runs." in out.err


def test_le_mode_queue_rend_le_json_et_rc_zero(stub, capsys):
    """--queue prints the queue as JSON and exits 0 when it is usable."""
    module, organ = stub
    rc = module.run(["--queue", "1", "2"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_READY
    assert json.loads(out.out) == {"queue": [{"pr": 1}], "unknown": []}


def test_le_mode_queue_illisible_rend_rc_inconnu(stub, capsys):
    """A totally unreadable queue exits 2 (the partial queue is usable)."""
    module, organ = stub
    organ.queue = {"queue": [], "unknown": [{"pr": 1}]}
    rc = module.run(["--queue", "1"])
    capsys.readouterr()
    assert rc == module._O().EXIT_UNKNOWN


def test_le_mode_consume_rend_le_json_et_rc_zero(stub, capsys):
    """--consume prints the candidate as JSON and exits 0 on READY."""
    module, organ = stub
    rc = module.run(["--consume", "5"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_READY
    payload = json.loads(out.out)
    assert payload["verdict"] == "READY"
    assert payload["metrics"] == {}


def test_le_mode_consume_sur_erreur_rend_unknown(stub, capsys):
    """A failing --consume renders UNKNOWN, not a crash."""
    module, organ = stub
    organ.consume_error = RuntimeError("boom")
    rc = module.run(["--consume", "5"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_UNKNOWN
    payload = json.loads(out.out)
    assert payload["verdict"] == "UNKNOWN"
    assert payload["error"] == "boom"


def test_le_mode_stack_index_rend_le_payload(stub, capsys):
    """--stack-index prints what the stack door reads."""
    module, organ = stub
    organ.stack_index = {
        7: type("Entry", (), {"commits": ["a", "b"]})(),
    }
    rc = module.run(["--stack-index"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_READY
    payload = json.loads(out.out)
    assert payload["open_prs"] == 1
    assert payload["entries"]["7"]["own_commits"] == 2
    assert payload["entries"]["7"]["stack_top_of"] == [42]


def test_le_mode_stack_index_sur_mesure_incomplete_rend_inconnu(stub, capsys):
    """A stack index that cannot be measured exits 2 and names the incident."""
    module, organ = stub
    organ.stack_index = None
    organ.stack_incidents = ["the index could not be read"]
    rc = module.run(["--stack-index"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_UNKNOWN
    assert out.out == ""
    assert "STACK (WARN, mesure incomplete): the index could not be read" in out.err


def test_une_mesure_impossible_rend_unknown_avec_la_banniere(stub, capsys):
    """A measurement failure renders UNKNOWN and the rate-limit banner."""
    module, organ = stub
    organ.snapshot_error = RuntimeError("gh: API rate limit already exceeded")
    organ.gh_identity = _FakeGhIdentity(rate_limited=True)
    rc = module.run(["123"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_UNKNOWN
    assert out.out == "UNKNOWN -- gh: API rate limit already exceeded\n"
    assert "[RATE-LIMIT] banner" in out.err


def test_une_mesure_impossible_rend_le_payload_json(stub, capsys):
    """In --json, a measurement failure publishes the UNKNOWN payload."""
    module, organ = stub
    organ.snapshot_error = RuntimeError("boom")
    rc = module.run(["123", "--json"])
    out = capsys.readouterr()
    assert rc == module._O().EXIT_UNKNOWN
    payload = json.loads(out.out)
    assert payload["verdict"] == "UNKNOWN"
    assert payload["ready"] is False
    assert payload["errors"] == ["UNKNOWN: boom"]


def test_la_couche_cli_appelle_l_organ_sans_juger(stub):
    """The layer routes the modes; it never decides a verdict by itself."""
    module, organ = stub
    module.run(["123"])
    names = [call[0] for call in organ.calls]
    assert names == [
        "load_snapshot",
        "evaluate_pull_request",
        "build_pull_request_result",
        "is_out_of_fleet",
    ]
