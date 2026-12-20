#!/usr/bin/env python3
"""Unit tests for variation_tag_required.py (#10045).

The blocking half of the variation-tag-guard. The existing
`check-variation-tag` job in `.github/workflows/variation-tag-guard.yml`
posts labels (advisory, exit 0); the new blocking job (added by #10045)
exits 1 when the tag is absent OR the lane is missing. This file pins the
PURE decision logic that the workflow calls -- the YAML harness is reviewed
by hand, and the coupling with #10036's `is_advisory()` is documented in the
module docstring of `scripts/ci/variation_tag_required.py`.

Run:
    python -m pytest scripts/tests/test_variation_tag_required.py
"""
from __future__ import annotations

import io
import json
import re
import subprocess
import sys
from pathlib import Path

import pytest

_REPO_ROOT = Path(__file__).resolve().parents[2]
# Insert `scripts/ci/` so the script under test is importable from a flat
# `import variation_tag_required` (the same convention the existing
# `scripts/tests/test_grain_tag.py` uses for `scripts/grain_tag.py`).
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import variation_tag_required as vtr  # noqa: E402


# --- canonical form: required_pass=True -----------------------------------


def test_canonical_grain_tag_with_lane_required_pass():
    """The canonical form MUST pass -- this is the happy path that workers
    follow every cycle. If this fails, every legit PR goes red."""
    v = vtr.check("Grain: MED/guard -- lane myia-po-2023:CoursIA-2 -- prev: LIGHT/audit #10041")
    assert v["required_pass"] is True
    assert v["tier"] == "MED"
    assert v["genre"] == "guard"
    assert v["lane"] == "myia-po-2023:CoursIA-2"
    assert v["reason"] == "tag + lane present"


def test_bold_grain_form_with_lane_required_pass():
    """Bold form (`**Grain:**`) is the variant the coordinator uses; the
    shared extractor must accept it (#9485 acceptance), and the blocking
    half must accept it for free."""
    v = vtr.check("**Grain:** LIGHT/ledger -- lane myia-ai-01:CoursIA")
    assert v["required_pass"] is True
    assert v["tier"] == "LIGHT"
    assert v["genre"] == "ledger"
    assert v["lane"] == "myia-ai-01:CoursIA"


def test_title_form_with_lane_required_pass():
    """Title form (`## Grain` then tag on next line) is exactly the form
    that was invisible to the cap for 38% of merges (#9485 motivation).
    The blocking half must inherit the same tolerance."""
    body = (
        "Title intro.\n\n"
        "## Grain\n\n"
        "`MED/tooling (#10045 cost-honesty)` -- lane `myia-po-2023:CoursIA-2` "
        "-- prev: `MED/tooling #10031`.\n\n"
        "Rest of body."
    )
    v = vtr.check(body)
    assert v["required_pass"] is True
    assert v["tier"] == "MED"
    assert v["genre"] == "tooling"
    assert v["lane"] == "myia-po-2023:CoursIA-2"


# --- missing tag: required_pass=False -------------------------------------


def test_empty_body_blocks():
    """An empty PR body MUST block (no tag at all). The reason text is
    machine-parseable but human-readable for the reviewer at the gate."""
    v = vtr.check("")
    assert v["required_pass"] is False
    assert v["tier"] is None
    assert v["genre"] is None
    assert v["lane"] is None
    assert "empty" in v["reason"].lower()


def test_none_body_blocks():
    """`None` body (caller never read the body) MUST block -- same path as
    empty string. Pinning separately so the `if body is None` branch is
    explicit at review time."""
    v = vtr.check(None)
    assert v["required_pass"] is False
    assert "empty" in v["reason"].lower()


def test_body_with_text_but_no_tag_blocks():
    """A body that has only prose, no Grain tag, MUST block. The form
    is exactly what #10045 measured at 3/10 of the 2026-08-08 cycle
    (`#9967`, `#10027`, `#10030`)."""
    body = (
        "This PR touches the docs in `docs/reference/foo.md`.\n\n"
        "It updates the example to use the new convention.\n"
    )
    v = vtr.check(body)
    assert v["required_pass"] is False
    assert v["tier"] is None
    assert "tag" in v["reason"].lower() or "grain" in v["reason"].lower()


def test_body_with_tag_but_no_lane_blocks():
    """The case #10030 fell into: Grain tag present, NO `lane` token
    anywhere. The coordinator could not attribute the PR to any lane
    even reading the body end-to-end. This MUST block."""
    body = (
        "**Grain:** DEEP/research-code -- bridge #2 (no lane on this line)\n\n"
        "Body text, no lane anywhere."
    )
    v = vtr.check(body)
    assert v["required_pass"] is False
    assert v["tier"] == "DEEP"
    assert v["genre"] == "research-code"
    assert v["lane"] is None
    assert "lane" in v["reason"].lower()


# --- shape discipline: the verdict JSON is what the workflow consumes ------


def test_verdict_keys_present_on_success():
    """The workflow parses the JSON output with `python3 -c 'import json; ...'`.
    Every verdict MUST contain the four keys, regardless of branch -- so a
    downstream regression in the YAML can't silently miss a missing key."""
    v_pass = vtr.check("Grain: MED/guard -- lane myia-po-2023:CoursIA-2")
    v_fail = vtr.check("")
    for v in (v_pass, v_fail):
        assert "required_pass" in v
        assert "reason" in v
        assert "tier" in v
        assert "genre" in v
        assert "lane" in v


def test_reason_is_single_line():
    """The workflow emits the `reason` into a PR comment via heredoc; the
    string MUST not contain newlines (would break the bash quoting)."""
    for body in (
        "Grain: MED/guard -- lane myia-po-2023:CoursIA-2",
        "",
        "Grain: DEEP/research-code -- bridge #2",
        "Just text, no tag at all.",
    ):
        v = vtr.check(body)
        assert "\n" not in v["reason"], f"multiline reason for body={body!r}"


# --- CLI shim: the workflow calls the script via subprocess ---------------


def test_cli_body_file_pass_exit_zero():
    """The workflow writes the body to a file and runs
    `python scripts/ci/variation_tag_required.py --body-file <path>`.
    Pin the END-TO-END behavior on the happy path."""
    fixture = Path(__file__).resolve().parent / "_vtr_fixture_pass.md"
    fixture.write_text(
        "Grain: MED/guard -- lane myia-po-2023:CoursIA-2 -- prev: LIGHT/audit #10041\n",
        encoding="utf-8",
    )
    try:
        proc = subprocess.run(
            [sys.executable, "scripts/ci/variation_tag_required.py", "--body-file", str(fixture)],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8", errors="replace",
        )
        assert proc.returncode == 0, f"expected exit 0, got {proc.returncode}; stderr={proc.stderr!r}"
        verdict = json.loads(proc.stdout)
        assert verdict["required_pass"] is True
        assert verdict["lane"] == "myia-po-2023:CoursIA-2"
    finally:
        fixture.unlink(missing_ok=True)


def test_cli_body_file_fail_exit_one():
    """End-to-end fail path: empty body -> exit 1 + `required_pass: false`."""
    fixture = Path(__file__).resolve().parent / "_vtr_fixture_fail.md"
    fixture.write_text("", encoding="utf-8")
    try:
        proc = subprocess.run(
            [sys.executable, "scripts/ci/variation_tag_required.py", "--body-file", str(fixture)],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8", errors="replace",
        )
        assert proc.returncode == 1, f"expected exit 1, got {proc.returncode}; stderr={proc.stderr!r}"
        verdict = json.loads(proc.stdout)
        assert verdict["required_pass"] is False
        assert "empty" in verdict["reason"].lower()
    finally:
        fixture.unlink(missing_ok=True)


def test_cli_stdin_blocks_when_tag_missing():
    """End-to-end via stdin: the workflow alternative path `--stdin`."""
    proc = subprocess.run(
        [sys.executable, "scripts/ci/variation_tag_required.py", "--stdin"],
        input="Just text, no tag.\n",
        capture_output=True,
        text=True,
        check=False,
        encoding="utf-8", errors="replace",
    )
    assert proc.returncode == 1
    verdict = json.loads(proc.stdout)
    assert verdict["required_pass"] is False


def test_cli_missing_body_file_exits_two():
    """The workflow MUST call with `--body-file` on a path that the
    checkout produced. If the file vanished (rolling branch, race), the
    script must exit 2 (caller error) and write the JSON to stderr --
    distinct from the body-fail exit 1 on stdout."""
    proc = subprocess.run(
        [sys.executable, "scripts/ci/variation_tag_required.py", "--body-file", "/nonexistent/path"],
        capture_output=True,
        text=True,
        check=False,
        encoding="utf-8", errors="replace",
    )
    assert proc.returncode == 2
    assert proc.stdout == "", f"stdout should be empty on caller error, got {proc.stdout!r}"
    # The script writes the verdict JSON to stderr on caller-error. Any
    # Python warnings that the interpreter emits about the docstring (e.g.
    # `SyntaxWarning: invalid escape sequence`) come on stderr too -- we
    # tolerate them by extracting the LAST `{...}` JSON object.
    last_open = proc.stderr.rfind("{")
    assert last_open >= 0, f"no JSON in stderr: {proc.stderr!r}"
    payload = json.loads(proc.stderr[last_open:])
    assert payload["required_pass"] is False
    assert "caller error" in payload["reason"]


# --- coupling with #10036 --------------------------------------------------

def test_check_name_is_not_advisory_friendly():
    r"""PR #10036 introduces an `is_advisory()` classifier in
    `scripts/pr_gate.py` that RETURNS `true` for jobs whose name matches
    `/advisory|non[-\s]?blocking|^skip[:\s]|optional/i`. The blocking
    workflow MUST be named `check-variation-tag-required` (the `-required`
    suffix is the explicit signal) so the classifier does NOT silence it.

    This is a HARD contract on the file we own -- the gate of #10045
    depends on the workflow name not drifting to something the
    classifier would absorb. The corresponding test lives in PR #10036."""
    workflow_path = (
        Path(__file__).resolve().parents[2] / ".github" / "workflows" / "variation-tag-guard.yml"
    )
    if not workflow_path.exists():
        # Running outside a checkout (rare): skip the source check.
        return
    text = workflow_path.read_text(encoding="utf-8")
    assert "check-variation-tag-required" in text, (
        "The blocking job must be named `check-variation-tag-required` so "
        "PR #10036's `is_advisory()` classifier does NOT absorb it. Rename "
        "the job in `.github/workflows/variation-tag-guard.yml`."
    )
    # And it must NOT be wrapped in `if: ...` clauses that gate it on
    # something other than the body content (e.g. folder filters).
    # The simplest audit: no `paths:` filter as an actual YAML KEY on the
    # workflow. (The string appears in COMMENTS that explain the rule --
    # we look for `paths:` at the start of a line, indented under the
    # top-level `on:` block where the filter would actually be parsed.)
    # The cheapest deterministic check: no `paths:` block inside the YAML
    # `on:` section. We split on the `on:` section and confirm the
    # remainder has no `paths:` key.
    on_match = re.search(r"^on:\s*$", text, flags=re.MULTILINE)
    assert on_match, "Workflow must declare a top-level `on:` block."
    on_section = text[on_match.start():]
    # The `on:` block ends when the next top-level YAML key starts --
    # a line that begins with two spaces (under `on:`) followed by a
    # top-level keyword like `permissions:` or `jobs:`. We take the
    # simpler heuristic: `paths:` indented at exactly 2 spaces (= the
    # path under `on:.<event>.paths`).
    assert not re.search(r"^  paths:", on_section, flags=re.MULTILINE), (
        "Adding a `paths:` filter on the workflow would make the job "
        "report `pending` forever on PRs outside the filter, which is "
        "the failure mode #10045 explicitly rejects."
    )


# --- #13232 : les gardes METADONNEE-dependants ne se filtrent pas par chemins --

# Un `paths:` sur un declencheur `pull_request` SAUTE le workflow entier quand
# aucun fichier modifie ne matche -- et un workflow saute ne poste AUCUN
# check-run. Le filtre est donc legitime pour un garde dont le verdict depend
# du DIFF (regression-guard, translation-guard : leur surface est bien la liste
# de chemins qu'ils inspectent), et destructeur pour un garde dont le verdict
# depend des METADONNEES de la PR -- base ref, body, labels, auteur -- dont la
# surface nominale est *toutes les PR*.
#
# La tranche 1c d'#12773 (71a36ae8b) a ajoute un `paths:` aux deux workflows
# ci-dessous, qui lisent le tag `Grain:` du BODY. Les deux fichiers portaient
# pourtant deja l'interdit par ecrit (variation-tag-guard.yml regle 2 des
# acceptances d'#10045, et pr-gate.yml). Ce test le rend mecanique.
METADATA_DEPENDENT_GUARDS = {
    # #13384 : l'umbrella porte les organes metadata des cinq gardes
    # always-on fusionnes -- c'est SA surface pull_request qui doit rester
    # non-filtree (un `paths:` desermerait tag, light-cap, genre-signals et
    # lane-claim d'un seul geste).
    ".github/workflows/always-on-guards.yml": "porte les organes metadata des cinq gardes fusionnes (#13384)",
    # #14057 (Vague 2 tranche 1) : l'umbrella porte l'organe base-not-main
    # (lit baseRefName, metadonnee) -- c'est SA surface pull_request qui doit
    # rester non-filtree.
    # #28534 : l'umbrella fusionnee porte les organes de metadonnees ET les
    # cinq organes de body (qui lisent le tag `Grain:` du corps) -- sa
    # surface pull_request doit rester non filtree elle aussi.
    ".github/workflows/always-on-guards-edited.yml": "porte les organes de metadonnees et de body (body + base) (#28534)",
    ".github/workflows/variation-tag-guard.yml": "lit le tag Grain: du body",
    ".github/workflows/variation-light-genre.yml": "lit le tag Grain: du body",
    ".github/workflows/base-not-main-advisory.yml": "lit baseRefName (metadonnee)",
}


@pytest.mark.parametrize("wf,why", sorted(METADATA_DEPENDENT_GUARDS.items()))
def test_13232_metadata_dependent_guard_has_no_paths_filter(wf, why):
    import yaml

    path = _REPO_ROOT / wf
    if not path.exists():
        pytest.skip(f"{wf} absent de cette revision")
    doc = yaml.safe_load(io.open(path, encoding="utf-8")) or {}
    # `on` est parse en booleen True par le YAML 1.1 de PyYAML.
    triggers = doc.get("on", doc.get(True)) or {}
    pr = triggers.get("pull_request") or {}
    assert "paths" not in pr and "paths-ignore" not in pr, (
        f"{wf} porte un filtre de chemins alors que son verdict {why} : "
        "sa surface nominale est TOUTE PR, et un workflow saute par `paths:` "
        "ne poste aucun check-run. Reduire le fan-out par `types:` ou "
        "`concurrency`, jamais par `paths:`. Cf #13232."
    )


# --- #17713 : exemption `claude/*` + `Hors flotte` -------------------------
#
# Une session Claude Code cloud du mainteneur ouvre une PR sous le prefixe
# `claude/` et declare `Hors flotte` dans le body. `CLAUDE.md` ('A qui ce
# fichier s'adresse') exempte explicitement ces sessions du protocole de
# variation -- le garde Grain-tag doit donc laisser passer ces PR. Les DEUX
# conditions sont requises (un simple renommage de branche ne suffit pas,
# et un marqueur `Hors flotte` sans prefixe `claude/` n'exempte pas non plus
# -- une lane de la flotte ne peut pas sortir du protocole en usurpant le
# marqueur).


def test_17713_claude_head_with_hors_flote_is_exempt():
    """Branch `claude/*` + body `Hors flotte` -> required_pass True."""
    body = "Fix mineur.\n\n**Hors flotte** -- session cloud du mainteneur.\n"
    v = vtr.check(body, head_ref="claude/curious-river-1f")
    assert v["required_pass"] is True
    assert "17713" in v["reason"]


def test_17713_claude_head_without_hors_flote_still_blocked():
    """Branch `claude/*` sans marqueur body -> toujours bloque."""
    body = "Fix mineur. Pas de marqueur."
    v = vtr.check(body, head_ref="claude/curious-river-1f")
    assert v["required_pass"] is False


def test_17713_fleet_branch_with_hors_flote_still_blocked():
    """Branche de la flotte + body `Hors flotte` -> toujours bloque.

    Une lane de la flotte ne peut pas sortir du protocole de variation en
    usurpant le marqueur : seule la conjonction `claude/*` + `Hors flotte`
    exempte.
    """
    body = "Fix.\n\n**Hors flotte** -- tentative d'exemption par lane flotte."
    v = vtr.check(body, head_ref="fix/17713-fausse-exemption")
    assert v["required_pass"] is False


def test_17713_no_head_ref_blocks_even_with_hors_flote():
    """Sans head_ref (CLI legacy / appel depuis un autre job), le marqueur
    body seul n'exempte pas -- la garde reste fail-closed."""
    body = "Fix.\n\n**Hors flotte** -- mais sans head_ref."
    v = vtr.check(body)  # pas de head_ref
    assert v["required_pass"] is False


def test_17713_cli_head_ref_arg_propagates():
    """End-to-end CLI : --head-ref propage et l'exemption tient."""
    fixture = Path(__file__).resolve().parent / "_vtr_fixture_17713.md"
    fixture.write_text(
        "Fix.\n\n**Hors flotte** -- session cloud du mainteneur.\n",
        encoding="utf-8",
    )
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "scripts/ci/variation_tag_required.py",
                "--body-file",
                str(fixture),
                "--head-ref",
                "claude/curious-river-1f",
            ],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8",
            errors="replace",
        )
        assert proc.returncode == 0, (
            f"expected exit 0 (exempt), got {proc.returncode}; "
            f"stderr={proc.stderr!r}"
        )
        verdict = json.loads(proc.stdout)
        assert verdict["required_pass"] is True
        assert "17713" in verdict["reason"]
    finally:
        fixture.unlink(missing_ok=True)


# --- #23605 : exemption « TP relayée » (PR de TP relayée par l'enseignant) --
#
# Les groupes qui n'ouvrent pas leur PR eux-mêmes se font relayer par
# l'enseignant, depuis une branche de l'enseignant -- pas de préfixe
# contraignable, donc l'exemption tient sur la déclaration explicite du
# corps seule (option 1 de l'issue, tranchée au dispatch c2772). Avant
# elle, toute PR de TP relayée échouait l'organe PAR CONSTRUCTION (mesure
# #22969, job 122392394402 : « Grain tag absent » sur un body qui
# déclarait pourtant la convention en prose).


def test_23605_tp_relayee_declaration_is_exempt():
    """Body sans Grain qui déclare « PR de TP relayée » -> required_pass True.

    Le cas fondateur : le body de #22969 disait « Comme pour toute PR de TP,
    le tag Grain et les checklists internes ne s'appliquent pas » -- la
    convention existait en prose, pas dans le code.
    """
    body = (
        "TP1 MIS G01, rendu du groupe.\n\n"
        "Comme pour toute PR de TP relayée par l'enseignant, le tag Grain et "
        "les checklists internes ne s'appliquent pas.\n"
    )
    v = vtr.check(body)
    assert v["required_pass"] is True
    assert "23605" in v["reason"]
    assert v["tier"] is None
    assert v["lane"] is None


@pytest.mark.parametrize(
    "marker",
    [
        "TP relayée",  # canonique (la PR)
        "TP relayee",  # accent perdu (clavier/CI)
        "TP relayé",  # le rendu, masculin
        "TP relaye",  # les deux à la fois
        "PR de TP relayée",  # préfixe le plus naturel
    ],
)
def test_23605_variantes_orthographiques_exemptent(marker):
    """Les formes fléchies couvertes par `TP\\s+relay[eé]` exemptent toutes."""
    v = vtr.check(f"Rendu de {marker} par l'enseignant.\n")
    assert v["required_pass"] is True, f"marqueur {marker!r} devrait exempter"
    assert "23605" in v["reason"]


def test_23605_body_tp_sans_declaration_reste_bloque():
    """Un body de TP SANS la déclaration explicite reste bloqué.

    L'exemption est une DÉCLARATION, pas une détection du sujet : « rendu du
    TP1 du groupe G01 » seul n'exempte pas -- sinon tout body mentionnant un
    TP s'affranchirait du tag sans le dire.
    """
    body = "Rendu du TP1 du groupe G01. Aucune déclaration de relais.\n"
    v = vtr.check(body)
    assert v["required_pass"] is False
    assert "tag" in v["reason"].lower() or "grain" in v["reason"].lower()


def test_23605_marqueur_ne_casse_pas_un_body_tague():
    """Marqueur + Grain tag valides ensemble : la PR passe (l'exemption
    court-circuite avant le parse ; le verdict consommé est le même)."""
    body = (
        "Grain: MED/guard -- lane myia-po-2027:CoursIA\n\n"
        "Le body mentionne aussi une PR de TP relayée voisine (#22969).\n"
    )
    v = vtr.check(body)
    assert v["required_pass"] is True


def test_23605_cli_body_file_exempt_exit_zero():
    """End-to-end CLI : body-file « TP relayée » sans --head-ref -> exit 0.

    Le relais part d'une branche de l'enseignant : aucun argument de
    branche n'est requis, contrairement à #17713.
    """
    fixture = Path(__file__).resolve().parent / "_vtr_fixture_23605.md"
    fixture.write_text(
        "TP2 SYP G03 -- PR de TP relayée par l'enseignant.\n",
        encoding="utf-8",
    )
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "scripts/ci/variation_tag_required.py",
                "--body-file",
                str(fixture),
            ],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8",
            errors="replace",
        )
        assert proc.returncode == 0, (
            f"expected exit 0 (exempt TP relayée), got {proc.returncode}; "
            f"stderr={proc.stderr!r}"
        )
        verdict = json.loads(proc.stdout)
        assert verdict["required_pass"] is True
        assert "23605" in verdict["reason"]
    finally:
        fixture.unlink(missing_ok=True)


# --- l'exemption, INTERROGEABLE (fonction + CLI) ---------------------------
#
# L'advisory job du garde (`Grain tag advisory`, always-on-guards.yml) lit
# l'extracteur de tag et rien d'autre : il ne pose jamais la question de
# l'exemption. Mesure du 2026-12-18 : cinq PRs ouvertes `claude/*` dont le
# body declare `Hors flotte` portaient `variation-tag-missing`, alors que la
# moitie bloquante les exempte (`--head-ref` -> `required_pass: true`). Les
# deux moities du meme garde se contredisent sur le meme body.
#
# `exemption()` + `--exempt-only` sont le point de lecture UNIQUE de la
# regle : l'advisory job doit les consommer. Ces temoins pinnent l'API ET
# l'accord entre les deux moities -- ils echouent sur la revision precedente
# (ni `exemption()` ni `--exempt-only` n'existaient).


def test_exemption_17713_code_pour_session_cloud():
    """`claude/*` + `Hors flotte` -> code #17713."""
    exc = vtr.exemption(
        "Fix mineur.\n\n**Hors flotte** -- session cloud du mainteneur.\n",
        head_ref="claude/curious-river-1f",
    )
    assert exc is not None
    assert exc["code"] == "#17713"
    assert "17713" in exc["reason"]


def test_exemption_23605_code_pour_tp_relayee():
    """Body qui declare `TP relayée` -> code #23605, sans head_ref."""
    exc = vtr.exemption("Rendu de TP relayee par l'enseignant.\n")
    assert exc is not None
    assert exc["code"] == "#23605"


def test_exemption_none_sur_branche_de_flotte():
    """Branche de flotte + marqueur body -> AUCUNE exemption.

    Une lane de la flotte ne sort pas du protocole en usurpant le marqueur :
    seule la conjonction `claude/*` + `Hors flotte` exempte (#17713 point 1).
    """
    assert vtr.exemption(
        "Fix.\n\n**Hors flotte** -- tentative d'exemption par lane flotte.\n",
        head_ref="fix/17713-fausse-exemption",
    ) is None


def test_exemption_none_sans_marqueur():
    """`claude/*` sans marqueur body -> aucune exemption (fail-closed)."""
    assert vtr.exemption(
        "Fix mineur. Pas de marqueur.\n", head_ref="claude/curious-river-1f"
    ) is None


def test_exemption_none_sur_body_vide():
    """Body vide -> aucune exemption (l'exemption se lit dans le body)."""
    assert vtr.exemption("", head_ref="claude/x") is None
    assert vtr.exemption(None) is None


@pytest.mark.parametrize(
    "body,head_ref",
    [
        ("Grain: MED/guard -- lane myia-po-2023:CoursIA-2", None),
        ("Fix mineur.\n\n**Hors flotte** -- session cloud.\n", "claude/x"),
        ("Rendu de TP relayee par l'enseignant.\n", None),
        ("Fix.\n\n**Hors flotte** -- lane flotte.\n", "fix/y"),
        ("Corps vide", None),
    ],
)
def test_exemption_et_verdict_portent_le_meme_code(body, head_ref):
    """L'API d'exemption et le verdict de blocage ne peuvent pas diverger.

    Invariant : si une exemption s'applique, le verdict la cite (meme code) ;
    sinon le verdict ne cite aucun code d'exemption. C'est ce qui garantit
    que l'advisory job, qui consommera `--exempt-only`, verra exactement ce
    que voit la moitie bloquante.
    """
    exc = vtr.exemption(body, head_ref=head_ref)
    v = vtr.check(body, head_ref=head_ref)
    if exc is None:
        assert "#17713" not in v["reason"]
        assert "#23605" not in v["reason"]
    else:
        assert exc["code"] in v["reason"]
        assert v["required_pass"] is True


def test_cli_exempt_only_repond_exempt_true():
    """End-to-end : `--exempt-only` sur une PR hors flotte -> exempt true.

    Sortie 0 dans les deux cas : c'est une question, pas une porte.
    """
    fixture = Path(__file__).resolve().parent / "_vtr_fixture_exempt.md"
    fixture.write_text(
        "Hors flotte -- mission Astra, conversation B.\nLane: astra:CoursIA\n",
        encoding="utf-8",
    )
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "scripts/ci/variation_tag_required.py",
                "--body-file",
                str(fixture),
                "--head-ref",
                "claude/astra-closure-citations-diff",
                "--exempt-only",
            ],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8",
            errors="replace",
        )
        assert proc.returncode == 0, f"expected exit 0, got {proc.returncode}; stderr={proc.stderr!r}"
        payload = json.loads(proc.stdout)
        assert payload["exempt"] is True
        assert payload["code"] == "#17713"
    finally:
        fixture.unlink(missing_ok=True)


def test_cli_exempt_only_repond_exempt_false():
    """End-to-end : `--exempt-only` sur une PR de flotte sans marqueur.

    Le meme body qui BLOQUE en mode verdict passe ici par la question :
    `exempt: false`, exit 0. C'est la distinction qui manquait a
    l'advisory job.
    """
    fixture = Path(__file__).resolve().parent / "_vtr_fixture_notexempt.md"
    fixture.write_text("Grain: MED/guard -- lane myia-po-2023:CoursIA-2\n", encoding="utf-8")
    try:
        proc = subprocess.run(
            [
                sys.executable,
                "scripts/ci/variation_tag_required.py",
                "--body-file",
                str(fixture),
                "--head-ref",
                "feature/une-serie-de-flotte",
                "--exempt-only",
            ],
            capture_output=True,
            text=True,
            check=False,
            encoding="utf-8",
            errors="replace",
        )
        assert proc.returncode == 0, f"expected exit 0, got {proc.returncode}; stderr={proc.stderr!r}"
        payload = json.loads(proc.stdout)
        assert payload["exempt"] is False
        assert payload["code"] is None
    finally:
        fixture.unlink(missing_ok=True)


def test_cli_exempt_only_ne_donne_pas_le_verdict_de_blocage():
    """Le mode question ne degrade pas le mode porte.

    Meme body sans tag : `--exempt-only` sort 0 (question), le mode normal
    sort 1 (porte). Un appelant qui confusionnerait les deux verrait un
    garde redegrade en muet -- le test verrouille la separation.
    """
    proc = subprocess.run(
        [
            sys.executable,
            "scripts/ci/variation_tag_required.py",
            "--stdin",
            "--exempt-only",
        ],
        input="Juste du texte, aucun tag.\n",
        capture_output=True,
        text=True,
        check=False,
        encoding="utf-8",
        errors="replace",
    )
    assert proc.returncode == 0
    assert json.loads(proc.stdout)["exempt"] is False

    proc = subprocess.run(
        [sys.executable, "scripts/ci/variation_tag_required.py", "--stdin"],
        input="Juste du texte, aucun tag.\n",
        capture_output=True,
        text=True,
        check=False,
        encoding="utf-8",
        errors="replace",
    )
    assert proc.returncode == 1
