#!/usr/bin/env python3
"""Tests for audit_nf185_axioms.py -- audit de l'artefact NF185 epingle.

Dual-mode: runnable directement ou sous pytest (auto-collecte par
scripts-tests.yml). Hors-ligne : aucun test ne touche le reseau -- les
fixtures reproduisent les deux formats d'inventaire d'axiomes publies par
l'amont, et le test bout-en-bout construit un cache local.

Couvre les cinq responsabilites de l'organe citees dans #27537 (jalon 2) :

1. le parseur du rapport `#print axioms` garde le premier element de la
   liste (une liste multi-lignes dont la premiere porte `propext`) ;
2. le parseur de `AXIOMS.txt` delimite les blocs par l'indentation : le
   nom de la declaration suivante n'est jamais avale comme une ancre ;
3. la confrontation a l'allow-list se fait avec la MEME normalisation que
   le gate `proof-integrity` (la decoration U+271D ne compte pas) ;
4. une ancre `native_decide` non whitelistee est signalee, une ancre
   whitelistee ne l'est pas ;
5. le compte `beyond` annonce par l'amont est confronte a la liste reellement
   presente, et l'ecart est signale ;
6. le mode `--build-log` lit un journal de build REEL : en-tetes de position,
   declarations attendues obligatoires, marqueur de fin de build, ancres non
   whitelistees, sorry (verdict `sorryAx` et avertissement), et la frontiere
   perimetre / rapporte.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from audit_nf185_axioms import (  # noqa: E402
    ARCHIVE,
    BUILD_COMPLETED,
    BUILD_EXPECTED,
    REPORT_PA,
    REPORT_THEOREM,
    REPO_ROOT,
    SORRY_WARNING,
    SUMS_FILE,
    UPSTREAM_REV,
    audit_declarations,
    audit_reported_blocks,
    build_report,
    build_report_from_log,
    is_kernel_decide,
    is_native_decide,
    main,
    parse_axioms_txt,
    parse_print_axioms,
    parse_sha256sums,
    sha256_bytes,
    strip_log_position,
)

# --- Fixtures -------------------------------------------------------------- #

# Format A : sortie de `#print axioms`. La premiere ligne porte deja le
# premier element (`propext`) : c'est le piege du sous-comptage.
THEOREM_REPORT = """\
'NFMachine185.halts_iff_nf_refutation' depends on axioms: [propext,
   Classical.choice,
   Quot.sound,
   P185.Phase.all_checked._native.native_decide.ax_1_1✝,
   P185.ArithmeticReturn.all_checked._native.native_decide.ax_1_1✝,
   P185.FiniteCarry.all_finite_carries._native.native_decide.ax_1_1✝,
   P185.CanonicalControl.checked._native.native_decide.ax_1_1✝,
   P185.CanonicalControl.positive_prefixes._native.native_decide.ax_1_1✝,
   P185.Control.cases_verified._native.native_decide.ax_1_1✝,
   P185.Control.coverage._native.native_decide.ax_1_1✝,
   P185.Source.complete_ordered_prefix_code._native.native_decide.ax_1_1✝,
   P185.Source.unique_conditional_halt._native.native_decide.ax_1_1✝,
   P185.Frame.all_targets._native.native_decide.ax_1_1✝,
   P185.Source.agreement._native.native_decide.ax_1_1✝]
"""

# Format B : inventaire par declaration. L'indentation delimite le bloc.
PA_REPORT = """\
Lean 4.35.0
Public entry file: NF185_PA.lean
Machine: ../NF185.tm
Machine SHA-256: 5504746071e10a0555754b55efc2da348ebfb1f8e8ab5bc7af474eaad81f60fe
Axioms reported for each compiled declaration.

  NF185PA.machine_transfer
      5 total, 2 beyond propext, Classical.choice and Quot.sound
      propext
      Classical.choice
      Quot.sound
      _private.FrozenSite0000.0.PA192.PhysicalModel.Frozen.decision0000._native.decide.ax_1_1
      _private.FrozenSite0672.0.PA192.PhysicalModel.Frozen.decision0672._native.decide.ax_1_1

  NF185PA.internal_consistency
      3 total, 0 beyond propext, Classical.choice and Quot.sound
      propext
      Classical.choice
      Quot.sound

  NF185PA.pa_independence
      4 total, 1 beyond propext, Classical.choice and Quot.sound
      propext
      Classical.choice
      Quot.sound
      P185.Phase.all_checked._native.native_decide.ax_1_1✝
"""


def _allow_names() -> list[str]:
    """Noms de l'allow-list de la famille, lus par l'organe du gate."""
    from allow_list import parse_allow

    path = REPO_ROOT / "scripts" / "lean" / "allow_axioms_nf185.txt"
    return parse_allow(f"@{path.as_posix()}", REPO_ROOT)


def _normalizer():
    from audit_nf185_axioms import load_normalizer

    return load_normalizer()


# --- 1. Parseur du rapport `#print axioms` --------------------------------- #

def test_print_axioms_keeps_first_element() -> None:
    entries = parse_print_axioms(THEOREM_REPORT)
    assert len(entries) == 1
    name, axioms = entries[0]
    assert name == "NFMachine185.halts_iff_nf_refutation"
    # 3 standard + 11 native_decide = 14 : le premier element (propext)
    # ne doit pas etre perdu, sinon le compte tombe a 13.
    assert len(axioms) == 14
    assert axioms[0] == "propext"
    assert "Classical.choice" in axioms
    assert "Quot.sound" in axioms


def test_print_axioms_single_line() -> None:
    text = "'foo.bar' depends on axioms: [propext]\n"
    entries = parse_print_axioms(text)
    assert entries == [("foo.bar", ["propext"])]


def test_print_axioms_empty_list() -> None:
    entries = parse_print_axioms("'foo.bar' depends on axioms: []\n")
    assert entries == [("foo.bar", [])]


def test_print_axioms_no_axioms_closes_the_entry() -> None:
    """`does not depend on any axioms` = liste VIDE, entree FERMEE.

    Defaut mesure sur le journal reel du 22/12 : sans cette cloture,
    l'entree restait ouverte et avalait les lignes de progression du build
    jusqu'au prochain `]` -- une declaration a zero axiome devenait une
    declaration a vingt faux « axiomes », dont `Built Batteries.Util.ProofWanted`.
    """
    entries = parse_print_axioms(
        "'A.no_axiom' does not depend on any axioms\n"
        "[12/34] Built SomeModule (1.2s)\n"
        "'B.some_axiom' depends on axioms: [propext]\n"
    )
    assert entries == [("A.no_axiom", []), ("B.some_axiom", ["propext"])]


# --- 2. Parseur de l'inventaire `AXIOMS.txt` ------------------------------ #

def test_axioms_txt_blocks_and_names() -> None:
    blocks = parse_axioms_txt(PA_REPORT)
    names = [block["declaration"] for block in blocks]
    assert names == [
        "NF185PA.machine_transfer",
        "NF185PA.internal_consistency",
        "NF185PA.pa_independence",
    ]
    transfer = blocks[0]
    assert transfer["total"] == 5
    assert transfer["beyond"] == 2
    # 3 standard + 2 ancres `decide` : le nom de la declaration suivante
    # ne doit pas avoir ete avale comme ancre.
    assert len(transfer["axioms"]) == 5


def test_axioms_txt_does_not_swallow_next_declaration() -> None:
    blocks = parse_axioms_txt(PA_REPORT)
    transfer = blocks[0]
    assert "NF185PA.internal_consistency" not in transfer["axioms"]
    assert all(a != "NF185PA.internal_consistency" for a in transfer["axioms"])


# --- 3. Coherence interne de l'inventaire ---------------------------------- #

def test_reported_blocks_coherent() -> None:
    report = audit_reported_blocks(parse_axioms_txt(PA_REPORT))
    assert all(not entry["incoherent"] for entry in report)
    transfer = report[0]
    assert transfer["total"] == 5
    assert transfer["beyond"] == 2
    assert transfer["non_standard_listed"] == 2
    assert transfer["decide_listed"] == 2
    assert transfer["native_decide_listed"] == 0


def test_reported_blocks_at_upstream_scale() -> None:
    """Le cas reel : 68 total / 65 beyond, 65 ancres FrozenSite listees."""
    anchors = "\n".join(
        f"      _private.FrozenSite{index:04d}.0.PA192.PhysicalModel.Frozen."
        f"decision{index:04d}._native.decide.ax_1_1"
        for index in range(65)
    )
    text = (
        "  NF185PA.machine_transfer\n"
        "      68 total, 65 beyond propext, Classical.choice and Quot.sound\n"
        "      propext\n"
        "      Classical.choice\n"
        "      Quot.sound\n"
        f"{anchors}\n"
    )
    report = audit_reported_blocks(parse_axioms_txt(text))
    assert len(report) == 1
    assert report[0]["incoherent"] == []
    assert report[0]["total"] == 68
    assert report[0]["beyond"] == 65
    assert report[0]["decide_listed"] == 65


def test_reported_blocks_detects_count_mismatch() -> None:
    text = PA_REPORT.replace("4 total, 1 beyond", "4 total, 2 beyond")
    report = audit_reported_blocks(parse_axioms_txt(text))
    assert any(entry["incoherent"] for entry in report), \
        "un compte 'beyond' faux doit etre signale"


# --- 4. Classification des familles de reducteurs -------------------------- #

def test_native_decide_vs_kernel_decide() -> None:
    native = "P185.Phase.all_checked._native.native_decide.ax_1_1✝"
    kernel = "_private.FrozenSite0000.0.PA192.PhysicalModel.Frozen.decision0000._native.decide.ax_1_1"
    assert is_native_decide(native)
    assert not is_kernel_decide(native)
    assert is_kernel_decide(kernel)
    assert not is_native_decide(kernel)


# --- 5. Confrontation a l'allow-list -------------------------------------- #

def test_allow_list_is_the_one_of_the_repo() -> None:
    names = _allow_names()
    assert len(names) == 11, "la liste blanche nommee doit comporter 11 ancres"
    assert all(name.startswith("P185.") for name in names)


def test_whitelisted_anchors_are_not_flagged() -> None:
    normalize = _normalizer()
    entries = parse_print_axioms(THEOREM_REPORT)
    report = audit_declarations(entries, _allow_names(), normalize)
    assert len(report) == 1
    assert report[0]["native_decide_non_whitelistees"] == []
    assert len(report[0]["native_decide"]) == 11


def test_non_whitelisted_anchor_is_flagged() -> None:
    normalize = _normalizer()
    entries = parse_print_axioms(
        "'x.y' depends on axioms: [P185.Phase.all_checked._native.native_decide.ax_1_1✝]\n"
    )
    report = audit_declarations(entries, [], normalize)
    assert len(report[0]["native_decide_non_whitelistees"]) == 1


def test_decoration_is_normalized_not_compared_raw() -> None:
    """La decoration U+271D ne doit pas changer le verdict."""
    normalize = _normalizer()
    entries = parse_print_axioms(
        "'x.y' depends on axioms: [P185.Phase.all_checked._native.native_decide.ax_1_1✝]\n"
    )
    allowed = ["P185.Phase.all_checked._native.native_decide.ax_1_1"]
    report = audit_declarations(entries, allowed, normalize)
    assert report[0]["native_decide_non_whitelistees"] == []


def test_sorry_ax_is_reported() -> None:
    normalize = _normalizer()
    entries = parse_print_axioms("'x.y' depends on axioms: [sorryAx]\n")
    report = audit_declarations(entries, [], normalize)
    assert report[0]["sorryAx"] == ["sorryAx"]


# --- 6. Sommes publiees ---------------------------------------------------- #

def test_parse_sha256sums_ignores_comments() -> None:
    text = "# somme publiee\nabc123  NF185_PA_verification.tar.xz\n"
    sums = parse_sha256sums(text)
    assert sums == {"NF185_PA_verification.tar.xz": "abc123"}


def test_sha256_bytes_is_stable() -> None:
    assert sha256_bytes(b"") == (
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    )


# --- 7. Bout-en-bout hors-ligne (cache local) ------------------------------ #

def _fill_cache(cache_dir: Path, digest: str) -> None:
    """Ecrit dans le cache local les quatre fichiers amont, hors-ligne."""
    cache_dir.mkdir(parents=True, exist_ok=True)
    for path, payload in (
        (REPORT_THEOREM, THEOREM_REPORT.encode("utf-8")),
        (REPORT_PA, PA_REPORT.encode("utf-8")),
        (SUMS_FILE, f"{digest}  {ARCHIVE.rsplit('/', 1)[-1]}\n".encode("utf-8")),
        (ARCHIVE, b"contenu arbitraire de l'archive"),
    ):
        name = path.replace("/", "__") + f".{UPSTREAM_REV}"
        (cache_dir / name).write_bytes(payload)


def test_build_report_offline_conforme(tmp_path: Path) -> None:
    cache = tmp_path / "cache"
    payload = b"contenu arbitraire de l'archive"
    _fill_cache(cache, sha256_bytes(payload))
    report = build_report(
        "wlad-svennik/notes", UPSTREAM_REV, cache, True,
        REPO_ROOT / "scripts" / "lean" / "allow_axioms_nf185.txt",
    )
    assert report["conforme"] is True
    assert report["archive"]["digest_ok"] is True
    perimeter = report["perimetre"]["declarations"][0]
    assert perimeter["total"] == 14
    assert perimeter["native_decide_non_whitelistees"] == []


def test_build_report_offline_detects_digest_mismatch(tmp_path: Path) -> None:
    cache = tmp_path / "cache"
    _fill_cache(cache, "0" * 64)
    report = build_report(
        "wlad-svennik/notes", UPSTREAM_REV, cache, True,
        REPO_ROOT / "scripts" / "lean" / "allow_axioms_nf185.txt",
    )
    assert report["conforme"] is False
    assert any("empreinte" in problem for problem in report["perimetre"]["problems"])


def test_build_report_offline_detects_unlisted_anchor(tmp_path: Path) -> None:
    cache = tmp_path / "cache"
    payload = b"contenu arbitraire de l'archive"
    _fill_cache(cache, sha256_bytes(payload))
    # Une allow-list vide (fichier temporaire) laisse passer aucune ancre.
    empty_allow = tmp_path / "allow.txt"
    empty_allow.write_text("# vide\n", encoding="utf-8")
    report = build_report(
        "wlad-svennik/notes", UPSTREAM_REV, cache, True, empty_allow,
    )
    assert report["conforme"] is False
    assert any("non whitelistee" in problem for problem in report["perimetre"]["problems"])


# --- 8. Mode `--build-log` : audit d'un build REEL -------------------------- #
#
# Ancres sur le journal REEL du build natif du lac nf_bb_lean (22/12, 4625
# lignes, 3409 taches) : prefixe `info: chemin:l:c: `, listes d'axiomes qui
# debordent sur des lignes sans prefixe, avertissement de linter au milieu,
# second verdict abrege (une seule ancre native_decide : assez pour mesurer),
# verdict sans axiome, fin `Build completed successfully (N jobs).`.
#
# Fuites du journal reel que ces fixtures doivent continuer d'attraper :
#   - `rpartition(": ")` coupait sur le `: ` de `axioms: [` : aucun verdict lu ;
#   - une entree `does not depend` ouverte avalait les lignes de build.

AXIOMS_11 = [
    "P185.Phase.all_checked",
    "P185.ArithmeticReturn.all_checked",
    "P185.FiniteCarry.all_finite_carries",
    "P185.CanonicalControl.checked",
    "P185.CanonicalControl.positive_prefixes",
    "P185.Control.cases_verified",
    "P185.Control.coverage",
    "P185.Source.complete_ordered_prefix_code",
    "P185.Source.unique_conditional_halt",
    "P185.Frame.all_targets",
    "P185.Source.agreement",
]
DECORATION = "\u271d"


def _anchors(names):
    return [f"{name}._native.native_decide.ax_1_1{DECORATION}" for name in names]


def _verdict(path, name, anchors, line=11):
    """Un verdict tel que Lake l'imprime (liste coupee apres `propext,`)."""
    head = f"info: {path}:{line}:0: '{name}' depends on axioms: [propext,"
    body = [" Classical.choice,", " Quot.sound,"]
    body += [f" {anchor}," for anchor in anchors[:-1]] + [f" {anchors[-1]}]"]
    return chr(10).join([head] + body)


BUILD_LOG_OK = chr(10).join([
    "info: .lake/upstream/nf185/src/DominatedImplication.lean:302:0: "
    "'SetTheory.BusyBeaver.ZFC.DominatedImplication.s' does not depend on any axioms",
    "\u2714 [126/250] Built SourceFields (620ms)",
    _verdict(".lake/upstream/nf185/src/NF185Exact.lean",
             "NFMachine185.halts_iff_nf_refutation", _anchors(AXIOMS_11), line=11),
    "warning: .lake/upstream/nf185/src/NumericalLogic.lean:150:27: "
    "`if_pos` has been deprecated: Use `ite_eq_left` instead",
    "\u2714 [140/150] Built Batteries.Lean.Expr (26s)",
    _verdict("NfBb185.lean", "NfBb185.witness_halts_iff_nf_refutation",
             _anchors(AXIOMS_11[:1]), line=38),
    "Build completed successfully (3409 jobs).",
    "",
])


def _log_report(text: str):
    return build_report_from_log(text, _allow_names(), _normalizer(), list(BUILD_EXPECTED))


def test_strip_log_position_cuts_on_the_position_not_on_axioms_colon() -> None:
    """Defaut mesure le 22/12 : la coupure par la droite prenait `axioms: [`."""
    line = ("info: .lake/upstream/nf185/src/NF185Exact.lean:11:0: "
            "'NFMachine185.halts_iff_nf_refutation' depends on axioms: [propext]")
    assert strip_log_position(line) == (
        "'NFMachine185.halts_iff_nf_refutation' depends on axioms: [propext]")


def test_strip_log_position_accepts_drive_letters_and_tagged_severity() -> None:
    assert strip_log_position(
        "error(lean.unknownIdentifier): D:\\Dev\\nf_bb_lean\\NfBb185.lean:38:0: "
        "'NfBb185.witness_halts_iff_nf_refutation' does not depend on any axioms"
    ) == "'NfBb185.witness_halts_iff_nf_refutation' does not depend on any axioms"
    assert strip_log_position(
        "info: NfBb185.lean:38:0: 'NfBb185.w' depends on axioms: [propext]"
    ) == "'NfBb185.w' depends on axioms: [propext]"


def test_strip_log_position_leaves_non_verdicts_untouched() -> None:
    """Un message d'erreur commencant par une quote n'ouvre jamais d'entree."""
    lines = [
        "warning: src/Foo.lean:1:0: unused variable `x`",
        "error: src/Foo.lean:2:0: unknown constant 'foo.bar'",
        "\u2714 [12/34] Built SomeModule (1.2s)",
    ]
    assert strip_log_position(chr(10).join(lines)) == chr(10).join(lines)


def test_build_expected_are_the_pins_of_the_manifest() -> None:
    """Une seule source pour les noms : l'entree `nf-bb-185` de `ci_lakes.json`."""
    import json

    manifest = json.loads(
        (REPO_ROOT / "scripts" / "lean" / "ci_lakes.json").read_text(encoding="utf-8"))
    lakes = manifest["lakes"] if isinstance(manifest, dict) else manifest
    entry = [lake for lake in lakes if lake.get("lake") == "nf-bb-185"]
    assert len(entry) == 1
    assert entry[0]["axiom-declarations"].split(",") == list(BUILD_EXPECTED)


def test_build_log_conforme_on_real_shapes() -> None:
    report = _log_report(BUILD_LOG_OK)
    assert report["source"] == "build-log"
    assert report["build_completed"] is True
    assert report["sorry_warnings"] == 0
    assert report["problems"] == []
    assert report["conforme"] is True
    declarations = report["perimetre"]["declarations"]
    assert [entry["declaration"] for entry in declarations] == list(BUILD_EXPECTED)
    theorem = declarations[0]
    assert theorem["total"] == 14
    assert theorem["standard"] == ["propext", "Classical.choice", "Quot.sound"]
    # Les 11 ancres, dans l'ordre du journal, decoration comprise.
    assert theorem["native_decide"] == _anchors(AXIOMS_11)
    assert theorem["native_decide_non_whitelistees"] == []
    assert declarations[1]["total"] == 4
    # Le verdict sans axiomes est lu, ferme, et n'a rien avale.
    others = {e["declaration"]: e for e in report["rapporte_hors_perimetre"]["declarations"]}
    assert others["SetTheory.BusyBeaver.ZFC.DominatedImplication.s"]["total"] == 0
    assert report["rapporte_hors_perimetre"]["problems"] == []


def test_build_log_missing_expected_declaration_is_non_conforme() -> None:
    """Un journal muet sur le theoreme n'est JAMAIS conforme par vacuite."""
    text = BUILD_LOG_OK.replace(
        "'NFMachine185.halts_iff_nf_refutation' depends on axioms: [propext,",
        "'NFMachine185.other' depends on axioms: [propext,")
    report = _log_report(text)
    assert report["conforme"] is False
    assert report["problems"] == [
        "declaration attendue absente du journal : NFMachine185.halts_iff_nf_refutation"]


def test_build_log_empty_log_is_non_conforme() -> None:
    report = _log_report("")
    assert report["conforme"] is False
    assert sum("declaration attendue absente" in p for p in report["problems"]) == 2
    assert any("fin de build reussie" in p for p in report["problems"])


def test_build_log_without_success_marker_is_non_conforme() -> None:
    """Build rouge ou journal tronque : pas d'audit propre."""
    report = _log_report(BUILD_LOG_OK.replace("Build completed successfully", "error: build failed"))
    assert report["build_completed"] is False
    assert report["conforme"] is False
    assert any("fin de build reussie" in p for p in report["problems"])


def test_build_log_unlisted_anchor_is_non_conforme() -> None:
    text = BUILD_LOG_OK.replace("P185.Source.agreement._native", "P185.Source.agreement_extra._native", 1)
    report = _log_report(text)
    assert report["conforme"] is False
    assert report["problems"] == [
        "NFMachine185.halts_iff_nf_refutation : ancre native_decide non whitelistee : "
        "P185.Source.agreement_extra._native.native_decide.ax_1_1" + DECORATION]


def test_build_log_sorry_ax_in_a_pin_is_non_conforme() -> None:
    report = _log_report(BUILD_LOG_OK.replace("[propext,", "[propext, sorryAx,", 1))
    assert report["conforme"] is False
    assert report["problems"] == [
        "NFMachine185.halts_iff_nf_refutation : sorryAx present : sorryAx"]


def test_build_log_sorry_ax_outside_the_pins_is_non_conforme() -> None:
    """Le sorry n'a aucune ambiguite de nom : il gate aussi hors perimetre."""
    text = BUILD_LOG_OK.replace(
        "Build completed successfully",
        "info: src/Other.lean:1:0: 'Other.Module.some_theorem' depends on axioms: [sorryAx]" + chr(10) + ""
        "Build completed successfully")
    report = _log_report(text)
    assert report["conforme"] is False
    assert report["problems"] == ["Other.Module.some_theorem : sorryAx present : sorryAx"]


def test_build_log_sorry_warning_is_non_conforme() -> None:
    """Meme sans `#print axioms`, un `sorry` elabore par le build gate."""
    text = BUILD_LOG_OK.replace(
        "Build completed successfully",
        f"warning: src/X.lean:1:0: {SORRY_WARNING}" + chr(10) + "Build completed successfully")
    report = _log_report(text)
    assert report["sorry_warnings"] == 1
    assert report["conforme"] is False
    assert any(SORRY_WARNING in p for p in report["problems"])


def test_build_log_other_declarations_are_reported_not_gated() -> None:
    """Les ancres relatives ou privees des autres verdicts ne font pas de faux rouge.

    L'amont eparpille des `#print axioms` sous ses namespaces : ancres
    RELATIVES (`unique_conditional_halt._native...`) et privees mangelees
    (`_private.<Module>.0.P185...`). La normalisation du gate ne les etend
    pas : rapportees, jamais gatees.
    """
    text = BUILD_LOG_OK.replace(
        "Build completed successfully",
        "info: .lake/upstream/nf185/src/P185MachineSourceBounds.lean:27:0: "
        "'P185.Source.unique_conditional_halt' depends on axioms: "
        "[unique_conditional_halt._native.native_decide.ax_1_1]" + chr(10) + ""
        "info: .lake/upstream/nf185/src/P185PhaseFinite.lean:9:0: "
        "'P185.Phase.all_checked' depends on axioms: [propext," + chr(10) + ""
        " _private.P185PhaseFinite.0.P185.Phase.all_checked._native.native_decide.ax_1_1]" + chr(10) + ""
        "Build completed successfully")
    report = _log_report(text)
    assert report["conforme"] is True, report["problems"]
    reported = report["rapporte_hors_perimetre"]
    assert len(reported["declarations"]) == 3
    assert len(reported["problems"]) == 2
    assert all("non whitelistee" in p for p in reported["problems"])


def test_build_log_duplicate_verdicts_are_read_once() -> None:
    """Lake rejoue le journal cache d'un module : la premiere occurrence fait foi."""
    doubled = BUILD_LOG_OK.replace(
        "Build completed successfully", BUILD_LOG_OK + "Build completed successfully")
    report = _log_report(doubled)
    assert report["conforme"] is True, report["problems"]
    assert len(report["perimetre"]["declarations"]) == 2


def test_build_log_cli_exit_codes(tmp_path: Path) -> None:
    log = tmp_path / "build.log"
    log.write_text(BUILD_LOG_OK, encoding="utf-8")
    assert main(["--build-log", str(log)]) == 0
    log.write_text("", encoding="utf-8")
    assert main(["--build-log", str(log)]) == 1
    assert main(["--build-log", str(tmp_path / "absent.log")]) == 2


if __name__ == "__main__":
    import inspect
    import tempfile

    failures = 0
    for name, function in sorted(globals().items()):
        if not name.startswith("test_") or not callable(function):
            continue
        wants_tmp = "tmp_path" in inspect.signature(function).parameters
        try:
            if wants_tmp:
                with tempfile.TemporaryDirectory() as tmp:
                    function(Path(tmp))
            else:
                function()
        except AssertionError as exc:
            failures += 1
            print(f"FAIL {name}: {exc}")
    print(f"terminé : {failures} échec(s)")
    sys.exit(1 if failures else 0)
