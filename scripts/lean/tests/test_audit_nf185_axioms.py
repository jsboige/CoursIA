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
   presente, et l'ecart est signale.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from audit_nf185_axioms import (  # noqa: E402
    ARCHIVE,
    REPORT_PA,
    REPORT_THEOREM,
    REPO_ROOT,
    SUMS_FILE,
    UPSTREAM_REV,
    audit_declarations,
    audit_reported_blocks,
    build_report,
    is_kernel_decide,
    is_native_decide,
    parse_axioms_txt,
    parse_print_axioms,
    parse_sha256sums,
    sha256_bytes,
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
