"""Tests de scripts/lean/lean_environment_index.py -- oracle exact (#31082).

Couvre la construction pure, sans Lean et sans lac : cle d'index, echappement
du chemin dans la sonde, lecture du vidage, manifeste, et les deux modes
lecture seule de la CLI. Le vidage reel est mesure a part, sur un lac
construit ; ces tests-ci n'invoquent ni `lake` ni `lean`.
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import lean_environment_index as organ  # noqa: E402


def _lake(tmp_path, toolchain="leanprover/lean4:v4.33.0",
          mathlib_rev="a" * 40, with_manifest=True):
    lake = tmp_path / "lake"
    lake.mkdir(exist_ok=True)
    if toolchain is not None:
        (lake / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    if with_manifest:
        (lake / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"name": "mathlib",
                                      "rev": mathlib_rev}]}),
            encoding="utf-8")
    return lake


def test_index_key_is_the_toolchain_and_revision_pair():
    key = organ.index_key("leanprover/lean4:v4.33.0", "a" * 40)
    assert key == "leanprover-lean4-v4.33.0__aaaaaaaaaaaa"
    assert organ.index_key(None, None) == "unknown-toolchain__local"
    # Un caractere interdit dans un nom de fichier ne fuit jamais dans la cle.
    assert "/" not in key and ":" not in key


def test_lake_key_reads_toolchain_and_pinned_mathlib(tmp_path):
    lake = _lake(tmp_path)
    assert organ.read_toolchain(lake) == "leanprover/lean4:v4.33.0"
    assert organ.read_mathlib_rev(lake) == "a" * 40
    assert organ.lake_key(lake) == "leanprover-lean4-v4.33.0__aaaaaaaaaaaa"


def test_lake_without_manifest_or_toolchain_is_named_not_crashing(tmp_path):
    lake = _lake(tmp_path, toolchain=None, with_manifest=False)
    assert organ.read_toolchain(lake) is None
    assert organ.read_mathlib_rev(lake) is None
    assert organ.lake_key(lake) == "unknown-toolchain__local"


def test_lean_string_literal_escapes_backslashes_and_quotes():
    literal = organ.lean_string_literal(r'D:\Dev\CoursIA\.lake\out.txt')
    assert literal == r'"D:\\Dev\\CoursIA\\.lake\\out.txt"'
    assert organ.lean_string_literal('a"b') == r'"a\"b"'


def test_probe_source_carries_the_output_path_and_writes_one_name_per_line():
    target = Path("D:/tmp/env_names.txt")
    source = organ.probe_source(target)
    # Path normalise en forme hote (antislashs) : la sonde porte la meme
    # chaine, echappee pour Lean.
    assert organ.lean_string_literal(str(target)) in source
    # Un nom par ligne, comme la mesure du 07/12 : la concatenation unique
    # depassait 590 s.
    assert 'out.putStr "\\n"' in source
    assert "env.constants" in source
    assert "import Mathlib" in source


def test_read_names_skips_the_header_and_reads_absent_as_empty(tmp_path):
    path = tmp_path / "names.txt"
    path.write_text("-- constants: 3\nNat.add_zero\nEq.refl\n\nFinset.mem_univ\n",
                    encoding="utf-8")
    assert organ.read_names(path) == {"Nat.add_zero", "Eq.refl", "Finset.mem_univ"}
    assert organ.read_names(tmp_path / "absent.txt") == set()


def test_build_index_writes_names_and_manifest_with_the_lake_key(tmp_path):
    lake = _lake(tmp_path)
    index_dir = tmp_path / "index"
    expected = organ.names_path(index_dir, organ.lake_key(lake))

    def runner(argv, cwd):
        # La sonde a bien ete lancee pour ce lac, par l'organe, avec le lac
        # comme cwd et le fichier de sortie attendu comme argument.
        assert cwd == lake
        assert str(Path(argv[0])).endswith("python.exe") or "python" in argv[0]
        assert "--cwd" in argv and str(lake) in argv
        assert argv[-1].endswith("probe.lean")
        expected.parent.mkdir(parents=True, exist_ok=True)
        expected.write_text("-- constants: 2\nNat.add_zero\nEq.refl\n",
                            encoding="utf-8")
        return {"exit_code": 0, "seconds": 1.5, "tail": ""}

    manifest = organ.build_index(lake, index_dir, runner=runner)
    assert manifest["key"] == organ.lake_key(lake)
    assert manifest["constants"] == 2
    assert manifest["names"] == 2
    assert manifest["complete"] is True
    assert manifest["exit_code"] == 0
    assert manifest["mathlib_rev"] == "a" * 40
    assert organ.read_names(expected) == {"Nat.add_zero", "Eq.refl"}
    # Le manifeste est ecrit, la sonde ne reste pas derriere elle.
    written = json.loads(organ.manifest_path(index_dir, manifest["key"])
                         .read_text(encoding="utf-8"))
    assert written["key"] == manifest["key"]
    assert not (expected.parent / "probe.lean").exists()


def test_build_index_reports_a_failed_run_instead_of_pretending(tmp_path):
    lake = _lake(tmp_path)
    index_dir = tmp_path / "index"
    manifest = organ.build_index(
        lake, index_dir,
        runner=lambda argv, cwd: {"exit_code": 7, "seconds": 0.1,
                                  "tail": "boom"})
    assert manifest["exit_code"] == 7
    assert manifest["constants"] == 0
    assert manifest["complete"] is False
    assert organ.read_names(Path(manifest["names_path"])) == set()


def test_dump_integrity_checks_the_artifact_not_the_exit_code(tmp_path):
    """Mesure fondatrice du 08/12 : `lean --run` rendait 1 apres avoir ecrit un
    vidage complet (run_cmd s'execute a l'elaboration, puis `--run` cherche un
    `main`). L'artefact est donc juge sur son compte, pas sur le code de sortie."""
    complete = tmp_path / "complete.txt"
    complete.write_text("-- constants: 2\nA.b\nC.d\n", encoding="utf-8")
    assert organ.dump_integrity(complete) == {
        "header": 2, "names": 2, "complete": True}
    truncated = tmp_path / "truncated.txt"
    truncated.write_text("-- constants: 3\nA.b\nC.d\n", encoding="utf-8")
    assert organ.dump_integrity(truncated)["complete"] is False
    foreign = tmp_path / "foreign.txt"
    foreign.write_text("A.b\nC.d\n", encoding="utf-8")
    assert organ.dump_integrity(foreign)["complete"] is False
    assert organ.dump_integrity(tmp_path / "absent.txt")["complete"] is False


def test_probe_is_elaborated_without_run(tmp_path):
    """`lake env lean <sonde>` (elaboration) et non `lean --run` : la sonde n'a
    pas de `main`, et `--run` sortait en 1 apres l'ecriture (08/12)."""
    argv = organ.build_argv(tmp_path, tmp_path / "probe.lean", 60, "t")
    assert argv[-4:] == ["lake", "env", "lean", str(tmp_path / "probe.lean")]


def test_cli_key_and_print_source_are_read_only(tmp_path):
    lake = _lake(tmp_path)
    assert organ.main(["--lake-root", str(lake), "--key"]) == 0
    assert organ.main(["--lake-root", str(lake), "--print-source",
                       "--out-dir", str(tmp_path / "idx")]) == 0
    assert not (tmp_path / "idx").exists()
    assert organ.main(["--lake-root", str(tmp_path / "absent")]) == 2
