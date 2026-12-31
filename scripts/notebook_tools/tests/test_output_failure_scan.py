"""Tests de la couche pure de balayage des echecs de sortie (#26364, T7).

Pinnent le contrat du module ``output_failure_scan.py`` extrait de l'organe
``check_output_failure_text.py`` : comportement de chaque predicate, purete
verifiee sur l'arbre syntaxique (aucune lecture de fichier, aucun appel reseau,
aucune ecriture, aucune sortie, aucune horloge, aucun print), et garantie que
l'organe ne redefinit aucune fonction deplacee et continue de les exposer.
"""
import ast
import sys
from pathlib import Path

TOOLS_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(TOOLS_DIR))

import check_output_failure_text as organ
import output_failure_scan as mod

MODULE_PATH = TOOLS_DIR / "output_failure_scan.py"
ORGAN_PATH = TOOLS_DIR / "check_output_failure_text.py"

MOVED_FUNCTIONS = {
    "scan",
    "_declared_fallback",
    "_preserves_base_render",
    "capability_downgrades",
    "_substantial_output",
    "metadata_texts",
    "output_texts",
    "_cell_output_text",
    "_base_cell_for",
    "_sample_location",
    "_in_fallback",
    "_is_trace_line",
    "_capability_values",
    "_is_degraded_hint",
    "_is_program_literal",
    "_path_probe",
    "_cell_source",
    "_witness_count",
}

MOVED_CONSTANTS = {
    "BS",
    "DEGRADED_HINT_PATTERNS",
    "TOOL_FAILURE_PATTERNS",
    "BENIGN_BANNERS",
    "MACHINE_PATH_PATTERNS",
    "_WEB_URL",
    "CAPABILITY_VALUE_RE",
    "CAPABILITY_ORDER",
    "CAPABILITY_WITNESS_PATTERNS",
    "_TRACE_LINE_MARKERS",
    "SKIP_MARK",
    "PRIVATE_ADDRESS_RE",
}

GPU_SRC = "print(info)\nprint(f'VRAM utilisee : {v:.2f} GB')"
GPU_OUT = "Device : cuda\nVRAM utilisee : 0.64 GB"
CPU_OUT = "Device : cpu"


def _stream(text):
    return {"output_type": "stream", "name": "stdout", "text": text}


def _cell(source="", outputs=None, cid=None, metadata=None, cell_type="code"):
    cell = {"cell_type": cell_type, "source": source,
            "outputs": list(outputs or []), "metadata": dict(metadata or {})}
    if cid is not None:
        cell["id"] = cid
    return cell


def _nb(*cells, metadata=None):
    return {"cells": list(cells), "metadata": dict(metadata or {}),
            "nbformat": 4, "nbformat_minor": 5}


# --- comportement du balayage ----------------------------------------------

def test_scan_classifies_hard_failure_and_machine_path():
    out = _stream("graphviz.backend.ExecutableNotFound\n/home/alice/CoursIA/x")
    got = mod.scan(_nb(_cell("print(x)", [out])))
    assert got["TOOL_FAILURE"]
    assert got["MACHINE_PATH"]


def test_scan_declared_fallback_is_exempted_when_source_declares_it():
    src = "print('[SKIP] LeanDojo non disponible')"
    head = _nb(_cell(src, [_stream("[SKIP] LeanDojo non disponible")]))
    got = mod.scan(head)
    assert got["TOOL_FAILURE"] == []
    assert got["DECLARED_FALLBACK"]


def test_scan_undeclared_soft_motif_stays_tool_failure():
    got = mod.scan(_nb(_cell("print(result)", [_stream("Graphviz non disponible")])))
    assert got["TOOL_FAILURE"]
    assert got["DECLARED_FALLBACK"] == []


def test_scan_banner_replacing_base_render_stays_tool_failure():
    base = _nb(_cell(GPU_SRC, [
        {"output_type": "display_data",
         "data": {"image/svg+xml": "<svg/>", "text/plain": "<Figure>"}},
        _stream("info"),
    ], cid="c1"))
    head = _nb(_cell("print('[SKIP] non disponible')",
                     [_stream("[SKIP] non disponible")], cid="c1"))
    got = mod.scan(head, base_nb=base)
    assert got["TOOL_FAILURE"]
    assert got["DECLARED_FALLBACK"] == []


def test_scan_program_literal_and_trace_line_are_distinguished():
    literal = _stream("Cible: '/home/alice/CoursIA/x'")
    trace = _stream('File "/home/alice/CoursIA/x", line 3')
    got = mod.scan(_nb(_cell("print(x)", [literal, trace])))
    assert len(got["PROGRAM_LITERAL"]) == 1
    assert len(got["MACHINE_PATH"]) == 1


def test_scan_web_url_silent_but_local_server_and_file_url_fire():
    web = _stream("https://www.ccs.neu.edu/home/alice/doc.pdf")
    local = _stream("http://localhost:8765/home/alice/x")
    file_url = _stream("file:///home/alice/CoursIA/x")
    assert mod.scan(_nb(_cell("print(x)", [web])))["MACHINE_PATH"] == []
    assert mod.scan(_nb(_cell("print(x)", [local])))["MACHINE_PATH"]
    assert mod.scan(_nb(_cell("print(x)", [file_url])))["MACHINE_PATH"]


def test_scan_metadata_document_and_cell_locations():
    nb = _nb(_cell("print(x)", metadata={"chemin": "/Users/alice/CoursIA/x"}),
             metadata={"path": "/home/alice/CoursIA/a.ipynb"})
    locs = [loc for loc, _ in mod.scan(nb)["MACHINE_PATH"]]
    assert "doc:path" in locs
    assert "cell[0]:chemin" in locs


def test_scan_ignores_markdown_and_empty_notebook():
    md = _nb(_cell("graphviz non disponible", cell_type="markdown"))
    assert mod.scan(md)["TOOL_FAILURE"] == []
    assert mod.scan(None) == {"TOOL_FAILURE": [], "MACHINE_PATH": [],
                              "DECLARED_FALLBACK": [], "PROGRAM_LITERAL": [],
                              "PRIVATE_ADDRESS": []}


# --- #33244: adresse privee, source et sortie ------------------------------

def test_private_address_fires_on_source_default_and_httpx_output():
    src = "vllm_base = os.environ.get('VLLM_BASE_URL') or \"http://192.168.1.10:5002/v1\""
    out = _stream('INFO:httpx:HTTP Request: POST http://192.168.1.10:5002/v1/'
                  'chat/completions "HTTP/1.1 200 OK"')
    got = mod.scan(_nb(_cell(src, [out])))
    assert [m for _, m in got["PRIVATE_ADDRESS"]] == [
        "192.168.1.10", "192.168.1.10"]


def test_private_address_scans_markdown_prose():
    md = _nb(_cell("l'hote (hote-exemple -> 192.168.1.11) se resolut",
                   cell_type="markdown"))
    assert len(mod.scan(md)["PRIVATE_ADDRESS"]) == 1


def test_private_address_covers_172_and_10_with_port_or_path():
    for line in ("http://172.20.3.4:5000", "http://172.31.255.255:443",
                 "http://10.2.3.4:8000", "http://10.2.3.4/v1"):
        assert mod.scan(_nb(_cell("print(x)", [_stream(line)])))["PRIVATE_ADDRESS"], line


def test_private_address_exempts_docker_internal_and_version_strings():
    for line in ("http://172.17.0.1:2375", "http://172.18.2.3:2375",
                 "http://192.168.112.5:2375",
                 "warning: Version=10.0.0.0, Culture=neutral",
                 # borne documentee : 10. nu, sans port ni chemin.
                 "hote 10.0.0.5 dans le reseau",
                 "adresse publique 8.8.8.8:53",
                 "http://172.32.0.1:5000"):
        assert mod.scan(_nb(_cell("print(x)", [_stream(line)])))["PRIVATE_ADDRESS"] == [], line


# --- iterateurs et vues textuelles -----------------------------------------

def test_output_texts_covers_stream_plain_result_and_traceback():
    nb = _nb(
        _cell("print(x)", [
            _stream(["a", "b"]),
            {"output_type": "execute_result", "data": {"text/plain": ["r1", "r2"]}},
            {"output_type": "display_data", "data": {"text/plain": "d", "text/html": "<b>x</b>"}},
            {"output_type": "error", "traceback": ["t1", "t2"]},
        ]),
        _cell("markdown", [_stream("ignore")], cell_type="markdown"),
    )
    assert list(mod.output_texts(nb)) == [(0, "ab"), (0, "r1r2"), (0, "d"),
                                          (0, "t1\nt2")]


def test_metadata_texts_yields_document_then_cell_strings():
    nb = _nb(_cell("x", metadata={"k": "v", "n": 3}),
             metadata={"a": "doc", "vide": "", "n": 1})
    assert list(mod.metadata_texts(nb)) == [("doc:a", "doc"),
                                            ("cell[0]:k", "v")]


def test_cell_output_text_and_cell_source():
    cell = _cell(["print(", "x)"], [_stream("out"), _stream("out2")])
    assert mod._cell_output_text(cell) == "out\nout2"
    assert mod._cell_source(cell) == "print(x)"


# --- capacite et predicats d'aides -----------------------------------------

def test_capability_downgrades_needs_both_halves():
    got = mod.capability_downgrades(_nb(_cell(GPU_SRC, [_stream(GPU_OUT)])),
                                    _nb(_cell(GPU_SRC, [_stream(CPU_OUT)])))
    assert len(got) == 1
    assert got[0]["base"] == "cuda" and got[0]["head"] == "cpu"
    assert mod.capability_downgrades(
        _nb(_cell(GPU_SRC, [_stream(GPU_OUT)])),
        _nb(_cell(GPU_SRC, [_stream(GPU_OUT)]))) == []
    assert mod.capability_downgrades(
        _nb(_cell(GPU_SRC, [_stream(CPU_OUT)])),
        _nb(_cell(GPU_SRC, [_stream(GPU_OUT)]))) == []
    assert mod.capability_downgrades(
        _nb(_cell(GPU_SRC, [_stream(GPU_OUT)])),
        _nb(_cell(GPU_SRC + "\nprint('cpu')", [_stream(CPU_OUT)]))) == []


def test_capability_values_and_witness_count():
    assert mod._capability_values("Device : cuda:0\nDevice = CPU") == {"cuda", "cpu"}
    assert mod._witness_count("VRAM utilisee : 0.64 GB") == 1
    assert mod._witness_count("rien") == 0


def test_substantial_output_and_in_fallback():
    banner = _cell("x", [_stream("Graphviz non disponible : saute")])
    info = _cell("x", [_stream("Graphviz non disponible\nligne utile")])
    image = _cell("x", [{"output_type": "display_data",
                         "data": {"image/png": "abc"}}])
    assert mod._substantial_output(banner) is False
    assert mod._substantial_output(info) is True
    assert mod._substantial_output(image) is True
    assert mod._in_fallback(banner) is True
    assert mod._in_fallback(info) is True
    assert mod._in_fallback(image) is False


def test_base_cell_for_matches_by_id_only():
    base = _nb(_cell("a", cid="c1"), _cell("b"))
    assert mod._base_cell_for(base, {"id": "c1"})["source"] == "a"
    assert mod._base_cell_for(base, {"id": "absent"}) is None
    assert mod._base_cell_for(base, {}) is None
    assert mod._base_cell_for(None, {"id": "c1"}) is None


def test_preserves_base_render_mime_and_banner_rules():
    base = _cell("x", [{"output_type": "display_data",
                        "data": {"image/svg+xml": "<svg/>"}}])
    head_same = _cell("x", [{"output_type": "display_data",
                             "data": {"image/svg+xml": "<svg/>"}},
                            _stream("info")])
    head_lost = _cell("x", [_stream("banniere")])
    assert mod._preserves_base_render(base, head_same, "banniere") is True
    assert mod._preserves_base_render(base, head_lost, "banniere") is False
    base_banner = _cell("x", [_stream("banniere")])
    head_banner = _cell("x", [_stream("banniere")])
    assert mod._preserves_base_render(base_banner, head_banner, "banniere") is True


def test_declared_fallback_literal_and_skip_anchor():
    src = "print('[SKIP] Outil non disponible')"
    assert mod._declared_fallback(_nb(_cell(src)), 0,
                                  "[SKIP] Outil non disponible",
                                  "non disponible") is True
    interp = "print(f'[SKIP] {e}')"
    assert mod._declared_fallback(_nb(_cell(interp)), 0,
                                  "[SKIP] panne", "non disponible") is True
    assert mod._declared_fallback(_nb(_cell("print(x)")), 0,
                                  "non disponible", "non disponible") is False


def test_sample_location_and_path_probe():
    assert mod._sample_location(0) == "cell[0]"
    assert mod._sample_location("doc:path") == "doc:path"
    assert mod._sample_location("cell[3]:papermill") == "cell[3]:papermill"
    assert "/home/alice/" not in mod._path_probe("https://x.org/home/alice/a")
    assert "/home/alice/" in mod._path_probe("http://localhost/home/alice/a")


def test_program_literal_and_trace_line_predicates():
    probe = "x '/home/alice/y'"
    start = probe.index("/home")
    assert mod._is_program_literal(probe, start, start + 14) is True
    assert mod._is_program_literal("x /home/alice/y", 2, 16) is False
    assert mod._is_trace_line('File "/home/alice/y", line 1', 8) is True
    assert mod._is_trace_line("Serving from /home/alice/y", 13) is False
    assert mod._is_trace_line("ValueError: /home/alice/y", 12) is True


def test_is_degraded_hint_recognises_only_soft_motifs():
    assert mod._is_degraded_hint("non disponible") is True
    assert mod._is_degraded_hint("not available") is True
    assert mod._is_degraded_hint("ImportError: cannot import name X from y") is False
    assert mod._is_degraded_hint("ModuleNotFoundError") is False


# --- purete et non-redefinition --------------------------------------------

FORBIDDEN_MODULES = {
    "os", "sys", "time", "datetime", "random", "subprocess", "socket",
    "pathlib", "logging", "shutil", "tempfile", "io", "requests", "urllib",
    "http", "pickle", "json",
}
FORBIDDEN_CALLS = {"open", "print", "eval", "exec", "compile", "input",
                   "__import__", "breakpoint", "exit", "quit"}


def test_module_has_no_impure_operation():
    tree = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] in {"re"}, alias.name
        elif isinstance(node, ast.ImportFrom):
            assert (node.module or "").split(".")[0] in {"re", "__future__"}, \
                node.module
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                assert node.func.id not in FORBIDDEN_CALLS, node.func.id
            elif isinstance(node.func, ast.Attribute) and \
                    isinstance(node.func.value, ast.Name):
                assert node.func.value.id not in FORBIDDEN_MODULES, \
                    node.func.value.id
        elif isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN_MODULES, node.id
        elif isinstance(node, (ast.Global, ast.Nonlocal, ast.With,
                               ast.AsyncWith, ast.Raise)):
            raise AssertionError("construction impure : " + type(node).__name__)
    for stmt in tree.body:
        if isinstance(stmt, ast.Expr) and not (
                isinstance(stmt.value, ast.Constant)
                and isinstance(stmt.value.value, str)):
            raise AssertionError("instruction de module non declaration : "
                                 + type(stmt).__name__)


def test_module_contains_all_moved_functions():
    tree = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    names = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
    assert MOVED_FUNCTIONS <= names


def test_organ_does_not_redefine_moved_functions():
    tree = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
    names = {node.name for node in tree.body if isinstance(node, ast.FunctionDef)}
    assert not (names & MOVED_FUNCTIONS)


def test_organ_reexports_moved_names_unchanged():
    for name in MOVED_FUNCTIONS | MOVED_CONSTANTS:
        assert hasattr(organ, name), name
        assert getattr(organ, name) is getattr(mod, name), name
