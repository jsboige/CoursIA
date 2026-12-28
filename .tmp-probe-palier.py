import json, sys
sys.path.insert(0, "scripts/notebook_tools")
from check_pr_palier import _palier_before, _is_intermediate_cell, _example_with_body
from exercises_count_decision import is_stub_code, code_cell_mentions_exercise
from count_exercises import _credited_example_code_indices
from exercises_count_decision import decide_exercises

def probe(path):
    nb = json.load(open(path, encoding="utf-8-sig"))
    cells = nb.get("cells", [])
    lang = nb.get("metadata", {}).get("kernelspec", {}).get("language", "")
    print(f"\n===== {path} lang={lang!r} =====")
    credited = _credited_example_code_indices(cells)
    print("credited example code indices:", credited)
    decision = decide_exercises(cells, credited)
    for h in decision.exercises:
        print(f"  exercise hit: cell {h.cell_index} preview={h.preview[:80]!r}")
    print(" -- per-code-cell intermediate check --")
    for i, c in enumerate(cells):
        if c.get("cell_type") == "code":
            src = "".join(c.get("source", []))
            print(f"  [{i}] intermediate={_is_intermediate_cell(src, lang)} stub={is_stub_code(src)} mentions_ex={code_cell_mentions_exercise(src)} first={src.strip().split(chr(10))[0][:70]!r}")
    print(" -- markdown example-with-body check --")
    for i, c in enumerate(cells):
        if c.get("cell_type") == "markdown":
            if _example_with_body(c):
                print(f"  [{i}] EXAMPLE_WITH_BODY: {''.join(c.get('source',[])).strip().split(chr(10))[0][:80]!r}")
    print(" -- _palier_before for each exercise hit --")
    for h in decision.exercises:
        print(f"  before cell {h.cell_index}: {_palier_before(cells, h.cell_index, lang)}")

probe("MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean/Compression-01b-Kraft-McMillan-Lean.ipynb")
probe("MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb")
probe("MyIA.AI.Notebooks/SymbolicAI/SmartContracts/06-Real-World/SC-26-Final-Project-Python.ipynb")
