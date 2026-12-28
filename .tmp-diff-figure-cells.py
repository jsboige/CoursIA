"""List cells whose source differs between origin/main and the PR head."""
import json
import subprocess
import sys

FILES = [
    "App-20-SudokuBenchmark-Python.ipynb",
    "App-24-Sparse-Index-Tracking-Walk-Forward-Python.ipynb",
    "App-25-RushHour-Admissible-Astar-Python.ipynb",
    "App-18c-HyperparameterTuning-Rustuna-vs-Optuna-Python.ipynb",
]
BASE = "origin/main"
HEAD = "origin/feature/29868-search-figures-20261223"
PREFIX = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/"

def load(ref, path):
    out = subprocess.run(
        ["git", "show", f"{ref}:{path}"], capture_output=True, text=True
    )
    return json.loads(out.stdout)

for name in FILES:
    path = PREFIX + name
    b, h = load(BASE, path), load(HEAD, path)
    bc, hc = b["cells"], h["cells"]
    print(f"===== {name}: main {len(bc)} cells -> PR {len(hc)} cells =====")
    # Align by cell id when possible, else by index.
    b_by_id = {c.get("id"): i for i, c in enumerate(bc) if c.get("id")}
    for i, hc_cell in enumerate(hc):
        src_h = "".join(hc_cell.get("source", []))
        j = b_by_id.get(hc_cell.get("id"), -1)
        if j < 0:
            print(f"  [NEW] PR idx {i} ({hc_cell['cell_type']}) id={hc_cell.get('id')}")
            print("    " + src_h.replace("\n", "\n    ")[:600])
        else:
            src_b = "".join(bc[j].get("source", []))
            if src_b != src_h:
                print(f"  [CHANGED] PR idx {i} <-> main idx {j} ({hc_cell['cell_type']}) id={hc_cell.get('id')}")
                print("    --- main ---")
                print("    " + src_b.replace("\n", "\n    ")[:400])
                print("    --- PR ---")
                print("    " + src_h.replace("\n", "\n    ")[:600])
    # Cells present in main but missing in PR
    h_ids = {c.get("id") for c in hc if c.get("id")}
    for j, bc_cell in enumerate(bc):
        if bc_cell.get("id") and bc_cell["id"] not in h_ids:
            print(f"  [REMOVED] main idx {j} ({bc_cell['cell_type']}) id={bc_cell.get('id')}")
