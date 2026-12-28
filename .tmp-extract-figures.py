"""Print full PR-head sources of changed cells, flagging figure blocks."""
import json
import subprocess

TARGETS = {
    "App-20-SudokuBenchmark-Python.ipynb": [14, 15],
    "App-24-Sparse-Index-Tracking-Walk-Forward-Python.ipynb": [20, 21],
    "App-25-RushHour-Admissible-Astar-Python.ipynb": [18, 21],
    "App-18c-HyperparameterTuning-Rustuna-vs-Optuna-Python.ipynb": [4, 6, 7, 8, 9, 12, 14, 15, 16, 18, 19, 21, 22, 25, 32],
}
HEAD = "origin/feature/29868-search-figures-20261223"
PREFIX = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/"

for name, idxs in TARGETS.items():
    out = subprocess.run(
        ["git", "show", f"{HEAD}:{PREFIX}{name}"],
        capture_output=True, text=True,
    )
    nb = json.loads(out.stdout)
    for i in idxs:
        cell = nb["cells"][i]
        src = "".join(cell.get("source", []))
        print(f"===== {name} PR idx {i} ({cell['cell_type']}) id={cell.get('id')} len={len(src)} =====")
        for ln_no, ln in enumerate(src.split("\n"), 1):
            if any(k in ln for k in ("matplotlib", "plt.", "figure", "Figure", "bar(", "plot(", "hist", "ax.")):
                print(f"  L{ln_no}: {ln}")
        print()
