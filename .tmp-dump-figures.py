import json, subprocess, difflib
BASE="MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/"
TARGETS={
 "App-20-SudokuBenchmark-Python.ipynb":[14,15],
 "App-24-Sparse-Index-Tracking-Walk-Forward-Python.ipynb":[20,21],
 "App-25-RushHour-Admissible-Astar-Python.ipynb":[18,21],
 "App-18c-HyperparameterTuning-Rustuna-vs-Optuna-Python.ipynb":[6,8,15,21,22],
}
def load(ref, name):
    raw=subprocess.run(["git","show",f"{ref}:{BASE}{name}"],capture_output=True,check=True).stdout
    return json.loads(raw)
for name, idxs in TARGETS.items():
    a=load("origin/main",name); b=load("origin/feature/29868-search-figures-20261223",name)
    print(f"\n##### {name} main_cells={len(a['cells'])} pr_cells={len(b['cells'])}")
    for i in idxs:
        print(f"\n=== idx {i} MAIN id={a['cells'][i].get('id')} type={a['cells'][i]['cell_type']} ===")
        print("".join(a['cells'][i].get("source",[])))
        print(f"--- idx {i} PR id={b['cells'][i].get('id')} type={b['cells'][i]['cell_type']} ---")
        print("".join(b['cells'][i].get("source",[])))
        print(f"--- unified diff idx {i} (main->PR) ---")
        diff=difflib.unified_diff("".join(a['cells'][i].get("source",[])).splitlines(), "".join(b['cells'][i].get("source",[])).splitlines(), lineterm="")
        print("\n".join(diff))
