import json

def show(path, idxs):
    nb = json.load(open(path, encoding="utf-8-sig"))
    cells = nb.get("cells", [])
    print(f"\n===== {path} =====")
    for i in idxs:
        c = cells[i]
        print(f"\n--- [{i}] {c.get('cell_type')} ---")
        print("".join(c.get("source", [])))

show("MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean/Compression-01b-Kraft-McMillan-Lean.ipynb", [5, 6, 7, 8, 14, 22, 34, 35])
show("MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb", [21, 22, 23, 24, 25, 26, 27])
show("MyIA.AI.Notebooks/SymbolicAI/SmartContracts/06-Real-World/SC-26-Final-Project-Python.ipynb", [3, 4, 5, 6, 7, 8, 9])
