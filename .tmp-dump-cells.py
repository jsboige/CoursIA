import json, sys

def dump(path, targets):
    nb = json.load(open(path, encoding="utf-8-sig"))
    cells = nb.get("cells", [])
    print(f"\n===== {path} ({len(cells)} cells) =====")
    for t in targets:
        print(f"\n--- around first exercise cell {t} ---")
        for i in range(max(0, t - 4), min(len(cells), t + 2)):
            c = cells[i]
            src = "".join(c.get("source", []))
            preview = src.strip().replace("\n", " | ")[:220]
            marker = " <-- FIRST EXERCISE" if i == t else ""
            print(f"[{i}] {c.get('cell_type')} exec={c.get('execution_count')}{marker}: {preview}")

dump("MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean/Compression-01b-Kraft-McMillan-Lean.ipynb", [8, 14, 22, 35])
dump("MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb", [27, 29, 31])
dump("MyIA.AI.Notebooks/SymbolicAI/SmartContracts/06-Real-World/SC-26-Final-Project-Python.ipynb", [9, 14, 19])
