import json, sys
from pathlib import Path

ROOT = Path(r"D:\Dev\CoursIA-int03")
DIR = ROOT / "MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales"
fails = []

def edit_nb(fname, cell_idx, pairs):
    p = DIR / fname
    nb = json.loads(p.read_bytes().decode("utf-8"))
    src = "".join(nb["cells"][cell_idx]["source"])
    for old, new in pairs:
        if old in src:
            assert src.count(old) == 1, f"{fname} cell {cell_idx}: not unique: {old[:60]}"
            src = src.replace(old, new)
        elif new in src:
            print(f"SKIP (already) {fname} cell {cell_idx}: {old[:50]}")
        else:
            fails.append(f"{fname} cell {cell_idx}: NOT FOUND: {old[:80]}")
    nb["cells"][cell_idx]["source"] = src.splitlines(keepends=True)
    p.write_bytes((json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))
    print(f"OK {fname} cell {cell_idx}")

edit_nb("Integrales-03-Bulle-Premiere-Divergence-Python.ipynb", 29, [
    ("- **Jumeau C#** → [Integrales-03-Bulle-Premiere-Divergence-CSharp](Integrales-03-Bulle-Premiere-Divergence-CSharp.ipynb) — le même carnet, porté en C#.\n",
     "- **Jumeau C#** → [Integrales-03-Bulle-Premiere-Divergence-CSharp](Integrales-03-Bulle-Premiere-Divergence-CSharp.ipynb) — le même carnet, porté en C#.\n- **Jumeau Rust** → [Integrales-03-Bulle-Premiere-Divergence-Rust](Integrales-03-Bulle-Premiere-Divergence-Rust.ipynb) — le même carnet, porté en Rust (`std`, `f64`).\n"),
])
edit_nb("Integrales-03-Bulle-Premiere-Divergence-CSharp.ipynb", 29, [
    ("- **Carnets voisins**",
     "- **Jumeau Python** → [Integrales-03-Bulle-Premiere-Divergence-Python](Integrales-03-Bulle-Premiere-Divergence-Python.ipynb) — le carnet d'origine, en Python.\n- **Jumeau Rust** → [Integrales-03-Bulle-Premiere-Divergence-Rust](Integrales-03-Bulle-Premiere-Divergence-Rust.ipynb) — le même carnet, porté en Rust (`std`, `f64`).\n- **Carnets voisins**"),
])
edit_nb("Integrales-03-Bulle-Premiere-Divergence-Rust.ipynb", 29, [
    ("- **Jumeau Rust** : ce carnet — le même, porté en Rust (`std`, `f64`).",
     "- **Jumeau Python** → [Integrales-03-Bulle-Premiere-Divergence-Python](Integrales-03-Bulle-Premiere-Divergence-Python.ipynb) — le carnet d'origine, en Python."),
])
rp = DIR / "README.md"
txt = rp.read_bytes().decode("utf-8")
old = "[Intégrales-03 — La bulle et la première divergence](Integrales-03-Bulle-Premiere-Divergence-Python.ipynb) · [jumeau C#](Integrales-03-Bulle-Premiere-Divergence-CSharp.ipynb)"
new = old + " · [jumeau Rust](Integrales-03-Bulle-Premiere-Divergence-Rust.ipynb)"
if old in txt:
    assert txt.count(old) == 1
    rp.write_bytes(txt.replace(old, new).encode("utf-8")); print("OK README row 03")
elif new in txt:
    print("SKIP README row 03 (already)")
else:
    fails.append("README row 03: NOT FOUND")
print("FAILS:", fails if fails else "none")
sys.exit(1 if fails else 0)
