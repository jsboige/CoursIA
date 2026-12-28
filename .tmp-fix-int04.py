import json, sys
from pathlib import Path

ROOT = Path(r"D:\Dev\CoursIA-int04")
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

NAV = "**Navigation** : [Sommaire Intégrales](README.md) | [Index Physique](../README.md) | [Sciences et calcul](../../README.md)"
edit_nb("Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb", 21, [
    (NAV, NAV + " | [jumeau Rust](Integrales-04-Sunrise-Courbe-Elliptique-Rust.ipynb)"),
])
edit_nb("Integrales-04-Sunrise-Courbe-Elliptique-CSharp.ipynb", 21, [
    (NAV, NAV + " | [jumeau Rust](Integrales-04-Sunrise-Courbe-Elliptique-Rust.ipynb)"),
])
edit_nb("Integrales-04-Sunrise-Courbe-Elliptique-Rust.ipynb", 21, [
    (NAV, NAV + " | [jumeau Python](Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb)"),
])
rp = DIR / "README.md"
txt = rp.read_bytes().decode("utf-8")
old = "[Intégrales-04 — Le rung elliptique du sunrise](Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb) · [jumeau C#](Integrales-04-Sunrise-Courbe-Elliptique-CSharp.ipynb)"
new = old + " · [jumeau Rust](Integrales-04-Sunrise-Courbe-Elliptique-Rust.ipynb)"
if old in txt:
    assert txt.count(old) == 1
    rp.write_bytes(txt.replace(old, new).encode("utf-8")); print("OK README row 04")
elif new in txt:
    print("SKIP README row 04 (already)")
else:
    fails.append("README row 04: NOT FOUND")
print("FAILS:", fails if fails else "none")
sys.exit(1 if fails else 0)
