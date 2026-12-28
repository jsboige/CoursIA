import json, sys
from pathlib import Path

ROOT = Path(r"D:\Dev\CoursIA-int02")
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

RUST = "Integrales-02-Sunrise-Masses-Egales-Rust.ipynb"

# Rust: gap citations -> measured f64 values (outputs: CW/A diff=4.885e-15 at s=0 and s=9; D/A 4.885e-15 at s=0)
edit_nb(RUST, 24, [
    ("($8{,}5 \\times 10^{-21}$, §5)", "($4.885 \\times 10^{-15}$ en `f64`, §5)"),
])
edit_nb(RUST, 30, [
    ("($8{,}5 \\times 10^{-21}$, §5)", "($4.885 \\times 10^{-15}$ en `f64`, §5)"),
    ("à $8.94 \\times 10^{-16}$ près à $s = 0$", "à $4.885 \\times 10^{-15}$ près en `f64` à $s = 0$"),
    ("à $1.37 \\times 10^{-20}$ à $s = 0$", "à $4.885 \\times 10^{-15}$ en `f64` à $s = 0$"),
])
# Rust: self-link -> Python twin
edit_nb(RUST, 31, [
    ("- **Jumeau Rust** → [Integrales-02-Sunrise-Masses-Egales-Rust](Integrales-02-Sunrise-Masses-Egales-Rust.ipynb) — le même carnet, porté en Rust `std` pur sous evcxr.",
     "- **Jumeau Python** → [Integrales-02-Sunrise-Masses-Egales-Python](Integrales-02-Sunrise-Masses-Egales-Python.ipynb) — le carnet d'origine, en Python."),
])
# Python: inbound Rust link
edit_nb("Integrales-02-Sunrise-Masses-Egales-Python.ipynb", 31, [
    ("- **Jumeau C#** → [Integrales-02-Sunrise-Masses-Egales-CSharp](Integrales-02-Sunrise-Masses-Egales-CSharp.ipynb) — le même carnet, porté en C#.\n",
     "- **Jumeau C#** → [Integrales-02-Sunrise-Masses-Egales-CSharp](Integrales-02-Sunrise-Masses-Egales-CSharp.ipynb) — le même carnet, porté en C#.\n- **Jumeau Rust** → [Integrales-02-Sunrise-Masses-Egales-Rust](Integrales-02-Sunrise-Masses-Egales-Rust.ipynb) — le même carnet, porté en Rust `std` pur sous evcxr.\n"),
])
# C#: inbound Rust link
edit_nb("Integrales-02-Sunrise-Masses-Egales-CSharp.ipynb", 31, [
    ("- **Jumeau Python** : [Integrales-02-Sunrise-Masses-Egales-Python](Integrales-02-Sunrise-Masses-Egales-Python.ipynb) — le carnet d'origine, en précision arbitraire (`mpmath`, 30 chiffres).\n",
     "- **Jumeau Python** : [Integrales-02-Sunrise-Masses-Egales-Python](Integrales-02-Sunrise-Masses-Egales-Python.ipynb) — le carnet d'origine, en précision arbitraire (`mpmath`, 30 chiffres).\n- **Jumeau Rust** → [Integrales-02-Sunrise-Masses-Egales-Rust](Integrales-02-Sunrise-Masses-Egales-Rust.ipynb) — le même carnet, porté en Rust `std` pur sous evcxr.\n"),
])
# README row 02
rp = DIR / "README.md"
txt = rp.read_bytes().decode("utf-8")
old = "[Intégrales-02 — Le diagramme sunrise à masses égales : la sortie des polylogarithmes](Integrales-02-Sunrise-Masses-Egales-Python.ipynb) · [jumeau C#](Integrales-02-Sunrise-Masses-Egales-CSharp.ipynb)"
new = old + " · [jumeau Rust](Integrales-02-Sunrise-Masses-Egales-Rust.ipynb)"
if old in txt:
    assert txt.count(old) == 1
    rp.write_bytes(txt.replace(old, new).encode("utf-8")); print("OK README row 02")
elif new in txt:
    print("SKIP README row 02 (already)")
else:
    fails.append("README row 02: NOT FOUND")
print("FAILS:", fails if fails else "none")
sys.exit(1 if fails else 0)
