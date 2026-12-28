import json, sys
from pathlib import Path

ROOT = Path(r"D:\Dev\CoursIA-int01")
DIR = ROOT / "MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales"
fails = []

def edit_nb(fname, cell_idx, pairs):
    p = DIR / fname
    nb = json.loads(p.read_text(encoding="utf-8"))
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
    p.write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"OK {fname} cell {cell_idx}")

# --- Rust notebook: f64 honesty + self-link -> Python twin ---
edit_nb("Integrales-01-Triangle-Scalaire-Rust.ipynb", 0, [
    ("certifiée à ~38 chiffres sur six angles — sans jamais inventer de constante.",
     "vérifiée en `f64` sur six angles (la certification à ~38 chiffres est celle du carnet Python, en `dps = 40`) — sans jamais inventer de constante."),
])
edit_nb("Integrales-01-Triangle-Scalaire-Rust.ipynb", 26, [
    ("calculez J par les trois voies à `dps = 30`. Attendu : trois valeurs identiques à la précision de travail.",
     "calculez J par les trois voies en `f64`. Attendu : trois valeurs accordées à la précision de travail (~13 chiffres, comme au §5)."),
])
edit_nb("Integrales-01-Triangle-Scalaire-Rust.ipynb", 30, [
    ("Calculez $J(\\psi_i)$ par la voie C sur six angles $\\psi_i$ de votre choix (`dps = 40`) ;",
     "Calculez $J(\\psi_i)$ par la voie C sur six angles $\\psi_i$ de votre choix (en `f64`) ;"),
    ("sur les trois premiers angles (`mp.lu_solve`) ;",
     "sur les trois premiers angles (par élimination de Gauss en `f64` — pas de bibliothèque de résolution) ;"),
    ("au niveau $10^{-35}$ ou mieux",
     "au niveau de la précision `f64` (~$10^{-13}$ sur les résidus relatifs, comme les écarts du §6)"),
])
edit_nb("Integrales-01-Triangle-Scalaire-Rust.ipynb", 32, [
    ("certifiée à ~38 chiffres sur six angles, avec les cas exacts",
     "vérifiée en `f64` sur six angles (la certification à ~38 chiffres est celle du carnet Python), avec les cas exacts"),
])
edit_nb("Integrales-01-Triangle-Scalaire-Rust.ipynb", 33, [
    ("certifiée à ~38 chiffres sur six angles ;",
     "vérifiée en `f64` sur six angles (la certification à ~38 chiffres est celle du carnet Python) ;"),
])
edit_nb("Integrales-01-Triangle-Scalaire-Rust.ipynb", 34, [
    ("- **Jumeau Rust** → [Integrales-01-Triangle-Scalaire-Rust](Integrales-01-Triangle-Scalaire-Rust.ipynb) — le même carnet, porté en Rust `std` uniquement.",
     "- **Jumeau Python** → [Integrales-01-Triangle-Scalaire-Python](Integrales-01-Triangle-Scalaire-Python.ipynb) — le carnet d'origine, en Python."),
])

# --- Python: inbound Rust link ---
edit_nb("Integrales-01-Triangle-Scalaire-Python.ipynb", 34, [
    ("- **Jumeau C#** → [Integrales-01-Triangle-Scalaire-CSharp](Integrales-01-Triangle-Scalaire-CSharp.ipynb) — le même carnet, porté en C#.\n",
     "- **Jumeau C#** → [Integrales-01-Triangle-Scalaire-CSharp](Integrales-01-Triangle-Scalaire-CSharp.ipynb) — le même carnet, porté en C#.\n- **Jumeau Rust** → [Integrales-01-Triangle-Scalaire-Rust](Integrales-01-Triangle-Scalaire-Rust.ipynb) — le même carnet, porté en Rust `std` uniquement.\n"),
])

# --- C#: inbound Rust link ---
edit_nb("Integrales-01-Triangle-Scalaire-CSharp.ipynb", 40, [
    ("- **Jumeau Python** → [Integrales-01-Triangle-Scalaire-Python](Integrales-01-Triangle-Scalaire-Python.ipynb) — le carnet d'origine, en Python.\n",
     "- **Jumeau Python** → [Integrales-01-Triangle-Scalaire-Python](Integrales-01-Triangle-Scalaire-Python.ipynb) — le carnet d'origine, en Python.\n- **Jumeau Rust** → [Integrales-01-Triangle-Scalaire-Rust](Integrales-01-Triangle-Scalaire-Rust.ipynb) — le même carnet, porté en Rust `std` uniquement.\n"),
])

# --- README row 01 ---
rp = DIR / "README.md"
txt = rp.read_text(encoding="utf-8")
old = "[Intégrales-01 — L'intégrale triangle scalaire à une boucle](Integrales-01-Triangle-Scalaire-Python.ipynb) · [jumeau C#](Integrales-01-Triangle-Scalaire-CSharp.ipynb)"
new = old + " · [jumeau Rust](Integrales-01-Triangle-Scalaire-Rust.ipynb)"
if old in txt:
    assert txt.count(old) == 1
    rp.write_text(txt.replace(old, new), encoding="utf-8")
    print("OK README row 01")
elif new in txt:
    print("SKIP README row 01 (already)")
else:
    fails.append("README row 01: NOT FOUND")

print("FAILS:", fails if fails else "none")
sys.exit(1 if fails else 0)
