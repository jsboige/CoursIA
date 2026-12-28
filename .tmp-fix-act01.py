import json, sys
from pathlib import Path

ROOT = Path(r"D:\Dev\CoursIA-act01")
DIR = ROOT / "MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat"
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

# Rust cell 40 Q2: replace Python values + garbled fragment with Rust-measured values
edit_nb("Actuariat-01-Prime-Pure-Chargement-Rust.ipynb", 40, [
    ("**2. Les deux cabinets ont presque la même fréquence postérieure (`lam 0.0499` et `lam 0.0485`) mais des primes bayésiennes très différentes (moyenne `12315` contre `6363`). Qu'est-ce qui les sépare ?**",
     "**2. Les deux cabinets ont des fréquences postérieures proches (`lam` moyenne `0.0622` contre `0.0473`) mais des primes bayésiennes très différentes (moyenne `16382` contre `10308`). Qu'est-ce qui les sépare ?**"),
    ("L'**incertitude**, pas la moyenne : l'écart-type sur `lam` et surtout sur `sigma` est plusieurs fois plus grand pour le jeune cabinet, ce qui propage la dispersion sur la prime (valeurs exactes dans la sortie des cellules 17, 19 et 21). Le début de la réponse Python mentionnait des valeurs numériques propres à son échantillonneur.our le cabinet jeune (3 ans) contre `0.0051` pour le cabinet mature (30 ans). La prime pure bayésienne étant la moyenne d'un produit de paramètres incertains, elle hérite de cette dispersion : la prime du jeune cabinet a un `CV = 0.90` (de `3810` au Q5 à `29422` au Q95), celle du cabinet mature un `CV = 0.17`. Autrement dit, à moyenne identique, l'incertitude sur la prime est proportionnellement plus grande quand l'historique est court — et c'est elle, non la moyenne, qu'un tarif doit provisionner (section 4).",
     "L'**incertitude**, pas la moyenne : l'écart-type sur `lam` vaut `0.0151` pour le jeune cabinet (3 ans) contre `0.0046` pour le cabinet mature (30 ans), et celui sur `sigma` vaut `0.192` contre `0.097` (sorties des cellules 17 et 19). La prime pure bayésienne étant la moyenne d'un produit de paramètres incertains, elle hérite de cette dispersion : la prime du jeune cabinet a un `CV = 0.43` (de `8403` au Q5 à `28029` au Q95), celle du cabinet mature un `CV = 0.21` (de `7175` au Q5 à `14363` au Q95) — sortie de la cellule 21. Autrement dit, à fréquence postérieure comparable, l'incertitude sur la prime est proportionnellement plus grande quand l'historique est court — et c'est elle, non la moyenne, qu'un tarif doit provisionner (section 4)."),
])
# Nav: Python cell 41
edit_nb("Actuariat-01-Prime-Pure-Chargement-Python.ipynb", 41, [
    ("## Pour aller plus loin\n",
     "## Pour aller plus loin\n\n- **Jumeau C#** → [Actuariat-01-Prime-Pure-Chargement-CSharp](Actuariat-01-Prime-Pure-Chargement-CSharp.ipynb) — le même carnet, porté en C#.\n- **Jumeau Rust** → [Actuariat-01-Prime-Pure-Chargement-Rust](Actuariat-01-Prime-Pure-Chargement-Rust.ipynb) — le même carnet, porté en Rust.\n"),
])
# Nav: Rust cell 41
edit_nb("Actuariat-01-Prime-Pure-Chargement-Rust.ipynb", 41, [
    ("## Pour aller plus loin\n",
     "## Pour aller plus loin\n\n- **Jumeau Python** → [Actuariat-01-Prime-Pure-Chargement-Python](Actuariat-01-Prime-Pure-Chargement-Python.ipynb) — le carnet d'origine, en Python.\n- **Jumeau C#** → [Actuariat-01-Prime-Pure-Chargement-CSharp](Actuariat-01-Prime-Pure-Chargement-CSharp.ipynb) — le même carnet, porté en C#.\n"),
])
# Nav: C# cell 41
edit_nb("Actuariat-01-Prime-Pure-Chargement-CSharp.ipynb", 41, [
    ("## Pour aller plus loin\n",
     "## Pour aller plus loin\n\n- **Jumeau Python** → [Actuariat-01-Prime-Pure-Chargement-Python](Actuariat-01-Prime-Pure-Chargement-Python.ipynb) — le carnet d'origine, en Python.\n- **Jumeau Rust** → [Actuariat-01-Prime-Pure-Chargement-Rust](Actuariat-01-Prime-Pure-Chargement-Rust.ipynb) — le même carnet, porté en Rust.\n"),
])
# README row 01
rp = DIR / "README.md"
txt = rp.read_bytes().decode("utf-8")
old = "Prime pure et chargement · [Python](Actuariat-01-Prime-Pure-Chargement-Python.ipynb) · [C#](Actuariat-01-Prime-Pure-Chargement-CSharp.ipynb)"
new = old + " · [Rust](Actuariat-01-Prime-Pure-Chargement-Rust.ipynb)"
if old in txt:
    assert txt.count(old) == 1
    rp.write_bytes(txt.replace(old, new).encode("utf-8")); print("OK README row 01")
elif new in txt:
    print("SKIP README row 01 (already)")
else:
    fails.append("README row 01: NOT FOUND")
print("FAILS:", fails if fails else "none")
sys.exit(1 if fails else 0)
