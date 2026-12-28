import json

P = "MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-01-Prime-Pure-Chargement-Rust.ipynb"
nb = json.load(open(P, encoding="utf-8"))

def edit(idx, old, new, count=1):
    src = "".join(nb["cells"][idx].get("source", []))
    assert src.count(old) == count, f"cell {idx}: expected {count}x {old[:60]!r}, found {src.count(old)}"
    nb["cells"][idx]["source"] = src.replace(old, new).splitlines(keepends=True)

# Retouche 2 — cellule 8 : phrase dupliquee + dernier paragraphe repetitif
edit(8,
     "dépend très fortement du portefeuille — la probabilité de dépasser la prime pure dépend très fortement du portefeuille (les valeurs exactes se lisent dans la sortie de la cellule 7)",
     "dépend très fortement du portefeuille (les valeurs exactes se lisent dans la sortie de la cellule 7)")
edit(8,
     "\nAu quantile 99,5, la note monte à plusieurs fois la prime pure des deux portefeuilles (valeurs dans la sortie de la cellule 7).\n",
     "")

# Retouche 1 — cellule 22 : largeur d'intervalle mesuree (21654 vs 7360) + reste d'edition
edit(22, "est plusieurs fois plus large (valeurs exactes dans la sortie de la cellule 21).] EUR.",
     "est presque trois fois plus large (valeurs exactes dans la sortie de la cellule 21).")

# Retouche 1 — cellule 32 : CV 0,44 vs 0,22 et Q95 77,9 % vs 40,4 %
edit(32, "un CV plusieurs fois plus grand et un chargement Q95 très supérieur à celui du mature",
     "un CV deux fois plus grand et un chargement Q95 deux fois plus élevé que celui du mature")

# Retouche 1 — cellule 39
edit(39, "prime moyenne nettement supérieure et `CV` plusieurs fois plus grand",
     "prime moyenne nettement supérieure et `CV` deux fois plus grand")
edit(39, "au quantile Q95 : `c_securite` du jeune cabinet plusieurs fois celui du mature",
     "au quantile Q95 : `c_securite` du jeune cabinet deux fois celui du mature")

# Retouche 3 — cellule 31 : NaN -> sans objet (regime frequentiste, pas de quantile de posterior)
edit(31,
     'println!("{:<34} {:>8.0} {:>14} {:>16} {:>18.0}", "A_auto (régime fréquentiste)", pi_auto, "param. connus", f64::NAN, pi_auto / 0.9);',
     'println!("{:<34} {:>8.0} {:>14} {:>16} {:>18.0}", "A_auto (régime fréquentiste)", pi_auto, "param. connus", "sans objet", pi_auto / 0.9);')

out = json.dumps(nb, indent=1, ensure_ascii=False)
open(P, "wb").write((out + "\n").encode("utf-8"))
print("edits ok")
