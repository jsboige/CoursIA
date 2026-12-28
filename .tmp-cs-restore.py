import json, subprocess

p = "D:/Dev/CoursIA-act02/MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-02-Freq-Sev-Hierarchique-CSharp.ipynb"
# 1. Sauver les cellules 28/29/30 actuelles
nb = json.load(open(p, encoding="utf-8"))
saved = {i: nb["cells"][i]["source"] for i in (28, 29, 30)}
# 2. Restaurer le fichier depuis HEAD (blob, jamais checkout --)
head = subprocess.run(["git", "-C", "D:/Dev/CoursIA-act02", "show", f"HEAD:MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat/Actuariat-02-Freq-Sev-Hierarchique-CSharp.ipynb"],
                      capture_output=True, check=True).stdout
nb = json.loads(head.decode("utf-8"))
# 3. Reposer 28, 29 (avec impression invariante), 30
src29 = "".join(saved[29]) if isinstance(saved[29], list) else saved[29]
old_print = 'Console.WriteLine($"   tau={spread:F2}   |   {sumTau.Average():F3}     |   {sumSig.Average():F3}      | separe={sumSep.Average():F4}  commun={sumCom.Average():F4}  partiel={sumPart.Average():F4}");'
new_print = ('Console.WriteLine($"   tau={spread.ToString(\\"F2\\", CultureInfo.InvariantCulture)}   |   '
             '{sumTau.Average().ToString(\\"F3\\", CultureInfo.InvariantCulture)}     |   '
             '{sumSig.Average().ToString(\\"F3\\", CultureInfo.InvariantCulture)}      | separe='
             '{sumSep.Average().ToString(\\"F4\\", CultureInfo.InvariantCulture)}  commun='
             '{sumCom.Average().ToString(\\"F4\\", CultureInfo.InvariantCulture)}  partiel='
             '{sumPart.Average().ToString(\\"F4\\", CultureInfo.InvariantCulture)}");')
assert old_print in src29, "ligne d'impression introuvable"
src29 = src29.replace(old_print, new_print)
for i in (28, 30):
    nb["cells"][i]["source"] = saved[i]
nb["cells"][29]["source"] = src29
with open(p, "wb") as f:
    f.write((json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))
print("restore ok")
