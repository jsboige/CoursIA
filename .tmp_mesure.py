"""Mesure : la regle R4 est-elle pertinente pour un chemin de carnet ?

Question : parmi les tests selectionnes par R4/R4-bis (parcours d'arborescence),
lesquels lisent REELLEMENT des `.ipynb` ? Si la plupart n'en lisent aucun,
la delegation hors table d'un PR de carnets ne peut pas les justifier -- la
regle R4 suppose « par construction, ils peuvent couvrir n'importe quel
changement », ce qui n'est vrai que pour les fichiers que le test parcourt.

Sortie : cout en suites + en items, et le nombre de tests R4 qui lisent des
carnets.
"""

import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, "scripts/ci")
from changed_scripts_tests import (  # noqa: E402
    parse_collected_paths,
    suites_for_paths,
)
from select_tests import select  # noqa: E402

CARNETS = [
    "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/01-Recherche-donnees.ipynb",
    "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/02-Recherche-texte.ipynb",
]

suites = parse_collected_paths(Path(".github/workflows/scripts-tests.yml"))
_, unmapped = suites_for_paths(CARNETS, suites)
sel = select(Path("."), unmapped)

# Suites ramenees
ramenees = set()
for test_rel in sel.selected:
    for entry in suites:
        t = entry.rstrip("/")
        if test_rel == entry or test_rel.startswith(t + "/"):
            ramenees.add(entry)

# Cout par suite (fichiers de test + fonctions)
from select_tests import count_test_functions, iter_all_files, read_text  # noqa: E402

all_files = iter_all_files(Path("."))
test_files = [p for p in all_files if p.name.startswith("test_")]
cout = {}
for entry in sorted(ramenees):
    fs = [p for p in test_files if p.is_relative_to(Path(entry))]
    n = sum(count_test_functions(read_text(p)) for p in fs)
    cout[entry] = (len(fs), n)

total_f = sum(v[0] for v in cout.values())
total_n = sum(v[1] for v in cout.values())
print(f"=== profil carnets seuls ===")
print(f"suites ramenees : {len(ramenees)}")
for k, (nf, nn) in cout.items():
    print(f"  {nn:6d} fonctions  {nf:4d} fichiers  {k}")
print(f"TOTAL : {total_n} fonctions, {total_f} fichiers")

# Parmi les 76 fichiers selectionnes par R4, lesquels lisent des .ipynb ?
print()
print("=== les tests R4 selectionnes lisent-ils des carnets ? ===")
lit_carnets = []
for rel in sorted(sel.selected):
    p = Path(rel)
    try:
        src = p.read_text(encoding="utf-8", errors="replace")
    except OSError:
        continue
    if ".ipynb" in src or "ipynb" in src:
        lit_carnets.append(rel)
print(f"selection R4 : {len(sel.selected)} fichiers")
print(f"dont lisant un `.ipynb` : {len(lit_carnets)}")
for r in lit_carnets:
    print("   ", r)

# Idem mais pour le motif "notebook" (un test peut decouvrir les carnets par
# un glob sans ecrire .ipynb)
print()
notebook_mot = []
for rel in sorted(sel.selected):
    p = Path(rel)
    try:
        src = p.read_text(encoding="utf-8", errors="replace")
    except OSError:
        continue
    if re.search(r"notebook|carnet", src, re.IGNORECASE):
        notebook_mot.append(rel)
print(f"dont citant 'notebook'/'carnet' : {len(notebook_mot)}")
