import json, subprocess
from pathlib import Path
WT = Path(r"D:\Dev\CoursIA-2\.tmp\34071-republish-20261224")
BASE = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/"

def load(ref, name):
    return json.loads(subprocess.run(["git","show",f"{ref}:{BASE}{name}"],capture_output=True,check=True).stdout)

def get_cell(nb, cid):
    return next(c for c in nb["cells"] if c.get("id") == cid)

def save(name, nb):
    p = WT / BASE / name
    p.write_bytes((json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))

def src(cell): return "".join(cell.get("source", []))

# App-20: replace idx15 lecture with the PR version (calls deterministic,
# time phrasing order-of-magnitude; verified against fresh execution).
name = "App-20-SudokuBenchmark-Python.ipynb"
nb = json.loads((WT / BASE / name).read_text(encoding="utf-8"))
pr = load("origin/feature/29868-search-figures-20261223", name)
get_cell(nb, "e2091bc6")["source"] = get_cell(pr, "e2091bc6")["source"]
save(name, nb); print("App-20 lecture replaced")

# App-24: append a figure reading to idx21 (no numbers restated).
name = "App-24-Sparse-Index-Tracking-Walk-Forward-Python.ipynb"
nb = json.loads((WT / BASE / name).read_text(encoding="utf-8"))
c = get_cell(nb, "f08fb166")
c["source"] = (src(c).rstrip("\n") + """

**Lecture de la figure.** Les trois panneaux suivent les quatre blocs test dans l'ordre chronologique : la RMSE et la tracking error annualisée mesurent la qualité hors échantillon bloc par bloc, tandis que le panneau du turnover relie chaque portefeuille au précédent. Le premier bloc affiche un turnover nul par construction ; les rebalancements suivants saturent ou approchent le plafond de 30 %. La figure rend visible ce que le tableau donne en lignes : la qualité future varie d'un bloc à l'autre sans que le turnover suive la même variation, et le dernier bloc combine une erreur comparable aux précédents à un statut `FEASIBLE` non certifié.
""").splitlines(keepends=True)
save(name, nb); print("App-24 lecture appended")

# App-25: append figure readings to idx19 and idx22.
name = "App-25-RushHour-Admissible-Astar-Python.ipynb"
nb = json.loads((WT / BASE / name).read_text(encoding="utf-8"))
c = get_cell(nb, "app35-0020")
c["source"] = (src(c).rstrip("\n") + """

**Lecture de la figure.** Le panneau gauche met les trois explorations sur une échelle logarithmique : l'écart entre le BFS et l'A* devient visible sur chaque instance, y compris là où les totaux se rapprochent. Le panneau droit oppose la longueur optimale (BFS/A*, 3 coups sur les six instances) à celle du glouton : l'écart de qualité est constant, quelle que soit l'instance.
""").splitlines(keepends=True)
c = get_cell(nb, "80624510")
c["source"] = (src(c).rstrip("\n") + """

**Lecture de la figure.** Le panneau gauche dessine l'instance de base mesurée par `heuristic` ; le panneau droit place chaque état du balayage sous la diagonale `h = h*` : aucun point ne franchit la borne, et la plupart sont strictement en dessous, conformément au balayage ci-dessus.
""").splitlines(keepends=True)
save(name, nb); print("App-25 lectures appended")
