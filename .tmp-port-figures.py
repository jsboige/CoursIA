import json, subprocess, sys
from pathlib import Path
WT = Path(r"D:\Dev\CoursIA-2\.tmp\34071-republish-20261224")
BASE = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/"

def load(ref, name):
    raw = subprocess.run(["git","show",f"{ref}:{BASE}{name}"],capture_output=True,check=True).stdout
    return json.loads(raw)

def get_cell(nb, cid):
    for c in nb["cells"]:
        if c.get("id") == cid:
            return c
    raise KeyError(cid)

def src(cell):
    return "".join(cell.get("source", []))

def set_src(cell, text):
    # source as list of lines keeping endings, matching nbformat convention
    cell["source"] = text.splitlines(keepends=True)
    cell["outputs"] = []
    cell["execution_count"] = None

def port_prefix(name, cid):
    main = load("origin/main", name); pr = load("origin/feature/29868-search-figures-20261223", name)
    m, p = src(get_cell(main, cid)), src(get_cell(pr, cid))
    assert p.startswith(m.rstrip("\n")), f"{name} {cid}: main source is not a prefix of PR source"
    path = WT / BASE / name
    nb = json.loads(path.read_text(encoding="utf-8"))
    set_src(get_cell(nb, cid), p)
    path.write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(f"ported {name} {cid}: {len(m.splitlines())} -> {len(p.splitlines())} lines")

port_prefix("App-20-SudokuBenchmark-Python.ipynb", "482ab0ce")
port_prefix("App-24-Sparse-Index-Tracking-Walk-Forward-Python.ipynb", "b58f6ddc")
port_prefix("App-25-RushHour-Admissible-Astar-Python.ipynb", "app35-0019")

# App-25 idx 21: PR = main + imports after 'import time' + figure tail appended
name, cid = "App-25-RushHour-Admissible-Astar-Python.ipynb", "6aad7c45"
main = load("origin/main", name); pr = load("origin/feature/29868-search-figures-20261223", name)
m, p = src(get_cell(main, cid)), src(get_cell(pr, cid))
tail_marker = "\n# Une lecture visuelle de l'instance et de la borne"
tail = p[p.index(tail_marker):]
assert tail.startswith("\n# Une lecture")
new = m.rstrip("\n") + "\n" + tail
new = new.replace("import time\n", "import time\nimport matplotlib.pyplot as plt\nfrom matplotlib.patches import Rectangle\n", 1)
path = WT / BASE / name
nb = json.loads(path.read_text(encoding="utf-8"))
set_src(get_cell(nb, cid), new)
path.write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
print(f"ported {name} {cid}: {len(m.splitlines())} -> {len(new.splitlines())} lines")
