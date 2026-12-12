#!/usr/bin/env python3
"""Stock de parite : les carnets Python sans jumeau C# (ou Rust), tires par famille.

Une lane a harnais (nb_coder) ne doit jamais manquer de grains. Cet organe
lit le stock sur `main` et rend une fournee ordonnee, sans dependre d'une file
composee a la main :

    python scripts/coordination/parity_queue.py --families Search,Sudoku --n 20
    python scripts/coordination/parity_queue.py --target rust --families Search --json

Pour chaque carnet `<nom>-Python.ipynb` dont le jumeau `<nom>-CSharp.ipynb`
(ou `-Rust.ipynb`) n'existe pas, l'organe donne :

- le nombre de cellules de code de la source (les petits carnets d'abord) ;
- l'issue de parite ouverte qui le vise, s'il y en a une (`Parite C# : <nom>`) ;
- les PR ouvertes dont le titre nomme le carnet.

Statuts : LIBRE (ni issue ni PR), ISSUE (une issue existe, a claimer apres
`check_lane_claim.py`), PR (une PR ouverte le porte deja : ne pas le prendre).

L'organe mesure seulement : il ne claime rien, n'ouvre aucune issue et ne
commente rien. Le claim reste celui de `check_lane_claim.py`, avant chaque grain.
Un dossier de famille correspond a un composant de chemin sous
`MyIA.AI.Notebooks/` (`Chaines` vise `Physique/Chaines`) ou a un prefixe de
chemin relatif (`SciencesCalcul/Informatique/Compression`).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

REPO = "jsboige/CoursIA"
ROOT_DIR = "MyIA.AI.Notebooks"
SUFFIX = {"csharp": "-CSharp.ipynb", "rust": "-Rust.ipynb"}
LANG_LABEL = {"csharp": "C#", "rust": "Rust"}
# Familles qu'aucune lane a harnais ne prend : GPU, services auto-heberges,
# Lean (noyau WSL et lake), QuantConnect (execution cloud).
DEFAULT_EXCLUDE = ("GenAI", "Lean", "QuantConnect")
PARITY_TITLE_RE = re.compile(r"Parit[eé]\s+(C#|Rust)\s*:\s*([A-Za-z0-9._-]+)")


def twin_path(py_path: str, target: str) -> str:
    """Chemin du jumeau attendu d'un carnet Python."""
    return py_path[: -len("-Python.ipynb")] + SUFFIX[target]


def stem_of(py_path: str) -> str:
    """Nom du carnet sans dossier ni suffixe de langue."""
    return Path(py_path).name[: -len("-Python.ipynb")]


def family_match(rel_path: str, tokens: list[str]) -> bool:
    """Vrai si un jeton vise un dossier du chemin ou un prefixe du chemin relatif."""
    dirs = rel_path.split("/")[:-1]
    for tok in tokens:
        tok = tok.strip().strip("/")
        if not tok:
            continue
        if "/" in tok:
            if rel_path.startswith(tok + "/"):
                return True
        elif tok in dirs:
            return True
    return False


def excluded(rel_path: str, tokens: list[str]) -> bool:
    """Exclusion : un dossier du chemin, ou un segment du nom (`Search-09d-BeckFiala-Lean`)."""
    stem_tokens = Path(rel_path).name.split("-")
    return family_match(rel_path, tokens) or any(t in stem_tokens for t in tokens if t)


def missing_twins(files: list[str], target: str) -> list[str]:
    """Carnets Python versionnes dont le jumeau `target` est absent."""
    present = set(files)
    return sorted(f for f in present
                  if f.endswith("-Python.ipynb") and twin_path(f, target) not in present)


def parity_issues(issues: list[dict], target: str) -> dict[str, int]:
    """Nom de carnet -> numero de l'issue de parite ouverte qui le vise."""
    want = LANG_LABEL[target]
    out: dict[str, int] = {}
    for it in issues:
        m = PARITY_TITLE_RE.search(it.get("title", ""))
        if m and m.group(1) == want:
            out.setdefault(m.group(2), it["number"])
    return out


def prs_naming(stem: str, prs: list[dict]) -> list[int]:
    """PR ouvertes dont le titre nomme le carnet (nom complet, borne de mot)."""
    pat = re.compile(r"(?<![A-Za-z0-9])" + re.escape(stem) + r"(?![A-Za-z0-9])")
    return sorted(p["number"] for p in prs if pat.search(p.get("title", "")))


def code_cells(path: Path) -> int:
    """Nombre de cellules de code d'un carnet (-1 si illisible)."""
    try:
        nb = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return -1
    return sum(1 for c in nb.get("cells", []) if c.get("cell_type") == "code")


def build_queue(files, target, families, exclude, issues, prs, cells_of):
    """Lignes du stock, ordonnees : familles dans l'ordre donne, petits carnets d'abord."""
    issue_by_stem = parity_issues(issues, target)
    rows = []
    for f in missing_twins(files, target):
        rel = f[len(ROOT_DIR) + 1:] if f.startswith(ROOT_DIR + "/") else f
        if excluded(rel, list(exclude)):
            continue
        if families and not family_match(rel, families):
            continue
        stem = stem_of(f)
        issue = issue_by_stem.get(stem)
        pr = prs_naming(stem, prs)
        status = "PR" if pr else ("ISSUE" if issue else "LIBRE")
        fam_rank = next((i for i, t in enumerate(families or [])
                         if family_match(rel, [t])), 0)
        rows.append({"stem": stem, "source": f, "cible": twin_path(f, target),
                     "cellules_code": cells_of(f), "issue": issue, "prs": pr,
                     "statut": status, "_rang": fam_rank})
    rows.sort(key=lambda r: (r["_rang"], r["cellules_code"] if r["cellules_code"] >= 0 else 10**6,
                             r["stem"]))
    for r in rows:
        r.pop("_rang")
    return rows


def delivered_issues(files: list[str], target: str, issues: list[dict]) -> list[dict]:
    """Issues de parite ouvertes dont le jumeau existe deja sur la branche lue."""
    twins = {Path(f).name[: -len(SUFFIX[target])]: f for f in files if f.endswith(SUFFIX[target])}
    return [{"issue": num, "stem": stem, "jumeau": twins[stem]}
            for stem, num in sorted(parity_issues(issues, target).items()) if stem in twins]


def _gh(args: list[str]) -> list[dict]:
    out = subprocess.run(["gh", *args], capture_output=True, text=True, encoding="utf-8")
    if out.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:3])} a echoue : {out.stderr.strip()[:300]}")
    return json.loads(out.stdout or "[]")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--target", choices=sorted(SUFFIX), default="csharp")
    ap.add_argument("--families", default="", help="jetons separes par des virgules")
    ap.add_argument("--exclude", default=",".join(DEFAULT_EXCLUDE),
                    help=f"familles exclues (defaut : {','.join(DEFAULT_EXCLUDE)})")
    ap.add_argument("--n", type=int, default=20, help="taille de la fournee (statuts LIBRE et ISSUE)")
    ap.add_argument("--all", action="store_true", help="rendre aussi les lignes PR et tout le stock")
    ap.add_argument("--offline", action="store_true", help="sans lecture GitHub (issues et PR inconnues)")
    ap.add_argument("--delivered-issues", action="store_true",
                    help="lister les issues de parite ouvertes dont le jumeau existe deja (a fermer)")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    if args.delivered_issues and args.offline:
        ap.error("--delivered-issues lit les issues : incompatible avec --offline")

    files = subprocess.run(["git", "-c", "core.quotePath=false", "ls-files", f"{ROOT_DIR}/*.ipynb"], capture_output=True,
                           text=True, encoding="utf-8").stdout.split("\n")
    files = [f for f in files if f]
    families = [t.strip() for t in args.families.split(",") if t.strip()]
    exclude = [t.strip() for t in args.exclude.split(",") if t.strip()]
    issues: list[dict] = []
    prs: list[dict] = []
    if not args.offline:
        try:
            issues = _gh(["issue", "list", "--repo", REPO, "--state", "open", "--limit", "1000",
                          "--search", 'in:title "Parité" OR in:title "Parite"',
                          "--json", "number,title"])
            prs = _gh(["pr", "list", "--repo", REPO, "--state", "open", "--limit", "1000",
                       "--json", "number,title"])
        except RuntimeError as exc:
            print(f"lecture incomplete : {exc}", file=sys.stderr)
            return 2
    if args.delivered_issues:
        dead = delivered_issues(files, args.target, issues)
        if args.json:
            print(json.dumps({"cible": args.target, "issues_livrees": dead},
                             ensure_ascii=False, indent=1))
        else:
            print(f"{len(dead)} issue(s) de parite {LANG_LABEL[args.target]} ouverte(s) "
                  "dont le jumeau existe deja :")
            for d in dead:
                print(f"#{d['issue']}  {d['jumeau']}")
        return 0
    rows = build_queue(files, args.target, families, exclude, issues, prs,
                       lambda f: code_cells(Path(f)))
    stock = {s: sum(1 for r in rows if r["statut"] == s) for s in ("LIBRE", "ISSUE", "PR")}
    shown = rows if args.all else [r for r in rows if r["statut"] != "PR"][: args.n]
    if args.json:
        print(json.dumps({"cible": args.target, "familles": families, "exclues": exclude,
                          "stock": stock, "hors_ligne": args.offline, "fournee": shown},
                         ensure_ascii=False, indent=1))
        return 0
    print(f"stock {LANG_LABEL[args.target]} : {stock['LIBRE']} libres, {stock['ISSUE']} avec issue, "
          f"{stock['PR']} deja en PR" + (" (hors ligne : issues et PR non lues)" if args.offline else ""))
    for r in shown:
        extra = f" issue #{r['issue']}" if r["issue"] else ""
        extra += f" PR {','.join('#' + str(p) for p in r['prs'])}" if r["prs"] else ""
        print(f"{r['statut']:5} {r['cellules_code']:3} cellules  {r['source']}{extra}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
