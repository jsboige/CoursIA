#!/usr/bin/env python3
"""Recensement des bibliothèques en usage, par série et par sous-série.

Organe de l'Epic Rust (#26510), pli 1 (#26513) : « partir du dépôt, pas de
l'écosystème ». Avant de mapper chaque bibliothèque à un crate Rust, on mesure
d'abord quelles bibliothèques les carnets utilisent **vraiment** :

- **Python** : les modules de niveau supérieur importés (`import X`,
  `from X import …`), séparés en stdlib (via `sys.stdlib_module_names`, la liste
  du langage) et tiers (ce qui a un équivalent crate à envisager) ;
- **C#** : les paquets NuGet chargés en cellule par `#r "nuget: Paquet"`, plus
  les **ponts** au-delà de NuGet (voir ci-dessous).

Comptage **par série** (répertoire de premier niveau sous `MyIA.AI.Notebooks/`),
**par sous-série** (répertoire de deuxième niveau, ou « racine » quand le carnet
est à la racine de sa série) et **par carnet distinct** : un module compté une
fois par carnet, même importé dans plusieurs cellules. Le corpus est celui des
carnets suivis par git, hors sorties `_output` et jumeaux de traduction `_en`
(la même base que l'inventaire de l'Epic).

**Ponts C#** (deliverable 1 de #32250) — au-delà de `#r "nuget:"`, trois ponts
sont distingués, chacun détecté par ses API C# propres (jamais par un mot nu :
un commentaire « AUCUN PythonNet » ne déclenche rien) :

- **pythonnet** : C# appelle Python. Module Python appelé lu dans
  `Py.Import("X")` / `engine.Execute("import X")`, réduit au niveau supérieur
  (même granularité que le recensement Python) et filtré (stdlib, helpers du
  dépôt, fournis par le kernel) ;
- **IKVM / Java** : C# appelle une bibliothèque Java (`IKVM.Image`, namespace
  `Java.X`, paquet `org.x` comme `org.chocosolver.solver`) ;
- **services HTTP** : C# appelle un service via `HttpClient` ; l'endpoint
  (hote:port/chemin) est consigné, route incluse.

Usage :
    python scripts/notebook_tools/rust_ecosystem_census.py            # tout le corpus
    python scripts/notebook_tools/rust_ecosystem_census.py --series Search
    python scripts/notebook_tools/rust_ecosystem_census.py --json
    python scripts/notebook_tools/rust_ecosystem_census.py \\
        --output docs/reference/bibliotheques-par-serie.md            # document généré
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime as _dt
import json
import re
import subprocess
import sys
import sysconfig
from collections import Counter, defaultdict
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS_ROOT = REPO_ROOT / "MyIA.AI.Notebooks"

# `import X` / `import X as Y` / `import a, b, c` — la liste est coupée par virgule.
_IMPORT_RE = re.compile(r"^\s*import\s+(?P<mods>.+)$")
# `from X import …` / `from X.Y import Z` — la partie avant `import` est le chemin.
_FROM_RE = re.compile(r"^\s*from\s+(?P<path>[A-Za-z_][A-Za-z0-9_.]*)\s+import\b")
# `#r "nuget: Paquet"` — la version est optionnelle : on veut le NOM du paquet,
# pas sa version (ce serait le rôle de notebook_lib_versions.py).
_NUGET_RE = re.compile(r'#r\s+["\']\s*nuget:\s*(?P<pkg>[A-Za-z0-9_.\-]+)', re.IGNORECASE)


def iter_notebooks() -> list[Path]:
    """Carnets suivis par git sous MyIA.AI.Notebooks/, hors _output et _en.

    Le corpus vient de `git ls-files` et non d'un glob : un glob ramasserait les
    artefacts non suivis et le chiffre ne décrirait plus ce qui est commité.
    """
    try:
        out = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "ls-files", "-z", "*.ipynb"],
            capture_output=True,
            check=True,
        ).stdout
    except (subprocess.CalledProcessError, FileNotFoundError):
        return sorted(NOTEBOOKS_ROOT.rglob("*.ipynb"))
    prefix = "MyIA.AI.Notebooks/"
    kept: list[Path] = []
    for n in out.decode("utf-8", "replace").split("\0"):
        if not n.startswith(prefix):
            continue
        base = n.rsplit("/", 1)[-1]
        if base.endswith("_output.ipynb") or base.endswith("_en.ipynb"):
            continue
        kept.append(REPO_ROOT / n)
    return sorted(kept)


def series_of(rel: str) -> str:
    """Série = répertoire de premier niveau sous MyIA.AI.Notebooks/.

    Le chemin est relatif à la racine du dépôt : le préfixe `MyIA.AI.Notebooks/`
    est retiré, sinon TOUTES les séries s'appelleraient `MyIA.AI.Notebooks`.
    """
    parts = rel.split("/")
    parts = parts[1:] if parts and parts[0] == "MyIA.AI.Notebooks" else parts
    return parts[0] if parts else "racine"


def subseries_of(rel: str) -> str:
    """Sous-série = répertoire de DEUXIÈME niveau sous MyIA.AI.Notebooks/.

    Renvoie `""` quand le carnet est à la racine de sa série (pas de
    sous-répertoire entre la série et le carnet). Ex.
    « GameTheory/Dynamics/Dynamics-01.ipynb » -> « Dynamics » ;
    « GameTheory/GameTheory-02.ipynb » -> `""` (racine de série).
    """
    parts = rel.split("/")
    parts = parts[1:] if parts and parts[0] == "MyIA.AI.Notebooks" else parts
    if len(parts) >= 3:
        return parts[1]
    return ""


def python_imports(source: str) -> set[str]:
    """Modules de niveau supérieur importés par le source Python d'un carnet."""
    mods: set[str] = set()
    for line in source.splitlines():
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        m = _IMPORT_RE.match(s)
        if m:
            for part in m.group("mods").split(","):
                # `import x; <autre>` : on coupe au point-virgule avant de lire
                # le module, sinon `traceback;` reste entier.
                tok = part.strip().split()
                tok = [t for t in tok if t not in (";",)]
                if tok:
                    head = tok[0].rstrip(";").split(".")[0]
                    if head:
                        mods.add(head)
            continue
        m = _FROM_RE.match(s)
        if m:
            mods.add(m.group("path").split(".")[0])
    return mods


def nuget_packages(source: str) -> set[str]:
    return {m.group("pkg") for m in _NUGET_RE.finditer(source)}


def cell_sources(doc: dict):
    for cell in doc.get("cells") or []:
        if cell.get("cell_type") == "code":
            yield "".join(cell.get("source") or [])


# Modules fournis par le noyau lui-meme, et racines de paquets Java exposes par
# jpype (`import org`, `import java`): ils sont dans l'environnement du kernel
# ou du pont JVM, pas dans une dependance Python du carnet. Aucun n'a
# d'equivalent crate a discuter en tant que « bibliotheque Python ».
_KERNEL_PROVIDED = {
    "__main__",
    "IPython",
    "display",
    "google",
    "pydevd",
    "pdb",
    "bdb",
    "cmd",
    "code",
    "codeop",
    "runpy",
    # racines de paquets Java (jpype / Tweety par IKVM)
    "org",
    "java",
}

# Noms de module LOCAUX du depot : les tiges des `.py` ET `.lean` suivis par
# git sous MyIA.AI.Notebooks/, PLUS les noms des PAQUETS (repertoires contenant
# un ``__init__.py``). Un import dont la tige est ici est un helper du depot
# (ou un module Lean local genere, ex. `Astar`, `Discrepancy`), pas une
# bibliotheque tierce. Les paquets locaux (``ict``, ``argumentation_lib``,
# ``cooperative_games``...) comptent aussi : leur nom est le dernier composant
# du chemin du ``__init__.py``. Detection STRUCTURELLE, calculee en une passe —
# jamais une liste en dur a maintenir.
def local_module_names() -> set[str]:
    try:
        out = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "ls-files", "-z", "*.py", "*.lean"],
            capture_output=True,
            check=True,
        ).stdout
    except (subprocess.CalledProcessError, FileNotFoundError):
        return set()
    prefix = "MyIA.AI.Notebooks/"
    names: set[str] = set()
    for n in out.decode("utf-8", "replace").split("\0"):
        if not n.startswith(prefix):
            continue
        parts = n.split("/")
        stem = parts[-1].rsplit(".", 1)[0]
        if stem:
            names.add(stem)
        # paquet local : le repertoire porteur de l'__init__.py est un module
        # importable sous son propre nom (ict, argumentation_lib, ...).
        if parts[-1] == "__init__.py" and len(parts) >= 2:
            pkg = parts[-2]
            if pkg:
                names.add(pkg)
    return names


# Bibliotheques « etrangeres » connues qui apparaissent dans des cellules Lean
# (carnets Python/Lean mixtes) mais ne sont ni Python ni un crate : on les met
# dans un bac `lean` a part, jamais dans le tiers Python.
_LEAN_FOREIGN = {"Mathlib"}


# --- Ponts C# : pythonnet, IKVM/Java, services HTTP -------------------------
# Declencheurs d'API C# propres. On ne cherche JAMAIS un mot nu (« PythonNet »,
# « IKVM ») : un commentaire « AUCUNE IKVM, AUCUN PythonNet » ne doit pas
# déclencher de pont. Les motifs ci-dessous sont des formes de code.

# pythonnet : creation d'un moteur / initialization / import de module Python.
_PYTHONNET_RE = re.compile(
    r"PythonEngine|Python\.CreateEngine|Python\.CreateRuntime|Py\.Initialize|Py\.Import\b"
)
# Module Python appele : Py.Import("X") / engine.Import("X") / modules.Import("X")
# / runtime.Import("X"), ou Execute("import X") / Execute("from X import ...").
_PYNET_IMPORT_RE = re.compile(
    r"""(?:Py|engine|modules|runtime)\.Import\s*\(\s*["']([A-Za-z_][A-Za-z0-9_.]*)["']"""
)
_PYNET_EXEC_RE = re.compile(
    r"""(?:Execute|ExecuteAsString|Run)\s*\(\s*["'](?:import|from)\s+([A-Za-z_][A-Za-z0-9_.]*)"""
)
# IKVM : paquet NuGet IKVM(.Image), chemin ikvm.image, ou namespace Java.X.
_IKVM_RE = re.compile(r"IKVM\.Image|#r\s*[\"']\s*nuget:\s*IKVM|ikvm\.image|\bJava\.[A-Z]")
# Bibliotheque Java : namespace Java.X.Y ou paquet org.x.y (org.chocosolver.solver).
_JAVA_LIB_RE = re.compile(
    r"\b(Java\.[A-Z][A-Za-z0-9_]*(?:\.[A-Za-z0-9_]+)*)\b"
    r"|\b(org\.[a-z][A-Za-z0-9_]*(?:\.[A-Za-z0-9_]+)*)\b"
)
# Service HTTP : types HttpClient du frameowrk .NET.
_HTTP_RE = re.compile(r"\bHttpClient\b|\bHttpRequestMessage\b|\bHttpResponseMessage\b")
# URL http(s) : on capture hote:port/chemin (la route incluse), scheme retire.
_URL_RE = re.compile(r"https?://([^\s\"'<>)]+)")


def pythonnet_bridge(source: str) -> tuple[bool, set[str]]:
    """(pont pythonnet présent, modules Python appelés depuis C#).

    Le pont est détecté par les API pythonnet (`PythonEngine`, `Py.Import`, ...).
    Les modules appelés sont lus dans `Py.Import("X")` / `Execute("import X")` et
    réduits au niveau supérieur — même granularité que :func:`python_imports`.
    Les lignes de commentaire (`#`, `//`) sont ignorées.
    """
    detected = False
    mods: set[str] = set()
    for line in source.splitlines():
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        if _PYTHONNET_RE.search(s):
            detected = True
        for rx in (_PYNET_IMPORT_RE, _PYNET_EXEC_RE):
            for m in rx.finditer(s):
                mod = m.group(1).split(".")[0]
                if mod:
                    mods.add(mod)
                    detected = True
    return detected, mods


def ikvm_bridge(source: str) -> tuple[bool, set[str]]:
    """(pont IKVM/Java présent, bibliothèques Java appelées).

    Le pont est détecté par `IKVM.Image`, un `#r "nuget: IKVM..."`, un chemin
    `ikvm.image` ou un namespace `Java.X`. Les bibliothèques Java sont lues dans
    les namespaces `Java.X.Y` et les paquets `org.x.y` (ex. `org.chocosolver.solver`),
    suffixe `.dll`/`.jar` retiré.
    """
    detected = False
    libs: set[str] = set()
    for line in source.splitlines():
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        if _IKVM_RE.search(s):
            detected = True
        for m in _JAVA_LIB_RE.finditer(s):
            lib = m.group(1) or m.group(2)
            if lib:
                libs.add(re.sub(r"\.(dll|jar)$", "", lib))
    return detected, libs


def http_bridge(source: str) -> tuple[bool, set[str]]:
    """(pont HTTP présent, endpoints appelés via HttpClient).

    Le pont est détecté par `HttpClient` / `HttpRequestMessage` /
    `HttpResponseMessage`. Les endpoints sont les URL http(s) du source, schéma
    retiré : `hote:port/chemin` (la route est incluse dans le jeton).
    """
    detected = False
    endpoints: set[str] = set()
    for line in source.splitlines():
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("//"):
            continue
        if _HTTP_RE.search(s):
            detected = True
        for m in _URL_RE.finditer(s):
            ep = m.group(1).rstrip(".,;")
            if ep:
                endpoints.add(ep)
    return detected, endpoints


@dataclasses.dataclass
class SeriesStats:
    third_party: Counter = dataclasses.field(default_factory=Counter)  # module -> carnets
    local: Counter = dataclasses.field(default_factory=Counter)        # helper du depot
    lean: Counter = dataclasses.field(default_factory=Counter)         # import Lean (Mathlib)
    nuget: Counter = dataclasses.field(default_factory=Counter)         # paquet -> carnets
    pythonnet: Counter = dataclasses.field(default_factory=Counter)     # module Python appele -> carnets
    java: Counter = dataclasses.field(default_factory=Counter)          # bibliotheque Java (IKVM) -> carnets
    http: Counter = dataclasses.field(default_factory=Counter)          # endpoint HTTP -> carnets
    n_py: int = 0         # carnets portant au moins un import 3e partie
    n_cs: int = 0         # carnets portant au moins un nuget
    n_pythonnet: int = 0  # carnets portant un pont pythonnet
    n_java: int = 0       # carnets portant un pont IKVM/Java
    n_http: int = 0       # carnets portant un pont HTTP
    n_notebooks: int = 0


def census(notebooks: list[Path], series_filter: str | None = None) -> dict[tuple[str, str], SeriesStats]:
    """Par (série, sous-série) : tiers, helpers locaux, imports Lean, nuget, ponts.

    Le comptage est par carnet distinct : un module compté une fois par carnet,
    même importé dans plusieurs cellules. La clé est `(série, sous-série)` ; la
    vue « par série » s'obtient par :func:`rollup_by_series`.
    """
    stdlib = sys.stdlib_module_names  # liste officielle du langage, pas une copie
    local = local_module_names()      # passe unique, structurelle
    stats: dict[tuple[str, str], SeriesStats] = defaultdict(SeriesStats)
    for nb in notebooks:
        rel = nb.relative_to(REPO_ROOT).as_posix()
        series = series_of(rel)
        if series_filter and series != series_filter:
            continue
        try:
            doc = json.loads(nb.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        sub = subseries_of(rel)
        st = stats[(series, sub)]
        st.n_notebooks += 1
        sources = list(cell_sources(doc))
        full = "\n".join(sources)
        py, cs = set(), set()
        for src in sources:
            py |= python_imports(src)
            cs |= nuget_packages(src)
        third = set()
        for m in py:
            if m in stdlib or m in _KERNEL_PROVIDED:
                continue
            if m in local:
                st.local[m] += 1
            elif m in _LEAN_FOREIGN:
                st.lean[m] += 1
            else:
                third.add(m)
        if third:
            st.n_py += 1
            for m in third:
                st.third_party[m] += 1
        if cs:
            st.n_cs += 1
            for p in cs:
                st.nuget[p] += 1
        # Ponts C# (pythonnet, IKVM/Java, HTTP).
        pn_detected, pn_mods = pythonnet_bridge(full)
        if pn_detected:
            st.n_pythonnet += 1
            for m in pn_mods:
                if m in stdlib or m in _KERNEL_PROVIDED or m in local:
                    continue
                st.pythonnet[m] += 1
        ikvm_detected, java_libs = ikvm_bridge(full)
        if ikvm_detected:
            st.n_java += 1
            for j in java_libs:
                st.java[j] += 1
        http_detected, endpoints = http_bridge(full)
        if http_detected:
            st.n_http += 1
            for e in endpoints:
                st.http[e] += 1
    return dict(stats)


def rollup_by_series(by_sub: dict[tuple[str, str], SeriesStats]) -> dict[str, SeriesStats]:
    """Agrège la vue (série, sous-série) en vue par série (somme des compteurs).

    Chaque carnet appartient à un seul (série, sous-série) : sommer les
    compteurs et les nombres de carnets ne double-compte donc aucun carnet.
    """
    out: dict[str, SeriesStats] = defaultdict(SeriesStats)
    for (_series, _sub), st in by_sub.items():
        agg = out[_series]
        agg.third_party += st.third_party
        agg.local += st.local
        agg.lean += st.lean
        agg.nuget += st.nuget
        agg.pythonnet += st.pythonnet
        agg.java += st.java
        agg.http += st.http
        agg.n_py += st.n_py
        agg.n_cs += st.n_cs
        agg.n_pythonnet += st.n_pythonnet
        agg.n_java += st.n_java
        agg.n_http += st.n_http
        agg.n_notebooks += st.n_notebooks
    return dict(out)


def _md_table(counter: Counter, limit: int | None = None) -> list[str]:
    rows = counter.most_common(limit)
    out = ["| nom | carnets |", "|---|---:|"]
    out += [f"| `{name}` | {n} |" for name, n in rows]
    return out


def _bridges_cell(st: SeriesStats) -> str:
    """Cellule « Ponts » compacte de la synthèse : pythonnet·IKVM·HTTP."""
    return f"{st.n_pythonnet}·{st.n_java}·{st.n_http}"


def _bridges_detail(st: SeriesStats) -> list[str]:
    """Bloc « Ponts C# » du détail : un paragraphe par pont présent."""
    out: list[str] = []
    if st.n_pythonnet:
        out.append(f"**pythonnet — {st.n_pythonnet} carnets, modules Python appelés :**")
        out.append("")
        if st.pythonnet:
            out += _md_table(st.pythonnet)
        else:
            out.append("_pont détecté, aucun module Python lis_")
        out.append("")
    if st.n_java:
        out.append(f"**IKVM / Java — {st.n_java} carnets, bibliothèques Java :**")
        out.append("")
        if st.java:
            out += _md_table(st.java)
        else:
            out.append("_pont détecté, aucune bibliothèque Java lue_")
        out.append("")
    if st.n_http:
        out.append(f"**services HTTP — {st.n_http} carnets, endpoints (hote:port/chemin) :**")
        out.append("")
        if st.http:
            out += _md_table(st.http)
        else:
            out.append("_pont détecté, aucun endpoint URL lu_")
        out.append("")
    return out


def render(by_series: dict[str, SeriesStats], by_sub: dict[tuple[str, str], SeriesStats]) -> str:
    now = _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%d %H:%MZ")
    L: list[str] = []
    L.append(f"_(généré le {now} par `rust_ecosystem_census.py`, corpus git-tracked hors `_output`/`_en`)_")
    L.append("")
    # Synthèse par série
    L.append("## Synthèse par série")
    L.append("")
    L.append("| Série | Carnets | Py (3e partie) | C# (nuget) | Ponts (pn·ikvm·http) | Top Python | Top C# |")
    L.append("|---|---:|---:|---:|---|---|---|")
    for series in sorted(by_series, key=lambda s: -by_series[s].n_notebooks):
        st = by_series[series]
        top_py = ", ".join(f"`{m}`({n})" for m, n in st.third_party.most_common(3)) or "—"
        top_cs = ", ".join(f"`{p}`({n})" for p, n in st.nuget.most_common(3)) or "—"
        L.append(f"| {series} | {st.n_notebooks} | {st.n_py} | {st.n_cs} | {_bridges_cell(st)} | {top_py} | {top_cs} |")
    L.append("")
    # Synthèse par sous-série
    L.append("## Synthèse par sous-série")
    L.append("")
    L.append("_Sous-série = répertoire de deuxième niveau ; « (racine) » = carnets à la racine de la série._")
    L.append("")
    L.append("| Série | Sous-série | Carnets | Py (3e partie) | C# (nuget) | Ponts (pn·ikvm·http) | Top Python |")
    L.append("|---|---|---:|---:|---:|---|---|")
    for (series, sub) in sorted(by_sub, key=lambda k: (-by_sub[k].n_notebooks, k[0], k[1])):
        st = by_sub[(series, sub)]
        sub_label = sub if sub else "(racine)"
        top_py = ", ".join(f"`{m}`({n})" for m, n in st.third_party.most_common(2)) or "—"
        L.append(f"| {series} | {sub_label} | {st.n_notebooks} | {st.n_py} | {st.n_cs} | {_bridges_cell(st)} | {top_py} |")
    L.append("")
    # Détail par série
    L.append("## Détail par série")
    for series in sorted(by_series, key=lambda s: -by_series[s].n_notebooks):
        st = by_series[series]
        L.append("")
        L.append(f"### {series}")
        L.append("")
        L.append(f"**Python — tiers (hors stdlib, hors helpers locaux), {st.n_py} carnets :**")
        L.append("")
        if st.third_party:
            L += _md_table(st.third_party)
        else:
            L.append("_aucun import tiers mesuré_")
        L.append("")
        L.append(f"**C# — nuget, {st.n_cs} carnets :**")
        L.append("")
        if st.nuget:
            L += _md_table(st.nuget)
        else:
            L.append("_aucun nuget mesuré_")
        bridges = _bridges_detail(st)
        if bridges:
            L.append("")
            L += bridges
        if st.local or st.lean:
            L.append("")
            L.append(f"_hors tiers — helpers du dépôt : {sum(st.local.values())} · imports Lean : {sum(st.lean.values())}_")
            if st.local:
                L.append("")
                L += _md_table(st.local)
            if st.lean:
                L.append("")
                L += _md_table(st.lean)
    return "\n".join(L)


def _stats_payload(st: SeriesStats) -> dict:
    return {
        "notebooks": st.n_notebooks,
        "notebooks_py": st.n_py,
        "notebooks_cs": st.n_cs,
        "notebooks_pythonnet": st.n_pythonnet,
        "notebooks_java": st.n_java,
        "notebooks_http": st.n_http,
        "third_party": dict(st.third_party.most_common()),
        "nuget": dict(st.nuget.most_common()),
        "pythonnet": dict(st.pythonnet.most_common()),
        "java": dict(st.java.most_common()),
        "http": dict(st.http.most_common()),
        "local": dict(st.local.most_common()),
        "lean": dict(st.lean.most_common()),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--series", help="nommer une seule série à recenser")
    ap.add_argument("--json", action="store_true", help="sortie JSON (machine)")
    ap.add_argument("--output", help="écrire le markdown dans ce fichier (document généré)")
    args = ap.parse_args()

    notebooks = iter_notebooks()
    by_sub = census(notebooks, args.series)
    by_series = rollup_by_series(by_sub)

    if args.json:
        payload = {
            "by_series": {s: _stats_payload(st) for s, st in sorted(by_series.items())},
            "by_subseries": {
                f"{s}/{sub}" if sub else f"{s}/(racine)": _stats_payload(st)
                for (s, sub), st in sorted(by_sub.items())
            },
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    elif args.output:
        doc = render(by_series, by_sub)
        out_path = Path(args.output)
        if not out_path.is_absolute():
            out_path = REPO_ROOT / out_path
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(doc, encoding="utf-8")
        print(f"écrit : {out_path.relative_to(REPO_ROOT).as_posix()} ({len(doc)} octets)")
    else:
        print(render(by_series, by_sub))
    return 0


if __name__ == "__main__":
    sys.exit(main())