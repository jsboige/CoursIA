#!/usr/bin/env python3
"""Qualification des bibliotheques d'une page du tapis Rust (#32251).

Ce que fait ce module
---------------------

Il repond a UNE question, par page du tapis : **quelles bibliotheques le
carnet Python de cette page (et son jumeau C#) utilise-t-elles ?** La
reponse vient du corpus local, jamais du reseau : on relit les cellules des
carnets et on en tire les dependances tierces (modules Python, paquets
NuGet, ponts pythonnet / IKVM / HTTP).

L'inventaire de reference est celui de `rust_ecosystem_census.py` (#32250) :
le meme code d'extraction, mais **par carnet** au lieu de par sous-serie. Le
census agrege ; ce module ne agrege pas, parce que la colonne du tapis porte
une page, pas une serie.

Ce que ce module ne fait pas
-----------------------------

Il ne choisit **aucune** crate. La colonne « cible Rust » reste le registre
`rust_crate_map.d/` (tranche 2 du dispatch c0378) : une bibliotheque sans
entree garde « a qualifier » et la porte reste fermee par defaut.

Garde de lecture
----------------

Une bibliotheque trouvee dans **un seul** des deux carnets est notee
`python` ou `csharp` ; dans les deux, elle est notee `pont`. Un pont n'est
pas une bibliotheque : c'est un mecanisme par lequel C# appelle Python ou
Java. Le module distingue les trois, il ne les melange jamais.

Usage
-----

    python scripts/notebook_tools/rust_tapis_bibliotheques.py --json
    python scripts/notebook_tools/rust_tapis_bibliotheques.py --page SMT-01-Introduction

Le module est **pur** : pas de reseau, pas d'ecriture, pas d'horloge. Il ne
lit que l'arbre de travail et le registre `git ls-files` du depot.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

# `scripts/notebook_tools/notebook_tools.py` (un FICHIER) masque le paquet
# `notebook_tools` : un `from notebook_tools import ...` trouve le fichier
# et non le dossier. On importe donc le module par son chemin de fichier.
# L'enregistrement dans `sys.modules` precede l'execution : `@dataclass`
# cherche la classe par `cls.__module__` dans `sys.modules`, et echoue sur
# un module absent du registre.
import importlib.util  # noqa: E402

_CENSUS_PATH = Path(__file__).resolve().parent / "rust_ecosystem_census.py"
_spec = importlib.util.spec_from_file_location("_rust_ecosystem_census", _CENSUS_PATH)
assert _spec is not None and _spec.loader is not None
census = importlib.util.module_from_spec(_spec)
sys.modules["_rust_ecosystem_census"] = census
_spec.loader.exec_module(census)

#: Racine des carnets, relative au depot.
RACINE_NOTEBOOKS = "MyIA.AI.Notebooks/"


@dataclass(frozen=True)
class Dependance:
    """Une bibliotheque, et les deux carnets qui l'utilisent."""

    nom: str
    cote: str  # "python" | "csharp" | "pont"
    nature: str  # "module" | "nuget" | "java" | "http"

    def __str__(self) -> str:
        return f"{self.nom} ({self.cote})"


@dataclass
class Qualification:
    """Les bibliotheques d'une page, par carnet."""

    page: str
    python: str | None = None
    csharp: str | None = None
    dependances: list[Dependance] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)

    def rendu(self) -> str:
        """La valeur de la colonne « Bibliotheques » du tapis.

        Une page sans carnet Python ne peut pas etre qualifiee par ce
        module : elle garde « a qualifier », jamais une liste vide qui
        dirait « aucune bibliotheque » (faux affirmatif).
        """
        if not self.dependances:
            return "a qualifier"
        noms = sorted({d.nom for d in self.dependances})
        return ", ".join(noms)


# --------------------------------------------------------------------------
# La lecture du corpus
# --------------------------------------------------------------------------

def _suivis() -> set[str]:
    """Les fichiers suivis de l'arbre (sous forme de chemins relatifs POSIX)."""
    try:
        out = subprocess.run(
            ["git", "-C", str(REPO_ROOT), "ls-files", "-z"],
            capture_output=True, check=True, timeout=180,
        ).stdout
    except (subprocess.CalledProcessError, FileNotFoundError):
        return set()
    return {n for n in out.decode("utf-8", "replace").split("\0") if n}


def _sources(chemin_rel: str, racine: Path | None = None) -> list[str]:
    """Les sources des cellules de code d'un carnet (lecture seule)."""
    base = racine or REPO_ROOT
    fichier = base / chemin_rel
    try:
        doc = json.loads(fichier.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return []
    return list(census.cell_sources(doc))


def _dependances_python(sources: list[str], locaux: set[str]) -> set[str]:
    """Les modules tierces d'un carnet Python (hors stdlib et hors depot)."""
    stdlib = sys.stdlib_module_names
    tiers: set[str] = set()
    for src in sources:
        for module in census.python_imports(src):
            if module in stdlib or module in census._KERNEL_PROVIDED:
                continue
            if module in locaux:
                continue
            tiers.add(module)
    return tiers


def _dependances_nuget(sources: list[str]) -> set[str]:
    """Les paquets NuGet d'un carnet C#."""
    resultat: set[str] = set()
    for src in sources:
        resultat |= census.nuget_packages(src)
    return resultat


def _ponts(sources: list[str]) -> tuple[set[str], set[str], set[str]]:
    """(modules Python appeles depuis C#, bibliotheques Java, services HTTP)."""
    complet = "\n".join(sources)
    _, modules = census.pythonnet_bridge(complet)
    _, java = census.ikvm_bridge(complet)
    _, http = census.http_bridge(complet)
    return modules, java, http


# --------------------------------------------------------------------------
# La qualification
# --------------------------------------------------------------------------

def qualifier_page(page: str, chemin_python: str | None,
                   chemin_csharp: str | None, locaux: set[str],
                   racine: Path | None = None) -> Qualification:
    """Qualifie UNE page : ses dependances, et leur cote.

    Le cote d'une dependance est decide par les **deux** carnets :

    - dans le carnet Python seulement -> `python` ;
    - dans le carnet C# seulement -> `csharp` ;
    - dans les deux -> `pont` (le C# appelle le Python).

    Une dependance trouvee dans un carnet **qui n'existe pas** ne compte
    pas : une page sans carnet Python est « a qualifier », pas « sans
    bibliotheque ».
    """
    qual = Qualification(page=page, python=chemin_python, csharp=chemin_csharp)

    if chemin_python is None and chemin_csharp is None:
        qual.notes.append("aucun carnet de reference : page non qualifiable")
        return qual
    if chemin_python is None:
        qual.notes.append(
            "aucun carnet Python : la bibliotheque de la page reste "
            "a qualifier (une liste vide dirait « aucune dependance »)")

    modules_py: set[str] = set()
    java: set[str] = set()
    http: set[str] = set()
    if chemin_python is not None:
        sources_py = _sources(chemin_python, racine)
        modules_py = _dependances_python(sources_py, locaux)
        # Les ponts sont calcules sur **chaque** carnet, comme le census :
        # un carnet Python peut appeler un service HTTP (une API de
        # recherche, un LLM), et ce service est une dependance de la page.
        _, java_py, http_py = _ponts(sources_py)
        java |= java_py
        http |= http_py

    modules_cs: set[str] = set()
    nuget: set[str] = set()
    if chemin_csharp is not None:
        sources_cs = _sources(chemin_csharp, racine)
        # Un carnet C# peut **lui-meme** importer un module Python (une
        # cellule `import numpy` dans un notebook C#) : ce module est une
        # dependance de la page, cote `csharp`. Ne pas le perdre -- c'est
        # la seule source de dependances d'une page sans carnet Python.
        modules_cs |= _dependances_python(sources_cs, locaux)
        modules_cs_pont, java_cs, http_cs = _ponts(sources_cs)
        java |= java_cs
        http |= http_cs
        nuget = _dependances_nuget(sources_cs)
        # Un pont pythonnet appelle un module Python : ce module est une
        # dependance de la page, cote `csharp` (il n'est appele QUE par le
        # C#). Il est filtre comme les imports : hors stdlib, hors noyau,
        # hors helpers du depot.
        modules_cs |= {m for m in modules_cs_pont
                       if m not in sys.stdlib_module_names
                       and m not in census._KERNEL_PROVIDED
                       and m not in locaux}
        modules_cs = {m for m in modules_cs
                      if m not in sys.stdlib_module_names
                      and m not in census._KERNEL_PROVIDED
                      and m not in locaux}

    for module in sorted(modules_py | modules_cs):
        if module in modules_py and module in modules_cs:
            cote = "pont"
        elif module in modules_py:
            cote = "python"
        else:
            cote = "csharp"
        qual.dependances.append(Dependance(nom=module, cote=cote, nature="module"))

    for paquet in sorted(nuget):
        qual.dependances.append(Dependance(nom=paquet, cote="csharp", nature="nuget"))
    for bibliotheque in sorted(java):
        qual.dependances.append(Dependance(nom=bibliotheque, cote="csharp",
                                            nature="java"))
    for service in sorted(http):
        qual.dependances.append(Dependance(nom=service, cote="csharp", nature="http"))

    return qual


def qualifier_pages(pages: list[dict]) -> list[Qualification]:
    """Qualifie une liste de pages du tapis.

    Chaque page est un dict avec au moins les cles `page`, `python` et
    `csharp` (les chemins relatifs des carnets, `None` quand le carnet
    n'existe pas).
    """
    locaux = census.local_module_names()
    resultat: list[Qualification] = []
    for entree in pages:
        resultat.append(qualifier_page(
            str(entree["page"]), entree.get("python"), entree.get("csharp"), locaux))
    return resultat


def _pages_du_tapis(repo: Path) -> list[dict]:
    """Les pages du tapis, lues depuis l'organe (import, pas de reimplementation).

    L'organe `scripts/coordination/rust_tapis.py` est la source unique de la
    liste des pages ; ce module ne la recalcule pas, il la consomme. Si
    l'organe n'est pas importable (il vit dans un autre paquet), on rend une
    liste vide plutot que de deviner.
    """
    sys.path.insert(0, str(repo / "scripts"))
    try:
        from coordination import rust_tapis as rt  # noqa: E402
    except ImportError:
        return []
    suivis = rt._fichiers_tracked(str(repo))
    return [
        {
            "page": page.nom,
            "python": page.chemin_python,
            "csharp": page.chemin_csharp,
            "station": page.station,
            "serie": page.serie,
        }
        for page in rt.pool_pages(suivis)
    ]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(REPO_ROOT), help="racine du depot")
    ap.add_argument("--json", action="store_true", help="sortie JSON (machine)")
    ap.add_argument("--page", help="une page seule, par son nom")
    args = ap.parse_args(argv)

    repo = Path(args.repo)
    pages = _pages_du_tapis(repo)
    if args.page:
        pages = [p for p in pages if p["page"] == args.page]
    if not pages:
        print("aucune page a qualifier", file=sys.stderr)
        return 1

    qualifications = qualifier_pages(pages)
    if args.json:
        print(json.dumps(
            [
                {
                    "page": q.page,
                    "python": q.python,
                    "csharp": q.csharp,
                    "bibliotheques": q.rendu(),
                    "dependances": [
                        {"nom": d.nom, "cote": d.cote, "nature": d.nature}
                        for d in q.dependances
                    ],
                    "notes": q.notes,
                }
                for q in qualifications
            ],
            indent=2, ensure_ascii=False,
        ))
        return 0

    for qual in qualifications:
        print(f"{qual.page} : {qual.rendu()}")
        for note in qual.notes:
            print(f"    ({note})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
