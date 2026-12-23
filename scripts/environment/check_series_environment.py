#!/usr/bin/env python3
"""Controle d'environnement par serie — ce qui manque pour executer les carnets.

Le script repond a une question posee par les etudiants et par le poste de
demonstration : « je clone le depot, je lance le carnet, ca plante — qu'est-ce
qui manque exactement ? ». Il ne devine pas et ne contourne rien : chaque
ligne du rapport est une MESURE (un noyau installe, une distribution
presente, un import introuvable) avec son remede.

Usage :
    python scripts/environment/check_series_environment.py --liste
    python scripts/environment/check_series_environment.py --serie Search
    python scripts/environment/check_series_environment.py --serie SymbolicAI --part Lean
    python scripts/environment/check_series_environment.py --serie Search --json

Portee : lecture seule (aucun ecrit, aucun reseau hors `jupyter kernelspec list`).
Codes de sortie : 0 = rien ne manque ; 1 = des elements manquent ; 2 = usage
ou serie introuvable.

Ancres :
  - `scripts/environment/setup_environment.ps1|.sh` — l'installation de base ;
  - `scripts/environment/audit_environment.ps1|.sh` — le diagnostic general ;
  - `docs/reference/kernels-runtime.md` — les noyaux, les envs conda dedies et
    les pieges par famille de noyau.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS_ROOT = REPO_ROOT / "MyIA.AI.Notebooks"

# Version minimale du Python des carnets (CLAUDE.md §E : Python 3.10+).
PYTHON_MIN = (3, 10)

# Familles de noyaux : ce que le nom du kernelspec permet de deduire.
FAMILLE_DOTNET = ".net-"
FAMILLE_RUST = "rust"
FAMILLE_LEAN = "lean"
PYTHON_NOYAUX = {"python3", "python"}

# Import de premier niveau : `from a.b import c` -> `a`.
IMPORT_RE = re.compile(
    r"^\s*(?:from\s+([A-Za-z_][\w]*)(?:\.[\w]*)?\s+import|import\s+([A-Za-z_][\w]*))",
    re.M,
)

# Une cellule Python peut contenir un AUTRE langage dans une chaine (le snippet
# Lean d'un carnet Python, par exemple). On retire chaines et commentaires
# avant de chercher les imports, sinon on compterait des imports fictifs.
TRIPLE_RE = re.compile(r"('''|\"\"\").*?\1", re.S)
COMMENT_RE = re.compile(r"#.*$", re.M)
STRING_RE = re.compile(r"'[^'\n]*'|\"[^\"\n]*\"")


def nettoyer_source_python(source: str) -> str:
    """Retire chaines de caracteres et commentaires d'une source Python."""
    source = TRIPLE_RE.sub(" ", source)
    source = COMMENT_RE.sub(" ", source)
    source = STRING_RE.sub(" ", source)
    return source


# Module -> distribution, quand les deux noms different. Cas connus du depot ;
# une entree absente n'est pas un defaut : le controle bascule alors en
# « a verifier » plutot que d'inventer un nom de paquet.
ALIAS_DISTRIBUTION = {
    "automata": "automata-lib",
    "constraint": "python-constraint",
    "cv2": "opencv-python",
    "dotenv": "python-dotenv",
    "fitz": "pymupdf",
    "mpl_toolkits": "matplotlib",
    "PIL": "pillow",
    "pysat": "python-sat",
    "sklearn": "scikit-learn",
    "yaml": "pyyaml",
    "z3": "z3-solver",
}

# Ligne de requirements : nom, extras, version, marqueur inline.
REQUIREMENT_RE = re.compile(
    r"^\s*(?P<name>[A-Za-z0-9][A-Za-z0-9._-]*)\s*(?P<extras>\[[^\]]*\])?"
    r"\s*(?P<spec>(?:[<>=!~]=?|===)\s*[^#]+)?"
)

# Normalisation PEP 503 des noms de distributions.
def normaliser(nom: str) -> str:
    return re.sub(r"[-_.]+", "-", nom).lower()


@dataclass
class Verdict:
    """Une ligne du rapport : un etat, une preuve, un remede."""

    etat: str  # "OK" | "MANQUE" | "A VERIFIER" | "INFO"
    sujet: str
    detail: str = ""
    remede: str = ""

    def ligne(self) -> str:
        base = f"[{self.etat:^9}] {self.sujet}"
        if self.detail:
            base += f" — {self.detail}"
        if self.remede:
            base += f"\n{'':>13}-> {self.remede}"
        return base


@dataclass
class Rapport:
    serie: str
    perimetre: str
    interpreteur: str = ""
    python_version: str = ""
    verdaicts: list[Verdict] = field(default_factory=list)

    def ajouter(self, etat: str, sujet: str, detail: str = "", remede: str = "") -> None:
        self.verdaicts.append(Verdict(etat, sujet, detail, remede))

    @property
    def manquants(self) -> list[Verdict]:
        return [v for v in self.verdaicts if v.etat == "MANQUE"]

    def rendu(self) -> str:
        lignes = [
            f"Serie : {self.serie}  (perimetre : {self.perimetre})",
            f"Interpreteur : {self.interpreteur}  (Python {self.python_version})",
            "",
        ]
        for v in self.verdaicts:
            lignes.append(v.ligne())
        lignes.append("")
        if self.manquants:
            lignes.append(
                f"RESULTAT : {len(self.manquants)} element(s) manquent — "
                "voir les remedes ci-dessus."
            )
        else:
            lignes.append("RESULTAT : rien ne manque pour la partie vérifiable.")
        return "\n".join(lignes)

    def json(self) -> dict:
        return {
            "serie": self.serie,
            "perimetre": self.perimetre,
            "interpreteur": self.interpreteur,
            "python_version": self.python_version,
            "manque": len(self.manquants),
            "verdaicts": [
                {
                    "etat": v.etat,
                    "sujet": v.sujet,
                    "detail": v.detail,
                    "remede": v.remede,
                }
                for v in self.verdaicts
            ],
        }


# --------------------------------------------------------------- decouverte --

def lister_series() -> list[str]:
    """Series du depot qui portent au moins un carnet."""
    if not NOTEBOOKS_ROOT.is_dir():
        return []
    noms = []
    for d in sorted(NOTEBOOKS_ROOT.iterdir()):
        if not d.is_dir():
            continue
        if any(d.rglob("*.ipynb")):
            noms.append(d.name)
    return noms


def resoudre_perimetre(serie: str, part: str | None) -> Path:
    """Racine du perimetre : la serie, ou l'un de ses sous-dossiers."""
    racine = NOTEBOOKS_ROOT / serie
    if not racine.is_dir():
        raise FileNotFoundError(f"serie inconnue : {serie}")
    if not part:
        return racine
    candidat = racine / part
    if not candidat.is_dir():
        raise FileNotFoundError(f"partie inconnue : {serie}/{part}")
    return candidat


def parties(serie: str) -> list[str]:
    racine = NOTEBOOKS_ROOT / serie
    if not racine.is_dir():
        return []
    return sorted(d.name for d in racine.iterdir() if d.is_dir() and any(d.rglob("*.ipynb")))


def carnets(perimetre: Path) -> list[Path]:
    return sorted(perimetre.rglob("*.ipynb"))


# ------------------------------------------------------------------ noyaux --

def kernelspecs_des(carnets: list[Path]) -> dict[str, int]:
    """Noms de kernelspec demandes par les carnets, avec le nombre d'appelants."""
    compte: dict[str, int] = {}
    for nb in carnets:
        try:
            data = json.loads(nb.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        meta = data.get("metadata") or {}
        spec = meta.get("kernelspec") or {}
        nom = spec.get("name") or ""
        if not nom:
            lang = (meta.get("language_info") or {}).get("name") or ""
            nom = "python3" if lang.lower().startswith("python") else lang
        if nom:
            compte[nom] = compte.get(nom, 0) + 1
    return dict(sorted(compte.items(), key=lambda kv: (-kv[1], kv[0])))


def kernels_installes() -> dict[str, str] | None:
    """Kernelspecs installes (nom -> chemin). None si jupyter est absent."""
    if not (shutil.which("jupyter") or shutil.which("jupyter.exe")):
        return None
    try:
        brut = subprocess.run(
            ["jupyter", "kernelspec", "list", "--json"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=120,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if brut.returncode != 0:
        return None
    try:
        data = json.loads(brut.stdout or "{}")
    except ValueError:
        return None
    specs = (data.get("kernelspecs") or {})
    return {k: (v.get("resource_dir") or "") for k, v in specs.items()}


# -------------------------------------------------------------- packages ----

def requirements_du_perimetre(perimetre: Path) -> dict[str, list[str]]:
    """Fichiers requirements du perimetre -> distributions declarees."""
    sortie: dict[str, list[str]] = {}
    for f in sorted(perimetre.rglob("requirements*.txt")):
        sortie[str(f.relative_to(REPO_ROOT))] = lire_requirements(f)
    return sortie


def lire_requirements(fichier: Path) -> list[str]:
    """Noms de distributions declares, hors commentaires et options pip."""
    noms: list[str] = []
    for ligne in fichier.read_text(encoding="utf-8", errors="replace").splitlines():
        ligne = ligne.split("#", 1)[0].strip()
        if not ligne or ligne.startswith("-"):
            continue
        if "://" in ligne:  # URL directe : pas de nom de distribution fiable
            continue
        m = REQUIREMENT_RE.match(ligne)
        if m:
            noms.append(m.group("name"))
    return noms


def distributions_installees() -> dict[str, str]:
    """Distributions installees dans l'interpreteur courant : nom normalise -> version."""
    from importlib import metadata

    installees: dict[str, str] = {}
    for dist in metadata.distributions():
        nom = dist.metadata.get("Name") if dist.metadata else None
        if not nom:
            continue
        installees.setdefault(normaliser(nom), dist.version or "?")
    return installees


def modules_par_distribution() -> dict[str, list[str]]:
    """Module de premier niveau -> distributions qui le fournissent."""
    from importlib import metadata

    try:
        table = metadata.packages_distributions()
    except Exception:  # pragma: no cover - dependance de la stdlib
        return {}
    return {k: list(v) for k, v in table.items()}


# --------------------------------------------------------------- imports ----

def imports_des(carnets: list[Path]) -> dict[str, list[Path]]:
    """Modules de premier niveau importes par les carnets PYTHON.

    Seuls les carnets de noyau Python sont lus : une cellule C#, Rust ou Lean
    contient des notations qui ne sont pas des imports Python (`Mathlib`,
    `Astar`, `Discrepancy` ...) et les compterici re porterait a faux.
    La valeur est la liste des dossiers de carnets ou l'import apparait :
    c'est elle qui permet de dire si le module est un helper local.
    """
    trouve: dict[str, list[Path]] = {}
    for nb in carnets:
        try:
            data = json.loads(nb.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        meta = data.get("metadata") or {}
        spec = meta.get("kernelspec") or {}
        langage = (
            spec.get("language")
            or (meta.get("language_info") or {}).get("name")
            or ""
        ).lower()
        if langage and not langage.startswith("python"):
            continue
        for cellule in data.get("cells") or []:
            if cellule.get("cell_type") != "code":
                continue
            source = nettoyer_source_python("".join(cellule.get("source") or []))
            for m in IMPORT_RE.finditer(source):
                nom = (m.group(1) or m.group(2) or "").split(".")[0]
                if nom and not nom.startswith("__"):
                    trouve.setdefault(nom, []).append(nb.parent)
    return dict(sorted(trouve.items(), key=lambda kv: (-len(kv[1]), kv[0])))


def est_local(nom: str, dossiers: list[Path], perimetre: Path) -> bool:
    """Le module existe-t-il dans l'arbre du depot (helper local, pas un paquet) ?

    Un helper vit souvent a cote du carnet qui l'utilise, mais certains
    series importent leurs outils depuis `scripts/` (via un `sys.path` ajuste
    dans la cellule) : la recherche porte donc sur tout le depot, indexe une
    seule fois par execution.
    """
    return nom in index_modules_locaux()


@lru_cache(maxsize=1)
def index_modules_locaux() -> frozenset[str]:
    """Noms de modules presents dans le depot (fichiers `.py` et paquets)."""
    noms: set[str] = set()
    for chemin in REPO_ROOT.rglob("*.py"):
        if ".git" in chemin.parts or ".tmp" in chemin.parts:
            continue
        noms.add(chemin.stem)
        if chemin.name == "__init__.py" and len(chemin.parts) > 1:
            noms.add(chemin.parent.name)
    return frozenset(noms)


def importable(nom: str) -> bool:
    """Le module est-il importable dans l'interpreteur courant ?"""
    import importlib.util

    try:
        return importlib.util.find_spec(nom) is not None
    except (ImportError, ValueError, AttributeError):
        return False


# --------------------------------------------------------------- outils -----

def conda_envs() -> list[str] | None:
    """Noms des envs conda presents. None si conda est absent."""
    if not (shutil.which("conda") or shutil.which("conda.exe")):
        return None
    try:
        brut = subprocess.run(
            ["conda", "env", "list"], capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=180,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    if brut.returncode != 0:
        return None
    noms = []
    for ligne in brut.stdout.splitlines():
        m = re.match(r"^\s*([A-Za-z0-9._-]+)\s+\S", ligne)
        if m and not ligne.strip().startswith("#"):
            noms.append(m.group(1))
    return noms


def outils_dotnet() -> tuple[bool, bool]:
    """(dotnet sur le PATH, outil Microsoft.dotnet-interactive installe)."""
    if not shutil.which("dotnet"):
        return False, False
    try:
        brut = subprocess.run(
            ["dotnet", "tool", "list", "--global"], capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=120,
        )
    except (OSError, subprocess.SubprocessError):
        return True, False
    return True, "dotnet-interactive" in (brut.stdout or "")


# ---------------------------------------------------------------- controle --

def controler(serie: str, part: str | None) -> Rapport:
    perimetre = resoudre_perimetre(serie, part)
    les_carnets = carnets(perimetre)
    rapport = Rapport(
        serie=serie,
        perimetre=str(perimetre.relative_to(REPO_ROOT)),
        interpreteur=sys.executable,
        python_version=".".join(str(v) for v in sys.version_info[:3]),
    )

    # --- base : Python -----------------------------------------------------
    if sys.version_info[:2] >= PYTHON_MIN:
        rapport.ajouter("OK", "Python", f"{rapport.python_version} (>= 3.10)")
    else:
        rapport.ajouter(
            "MANQUE", "Python",
            f"{rapport.python_version}, il faut >= 3.10",
            "installez Python 3.10+ (ou conda create -n coursia python=3.11)",
        )

    # --- notebooks decouverts ---------------------------------------------
    rapport.ajouter("INFO", "Carnets", f"{len(les_carnets)} carnet(s) dans le perimetre")

    # --- noyaux ------------------------------------------------------------
    demandes = kernelspecs_des(les_carnets)
    installes = kernels_installes()
    windows = platform.system() == "Windows"
    if installes is None:
        rapport.ajouter(
            "MANQUE", "Jupyter", "la commande `jupyter` est introuvable",
            "pip install jupyterlab (ou conda install -c conda-forge jupyterlab)",
        )
        installes = {}
    else:
        rapport.ajouter("OK", "Jupyter", f"{len(installes)} kernelspec(s) installe(s)")
    for nom, nb in demandes.items():
        if nom in installes:
            rapport.ajouter("OK", f"Noyau {nom}", f"{nb} carnet(s)")
            continue
        famille = famille_du_noyau(nom)
        if famille == "lean":
            via_wsl = " (WSL)" if windows else ""
            avec_wsl = " + WSL" if windows else ""
            rapport.ajouter(
                "MANQUE", f"Noyau {nom}", f"{nb} carnet(s) — famille Lean{via_wsl}",
                f"voir docs/reference/kernels-runtime.md § Lean : elan{avec_wsl}, "
                "puis jupyter kernelspec install",
            )
        elif famille == "dotnet":
            rapport.ajouter(
                "MANQUE", f"Noyau {nom}", f"{nb} carnet(s) — .NET Interactive",
                "dotnet tool install --global Microsoft.dotnet-interactive",
            )
        elif famille == "rust":
            rapport.ajouter(
                "MANQUE", f"Noyau {nom}", f"{nb} carnet(s) — noyau Rust (evcxr)",
                "voir docs/reference/kernels-runtime.md § Rust (evcxr)",
            )
        elif famille == "wsl" and not windows:
            rapport.ajouter(
                "MANQUE", f"Noyau {nom}", f"{nb} carnet(s) — noyau Python nomme pour WSL",
                f"python -m ipykernel install --user --name {nom}",
            )
        elif famille == "wsl":
            rapport.ajouter(
                "MANQUE", f"Noyau {nom}", f"{nb} carnet(s) — noyau Python sous WSL",
                "installez le noyau dans l'env WSL : "
                "wsl -e python -m ipykernel install --user --name "
                f"{nom}",
            )
        else:
            rapport.ajouter(
                "MANQUE", f"Noyau {nom}", f"{nb} carnet(s)",
                f"environnement dedie `{nom}` : conda create -n {nom} python=3.11 "
                "puis jupyter kernelspec install --user",
            )

    # --- outils des familles de noyaux -------------------------------------
    familles = {famille_du_noyau(n) for n in demandes}
    if "dotnet" in familles:
        dotnet_ok, outil_ok = outils_dotnet()
        if not dotnet_ok:
            rapport.ajouter(
                "MANQUE", "SDK .NET", "`dotnet` est introuvable sur le PATH",
                "installez le SDK .NET 9 : https://dotnet.microsoft.com/download",
            )
        elif not outil_ok:
            rapport.ajouter(
                "MANQUE", "Outil .NET Interactive", "`dotnet tool list --global` ne le porte pas",
                "dotnet tool install --global Microsoft.dotnet-interactive",
            )
        else:
            rapport.ajouter("OK", "Outil .NET Interactive", "dotnet-interactive installe")
    if "rust" in familles and os.name == "nt":
        if shutil.which("dlltool") or shutil.which("llvm-dlltool"):
            rapport.ajouter("OK", "dlltool", "LLVM-MinGW est sur le PATH")
        else:
            rapport.ajouter(
                "MANQUE", "dlltool", "le noyau Rust ne compile pas sans (piege Windows connu)",
                "voir docs/reference/kernels-runtime.md § Rust : LLVM-MinGW puis alias "
                "llvm-dlltool.exe / llvm-windres.exe",
            )
    if "lean" in familles:
        if not windows:
            controler_lean_natif(rapport)
        elif shutil.which("wsl") or shutil.which("wsl.exe"):
            rapport.ajouter("A VERIFIER", "Lean / WSL", "WSL est sur le PATH")
            rapport.ajouter(
                "A VERIFIER", "Lean (elan)", "l'elan/lean dans WSL n'est pas mesure ici",
                "wsl -e lean --version",
            )
        else:
            rapport.ajouter(
                "MANQUE", "WSL", "`wsl` est introuvable — les noyaux lean4-* en dependent",
                "wsl --install -d Ubuntu",
            )

    # --- distributions declarees ------------------------------------------
    installees = distributions_installees()
    requirements = requirements_du_perimetre(perimetre)
    for fichier, noms in requirements.items():
        manquants = []
        for nom in noms:
            if normaliser(nom) not in installees:
                manquants.append(nom)
        if not manquants:
            rapport.ajouter("OK", f"Requirements {fichier}", f"{len(noms)} distribution(s)")
        else:
            rapport.ajouter(
                "MANQUE", f"Requirements {fichier}",
                f"{len(manquants)}/{len(noms)} absentes : " + ", ".join(sorted(manquants)),
                f"pip install -r {fichier}",
            )

    # --- imports tiers -----------------------------------------------------
    tables = modules_par_distribution()
    declares = {normaliser(n) for noms in requirements.values() for n in noms}
    tiers: list[tuple[str, str]] = []  # (module, distribution attendue ou "")
    for nom, dossiers in imports_des(les_carnets).items():
        if nom in sys.stdlib_module_names or est_local(nom, dossiers, perimetre):
            continue
        if nom in tables or importable(nom):
            continue
        attendu = ALIAS_DISTRIBUTION.get(nom, nom)
        if normaliser(attendu) in declares:
            tiers.append((nom, attendu))
        else:
            tiers.append((nom, ""))
    manquants_imports = [(m, d) for m, d in tiers if d]
    a_verifier_imports = [m for m, d in tiers if not d]
    if manquants_imports:
        rapport.ajouter(
            "MANQUE", "Imports tiers declares et introuvables",
            f"{len(manquants_imports)} dependances : "
            + ", ".join(f"{m} ({d})" for m, d in manquants_imports),
            "pip install " + " ".join(d for _, d in manquants_imports)
            + " — ou le requirements de la serie",
        )
    if a_verifier_imports:
        rapport.ajouter(
            "A VERIFIER", "Imports introuvables, non declares",
            f"{len(a_verifier_imports)} dependances : " + ", ".join(a_verifier_imports),
            "dependance optionnelle ou dependance hors requirements : "
            "verifiez le carnet qui l'utilise avant de l'installer",
        )
    if not tiers:
        rapport.ajouter("OK", "Imports tiers", "tous importables dans l'interpreteur courant")

    # --- envs conda dedies -------------------------------------------------
    envs = conda_envs()
    if envs is None:
        rapport.ajouter(
            "A VERIFIER", "Envs conda", "conda est introuvable : envs dedies non mesures",
            "les noyaux customs (coursia-argumentanalysis, pyphi, ...) exigent conda",
        )
    else:
        attendus = sorted({
            n for n in demandes
            if famille_du_noyau(n) == "env" and n not in PYTHON_NOYAUX
        })
        absents = [n for n in attendus if n not in envs]
        if absents:
            rapport.ajouter(
                "MANQUE", "Envs conda dedies",
                f"{len(absents)} absent(s) : " + ", ".join(absents),
                "conda create -n <nom> python=3.11 puis jupyter kernelspec install --user ; "
                "cf. docs/reference/kernels-runtime.md",
            )
        elif attendus:
            rapport.ajouter("OK", "Envs conda dedies", f"{len(attendus)} present(s)")

    return rapport


def controler_lean_natif(rapport: Rapport) -> None:
    """Hors Windows, Lean est natif : PATH d'abord, puis `~/.elan/bin`."""
    elan_bin = str(Path.home() / ".elan" / "bin")
    executable = shutil.which("lake") or shutil.which("lean")
    hors_path = ""
    if executable is None:
        executable = shutil.which("lake", path=elan_bin) or shutil.which("lean", path=elan_bin)
        hors_path = " (hors du PATH : ajoutez ~/.elan/bin)"
    if executable is None:
        rapport.ajouter(
            "MANQUE", "Lean (elan)",
            "`lake` et `lean` introuvables (PATH et ~/.elan/bin)",
            "installez elan (https://github.com/leanprover/elan) puis "
            "elan toolchain install stable",
        )
        return
    outil = Path(executable).name
    try:
        sortie = subprocess.run(
            [executable, "--version"], check=False, capture_output=True,
            text=True, encoding="utf-8", errors="replace", timeout=30,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        echec = type(exc).__name__
    else:
        echec = "" if sortie.returncode == 0 else f"rc={sortie.returncode}"
    if echec:
        rapport.ajouter(
            "MANQUE", "Lean (elan)", f"`{outil} --version` en echec : {echec}{hors_path}",
            "elan toolchain install stable",
        )
        return
    rapport.ajouter("OK", "Lean (elan)", f"{sortie.stdout.strip()}{hors_path}")


def famille_du_noyau(nom: str) -> str:
    """La famille d'un kernelspec, deduite de son nom."""
    if nom.startswith(FAMILLE_DOTNET):
        return "dotnet"
    if nom.startswith(FAMILLE_RUST):
        return "rust"
    if nom.startswith(FAMILLE_LEAN) or "lean" in nom:
        return "lean"
    if "wsl" in nom:
        return "wsl"
    if nom in PYTHON_NOYAUX:
        return "python"
    return "env"


# ------------------------------------------------------------------- CLI ----

def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(
        description="Controle d'environnement par serie : ce qui manque pour executer "
                    "les carnets (lecture seule).",
    )
    analyseur.add_argument("--serie", help="nom de la serie (ex. Search, SymbolicAI)")
    analyseur.add_argument("--part", help="sous-dossier de la serie (ex. Lean)")
    analyseur.add_argument("--liste", action="store_true", help="lister les series disponibles")
    analyseur.add_argument("--parties", action="store_true",
                           help="lister les sous-dossiers d'une serie")
    analyseur.add_argument("--json", action="store_true", help="sortie JSON")
    args = analyseur.parse_args(argv)

    if args.liste:
        for nom in lister_series():
            print(nom)
        return 0

    if args.parties:
        if not args.serie:
            analyseur.error("--parties exige --serie")
        for nom in parties(args.serie):
            print(nom)
        return 0

    if not args.serie:
        analyseur.error("--serie est obligatoire (ou --liste)")

    try:
        rapport = controler(args.serie, args.part)
    except FileNotFoundError as exc:
        print(f"ERREUR : {exc}", file=sys.stderr)
        print(f"Series disponibles : {', '.join(lister_series())}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(rapport.json(), ensure_ascii=False, indent=2))
    else:
        print(rapport.rendu())
    return 1 if rapport.manquants else 0


if __name__ == "__main__":
    raise SystemExit(main())
