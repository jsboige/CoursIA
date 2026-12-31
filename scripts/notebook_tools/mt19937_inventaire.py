"""Copies C# de MT19937 du depot : inventaire, exclusions, ecarts connus, extraction.

Donnees et lecture des carnets pour `mt19937_confrontation.py`, qui compile les
copies et les juge. Ce module ne demande ni dotnet ni numpy.
"""
from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path

# ------------------------------------------------------------------ inventaire
MT_RE = re.compile(r"9908_?b0df|1812433253|2567483615", re.I)
_ICT = "MyIA.AI.Notebooks/IIT/ICT-Series"


@dataclass(frozen=True)
class Copie:
    nom: str                    # identifiant court
    carnet: str                 # chemin relatif a la racine du depot
    types: tuple[str, ...]      # types C# a extraire ; () = bloc au niveau cellule
    lignee: str                 # "numpy" ou "cpython"
    mot: str                    # methode qui rend un mot de 32 bits
    graines: tuple[int, ...] = ()   # graines litterales du carnet, ajoutees a GRAINES
    # (classe, methodes) : echantillonneurs d'une classe qui depend du reste du carnet
    methodes: tuple[str, tuple[str, ...]] | None = None


GRAINES = (0, 1, 3, 5, 7, 11)

COPIES = (
    Copie("GT15g", "MyIA.AI.Notebooks/GameTheory/GameTheory-15g-Capstone-Coalitions-CSharp.ipynb",
          ("Mt19937",), "cpython", "NextUInt32", (12240,)),
    Copie("GT03e", "MyIA.AI.Notebooks/GameTheory/GameTheory-03e-Meta-Actions-Tarifees-CSharp.ipynb",
          (), "cpython", "GenrandUint32"),
    Copie("GT16e", "MyIA.AI.Notebooks/GameTheory/GameTheory-16e-Populations-Othman-Sandholm-CSharp.ipynb",
          ("ChoixCPython",), "cpython", "MotSuivant", (42, 99)),
    Copie("GenAI13c", "MyIA.AI.Notebooks/GenAI/Texte/Texte-13c-Agent_Gouvernance-CSharp.ipynb",
          ("Mt19937",), "cpython", "NextUInt32", (20261129,)),
    Copie("ICT03", f"{_ICT}/ICT-03-SelfSortingMorphogenesis-CSharp.ipynb",
          ("Mt19937", "PyRandom"), "cpython", "NextUInt32"),
    Copie("ICT03b", f"{_ICT}/ICT-03b-RobustnessDelayedGratification-CSharp.ipynb",
          ("Mt19937", "PyRandom"), "cpython", "NextUInt32"),
    Copie("ICT03c", f"{_ICT}/ICT-03c-ChimericArraysKinAggregation-CSharp.ipynb",
          ("Mt19937", "PyRandom"), "cpython", "NextUInt32"),
    Copie("ICT04b", f"{_ICT}/ICT-04b-SortingToTPM-CausalEmergence-CSharp.ipynb",
          ("Mt19937", "PyRandom", "DirichletRng"), "cpython", "NextUInt32"),
    Copie("ICT04c", f"{_ICT}/ICT-04c-ScaleFreeSignatures-CSharp.ipynb",
          ("Mt19937", "PyRandom", "NormalDist"), "cpython", "NextUInt32", (2024,),
          ("ScaleFree", ("SamplePowerLaw", "SampleExponential", "Poisson",
                         "BranchingAvalancheSize", "BranchingAvalancheSizes"))),
    Copie("ICT12b", f"{_ICT}/ICT-12b-ModeleLePlusSimple-MDL-CSharp.ipynb",
          ("PythonRandom",), "cpython", "GenRandInt32", (11, 12)),
    Copie("ICTProxy", f"{_ICT}/ICT-11-Capstone-PhiFK/ICT-Annexe-ProxyContextuality-CSharp.ipynb",
          ("GenerateurPython",), "cpython", "NextUInt32", (42, 99)),
    Copie("ICT35", f"{_ICT}/ICT-35-HumorCausalProbe-Pilot-CSharp.ipynb",
          ("PythonRandom",), "cpython", "NextWord", (42, 13306)),
    Copie("Causalite06",
          "MyIA.AI.Notebooks/Probas/Causalite/Causalite-06-Quasi-Experimentales-CSharp.ipynb",
          ("NumPyRandom",), "numpy", "NextUInt32", (42, 43, 123)),
    Copie("DecPyMC06",
          "MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/DecPyMC-06-Expert-Systems-CSharp.ipynb",
          ("Mt19937",), "numpy", "NextUInt32", (42,)),
    Copie("Compression08",
          "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/"
          "Compression-08-Assemblage-Vectoriel-CSharp.ipynb",
          ("PythonRandom",), "cpython", "GenRand"),
    Copie("Frontieres04",
          "MyIA.AI.Notebooks/Search/Part5-Frontieres/"
          "Frontieres-04-CombinatorialAuctions-WDP-VCG-CSharp.ipynb",
          ("PythonRandom",), "cpython", "NextUInt32", (42,)),
    Copie("Frontieres09",
          "MyIA.AI.Notebooks/Search/Part5-Frontieres/"
          "Frontieres-09-RCPSP-Max-Feasibility-Bounds-CSharp.ipynb",
          ("SeededDraws",), "cpython", "NextWord", (10000,)),
    Copie("Geometry03b",
          "MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/"
          "Geometry-03b-Ritt-Decomposition-From-Scratch-CSharp.ipynb",
          ("Mt19937",), "cpython", "NextUInt32"),
)

# Ce qui n'est pas confronte, et pourquoi.
EXCLUSIONS = (
    ("normal, permutation (lignee cpython)",
     "aucune copie cpython n'expose ces methodes ; random.gauss, random.normalvariate "
     "et random.permutation n'ont de portage dans aucune copie. Geometry03b expose "
     "Random et Uniform, confrontes directement ; la loi normale d'ICT-04c passe par "
     "NormalDist.InvCdf, confrontee a part."),
    ("random_sample, shuffle (copies sans reels ni melange)",
     "seuls les derives qu'une copie expose sont confrontes ; aucune methode n'est ajoutee."),
    ("numpy choice, randint, beta, gamma, binomial, poisson",
     "aucune copie de la lignee numpy ne les expose."),
    ("Interval (rk_interval, Causalite-06)", "privee ; exercee a travers Permutation."),
    ("GammaP, GammaQ, BetaReg, BetaCf, LogGamma, NormalCdf (Causalite-06)",
     "fonctions speciales deterministes : aucun tirage."),
    ("SliceSampler (DecPyMC-06), SelfSortingArray (ICT), XorShift64Star (13c)",
     "algorithmes consommateurs de tirages deja confrontes, ou generateur non MT19937."),
    ("System.Random", "n'est pas MT19937."),
)

# Ecarts mesures et non corriges : la valeur attendue est celle de la mesure.
ECARTS_CONNUS: dict[str, tuple[str, object]] = {
    "ICT03/sample2_hors_pool": (
        "PyRandom.Sample2 n'implemente que la branche « pool » de random.sample ; au-dela "
        "de n = 21, CPython rejette les doublons. ICT-03 l'appelle avec n <= 21.",
        # (graine, n) -> (rang de la premiere paire differente, paire C#, paire CPython)
        {(3, 22): (10, (17, 21), (17, 15)), (11, 22): (2, (14, 21), (14, 16))},
    ),
    "ICT04c/sample_hors_pool": (
        "PyRandom.Sample n'implemente que la branche « pool » de random.sample ; pour k "
        "petit devant n, CPython rejette les doublons. ICT-04c l'appelle avec k = n.",
        # (graine, n, k) -> (C#, CPython), None quand les deux coincident
        {(2, 22, 5): ([1, 2, 20, 11, 5], [1, 2, 11, 5, 21]),
         (6, 100, 5): ([73, 10, 62, 33, 4], [73, 10, 62, 97, 33]),
         (0, 100, 5): None},
    ),
    "ICT04c/normaldist": (
        "NormalDist.InvCdf s'ecarte de statistics.NormalDist().inv_cdf : seize des 45 "
        "coefficients AS241 du carnet different de ceux de CPython. Les valeurs arrondies "
        "d'ICT-04c coincident (operation normaldist_arrondi).",
        {"ecart_max": 3.677e-8, "premier_quantile": -0.0750418185},
    ),
}


# ------------------------------------------------------------------ extraction
def code_sources(nb: dict) -> list[str]:
    out = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        src = cell.get("source", [])
        out.append("".join(src) if isinstance(src, list) else src)
    return out


def extract_type(source: str, nom: str) -> str | None:
    """Declaration d'une classe par appariement d'accolades."""
    m = re.search(
        rf"^[ \t]*(?:(?:public|internal|sealed|static|partial)\s+)*(?:class|struct)\s+{nom}\b",
        source, re.M)
    if not m:
        return None
    depth = 0
    for j in range(source.find("{", m.end()), len(source)):
        if source[j] == "{":
            depth += 1
        elif source[j] == "}":
            depth -= 1
            if depth == 0:
                return source[m.start(): j + 1]
    return None


def extract_method(classe: str, nom: str) -> str | None:
    """Methode statique publique d'une classe deja extraite."""
    m = re.search(rf"^[ \t]*public\s+static\s+[^\n(=]*?\b{nom}\s*\(", classe, re.M)
    if not m:
        return None
    depth = 0
    for j in range(classe.find("{", m.end()), len(classe)):
        if classe[j] == "{":
            depth += 1
        elif classe[j] == "}":
            depth -= 1
            if depth == 0:
                return classe[m.start(): j + 1]
    return None


def extract_bloc(source: str) -> str | None:
    """MT19937 en fonctions locales (GameTheory-03e), avant son amorcage."""
    debut = source.find("var mt = new uint[624];")
    fin = source.find("InitByArray(new uint[] { 0 });", debut)
    return source[debut:fin] if debut >= 0 and fin >= 0 else None


def extraire(repo: Path, copie: Copie) -> str:
    nb = json.loads((repo / copie.carnet).read_text(encoding="utf-8"))
    sources = code_sources(nb)
    if not copie.types:
        bloc = next(filter(None, map(extract_bloc, sources)), None)
        if bloc is None:
            raise LookupError(f"{copie.nom} : bloc MT19937 introuvable")
        return bloc
    morceaux = []
    for nom in copie.types:
        decl = next(filter(None, (extract_type(s, nom) for s in sources)), None)
        if decl is None:
            raise LookupError(f"{copie.nom} : type {nom} introuvable")
        morceaux.append(decl)
    if copie.methodes:
        classe, noms = copie.methodes
        decl = next(filter(None, (extract_type(s, classe) for s in sources)), "")
        corps = [extract_method(decl, nom) for nom in noms]
        if None in corps:
            raise LookupError(f"{copie.nom} : methode de {classe} introuvable parmi {noms}")
        morceaux.append(f"public static class {classe}\n{{\n" + "\n".join(corps) + "\n}")
    return "\n".join(morceaux)


def inventaire(repo: Path) -> set[str]:
    """Carnets C# et fichiers C# suivis qui portent les constantes MT19937."""
    trouves = set()
    for path in (repo / "MyIA.AI.Notebooks").rglob("*.ipynb"):
        texte = path.read_text(encoding="utf-8", errors="replace")
        if not MT_RE.search(texte) or ".ipynb_checkpoints" in path.parts:
            continue
        nb = json.loads(texte)
        if nb.get("metadata", {}).get("kernelspec", {}).get("name") != ".net-csharp":
            continue
        if any(MT_RE.search(s) for s in code_sources(nb)):
            trouves.add(path.relative_to(repo).as_posix())
    for racine in ("MyIA.AI.Notebooks", "dotnet", "scripts"):
        for motif in ("*.cs", "*.csx"):
            for path in (repo / racine).rglob(motif):
                if {"bin", "obj"} & set(path.parts):
                    continue
                if MT_RE.search(path.read_text(encoding="utf-8", errors="replace")):
                    trouves.add(path.relative_to(repo).as_posix())
    return trouves
