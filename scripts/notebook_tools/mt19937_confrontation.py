#!/usr/bin/env python3
"""Confrontation des copies C# du generateur MT19937 et de leurs derives.

Pour chaque carnet C# qui recopie MT19937, l'organe extrait le code du
generateur, le compile (dotnet), appelle chaque derive que la copie expose
(melange, echantillon, loi normale, permutation...) et le confronte a sa
reference :

  - lignee numpy  : numpy.random.RandomState (amorcage init_genrand) ;
  - lignee cpython : random.Random / statistics.NormalDist (init_by_array).

Une copie de la lignee cpython qui expose des reels ou un melange est aussi
confrontee a RandomState, pour constater qu'elle n'en reproduit ni
random_sample, ni shuffle, ni permutation : les deux amorcages ne donnent pas
le meme flux.

Les ecarts connus sont declares dans ECARTS_CONNUS avec leur valeur mesuree.
Un ecart connu n'est pas un succes : la copie diverge de sa reference, et
l'organe le nomme. Il echoue si la mesure change (ecart disparu, agrandi ou
deplace), pour que la declaration suive le carnet. Ce qui n'est pas confronte
est ecrit dans EXCLUSIONS.

L'inventaire est garde : un carnet C# (ou un fichier .cs) qui contient les
constantes de MT19937 sans figurer dans COPIES fait echouer l'organe.

Usage :
    python scripts/notebook_tools/mt19937_confrontation.py [--repo RACINE]

Exit 0 : chaque mesure est conforme ou egale a un ecart declare.
Exit 1 : ecart non declare, ecart connu modifie ou inventaire perime.
Exit 2 : dotnet ou numpy absent, harnais non compilable (degrade declare).
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import math
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Callable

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
    Copie("GenAI13c", "MyIA.AI.Notebooks/GenAI/Texte/13c_Agent_Gouvernance-CSharp.ipynb",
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
    Copie("ICTProxy", f"{_ICT}/ICT-Annexe-ProxyContextuality-CSharp.ipynb",
          ("GenerateurPython",), "cpython", "NextUInt32", (42, 99)),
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
)

# Ce qui n'est pas confronte, et pourquoi.
EXCLUSIONS = (
    ("normal, uniform, permutation (lignee cpython)",
     "aucune copie cpython n'expose ces methodes ; random.gauss, random.normalvariate "
     "et random.uniform n'ont de portage dans aucune copie. La loi normale d'ICT-04c "
     "passe par NormalDist.InvCdf, confrontee a part."),
    ("random_sample, shuffle (copies sans reels ni melange)",
     "seuls les derives qu'une copie expose sont confrontes ; aucune methode n'est ajoutee."),
    ("numpy choice, randint, beta, gamma, binomial, poisson",
     "aucune copie de la lignee numpy ne les expose."),
    ("Interval (rk_interval, Causalite-06)", "privee ; exercee a travers Permutation."),
    ("GammaP, GammaQ, BetaReg, BetaCf, LogGamma, NormalCdf (Causalite-06)",
     "fonctions speciales deterministes : aucun tirage."),
    ("SliceSampler (DecPyMC-06), SelfSortingArray (ICT), XorShift64Star (13c)",
     "algorithmes consommateurs de tirages deja confrontes, ou generateur non MT19937."),
    ("GetRandBits(0) (GameTheory-15g)",
     "hors domaine : aucun appelant ne demande zero bit (RandBelow en demande au moins un)."),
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


# ------------------------------------------------------------------ operations
N_MOTS = 1300      # plus de deux vrilles de 624 mots
N_REELS = 200
BORNES = [1, 2, 3, 4, 5, 7, 16, 21, 22, 100, 624, 1000000, 2**30 + 1] * 8
TAILLES = [0, 1, 2, 10, 21, 22, 100, 4, 4, 24]
TAILLES_PAIRES = [2, 10, 21, 22, 100]
BITS_31 = list(range(1, 32)) * 3
BITS_64 = list(range(1, 65)) * 2
LOTS = [(10, 10), (40, 40), (40, 8), (40, 4), (40, 2), (100, 5), (100, 6), (100, 30), (30, 7)]


@dataclass(frozen=True)
class Op:
    nom: str
    cs: str                                  # corps C#, remplit `o` (List<string>)
    ref: Callable[[int], list]               # valeurs de reference pour une graine
    exact: bool = True                       # False : tolerance de la libm
    graines: tuple[int, ...] | None = None   # None : graines de la copie


def _arr(xs: list[int]) -> str:
    return "new[] { " + ", ".join(map(str, xs)) + " }"


def _boucle(n: int, expr: str) -> str:
    return f"for (int i = 0; i < {n}; i++) o.Add(F({expr}));"


def _np(seed: int):
    import numpy as np

    return np.random.RandomState(seed)


def mots_numpy(seed: int) -> list[int]:
    return [int(x) for x in _np(seed).randint(0, 2**32, size=N_MOTS, dtype="uint32")]


def mots_cpython(seed: int) -> list[int]:
    r = random.Random(seed)
    return [r.getrandbits(32) for _ in range(N_MOTS)]


def _seq(f: Callable[[random.Random], object], n: int) -> Callable[[int], list]:
    def ref(seed: int) -> list:
        r = random.Random(seed)
        return [f(r) for _ in range(n)]
    return ref


def op_uniformes(appel: str) -> Op:
    return Op("random", _boucle(N_REELS, appel), _seq(lambda r: r.random(), N_REELS))


def op_randbelow(appel: str, nom: str = "randbelow") -> Op:
    def ref(seed: int) -> list:
        r = random.Random(seed)
        return [r.randrange(n) for n in BORNES]
    return Op(nom, f"foreach (var n in {_arr(BORNES)}) o.Add(F({appel}));", ref)


def op_choice(expr: str) -> Op:
    def ref(seed: int) -> list:
        r = random.Random(seed)
        return [r.choice(range(n)) for n in BORNES if n <= 1000]
    bornes = [n for n in BORNES if n <= 1000]
    return Op("choice", f"foreach (var n in {_arr(bornes)}) o.Add(F({expr}));", ref)


def op_intervalle(nom: str, appel: str) -> Op:
    paires = [(0, 1), (3, 9), (-5, 5), (0, 100), (10, 1000000)] * 20

    def ref(seed: int) -> list:
        r = random.Random(seed)
        return [r.randint(a, b) for a, b in paires]
    litteral = "new (int, int)[] { " + ", ".join(f"({a}, {b})" for a, b in paires) + " }"
    return Op(nom, f"foreach (var (a, b) in {litteral}) o.Add(F({appel}));", ref)


def op_bits(bits: list[int]) -> Op:
    def ref(seed: int) -> list:
        r = random.Random(seed)
        return [r.getrandbits(k) for k in bits]
    return Op("getrandbits", f"foreach (var k in {_arr(bits)}) o.Add(F(g.GetRandBits(k)));", ref)


def op_shuffle() -> Op:
    def ref(seed: int) -> list:
        r, out = random.Random(seed), []
        for n in TAILLES:
            x = list(range(n))
            r.shuffle(x)
            out += x
        return out
    cs = (f"foreach (var n in {_arr(TAILLES)}) {{ var x = Enumerable.Range(0, n).ToArray();"
          " g.Shuffle(x); foreach (var v in x) o.Add(F(v)); }")
    return Op("shuffle", cs, ref)


def op_sample() -> Op:
    """random.sample, deux branches (ICT-03b)."""
    def ref(seed: int) -> list:
        r, out = random.Random(seed), []
        for n, k in LOTS:
            out += r.sample(range(n), k)
        return out
    lots = "new (int, int)[] { " + ", ".join(f"({n}, {k})" for n, k in LOTS) + " }"
    cs = (f"foreach (var (n, k) in {lots}) foreach (var v in"
          " g.Sample(Enumerable.Range(0, n).ToArray(), k)) o.Add(F(v));")
    return Op("sample", cs, ref)


def op_paires(nom: str, tailles: list[int], n_paires: int) -> Op:
    """random.sample(range(n), 2) repete, generateur neuf par taille (ICT-03)."""
    def ref(seed: int) -> list:
        out = []
        for n in tailles:
            r = random.Random(seed)
            for _ in range(n_paires):
                out += r.sample(range(n), 2)
        return out
    cs = (f"foreach (var n in {_arr(tailles)}) {{ var h = Neuf(); for (int i = 0; i < {n_paires}; i++)"
          " { var (a, b) = h.Sample2(n); o.Add(F(a)); o.Add(F(b)); } }")
    return Op(nom, cs, ref)


def op_sample_pool() -> Op:
    """PyRandom.Sample(n, n), la forme qu'ICT-04c appelle."""
    tailles = [2, 10, 21, 40, 100]

    def ref(seed: int) -> list:
        r, out = random.Random(seed), []
        for n in tailles:
            out += r.sample(range(n), n)
        return out
    cs = f"foreach (var n in {_arr(tailles)}) foreach (var v in g.Sample(n, n)) o.Add(F(v));"
    return Op("sample", cs, ref)


HORS_POOL = [(2, 22, 5), (6, 100, 5), (0, 100, 5)]   # (graine, n, k)


def op_sample_hors_pool() -> Op:
    def ref(_seed: int) -> list:
        return [v for s, n, k in HORS_POOL for v in random.Random(s).sample(range(n), k)]
    cs = " ".join(f"foreach (var v in new PyRandom({s}).Sample({n}, {k})) o.Add(F(v));"
                  for s, n, k in HORS_POOL)
    return Op("sample_hors_pool", cs, ref, graines=(0,))


def op_dirichlet() -> Op:
    def ref(seed: int) -> list:
        r, out = random.Random(seed), []
        for n in (2, 4, 8):
            for _ in range(n):
                e = [r.expovariate(1.0) for _ in range(n)]
                s = 0.0
                for v in e:
                    s += v
                out += [v / s for v in e]
        return out
    cs = ("var d = new DirichletRng(Seed); foreach (var n in new[] { 2, 4, 8 })"
          " foreach (var l in d.DirichletOnes(n))"
          " foreach (var v in l) o.Add(F(v));")
    return Op("dirichlet", cs, ref, exact=False)


def ops_scale_free(repo: Path) -> list[Op]:
    """Echantillonneurs d'ICT-04c, confrontes au module Python jumeau."""
    spec = importlib.util.spec_from_file_location("ict_scale_free", repo / _ICT / "ict/scale_free.py")
    sf = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sf)

    def avalanches(seed: int) -> list:
        r = random.Random(seed)
        return [sf.branching_avalanche_size(0.9, r) for _ in range(200)]
    return [
        Op("powerlaw", "foreach (var v in ScaleFree.SamplePowerLaw(2.5, 1.0, 200, g)) o.Add(F(v));",
           lambda s: sf.sample_powerlaw(2.5, 1.0, 200, random.Random(s)), exact=False),
        Op("exponential",
           "foreach (var v in ScaleFree.SampleExponential(0.7, 1.0, 200, g)) o.Add(F(v));",
           lambda s: sf.sample_exponential(0.7, 1.0, 200, random.Random(s)), exact=False),
        Op("poisson", _boucle(200, "ScaleFree.Poisson(1.3, g)"),
           _seq(lambda r: sf._poisson(1.3, r), 200)),
        Op("avalanche", _boucle(200, "ScaleFree.BranchingAvalancheSize(0.9, g)"), avalanches),
        Op("avalanches",
           "foreach (var v in ScaleFree.BranchingAvalancheSizes(0.9, 200, g)) o.Add(F(v));",
           avalanches),
    ]


def ops_normaldist() -> list[Op]:
    """Les 8000 uniformes d'ICT-04c (graine 2024) a travers InvCdf, puis l'arrondi du carnet."""
    n = 8000
    inv = statistics.NormalDist().inv_cdf

    def arrondi(seed: int) -> list:
        r = random.Random(seed)
        xs = [max(1, round(math.exp(0.3 + 0.9 * inv(r.random())))) for _ in range(n)]
        return [x for x in xs if x < 100000]
    return [
        Op("normaldist", _boucle(n, "NormalDist.InvCdf(g.NextDouble())"),
           _seq(lambda r: inv(r.random()), n), exact=False, graines=(2024,)),
        Op("normaldist_arrondi",
           f"for (int i = 0; i < {n}; i++) {{ var x = Math.Max(1, (int)Math.Round("
           "Math.Exp(0.3 + 0.9 * NormalDist.InvCdf(g.NextDouble())))); if (x < 100000) o.Add(F(x)); }",
           arrondi, graines=(2024,)),
    ]


def ops_causalite() -> list[Op]:
    """Derives numpy de Causalite-06, confrontes a RandomState."""
    tailles = [1, 2, 10, 21, 22, 100, 1000]

    def concat(seed: int, f: Callable) -> list:
        rs = _np(seed)
        return [v for n in tailles for v in f(rs, n)]

    def melange(rs, n: int) -> list:
        x = list(range(n))
        rs.shuffle(x)
        return x

    def entrelace(seed: int) -> list:
        # le cache de la gaussienne doit survivre aux tirages intercales
        rs, out = _np(seed), []
        for _ in range(20):
            out += [rs.standard_normal(), rs.random_sample()]
            out += [float(v) for v in rs.permutation(7)]
            out += [rs.standard_normal(), rs.uniform(-1.0, 1.0)]
        return out

    perm = f"foreach (var n in {_arr(tailles)}) foreach (var v in g.Permutation(n)) o.Add(F(v));"
    return [
        Op("random_sample", _boucle(N_REELS, "g.NextDouble()"),
           lambda s: [float(v) for v in _np(s).random_sample(N_REELS)]),
        Op("normal", _boucle(N_REELS + 1, "g.Normal()"),
           lambda s: [float(v) for v in _np(s).standard_normal(N_REELS + 1)], exact=False),
        Op("normal_loi", _boucle(51, "g.Normal(2.5, 0.75)"),
           lambda s: [float(v) for v in _np(s).normal(2.5, 0.75, 51)], exact=False),
        Op("normal_vecteur",
           "foreach (var v in g.Normal(-1.0, 3.0, 7)) o.Add(F(v));"
           " foreach (var v in g.Normal(-1.0, 3.0, 8)) o.Add(F(v));",
           lambda s: [float(v) for v in _np(s).normal(-1.0, 3.0, 15)], exact=False),
        Op("uniform", _boucle(N_REELS, "g.Uniform(-2.0, 5.0)"),
           lambda s: [float(v) for v in _np(s).uniform(-2.0, 5.0, N_REELS)]),
        Op("uniform_vecteur", "foreach (var v in g.Uniform(3.0, 4.0, 50)) o.Add(F(v));",
           lambda s: [float(v) for v in _np(s).uniform(3.0, 4.0, 50)]),
        Op("permutation", perm,
           lambda s: concat(s, lambda rs, n: [int(v) for v in rs.permutation(n)])),
        Op("shuffle", perm, lambda s: concat(s, melange)),
        Op("entrelacement",
           "for (int i = 0; i < 20; i++) { o.Add(F(g.Normal())); o.Add(F(g.NextDouble()));"
           " foreach (var v in g.Permutation(7)) o.Add(F((double)v));"
           " o.Add(F(g.Normal())); o.Add(F(g.Uniform(-1.0, 1.0))); }",
           entrelace, exact=False),
    ]


def ops_de(copie: Copie, repo: Path) -> list[Op]:
    """Derives exposes par chaque copie (les mots bruts s'ajoutent a toutes)."""
    n = copie.nom
    if n == "Causalite06":
        return ops_causalite()
    if n == "DecPyMC06":
        ref = lambda s: [float(v) for v in _np(s).random_sample(N_REELS)]  # noqa: E731
        return [Op("random_sample", _boucle(N_REELS, "g.NextDouble()"), ref),
                Op("uniform", _boucle(N_REELS, "g.NextDouble()"),
                   lambda s: [float(v) for v in _np(s).uniform(0.0, 1.0, N_REELS)])]
    if n == "GenAI13c":
        return [op_uniformes("g.NextDouble()")]
    if n == "GT15g":
        return [op_bits(BITS_64), op_randbelow("g.RandBelow(n)"), op_choice("g.Choice(R(n))")]
    if n == "GT03e":
        return [op_randbelow("RandBelow(n)"), op_choice("PyChoice(R(n))")]
    if n == "GT16e":
        return [op_randbelow("g.Suivant(n)")]
    if n == "ICTProxy":
        return [op_randbelow("g.RandBelow(n)")]
    if n == "Compression08":
        return [op_choice("g.Choice(R(n))"), op_intervalle("randint", "g.Randint(a, b)")]
    if n == "Frontieres04":
        def cle(seed: int) -> list:
            r = random.Random(((seed + 1) << 64) | (7 << 32) | 12345)
            return [r.randrange(1000) for _ in range(50)]
        return [op_randbelow("g.RandBelow(n)"), op_randbelow("g.RandRange(n)", "randrange"),
                op_intervalle("randint", "g.Randint(a, b)"),
                Op("cle_multi_mots",
                   "var h = new PythonRandom(new uint[] { 12345u, 7u, (uint)Seed + 1u });"
                   + _boucle(50, "h.RandBelow(1000)"), cle)]
    if n == "Frontieres09":
        return [op_uniformes("g.NextUnit()"),
                op_intervalle("randint", "g.NextInclusive(a, b)")]
    communs = [op_randbelow("g.RandBelow(n)"), op_bits(BITS_64 if n == "ICT04c" else BITS_31)]
    if n == "ICT03":
        return communs + [op_choice("g.Choice(R(n))"), op_shuffle(),
                          op_paires("sample2", [2, 10, 16, 20, 21], 100),
                          op_paires("sample2_hors_pool", TAILLES_PAIRES, 10)]
    if n == "ICT03b":
        return communs + [op_choice("g.Choice(R(n))"), op_shuffle(), op_sample()]
    if n == "ICT03c":
        return communs + [op_choice("g.Choice(R(n))"), op_shuffle(),
                          op_intervalle("randint", "g.RandInt(a, b)")]
    if n == "ICT04b":
        return communs + [op_choice("g.Choice(R(n))"), op_shuffle(),
                          Op("random", "var d = new DirichletRng(Seed);" + _boucle(N_REELS, "d.NextDouble()"),
                             _seq(lambda r: r.random(), N_REELS)),
                          op_dirichlet()]
    if n == "ICT04c":
        return (communs[:1] + [op_bits(BITS_64), op_choice("g.Choice(R(n))"),
                               op_uniformes("g.NextDouble()"), op_sample_pool(),
                               op_sample_hors_pool()]
                + ops_scale_free(repo) + ops_normaldist())
    raise LookupError(f"{n} : aucune operation declaree")


# ------------------------------------------------------------------- harnais C#
USINGS = ("using System;\nusing System.Collections.Generic;\nusing System.Globalization;\n"
          "using System.Linq;\nusing System.Numerics;\n")
AIDES = """
    static string F(double x) => x.ToString("R", CultureInfo.InvariantCulture);
    static string F(ulong x) => x.ToString(CultureInfo.InvariantCulture);
    static string F(long x) => x.ToString(CultureInfo.InvariantCulture);
    static string F(uint x) => x.ToString(CultureInfo.InvariantCulture);
    static string F(int x) => x.ToString(CultureInfo.InvariantCulture);
    static int[] R(int n) => Enumerable.Range(0, n).ToArray();
"""


def generateur(copie: Copie, classe: str) -> str:
    """Expression C# construisant le generateur amorce par `Seed`."""
    if copie.nom == "DecPyMC06":
        return "Semer(Seed)"
    if copie.nom in ("GenAI13c", "GT16e", "Frontieres09"):
        cast = "ulong" if copie.nom == "GenAI13c" else "uint"
        return f"new {classe}(({cast})Seed)"
    return f"new {classe}(Seed)"


def classe_de(copie: Copie) -> str:
    if copie.nom in ("ICT03", "ICT03b", "ICT03c", "ICT04b", "ICT04c"):
        return "PyRandom"
    return copie.types[0] if copie.types else ""


def methode(copie: Copie, op_nom: str, corps: str, bloc: str) -> str:
    lignes = [f"    public static List<string> Op_{op_nom}(int Seed)", "    {",
              "        var o = new List<string>();"]
    classe = classe_de(copie)
    if not copie.types:   # fonctions locales : le bloc entier vit dans la methode
        lignes += [bloc, "InitByArray(new uint[] { (uint)Seed });"]
    elif op_nom == "mots":
        brut = "Mt19937" if classe == "PyRandom" else classe
        lignes.append(f"        var g = {generateur(copie, brut)};")
    else:
        if op_nom == "getrandbits" and classe == "PyRandom":   # expose par Mt19937
            lignes.append("        var g = new Mt19937(Seed);")
        elif re.search(r"\bg\b", corps):
            lignes.append(f"        var g = {generateur(copie, classe)};")
        if "Neuf()" in corps:
            lignes.append(f"        {classe} Neuf() => {generateur(copie, classe)};")
    lignes += ["        " + corps, "        return o;", "    }"]
    return "\n".join(lignes)


def programme(repo: Path, copies: tuple[Copie, ...], ops: dict[str, list[Op]]) -> str:
    espaces, appels = [], []
    for copie in copies:
        code = extraire(repo, copie)
        # promotion private -> public de la seule methode qui rend les mots
        if copie.types:
            code = re.sub(rf"(?:\bprivate\s+)?(?<!public )\buint\s+{copie.mot}\(\)",
                          f"public uint {copie.mot}()", code, count=1)
        objet = "" if not copie.types else "g."
        mots = _boucle(N_MOTS, f"{objet}{copie.mot}()")
        methodes = [methode(copie, "mots", mots, code if not copie.types else "")]
        methodes += [methode(copie, op.nom, op.cs, code if not copie.types else "")
                     for op in ops[copie.nom]]
        aides = AIDES
        if copie.nom == "DecPyMC06":
            aides += ("    static Mt19937 Semer(int s) { var m = new Mt19937(); m.Seed((uint)s);"
                      " return m; }\n")
        espaces.append(
            f"namespace C_{copie.nom}\n{{\n" + (code if copie.types else "")
            + "\n  public static class Sonde\n  {" + aides + "\n".join(methodes) + "\n  }\n}")
        for nom, graines in [("mots", None)] + [(op.nom, op.graines) for op in ops[copie.nom]]:
            for s in graines or graines_de(copie):
                appels.append(f'        E("{copie.nom}|{nom}|{s}", C_{copie.nom}.Sonde.Op_{nom}({s}));')
    main = ("static class Harness\n{\n    static void E(string cle, List<string> v) =>\n"
            '        Console.WriteLine(cle + "|" + string.Join(",", v));\n'
            "    static void Main()\n    {\n" + "\n".join(appels) + "\n    }\n}\n")
    return USINGS + "\n".join(espaces) + "\n" + main


def graines_de(copie: Copie) -> tuple[int, ...]:
    return tuple(sorted(set(GRAINES) | set(copie.graines)))


def executer(program: str) -> dict[tuple[str, str, int], list[str]]:
    dotnet = shutil.which("dotnet")
    if dotnet is None:
        raise RuntimeError("dotnet absent : cote C# non mesurable")
    with tempfile.TemporaryDirectory(prefix="mt19937-") as td:
        version = subprocess.run([dotnet, "--version"], cwd=td, capture_output=True, text=True,
                                 check=True).stdout.strip()
        (Path(td) / "Program.cs").write_text(program, encoding="utf-8")
        (Path(td) / "harness.csproj").write_text(
            "<Project Sdk=\"Microsoft.NET.Sdk\">\n"
            "  <PropertyGroup>\n"
            "    <OutputType>Exe</OutputType>\n"
            f"    <TargetFramework>net{version.split('.')[0]}.0</TargetFramework>\n"
            "    <ImplicitUsings>disable</ImplicitUsings>\n"
            "    <Nullable>disable</Nullable>\n"
            "  </PropertyGroup>\n"
            "</Project>\n",
            encoding="utf-8",
        )
        proc = subprocess.run([dotnet, "run", "--project", td], cwd=td, capture_output=True,
                              text=True, encoding="utf-8", errors="replace", timeout=600)
        if proc.returncode != 0:
            erreurs = [li for li in proc.stdout.splitlines() if "error" in li][:8]
            raise RuntimeError("dotnet run echoue : " + "\n".join(erreurs) + proc.stderr[:800])
        out = {}
        for line in proc.stdout.splitlines():
            if line.count("|") == 3:
                copie, op, seed, vals = line.split("|")
                out[(copie, op, int(seed))] = vals.split(",") if vals else []
        return out


# ------------------------------------------------------------------ comparaison
def egales(cs: list, ref: list, exact: bool) -> bool:
    if len(cs) != len(ref):
        return False
    if exact:
        return cs == ref
    return all(math.isclose(a, b, rel_tol=1e-13, abs_tol=1e-15) for a, b in zip(cs, ref))


def convertir(vals: list[str], ref: list) -> list:
    type_ = float if ref and isinstance(ref[0], float) else int
    return [type_(v) for v in vals]


def mesurer_paires(cs: dict[int, list], ref: dict[int, list]) -> dict:
    ecarts = {}
    for seed in cs:
        for i, n in enumerate(TAILLES_PAIRES):
            for rang in range(10):
                a, b = 20 * i + 2 * rang, 20 * i + 2 * rang + 2
                if cs[seed][a:b] != ref[seed][a:b]:
                    ecarts[(seed, n)] = (rang + 1, tuple(cs[seed][a:b]), tuple(ref[seed][a:b]))
                    break
    return ecarts


def mesurer_hors_pool(cs: dict[int, list], ref: dict[int, list]) -> dict:
    mesure, debut = {}, 0
    for s, n, k in HORS_POOL:
        a, b = cs[0][debut:debut + k], ref[0][debut:debut + k]
        mesure[(s, n, k)] = None if a == b else (a, b)
        debut += k
    return mesure


def mesurer_normaldist(cs: dict[int, list], ref: dict[int, list]) -> dict:
    return {"ecart_max": max(abs(a - b) for a, b in zip(cs[2024], ref[2024])),
            "premier_quantile": cs[2024][0]}


MESURES = {
    "ICT03/sample2_hors_pool": mesurer_paires,
    "ICT04c/sample_hors_pool": mesurer_hors_pool,
    "ICT04c/normaldist": mesurer_normaldist,
}


def meme_mesure(mesure: object, attendu: object) -> bool:
    if isinstance(attendu, dict) and "ecart_max" in attendu:
        return (math.isclose(mesure["ecart_max"], attendu["ecart_max"], rel_tol=1e-3)
                and math.isclose(mesure["premier_quantile"], attendu["premier_quantile"],
                                 abs_tol=1e-9))
    return mesure == attendu


def juger(cle: str, cs: dict[int, list], ref: dict[int, list], exact: bool) -> tuple[str, str]:
    """Verdict d'une operation : CONFORME, ECART CONNU, ECART ou ECART CONNU MODIFIE."""
    conforme = all(egales(cs[s], ref[s], exact) for s in ref)
    if cle in ECARTS_CONNUS:
        motif, attendu = ECARTS_CONNUS[cle]
        mesure = MESURES[cle](cs, ref)
        if not conforme and meme_mesure(mesure, attendu):
            return "ECART CONNU", motif
        return "ECART CONNU MODIFIE", f"mesure {mesure!r}, declare {attendu!r}"
    if conforme:
        return "CONFORME", ""
    for s in ref:
        if not egales(cs[s], ref[s], exact):
            i = next((i for i, (a, b) in enumerate(zip(cs[s], ref[s]))
                      if not egales([a], [b], exact)), min(len(cs[s]), len(ref[s])))
            return "ECART", (f"graine {s}, rang {i} : C# {cs[s][i:i + 3]} / reference "
                             f"{ref[s][i:i + 3]} ; tailles {len(cs[s])}/{len(ref[s])}")
    return "ECART", ""


def contre_numpy(copie: Copie, sorties: dict) -> list[tuple[str, str, bool]]:
    """Lignee cpython : random_sample, shuffle et permutation de RandomState different."""
    lignes = []
    for op in ("random", "shuffle"):
        cles = [(copie.nom, op, s) for s in graines_de(copie)]
        if cles[0] not in sorties:
            continue
        for nom in (("random_sample",) if op == "random" else ("shuffle", "permutation")):
            differe = True
            for _, _, s in cles:
                vals = sorties[(copie.nom, op, s)]
                if nom == "random_sample":
                    cs = [float(v) for v in vals]
                    ref = [float(v) for v in _np(s).random_sample(len(cs))]
                else:   # premier melange de taille 10 de la sequence TAILLES
                    debut = sum(TAILLES[:3])
                    cs = [int(v) for v in vals[debut:debut + 10]]
                    rs = _np(s)
                    for n in TAILLES[:3]:
                        rs.permutation(n)
                    ref = [int(v) for v in rs.permutation(10)]
                differe = differe and cs != ref
            lignes.append((copie.nom, nom, differe))
    return lignes


def confronter(repo: Path) -> dict:
    """Mesure complete : resultats par operation, flux numpy, ecarts d'inventaire."""
    declares = {c.carnet for c in COPIES}
    trouves = inventaire(repo)
    presentes = tuple(c for c in COPIES if c.carnet in trouves)
    ops = {c.nom: ops_de(c, repo) for c in presentes}
    sorties = executer(programme(repo, presentes, ops))
    resultats = []
    for c in presentes:
        ref_mots = mots_numpy if c.lignee == "numpy" else mots_cpython
        for op in [Op("mots", "", ref_mots)] + ops[c.nom]:
            graines = op.graines or graines_de(c)
            ref = {s: op.ref(s) for s in graines}
            cs = {s: convertir(sorties[(c.nom, op.nom, s)], ref[s]) for s in graines}
            verdict, detail = juger(f"{c.nom}/{op.nom}", cs, ref, op.exact)
            resultats.append((c, op.nom, len(graines), sum(map(len, ref.values())), verdict, detail))
    numpy_ = [li for c in presentes if c.lignee == "cpython" for li in contre_numpy(c, sorties)]
    return {"resultats": resultats, "numpy": numpy_,
            "non_declares": sorted(trouves - declares), "absents": sorted(declares - trouves)}


def code_retour(bilan: dict) -> int:
    mauvais = any(r[4] in ("ECART", "ECART CONNU MODIFIE") for r in bilan["resultats"])
    mauvais = mauvais or not all(differe for *_, differe in bilan["numpy"])
    return 1 if mauvais or bilan["non_declares"] or bilan["absents"] else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(Path(__file__).resolve().parents[2]))
    args = ap.parse_args()
    try:
        import numpy  # noqa: F401
    except ImportError:
        print("DEGRADE : numpy absent, reference numpy non mesurable", file=sys.stderr)
        return 2
    try:
        bilan = confronter(Path(args.repo).resolve())
    except (RuntimeError, LookupError, OSError, subprocess.SubprocessError) as exc:
        print(f"DEGRADE : {exc}", file=sys.stderr)
        return 2

    print(f"# Confrontation MT19937 -- {len(COPIES)} copies C# declarees\n")
    print("| Copie | Lignee | Operation | Graines | Valeurs | Verdict |")
    print("|---|---|---|---|---|---|")
    for c, op, graines, valeurs, verdict, _ in bilan["resultats"]:
        print(f"| {c.nom} | {c.lignee} | {op} | {graines} | {valeurs} | {verdict} |")
    print("\n## Lignee cpython contre numpy.random.RandomState\n")
    for nom, op, differe in bilan["numpy"]:
        attendu = "differe (attendu)" if differe else "COINCIDE (inattendu)"
        print(f"- {nom} / {op} : {attendu}")
    print("\n## Ecarts\n")
    for c, op, *_, verdict, detail in bilan["resultats"]:
        if verdict != "CONFORME":
            print(f"- {verdict} -- {c.nom}/{op} ({c.carnet}) : {detail}")
    for rel in bilan["non_declares"]:
        print(f"- INVENTAIRE -- copie non declaree : {rel}")
    for rel in bilan["absents"]:
        print(f"- INVENTAIRE -- copie declaree introuvable : {rel}")
    print("\n## Exclusions\n")
    for quoi, pourquoi in EXCLUSIONS:
        print(f"- {quoi} : {pourquoi}")
    return code_retour(bilan)


if __name__ == "__main__":
    sys.exit(main())
