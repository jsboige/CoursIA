#!/usr/bin/env python3
"""Confrontation des copies C# Mt19937 des jumeaux C# (issue #31486).

Organe rejouable : pour chaque jumeau C# declarant une classe Mt19937,
extrait le corps de classe du carnet, genere un harnais C# (dotnet),
execute chaque copie avec ses graines, et confronte les flux produits
aux deux references mesurees :

  - numpy.random.RandomState (legacy MT19937, graine scalaire = init_genrand)
    : mots 32 bits bruts (rejeu depuis get_state) et random_sample ;
  - CPython random (stdlib) : random() et randrange(100), graine identique.

Resultat mesure (2026-12-14, numpy 2.4.6) : les copies se repartissent en
deux lignees -- DecPyMC-06 reproduit numpy bit a bit ; les sept autres
( famille ICT, GameTheory-15g, 13c ) reproduisent CPython random bit a bit
et ne correspondent PAS a numpy (conforme aux commentaires des carnets,
qui declares une interface "comme dans CPython (random.Random)" et une
loi uniforme remplacee a PCG64, pas le meme flux).

Usage :
    python scripts/notebook_tools/mt19937_confrontation.py [--repo RACINE]

Sortie : table sur stdout. Exit 0 si la confrontation a pu tourner,
2 si dotnet ou numpy est absent (degrade declare, jamais un faux vert).
"""
from __future__ import annotations

import argparse
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

# Les 8 jumeaux C# declarant une classe Mt19937 (inventaire #31486 Etape 1/3).
NOTEBOOKS = [
    "MyIA.AI.Notebooks/GameTheory/GameTheory-15g-Capstone-Coalitions-CSharp.ipynb",
    "MyIA.AI.Notebooks/GenAI/Texte/Texte-13c-Agent_Gouvernance-CSharp.ipynb",
    "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-03-SelfSortingMorphogenesis-CSharp.ipynb",
    "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-03b-RobustnessDelayedGratification-CSharp.ipynb",
    "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-03c-ChimericArraysKinAggregation-CSharp.ipynb",
    "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04b-SortingToTPM-CausalEmergence-CSharp.ipynb",
    "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-CSharp.ipynb",
    "MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC/DecPyMC-06-Expert-Systems-CSharp.ipynb",
]

CLASS_RE = re.compile(r"class\s+Mt19937")
N, M = 624, 397
MATRIX_A = 0x9908B0DF


def extract_class(source: str) -> str | None:
    """Corps de la classe Mt19937 par appariement d'accolades."""
    m = CLASS_RE.search(source)
    if not m:
        return None
    i = source.find("{", m.end())
    if i < 0:
        return None
    depth = 0
    for j in range(i, len(source)):
        c = source[j]
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return source[m.start() : j + 1]
    return None


def code_sources(nb: dict) -> list[str]:
    out = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        src = cell.get("source", [])
        out.append("".join(src) if isinstance(src, list) else src)
    return out


def notebook_seeds(nb: dict) -> list[int]:
    """Graines litterales : new Mt19937(N), init_genrand(N), .Seed(N)."""
    seeds: list[int] = []
    for src in code_sources(nb):
        seeds += [int(x) for x in re.findall(r"new\s+Mt19937\s*\(\s*(\d+)\s*\)", src)]
        seeds += [int(x) for x in re.findall(r"init_genrand\(\s*(\d+)\s*\)", src)]
        seeds += [int(x) for x in re.findall(r"\.Seed\(\s*(\d+)\s*\)", src)]
    return sorted(set(seeds))


# ---------------------------------------------------------------- reference
def temper(y: int) -> int:
    y ^= y >> 11
    y ^= (y << 7) & 0x9D2C5680
    y ^= (y << 15) & 0xEFC60000
    y ^= y >> 18
    return y & 0xFFFFFFFF


def words_from_state(mt: list[int], pos: int, count: int) -> list[int]:
    """MT19937 standard : vrille quand pos >= N, puis temper key[pos]."""
    mt = list(mt)
    out = []
    for _ in range(count):
        if pos >= N:
            for kk in range(N):
                y = (mt[kk] & 0x80000000) | (mt[(kk + 1) % N] & 0x7FFFFFFF)
                mt[kk] = mt[(kk + M) % N] ^ (y >> 1) ^ (MATRIX_A if y & 1 else 0)
            pos = 0
        out.append(temper(mt[pos]))
        pos += 1
    return out


def numpy_raw_words(seed: int, count: int = 10) -> list[int]:
    import numpy as np

    rs = np.random.RandomState(seed)
    _name, key, pos, _hg, _g = rs.get_state()
    return words_from_state([int(x) for x in key], int(pos), count)


def res53(a: int, b: int) -> float:
    return ((a >> 5) * 67108864.0 + (b >> 6)) / 9007199254740992.0


# ---------------------------------------------------------------- harnais C#
def transform_class(name: str, src: str) -> str:
    """Renommage (classe + constructeur) + promotion private->public de
    NextUInt32 la ou elle est privee. Corps d'algorithme intact."""
    src = src.replace("Mt19937", name)
    src = src.replace("private uint NextUInt32()", "public uint NextUInt32()")
    return src


def ctor_style(cls: str) -> str:
    """Style d'amorcage : 'int' (ctor int), 'ulong' (ctor ulong), 'seed' (method)."""
    if re.search(r"public\s+\w+\s*\(\s*ulong", cls):
        return "ulong"
    if re.search(r"public\s+\w+\s*\(\s*int", cls):
        return "int"
    return "seed"


def new_expr(name: str, style: str, seed: int) -> str:
    if style == "seed":
        return f"new {name}()"
    if style == "ulong":
        return f"new {name}((ulong){seed})"
    return f"new {name}({seed})"


def seed_stmt(name: str, style: str, seed: int, var: str) -> str:
    if style == "seed":
        return f"var {var} = new {name}(); {var}.Seed({seed});"
    return f"var {var} = {new_expr(name, style, seed)};"


def build_program(variants: dict[str, tuple[str, list[int], str]]) -> str:
    parts = ["using System;", "using System.Collections.Generic;", "using System.Text;", ""]
    for name, (src, _seeds, _style) in variants.items():
        parts.append(transform_class(name, src))
        parts.append("")
    main = ["static class Harness", "{", "    static string S(List<uint> xs) =>",
            "        string.Join(\",\", xs.ConvertAll(x => x.ToString()).ToArray());", "",
            "    static void Main()", "    {", "        var sb = new StringBuilder();"]
    for name, (_src, seeds, style) in variants.items():
        has_double = "NextDouble" in _src
        has_randbelow = "RandBelow" in _src
        for seed in seeds:
            main.append(f"        // {name} seed={seed}")
            main.append("        {")
            main.append("            " + seed_stmt(name, style, seed, "m"))
            main.append("            var w = new List<uint>();")
            main.append("            for (int i = 0; i < 10; i++) w.Add(m.NextUInt32());")
            main.append(f"            sb.AppendLine($\"{name}|{seed}|WORDS|\" + S(w));")
            if has_double:
                main.append("            " + seed_stmt(name, style, seed, "m2"))
                main.append("            var d = new List<string>();")
                main.append("            for (int i = 0; i < 10; i++) d.Add(m2.NextDouble().ToString(\"R\","
                            " System.Globalization.CultureInfo.InvariantCulture));")
                main.append(f"            sb.AppendLine($\"{name}|{seed}|DOUBLES|\" + string.Join(\",\", d.ToArray()));")
            if has_randbelow:
                main.append("            " + seed_stmt(name, style, seed, "m3"))
                main.append("            var rb = new List<uint>();")
                main.append("            for (int i = 0; i < 10; i++) rb.Add((uint)m3.RandBelow(100));")
                main.append(f"            sb.AppendLine($\"{name}|{seed}|RANDBELOW|\" + S(rb));")
            main.append("        }")
    main += ["        Console.Write(sb.ToString());", "    }", "}"]
    return "\n".join(parts + main) + "\n"


def run_csharp_harness(program: str) -> dict[tuple[str, int, str], str]:
    dotnet = shutil.which("dotnet")
    if dotnet is None:
        raise RuntimeError("dotnet absent : cote C# non mesurable")
    with tempfile.TemporaryDirectory(prefix="mt19937-") as td:
        (Path(td) / "Program.cs").write_text(program, encoding="utf-8")
        (Path(td) / "harness.csproj").write_text(
            "<Project Sdk=\"Microsoft.NET.Sdk\">\n"
            "  <PropertyGroup>\n"
            "    <OutputType>Exe</OutputType>\n"
            "    <TargetFramework>net10.0</TargetFramework>\n"
            "    <ImplicitUsings>disable</ImplicitUsings>\n"
            "    <Nullable>disable</Nullable>\n"
            "  </PropertyGroup>\n"
            "</Project>\n",
            encoding="utf-8",
        )
        proc = subprocess.run([dotnet, "run", "--project", td],
                              capture_output=True, text=True,
                              encoding="utf-8", errors="replace", timeout=600)
        if proc.returncode != 0:
            raise RuntimeError(f"dotnet run echoue : {proc.stderr[:400]}")
        out: dict[tuple[str, int, str], str] = {}
        for line in proc.stdout.splitlines():
            if line.count("|") == 3:
                var, seed, stream, vals = line.split("|")
                out[(var, int(seed), stream)] = vals
        return out


# ---------------------------------------------------------------- comparaison
def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=str(Path(__file__).resolve().parents[2]))
    args = ap.parse_args()
    repo = Path(args.repo)

    try:
        import numpy as np
    except ImportError:
        print("DEGRADE : numpy absent, reference numpy non mesurable", file=sys.stderr)
        return 2

    # Extraction des classes + graines par carnet.
    variants: dict[str, tuple[str, list[int], str]] = {}
    provenance: dict[str, list[str]] = {}
    for rel in NOTEBOOKS:
        path = repo / rel
        if not path.exists():
            print(f"ABSENT : {rel}", file=sys.stderr)
            continue
        nb = json.loads(path.read_text(encoding="utf-8"))
        cls = None
        for src in code_sources(nb):
            cls = extract_class(src)
            if cls:
                break
        if cls is None:
            print(f"SANS CLASSE : {rel}", file=sys.stderr)
            continue
        stem = path.stem
        # Un nom de variante par corps de classe distinct (sha1 du corps).
        import hashlib
        h = hashlib.sha1(cls.encode("utf-8")).hexdigest()[:8]
        name = f"Mt_{h}"
        seeds = notebook_seeds(nb) or [0]
        if name in variants:
            provenance[name].append(stem)
            old_cls, old_seeds, style = variants[name]
            variants[name] = (old_cls, sorted(set(old_seeds + seeds)), style)
        else:
            variants[name] = (cls, seeds, ctor_style(cls))
            provenance[name] = [stem]

    program = build_program(variants)
    try:
        harness = run_csharp_harness(program)
    except RuntimeError as exc:
        print(f"DEGRADE : {exc}", file=sys.stderr)
        return 2

    print(f"# Confrontation Mt19937 -- {len(variants)} variantes distinctes, "
          f"{len(NOTEBOOKS)} carnets")
    print()
    print("| Variante | Carnets | Graine | Flux | Verdict |")
    print("|---|---|---|---|---|")
    for name, (_cls, seeds, _style) in sorted(variants.items()):
        carnets = ", ".join(provenance[name])
        for seed in seeds:
            words = harness.get((name, seed, "WORDS"))
            if words is None:
                continue
            cs_w = [int(x) for x in words.split(",")]
            np_w = numpy_raw_words(seed, 10)
            verdict_np = "numpy OK" if cs_w == np_w else "numpy non"
            # lignee CPython : mots -> res53 == random() de CPython
            py = random.Random(seed)
            py_d = [py.random() for _ in range(4)]
            cs_d_from_w = [res53(cs_w[i], cs_w[i + 1]) for i in range(0, 8, 2)]
            verdict_py = "CPython OK" if cs_d_from_w == py_d else "CPython non"
            tags = [verdict_np, verdict_py]
            doubles = harness.get((name, seed, "DOUBLES"))
            if doubles:
                cs_d = [float(x) for x in doubles.split(",")]
                np_d = [float(x) for x in np.random.RandomState(seed).random_sample(10)]
                py2 = random.Random(seed)
                py_d10 = [py2.random() for _ in range(10)]
                if cs_d == np_d:
                    tags.append("doubles=numpy")
                elif cs_d == py_d10:
                    tags.append("doubles=CPython")
                else:
                    tags.append("doubles divergent")
            randbelow = harness.get((name, seed, "RANDBELOW"))
            if randbelow:
                cs_rb = [int(x) for x in randbelow.split(",")]
                py3 = random.Random(seed)
                py_rb = [py3.randrange(100) for _ in range(10)]
                tags.append("randbelow=CPython" if cs_rb == py_rb else "randbelow divergent")
            lineage = (" lignee numpy" if verdict_np == "numpy OK"
                       else " lignee CPython" if verdict_py == "CPython OK" else " INCONNU")
            print(f"| `{name}` | {carnets} | {seed} | WORDS"
                  f"{' +DOUBLES' if doubles else ''}{' +RANDBELOW' if randbelow else ''} "
                  f"| {' / '.join(tags)} |{lineage} |")
    print()
    print("Lecture : 'numpy OK' = flux de mots 32 bits identique a RandomState(graine) ;")
    print("'CPython OK' = mots -> genrand_res53 identique a random.Random(graine).random() ;")
    print("'randbelow=CPython' = RandBelow(100) identique a randrange(100) de CPython.")
    print("Les deux lignees ne peuvent pas etre satisfaites en meme temps :")
    print("numpy (graine scalaire) amorce par init_genrand, CPython par init_by_array.")
    return 0


if __name__ == "__main__":
    sys.exit(main())