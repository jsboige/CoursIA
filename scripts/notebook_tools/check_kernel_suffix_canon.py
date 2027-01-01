#!/usr/bin/env python3
"""Garde de casse canonique des suffixes de noyau (#15489, defaut 3).

Origine -- W0 de #5081/#11840, point 3 de #15489 :

    "Aucun garde dedie n'impose la casse canonique `Python` / `CSharp` / `Lean`
     apres adoption d'une serie."

La tranche precedente (#15503) a livre le parseur partage `nommage/naming_canon.py` en
declarant explicitement hors de sa portee "la casse canonique des suffixes de
langue" : un module qui lit un nom sans lire sa casse ne peut pas fermer ce
defaut, et il l'ecrit lui-meme pour ne pas passer pour le canon entier. C'est ce
trou que ce fichier ferme.

CE QUE CE GARDE MESURE
----------------------
Sur les seuls notebooks AJOUTES par la revision, deux choses :

1. **Casse du suffixe** -- un nouvel `-python` au lieu de `-Python`, `-csharp` au
   lieu de `-CSharp`, porte une casse hors canon. Un `-Csharp` dans une serie
   qui n'a PAS adopte la casse canonique ne rougit pas : la mesure de l'arbre
   donne 114 `-Csharp` contre 16 `-CSharp`, et imposer la regle a une serie qui
   n'a pas tranche fabrique du rouge sans defaut -- lecon du garde de zero-pad
   (#12586). L'adoption est une **liste explicite** (`kernel_suffix_canon.json`),
   jamais une deduction.

2. **Coherence suffixe <-> noyau reel** -- le suffixe dit quel moteur execute le
   notebook, et il peut mentir. Mesure : `GenAI/SemanticKernel/
   Workbook-Template-Python.ipynb` porte `-Python` et un kernelspec `.net-csharp`.
   Deux lecteurs du meme nom (le fichier, le metadata) se contredisent, et rien
   ne le signalait. Ce defaut la est independant de toute adoption.

CE QU'IL NE MESURE PAS, ET POURQUOI LA LISTE EST COURTE
-------------------------------------------------------
`KERNEL_LANG_SUFFIXES` couvre les quatre suffixes qui NOMMENT le noyau depuis
l'arbitrage mainteneur 25/09 (#17784 / #16231 c.5829840595) :

    -Csharp / -CSharp  130 fichiers  -> 130 x kernelspec `.net-csharp`
    -Python             44 fichiers  -> 41 x `python3`, 2 x `coursia-ml-training`,
                                        1 x `.net-csharp` (le defaut ci-dessus)
    -Lean                              -> kernelspec `lean4*`
    -Lean-Python                       -> kernelspec `python3*` PILOTANT Lean
                                        (subprocess lake/lean, LeanDojo, REPL)

Un nom de kernelspec ne prouve pas le moteur qui execute : `leandojo-v2` est
un Python 3.12 (paquet `lean_dojo_v2` installe) qui PILOTE Lean, et
`python3-lean` un Python des series Lean. Les deux sont lus comme Python --
cf `PYTHON_ENV_PREFIXES` (#29040).

L'exclusion mesuree de `-Lean` ("marque le contenu, pas le moteur") restait
vraie pour l'ancien nommage ; la decision de nommage l'inverse : le suffixe est
desormais TOUJOURS present et TOUJOURS dernier, `-Lean` nomme un notebook
execute par Lean, `-Lean-Python` un notebook Python qui pilote Lean. Les ~50
notebooks de `SymbolicAI/Lean` prennent leur suffixe canonique par les passes
phase 2 de #16231 (outil `rename_notebooks.py`), et ce garde ne jugeant que
les AJOUTS, l'heritage ne rougit pas -- c'est le perimetre delta qui rend
l'arbitrage appliquable sans vague rouge. `-FSharp` reste exclu : aucun
kernelspec F# n'existe dans l'arbre et `.net-csharp` est partage par les
langages .NET. Exclusion mesuree, pas un oublie.

Ce qu'il ne mesure toujours PAS : le contenu, l'index de position (c'est
`check_duplicate_notebook_index.py`), la reservation d'un slot contre les PR
ouvertes (point 4 de #15489), ni la configuration padding par serie (point 5).
Un vert dit "les suffixes des notebooks ajoutes sont coherents", jamais "le
corpus est homogene" -- les 114 `-Csharp` herites restent, deliberement.

PORTEE DELTA
------------
Les fichiers examines sont lus en `--no-renames --diff-filter=A`, comme le garde
de collision d'index : un `git mv X.ipynb X-Csharp.ipynb` introduit un suffixe
non canonique et sort par defaut en `R100`, que `--diff-filter=A` ecarterait. Le
rename est une manoeuvre legitime ; c'est le nom introduit qui est juge. Les
defauts herites ne rougissent donc pas -- c'est ce qui rend l'adoption d'une
serie compatible avec ses fichiers deja non conformes.

Usage
-----
    python scripts/notebook_tools/check_kernel_suffix_canon.py --base origin/main
    python scripts/notebook_tools/check_kernel_suffix_canon.py --base origin/main --json
    python scripts/notebook_tools/check_kernel_suffix_canon.py --scan-all
    python scripts/notebook_tools/check_kernel_suffix_canon.py --self-test
    python scripts/notebook_tools/check_kernel_suffix_canon.py --base origin/main --require-suffix

CLIQUET #17784 : par defaut un notebook AJOUTE sans suffixe de noyau est liste
en advisory (rc inchange) ; `--require-suffix` en fait une violation. Phase
advisory d'abord, mesure des faux positifs, blocage ensuite (flip dans
fast_lane_registry).

Sortie : 0 = aucun defaut introduit ; 1 = defaut ; 2 = erreur d'invocation.
Le denombrement des fichiers examines et la ventilation par etat sont TOUJOURS
imprimes : "rien trouve" et "rien regarde" ne doivent jamais se confondre.
"""
from __future__ import annotations

import argparse
import errno
import fnmatch
import json
import os
import subprocess
import sys
import time
from pathlib import Path

_here = str(Path(__file__).resolve().parent)
if _here not in sys.path:
    sys.path.insert(0, _here)
# La liste des suffixes de noyau vient du canon partage (#5081/#15489) : deux
# lectures du meme nom divergent au premier cas limite, c'est ce que la tranche
# #15503 a corrige. Ce garde lit `KERNEL_LANG_SUFFIXES` au lieu de redefinir
# `("-csharp", "-python")` une troisieme fois.
from nommage.naming_canon import KERNEL_LANG_SUFFIXES  # noqa: E402

CONFIG_PATH = Path(__file__).resolve().parent / "kernel_suffix_canon.json"

# Casse canonique par famille de SUFFIXE, telle que #15489 la nomme
# (`CSharp` / `Python`) et que l'arbitrage 25/09 l'etend (`Lean`,
# `Lean-Python`).
KERNEL_CANONICAL = {"csharp": "CSharp", "python": "Python",
                    "lean": "Lean", "lean-python": "Lean-Python",
                    "rust": "Rust"}

# Quelles familles de NOYAU un suffixe peut nommer sans mentir. Cas non trivial :
# `-Lean-Python` nomme un notebook PYTHON qui pilote Lean (subprocess lake/lean,
# LeanDojo, REPL -- cf rename_notebooks.py) : son kernelspec est `python3*`, et
# c'est COHERENT. Un kernelspec `lean4*` n'a pas besoin de suffixe compose.
SUFFIX_KERNEL_COMPAT = {"csharp": {"csharp"}, "python": {"python"},
                        "lean": {"lean"}, "lean-python": {"python"},
                        "rust": {"rust"}}

# Environnements Python du depot dont le nom ne commence pas par `python`.
# Mesures dans l'arbre, pas supposes : `coursia-ml-training` (27 notebooks),
# `conda-torch` (2), `pyphi` (6), `global-3.13` (1). Le prefixe `python` couvre
# les autres (`python3`, `python3-wsl`, `python3-coursia2`, ...). Un kernelspec
# absent de ces regles n'est pas devine : il tombe en `unknown_kernel`, etat
# VISIBLE, jamais un vert silencieux.
# `dia-tts` : environnement python du carnet `Audio-02-08-Expressive-TTS-Python`
# (kernelspec `{"display_name": "Python (dia-tts)", "language": "python",
# "name": "dia-tts"}`), arbitrage #31009 (voie 2). Il entre dans la table
# MIROIR pour que le carnet soit REELLEMENT controle : avant l'entree, ce
# noyau etait `unknown_kernel` (verdict `info`) et echappait a la garde ;
# apres, son suffixe `-Python` est verifie contre la famille python.
# `gsplat310` : environnement python des carnets `3D-04` et `3D-05` de la serie
# `GenAI/3D` (kernelspec `{"display_name": "Python 3.10 (gsplat)",
# "language": "python", "name": "gsplat310"}`), meme entree que `dia-tts`,
# pour #31805 : sans elle les deux carnets echappent a la garde apres leur
# renommage canonique (`-Python`).
# `py310-gpu` : environnement python du carnet `ML/Vision/4.6c` (kernelspec
# `{"display_name": "Py310-Gpu", "language": "py310-gpu", "name":
# "py310-gpu"}`, `language_info.name == "python"`), meme entree que
# `dia-tts`, pour #31802 : sans elle le carnet echappe a la garde apres son
# renommage canonique (`-Python`). Table MIROIR de
# `nommage.rename_notebooks_plan.PYTHON_KERNELS`.
PYTHON_ENV_NAMES = {"coursia-ml-training", "conda-torch", "pyphi", "global-3.13",
                    "dia-tts", "gsplat310", "py310-gpu"}

# Environnements PYTHON dont le NOM commence par `lean`. Un nom de noyau n'est
# pas une preuve du moteur qui execute : `leandojo-v2` est un Python 3.12 ou
# `lean_dojo_v2` est installee -- le carnet QUI PILOTE Lean depuis Python
# (suffixe `-Lean-Python`, cf SUFFIX_KERNEL_COMPAT et la docstring du module).
# Mesure du 28/11 (#29040) sur les 2257 carnets de l'arbre : les 76 carnets
# sous `lean4-wsl*` declarent `language_info.name = lean4`, et le SEUL carnet
# sous `leandojo-v2` declare `python`. Ces environments sont donc lus AVANT le
# prefixe `lean`, sinon l'organe contredit sa propre docstring et renvoie un
# `kernel_mismatch` sur un carnet parfaitement canonique.
PYTHON_ENV_PREFIXES = ("leandojo",)


def kernel_family(kernelspec: str | None) -> str | None:
    """Famille de noyau d'un `metadata.kernelspec.name`, ou None si non reconnue.

    Lecture par FAMILLE et non par nom exact : le depot emploie `python3`,
    `python3-wsl`, `python3-coursia2` et `coursia-ml-training` pour le meme
    noyau, et une table fermee de noms exacts rouvrirait le defaut au prochain
    environnement ajoute -- meme piege que la liste de suffixes incomplete.

    L'ORDRE des tests est une decision, pas un detail : Python est lu avant
    Lean (`PYTHON_ENV_PREFIXES`), parce qu'un environnement se nomme par son
    contenu et qu'un nom qui commence par `lean` peut designer un Python.
    """
    if not kernelspec:
        return None
    low = kernelspec.strip().lower().lstrip(".")
    if "csharp" in low:
        return "csharp"
    if (low.startswith("python") or low in PYTHON_ENV_NAMES
            or low.startswith(PYTHON_ENV_PREFIXES)):
        return "python"
    if low.startswith("lean"):
        return "lean"
    if low.startswith("rust"):
        return "rust"
    return None


def raw_kernel_suffix(stem: str) -> str | None:
    """Suffixe de noyau tel qu'ECRIT (casse d'origine), ou None.

    `naming_canon.lang_of` normalise en minuscules -- c'est ce qu'il faut pour
    apparier deux rendus, et exactement ce qui interdit de juger la casse. On
    relit donc le suffixe brut en s'appuyant sur la MEME liste partagee : la
    grammaire reste au canon, seul le jugement de casse est local.
    """
    low = stem.lower()
    for suf in KERNEL_LANG_SUFFIXES:
        if low.endswith(suf):
            return stem[len(stem) - len(suf):]
    return None


def load_config(path: Path) -> dict:
    """Configuration explicite : series ayant adopte le canon + exceptions."""
    if not path.is_file():
        return {"adopted": [], "exceptions": []}
    with path.open(encoding="utf-8") as fh:
        data = json.load(fh)
    data.setdefault("adopted", [])
    data.setdefault("exceptions", [])
    return data


def glob_match(path: str, pattern: str) -> bool:
    """Motif d'adoption. `.../**` couvre le dossier et toute sa descendance.

    `fnmatch.fnmatchcase` et non `fnmatch.fnmatch` : ce dernier replie la casse
    sous Windows (`normcase`) et pas sous Linux, donc le meme depot rendrait deux
    verdicts selon la machine du runner.
    """
    if not pattern:
        return False
    if pattern.endswith("/**"):
        base = pattern[:-3]
        return path == base or path.startswith(base + "/")
    return fnmatch.fnmatchcase(path, pattern)


def is_adopted(path: str, adopted: list[dict]) -> dict | None:
    for entry in adopted:
        if glob_match(path, entry.get("path_glob", "")):
            return entry
    return None


def find_exception(path: str, exceptions: list[dict]) -> dict | None:
    """Exception declarée, par chemin exact (`path`) ou par motif (`path_glob`).

    Le motif existe pour qu'une convention MINUSCULE assumee par une serie
    entiere (cf la contre-exemple Fort-Boyard de `kernel_suffix_canon.json`) se
    declare en une ligne au lieu d'enumerer ses fichiers un par un.
    """
    for entry in exceptions:
        if entry.get("path") == path:
            return entry
        if entry.get("path_glob") and glob_match(path, entry["path_glob"]):
            return entry
    return None


def read_kernelspec(abs_path: Path) -> tuple[str | None, bool]:
    """(kernelspec.name, metadata_present). Ne leve jamais : un notebook
    illisible ou sans metadata est un etat a part, pas un crash de garde."""
    try:
        with abs_path.open(encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError):
        return None, False
    meta = data.get("metadata")
    if not isinstance(meta, dict):
        return None, False
    ks = meta.get("kernelspec")
    name = ks.get("name") if isinstance(ks, dict) else None
    return (name if isinstance(name, str) else None), True


def classify(path: str, name: str, kernelspec: str | None, meta_present: bool,
             config: dict, enforce_suffix: bool = False) -> dict:
    """Etat d'un notebook ajoute. `verdict` = "violation" | "ok" | "info"."""
    stem = name[:-len(".ipynb")] if name.lower().endswith(".ipynb") else name
    raw = raw_kernel_suffix(stem)

    if raw is None:
        # Sans suffixe de noyau il n'y a rien a juger -- ce n'est pas une faute
        # de CE garde. Depuis l'arbitrage 25/09 (#17784/#16231) le suffixe est
        # cense etre toujours present : le cliquet `--require-suffix` en fait
        # une violation sur demande (advisory d'abord, bloquant ensuite).
        verdict = "violation" if enforce_suffix else "info"
        return {"file": path, "state": "no_kernel_suffix", "verdict": verdict}

    # L'exception est lue APRES la presence d'un suffixe : declarer une exception
    # sur un fichier sans suffixe de noyau n'a pas de sens et ne doit pas creer
    # un etat `exception` trompeur.
    exc = find_exception(path, config.get("exceptions", []))
    if exc is not None:
        return {"file": path, "state": "exception", "verdict": "info",
                "reason": exc.get("reason", "")}

    if not meta_present or kernelspec is None:
        # "rien trouve" != "rien regarde" : sans kernelspec la coherence est
        # INVERIFIABLE, etat distinct et non silencieux.
        return {"file": path, "state": "kernelspec_missing", "verdict": "info"}

    fam = kernel_family(kernelspec)
    if fam is None:
        return {"file": path, "state": "unknown_kernel", "verdict": "info",
                "kernelspec": kernelspec}

    got_case = raw.lstrip("-_")
    suffix_fam = got_case.lower()

    # 1. Le suffixe contredit le noyau : defaut factuel, hors adoption. La
    #    compatibilite se lit par SUFFIXE (`-Lean-Python` + noyau python est
    #    legitime, c'est un notebook qui PILOTE Lean) : une table a double
    #    entree, pas une egalite naive. Le message nomme les deux versions.
    if fam not in SUFFIX_KERNEL_COMPAT.get(suffix_fam, set()):
        return {"file": path, "state": "kernel_mismatch", "verdict": "violation",
                "suffix": raw, "kernelspec": kernelspec}

    # 2. Casse hors canon : defaut seulement dans une serie qui a adopte.
    want = KERNEL_CANONICAL[suffix_fam]
    if got_case != want:
        adoption = is_adopted(path, config.get("adopted", []))
        if adoption is not None:
            return {"file": path, "state": "case_deviation",
                    "verdict": "violation", "suffix": raw, "expected": want,
                    "adopted": adoption.get("note", "")}
        return {"file": path, "state": "case_deviation_unadopted",
                "verdict": "info", "suffix": raw, "expected": want}

    return {"file": path, "state": "canonical", "verdict": "ok", "suffix": raw}


# ------------------------------------------------------------------ sources
# EAGAIN au spawn (contention de processus, p.ex. pytest-xdist -n 4 sur le
# runner) est transitoire : sans reprise, le garde crashait en traceback
# (exit 1, stdout vide -- flake diagnostique sur #16125, tentative 1). On
# retente borne ; les autres OSError propagent comme avant.
_EAGAIN_ERRNOS = (errno.EAGAIN, getattr(errno, "EWOULDBLOCK", errno.EAGAIN))
_EAGAIN_ATTEMPTS = 3
_EAGAIN_BACKOFF = (0.05, 0.15)  # avant les 2e et 3e tentatives


def _est_eagain(exc):
    return isinstance(exc, OSError) and exc.errno in _EAGAIN_ERRNOS


def _git(args: list[str]) -> str:
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    for tentative in range(_EAGAIN_ATTEMPTS):
        try:
            r = subprocess.run(["git", "-c", "core.quotePath=false"] + args, capture_output=True, text=True,
                               encoding="utf-8", errors="replace", env=env)
            break
        except OSError as exc:
            if not _est_eagain(exc) or tentative == _EAGAIN_ATTEMPTS - 1:
                raise
            time.sleep(_EAGAIN_BACKOFF[tentative])
    if r.returncode != 0:
        raise RuntimeError("git %s -> %s"
                           % (" ".join(args), (r.stderr or "").strip()[:200]))
    return r.stdout


def repo_root() -> Path:
    """Racine du depot JUGE, resolue depuis git (cwd), pas depuis le script.

    Le garde lit le contenu des notebooks qu'il vient d'identifier par `git
    diff` : les deux doivent porter sur le meme arbre. Une racine figee sur
    `__file__` lirait le depot qui heberge le script -- faux des qu'on lance le
    garde depuis un worktree, et impossible a tester sur un depot temporaire.
    """
    try:
        return Path(_git(["rev-parse", "--show-toplevel"]).strip())
    except RuntimeError:
        return Path(__file__).resolve().parents[2]


def added_notebooks(base: str, head: str) -> list[str]:
    """Notebooks AJOUTES, renames repliés en suppressions + additions.

    Meme raison que le garde de collision d'index : `git mv X.ipynb
    X-Csharp.ipynb` introduit le suffixe non canonique et sort en `R` par
    defaut -- une vue qui l'ecarte ne verrait jamais le cas qu'elle doit juger.
    """
    out = _git(["diff", "--no-renames", "--diff-filter=A", "--name-only",
                "%s...%s" % (base, head)])
    return [l.strip() for l in out.splitlines()
            if l.strip().lower().endswith(".ipynb")]


def notebooks_in_tree(root: Path, sub: str = "MyIA.AI.Notebooks") -> list[str]:
    """Notebooks de l'arbre, en chemins relatifs a la racine du depot."""
    base = root / sub
    if not base.is_dir():
        base = root
    return sorted(p.relative_to(root).as_posix()
                  for p in base.rglob("*.ipynb") if p.is_file())


def examine(paths: list[str], config: dict, enforce_suffix: bool = False) -> list[dict]:
    root = repo_root()
    out = []
    for rel in paths:
        ks, meta = read_kernelspec(root / rel)
        out.append(classify(rel, os.path.basename(rel), ks, meta, config,
                            enforce_suffix=enforce_suffix))
    return out


def _detail(r: dict) -> str:
    if r["state"] == "kernel_mismatch":
        return "  (suffixe %s, noyau %s)" % (r.get("suffix"), r.get("kernelspec"))
    if r["state"] in ("case_deviation", "case_deviation_unadopted"):
        return "  (suffixe %s, casse attendue %s)" % (r.get("suffix"),
                                                     r.get("expected"))
    if r["state"] == "unknown_kernel":
        return "  (noyau %s absent de la table de familles)" % r.get("kernelspec")
    if r["state"] == "exception":
        return "  (%s)" % r.get("reason", "")
    return ""


# ------------------------------------------------------------------ self-test
_SUFFIX_CASES = [
    ("-CSharp", "-CSharp"), ("-Csharp", "-Csharp"), ("-csharp", "-csharp"),
    ("-Python", "-Python"), ("-python", "-python"),
    # Depuis l'arbitrage 25/09 (#17784/#16231) : `-Lean` et `-Lean-Python` sont
    # des suffixes de noyau (l'ancienne exclusion mesuree est inversee par
    # decision de nommage, cf nommage/naming_canon.py). `_en` reste un sibling i18n
    # (#4980), `-Native` reste une queue legacy (resorbee par
    # rename_notebooks.py au profit de `-Lean`).
    ("-Lean", "-Lean"), ("-Lean-Python", "-Lean-Python"),
    ("-lean-python", "-lean-python"),
    ("-FSharp", None), ("_en", None), ("-Native", None),
    ("", None),
]
_FAMILY_CASES = [
    (".net-csharp", "csharp"), ("python3", "python"),
    ("python3-wsl", "python"), ("python3-coursia2", "python"),
    ("coursia-ml-training", "python"), ("conda-torch", "python"),
    ("pyphi", "python"), ("global-3.13", "python"),
    ("lean4-wsl", "lean"), ("lean4", "lean"), ("lean4-wsl-perc", "lean"),
    # Python lu AVANT le prefixe `lean` (#29040) : `leandojo-v2` est un Python
    # qui pilote Lean, `python3-lean` un Python des series Lean.
    ("leandojo-v2", "python"), ("python3-lean", "python"),
    ("", None), (None, None), ("smartcontracts", None),
]


def self_test() -> int:
    ko = 0
    print("--- suffixe brut de noyau (casse preservee) ---")
    for suffix, want in _SUFFIX_CASES:
        stem = "04-Item" + suffix
        got = raw_kernel_suffix(stem)
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-22s -> %-9s (attendu %s)"
              % ("OK" if ok else "KO", stem, got, want))
    print("--- famille de noyau ---")
    for ks, want in _FAMILY_CASES:
        got = kernel_family(ks)
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-24s -> %-9s (attendu %s)"
              % ("OK" if ok else "KO", ks, got, want))
    total = len(_SUFFIX_CASES) + len(_FAMILY_CASES)
    print("")
    print("%s : %d cas, %d echec(s)" % ("ECHEC" if ko else "SUCCES", total, ko))
    return 1 if ko else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Refuser un notebook ajoute dont le suffixe de noyau porte "
                    "une casse non canonique (serie adoptee) ou contredit le "
                    "noyau reel (#15489 defaut 3).")
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--config", default=str(CONFIG_PATH),
                    help="configuration d'adoption (defaut : celle livree)")
    ap.add_argument("--scan-all", action="store_true",
                    help="census de tout l'arbre au lieu du delta (mesure de "
                         "baseline ; sort en 1 si l'arbre porte des ecarts, y "
                         "compris herites)")
    ap.add_argument("--require-suffix", action="store_true",
                    help="cliquet #17784 : un notebook AJOUTE sans suffixe de "
                         "noyau est une violation (sinon : ligne advisory, "
                         "rc inchangé -- phase advisory avant blocage)")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    a = ap.parse_args(argv)

    if a.self_test:
        return self_test()

    config = load_config(Path(a.config))

    if a.scan_all:
        paths = notebooks_in_tree(repo_root())
        source = "arbre complet"
    else:
        try:
            paths = added_notebooks(a.base, a.head)
        except RuntimeError as e:
            print("ERREUR git : %s" % e, file=sys.stderr)
            return 2
        source = "%s...%s" % (a.base, a.head)

    # Le census (--scan-all) reste un denombrement : le cliquet ne juge que le
    # DELTA. Appliquer --require-suffix a l'arbre entier rougirait sur ~86 % du
    # corpus herite -- exactement la vague que le perimetre delta evite.
    results = examine(paths, config,
                      enforce_suffix=a.require_suffix and not a.scan_all)
    violations = [r for r in results if r["verdict"] == "violation"]
    by_state: dict[str, int] = {}
    for r in results:
        by_state[r["state"]] = by_state.get(r["state"], 0) + 1

    if a.json:
        print(json.dumps({
            "source": source,
            "examined": len(results),
            "violations": violations,
            "states": by_state,
            "adopted": config.get("adopted", []),
        }, indent=2, ensure_ascii=False))
        return 1 if violations else 0

    print("notebooks examines : %d   (source %s)" % (len(results), source))
    if not results:
        print("VERDICT: OK -- aucun notebook ajoute, rien a verifier.")
        return 0
    print("etats : " + ", ".join("%s=%d" % kv for kv in sorted(by_state.items())))
    for r in results:
        # `no_kernel_suffix` est l'etat par defaut du corpus herite (86 %) : le
        # lister en bulk noierait les etats qui, eux, demandent un regard. Sur
        # le DELTA il porte le cliquet #17784 (suffixe desormais cense etre
        # toujours present) : chaque ajout concerne est liste en advisory, et
        # devient violation sous `--require-suffix`.
        if r["state"] == "no_kernel_suffix" and r["verdict"] != "violation":
            if not a.scan_all:
                print("   [advisory:no_kernel_suffix] %s (cliquet #17784 : le "
                      "suffixe de noyau est cense etre present)"
                      % r["file"])
            continue
        if r["verdict"] != "ok":
            print("   [%s] %s%s" % (r["state"], r["file"], _detail(r)))
    if by_state.get("no_kernel_suffix") and a.scan_all:
        print("   (no_kernel_suffix : %d fichier(s) sans suffixe de noyau -- "
              "aucun moteur annonce, rien a juger, non listes)"
              % by_state["no_kernel_suffix"])
    if not violations:
        print("VERDICT: OK -- aucun defaut de suffixe sur les notebooks ajoutes.")
        return 0
    print("")
    print("VERDICT: SUFFIXE DE NOYAU NON CONFORME (%d)" % len(violations))
    print("")
    print("Un suffixe de noyau dit quel moteur execute le notebook ; le nom du "
          "fichier et son metadata ne doivent pas se contredire.")
    print("- `case_deviation` : le nom porte la bonne langue, la mauvaise casse "
          "-> un rename suffit.")
    print("- `kernel_mismatch` : le suffixe et le kernelspec divergent -> "
          "verifier quel noyau a REELLEMENT produit les sorties (regle C.2)")
    print("  avant de renommer : corriger le nom sans re-executer fabrique une "
          "preuve d'execution qui ne correspond plus au fichier.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
