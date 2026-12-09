"""Detecte les modules Python d'une serie qu'aucun carnet ne rend visible.

Epic de reference : **#29031** (enfant de #14468), reserve posee sur la PR
#29000 -- « existe-t-il, pour Python, l'equivalent de l'instrument Lean qui
detecte un fichier que rien ne construit et que rien n'importe ? ».

L'INSTRUMENT LEAN, ET CE QUI NE SE TRANSPLATE PAS
-------------------------------------------------
`scripts/lean/check_lean_orphans.py` (#19015) mesure un fichier `.lean` que
rien ne compile : il parse les `lean_lib` des lakefiles, reunit les globs,
et signale tout fichier non couvert -- en ajoutant l'atteignabilite par
import (un fichier absent des globs mais importe par un fichier qui EST dans
les globs n'est pas orphelin).

Il ne s'etend pas tel quel au Python, pour deux raisons distinctes :

1. il parse une construction **Lake** (`lean_lib`, `globs`, `roots`) qui n'a
   pas d'equivalent Python ;
2. le probleme qu'il regle n'a pas d'equivalent direct : en Lean, un fichier
   non compile est *construit sans etre vu* -- un vert CI qui ne compile
   rien. En Python, un module non importe n'est pas « compile sans etre
   vu », il est **invisible** au lecteur : personne ne le voit, et le
   repository porte un code que personne ne decouvre.

LA CLASSE MESUREE
-----------------
Un module `.py` de la serie (`MyIA.AI.Notebooks/**`) qu'**aucun carnet ne
rend visible** : ni import direct, ni import TRANSITIF (via un module
lui-meme expose), ni atteint par l'outillage du depot.

La distinction est portee par l'organe lui-meme, parce qu'un simple
drapeau « aucun carnet ne m'importe » est un faux positif massif :

| Classe            | Definition                                        | Attendu |
|-------------------|---------------------------------------------------|---------|
| **Code de support** | `scripts/**`, `**/_archive/**`, fixtures, generateurs de pages derivees, outillage du depot | **exclu** de l'alerte |
| **Code de fond**   | module de serie atteint par un TEST seulement     | **alerte** : le code existe, il est verifie, mais aucun lecteur ne le voit |
| **Code expose**    | module atteint par au moins un carnet             | conforme (controle negatif) |

Le code de fond et le code non couvert sont DEUX alerts, de gravites
differentes : le premier est verifie mais invisible, le second n'est ni
vu ni verifie.

LES TROIS REGLES DE RESOLUTION (mesurees sur l'arbre, 28/11)
-------------------------------------------------------------
1. **Les ancres.** Un carnet s'execute avec son repertoire comme racine
   d'import, et la serie comme racine supplementaire. La chaine des
   ancres d'un carnet va donc de son repertoire jusqu'a la racine des
   notebooks, TOUTES SERIES confondues : `IIT/ICT-Series/` est une serie a
   DEUX niveaux, et une ancre arretee a `IIT/` ne resoudrait jamais le
   paquet `ict`. Les repertoires que le carnet ajoute lui-meme a
   `sys.path` (`sys.path.insert(0, str(ICT_ROOT))` -- une VARIABLE, pas un
   litteral) sont couverts par cette chaine, sans parsing du
   `sys.path`.

2. **Les sous-modules.** `from ict import spectral` importe le
   SOUS-MODULE `ict/spectral.py`, meme si `ict/__init__.py` ne l'importe
   pas : c'est la mecanique d'import de Python. Un instrument qui s'arrete
   au paquet declare invisible tout le paquet qui n'est jamais importe
   explicitement -- un faux positif massif sur les series a paquet.

3. **Les imports relatifs.** `from .shapley import x` se resout depuis le
   PAQUET de l'importeur.

4. **Les chargements par chemin litteral** (triage #29128). Beaucoup de
   series ne font pas `import coeur` : elles chargent le fichier par son
   chemin -- `importlib.util.spec_from_file_location("coeur", "coeur.py")`,
   `subprocess.run([sys.executable, "run_comparison.py"])`, `%run
   data/generateur.py`. Un module ainsi charge est vu par le lecteur ; il
   n'est pas orphelin. La regle exige DEUX choses : un litteral `.py` dans
   une cellule CODE, et un idiome de chargement dans la meme cellule
   (`_CHARGEURS`) ou un magic `%run`/`!python`. Un litteral cite dans un
   message d'erreur (`"voir data/generateur.py"`) n'expose rien : une
   citation n'est pas un chargement. Le litteral se resout par les ancres,
   puis par nom de fichier -- et seulement si ce nom est UNIQUE dans
   l'arbre (meme prudence que le repli de la regle 2).

   Une cellule **non-Python** (C#, JavaScript, Java) porte le nom sans
   parser en Python : le litteral y est lu en TEXTE, et compte quand la
   MEME cellule compose un chemin ou lance un processus
   (`Path.Combine`, `ProcessStartInfo`/`Process.Start`, `child_process`,
   `Runtime.exec`, ...). Un garde (`File.Exists`) ou un message
   (`FileNotFoundException`) ne suffit pas -- meme distinction
   chargement/citation que ci-dessus.

PERIMETRE ET EXCLUSIONS
-----------------------
Univers : les fichiers SUIVIS (`git ls-files`) `*.py` sous
`MyIA.AI.Notebooks/`. Les exclusions sont EXPLICITES (des motifs de
chemin, pas une heuristique de nom) :

- `**/scripts/**` -- l'outillage de la serie ;
- `**/_archive/**`, `**/_output/**`, `**/__pycache__/**` -- hors etat ;
- `**/tests/**`, `**/test_*.py`, `**/*_test.py`, `**/conftest.py` --
  les tests ne sont pas de la matiere de serie ;
- `**/fixtures/**` -- donnees de test, pas du code expose ;
- tout module atteint par un fichier de `scripts/**` : c'est du CODE DE
  SUPPORT par definition (il existe pour l'outillage, pas pour le
  lecteur).
- un module sous un repertoire `**/data/**` : version de donnees et
  GENERATEURS de fixtures. Il reste resolvable (`%run data/generateur.py`
  l'expose), mais s'il n'est atteint par personne il ne s'alerte pas --
  c'est du support, pas de la matiere de serie (mesure du 2026-12-05 :
  les deux `.py` suivis sous un `data/` sont des generateurs, #29128).

Aucun nom de fichier n'est lu pour DEVINER une classe : `utils.py`,
`helpers.py` ou `core.py` sont traites exactement comme les autres.

MODE
----
- audit du stock : rapport trie, exit 0 ;
- `--strict` : le rapport devient une garde bloquante (exit 1).

POLITIQUE DE CABLAGE (advisory d'abord)
-----------------------------------------
L'organe est cable en **advisory nocturne**
(`.github/workflows/python-orphans-advisory.yml`) : le job sort TOUJOURS en
exit 0 et se contente de signer des warnings. Le mode `--strict` n'est PAS
branche -- comme pour `check_lean_orphans.py`, le passage en strict suppose
une phase de remission MESUREE : on constate d'abord la dette reelle sur
`main`, puis sa remise a zero, et seulement ensuite un job strict par job.

Mesure sur `main` au 28/11 : 2 257 carnets lus, 760 modules a l'univers,
245 exposes, 23 de support, **508 orphelins** (122 de fond, 386 non
couverts). La classe mesuree est SUBSTANTIELLE : ce ne sont pas des
modules de support.

Usage
-----
    python scripts/notebook_tools/check_python_orphans.py
    python scripts/notebook_tools/check_python_orphans.py --json
    python scripts/notebook_tools/check_python_orphans.py --series GameTheory
    python scripts/notebook_tools/check_python_orphans.py --strict
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import re
import subprocess
import sys
import warnings
from collections import deque
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath

#: Racine des series mesurees.
SERIES_ROOT = "MyIA.AI.Notebooks"

#: Repertoire dont les fichiers sont de l'OUTILLAGE : un module qu'ils
#: atteignent est du code de support, exclu de l'alerte.
OUTILLAGE_ROOT = "scripts"


@dataclass
class _Import:
    """Un import lu dans une source.

    `niveau` : 0 pour un import absolu, >0 pour un import relatif
    (`from . import x` : niveau 1). `module` : le module vise (None pour
    `from . import x`). `noms` : les symboles demandes -- pour
    `from paquet import sous_module`, le sous-module est un import a part
    entiere.
    """

    niveau: int = 0
    module: str | None = None
    noms: list[str] = field(default_factory=list)


def _exclu(chemin: str) -> bool:
    """Le chemin est-il hors univers ? (motifs explicites, sans heuristique)."""
    p = PurePosixPath(chemin)
    parties = p.parts
    if parties[:1] == ("scripts",) or "/scripts/" in f"/{chemin}/":
        return True
    if any(part in ("_archive", "_output", "__pycache__", "fixtures", "tests")
           for part in parties[:-1]):
        return True
    nom = p.name
    if nom == "conftest.py" or nom.startswith("test_") or nom.endswith("_test.py"):
        return True
    return False


def _racine_de_serie(chemin: str) -> str:
    """Le premier niveau de serie d'un chemin : `MyIA.AI.Notebooks/<serie>`.

    `MyIA.AI.Notebooks/IIT/ICT-Series/x.py` -> `MyIA.AI.Notebooks/IIT`.
    Sert au filtre `--series` et au nom dotted ; la CHAINE DES ANCRES, elle,
    va jusqu'a `MyIA.AI.Notebooks` (regle 1).
    """
    parties = PurePosixPath(chemin).parts
    if len(parties) < 3 or parties[0] != "MyIA.AI.Notebooks":
        return SERIES_ROOT
    return f"{SERIES_ROOT}/{parties[1]}"


def _racines_import(chemin: str) -> list[str]:
    """Les repertoires candidates a la resolution d'un import.

    Pour un carnet : son repertoire, puis TOUS ses ancres jusqu'a la racine
    des notebooks incluse -- les series a deux niveaux (`IIT/ICT-Series`)
    sont alors couvertes. Pour un module `.py` : la meme chaine.
    """
    p = PurePosixPath(chemin)
    ancres: list[str] = []
    parent = str(p.parent)
    while True:
        ancres.append(parent)
        if parent in (".", "", SERIES_ROOT):
            break
        suivant = str(PurePosixPath(parent).parent)
        if suivant == parent:
            break
        parent = suivant
    return ancres


def _fichiers_suivis(racine: Path) -> list[str]:
    """Les fichiers SUIVIS du depot, en chemins POSIX relatifs a la racine.

    `git ls-files` est la source : un fichier local non suivi n'est pas de
    la matiere du depot, et la mesure ne doit pas dependre de l'etat local
    de la machine. Repli sur l'arbre du disque si git n'est pas disponible.
    """
    try:
        out = subprocess.run(
            ["git", "-C", str(racine), "ls-files", "-z"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=300,
        )
        if out.returncode == 0:
            return [f for f in out.stdout.split("\0") if f]
    except (OSError, subprocess.SubprocessError):
        pass
    fichiers: list[str] = []
    for dirpath, dirnames, filenames in os.walk(racine):
        dirnames[:] = [d for d in dirnames if d not in (".git", "__pycache__")]
        for nom in filenames:
            try:
                rel = Path(dirpath, nom).relative_to(racine)
            except ValueError:
                continue
            fichiers.append(rel.as_posix())
    return sorted(fichiers)


def _sources_du_carnet(chemin_absolu: Path) -> list[str] | None:
    """Les sources des cellules CODE d'un carnet, ou None s'il est illisible.

    Un carnet illisible est RENDE, pas lu comme un carnet vide : il compte
    comme une racine sans import, et il est compte dans le rapport.
    """
    try:
        donnees = json.loads(
            chemin_absolu.read_text(encoding="utf-8", errors="replace")
        )
    except (OSError, ValueError):
        return None
    sources: list[str] = []
    for cellule in donnees.get("cells", []):
        if not isinstance(cellule, dict) or cellule.get("cell_type") != "code":
            continue
        src = cellule.get("source", "")
        if isinstance(src, list):
            src = "".join(src)
        if isinstance(src, str):
            sources.append(src)
    return sources


def _imports_de_sources(sources: list[str]) -> list[_Import]:
    """Les imports d'un bloc de sources.

    La forme exacte %matplotlib inline en tete est ignoree ; les syntaxes de
    notebook non reconnues restent ignorees cellule par cellule. On ne
    transforme pas le contenu d'une chaine ni d'une cellule shell.
    """
    imports: list[_Import] = []
    for src in sources:
        lignes = src.splitlines(keepends=True)
        for i, ligne in enumerate(lignes):
            texte = ligne.strip()
            if not texte or texte.startswith("#"):
                continue
            if texte == "%matplotlib inline":
                lignes[i] = "\n"
            break
        src = "".join(lignes)
        try:
            with warnings.catch_warnings():
                # Les cellules de carnet contiennent des motifs (regex,
                # chemins Windows) que le compilateur signale comme
                # sequences d'echappement invalides : ce n'est pas un
                # defaut du carnet, et le bruit masquerait la mesure.
                warnings.simplefilter("ignore")
                arbre = ast.parse(src)
        except (SyntaxError, ValueError):
            continue
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    imports.append(_Import(0, alias.name, []))
            elif isinstance(noeud, ast.ImportFrom):
                imports.append(
                    _Import(noeud.level or 0, noeud.module,
                            [a.name for a in noeud.names])
                )
    return imports


#: Les appels qui EXECUTENT ou CHARGENT du code (regle 4). Un litteral
#: `.py` n'est une exposition que dans une cellule qui en porte un : sans ce
#: garde, le message d'erreur d'un carnet (`"voir data/generateur.py"`)
#: compterait comme une exposition -- une citation n'est pas un chargement.
#:
#: `open` n'y est PAS : ouvrir un fichier ne dit pas qu'on en execute le
#: contenu, et la mesure le prendrait pour un chargement des qu'une cellule
#: ecrit un rapport qui cite des noms de fichiers -- faux positif mesure
#: sur `Sector-Momentum` (`"file": "DualMomentumAlphaModel.py"`) et sur
#: `Research-Executor` (`os.path.exists("main.py")` : un marqueur de
#: dossier, pas une exposition).
_CHARGEURS_DIRECTS = frozenset({
    "run_path", "run_module", "spec_from_file_location", "exec_module",
    "exec", "SourceFileLoader",
})

#: Les appels de `subprocess` -- comptes seulement sur leur receveur
#: (`subprocess.run`, `subprocess.Popen`) ou dans une cellule qui importe
#: `subprocess` pour un nom nu (`from subprocess import run`).
_CHARGEURS_SUBPROCESS = frozenset({
    "run", "call", "check_call", "check_output", "Popen",
})

#: Les magics qui executent un fichier. Une cellule `%run x.py` ne parse pas
#: en Python : elle est lue en TEXTE, et c'est le seul endroit ou l'organe
#: lit autre chose que des imports.
_MAGIC_FICHIER = re.compile(r"^[ \t]*[%!](?:run|python)[ \t]+(\S+\.py)\b", re.MULTILINE)

#: Les idiomes, hors Python, qui COMPOSENT un chemin de fichier ou LANCENT un
#: processus : ils jouent le role de `_CHARGEURS_DIRECTS` dans une cellule
#: C#/.NET, JavaScript/Node ou Java. Un nom `.py` porte par une telle cellule
#: est execute par le carnet, pas cite en prose (#29128, mesure sur
#: `MGS-07-TSP` cellule 29 : `Path.Combine(dir, "mgs_tsp_gateway_driver.py")`
#: puis `new ProcessStartInfo` / `Process.Start`).
#:
#: `File.Exists` et `FileNotFoundException` n'y sont PAS : ce sont des gardes
#: ou des messages. Une cellule qui ne fait que tester l'existence ou citer le
#: nom dans une exception n'expose rien -- meme doctrine que `open` ci-dessus.
_IDIOMES_CHARGEMENT_HORS_PYTHON = re.compile(
    r"\b(?:ProcessStartInfo|Process\.Start|Path\.Combine|Path\.GetFullPath"
    r"|PythonEngine|Python\.CreateScope|Runtime\.getRuntime\s*\(\s*\)\.exec"
    r"|child_process|spawnSync|execFileSync"
    r"|subprocess\.run|subprocess\.Popen)\b"
)

#: Le litteral `.py` d'une cellule qui ne parse pas : lu en TEXTE, entre
#: guillemets simples ou doubles. `_litteraux_py` fait le meme travail sur
#: l'AST, pour les cellules qui parsent.
_LITTERAL_PY_TEXTE = re.compile(r"""["']([^"'\n]{1,300}?\.py)["']""")


def _chargeurs_de_cellule(arbre: ast.AST, src: str,
                          enveloppes: frozenset[str] = frozenset()) -> bool:
    """La cellule porte-t-elle un appel de chargement/execution (regle 4) ?

    `enveloppes` porte les helpers locaux du module qui chargent eux-memes
    du code (`run_cmd(...)`) : un appel a l'un d'eux compte, un saut.
    """
    subprocess_importe = "subprocess" in src
    for noeud in ast.walk(arbre):
        if not isinstance(noeud, ast.Call):
            continue
        fonction = noeud.func
        nom = (fonction.attr if isinstance(fonction, ast.Attribute)
               else getattr(fonction, "id", ""))
        if nom in _CHARGEURS_DIRECTS:
            return True
        if isinstance(fonction, ast.Name) and fonction.id in enveloppes:
            return True
        if nom in _CHARGEURS_SUBPROCESS:
            if isinstance(fonction, ast.Attribute):
                if "subprocess" in ast.unparse(fonction):
                    return True
            elif subprocess_importe:
                return True
    return False


def _litteraux_py(arbre: ast.AST) -> list[str]:
    """Les litteraux de la cellule qui nomment un fichier `.py`."""
    trouves: list[str] = []
    for noeud in ast.walk(arbre):
        if not isinstance(noeud, ast.Constant):
            continue
        valeur = noeud.value
        if (isinstance(valeur, str) and valeur.endswith(".py")
                and "\n" not in valeur and len(valeur) < 400):
            trouves.append(valeur)
    return trouves


def _module_du_litteral(litteral: str, ancres: list[str],
                        index: _Index) -> str | None:
    """Le module de serie qu'un chemin litteral designe, ou None.

    Meme ordre que `_cibles` : les ancres exactes, puis le nom de fichier --
    et le repli par nom n'aboutit que si ce nom est UNIQUE dans l'arbre.
    """
    chemin = litteral.replace("\\", "/").strip()
    while chemin.startswith("./"):
        chemin = chemin[2:]
    for ancre in ancres:
        candidat = f"{ancre}/{chemin}"
        if candidat in index.modules:
            return candidat
    if chemin.startswith(f"{SERIES_ROOT}/") and chemin in index.modules:
        return chemin
    nom = chemin.rsplit("/", 1)[-1]
    candidats = [f for f in index.par_suffix.get(nom[:-3], [])
                 if f.endswith("/" + nom)]
    if len(candidats) == 1:
        return candidats[0]
    return None


def _chargements_de_sources(sources: list[str], ancres: list[str],
                            index: _Index) -> list[str]:
    """Les modules qu'un carnet CHARGE ou EXECUTE par un chemin litteral.

    La regle 4 : un module charge par `importlib`, par `subprocess` ou par
    `%run` est vu par le lecteur du carnet, meme si aucun `import` ne le
    nomme. Le garde est volontaire : litteral `.py` ET idiome de chargement
    dans la MEME cellule -- une cellule qui cite un chemin dans un message
    d'erreur n'expose rien.
    """
    trouves: list[str] = []
    for src in sources:
        litteraux: list[str] = []
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                arbre = ast.parse(src)
        except (SyntaxError, ValueError):
            # Une cellule a magic ne parse pas : `%run` est lu en texte.
            litteraux = [m.group(1) for m in _MAGIC_FICHIER.finditer(src)]
            # Une cellule NON-Python (C#, JavaScript, Java) ne parse pas non
            # plus. Le nom `.py` qu'elle porte est une exposition si la MEME
            # cellule compose un chemin ou lance un processus : sans cet
            # idiome, le nom reste une citation (message d'erreur, garde
            # `File.Exists`) et n'expose rien (#29128).
            if _IDIOMES_CHARGEMENT_HORS_PYTHON.search(src):
                litteraux += [m.group(1) for m in _LITTERAL_PY_TEXTE.finditer(src)]
        else:
            if _chargeurs_de_cellule(arbre, src):
                litteraux = _litteraux_py(arbre)
        for litteral in litteraux:
            module = _module_du_litteral(litteral, ancres, index)
            if module is not None and module not in trouves:
                trouves.append(module)
    return trouves


def _enveloppes_de_chargeur(arbre: ast.Module, src: str) -> frozenset[str]:
    """Les fonctions du module qui, elles-memes, chargent ou executent du code.

    Un module passa souvent par un helper local (`run_cmd(...)` autour de
    `subprocess.run`) : sans cette resolution, le chemin litteral passe a
    l'appelant echapperait a la regle 4 -- mesure sur
    `Probas/DecisionTheory/voi/pymc_voi.py`, lance par `run_cmd` et non par
    `subprocess` direct. Un seul saut, jamais davantage : une chaine de
    wrappers reste invisible, et c'est dit dans la doc du triage.
    """
    noms: set[str] = set()
    for noeud in arbre.body:
        if not isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        unite = ast.Module(body=[noeud], type_ignores=[])
        if _chargeurs_de_cellule(unite, src):
            noms.add(noeud.name)
    return frozenset(noms)


def _unites_de_module(arbre: ast.Module) -> list[ast.Module]:
    """Decoupe un module en unites : chaque fonction, chaque classe, et les
    blocs de code de module qui les separent.

    La regle 4 se garde par UNITE dans un fichier `.py`, pas par fichier :
    un module qui appelle `subprocess.run` a la ligne 40 ne fait pas de tout
    nom de fichier `.py` cite a la ligne 900 une exposition. Dans un carnet
    l'unite est deja la cellule.
    """
    unites: list[ast.Module] = []
    courant: list[ast.stmt] = []
    for noeud in arbre.body:
        est_def = isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef,
                                     ast.ClassDef))
        if est_def:
            if courant:
                unites.append(ast.Module(body=courant, type_ignores=[]))
                courant = []
            unites.append(ast.Module(body=[noeud], type_ignores=[]))
        else:
            courant.append(noeud)
    if courant:
        unites.append(ast.Module(body=courant, type_ignores=[]))
    return unites


def _chargements_d_un_fichier(source: str, ancres: list[str],
                             index: _Index) -> list[str]:
    """Les modules qu'un fichier `.py` charge par un chemin litteral (regle 4).

    Meme exigence que `_chargements_de_sources`, mais unit par unit : le
    litteral et l'idiome de chargement doivent vivre dans la meme fonction.
    """
    trouves: list[str] = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            arbre = ast.parse(source)
    except (SyntaxError, ValueError):
        return trouves
    enveloppes = _enveloppes_de_chargeur(arbre, source)
    for unite in _unites_de_module(arbre):
        if not _chargeurs_de_cellule(unite, source, enveloppes):
            continue
        for litteral in _litteraux_py(unite):
            module = _module_du_litteral(litteral, ancres, index)
            if module is not None and module not in trouves:
                trouves.append(module)
    return trouves


def _cibles(nom: str, ancres: list[str], index: "_Index") -> list[tuple[str, str]]:
    """Les fichiers vises par un import de module, avec leur PAQUET.

    Deux voies, dans l'ordre :

    1. **Les ancres exactes.** Le repertoire du carnet (ou du module), puis
       ses ancres jusqu'a la racine des notebooks. Une serie a deux niveaux
       (`IIT/ICT-Series`) est ainsi couverte.

    2. **Le repli par NOM dans l'arbre.** Les carnets ajoutent des racines
       CALCULEES a `sys.path` (`str(_shared_dir)`, `_find_gametheory_dir()`)
       : elles sont indécidables statiquement, et une serie entiere
       deviendrait « invisible » par accident -- un faux positif massif.
       Le repli resout donc l'import par son NOM, dans tout l'arbre des
       notebooks : un module `helpers.genai_helpers` est trouve ou qu'il
       soit. C'est un repli CONSERVATEUR : quand plusieurs fichiers
       portent le nom, ils sont TOUS consides visibles. L'instrument
       sous-signale plutot que de crier au loup -- la limite est ecrite
       dans la spec.

    Chaque cible est un couple (fichier, repertoire du paquet).
    """
    if not nom:
        return []
    chemin = nom.replace(".", "/")
    resultats: list[tuple[str, str]] = []
    for ancre in ancres:
        for candidat, paquet in (
            (f"{ancre}/{chemin}.py", ancre),
            (f"{ancre}/{chemin}/__init__.py", f"{ancre}/{chemin}"),
        ):
            if candidat in index.modules:
                resultats.append((candidat, paquet))
        if resultats:
            return resultats
    for candidat in index.par_suffix.get(chemin, []):
        parent = str(PurePosixPath(candidat).parent)
        paquet = parent if candidat.endswith("/__init__.py") else parent
        resultats.append((candidat, paquet))
    return resultats


def _sous_modules(paquet: str, noms: list[str], index: "_Index") -> list[str]:
    """Les sous-modules demandes par `from paquet import nom`.

    `from ict import spectral` importe le SOUS-MODULE `ict/spectral.py`,
    meme si `ict/__init__.py` ne l'importe pas : c'est la mecanique
    d'import de Python. Un instrument qui s'arrete au paquet declare
    invisible tout un paquet dont les sous-modules ne sont jamais
    importes explicitement.
    """
    trouves: list[str] = []
    for nom in noms:
        for candidat in (f"{paquet}/{nom}.py", f"{paquet}/{nom}/__init__.py"):
            if candidat in index.modules:
                trouves.append(candidat)
                break
        else:
            for candidat in index.par_suffix.get(nom, []):
                trouves.append(candidat)
    return trouves


def _fichiers_atteints(imp: _Import, ancres: list[str], index: "_Index",
                       paquet: str | None) -> list[str]:
    """Les fichiers qu'un import met dans le graphe."""
    atteints: list[str] = []
    if imp.module:
        for fichier, paquet_cible in _cibles(imp.module, ancres, index):
            atteints.append(fichier)
            if fichier.endswith("/__init__.py"):
                for sous in _sous_modules(paquet_cible, imp.noms, index):
                    atteints.append(sous)
    elif paquet is not None:
        # `from . import x` : le paquet de l'importeur, et `x` peut en
        # etre un sous-module.
        for candidat in (f"{paquet}/__init__.py", f"{paquet}.py"):
            if candidat in index.modules:
                atteints.append(candidat)
                break
        for sous in _sous_modules(paquet, imp.noms, index):
            atteints.append(sous)
    return atteints


def _paquet_de(fichier: str) -> str:
    """Le repertoire PAQUET d'un module : son parent."""
    return str(PurePosixPath(fichier).parent)


def _est_test(chemin: str) -> bool:
    """Un fichier de test ? (convention de nom, lue comme telle)."""
    nom = PurePosixPath(chemin).name
    if nom == "conftest.py" or nom.startswith("test_") or nom.endswith("_test.py"):
        return True
    return "tests" in PurePosixPath(chemin).parts


def _imports_fichier(racine: Path, chemin: str) -> list[_Import]:
    try:
        src = (racine / chemin).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return []
    return _imports_de_sources([src])


class _Index:
    """L'index de visibilite : qui voit quoi."""

    def __init__(self, racine: Path, serie: str | None = None) -> None:
        self.racine = racine
        self.serie = serie
        self.fichiers = _fichiers_suivis(racine)
        prefixe = f"{SERIES_ROOT}/{serie}/" if serie else f"{SERIES_ROOT}/"
        self.modules: set[str] = {
            f for f in self.fichiers
            if f.startswith(prefixe) and f.endswith(".py") and not _exclu(f)
        }
        self.carnets = [
            f for f in self.fichiers
            if f.startswith(prefixe) and f.endswith(".ipynb")
        ]
        self.tests = [
            f for f in self.fichiers if f.endswith(".py") and _est_test(f)
        ]
        self.outillage = [
            f for f in self.fichiers
            if f.startswith(f"{OUTILLAGE_ROOT}/") and f.endswith(".py")
        ]
        # Index par SUFFIXE de chemin : le repli de resolution (regle 2).
        # Pour chaque module, tous les suffixes obtenus en retirant des
        # repertoires de tete : `GenAI/shared/helpers/x.py` est indexe sous
        # `GenAI/shared/helpers/x`, `shared/helpers/x`, `helpers/x` et `x`.
        self.par_suffix: dict[str, list[str]] = {}
        for f in sorted(self.modules):
            sans_ext = f[:-3] if f.endswith(".py") else f
            if sans_ext.endswith("/__init__"):
                sans_ext = sans_ext[: -len("/__init__")]
            morceaux = sans_ext.split("/")
            for i in range(len(morceaux)):
                suffixe = "/".join(morceaux[i:])
                self.par_suffix.setdefault(suffixe, []).append(f)


def analyser(racine: Path, series: str | None = None) -> dict:
    """La mesure : reachabilite depuis les carnets, classes, rapport."""
    index = _Index(racine, series)

    # --- 1. Les RACINES : les carnets et leurs imports -------------------
    racines: set[str] = set()
    carnets_lis = 0
    carnets_illisibles: list[str] = []
    for carnet in index.carnets:
        sources = _sources_du_carnet(racine / carnet)
        if sources is None:
            carnets_illisibles.append(carnet)
            continue
        carnets_lis += 1
        ancres = _racines_import(carnet)
        for imp in _imports_de_sources(sources):
            for cible in _fichiers_atteints(imp, ancres, index, None):
                racines.add(cible)
        # Regle 4 : les chargements par chemin litteral (`importlib`,
        # `subprocess`, `%run`) -- ce qu'aucun `import` ne dit. La regle
        # s'applique aux carnets, comme les imports : les modules atteints
        # entrent dans le meme BFS, et leurs propres imports suivent.
        racines.update(_chargements_de_sources(sources, ancres, index))

    # --- 2. La TRANSITIVITE : les modules atteignables -------------------
    atteignables: set[str] = set(racines)
    file_d_attente = deque(sorted(racines))
    while file_d_attente:
        courant = file_d_attente.popleft()
        ancres = _racines_import(courant)
        paquet = _paquet_de(courant)
        for imp in _imports_fichier(racine, courant):
            for cible in _fichiers_atteints(imp, ancres, index, paquet):
                if cible not in atteignables:
                    atteignables.add(cible)
                    file_d_attente.append(cible)
        # Regle 4, voie transitive : un module atteint qui EN EXECUTE un
        # autre par chemin litteral (`run_comparison.py` lance
        # `pymc_voi.py`) transmet sa visibilite, comme un import.
        try:
            source = (racine / courant).read_text(
                encoding="utf-8", errors="replace")
        except OSError:
            source = ""
        if source:
            for cible in _chargements_d_un_fichier(source, ancres, index):
                if cible not in atteignables:
                    atteignables.add(cible)
                    file_d_attente.append(cible)

    # --- 3. Le CODE DE FOND : atteint par un test seulement -------------
    fond: set[str] = set()
    for test in index.tests:
        ancres = _racines_import(test)
        paquet = _paquet_de(test)
        for imp in _imports_fichier(racine, test):
            for cible in _fichiers_atteints(imp, ancres, index, paquet):
                if cible not in atteignables:
                    fond.add(cible)

    # --- 4. Le CODE DE SUPPORT : atteint par l'outillage du depot --------
    support: set[str] = set()
    for outil in index.outillage:
        ancres = _racines_import(outil)
        paquet = _paquet_de(outil)
        for imp in _imports_fichier(racine, outil):
            support.update(_fichiers_atteints(imp, ancres, index, paquet))

    # Un module sous un repertoire `data/` est du SUPPORT par definition :
    # un repertoire de donnees porte des fixtures et leurs GENERATEURS
    # (#29128). Il RESTE dans l'univers -- un `%run data/generateur.py` doit
    # le resoudre et le compte comme expose -- mais s'il n'est atteint par
    # personne, il ne s'alerte pas : c'est du code de donnees, pas de la
    # matiere de serie. Mesure du 2026-12-05 : les deux seuls `.py` suivis
    # sous un `data/` sont des generateurs.
    support.update(m for m in index.modules if "/data/" in f"/{m}/")

    # --- 5. LE RAPPORT ---------------------------------------------------
    orphelins = sorted(index.modules - atteignables - support)
    orphelins_fond = sorted(set(orphelins) & fond)
    orphelins_nus = sorted(set(orphelins) - fond)
    return {
        "racine": str(racine),
        "serie": series,
        "carnets_lus": carnets_lis,
        "carnets_illisibles": carnets_illisibles,
        "modules_univers": len(index.modules),
        "modules_exposes": len(atteignables),
        "modules_support_exclus": len(support & index.modules),
        "orphelins_fond": orphelins_fond,
        "orphelins_non_couverts": orphelins_nus,
        "orphelins_total": len(orphelins_fond) + len(orphelins_nus),
        "exposes": sorted(atteignables),
    }


def _texte(rapport: dict, top: int) -> str:
    lignes = [
        "check_python_orphans -- modules Python qu'aucun carnet ne rend visible",
        "",
        f"carnets lus           : {rapport['carnets_lus']}"
        + (f"  ({len(rapport['carnets_illisibles'])} illisibles)"
           if rapport["carnets_illisibles"] else ""),
        f"modules de l'univers  : {rapport['modules_univers']}",
        f"modules exposes      : {rapport['modules_exposes']}",
        f"modules de support    : {rapport['modules_support_exclus']} (exclus)",
        f"ORPHELINS              : {rapport['orphelins_total']}",
        "",
    ]
    for titre, liste in (
        ("code de fond (atteint par un test, vu par personne)",
         rapport["orphelins_fond"]),
        ("code non couvert (ni vu, ni verifie)",
         rapport["orphelins_non_couverts"]),
    ):
        lignes.append(f"{titre} : {len(liste)}")
        for chemin in liste[:top]:
            lignes.append(f"  - {chemin}")
        if len(liste) > top:
            lignes.append(f"  ... et {len(liste) - top} autres")
        lignes.append("")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Modules Python d'une serie qu'aucun carnet ne rend visible",
    )
    ap.add_argument("--root", default=".", help="racine du depot")
    ap.add_argument("--json", action="store_true", help="rapport JSON")
    ap.add_argument("--series", default=None,
                    help="restreindre a une serie (ex. GameTheory)")
    ap.add_argument("--top", type=int, default=30,
                    help="nombre de modules listes dans le rapport texte")
    ap.add_argument("--strict", action="store_true",
                    help="le rapport devient une garde bloquante (exit 1)")
    args = ap.parse_args(argv)

    racine = Path(args.root).resolve()
    rapport = analyser(racine, args.series)

    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2))
    else:
        print(_texte(rapport, args.top))

    if args.strict and rapport["orphelins_total"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
