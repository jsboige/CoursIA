"""La couche de DECISION de l'analyse des orphelins Python (#26364, T7).

`scripts/notebook_tools/check_python_orphans.py` (#29031) mesure une classe :
un module `.py` d'une serie qu'aucun carnet ne rend visible. Son corps
melangeait deux choses qu'il ne faut pas melanger :

* la LECTURE du depot -- la liste des fichiers SUIVIS (`git ls-files`), les
  sources des cellules de carnet, le texte des modules, des tests et de
  l'outillage ;
* la DECISION -- ce qu'un carnet rend visible, ce qui est du code de
  support, ce qui est orphelin, et de quelle classe.

Ce module porte la DECISION, et rien d'autre. Il ne parle a PERSONNE : ni
reseau, ni disque, ni horloge, ni git, ni journal. Il recoit des sources
DEJA LUES et rend un verdict d'orphelin.

LE CONTRAT D'APPEL
-------------------
L'organe fait trois choses, dans cet ordre :

1. il LIT le depot et en tire la liste des fichiers SUIVIS ;
2. il LIT les sources que ce module DEMANDE (`Index.sources_requises()`) et
   les carnets (`python_orphans_imports._sources_du_carnet`) ;
3. il rend le rapport : a la sortie, au journal, au code de sortie.

Ce module ne lit rien : il rend un rapport. Un verdict qui dependrait de
l'etat de la machine -- un fichier modifie, un carnet illisible -- ne
serait ni rejouable, ni testable sur une fixture enregistree.

LES REGLES DE RESOLUTION (mesurees sur l'arbre, 28/11)
------------------------------------------------------
1. **Les ancres.** Un carnet s'exécute avec son repertoire comme racine
   d'import, et la serie comme racine supplementaire. La chaine des ancres
   d'un carnet va donc de son repertoire jusqu'a la racine des notebooks,
   TOUTES SERIES confondues : `IIT/ICT-Series/` est une serie a DEUX
   niveaux, et une ancre arretee a `IIT/` ne resoudrait jamais le paquet
   `ict`. Les repertoires que le carnet ajoute lui-meme a `sys.path`
   (`sys.path.insert(0, str(ICT_ROOT))` -- une VARIABLE, pas un litteral)
   sont couverts par cette chaine, sans parsing du `sys.path`.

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
   (`_CHARGEURS_DIRECTS`) ou un magic `%run`/`!python`. Un litteral cite
   dans un message d'erreur (`"voir data/generateur.py"`) n'expose rien :
   une citation n'est pas un chargement. Le litteral se resout par les
   ancres, puis par nom de fichier -- et seulement si ce nom est UNIQUE
   dans l'arbre (meme prudence que le repli de la regle 2).

   Une cellule **non-Python** (C#, JavaScript, Java) porte le nom sans
   parser en Python : le litteral y est lu en TEXTE, et compte quand la
   MEME cellule compose un chemin ou lance un processus (`Path.Combine`,
   `ProcessStartInfo`/`Process.Start`, `child_process`, `Runtime.exec`,
   ...). Un garde (`File.Exists`) ou un message (`FileNotFoundException`)
   ne suffit pas -- meme distinction chargement/citation que ci-dessus.

5. **Les points d'entree applicatifs declares** (triage #29128, tranche
   cross-series). Un projet applicatif n'a pas de carnet : le lecteur le
   LANCE (`python main.py`). Ses points d'entree sont des racines, comme
   un carnet, a condition d'etre DECLARES par chemin exact dans
   `ENTREES_APPLICATIVES`, chacun avec son motif. Rien n'est devine d'un
   nom (`main.py` n'est pas une entree parce qu'il s'appelle ainsi). Une
   entree declaree qui disparait de l'arbre ne masque rien : ses modules
   redeviennent orphelins.

6. **Les generateurs d'artefacts declares** (triage #29128, tranche GenAI).
   Un carnet qui REJOUE une campagne commitee lit un cache ou une trace, et
   n'importe jamais le script qui l'a produit. Ce generateur est du support
   s'il est DECLARE dans `SUPPORTS_DECLARES` avec sa sortie ET si un carnet
   du meme repertoire nomme cette sortie dans une cellule de code. La
   seconde condition est verifiee a chaque mesure : une sortie que plus
   aucun carnet ne lit ne masque plus son generateur.

PERIMETRE ET EXCLUSIONS
-----------------------
Univers : les fichiers SUIVIS (`git ls-files`) `*.py` sous
`MyIA.AI.Notebooks/`. Les exclusions sont EXPLICITES (des motifs de chemin,
pas une heuristique de nom) :

- `**/scripts/**` -- l'outillage de la serie ;
- `**/_archive/**`, `**/_output/**`, `**/__pycache__/**` -- hors etat ;
- `**/tests/**`, `**/test_*.py`, `**/*_test.py`, `**/conftest.py` -- les
  tests ne sont pas de la matiere de serie ;
- `**/fixtures/**` -- donnees de test, pas du code expose ;
- tout module atteint par un fichier de `scripts/**` : c'est du CODE DE
  SUPPORT par definition (il existe pour l'outillage, pas pour le
  lecteur) ;
- un module sous un repertoire `**/data/**` : version de donnees et
  GENERATEURS de fixtures. Il reste resoluble (`%run data/generateur.py`
  l'expose), mais s'il n'est atteint par personne il ne s'alerte pas --
  c'est du support, pas de la matiere de serie (mesure du 2026-12-05 : les
  deux `.py` suivis sous un `data/` sont des generateurs, #29128).

Aucun nom de fichier n'est lu pour DEVINER une classe : `utils.py`,
`helpers.py` ou `core.py` sont traites exactement comme les autres.

CE QUE LE MODULE REND
---------------------
Un rapport : les compteurs (carnets lus, modules de l'univers, modules
exposes, modules de support), les DEUX listes d'orphelins (le code de fond,
atteint par un test mais vu par personne ; le code non couvert, ni vu ni
verifie), la liste des exposes, celle des entrees applicatives declarees
presentes dans l'arbre et celle des generateurs declares honores. L'organe
en fait le rapport texte, le rapport JSON et le code de sortie.
"""

from __future__ import annotations

import ast
import re
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import PurePosixPath
from typing import Any

if __package__:
    from .dependances.python_orphans_imports import _Import, _arbre_python, _imports_de_sources
else:
    from dependances.python_orphans_imports import _Import, _arbre_python, _imports_de_sources

#: Racine des series mesurees.
SERIES_ROOT = "MyIA.AI.Notebooks"

#: Repertoire dont les fichiers sont de l'OUTILLAGE : un module qu'ils
#: atteignent est du code de support, exclu de l'alerte.
OUTILLAGE_ROOT = "scripts"

#: Regle 5 : les points d'entree d'un projet APPLICATIF, par chemin exact,
#: chacun avec la preuve qu'un lecteur le lance. Mesure du 2026-12-16 :
#: les 5 orphelins de `cross-series` sont les modules de `matching-cv`.
ENTREES_APPLICATIVES: dict[str, str] = {
    "MyIA.AI.Notebooks/cross-series/matching-cv/main.py":
        "application Flask : lancee par scripts/run_app.sh et .ps1, et par "
        "la fixture e2e tests/conftest.py ; presentee par cross-series/README.md",
    "MyIA.AI.Notebooks/cross-series/matching-cv/scripts/fairness_report.py":
        "rapport d'equite execute par le lecteur : `python "
        "scripts/fairness_report.py` (README du projet, docs/FAIRNESS.md)",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/run_prover_bg.py":
        "lanceur autonome documente dans agent_tests/prover/RUNBOOK.md "
        "(section Quick Start) ; imports du moteur suivis statiquement",
    "MyIA.AI.Notebooks/GenAI/Audio/04-Applications/v4/run_pipeline.py":
        "ligne de commande des huit phases que le carnet 04-13 presente : "
        "`python -m v4.run_pipeline --phase all` (README de 04-Applications)",
    "MyIA.AI.Notebooks/GenAI/shared/helpers/colab_preflight.py":
        "prevol autonome des parcours Colab, lance par le lecteur : "
        "`python colab_preflight.py all` (README shared/helpers et docstring)",
}

#: Regle 6 : les GENERATEURS d'artefacts commites qu'un carnet REJOUE (#29128).
#: Aucun carnet ne les importe, par construction : le carnet lit leur sortie
#: pour que sa re-execution ne demande ni cle ni reseau. Chaque entree nomme
#: l'artefact produit et n'est honoree que si un carnet du MEME repertoire
#: nomme cet artefact dans une cellule de code ; une sortie que plus aucun
#: carnet ne lit redevient un signalement.
_OVERSIGHT = "MyIA.AI.Notebooks/GenAI/Security/Oversight"
SUPPORTS_DECLARES: dict[str, str] = {
    f"{_OVERSIGHT}/oversight_llm_cachegen.py": "oversight-nim-llm-cache.json",
    f"{_OVERSIGHT}/oversight_backdoor_cachegen.py": "oversight-backdoor.trace.json",
    f"{_OVERSIGHT}/oversight_backdoor_h4_cachegen.py":
        "oversight-backdoor-h4.trace.json",
    f"{_OVERSIGHT}/oversight_backdoor_apps_cachegen.py":
        "oversight-backdoor-apps.trace.json",
}

#: Regle 7 : les INSTRUMENTS DECLARES par une serie (#29128).
#: Un instrument de protocole pre-enregistre n'est, par construction, jamais
#: importe par un carnet : ses resultats sont publies hors carnet (ticket,
#: document de la serie). Le signaler comme orphelin est alors un faux
#: positif. La serie le declare -- avec sa raison, et avec l'ancrage (le
#: fichier du depot qui la fonde) ; si l'ancrage disparait, la declaration
#: est annulee et le module redevient un signalement.
DECLARATIONS_NOM = "ORPHELINS-DECLARES.yaml"


@dataclass(frozen=True)
class Carnet:
    """Un carnet lu par l'organe, transmis tel quel au module de decision.

    `sources` porte les sources des cellules de code et leur autorisation
    Python ; `None` signifie que le carnet n'a pas pu etre lu (illisible).
    Le module ne lit rien : il recoit ce que l'organe a lu.
    """

    chemin: str
    sources: Sequence[tuple[str, bool]] | None = None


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


def _est_test(chemin: str) -> bool:
    """Un fichier de test ? (convention de nom, lue comme telle)."""
    nom = PurePosixPath(chemin).name
    if nom == "conftest.py" or nom.startswith("test_") or nom.endswith("_test.py"):
        return True
    return "tests" in PurePosixPath(chemin).parts


def _paquet_de(fichier: str) -> str:
    """Le repertoire PAQUET d'un module : son parent."""
    return str(PurePosixPath(fichier).parent)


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
#: en Python : elle est lue en TEXTE, et c'est le seul endroit ou le module
#: lit autre chose que des imports.
_MAGIC_FICHIER = re.compile(r"^[ \t]*[%!](?:run|python)[ \t]+(\S+\.py)\b", re.MULTILINE)

#: Les idiomes, hors Python, qui COMPOSENT un chemin de fichier ou LANCENT un
#: processus : ils jouent le role de `_CHARGEURS_DIRECTS` dans une cellule
#: C#/.NET, JavaScript/Node ou Java. Un nom `.py` porte par une telle cellule
#: est execute par le carnet, pas cite en prose (#29128, mesure sur
#: `MGS-07-TSP-CSharp` cellule 29 : `Path.Combine(dir, "mgs_tsp_gateway_driver.py")`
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
                        index: "Index") -> str | None:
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
                            index: "Index") -> list[str]:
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
            arbre = _arbre_python(src)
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

    Un module passe souvent par un helper local (`run_cmd(...)` autour de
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
                             index: "Index") -> list[str]:
    """Les modules qu'un fichier `.py` charge par un chemin litteral (regle 4).

    Meme exigence que `_chargements_de_sources`, mais unit par unit : le
    litteral et l'idiome de chargement doivent vivre dans la meme fonction.
    """
    trouves: list[str] = []
    try:
        arbre = _arbre_python(source)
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


def _cibles(nom: str, ancres: list[str], index: "Index") -> list[tuple[str, str]]:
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


def _sous_modules(paquet: str, noms: list[str], index: "Index") -> list[str]:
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


def _fichiers_atteints(imp: _Import, ancres: list[str], index: "Index",
                       paquet: str | None) -> list[str]:
    """Les fichiers qu'un import met dans le graphe."""
    atteints: list[str] = []
    if imp.module:
        for fichier, paquet_cible in _cibles(imp.module, ancres, index):
            atteints.append(fichier)
            # Un import qualifie execute les initialiseurs de ses paquets
            # parents, contrairement a un chargement direct par chemin.
            parent = PurePosixPath(fichier).parent
            if fichier.endswith("/__init__.py"):
                parent = parent.parent
            for _ in range(len(imp.module.split(".")) - 1):
                initialiseur = f"{parent}/__init__.py"
                if initialiseur in index.modules:
                    atteints.append(initialiseur)
                parent = parent.parent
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


class Index:
    """L'index de visibilite : qui voit quoi.

    Construit sur la SEULE liste des fichiers du depot : aucune lecture,
    aucun appel systeme. C'est l'organe qui lit le depot ; ce module
    travaille sur ce qu'il a recu.
    """

    def __init__(self, fichiers: list[str], serie: str | None = None) -> None:
        self.serie = serie
        prefixe = f"{SERIES_ROOT}/{serie}/" if serie else f"{SERIES_ROOT}/"
        # Le graphe est global : un carnet ou un relais d'une autre série
        # peut exposer un module de la série demandée.
        self.modules: set[str] = {
            f for f in fichiers
            if f.startswith(f"{SERIES_ROOT}/") and f.endswith(".py") and not _exclu(f)
        }
        self.modules_mesures = {f for f in self.modules if f.startswith(prefixe)}
        self.carnets = [
            f for f in fichiers
            if f.startswith(f"{SERIES_ROOT}/") and f.endswith(".ipynb")
        ]
        self.tests = [
            f for f in fichiers if f.endswith(".py") and _est_test(f)
        ]
        self.outillage = [
            f for f in fichiers
            if f.startswith(f"{OUTILLAGE_ROOT}/") and f.endswith(".py")
        ]
        self.entrees = sorted(
            f for f in fichiers
            if f in ENTREES_APPLICATIVES
        )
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

    def sources_requises(self) -> list[str]:
        """Les fichiers `.py` dont le TEXTE l'analyse doit recevoir.

        L'organe lit ces fichiers et passe leurs sources au module : la
        lecture reste du ressort de l'organe, la decision du module.
        """
        return sorted(self.modules | set(self.tests) | set(self.outillage)
                      | set(self.entrees))


def _supports_declares(index: Index, sources: Mapping[str, str],
                       carnets: Sequence[Carnet]) -> set[str]:
    """Les generateurs declares (regle 6) dont la sortie est lue.

    Rend le generateur et ses imports directs : le lecteur de cles que les
    generateurs d'un dossier partagent est du support au meme titre qu'eux.
    """
    retenus: set[str] = set()
    for module, artefact in SUPPORTS_DECLARES.items():
        if module not in index.modules:
            continue
        dossier = PurePosixPath(module).parent
        if not any(
            PurePosixPath(carnet.chemin).parent == dossier
            and any(artefact in source for source, _ in carnet.sources or ())
            for carnet in carnets
        ):
            continue
        retenus.add(module)
        for imp in _imports_de_sources([sources.get(module, "")],
                                       cellule_python=False):
            retenus.update(_fichiers_atteints(
                imp, _racines_import(module), index, _paquet_de(module)))
    return retenus


def analyser(index: Index, sources: Mapping[str, str],
             carnets: Sequence[Carnet],
             declarations: Mapping[str, Mapping[str, str]] | None = None
             ) -> dict[str, Any]:
    """La mesure : reachabilite depuis les carnets, classes, rapport.

    `sources` porte le texte des fichiers `.py` que l'analyse doit lire ;
    `carnets` porte les carnets DEJA LUS (chemin et sources de cellules) ;
    `declarations` porte les instruments DECLARES par les series (regle 7),
    deja filtres par l'organe : un declaration dont l'ancrage a disparu
    n'arrive pas ici.
    """
    # --- 1. Les RACINES : les carnets et leurs imports -------------------
    racines: set[str] = set()
    carnets_lis = 0
    carnets_illisibles: list[str] = []
    for carnet in carnets:
        if carnet.sources is None:
            carnets_illisibles.append(carnet.chemin)
            continue
        carnets_lis += 1
        ancres = _racines_import(carnet.chemin)
        for source, cellule_python in carnet.sources:
            for imp in _imports_de_sources([source], cellule_python=cellule_python):
                racines.update(_fichiers_atteints(imp, ancres, index, None))
        # Regle 4 : les chargements par chemin litteral (`importlib`,
        # `subprocess`, `%run`) -- ce qu'aucun `import` ne dit. La regle
        # s'applique aux carnets, comme les imports : les modules atteints
        # entrent dans le meme BFS, et leurs propres imports suivent.
        racines.update(
            _chargements_de_sources([s for s, _ in carnet.sources], ancres, index))
    # Regle 5 : un point d'entree applicatif DECLARE est une racine. Il
    # n'entre dans les exposes que s'il est lui-meme de l'univers (un
    # `scripts/**` n'y est pas) ; ses imports, eux, sont toujours suivis.
    for entree in index.entrees:
        if entree in index.modules:
            racines.add(entree)
        ancres, source = _racines_import(entree), sources.get(entree, "")
        for imp in _imports_de_sources([source], cellule_python=False):
            racines.update(_fichiers_atteints(imp, ancres, index,
                                              _paquet_de(entree)))
        racines.update(_chargements_d_un_fichier(source, ancres, index))

    # --- 2. La TRANSITIVITE : les modules atteignables -------------------
    atteignables: set[str] = set(racines)
    file_d_attente = deque(sorted(racines))
    while file_d_attente:
        courant = file_d_attente.popleft()
        ancres = _racines_import(courant)
        paquet = _paquet_de(courant)
        source = sources.get(courant, "")
        for imp in _imports_de_sources([source], cellule_python=False):
            for cible in _fichiers_atteints(imp, ancres, index, paquet):
                if cible not in atteignables:
                    atteignables.add(cible)
                    file_d_attente.append(cible)
        # Regle 4, voie transitive : un module atteint qui EN EXECUTE un
        # autre par chemin litteral (`run_comparison.py` lance
        # `pymc_voi.py`) transmet sa visibilite, comme un import.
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
        for imp in _imports_de_sources([sources.get(test, "")],
                                       cellule_python=False):
            for cible in _fichiers_atteints(imp, ancres, index, paquet):
                if cible not in atteignables:
                    fond.add(cible)

    # --- 4. Le CODE DE SUPPORT : atteint par l'outillage du depot --------
    support: set[str] = set()
    for outil in index.outillage:
        ancres = _racines_import(outil)
        paquet = _paquet_de(outil)
        for imp in _imports_de_sources([sources.get(outil, "")],
                                       cellule_python=False):
            support.update(_fichiers_atteints(imp, ancres, index, paquet))

    # Un module sous un repertoire `data/` est du SUPPORT par definition :
    # un repertoire de donnees porte des fixtures et leurs GENERATEURS
    # (#29128). Il RESTE dans l'univers -- un `%run data/generateur.py` doit
    # le resoudre et le compte comme expose -- mais s'il n'est atteint par
    # personne, il ne s'alerte pas : c'est du code de donnees, pas de la
    # matiere de serie. Mesure du 2026-12-05 : les deux seuls `.py` suivis
    # sous un `data/` sont des generateurs.
    support.update(m for m in index.modules if "/data/" in f"/{m}/")
    declares = _supports_declares(index, sources, carnets)
    support.update(declares)

    # Regle 7 : les INSTRUMENTS DECLARES par une serie. Un instrument de
    # protocole n'est pas importe par un carnet -- sa declaration le retire
    # du signalement, et le rapport le nomme : la declaration est lisible,
    # jamais silencieuse.
    instruments = {m for m in (declarations or {}) if m in index.modules_mesures}
    support.update(instruments)

    # --- 5. LE RAPPORT ---------------------------------------------------
    exposes = atteignables & index.modules_mesures
    orphelins = sorted(index.modules_mesures - atteignables - support)
    orphelins_fond = sorted(set(orphelins) & fond)
    orphelins_nus = sorted(set(orphelins) - fond)
    return {
        "serie": index.serie,
        "carnets_lus": carnets_lis,
        "carnets_illisibles": carnets_illisibles,
        "modules_univers": len(index.modules_mesures),
        "modules_exposes": len(exposes),
        "modules_support_exclus": len(support & index.modules_mesures),
        "entrees_applicatives": [
            entree for entree in index.entrees
            if not index.serie or entree.startswith(f"{SERIES_ROOT}/{index.serie}/")
        ],
        "supports_declares": sorted(declares & index.modules_mesures),
        "instruments_declares": sorted(instruments),
        "declarations_perimees": sorted(
            set(declarations or {}) - index.modules_mesures),
        "orphelins_fond": orphelins_fond,
        "orphelins_non_couverts": orphelins_nus,
        "orphelins_total": len(orphelins_fond) + len(orphelins_nus),
        "exposes": sorted(exposes),
    }
