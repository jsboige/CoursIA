#!/usr/bin/env python3
"""Resout les CIBLES d'un `lake build` cible (organe d'attestation, #26699).

Pourquoi ce module existe
-------------------------
`scripts/lean/attest_local_build.py` lance `lake build` **sans cible** : il
construit donc TOUT le lac. Sur le lac `conway`, cela veut dire 8 802 cibles
(Mathlib comprise) et plusieurs heures -- trois essais du coordinateur le
15/11 ont tous expire (OOM a jobs=3, puis deux timeouts a jobs=1), alors que
la PR a attester (#25585) ne touche que **trois** fichiers `.lean` et six
lignes.

La cause n'est pas un reglage de parallélisme : c'est la **portee** du build.
Ce module resout, pour un diff donne, l'ensemble des modules Lean a
construire : les modules **touches**, leurs **jumeaux `_en`**, et leurs
**dependants** dans le lac. Le reste du lac n'est pas construit -- et ce qui
n'est pas construit est **nomme** dans l'attestation, jamais silent.

Ce qui est exclu, et pourquoi
-----------------------------
Un module **agregateur** (`Conway.lean`, `Conway/Life.lean`) n'importe que des
modules, sans porter la moindre commande : c'est un hub de re-export. Il est
dependant de tout ce qu'il importe, mais le construire ne prouverait rien de
plus que construire ses imports -- et cela ramenerait le build du lac
entier. Les agregateurs sont donc **ecartes** de l'ensemble des dependants,
et **listes** dans le rendu : la borne est visible, pas silencieuse.

Un fichier qui porte une **commande** (`attribute`, `notation`, `macro`,
`syntax`, `elab`, `deriving instance`, `#check`, `#eval`, `open ... in`) n'est
**pas** un agregateur (#26966) : ces commandes cassent des que l'import
qu'elles citent est renomme ou retire, donc un tel fichier doit etre
construit.

Et un fichier **non `.lean`** du lake touche (`lakefile.lean`,
`lakefile.toml`) force le **repli sur le lac entier** (#26966) : il change la
compilation de modules que le build cible ne construit pas. Un `.md` fait
exception : c'est un document, il ne change pas la compilation -- **sauf** si
un module du lake le lit par `include_str`, auquel cas son contenu est
embarque dans l'olean et le module lecteur est une **cible de build**
(#28983).

La resolution est **pure** (lecture de fichiers) et **testee** : elle ne
depend d'aucun `lake`, d'aucun reseau, d'aucun etat de la machine.

Usage
-----
    from attest_build_targets import resolve_targets
    verdict = resolve_targets(lake_root, changed_paths, lake_prefix="<lake>/")
    verdict["targets"]      # les modules a passer a `lake build`

Les selecteurs de bibliotheques sont lus par l'organe canonique
`lake_selectors` (meme semantique que `Lake.Glob`) : le parseur local qui
vivait ici ne connaissait ni `.andSubmodules`, ni le sucre `` `X.*`` / ``
`X.+``, ni les lakefiles TOML, ni les commentaires -- et perdait des modules
sur 21 lakes du manifeste (#26812).
"""

from __future__ import annotations

import os
import re
import sys
from pathlib import Path

# L'organe canonique de lecture des selecteurs de bibliotheques Lake est
# `lake_selectors` : c'est lui qui connait les formes `Glob` reelles
# (`one`, `submodules`, `andSubmodules`, le sucre `` `X.*`` / `` `X.+``),
# qui masque les commentaires et qui lit les lakefiles TOML.
#
# Le parseur local qui vivait ici ne connaissait que `one` et `submodules` :
# sur 36 lakes du manifeste, il en oubliait 21 -- dont `knot` (1 module
# enumere sur 49) et `gametheory` (7 sur 70). Parmi ces 21 lakes, 6
# tombaient a zero module : l'enumeration y perdait tous les modules, pas
# seulement une partie. Consequence mesuree : toute
# PR touchant ces lakes retombait sur le build du lac ENTIER, et le verdict
#annonçait « aucun module Lean touche » (#26812). Un doublon d'organe
# etait la cause ; la reparation est de reutiliser l'organe, pas d'en ecrire
# un deuxieme (#24666).
sys.path.insert(0, str(Path(__file__).resolve().parent))

from lake_selectors import LakefileError, lake_libs, lake_selectors  # noqa: E402

#: Un `import Foo.Bar` (en tete de fichier ou dans le corps).
IMPORT_RE = re.compile(
    r"^[ \t]*import[ \t]+([A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)",
    re.MULTILINE,
)

#: Lignes **compatibles** avec un agregateur : un hub de re-export. Tout le
#: reste est du contenu et doit etre construit (#26966).
#:
#: `import` importe ; `namespace` / `end` ouvrent et ferment un espace de
#: noms ; `open X` ouvre un espace de noms **sans** argument de commande.
#: `open X in` est une **commande** : elle agit sur la suite du fichier, donc
#: c'est du contenu.
AGGREGATOR_LINE_RE = re.compile(
    r"^(?:import[ \t]+\S.*"
    r"|namespace[ \t]+\S.*"
    r"|end\b.*"
    r"|open[ \t]+[A-Za-z_][A-Za-z0-9_'.]*[ \t]*)$"
)

#: Les NOMS de document d'un lake : un `README`, un `LICENSE`, un
#: `CHANGELOG`... Un fichier de ce nom ne change pas la compilation : c'est
#: une entree **prouvee documentaire**.
DOC_NOMS = ("readme", "notice", "licence", "license", "copying", "changelog",
            "contributing", "authors", "contributors", "code_of_conduct",
            "security", "governance", "citation")

#: Un nom de document, suivi au plus d'un suffixe : `README.md`,
#: `README.en.md`, `LICENSE-APACHE-2.0`...
DOC_RE = re.compile(
    r"^(?:" + "|".join(DOC_NOMS) + r")(?:[-_.].*)?$", re.IGNORECASE)

#: Extension Markdown : tout `.md` du lake est un document (§ ci-dessous).
MD_SUFFIX = ".md"

#: Une lecture a la compilation : `include_str "chemin"`. Le chemin est
#: **relatif au fichier qui le cite**, pas a la racine du lake.
INCLUDE_STR_RE = re.compile(r'include_str[ \t]+"([^"]+)"')

#: Lecteur particulier : le **lakefile**. Il n'est pas un module du lake (le
#: nommer a `lake build` echouerait), mais Lake l'elabore : un document qu'il
#: lit change la configuration du build, donc le lac entier.
LAKEFILE_LECTEUR = "<lakefile.lean>"


def est_documentaire(rel: str) -> bool:
    """Vrai si le fichier est un document : il ne change pas la compilation.

    Deux voies, **par leur nom** :

    - un nom de document connu (`README`, `LICENSE`, `CHANGELOG`...), suivi
      au plus d'un suffixe ;
    - **tout fichier `.md`** : un `.md` du lake ne participe pas a la
      compilation -- `STATUS.md`, `FORMAL_STATUS.md`, `LEAN_PREREQUISITES.md`
      ou `<Lac>.en.md` sont des documents (#28983). La liste fermee les
      rejetait, et un changement de prose forcait le build du lac entier.

    Une seule rature, qui n'est **pas** une affaire de nom : un fichier lu a
    la compilation par un module du lake (`include_str`) voit son contenu
    embarque dans l'olean. Ce cas se detecte sur le contenu des modules, pas
    sur le nom du fichier : il est tranche par `resolve_targets`, qui dispose
    du lake (`fichiers_lus_par_include_str`).

    Tout autre fichier non-`.lean` reste une entree de BUILD : il force le
    repli sur le lac entier, comme `lakefile.toml`, `lake-manifest.json` ou
    `lean-toolchain`.
    """
    nom = rel.replace("\\", "/").rsplit("/", 1)[-1]
    if nom.lower().endswith(MD_SUFFIX):
        return True
    return bool(DOC_RE.match(nom))


def fichiers_lus_par_include_str(lake_root: Path,
                                 modules: dict[str, str]) -> dict[str, set[str]]:
    """Les fichiers du lake lus a la compilation : chemin -> modules lecteurs.

    Un module qui cite `include_str "chemin"` embarque le contenu du fichier
    dans son olean : changer ce fichier change la compilation du module. Le
    chemin cite est **relatif au fichier qui le cite** (semantique Lean), pas
    a la racine du lake ; il est resolu ici puis ramene a un chemin relatif a
    la racine du lake (`/` comme separateur).

    Seuls les **modules du lake** sont scannes : un `.lean` hors des globs
    n'est pas construit par `lake`, donc son `include_str` ne change aucun
    artefact. Le **lakefile** fait exception : Lake l'elabore, donc ce qu'il
    lit est enregistre sous `LAKEFILE_LECTEUR` -- l'appelant en tire un repli,
    pas une cible (un lakefile n'est pas un module). Un chemin qui sort du
    lake (ou que l'on ne peut pas resoudre) est ignore : un fichier hors du
    lake ne peut pas etre touche par le diff de ce lake.

    Les commentaires sont masques avant la recherche : un `include_str` cite
    dans une docstring ne lit rien.
    """
    racine = lake_root.resolve()
    lus: dict[str, set[str]] = {}
    lecteurs: list[tuple[str, Path]] = [
        (module, racine / rel) for module, rel in modules.items()
    ]
    lakefile = lake_root / "lakefile.lean"
    if lakefile.is_file():
        lecteurs.append((LAKEFILE_LECTEUR, lakefile))
    for lecteur, source in lecteurs:
        text = _read(source)
        if not text or "include_str" not in text:
            continue
        for literal in INCLUDE_STR_RE.findall(_strip_comments(text)):
            try:
                cible = source.parent.joinpath(literal).resolve()
                chemin = _chemin_cle(cible.relative_to(racine).as_posix())
            except (OSError, ValueError):
                continue
            lus.setdefault(chemin, set()).add(lecteur)
    return lus


def _read(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def _chemin_cle(rel: str) -> str:
    """Cle de comparaison d'un chemin relatif au lake.

    Les deux cotes (chemin du diff, chemin resolu par `include_str`) passent
    par la meme normalisation : separateur `/` et, sur Windows, casse
    repliee (`os.path.normcase`). Sur POSIX, `normcase` est l'identite.
    """
    return os.path.normcase(rel.replace("\\", "/"))


def lake_root_of(repo_root: Path, project_path: str) -> Path:
    """Chemin absolu de la racine d'un lake, depuis son `project-path`."""
    return (repo_root / project_path).resolve()


def source_root(lake_root: Path) -> Path:
    """Racine des sources du lake quand une seule est declaree.

    Chaque `lean_lib` a **sa** racine de sources : son `srcDir` declare,
    sinon la racine du lac (defaut de Lake). Cette fonction rend le `srcDir`
    quand le lakefile n'en declare qu'un seul ; un lac a deux racines (le
    lac `nf_bb_lean` : l'amont sous `.lake/upstream/nf185/src`, le temoin
    `NfBb185.lean` a la racine) se lit par `enumerate_modules`, qui porte le
    `srcDir` de chaque bibliotheque. En cas d'absence ou de lecture
    impossible, la racine du lake est retenue.
    """
    try:
        libs = lake_libs(lake_root)
    except LakefileError:
        return lake_root.resolve()
    roots = {
        (lake_root / lib.src_dir.replace("\\", "/")).resolve()
        for lib in libs
        if lib.src_dir
    }
    return roots.pop() if len(roots) == 1 else lake_root.resolve()


def selectors(lake_root: Path) -> list[tuple[str, str]]:
    """Les selecteurs de bibliotheques du lake, lus par l'organe canonique.

    Une entree est un couple `(kind, nom)` :

    - `one` -- ce module et lui seul ;
    - `sub` -- les modules **strictement** sous ce prefixe ;
    - `all` -- le prefixe **et** ses sous-modules.

    C'est la semantique de `Lake.Glob.matches` (`one n` : `n == m` ;
    `submodules n` : `n.isPrefixOf m && n != m` ; `andSubmodules n` :
    `n.isPrefixOf m`), et le sucre `` `X.*`` / `` `X.+`` la desugarise.

    Un lakefile illisible ou ambigu ne se devine pas : la liste est VIDE et
    l'appelant bascule sur le build integral.
    """
    try:
        return lake_selectors(lake_root)
    except (LakefileError, OSError):
        return []


def module_name_of(rel_to_src: str) -> str | None:
    """Chemin relatif a la racine des sources -> nom de module Lean."""
    if not rel_to_src.endswith(".lean"):
        return None
    stem = rel_to_src[: -len(".lean")]
    return stem.replace("/", ".")


def enumerate_modules(lake_root: Path) -> dict[str, str]:
    """Les modules du lake : nom de module -> chemin relatif a la racine du lac.

    Chaque `lean_lib` du lakefile a **sa** racine de sources : son `srcDir`
    declare, sinon la racine du lac (defaut de Lake). Les selecteurs d'une
    bibliotheque se lisent sous SA racine : le lac `nf_bb_lean` porte
    l'amont sous `.lake/upstream/nf185/src` et le temoin `NfBb185.lean` a la
    racine ; une seule racine lue pour tout le lac laissait le temoin hors
    enumeration (#27537).

    L'ensemble suit les **selecteurs** : un fichier `.lean` qui n'appartient
    a aucune bibliotheque declaree n'est pas un module constructible (le
    nommer a `lake build` echouerait). Un lake dont le lakefile est illisible
    donne un ensemble vide : l'appelant bascule sur le build integral.

    L'enumeration suit `Lake.Glob.forEachModuleIn` : `one` prend le seul
    fichier du prefixe, `sub` les fichiers **sous** le prefixe, `all` le
    prefixe et ces fichiers.
    """
    try:
        libs = lake_libs(lake_root)
    except LakefileError:
        return {}
    if not libs:
        return {}
    racine = lake_root.resolve()
    modules: dict[str, str] = {}
    for lib in libs:
        src = (racine / lib.src_dir).resolve() if lib.src_dir else racine
        if not src.is_relative_to(racine):
            # Un srcDir qui sort du lac ne peut apparaitre dans le diff du
            # depot : sa racine n'est pas enumerable ici.
            continue
        for kind, name in lib.selectors:
            rel_prefix = name.replace(".", "/")
            if kind == "one":
                candidate = src / (rel_prefix + ".lean")
                if candidate.is_file():
                    modules[name] = _rel_au_lac(candidate, racine)
                continue
            if kind == "all":
                leaf = src / (rel_prefix + ".lean")
                if leaf.is_file():
                    modules[name] = _rel_au_lac(leaf, racine)
            base = src / rel_prefix
            if base.is_dir():
                for candidate in sorted(base.rglob("*.lean")):
                    module = module_name_of(candidate.relative_to(src).as_posix())
                    if module:
                        modules[module] = _rel_au_lac(candidate, racine)
    return modules


def _rel_au_lac(path: Path, racine: Path) -> str:
    """Chemin d'un fichier du lac, relatif a la racine du lac (separateur `/`)."""
    return path.relative_to(racine).as_posix()


def import_graph(lake_root: Path, modules: dict[str, str]) -> dict[str, set[str]]:
    """Graphe des imports **internes** au lake : module -> modules importes.

    Seuls les imports qui designent un module du lac sont retenus : les
    dependances externes (Mathlib) ne sont pas des modules de ce lac.
    """
    racine = lake_root.resolve()
    graph: dict[str, set[str]] = {module: set() for module in modules}
    for module, rel in modules.items():
        text = _read(racine / rel)
        for imported in IMPORT_RE.findall(text):
            if imported in modules and imported != module:
                graph[module].add(imported)
    return graph


def _strip_comments(text: str) -> str:
    """Retire les commentaires Lean : `--` (ligne) et `/- ... -/` (bloc,
    **imbrique**).

    Un commentaire n'est pas une declaration : un fichier dont le seul
    contenu est un commentaire n'a pas de corps a construire.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if text.startswith("-/", i):
                depth -= 1
                i += 2
                continue
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
            continue
        if in_string:
            out.append(text[i])
            if text[i] == '"':
                in_string = False
            i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            i += 2
            continue
        if text[i] == '"':
            in_string = True
            out.append(text[i])
            i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def is_aggregator(text: str) -> bool:
    """Vrai si le fichier est un hub de re-export : des imports, rien d'autre.

    Un aggregateur ne porte **aucune commande** : il n'importe que des
    modules, sans declarer. Le construire ne prouve rien que ses imports ne
    prouvent pas -- et l'inclure dans les dependants ramene le build du lac
    entier.

    La definition est **stricte** (#26966) : un agregateur est un fichier
    dont **toutes** les lignes -- hors commentaires et lignes vides -- sont
    des `import`, `namespace`, `end` ou `open` sans argument de commande.
    Tout le reste est du **contenu** et doit etre construit : une commande
    comme `attribute [simp] foo`, `notation`, `macro`, `syntax`, `elab`,
    `deriving instance`, `#check`, `#eval` ou `open ... in` casse des que
    l'import qu'elle cite est renomme ou retire -- et un tel fichier, ecarte
    comme agregateur, ne serait jamais construit.
    """
    lines = [
        line.strip()
        for line in _strip_comments(text or "").splitlines()
    ]
    lines = [line for line in lines if line]
    if not lines:
        # Un fichier vide (ou fait de commentaires) n'a rien a construire.
        return True
    for line in lines:
        if not AGGREGATOR_LINE_RE.match(line):
            return False
    return True


def dependents_of(graph: dict[str, set[str]], roots: set[str]) -> set[str]:
    """Dependants TRANSITIFS des racines (fermeture sur les aretes inverses).

    Le calcul est une fermeture, pas un voisinage : un module qui depend
    d'un dependant depend aussi de la racine.
    """
    reverse: dict[str, set[str]] = {}
    for module, imports in graph.items():
        for imported in imports:
            reverse.setdefault(imported, set()).add(module)
    seen: set[str] = set()
    stack = list(roots)
    while stack:
        current = stack.pop()
        for dependent in reverse.get(current, ()):  # noqa: B007
            if dependent in seen:
                continue
            seen.add(dependent)
            stack.append(dependent)
    return seen


def sibling_en_module(modules: dict[str, str], module: str) -> str | None:
    """Le jumeau `_en` d'un module, s'il existe dans le lake.

    Convention i18n EPIC #4980 : `Foo.lean` et `Foo_en.lean` sont deux
    fichiers distincts, donc deux modules distincts. Toucher l'un doit
    construire l'autre : les deux doivent compiler.
    """
    rel = modules.get(module)
    if not rel:
        return None
    if rel.endswith("_en.lean"):
        base = rel[: -len("_en.lean")]
    else:
        base = rel[: -len(".lean")]
    for candidate in (base + "_en.lean", base + ".lean"):
        name = module_name_of(candidate)
        if name and name != module and name in modules:
            return name
    return None


def resolve_targets(lake_root: Path, changed_paths: list[str],
                    lake_prefix: str | None = None,
                    repo_root: Path | None = None) -> dict:
    """Les cibles de `lake build` pour les fichiers touches par le diff.

    `changed_paths` : chemins **relatifs au depot** (tels que rendus par
    l'API des fichiers d'une PR).

    `lake_prefix` : le prefixe du lake, relatif au depot, avec separateur
    final (par defaut, deduit de `repo_root`). Il est passe explicitement
    quand le lake est lu dans un **worktree** : le prefixe y est le meme
    (meme depot, meme arborescence), mais le chemin du lake n'y est plus
    sous `repo_root`.

    Rendu :
      ``ok``      -- les cibles sont exploitables (False : repli sur `all`) ;
      ``reason``  -- pourquoi le repli, quand il y a repli ;
      ``targets`` -- les modules a passer a `lake build` ;
      ``roots``   -- les modules touches (+ jumeaux `_en`) ;
      ``dependents`` -- les dependants retenus ;
      ``skipped_aggregators`` -- les agregateurs ecartes (la borne, nommee) ;
      ``unresolved`` -- les fichiers `.lean` touches qui ne sont pas des
      modules de ce lake (le repli est alors obligatoire) ;
      ``non_lean_touched`` -- les fichiers **non `.lean`** du lake touches
      qui sont des **entrees de build** (le repli est alors obligatoire :
      ces fichiers changent la compilation du lac) ;
      ``documentaire_touched`` -- les fichiers **non `.lean`** du lake
      touches qui sont des **documents** (un `README`, un `LICENSE`, un
      `.md` non lu a la compilation) : ils ne changent pas la compilation,
      ils ne forcent donc **pas** le repli. Un `.md` lu par `include_str`
      fait exception : son contenu est embarque dans l'olean, donc ses
      modules lecteurs deviennent des **roots** (cibles de build, #28983) ;
      ``module_count`` -- le nombre de modules du lake.
    """
    verdict = {
        "ok": False,
        "reason": "",
        "targets": [],
        "roots": [],
        "dependents": [],
        "skipped_aggregators": [],
        "unresolved": [],
        "non_lean_touched": [],
        "documentaire_touched": [],
        "module_count": 0,
    }
    modules = enumerate_modules(lake_root)
    verdict["module_count"] = len(modules)
    if not modules:
        verdict["reason"] = "modules du lake illisibles (lakefile absent ou non parse)"
        return verdict

    if lake_prefix is None:
        if repo_root is None:
            raise ValueError("lake_prefix ou repo_root est requis")
        lake_prefix = _relative_prefix(lake_root, repo_root)
    roots: set[str] = set()
    unresolved: list[str] = []
    non_lean: list[str] = []
    documentaire: list[str] = []
    # Les fichiers lus par `include_str` (chemin -> modules lecteurs). Calcule
    # a la demande : la lecture de tous les modules du lake n'est faite que
    # lorsqu'un document est touche (#28983).
    lus: dict[str, set[str]] | None = None
    # Le chemin de chaque module, relatif a la racine du lac, porte sa
    # racine de sources (le `srcDir` de sa `lean_lib`) : un fichier touche se
    # reconnait par ce chemin, sans re-deviner le `srcDir`.
    module_par_chemin = {
        _chemin_cle(rel): module for module, rel in modules.items()
    }
    for path in changed_paths:
        normalized = path.replace("\\", "/")
        if not normalized.startswith(lake_prefix):
            continue
        rel_to_lake = normalized[len(lake_prefix):]
        if not normalized.endswith(".lean"):
            # Un fichier **non `.lean`** du lake est touche : `lakefile.lean`
            # (options du build, globs, `moreLeanArgs`), `lakefile.toml`,
            # `lean-toolchain`... Ces fichiers ne sont pas des modules, mais
            # ils **changent la compilation** du lac entier. Un build cible
            # n'attesterait alors que les modules cites, pendant que le
            # changement peut en casser d'autres (#26966) : le repli sur le
            # lac entier est obligatoire, et sa raison est nommee.
            #
            # Exception **prouvee** : un DOCUMENT du lac (`README.md`,
            # `LICENSE-Apache-2.0`, `CHANGELOG.md`, et **tout `.md`**).
            # Un document ne change pas la compilation : il ne doit pas
            # forcer le repli (#28983). Une seule rature : un `.md` lu a la
            # compilation par un module (`include_str`) est embarque dans
            # l'olean de ce module -- le module lecteur est alors une
            # **cible de build**.
            if est_documentaire(rel_to_lake):
                if lus is None:
                    lus = fichiers_lus_par_include_str(lake_root, modules)
                lecteurs = lus.get(_chemin_cle(rel_to_lake), set())
                # Un document lu par le **lakefile** change la configuration du
                # build : repli, exactement comme si le lakefile etait touche.
                if LAKEFILE_LECTEUR in lecteurs:
                    non_lean.append(normalized)
                elif lecteurs:
                    roots.update(lecteurs)
                else:
                    documentaire.append(normalized)
            else:
                non_lean.append(normalized)
            continue
        module = module_par_chemin.get(_chemin_cle(rel_to_lake))
        if module is None:
            unresolved.append(normalized)
            continue
        roots.add(module)

    verdict["documentaire_touched"] = sorted(documentaire)
    if non_lean:
        verdict["reason"] = (
            "fichier non-.lean touche dans le lake ({}) : un build cible "
            "n'attesterait que les modules cites, alors que ce fichier "
            "change la compilation du lac -- repli sur le lac entier".format(
                ", ".join(sorted(non_lean)[:5])
            )
        )
        verdict["non_lean_touched"] = sorted(non_lean)
        return verdict

    if not roots:
        # Les fichiers `.lean` touches qui ne sont PAS des modules du lake
        # sont la cause du repli : ils sont NOMMES. Les perdre ici
        # transformait une cause lisible (« ce fichier n'est pas un
        # module ») en un verdict trompeur (« aucun module touche »),
        # et c'est ce qui a fait chercher le defaut dans les globs au lieu
        # de le chercher ici (#26812).
        verdict["unresolved"] = sorted(unresolved)
        verdict["reason"] = (
            "fichier .lean touche hors module : {}".format(
                ", ".join(sorted(unresolved)[:5])
            )
            if unresolved
            else "aucun module Lean touche dans ce lake"
        )
        return verdict
    if unresolved:
        # Un fichier `.lean` touche qui n'est pas un module du lake : le
        # nommer a `lake build` echouerait, et l'ignorer masquerait un
        # changement. Le repli sur le build integral est la seule issue
        # honnete.
        verdict["reason"] = "fichier .lean touche hors module : {}".format(
            ", ".join(sorted(unresolved)[:5])
        )
        verdict["unresolved"] = sorted(unresolved)
        return verdict

    # Les jumeaux `_en` des modules touches : deux fichiers, deux modules.
    for module in sorted(roots):
        twin = sibling_en_module(modules, module)
        if twin:
            roots.add(twin)

    graph = import_graph(lake_root, modules)
    dependents = dependents_of(graph, roots)

    racine = lake_root.resolve()
    skipped: list[str] = []
    kept: set[str] = set()
    for module in sorted(dependents):
        if module in roots:
            continue
        rel = modules.get(module)
        if rel and is_aggregator(_read(racine / rel)):
            skipped.append(module)
            continue
        kept.add(module)

    verdict["ok"] = True
    verdict["roots"] = sorted(roots)
    verdict["dependents"] = sorted(kept)
    verdict["skipped_aggregators"] = skipped
    verdict["targets"] = sorted(roots | kept)
    return verdict


def _relative_prefix(lake_root: Path, repo_root: Path) -> str:
    """Prefixe du lake, relatif au depot, avec separateur final."""
    try:
        rel = lake_root.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        return ""
    return rel.rstrip("/") + "/"


# NOTE -- ce module est PUR : il resout des cibles, il ne COMPOSE aucune
# commande. Le payload de build (`lake build <cibles>`) est construit par
# l'organe qui la confie a `scripts/lean/lean_exec.py`, au point de la
# remise : c'est la seule forme que le garde
# `scripts/lean/check_lake_direct_invocation.py` accepte (liste de
# commande remise DIRECTEMENT a un conducteur de l'organe). Un litteral
# `["lake", "build"]` ici serait un argv de commande hors de la main de
# l'organe -- c'est-a-dire une voie directe, que le garde refuse.
