"""Jetons de chemin cites hors lien markdown -- tranche **T3** de #26793.

`scripts/check_docs_links.py` voit les **liens** markdown. Il ne voit pas un
chemin **cite en clair** dans une cellule de carnet, dans un commentaire de
code, ni dans une table : c'est la raison pour laquelle un renommage de
serie laisse derriere lui des citations mortes que rien ne signale (constat
mesure de #26793 : le lien markdown est dans le perimetre ou bien hors
perimetre, le **token** n'appartient a aucune surface).

Cet organe couvre cette surface. Il ne reimplemente **pas** la resolution :
il appelle `check_docs_links.check_link`, le meme oracle que les liens, et
n'ajoute que ce que les liens n'ont pas -- les surfaces, le jeu
d'extensions et une **politique d'exclusion ecrite**.

Surfaces scannees
-----------------
* ``md-prose``     : le texte des ``.md`` / ``.qmd``, **hors lien markdown**
                     et **hors bloc de code fence** (un chemin dans un bloc de
                     code est un exemple ou une commande, pas une citation).
* ``notebook``     : les cellules des ``.ipynb`` (markdown ET code).
* ``code-comment`` : les commentaires des ``.py`` / ``.lean`` / ``.cs``,
                     via le lexique de commentaires de l'organe des liens
                     (un ``#`` dans une chaine n'est pas un commentaire).

La passe de citations **``.md`` dans les commentaires de code** existe deja
(`check_docs_links.py`, #24410) : elle n'est pas reimplementee ici, l'organe
des liens reste l'oracle de ce cas. Cet organe ajoute les extensions que
cette passe ne couvre pas (``.ipynb``, ``.py``, ``.lean``, ...) et les
surfaces que ni elle ni l'organe des liens ne regardent.

Politique d'exclusion -- chaque famille est NOMMEE
--------------------------------------------------
Une exclusion est une decision, pas une regexp large. Chaque famille porte un
nom, un motif et une raison ; le rapport indique **quelles familles** ont
excuse chaque jeton, de sorte que la politique est lisible et auditable.

``arbre-tiers``    le premier segment n'est pas une entree de la racine :
                   c'est un chemin de **lac Lean**, de module ou d'arbre
                   embarque (``Cohomology/...``, ``lean/lakefile.toml``,
                   ``ateliers/...``). Il ne designe pas un fichier de NOTRE
                   arbre, donc il ne se resout pas comme tel.
``outil-embarque`` l'arbre de la documentation d'un outil tiers livre dans le
                   depot (``Roo-Code``, ``Claude-Code``, ``Claw-Systems``) :
                   ses chemins sont ceux de cet outil.
``arbre-de-test``  une fixture est une valeur, pas une citation.
``page-generee``   la page porte l'entete de production : elle est regeneree
                   par le cron du catalogue apres le merge, elle ne se
                   corrige pas a la main.
``sortie``         le texte precede le chemin d'un marqueur de sortie
                   (``--out``, ``>``, ``savefig(...)``, ...) : c'est une
                   ecriture, pas une reference.
``sortie-prefixe`` le chemin commence par un repertoire de sortie connu.
``inventaire-externe`` le document declare un inventaire de depot tiers
                   (en-tete ``inventaire externe #<campagne>`` + ``Source :``) :
                   ses jetons sont **relatifs au repertoire d'execution du
                   depot externe** (les commandes qu'il decrit tournent la-bas),
                   pas a notre arbre. L'organe resout depuis le document qui
                   cite ; ces jetons ne peuvent donc pas resoudre, et les
                   « corriger » fabriquerait une citation vers notre arbre.
``gabarit-illustratif`` le nom du fichier est un **nom generique**
                   (``foo.py``, ``new_topic.ipynb``, ``notebook.ipynb`` cite
                   en colonne « Exemple ») : c'est un gabarit, pas une
                   citation. Recensement #26793 : classe « gabarit
                   illustratif », exclusion.
``local-non-versionne`` la cible est un chemin de **machine**, gitignore par
                   construction (``.claude/local/...``, ``.claude/settings.
                   local.json``, mesure ``.gitignore:1086``) : propre a une
                   machine, pas verifiable en CI. Recensement #26793 :
                   classe « chemin local non versionne », exclusion.

Controle positif
----------------
``--expect-broken N`` rend ``rc=0`` si et seulement si le nombre de jetons
non resolus est exactement ``N``. Sans lui, « aucun jeton casse » est
indiscernable d'un chemin de detection mort (lecon de #26457) : le controle
positif est ce qui rend la lecture « 0 trouve » signifiante.

Baseline
--------
``--write-baseline`` fige l'etat courant (les jetons non resolus connus).
Sans baseline, l'organe ne signale que les jetons **nouveaux** ; avec, il
signale ce qui s'ajoute. C'est la mesure que la tranche T4 traitera en lots :
le nombre est mesure par cet organe, il n'est pas annonce a l'avance.
"""
from __future__ import annotations

import argparse
import ast
from bisect import bisect_right
import contextlib
import functools
from itertools import islice
import json
import pathlib
import re
import subprocess
import sys
import tempfile
import warnings
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))

import check_docs_links as DOCS  # noqa: E402  (import apres le sys.path)
import cited_paths_diff as DIFF  # noqa: E402
# La baseline est un module a part (#26364 : plafond des 800 lignes) ; ses
# fonctions sont reexportees ici pour que la surface publique de l'organe
# (`check_cited_paths.lire_baseline`) ne change pas.
from cited_paths_baseline import (  # noqa: E402
    baseline_path,
    cles_baseline as _cles_baseline,
    ecrire_baseline,
    lire_baseline,
)
from cited_paths_rendu import formater as _formater  # noqa: E402

# ---------------------------------------------------------------------------
# Surface et jetons
# ---------------------------------------------------------------------------

SURFACE_MD = "md-prose"
SURFACE_NOTEBOOK = "notebook"
SURFACE_CODE = "code-comment"
SURFACES = (SURFACE_MD, SURFACE_NOTEBOOK, SURFACE_CODE)

# Extensions recognisees comme chemin cite. La passe de citations de
# `check_docs_links.py` ne couvre que `.md` ; l'extension est ici, parce
# qu'un carnet cite un `.ipynb` aussi souvent qu'une page.
CITED_EXTENSIONS = (
    "md", "qmd", "ipynb", "py", "lean", "cs", "json", "yml", "yaml",
    "sh", "ps1", "txt", "toml", "ini",
)

# Un jeton est un chemin : au moins un `/`, une extension connue, et des
# segments qui commencent par une lettre, un chiffre ou un tiret bas. La
# forme reprend celle de `DOCS_CITATION_PATTERN` de l'organe des liens, dont
# elle etend seulement l'ensemble des extensions.
_SEGMENT = r"\.?[A-Za-z0-9_][A-Za-z0-9_.\-]*"
_CITED_END = rf"{_SEGMENT}\.(?:{'|'.join(CITED_EXTENSIONS)})"
_CITED_BOUNDARY = r"(?<![\w./~@-])"
CITED_PATH_PATTERN = re.compile(
    rf"{_CITED_BOUNDARY}((?:\.\.?/)*(?:{_SEGMENT}/)+{_CITED_END})(?![A-Za-z0-9_])"
)
# Variante locale : une ancre explicite fournit deja un separateur, meme si
# le fichier est directement dans le repertoire parent. Le scan historique
# conserve CITED_PATH_PATTERN et ses resultats inchanges.
EXPLICIT_CITED_PATH_PATTERN = re.compile(
    rf"{_CITED_BOUNDARY}((?:\.\.?/)+(?:{_SEGMENT}/)*{_CITED_END})(?![A-Za-z0-9_])"
)


# Un appel doit contenir au moins deux composants entiers, chacun dans son
# propre litteral. Une citation d'un seul tenant reste au lexique historique.
_COMPONENT = rf"(?:\.\.?|{_SEGMENT})"
_QUOTED_COMPONENT = rf"""(?:"{_COMPONENT}"|'{_COMPONENT}')"""
_CALL = (
    rf"""(?<![\w.])(?P<call>(?:pathlib\.)?Path|(?:System\.IO\.)?Path\.Combine)\s*\(\s*"""
    rf"""(?P<args>{_QUOTED_COMPONENT}(?:\s*,\s*{_QUOTED_COMPONENT})+)"""
    r"""\s*,?\s*\)"""
)
_PY_CALL = re.compile(_CALL)
# Chemin absolu par segments ancre a la racine (#31335) : la base est un nom
# non litteral (RACINE, REPO_ROOT, Path.cwd(), cwd, repo...), les segments
# cites suivent entre guillemets et le premier doit etre une entree de
# premier niveau du depot. La grammaire _CALL n'accepte que des composants
# litteraux : une base nommee n'y matche pas, d'ou cette seconde grammaire.
ROOT_ANCHOR_SEGMENTS = (
    "MyIA.AI.Notebooks", "docs", "scripts", "slides", ".github",
    ".claude", "dotnet", "docker-configurations", "tests",
)
_RACINE_BASE = (
    r"""[A-Za-z_][\w]*(?:\.[A-Za-z_]\w*)*(?:\s*\([^()]*\))?"""
)
_CALL_RACINE_CS = (
    rf"""(?<![\w.])(?:System\.IO\.)?Path\.Combine\s*\(\s*"""
    rf"""(?P<racine_base>{_RACINE_BASE})\s*,\s*"""
    rf"""(?P<racine_args>{_QUOTED_COMPONENT}(?:\s*,\s*{_QUOTED_COMPONENT})+)"""
    r"""\s*,?\s*\)"""
)
_CS_TOKENS = re.compile(
    # Sauter commentaires et chaines avant de chercher un nom d'appel, y
    # compris les exemples multilignes et les chaines verbatim de C#.
    r"""\#[^\r\n]*|//[^\r\n]*|/\*[\s\S]*?(?:\*/|\Z)"""
    r"""|(?P<delimiter>"{3,}|'{3})[\s\S]*?(?:(?P=delimiter)|\Z)"""
    r'''|@"(?:[^"]|"")*(?:"|\Z)|"(?:[^"\\]|\\[\s\S])*(?:"|\Z)'''
    r"""|'(?:[^'\\]|\\[\s\S])*(?:'|\Z)"""
    + "|" + _CALL + "|" + _CALL_RACINE_CS
)


def _citations_ligne(ligne: str, motif: re.Pattern) -> list[tuple[str, str]]:
    return [(ligne[:m.start()], m[1]) for m in motif.finditer(ligne)]


def langue_cellule(carnet: dict, cellule: dict) -> str:
    metadata = cellule.get("metadata") or {}
    nbmeta = carnet.get("metadata") or {}
    return ((metadata.get("polyglot_notebook") or {}).get("kernelName")
            or (metadata.get("dotnet_interactive") or {}).get("language")
            or (nbmeta.get("kernelspec") or {}).get("language")
            or (nbmeta.get("language_info") or {}).get("name") or "").lower()


def _appels_litteraux(source: str, lignes: list[str], debuts: list[int], langue: str):
    # L'AST distingue les noms du code des exemples en chaine, et la division
    # entiere Python des commentaires C#. Les colonnes AST sont en octets.
    if langue in ("", "python", "python3"):
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", SyntaxWarning)
                arbre = ast.parse(source)
        except (SyntaxError, ValueError, RecursionError):
            pass  # cellule interactive ou C# sans metadonnees de langue
        else:
            for nom in ast.walk(arbre):
                if isinstance(nom, ast.Name) and nom.id in ("Path", "pathlib", "System"):
                    no = nom.lineno - 1
                    prefixe = lignes[no].encode("utf-8")[:nom.col_offset].decode("utf-8")
                    appel = _PY_CALL.match(source, debuts[no] + len(prefixe))
                    if appel:
                        yield appel
            return
    for appel in _CS_TOKENS.finditer(source):
        if appel["call"]:
            yield appel


def _chemins_racine(source: str, lignes: list[str], debuts: list[int],
                    langue: str):
    """Chemins ancrés à la racine construits par segments (#31335).

    Rend ``(debut, cible)`` : le jeton reconstruit à partir de la base
    non-littérale suivie de segments littéraux dont le premier est une
    entrée de premier niveau du dépôt. La cible est un jeton racine
    (``resout`` ne la résout qu'à la racine), ce qui est exactement le
    verdict voulu : une série déplacée rend la citation morte sans que
    l'ancrage d'ancêtres puisse la sauver. Les appelants doivent encore
    passer le jeton dans ``CITED_PATH_PATTERN`` (extension connue).
    """
    if langue in ("", "python", "python3"):
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", SyntaxWarning)
                arbre = ast.parse(source)
        except (SyntaxError, ValueError, RecursionError):
            return
        # Les BinOp de division imbriqués à gauche sont des sous-chaînes
        # d'une chaîne plus longue : seuls les plus externes se rendent.
        internes = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.BinOp) and isinstance(noeud.op, ast.Div) \
                    and isinstance(noeud.left, ast.BinOp) \
                    and isinstance(noeud.left.op, ast.Div):
                internes.add(id(noeud.left))
        for noeud in ast.walk(arbre):
            cible = None
            if isinstance(noeud, ast.BinOp) and isinstance(noeud.op, ast.Div) \
                    and id(noeud) not in internes:
                base, ops = noeud, []
                while isinstance(base, ast.BinOp) and isinstance(base.op, ast.Div):
                    ops.append(base.right)
                    base = base.left
                ops.reverse()
                if not isinstance(base, ast.Constant) and len(ops) >= 2 \
                        and all(isinstance(op, ast.Constant)
                                and isinstance(op.value, str) for op in ops) \
                        and ops[0].value in ROOT_ANCHOR_SEGMENTS:
                    cible = "/".join(op.value for op in ops)
            elif isinstance(noeud, ast.Call):
                est_path = (isinstance(noeud.func, ast.Name)
                            and noeud.func.id == "Path") or (
                    isinstance(noeud.func, ast.Attribute)
                    and noeud.func.attr == "Path"
                    and isinstance(noeud.func.value, ast.Name)
                    and noeud.func.value.id == "pathlib")
                if est_path and len(noeud.args) >= 3 \
                        and not isinstance(noeud.args[0], ast.Constant) \
                        and all(isinstance(arg, ast.Constant)
                                and isinstance(arg.value, str)
                                for arg in noeud.args[1:]) \
                        and noeud.args[1].value in ROOT_ANCHOR_SEGMENTS:
                    cible = "/".join(arg.value for arg in noeud.args[1:])
            if cible is not None:
                no = noeud.lineno - 1
                prefixe = lignes[no].encode("utf-8")[:noeud.col_offset].decode("utf-8")
                yield debuts[no] + len(prefixe), cible
        return
    if langue in ("c#", "csharp"):
        for appel in _CS_TOKENS.finditer(source):
            if appel["racine_args"]:
                cible = "/".join(part.strip()[1:-1]
                                 for part in appel["racine_args"].split(","))
                if cible.split("/")[0] in ROOT_ANCHOR_SEGMENTS:
                    yield appel.start(), cible


def citations_cellule_code(source: str, motif: re.Pattern,
                          langue: str = "") -> list[list[tuple[str, str]]]:
    """Citations par ligne (prefixe, cible), chemin entier ou appel litteral.

    La reconstruction couvre (pathlib.)Path et (System.IO.)Path.Combine avec
    au moins deux segments simples entre guillemets, dont une ancre explicite.
    Les separateurs, les commentaires entre arguments, les alias et les
    expressions sortent de cette grammaire. La ligne est celle du constructeur.
    Les autres noyaux et les magies %% gardent le scan du chemin entier.
    """
    lignes = source.splitlines(True)
    citations = [_citations_ligne(ligne, motif) for ligne in lignes]
    if (("Path" not in source and "/" not in source)
            or source.lstrip().startswith("%%")
            or langue not in ("", "python", "python3", "c#", "csharp")):
        return citations
    debuts = [0]
    for ligne in lignes:
        debuts.append(debuts[-1] + len(ligne))
    for appel in _appels_litteraux(source, lignes, debuts, langue):
        args = appel["args"]
        combine = appel["call"].endswith(".Combine")
        if (langue in ("c#", "csharp") and not combine
                or langue in ("python", "python3") and combine):
            continue
        if combine and "'" in args:
            continue  # une chaine C# utilise les guillemets doubles
        cible = "/".join(part.strip()[1:-1] for part in args.split(","))
        if EXPLICIT_CITED_PATH_PATTERN.fullmatch(cible):
            no = bisect_right(debuts, appel.start()) - 1
            citations[no].append((source[debuts[no]:appel.start()], cible))
    for debut, cible in _chemins_racine(source, lignes, debuts, langue):
        if not CITED_PATH_PATTERN.fullmatch(cible):
            continue
        no = bisect_right(debuts, debut) - 1
        if any(citation[1] == cible for citation in citations[no]):
            continue
        citations[no].append((source[debuts[no]:debut], cible))
    for par_ligne in citations:
        if len(par_ligne) > 1:
            par_ligne.sort(key=lambda citation: len(citation[0]))
    return citations


# Lien markdown : le lien et sa cible sont retires avant le scan des jetons,
# sinon le lien serait compte deux fois (une fois par l'organe des liens,
# une fois par celui-ci).
_MARKDOWN_LINK = re.compile(r"\[([^\]]*)\]\((?!https?://)(?!mailto:)([^)\s#]+)\)")

# Bloc de code fence : son contenu est un exemple, pas une citation.
_CODE_FENCE = re.compile(r"^\s*(```|~~~)")

# ---------------------------------------------------------------------------
# Familles d'exclusion
# ---------------------------------------------------------------------------

EXCL_ARBRE_TIERS = "arbre-tiers"
EXCL_OUTIL_EMBARQUE = "outil-embarque"
EXCL_ARBRE_DE_TEST = "arbre-de-test"
EXCL_PAGE_GENEREE = "page-generee"
EXCL_SORTIE = "sortie"
EXCL_SORTIE_PREFIXE = "sortie-prefixe"
EXCL_INVENTAIRE_EXTERNE = "inventaire-externe"
EXCL_GABARIT_ILLUSTRATIF = "gabarit-illustratif"
EXCL_LOCAL_NON_VERSIONNE = "local-non-versionne"

# Arbres de la documentation d'un outil tiers livre dans le depot : leurs
# chemins sont ceux de l'outil, pas les notres.
OUTIL_EMBARQUE_COMPONENTS = DOCS.REPO_SCOPE_SKIP_COMPONENTS

# Repertoires de sortie : le chemin ne designe pas un fichier existant, il
# designe ce que le code va ecrire. `.tmp/` est le scratch du depot
# (gitignore) : un chemin qui y designe une sortie, jamais un fichier livre --
# mesure : `scripts/ci/heavy_batch.py` et
# `scripts/notebook_tools/pyodide_browser_run.py` citent tous deux un plan ou
# un lot qu'ils ecrivent dans ce scratch.
SORTIE_PREFIXES = (
    "results/", "resultats/", "outputs/", "output/", "persist/",
    "tts_output/", "output_analytique/", "artifacts/", "cache/",
    ".tmp/",
)

# Inventaire externe : les documents transients qui declarent l'inventaire
# d'un depot tiers portent en en-tete le marqueur `inventaire externe
# #<campagne>` (campagne #18220 du 2026-12-07 ; documents retires le
# 2026-12-18). Leurs jetons sont **relatifs au repertoire
# d'execution du depot externe** — les commandes qu'ils decrivent tournent
# la-bas — et l'organe resout depuis le document qui cite : ces jetons ne
# peuvent pas resoudre contre notre arbre, et les « corriger » fabriquerait
# une citation vers chez nous.
_INVENTAIRE_EXTERNE_MARQUEUR = re.compile(r"inventaire externe #\d+")


@functools.lru_cache(maxsize=4096)
def _entete_est_inventaire_externe(root: str, rel: str) -> bool:
    """Le document declare-t-il un inventaire de depot tiers (en-tete) ?

    Seules les 12 premieres lignes sont lues : le marqueur vit dans le bloc
    d'en-tete (`> RAPPORT -- ... -- inventaire externe #<campagne> -- fige`),
    jamais dans le corps. Une mention hors en-tete n'est pas une declaration.
    """
    try:
        with (Path(root) / rel).open(encoding="utf-8", errors="replace") as f:
            entete = "".join(islice(f, 12))
    except OSError:
        return False
    return bool(_INVENTAIRE_EXTERNE_MARQUEUR.search(entete))


# Gabarit illustratif : noms de fichiers generiques. Le recensement de
# #26793 classe « nom generique : foo.py, new_topic.ipynb » en exclusion —
# « corriger » fabriquerait une citation. La tige est la partie du nom de
# base avant le premier point, comparee sans casse. `notebook` y est parce
# que l'exemple canonique de la documentation de l'organe est
# `notebook.ipynb` cite en colonne « Exemple » de
# `.claude/agents/notebook-validator.md` ; dans ce depot les carnets portent
# un prefixe de serie, donc un nom nu est un gabarit par convention.
GABARIT_STEMS = frozenset({
    "foo", "bar", "baz", "new_topic", "placeholder", "template",
    "sample", "notebook",
})


def _est_gabarit_illustratif(target: str) -> bool:
    nom = pathlib.PurePosixPath(target).name
    return nom.split(".", 1)[0].lower() in GABARIT_STEMS


# Chemin local non versionne : cibles propres a une machine, gitignorees par
# construction. Mesure : `.gitignore:1086` couvre
# `.claude/settings.local.json` ; la classe du recensement de #26793 couvre
# `.claude/local/...`. Liste nommee, pas regexp large : chaque entree est
# une regle gitignore mesuree.
LOCAL_NON_VERSIONNE_PREFIXES = (".claude/local/",)
LOCAL_NON_VERSIONNE_CIBLES = (".claude/settings.local.json",)


def _est_local_non_versionne(target: str) -> bool:
    return (target.startswith(LOCAL_NON_VERSIONNE_PREFIXES)
            or target in LOCAL_NON_VERSIONNE_CIBLES)


# Familles d'exclusion, dans l'ordre d'application. L'ordre compte : une
# exclusion plus specifique passe avant une plus generale.
FAMILLES_EXCLUSION = (
    EXCL_ARBRE_DE_TEST,
    EXCL_OUTIL_EMBARQUE,
    EXCL_PAGE_GENEREE,
    EXCL_INVENTAIRE_EXTERNE,
    EXCL_GABARIT_ILLUSTRATIF,
    EXCL_LOCAL_NON_VERSIONNE,
    EXCL_SORTIE,
    EXCL_SORTIE_PREFIXE,
    EXCL_ARBRE_TIERS,
)


class InstrumentError(RuntimeError):
    """L'instrument n'a pas reussi a mesurer.

    Distinct d'un verdict : un exit 2 dit « je n'ai rien mesure », la ou un
    exit 1 dit « j'ai mesure et j'ai trouvé un defaut ». Confondre les deux
    fait d'un depot illisible un depot sain.
    """


@dataclass
class CitedToken:
    """Un jeton de chemin cite, trouve dans une surface."""
    source: str
    surface: str
    line: int
    target: str
    famille: str = ""

    @property
    def cle(self) -> tuple[str, str]:
        """Identite stable d'une citation : la source et la cible.

        Le numero de ligne ne fait PAS partie de l'identite : une edition
        qui décale une ligne ne doit pas faire crier la baseline.
        """
        return (self.source, self.target)


@dataclass
class ScanResult:
    """Resultat d'un scan."""
    occurrences: int = 0
    jetons: list[CitedToken] = field(default_factory=list)
    non_resolus: list[CitedToken] = field(default_factory=list)
    excuses: dict[str, int] = field(default_factory=dict)
    fichiers: int = 0
    # Mode --base : noms retires par le diff, et la voie qui les a cherches.
    preselection: dict[str, int] = field(default_factory=dict)

    def par_surface(self) -> dict[str, int]:
        """Compte des jetons non resolus par surface."""
        out: dict[str, int] = {}
        for jeton in self.non_resolus:
            out[jeton.surface] = out.get(jeton.surface, 0) + 1
        return out


# ---------------------------------------------------------------------------
# Lecture des surfaces
# ---------------------------------------------------------------------------

def tracked_files(root: Path) -> list[str]:
    """Fichiers suivis par git, en posix relative a la racine.

    Suivi par git, et non par un parcours du disque : un scratch de lane
    (`.tmp/`), un artefact de build (`_site/`) ou une copie de travail ne
    doivent pas changer le verdict de l'organe.

    Un `git ls-files` qui echoue, ou qui ne rend aucun fichier alors que la
    racine est un depot, lève `InstrumentError` : un scan qui ne regarde rien
    est une PANNE de l'instrument, pas un verdict « sain ». Rendre `[]` laissait
    l'organe conclure « 0 non resolus » sur un depot qu'il n'a pas lu.
    """
    out = subprocess.run(
        ["git", "-C", str(root), "ls-files", "-z"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if out.returncode != 0:
        raise InstrumentError(
            f"git ls-files a echoue dans {root} (rc={out.returncode}) :"
            f" {out.stderr.strip()[:200]}"
        )
    fichiers = [p for p in out.stdout.split("\0") if p]
    if not fichiers and (root / ".git").exists():
        raise InstrumentError(
            f"git ls-files n'a rendu aucun fichier dans {root} :"
            " le scan serait vide, ce qui est une panne et non un verdict"
        )
    return fichiers


def md_prose_lines(text: str) -> list[tuple[int, str]]:
    """Lignes de prose d'un markdown : hors lien, hors bloc de code fence."""
    lignes: list[tuple[int, str]] = []
    dans_fence = False
    for no, line in enumerate(text.splitlines(), 1):
        if _CODE_FENCE.match(line):
            dans_fence = not dans_fence
            continue
        if dans_fence:
            continue
        lignes.append((no, _MARKDOWN_LINK.sub(" ", line)))
    return lignes


def _cellules(texte: str):
    try:
        carnet = json.loads(texte)
    except json.JSONDecodeError:
        return
    for cellule in carnet.get("cells", []):
        source = cellule.get("source", [])
        lignes = source.splitlines(True) if isinstance(source, str) else source
        yield cellule.get("cell_type"), lignes, langue_cellule(carnet, cellule)


def notebook_lines(path: Path) -> list[tuple[int, str]]:
    """Lignes physiques des cellules, numerotees continument dans le carnet."""
    try:
        texte = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return []
    lignes = (line for _, source, _ in _cellules(texte) for line in source)
    return list(enumerate(lignes, 1))


def _citations_carnet(texte: str):
    citations = []
    for genre, lignes, langue in _cellules(texte):
        if genre == "code":
            citations.extend(citations_cellule_code("".join(lignes), CITED_PATH_PATTERN, langue))
        else:
            citations.extend(_citations_ligne(line, CITED_PATH_PATTERN)
                             for line in lignes)
    return list(enumerate(citations, 1))


def code_comment_lines(suffix: str, content: str) -> list[tuple[int, str]]:
    """Commentaires d'un fichier de code, via le lexique de l'organe des liens."""
    return DOCS._comment_spans(suffix, content)


# ---------------------------------------------------------------------------
# Exclusions
# ---------------------------------------------------------------------------

def _est_arbre_de_test(rel_source: str, root: Path) -> bool:
    """Une fixture est une valeur, pas une citation."""
    return DOCS._is_test_tree(root / rel_source)


def _est_outil_embarque(rel_source: str) -> bool:
    """Le fichier vit dans l'arbre d'un outil tiers livre dans le depot."""
    parts = pathlib.PurePosixPath(rel_source).parts
    return any(part in OUTIL_EMBARQUE_COMPONENTS for part in parts)


def _est_page_generee(rel_source: str, root: Path) -> bool:
    """La page porte l'entete de production (regeneree apres le merge)."""
    return DOCS._is_generated_source(root / rel_source)


def famille_exclusion(jeton: CitedToken, prefixe: str, root: Path,
                      top_level: set[str]) -> str:
    """Famille d'exclusion qui excuse ce jeton, ou la chaine vide.

    L'ordre des tests est celui de `FAMILLES_EXCLUSION` : le plus specifique
    d'abord, pour que le rapport nomme la bonne raison.
    """
    rel = jeton.source
    target = jeton.target
    if _est_arbre_de_test(rel, root):
        return EXCL_ARBRE_DE_TEST
    if _est_outil_embarque(rel):
        return EXCL_OUTIL_EMBARQUE
    if rel.lower().endswith((".md", ".qmd")) and _est_page_generee(rel, root):
        return EXCL_PAGE_GENEREE
    if rel.lower().endswith((".md", ".qmd")) and _entete_est_inventaire_externe(
            str(root), rel):
        return EXCL_INVENTAIRE_EXTERNE
    if _est_gabarit_illustratif(target):
        return EXCL_GABARIT_ILLUSTRATIF
    if _est_local_non_versionne(target):
        return EXCL_LOCAL_NON_VERSIONNE
    if DOCS._is_output_position(prefixe):
        return EXCL_SORTIE
    if target.startswith(SORTIE_PREFIXES):
        return EXCL_SORTIE_PREFIXE
    if not DOCS._is_scoped_doc_citation(target, top_level):
        return EXCL_ARBRE_TIERS
    return ""


# ---------------------------------------------------------------------------
# Resolution
# ---------------------------------------------------------------------------

def resout(target: str, rel_source: str, root: Path) -> bool:
    """Le chemin existe-t-il ? Meme oracle que les liens, ancrage etendu.

    Un chemin **explicite** (``./`` ou ``../``) est ancre au fichier qui
    cite, sans plus : l'auteur a dit ou il allait.

    Un chemin **non ancre** se resout sous l'echelle des ancetres : le
    dossier du fichier qui cite, puis ses parents, jusqu'a la racine du
    depot. C'est la convention usuelle des chemins relatifs (`scripts/...`
    cite depuis une serie designe le `scripts/` de CETTE serie, pas celui de
    la racine), et c'est ce qui distingue une citation resolue d'une citation
    morte : sans cette echelle, un chemin cite depuis un paquet Lean comme
    `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/tests/test_real_geometry_bridge.py`
    serait declare mort alors qu'il existe dans ce paquet.

    L Existence, elle, n'est pas reimplementee : c'est `check_link`, l'oracle
    des liens, qui repond a chaque ancrage.
    """
    return any(DOCS.check_link(target, root / ancre, root=root)
               for ancre in _ancrages(target, rel_source))


def _ancrages(target: str, rel_source: str):
    yield rel_source
    if not target.startswith(("./", "../")):
        for parent in Path(rel_source).parent.parents:
            yield (parent / "__root_anchor__").as_posix()


# ---------------------------------------------------------------------------
# Scan
# ---------------------------------------------------------------------------

@contextlib.contextmanager
def _racine_documents(root: Path):
    """Lie l'oracle des liens a l'arbre scanne.

    `check_docs_links._is_test_tree` et `check_docs_links._repo_top_level`
    lisent le global ``REPO_ROOT`` du module des liens. Sans ce lien, un
    scan sur une racine qui n'est pas celle du module ferait passer
    **tout** fichier pour un fichier de test : `_is_test_tree` fait
    `relative_to(REPO_ROOT)`, leve `ValueError` hors racine, et rend
    `True`. L'organe n'y trouverait alors plus rien -- un chemin de
    detection mort, qui se lit comme un depot sain.

    Le lien est pose pour la duree du scan, puis rendu.
    """
    ancien = DOCS.REPO_ROOT
    DOCS.REPO_ROOT = root
    try:
        yield
    finally:
        DOCS.REPO_ROOT = ancien


def _textes_suivis(root: Path):
    for rel in tracked_files(root):
        path = root / rel
        if not DIFF.est_surface(rel) or any(part in DOCS.SKIP_DIRS for part in Path(rel).parts):
            continue
        try:
            yield rel, path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            continue


def scan(root: Path) -> ScanResult:
    """Scanne les surfaces et classe chaque jeton."""
    with _racine_documents(root):
        return _scan_textes(root, DOCS._repo_top_level(), _textes_suivis(root),
                            lambda cible, rel: resout(cible, rel, root))


def _scan_revision(arbre, sources, top_level):
    # Seuls les en-têtes Markdown sont consultés sur disque par l'oracle
    # des pages générées. L'existence des cibles vient de l'arbre Git.
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        sources = {p for p in sources if not set(Path(p).parts).intersection(DOCS.SKIP_DIRS)}

        def textes():
            for rel, texte in arbre.textes(sources):
                if Path(rel).suffix.lower() in (".md", ".qmd"):
                    path = root / rel
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(texte[:4096], encoding="utf-8")
                yield rel, texte

        def existe(cible, rel):
            for ancre in _ancrages(cible, rel):
                cible_git, ancre_git = cible, ancre
                if arbre.liens:
                    cible_git = arbre.dereference(Path(ancre).parent / cible)
                    ancre_git = "__root_anchor__"
                if cible_git is not None and DOCS._link_exists_in_tree(
                        cible_git, ancre_git, arbre.fichiers, arbre.dossiers, None):
                    return True
            return False

        with _racine_documents(root):
            return _scan_textes(root, top_level, textes(), existe)


def _scan_textes(root, top_level, textes, existe) -> ScanResult:
    resultat = ScanResult()
    for rel, texte in textes:
        suffixe = Path(rel).suffix.lower()
        if suffixe == ".ipynb":
            surface = SURFACE_NOTEBOOK
            citations = _citations_carnet(texte)
        else:
            if suffixe in (".md", ".qmd"):
                surface, lignes = SURFACE_MD, md_prose_lines(texte)
            else:
                surface, lignes = SURFACE_CODE, code_comment_lines(suffixe, texte)
            citations = [(no, _citations_ligne(ligne, CITED_PATH_PATTERN))
                         for no, ligne in lignes]
        if citations:
            resultat.fichiers += 1
        for no, par_ligne in citations:
            for prefixe, target in par_ligne:
                resultat.occurrences += 1
                jeton = CitedToken(source=rel, surface=surface, line=no,
                                   target=target)
                famille = famille_exclusion(jeton, prefixe, root, top_level)
                if famille:
                    resultat.excuses[famille] = resultat.excuses.get(famille, 0) + 1
                    jeton.famille = famille
                    resultat.jetons.append(jeton)
                    continue
                if not existe(target, rel):
                    resultat.non_resolus.append(jeton)
                resultat.jetons.append(jeton)
    return resultat


# ---------------------------------------------------------------------------
# Baseline
# ---------------------------------------------------------------------------
# Les fonctions sont dans `cited_paths_baseline` (module sans dependance) ;
# elles sont importees en tete de ce fichier et reexportees ici -- la
# surface publique de l'organe ne change pas.


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Jetons de chemin cites hors lien markdown (#26793, T3).")
    parser.add_argument("--repo-root", default=str(REPO_ROOT),
                        help="Racine du depot analysee (defaut : la racine du script).")
    parser.add_argument("--expect-broken", type=int, default=None,
                        help="Controle positif : rc=0 si et seulement si le nombre "
                             "de jetons non resolus vaut exactement ce nombre ET "
                             "qu'aucun jeton nouveau n'est apparu hors baseline.")
    parser.add_argument("--write-baseline", action="store_true",
                        help="Ecrit la baseline (l'etat courant) et sort.")
    parser.add_argument("--baseline", default=None,
                        help="Chemin de la baseline (defaut : scripts/tests/baseline_cited_paths.json).")
    parser.add_argument("--base", help="Comparer le HEAD suivi à son ancêtre commun avec cette base.")
    parser.add_argument("--head", help="Tête Git à comparer en mode --base (défaut : HEAD).")
    parser.add_argument("--json", action="store_true",
                        help="Sortie machine (JSON).")
    args = parser.parse_args(argv)

    if args.head is not None and args.base is None:
        parser.error("--head exige --base")
    if args.base is not None and args.write_baseline:
        parser.error("--write-baseline exige un inventaire complet")
    root = Path(args.repo_root).resolve()
    try:
        if args.base is None:
            resultat = scan(root)
        else:
            resultat, donnees_base = DIFF.scan_diff(
                root, args.base, args.head or "HEAD", _scan_revision, CITED_EXTENSIONS)
    except (InstrumentError, DIFF.ErreurGit) as exc:
        # Un scan qui n'a rien lu n'est pas un verdict « sain » : c'est une
        # panne de l'instrument, et elle se dit par un exit dedie.
        print(f"instrument : {exc}", file=sys.stderr)
        return 2

    chemin_base = Path(args.baseline) if args.baseline else baseline_path(root)

    if args.write_baseline:
        ecrire_baseline(resultat, chemin_base)
        if not args.json:
            print(f"baseline ecrite : {chemin_base} "
                  f"({len(resultat.non_resolus)} jetons non resolus)")
        else:
            print(json.dumps({"baseline": str(chemin_base),
                              "non_resolus": len(resultat.non_resolus)},
                             ensure_ascii=False))
        return 0

    if args.base is not None and args.baseline is None:
        try:
            connus = _cles_baseline(json.loads(donnees_base)) if donnees_base is not None else set()
        except (ValueError, TypeError, KeyError, AttributeError) as exc:
            print(f"instrument : baseline Git illisible : {exc}", file=sys.stderr)
            return 2
    else:
        connus = lire_baseline(chemin_base)
    nouveaux = [j for j in resultat.non_resolus if j.cle not in connus]
    # Sans baseline, il n'y a rien contre quoi comparer : le compte est
    # alors la seule preuve, et le controle positif garde son sens. Avec une
    # baseline, un jeton nouveau est une regression, meme si un jeton
    # disparu compense le compte.
    baseline_lu = (donnees_base is not None if args.base is not None and args.baseline is None
                   else chemin_base.exists())

    if args.json:
        print(json.dumps({
            "occurrences": resultat.occurrences,
            "fichiers": resultat.fichiers,
            "non_resolus": len(resultat.non_resolus),
            "nouveaux": len(nouveaux),
            "par_surface": resultat.par_surface(),
            "excusations": resultat.excuses,
            "preselection": resultat.preselection,
            "jetons": [{"source": j.source, "line": j.line, "surface": j.surface,
                        "target": j.target} for j in nouveaux],
        }, indent=2, ensure_ascii=False))
    else:
        print(_formater(resultat, nouveaux, args.expect_broken))

    if args.expect_broken is not None:
        # Le CARDINAL seul n'est pas une preuve : un jeton nouveau compense
        # un jeton disparu et le compte total reste le meme. Le controle
        # positif ne vaut donc que si le compte est bon ET qu'aucun jeton
        # nouveau n'est apparu.
        if baseline_lu and nouveaux:
            return 1
        return 0 if len(resultat.non_resolus) == args.expect_broken else 1
    return 1 if nouveaux else 0


if __name__ == "__main__":
    raise SystemExit(main())
