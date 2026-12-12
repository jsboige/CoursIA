#!/usr/bin/env python3
"""La couche de CLASSIFICATION des carnets (#26364, tranche T7).

``scripts/notebook_tools/generate_catalog.py`` est l'organe : il parle au
disque (le carnet, le document de production, les registres), a git et a la
sortie. Ses decisions de CLASSIFICATION etaient melangees a ces lectures :
la maturité d'un carnet, les cellules qui comptent, les marqueurs
d'exercice et la signature du tampon de production se decidaient au fil de
la lecture.

Ce module ne parle a PERSONNE : il ne lit aucun fichier, n'ecrit aucun
fichier, n'appelle aucun sous-processus, ne consulte ni l'horloge ni le
journal. Il rend des VERDICTS a partir de donnees recues en parametre (le
carnet deja lu, ses cellules, son noyau, le texte du tampon de production
 deja lu) et rend les memes verdicts qu'avant l'extraction, au meme octet.

Ce qui est decide ici :

* les cellules de code qui COMPTENT (parametres injectes par Papermill,
  cellules sans sortie par design, amorces d'exercice C.1) ;
* le nombre de marqueurs ``# TODO`` qui restent a traiter ;
* le niveau de MATURITE d'un carnet (TEMPLATE, PRODUCTION, BETA, ALPHA,
  DRAFT) ;
* la lecture du tampon de PRODUCTION : quelles series sont signees, quels
  carnets le sont, et quelles lignes de decision ne resolvent rien ;
* la SIGNATURE d'un carnet : le tampon couvre-t-il ce chemin precis ?

Ce qui reste dans l'organe : la LECTURE du carnet sur disque, la LECTURE du
document ``production-scope.md``, la LECTURE des registres, la MESURE des
durees et l'assemblage de l'entree de catalogue. L'organe mesure
l'introduction et la conclusion d'un carnet (cette detection vit deja dans le
module de decision de l'analyse, extrait par une tranche anterieure) et les
PASSE ici : ce module ne les mesure pas, il en tire le verdict.

Un module propose, il ne fait pas autorite : il ne rend aucun code de sortie,
n'ecrit aucun fichier et n'imprime aucune ligne.
"""
from __future__ import annotations

import ast
import re

#: Les appels qui AFFICHENT : une cellule dont la seule instruction est un
#: appel a l'un d'eux produit une sortie visible, donc elle compte.
_OUTPUT_FUNCS = frozenset({"print", "display", "pprint", "show", "render"})

#: Les marqueurs d'exercice de la regle C.1, accent-tolerants. La forme C#
#: (``// TODO``) des carnets .NET Interactive est acceptee aussi.
_EXERCISE_MARKERS = (
    "# TODO", "# ETAPE", "# ÉTAPE", "# INDICE",
    "// TODO", "// ETAPE", "// ÉTAPE", "// INDICE",
)

#: Ce qui vaut signature dans la colonne « Verdict » du tampon de production.
#: Fail-CLOSED : tout ce qui n'est pas reconnu laisse la serie NON signee.
#: Une colonne vide -- l'etat actuel des 13 lignes -- ne signe rien, et c'est
#: l'etat correct tant que le user n'a pas repondu.
_PRODUCTION_YES = ("oui", "yes", "o")

_SCOPE_STRATE_RE = re.compile(r"^##\s+Strate\s+([ABC])\b")
_SCOPE_GROUP_RE = re.compile(r"^<!--\s*(\S+)\s*-->$")
_SCOPE_ITEM_RE = re.compile(r"^- \[([ xX])\]\s*`([^`]+)`")


# --- 1. LES CELLULES QUI COMPTENT -------------------------------------------


def is_papermill_injected(cell: dict) -> bool:
    """La cellule est-elle un bloc de parametres injecte par Papermill ?"""
    return "injected-parameters" in cell.get("metadata", {}).get("tags", [])


def is_comment_only_cell(cell: dict) -> bool:
    """La cellule ne contient-elle que des commentaires (aucune instruction) ?"""
    source = "".join(cell.get("source", []))
    if not source.strip():
        return True
    lines = [l.strip() for l in source.split("\n") if l.strip()]
    return all(l.startswith("#") for l in lines)


def is_outputless_by_design(cell: dict) -> bool:
    """La cellule est-elle sans sortie PAR CONCEPTION ?

    Une affectation, une definition de fonction ou de classe, un import, un
    commentaire : ces cellules n'affichent rien dans Jupyter et ne doivent donc
    pas peser sur la maturite d'un carnet.
    """
    source = "".join(cell.get("source", []))
    if not source.strip():
        return True
    lines = [l.strip() for l in source.split("\n") if l.strip()]
    if all(l.startswith("#") for l in lines):
        return True
    # Les magies IPython (%matplotlib, %load_ext, ...) ne sont pas du Python
    # valide et seraient un SyntaxError ; mais elles n'affichent rien et ne
    # doivent donc pas peser sur la classification.
    clean_lines = [l for l in source.split("\n") if not l.strip().startswith("%")]
    clean_source = "\n".join(clean_lines)
    if not clean_source.strip():
        return True  # la cellule ne contenait que des magies
    try:
        tree = ast.parse(clean_source)
        outputless = (
            ast.Assign, ast.AnnAssign,
            ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef,
            ast.Import, ast.ImportFrom,
        )
        # Un appel de configuration (plt.style.use, warnings.filterwarnings,
        # np.set_printoptions, ...) n'affiche rien non plus : il n'a que des
        # effets de bord. print()/display() en revanche AFFICHENT.
        for node in ast.iter_child_nodes(tree):
            if not isinstance(node, outputless):
                if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call):
                    func = node.value.func
                    fname = ""
                    if isinstance(func, ast.Name):
                        fname = func.id
                    elif isinstance(func, ast.Attribute):
                        fname = func.attr
                    if fname not in _OUTPUT_FUNCS:
                        continue  # appel de configuration : pas de sortie attendue
                return False
        return True
    except SyntaxError:
        return False


def is_exercise_stub(cell: dict) -> bool:
    """La cellule est-elle une amorce d'exercice conforme a la regle C.1 ?

    Une amorce porte un marqueur d'exercice (``# TODO``, ``# Etape N``,
    ``# Indice``) ET un patron de stub : ``pass``, ``return None``,
    ``print("Exercice a completer")`` ou ``var = None``.

    Ce n'est pas du travail inacheve : c'est un exercice volontairement laisse
    en blanc, donc deja complet du point de vue pedagogique.
    """
    source = "".join(cell.get("source", []))
    upper = source.upper()
    if not any(m in upper for m in _EXERCISE_MARKERS):
        return False
    lines = [l.strip() for l in source.split("\n")
             if l.strip() and not l.strip().startswith("#")
             and not l.strip().startswith("//")]
    # Une cellule uniquement commenter, porteuse d'un marqueur, est une consigne
    if not lines:
        return True
    last_line = lines[-1]
    # Le commentaire de fin de ligne est retire pour que « pass  # TODO: ... »
    # se lise comme « pass ». Sans risque pour les patrons ci-dessous : aucun
    # de leurs codes ne contient de « # ».
    code_part = last_line.split("#", 1)[0].strip()
    # Patrons C.1 : pass, return None/null, print("Exercice..."), var = None
    if code_part == "pass":
        return True
    if code_part.startswith("return None"):
        return True
    if code_part.startswith("return null"):
        return True
    if 'print("Exercice' in last_line or "print('Exercice" in last_line:
        return True
    if code_part.startswith("print(") and "completer" in last_line.lower():
        return True
    # resultat = None  # TODO : le marqueur a deja ete verifie plus haut
    if code_part.endswith("= None"):
        return True
    # Les amorces C# (« return null; ») peuvent finir sur une accolade : c'est
    # la DERNIERE instruction executable qui fait foi.
    for line in reversed(lines):
        # Les commentaires de fin de ligne Python (#) et C# (//) sont retires
        cp = line
        if "//" in cp:
            cp = cp[:cp.index("//")].strip()
        cp = cp.rstrip(";").strip()
        if cp == "return null":
            return True
        if cp == "}" or cp == "{":
            continue
        if cp:
            break
    return False


def effective_code_cells(code_cells: list) -> list:
    """Les cellules de code qui COMPTENT pour la classification.

    Sont exclues : les parametres injectes par Papermill, les cellules sans
    sortie par design (affectations, definitions, imports, commentaires) et
    les amorces d'exercice C.1. Toutes sont muettes par construction et ne
    doivent donc pas bloquer la promotion en PRODUCTION -- elles sont exclues
    du compte des TODO pour la MEME raison.
    """
    return [
        c for c in code_cells
        if not is_papermill_injected(c)
        and not is_outputless_by_design(c)
        and not is_exercise_stub(c)
    ]


def count_todos(notebook: dict, *, exclude_executed: bool = True) -> int:
    """Le nombre de marqueurs ``# TODO`` qui restent a traiter.

    ``exclude_executed`` (par defaut) ecarte les TODO des cellules executees
    (avec sorties) : ils representent des exercices resolus, pas un travail
    inacheve.

    Les amorces d'exercice C.1 (pass, return None, print("Exercice")) sont
    ecartees aussi : elles sont pedagogiquement completes, pas incompletes.
    """
    count = 0
    for cell in notebook.get("cells", []):
        if cell["cell_type"] == "code":
            if exclude_executed and cell.get("outputs"):
                continue
            if is_exercise_stub(cell):
                continue
            src = "".join(cell.get("source", []))
            count += src.upper().count("# TODO")
    return count


# --- 2. LA MATURITE ---------------------------------------------------------


def decide_maturity(
    notebook: dict,
    code_cells: list,
    kernel: str,
    *,
    is_template: bool = False,
    requires_cloud: bool = False,
    has_intro: bool = False,
    has_conclusion: bool = False,
) -> str:
    """Le niveau de MATURITE d'un carnet.

    Heuristiques (B-2 de #656) :

    * TEMPLATE   -- le nom du fichier porte « template » (insensible a la
      casse) ;
    * PRODUCTION -- noyau defini, toutes les sorties, <= 3 TODO, introduction
      ET conclusion ;
    * BETA       -- sorties presentes, moins de 5 TODO, structure markdown ;
    * ALPHA      -- sorties partielles OU 5 a 10 TODO ;
    * DRAFT      -- aucune sortie OU plus de 10 TODO OU aucune cellule
      markdown.

    ``has_intro`` et ``has_conclusion`` sont MESURES par l'organe (cette
    detection vit dans le module de decision de l'analyse, deja extrait) : ce
    module les recoit et en tire le verdict, il ne les mesure pas.
    """
    # Un gabarit est TEMPLATE, quoi qu'il contienne.
    if is_template:
        return "TEMPLATE"
    cells = notebook.get("cells", [])
    md_cells = [c for c in cells if c["cell_type"] == "markdown"]
    todo_count = count_todos(notebook)

    effective = effective_code_cells(code_cells)
    total_code = len(effective)
    code_with_outputs = sum(1 for c in effective if c.get("outputs"))
    code_without_outputs = total_code - code_with_outputs
    all_have_outputs = total_code > 0 and code_with_outputs == total_code
    # Une cellule sans sortie est toleree : c'est la cellule d'exercice d'un eleve.
    nearly_all_outputs = total_code > 0 and code_without_outputs <= 1
    has_outputs = code_with_outputs > 0

    # Les carnets QC Cloud : aucune penalite de sortie (ils exigent le cloud)
    if requires_cloud and total_code > 0 and not has_outputs:
        has_outputs = True
        nearly_all_outputs = True
        all_have_outputs = True

    # Aucun markdown -> DRAFT
    if not md_cells:
        return "DRAFT"

    # Aucune sortie sur aucune cellule de code -> DRAFT
    if total_code > 0 and not has_outputs:
        return "DRAFT"

    # Plus de 10 TODO -> DRAFT
    if todo_count > 10:
        return "DRAFT"

    # 5 a 10 TODO, ou sorties partielles -> ALPHA
    if 5 <= todo_count <= 10:
        return "ALPHA"
    if total_code > 0 and not nearly_all_outputs:
        return "ALPHA"

    # BETA : sorties presentes, moins de 5 TODO, une structure markdown
    kernel_defined = kernel and kernel != "unknown"
    has_structure = has_intro or has_conclusion or len(md_cells) >= 3

    if has_outputs and todo_count < 5 and has_structure:
        # PRODUCTION : exigences plus strictes (toutes les sorties, <= 3 TODO,
        # introduction ET conclusion). Les TODO restants sont de vrais
        # marqueurs d'etapes : les amorces C.1 sont deja exclues du compte.
        if kernel_defined and all_have_outputs and todo_count <= 3 and has_intro and has_conclusion:
            return "PRODUCTION"
        return "BETA"

    return "ALPHA"


# --- 3. LE TAMPON DE PRODUCTION ----------------------------------------------


def _last_segment(path: str) -> str:
    """Le dernier segment d'un chemin, sans toucher au disque.

    L'equivalent de ``Path(chemin).name`` pour les chemins du document de
    production : le module pur n'a pas le droit d'importer ``pathlib``.
    """
    texte = str(path).rstrip("/")
    tete, sep, queue = texte.rpartition("/")
    return queue if sep else texte


def parse_production_scope(text: str) -> dict:
    """Le tampon de production, lu dans un TEXTE deja lu.

    Rend ``{"signed": set[str], "unresolved": list[str]}`` ou ``signed`` porte
    des chemins de notebook **exacts**, tels qu'ecrits dans la strate A.

    ``unresolved`` nomme les lignes qui signent mais dont la tete de serie ne
    resout aucun groupe : elles ne signent alors RIEN, et l'appelant le dit.
    Une ligne qui signe zero notebook en silence est la panne que ce champ
    existe pour rendre impossible.
    """
    out: dict = {"signed": set(), "unresolved": []}
    strate = group = None
    groups: dict = {}
    rows = []
    for line in text.splitlines():
        s = line.strip()
        m = _SCOPE_STRATE_RE.match(s)
        if m:
            strate, group = m.group(1), None
            continue
        if s.startswith("## "):
            strate, group = None, None
            continue
        m = _SCOPE_GROUP_RE.match(s)
        if m:
            group = m.group(1)
            continue
        m = _SCOPE_ITEM_RE.match(s)
        if m and strate == "A":
            ticked, nb = m.group(1).lower() == "x", m.group(2)
            groups.setdefault(group, []).append(nb)
            # Une case cochee vaut signature par elle-meme : c'est le meme
            # geste, pose notebook par notebook au lieu de serie par serie.
            if ticked:
                out["signed"].add(nb)
            continue
        if s.startswith("|") and not s.startswith("|--"):
            cells = [c.strip() for c in s.strip("|").split("|")]
            if len(cells) == 5 and cells[0].lower() not in ("serie", "série"):
                rows.append(cells)

    for serie, _cours, tete, _n, verdict in rows:
        low = verdict.lower()
        head = low.split("sauf")[0].strip().strip("*` ")
        if head not in _PRODUCTION_YES:
            continue
        base = tete.strip("` ")
        hits = [g for g, paths in groups.items()
                if any(nb.endswith("/" + base) for nb in paths)]
        if len(hits) != 1:
            out["unresolved"].append(
                "%s -- tete de serie %r resout %d groupe(s) de strate A"
                % (serie, base, len(hits))
            )
            continue
        # « oui sauf X » : une exclusion nommee l'emporte toujours sur la
        # signature de sa serie -- l'inverse transformerait une reserve en
        # approbation.
        excluded = []
        if "sauf" in low:
            rest = verdict.split("sauf", 1)[1]
            excluded = [n.strip().strip("`*, ") for n in rest.replace(";", ",").split(",")]
            excluded = [n for n in excluded if n]
        for nb in groups[hits[0]]:
            if any(nb.endswith("/" + n) or _last_segment(nb) == n for n in excluded):
                continue
            out["signed"].add(nb)
    return out


def production_is_signed(scope: dict, notebook_path: str) -> bool:
    """Le tampon couvre-t-il CE notebook ? Comparaison de chemins exacts.

    Le document ecrit ses chemins en separateurs POSIX ; l'appelant peut porter
    des separateurs Windows. La normalisation est la seule tolerance accordee
    -- aucune correspondance approximative, aucun repli sur le nom de fichier
    seul, qui signerait des homonymes d'autres series.
    """
    if not scope or not scope.get("signed"):
        return False
    norm = str(notebook_path).replace("\\", "/").lstrip("./")
    return norm in scope["signed"]
