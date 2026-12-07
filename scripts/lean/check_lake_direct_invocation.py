"""Garde CI (#15666, tranche T4) : refuser toute NOUVELLE invocation directe
de ``lake build`` / ``lake env lean`` dans du code d'orchestration Python,
hors allowlist documentee.

L'organe canonique d'execution Lean est ``scripts/lean/lean_exec.py`` (epic
#15666) : admission machine-wide fail-closed (T1, #15841), budget
min-des-sources (T2, #16098), backend epingle par lake (T3, #16160). Toute
voie directe re-introduit le defaut fondateur de l'incident 2026-09-12 --
pres de 30 processus ``lean.exe`` a 95 % du CPU, machine etouffee, DriveFS
et Claudish arretes -- parce qu'elle echappe au budget commun.

Detection AST, pas grep : une invocation directe est un appel
``subprocess.run`` / ``Popen`` / ``check_output`` / ``check_call`` /
``os.system`` (ou variante par shell interpose ``sh``/``bash``/``wsl``) dont
un argument positionnel CONSTANT commence par les jetons ``lake build`` ou
``lake env lean``. Les docstrings et commentaires ne comptent pas : l'AST ne
les visite jamais comme arguments d'appel -- c'est tout l'interet de la
methode face aux dizaines de mentions de ``lake build`` en prose.

L'allowlist ``scripts/lean/lake_direct_allowlist.json`` documente la dette de
migration (chemin POSIX -> raison). Le garde ne rougit QUE les violations
hors allowlist : les entrees liste'es peuvent etre migrees tranquillement,
retrait de l'entree au moment du rebus -- une entree devenue sterile est
signalee en WARNING (ratchet descendant), jamais en silence.

Exemption « conducteur d'organe » : un fichier qui invoque l'organe
(import ``lean_exec`` ou chemin ``... / "lean_exec.py"``) peut nommer sa
commande de charge en payload argparse (``add_argument(...,
default=["lake", "build"])``) -- la commande est CONFIEE au budget commun,
pas lancee directement (``validate_bounded_load.py``, T5a). L'exemption est
chirurgicale : elle ne couvre que les payloads ``add_argument``, jamais les
formes 1 (appel de lancement) ni 3 (fragment), et jamais un fichier sans
invocation de l'organe dans le fichier.

Calibration assumee (menace = reintroduction ACCIDENTELLE, classe de
l'incident 2026-09-12) : les imports aliases (``from subprocess import run
as r``), le mot-cle ``args=`` et le drapeau avant sous-commande (``lake
-Kjobs=N build``) echappent aux trois formes -- un adversaire determine les
contourne, un copier-coller accidentel non.

Verdict : exit 0 si toute violation est allowlistee, exit 1 si au moins une
ne l'est pas, exit 2 sur erreur d'usage.
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
ALLOWLIST_PATH = Path(__file__).resolve().parent / "lake_direct_allowlist.json"

# L'organe lui-meme construit et lance ``lake build`` (insertion ``-Kjobs=N``) :
# c'est sa raison d'etre, pas une dette.
SELF_EXEMPT = {"scripts/lean/lean_exec.py"}

LAUNCH_ATTRS = {"run", "Popen", "check_output", "check_call", "system"}
SHELL_PREFIXES = {"sh", "bash", "wsl", "wsl.exe", "cmd", "cmd.exe"}


def _leading_tokens(text: str, n: int) -> list[str]:
    return text.split()[:n]


def _is_direct_lake(text: str) -> tuple[bool, str]:
    """Vrai si la chaine commence par ``lake build`` / ``lake env lean``."""
    tokens = _leading_tokens(text, 3)
    if not tokens or tokens[0] != "lake":
        return False, ""
    if len(tokens) >= 2 and tokens[1] == "build":
        return True, "lake build"
    if len(tokens) >= 3 and tokens[1:3] == ["env", "lean"]:
        return True, "lake env lean"
    return False, ""


def _constants_of(node: ast.expr, depth: int = 0) -> list[str]:
    """Constantes str d'une expression d'argument (str nue, liste, f-string)."""
    if depth > 2:
        return []
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return [node.value]
    if isinstance(node, (ast.List, ast.Tuple)):
        out: list[str] = []
        for elt in node.elts:
            out.extend(_constants_of(elt, depth + 1))
        return out
    if isinstance(node, ast.JoinedStr):
        # f"lake build {target}" : le prefixe literal suffit a trancher.
        return [v.value for v in node.values
                if isinstance(v, ast.Constant) and isinstance(v.value, str)]
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
        return _constants_of(node.left, depth + 1)
    return []


def _launch_like(func: ast.expr) -> bool:
    if isinstance(func, ast.Attribute):
        return func.attr in LAUNCH_ATTRS
    if isinstance(func, ast.Name):
        return func.id in {"system", "Popen", "run", "check_output", "check_call"}
    return False


def _command_prefix(func_name: str, tokens: list[str]) -> bool:
    """Vrai si les jetons forment un lancement de lake, direct ou via shell."""
    if not tokens:
        return False
    if tokens[0] in SHELL_PREFIXES:
        return any(_is_direct_lake(t)[0] for t in tokens)
    return _is_direct_lake(" ".join(tokens))[0]


def _is_test_path(rel: str) -> bool:
    """Tests = fixtures et mocks de lake, pas du code d'orchestration.

    Les ``test_*.py`` construisent des commandes lake factices pour exercer
    les organes : les compter fabriquerait une allowlist dominee par du
    bruit mock alors que l'epic vise les voies qui ETTOUFFENT la machine.
    ``--include-tests`` rouvre le scan pour les audits ponctuels.
    """
    base = rel.rsplit("/", 1)[-1]
    return base.startswith("test_") or "/tests/" in f"/{rel}"


# Fragment de commande dans les parties LITTERALES d'une f-string ou d'une
# concatenation. Pour ne pas attraper la PROSE (message « lake build failed
# (exit …) »), le jeton ne compte qu'en POSITION DE COMMANDE : debut de
# chaine, apres « && », « ; » ou « | » -- les vrai fragments observes
# (f"cd {p} && lake {args}", "… ; lake build …") y passent, les messages
# d'erreur en francais non.
_LAKE_FRAGMENT = re.compile(
    r"(?:\A|&&\s|;\s|\|\s)lake(?:\.exe)?\s+(?:build|env)(?![\w])"
)
_BARE_LAKE_TOKEN = {"lake", "lake.exe"}


def _lake_holder_names(tree: ast.AST) -> set[str]:
    """Noms lies a un executable ``lake``, resolu une fois puis reutilise.

    Deux voies, toutes deux mesurees : ``shutil.which("lake")`` (la sonde de
    toolchain) et un appel a un helper dont le NOM porte ``lake``
    (``lake = _find_lake()``). Cette seconde voie est celle reellement ecrite
    dans ``lean_notebook_utils.py``.

    Pourquoi ce detecteur existe (mesure du 2026-10-09, #15666 case 1) : les
    formes 1 et 2 ne lisent que des **litteraux**, donc les deux voies natives
    de ``lean_notebook_utils.py`` (``[lake] + args.split()`` L239,
    ``[lake, "env", "lean", str(tmp_path)]`` L291) etaient **invisibles** --
    le garde y voyait 1 invocation directe sur 3. Un motif de detection se
    valide par ses **faux negatifs** : celui-la rendait un chiffre plus petit
    et plus propre, jamais une erreur, et le cliquet n'aurait pas vu une
    migration partielle laissant une voie native derriere elle.
    """
    names: set[str] = set()
    for node in ast.walk(tree):
        value = None
        targets: list[ast.expr] = []
        if isinstance(node, ast.Assign):
            value, targets = node.value, list(node.targets)
        elif isinstance(node, ast.AnnAssign) and node.value is not None:
            value, targets = node.value, [node.target]
        if value is None:
            continue
        hit = False
        if isinstance(value, ast.Call):
            fn = value.func
            fname = (fn.attr if isinstance(fn, ast.Attribute)
                     else fn.id if isinstance(fn, ast.Name) else "")
            if fname == "which":
                hit = any(
                    isinstance(a, ast.Constant) and isinstance(a.value, str)
                    and a.value in _BARE_LAKE_TOKEN
                    for a in value.args
                )
            elif "lake" in fname.lower():
                hit = True
        elif (isinstance(value, ast.Constant)
                and isinstance(value.value, str)
                and value.value in _BARE_LAKE_TOKEN):
            hit = True
        if hit:
            names.update(t.id for t in targets if isinstance(t, ast.Name))
    return names


def _concat_constants(node: ast.expr, depth: int = 0) -> str:
    """Parties litterales d'une concatenation (additions de chaines)."""
    if depth > 6:
        return ""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        return _concat_constants(node.left, depth + 1) + _concat_constants(
            node.right, depth + 1)
    if isinstance(node, ast.JoinedStr):
        return "".join(v.value for v in node.values
                       if isinstance(v, ast.Constant)
                       and isinstance(v.value, str))
    return ""


def _non_command_list_ids(tree: ast.AST) -> set[int]:
    """Ids des List/Tuple qui NOMMENT des outils sans jamais les lancer.

    Trois contextes non-commande : comparé par ``in`` / ``not in``
    (``cmd in ["elan", "lean", "lake", "repl"]``), itéré par un ``for``
    (``for tool in ["lake", "lean"]:`` suivi d'un ``which``), générateur de
    compréhension. La liste y énumère des executables a PROBER, elle n'est
    pas un argv.
    """
    ids: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Compare):
            for comp in node.comparators:
                if isinstance(comp, (ast.List, ast.Tuple)):
                    ids.add(id(comp))
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            if isinstance(node.iter, (ast.List, ast.Tuple)):
                ids.add(id(node.iter))
        elif isinstance(node, ast.comprehension):
            if isinstance(node.iter, (ast.List, ast.Tuple)):
                ids.add(id(node.iter))
    return ids


def _organ_driver(tree: ast.AST) -> bool:
    """Vrai si le fichier invoque l'organe canonique (import ou chemin).

    Un conducteur de l'organe (``import lean_exec`` ou construction du
    chemin ``... / "lean_exec.py"``) confie ses commandes lake au budget
    commun : ses payloads argparse decrivent CE que l'organe lancera, pas
    une voie directe.
    """
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            if any(a.name == "lean_exec" or a.name.endswith(".lean_exec")
                   for a in node.names):
                return True
        elif isinstance(node, ast.ImportFrom):
            if (node.module == "lean_exec"
                    or (node.module or "").endswith(".lean_exec")):
                return True
        elif (isinstance(node, ast.Constant) and isinstance(node.value, str)
                and node.value.endswith("lean_exec.py")):
            return True
    return False


def _argparse_payload_list_ids(tree: ast.AST) -> set[int]:
    """Ids des List/Tuple arguments d'un ``add_argument`` (payload CLI).

    ``parser.add_argument("--cmd", default=["lake", "build"])`` nomme la
    commande que l'APPELANT choisit : ce n'est un argv que dans les mains
    de celui qui le lance -- l'organe, si le fichier est conducteur.
    """
    ids: set[int] = set()
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        func = node.func
        name = (func.attr if isinstance(func, ast.Attribute)
                else func.id if isinstance(func, ast.Name) else "")
        if name != "add_argument":
            continue
        for arg in list(node.args) + [kw.value for kw in node.keywords]:
            if isinstance(arg, (ast.List, ast.Tuple)):
                ids.add(id(arg))
    return ids


def _confined_sink_names(tree: ast.AST) -> set[str]:
    """Noms des fonctions LOCALES qui atteignent l'organe par appel.

    Une fonction qui construit le chemin de l'organe (Constant finissant
    par ``lean_exec.py``, meme marqueur que ``_organ_driver``) -- ou qui
    appelle une fonction locale qui le fait (fermeture par point fixe,
    ex. ``_organ_run`` -> ``_find_lean_exec``) -- confie ses commandes au
    budget commun : les listes qu'on lui passe sont des PAYLOADS decrivant
    ce que l'organe lancera, pas des argv executes ici.

    Le marqueur est la Constant, jamais le nom de fonction : definir une
    fausse fonction ``_organ_run`` sans referencer l'organe n'exonere rien.
    """
    funcs: dict[str, set[str]] = {}
    for node in ast.walk(tree):
        if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        calls: set[str] = set()
        refs_organ = False
        for sub in ast.walk(node):
            if (isinstance(sub, ast.Constant) and isinstance(sub.value, str)
                    and sub.value.endswith("lean_exec.py")):
                refs_organ = True
            elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
                calls.add(sub.func.id)
        if refs_organ:
            calls.add("*organ*")  # sentinelle : atteint l'organe directement
        funcs[node.name] = calls

    sinks: set[str] = set()
    changed = True
    while changed and len(sinks) < len(funcs) + 1:
        changed = False
        for name, calls in funcs.items():
            if name in sinks:
                continue
            if "*organ*" in calls or (calls & sinks):
                sinks.add(name)
                changed = True
    sinks.discard("*organ*")
    return sinks


def _confined_payload_list_ids(tree: ast.AST,
                               sink_names: set[str]) -> set[int]:
    """Ids des List/Tuple passes a un sink confiné (payload pour l'organe).

    Couvre l'argument direct (``_organ_run(proj, ["lake", "build"])``) et la
    tete de concatenation (``_organ_run(proj, ["lake"] + args.split())``) :
    dans les deux cas le jeton ``lake`` decrit la commande que L'ORGANE
    lancera, pas un processus spawn par ce fichier.
    """
    if not sink_names:
        return set()
    ids: set[int] = set()
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        name = (node.func.id if isinstance(node.func, ast.Name) else "")
        if name not in sink_names:
            continue
        for arg in list(node.args) + [kw.value for kw in node.keywords]:
            targets = [arg]
            if isinstance(arg, ast.BinOp) and isinstance(arg.op, ast.Add):
                targets = [arg.left, arg.right]
            for t in targets:
                if isinstance(t, (ast.List, ast.Tuple)):
                    ids.add(id(t))
    return ids


def scan_file(path: Path) -> list[tuple[int, str, str]]:
    """Retourne [(ligne, forme, extrait)] des invocations directes du fichier."""
    try:
        tree = ast.parse(path.read_text(encoding="utf-8", errors="replace"))
    except SyntaxError:
        return []
    findings: list[tuple[int, str, str]] = []
    non_command_ids = _non_command_list_ids(tree)
    holder_names = _lake_holder_names(tree)
    exempt_ids = non_command_ids
    if _organ_driver(tree):
        exempt_ids |= _argparse_payload_list_ids(tree)
        exempt_ids |= _confined_payload_list_ids(
            tree, _confined_sink_names(tree))
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and _launch_like(node.func):
            constants: list[str] = []
            for arg in node.args[:4]:
                constants.extend(_constants_of(arg))
            joined = " ".join(c.strip() for c in constants if c.strip())
            hit, form = _is_direct_lake(joined)
            if not hit:
                hit = _command_prefix("", constants)
                form = "lake build/env lean"
            if hit:
                findings.append((node.lineno, form, joined[:90]))
            continue
        # Forme 2 : jeton de commande exact dans un literal de liste (ex.
        # ``["lake", *extra_args]``, ``["wsl", ..., "lake", ...]``) ou en
        # join de chemin (``elan_bin / "lake.exe"``). Les strings nus hors
        # de ces contextes (``shutil.which("lake")``, cles de dict, prose)
        # ne comptent PAS : un jeton seul n'est une commande que structuree.
        if isinstance(node, (ast.List, ast.Tuple)):
            if id(node) in exempt_ids:
                continue
            for elt in node.elts:
                if (isinstance(elt, ast.Constant)
                        and isinstance(elt.value, str)
                        and elt.value in _BARE_LAKE_TOKEN):
                    findings.append((node.lineno, "jeton lake",
                                     f"[{elt.value}, ...]"))
                    break
            else:
                # Forme 2bis : meme commande, executable tenu dans une
                # VARIABLE resolue une fois (cf `_lake_holder_names`). Seule
                # la tete de liste compte -- c'est la position de commande,
                # comme pour la forme 2 dont elle est le pendant.
                if (node.elts and isinstance(node.elts[0], ast.Name)
                        and node.elts[0].id in holder_names):
                    findings.append((node.lineno, "jeton lake (variable)",
                                     f"[{node.elts[0].id}, ...]"))
            continue
        if (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
                and isinstance(node.right, ast.Constant)
                and node.right.value in _BARE_LAKE_TOKEN):
            findings.append((node.lineno, "jeton lake",
                             f"... / {node.right.value!r}"))
            continue
        # Forme 3 : f-string / concatenation dont les parties litterales
        # forment un fragment de commande lake (ex. f"cd {p} && lake {args}").
        if isinstance(node, (ast.JoinedStr, ast.BinOp)):
            joined = _concat_constants(node)
            # Signal shell requis dans la meme litterale : les messages de
            # prose (« lake build failed (exit …) ») ne portent ni && ni ;
            # ni redirection, les vrais fragments de commande si.
            shellish = any(sig in joined for sig in
                           ("&&", ";", "|", "2>", "cd ", "$", "~"))
            if joined and shellish and _LAKE_FRAGMENT.search(joined):
                findings.append((node.lineno, "fragment f-string",
                                 joined.strip()[:90]))
    # Dedupe par ligne : un ``subprocess.run(["lake", "build"])`` declenche
    # la forme 1 (appel) ET la forme 2 (liste) au meme endroit -- ast.walk
    # etant BFS, l'appel est visite avant sa liste enfant, donc la forme la
    # plus specifique gagne.
    seen_lines: set[int] = set()
    unique: list[tuple[int, str, str]] = []
    for lineno, form, excerpt in findings:
        if lineno not in seen_lines:
            seen_lines.add(lineno)
            unique.append((lineno, form, excerpt))
    return unique


def tracked_python_files() -> list[Path]:
    out = subprocess.run(
        ["git", "-c", "core.quotePath=false", "ls-files", "*.py"],
        cwd=REPO_ROOT, capture_output=True, text=True, check=True,
        encoding="utf-8", errors="replace",
    ).stdout.splitlines()
    return [REPO_ROOT / p for p in out if p]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", help="fichiers ou dossiers a scanner")
    parser.add_argument("--all", action="store_true",
                        help="scanner tous les fichiers Python tracks du depot")
    parser.add_argument("--list", action="store_true",
                        help="lister les violations sans verdict (bootstrap)")
    parser.add_argument("--check", action="store_true",
                        help="comparer a l'allowlist et echouer hors allowlist")
    parser.add_argument("--include-tests", action="store_true",
                        help="scanner aussi les test_*.py (mocks lake inclus)")
    args = parser.parse_args(argv)

    if args.all or not args.paths:
        files = tracked_python_files()
    else:
        files = []
        for p in args.paths:
            pp = Path(p)
            if pp.is_dir():
                files.extend(pp.rglob("*.py"))
            elif pp.suffix == ".py":
                files.append(pp)

    try:
        allowlist: dict[str, str] = json.loads(ALLOWLIST_PATH.read_text("utf-8"))
    except (OSError, json.JSONDecodeError) as e:
        print(f"allowlist illisible ({ALLOWLIST_PATH.name}): {e}", file=sys.stderr)
        return 2

    violations: dict[str, list[tuple[int, str, str]]] = {}
    for f in files:
        rel = f.relative_to(REPO_ROOT).as_posix() if f.is_relative_to(REPO_ROOT) else f.as_posix()
        if rel in SELF_EXEMPT:
            continue
        if not args.include_tests and _is_test_path(rel):
            continue
        found = scan_file(f)
        if found:
            violations[rel] = found

    for rel in sorted(violations):
        for lineno, form, excerpt in violations[rel]:
            marker = "ALLOWED" if rel in allowlist else "DIRECT "
            print(f"{marker}  {rel}:{lineno}  [{form}]  {excerpt}")

    if args.list:
        return 0

    new = [rel for rel in violations if rel not in allowlist]
    stale = [rel for rel in allowlist
             if rel not in violations and rel not in SELF_EXEMPT]
    for rel in stale:
        print(f"STALE   {rel}  (allowlistee sans violation : migrer puis "
              f"retirer l'entree)")

    if new:
        print(f"\nVERDICT: FAIL -- {len(new)} fichier(s) hors allowlist avec "
              f"invocation directe de lake : {', '.join(sorted(new))}")
        print("Migrer vers scripts/lean/lean_exec.py (organe canonique, "
              "#15666) ou documenter l'entree dans "
              "scripts/lean/lake_direct_allowlist.json.")
        return 1

    print(f"\nVERDICT: OK -- {len(violations)} fichier(s) en dette, tous "
          f"allowlistes ; {len(stale)} entree(s) stale(s).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
