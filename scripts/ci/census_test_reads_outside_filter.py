#!/usr/bin/env python3
"""Recense les lectures de fichiers hors du filtre `paths:` de la jambe qui collecte le test.

Angle mort mesure (issue #31204, volet b) : une PR qui ne touche QUE le
fichier lu par un test ne declenche pas la jambe `Scripts Tests` qui collecte
ce test -> le test ne tourne pas sur la PR qui le casse, et le defaut n'est
vu qu'au push sur `main` (incident #31040 : `main` rouge 3 h 47).

Le filtre de la jambe est un `pull_request.paths:` ; l'organe mesure, pour
chaque test collecte, les fichiers du depot que le test lit, et signale
ceux qu'aucun motif du filtre ne couvre.

Sortie :
  - `--json` : rapport structure ;
  - `--baseline <fichier>` : les angles morts connus sont tolieres, un angle
    mort **neuf** est rouge (cliquet, meme forme que le ratchet d'inventaire
    de #25366) ;
  - `--write-baseline <fichier>` : ecrit la baseline mesuree.

Limite assumee : `census()` ne releve que les **litteraux** de chemin (une
regex sur le source du test). Les lectures **construites** (`Path(x) /
"data.yaml"`, f-strings, `os.path.join`) sont invisibles pour la regex :
le recensement est un **plancher**, pas une borne. Un angle mort neuf
construit dynamiquement passe donc sous le cliquet -- l'angle mort le plus
silencieux reste donc celui que la CI laisse passer. Le ratchet garantit
que la dette **mesuree** ne grossit pas, pas que la dette est nulle.

Exclusion mesuree (#34920) : un membre droit **purement litteral** d'un
`==` d'`assert` est une valeur ATTENDUE (fixture sous `tmp_path`), pas
une lecture -- `_expected_rhs_ranges` le soustrait (decision AST : un
appel, un nom ou un acces a droite du `==` reste une lecture mesuree).
Le membre gauche d'un `assert` et les comparaisons hors `assert`
restent mesures.

Mesure sans checkout : `git ls-tree` + `git grep` sur un tree-ish (le ref
par defaut est `HEAD`).

Usage :
  python scripts/ci/census_test_reads_outside_filter.py
  python scripts/ci/census_test_reads_outside_filter.py --ref origin/main --json
  python scripts/ci/census_test_reads_outside_filter.py --write-baseline x.json
"""
from __future__ import annotations

import argparse
import ast
import json
import re
import subprocess
from pathlib import Path

WORKFLOW = ".github/workflows/scripts-tests.yml"

#: Prefixes de repertoires qui designent un chemin relatif a la RACINE du
#: depot. Un litteral qui n'en porte pas est resolu par rapport au dossier du
#: test (les deux lectures sont mesurees quand les deux resolutions
#: existent : le litteral seul ne dit pas laquelle est la bonne).
ROOT_PREFIXES = (
    "docs/", "scripts/", "tests/", "slides/", "dotnet/",
    "MyIA.AI.Notebooks/", ".github/", ".claude/", "tools/",
    "configurations/", "docker-configurations/",
)

#: Extension d'un litteral de chemin de fichier dans le source d'un test.
LITERAL_RE = re.compile(
    r"""['"]([A-Za-z0-9_./\-]{4,200}\.(?:md|markdown|yaml|yml|json|tsv|csv|txt|py|ipynb|cs|lean|sh|ini|toml))['"]"""
)

#: Un fichier de test : `test_*.py` ou `*_test.py`.
def _is_test_file(path: str) -> bool:
    base = path.rsplit("/", 1)[-1]
    return (base.startswith("test_") and base.endswith(".py")) or base.endswith("_test.py")


def _run_git(repo_root: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(repo_root), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} a echoue (rc={proc.returncode}) : {proc.stderr.strip()[:300]}"
        )
    return proc.stdout


def parse_workflow_filter(text: str) -> list[str]:
    """Les motifs `paths:` du bloc `pull_request:` du workflow de la jambe."""
    patterns: list[str] = []
    in_pr = False
    in_paths = False
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("pull_request:"):
            in_pr = True
            in_paths = False
            continue
        if in_pr and re.match(r"^\s{2}\w[\w-]*:", line):
            if not stripped.startswith("paths:"):
                in_pr = False
                in_paths = False
            continue
        if in_pr and stripped.startswith("paths:"):
            in_paths = True
            continue
        if in_paths:
            if stripped.startswith("- "):
                patterns.append(stripped[2:].strip().strip("'\""))
            elif stripped and not stripped.startswith("#"):
                in_paths = False
    return patterns


def parse_pytest_targets(text: str) -> list[str]:
    """Les cibles du bloc pytest litteral (dossiers et fichiers)."""
    targets: list[str] = []
    in_block = False
    for line in text.splitlines():
        stripped = line.strip()
        if re.match(r"^pytest\s*\\?$", stripped) or stripped == "pytest \\":
            in_block = True
            continue
        if in_block:
            if stripped.startswith("-n ") or stripped.startswith("-"):
                break
            if stripped.endswith("\\"):
                cand = stripped[:-1].strip()
                if cand and not cand.startswith("-"):
                    targets.append(cand)
                continue
            break
    return targets


def _glob_regex(pattern: str) -> str:
    """Traduit un motif `paths:` GitHub en expression reguliere.

    Les regles sont celles de la fiche officielle des motifs de filtre
    (verifiees le 2026-12-15) :
      - `*` : zero ou plus caracteres, **sans** `/` ;
      - `**` : zero ou plus caracteres, `/` compris ;
      - `**/` : zero ou plus repertoires ;
      - `?` : zero ou un du caractere precedent ;
      - `[...]` : un caractere alphanumerique de la liste ou d'un intervalle.

    `fnmatch` ne convient pas : il traduit `*` en `.*` (donc `*` TRAVERSE
    `/`, la ou GitHub ne le fait pas) et il est insensible a la casse sous
    Windows. Les deux ecarts sont dans le meme sens que l'angle mort qu'on
    cherche a voir : une couverture trop large **masque** un angle mort.
    """
    out: list[str] = []
    i = 0
    n = len(pattern)
    while i < n:
        if pattern.startswith("**/", i):
            out.append(r"(?:[^/]+/)*")
            i += 3
            continue
        if pattern.startswith("**", i):
            out.append(r".*")
            i += 2
            continue
        ch = pattern[i]
        if ch == "*":
            out.append(r"[^/]*")
            i += 1
            continue
        if ch == "?":
            # « zero or one of the preceding character » : le caractere
            # precedent devient optionnel.
            if out:
                out[-1] = f"(?:{out[-1]})?"
            i += 1
            continue
        if ch == "[":
            end = pattern.find("]", i + 1)
            if end != -1:
                classe = pattern[i + 1:end]
                if classe.startswith("!"):
                    classe = "^" + classe[1:]
                out.append(f"[{classe}]")
                i = end + 1
                continue
            out.append(re.escape(ch))
            i += 1
            continue
        out.append(re.escape(ch))
        i += 1
    return "".join(out)


def covered(path: str, patterns: list[str]) -> bool:
    """Un motif du filtre couvre-t-il ce chemin ?

    Semantique GitHub :
      - un motif **avec** `/` est relatif a la racine du depot ;
      - un motif **sans** `/` (« `pytest.ini` ») porte sur le NOM du
        fichier, a **tout** niveau ;
      - un motif prefixe par `!` **annule** les motifs positifs qui le
        precedent (le dernier motif qui porte sur le chemin decide).
    """
    result = False
    for pat in patterns:
        negation = pat.startswith("!")
        motif = pat[1:] if negation else pat
        if not motif:
            continue
        if "/" not in motif:
            cible = path.rsplit("/", 1)[-1]
        else:
            cible = path
        if re.fullmatch(_glob_regex(motif), cible):
            result = not negation
    return result


def _resolve(literal: str, test_path: str, known: set[str]) -> list[tuple[str, str]]:
    """Les lectures candidates d'un litteral : (chemin, resolution).

    - `racine` : le litterat designe un chemin depuis la racine du depot ;
    - `dossier` : le litteral designe un fichier voisin du test.

    Les DEUX resolutions sont mesurees quand elles existent : le litteral
    seul ne permet pas de choisir, et le geste (couvrir le chemin dans le
    filtre) est le meme dans les deux cas.
    """
    lit = literal.replace("\\", "/")
    if lit.startswith("./"):
        lit = lit[2:]
    out: list[tuple[str, str]] = []
    if lit.startswith(ROOT_PREFIXES) and lit in known:
        out.append((lit, "racine"))
    folder = test_path.rsplit("/", 1)[0] if "/" in test_path else ""
    if folder:
        cand = f"{folder}/{lit}"
        if cand in known and cand != lit:
            out.append((cand, "dossier"))
    return out


def _is_pure_literal(node: ast.AST) -> bool:
    """Vrai si le noeud ne depend d'aucune valeur lue ni appelee.

    Seuls les litteraux nus et leurs compositions (conteneurs, operations
    unaires/binaires sur litteraux) comptent : un `ast.Call`, un `ast.Name`,
    un `ast.Attribute` ou un `ast.Subscript` a droite du `==` est une
    lecture ou une evaluation, jamais une valeur attendue. C'est la
    frontiere qui empeche `assert attendu == json.load(open("docs/x.md"))`
    de faire disparaitre la lecture (P2-1 de la review de #35033).
    """
    if isinstance(node, ast.Constant):
        return True
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        return all(_is_pure_literal(elt) for elt in node.elts)
    if isinstance(node, ast.Dict):
        return all(
            (key is None or _is_pure_literal(key)) and _is_pure_literal(value)
            for key, value in zip(node.keys, node.values)
        )
    if isinstance(node, ast.UnaryOp) and isinstance(
        node.op, (ast.USub, ast.UAdd, ast.Not, ast.Invert)
    ):
        return _is_pure_literal(node.operand)
    if isinstance(node, ast.BinOp):
        return _is_pure_literal(node.left) and _is_pure_literal(node.right)
    return False


def _char_offset(line: str, byte_offset: int) -> int:
    """Decale un offset octet (ast) en offset de caractere sur la ligne."""
    return len(line.encode("utf-8")[:byte_offset].decode("utf-8", errors="ignore"))


def _expected_rhs_ranges(lines: list[str]) -> list[list[tuple[int, int]]]:
    """Plages des valeurs attendues a droite d'un `==` dans un `assert`.

    Un litteral de chemin a droite du `==` d'une assertion est une valeur
    ATTENDUE (fixture sous `tmp_path`, arbre synthetique) : le test le
    compare, il ne le lit pas. Le signaler comme angle mort est un faux
    positif -- mesure #34920 / #34750 : `test_un_generateur_declare_...`
    dans `test_check_python_orphans.py` comparait les chemins d'un arbre
    synthetique ; contourne par une f-string, au lieu d'etre corrige ici.

    La decision est structurelle (AST), pas positionnelle : seul un membre
    droit **purement litteral** est soustrait. Un appel, un nom ou un
    acces a droite du `==` (`assert attendu == Path("x").read_text()`)
    reste mesure, comme le membre gauche d'un `assert` et les
    comparaisons hors `assert`. Les crochets dans les chaines ou les
    commentaires ne comptent plus : l'AST les ignore par construction.

    Renvoie, par ligne, les intervalles `[debut, fin)` a ignorer. Source
    non parsable : rien n'est ignore (repli du cote de la detection).
    """
    ranges: list[list[tuple[int, int]]] = [[] for _ in lines]
    # Les lignes d'un test sont indentées (corps de fonction) : on retire
    # le préfixe d'indentation commun (calculé ici, pas `textwrap.dedent`)
    # avant de parser, puis on le ré-ajoute aux offsets AST -- `dedent`
    # décale les colonnes par rapport aux lignes d'origine.
    indent = min(
        (len(line) - len(line.lstrip()) for line in lines if line.strip()),
        default=0,
    )
    stripped = [line[indent:] for line in lines]
    try:
        tree = ast.parse("\n".join(stripped))
    except (SyntaxError, ValueError):
        return ranges
    for node in ast.walk(tree):
        if not isinstance(node, ast.Assert):
            continue
        test = node.test
        if not isinstance(test, ast.Compare):
            continue
        for op, comparator in zip(test.ops, test.comparators):
            if not isinstance(op, ast.Eq) or not _is_pure_literal(comparator):
                continue
            start_line = comparator.lineno - 1
            end_line = comparator.end_lineno - 1
            if start_line == end_line:
                ranges[start_line].append((
                    _char_offset(stripped[start_line], comparator.col_offset) + indent,
                    _char_offset(stripped[end_line], comparator.end_col_offset) + indent,
                ))
            else:
                ranges[start_line].append(
                    (_char_offset(stripped[start_line], comparator.col_offset) + indent,
                     len(lines[start_line])))
                for middle in range(start_line + 1, end_line):
                    ranges[middle].append((0, len(lines[middle])))
                ranges[end_line].append(
                    (0, _char_offset(stripped[end_line], comparator.end_col_offset) + indent))
    return ranges


def census(repo_root: Path, ref: str = "HEAD") -> dict:
    """La mesure : angles morts (test, fichier lu) hors filtre."""
    workflow_text = _run_git(repo_root, "show", f"{ref}:{WORKFLOW}")
    patterns = parse_workflow_filter(workflow_text)
    targets = parse_pytest_targets(workflow_text)
    known = set(_run_git(repo_root, "ls-tree", "-r", "--name-only", ref).splitlines())

    # Les cibles du bloc pytest : un repertoire, ou un fichier de test.
    test_dirs: list[str] = []
    file_targets: list[str] = []
    for t in targets:
        t = t.rstrip("/")
        if not t:
            continue
        if t in known:
            file_targets.append(t)
        else:
            test_dirs.append(t)
    grep_paths = test_dirs + file_targets

    raw = ""
    if grep_paths:
        raw = _run_git(
            repo_root, "grep", "-n", "-I", "-E",
            r"""['\"][A-Za-z0-9_./-]{4,200}\.(md|markdown|yaml|yml|json|tsv|csv|txt|py|ipynb|cs|lean|sh|ini|toml)['\"]""",
            ref, "--", *grep_paths,
        )

    # Lignes candidates, groupees par fichier : les plages de valeurs
    # attendues (droite d'un `==` d'assert) se mesurent sur le fichier
    # complet, pas ligne par ligne -- une comparaison multi-lignes ne
    # tient que par l'equilibrage des crochets entre ses lignes.
    hits: dict[str, list[tuple[int, str]]] = {}
    for line in raw.splitlines():
        try:
            _, rest = line.split(":", 1)
            fpath, lno, content = rest.split(":", 2)
            lno = int(lno)
        except ValueError:
            continue
        if fpath.startswith(ref + ":"):
            fpath = fpath[len(ref) + 1:]
        if not _is_test_file(fpath):
            continue
        hits.setdefault(fpath, []).append((lno, content))

    reads: dict[str, set[tuple[str, str]]] = {}
    for fpath, file_hits in hits.items():
        try:
            source_lines = _run_git(repo_root, "show", f"{ref}:{fpath}").splitlines()
        except RuntimeError:
            source_lines = []
        ranges_by_line = _expected_rhs_ranges(source_lines)
        for lno, content in file_hits:
            ignored: list[tuple[int, int]] = []
            if 1 <= lno <= len(source_lines) and source_lines[lno - 1] == content:
                ignored = ranges_by_line[lno - 1]
            for m in LITERAL_RE.finditer(content):
                if any(start <= m.start() < end for start, end in ignored):
                    continue
                for path, resolution in _resolve(m.group(1), fpath, known):
                    reads.setdefault(fpath, set()).add((path, resolution))

    blind = []
    for test, items in sorted(reads.items()):
        for path, resolution in sorted(items):
            if not covered(path, patterns):
                blind.append({"test": test, "path": path, "resolution": resolution})

    return {
        "ref": ref,
        "filter_patterns": len(patterns),
        "pytest_targets": len(targets),
        "reads": sum(len(v) for v in reads.values()),
        "blind_spots": blind,
        "blind_count": len(blind),
    }


def baseline_payload(report: dict) -> dict:
    """La forme de la baseline : la liste des angles morts connus."""
    return {
        "ref": report["ref"],
        "blind_spots": sorted(
            ({"test": b["test"], "path": b["path"], "resolution": b["resolution"]}
             for b in report["blind_spots"]),
            key=lambda b: (b["test"], b["path"]),
        ),
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Recense les fichiers lus par les tests collectes hors du filtre paths:."
    )
    ap.add_argument("--repo-root", type=Path, default=None,
                    help="Racine du depot (defaut : parent de scripts/ci/).")
    ap.add_argument("--ref", default="HEAD",
                    help="tree-ish mesure (defaut : HEAD).")
    ap.add_argument("--json", action="store_true", help="Sortie JSON structuree.")
    ap.add_argument("--baseline", type=Path, default=None,
                    help="Baseline : les angles morts connus sont toleres, un neuf est rouge.")
    ap.add_argument("--write-baseline", type=Path, default=None,
                    help="Ecrit la baseline mesuree et sort.")
    args = ap.parse_args()

    repo_root = (args.repo_root or Path(__file__).resolve().parent.parent.parent).resolve()
    report = census(repo_root, args.ref)

    if args.write_baseline:
        payload = baseline_payload(report)
        args.write_baseline.write_text(
            json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"baseline ecrite : {args.write_baseline} ({payload['blind_spots'] and len(payload['blind_spots']) or 0} angles morts)")
        return 0

    known: set[tuple[str, str, str]] = set()
    if args.baseline:
        data = json.loads(args.baseline.read_text(encoding="utf-8"))
        known = {(b["test"], b["path"], b["resolution"]) for b in data.get("blind_spots", [])}

    new_blind = [b for b in report["blind_spots"]
                 if (b["test"], b["path"], b["resolution"]) not in known]

    if args.json:
        payload = dict(report)
        payload["baseline"] = str(args.baseline) if args.baseline else None
        payload["new_blind_spots"] = new_blind
        payload["new_blind_count"] = len(new_blind)
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"# Recensement des lectures hors filtre — ref {report['ref']}")
        print(f"# filtre : {report['filter_patterns']} motif(s) ; "
              f"cibles pytest : {report['pytest_targets']} ; "
              f"lectures mesurees : {report['reads']}")
        print()
        for b in report["blind_spots"]:
            print(f"  {b['test']} -> {b['path']} ({b['resolution']})")
        print()
        if args.baseline:
            print(f"# angles morts connus : {len(known)} ; "
                  f"angles morts NEUFS : {len(new_blind)}")
            for b in new_blind:
                print(f"  NOUVEAU : {b['test']} -> {b['path']} ({b['resolution']})")

    if args.baseline and new_blind:
        print("::error title=Recensement lectures hors filtre::"
              "Un test collecte lit un fichier que le filtre paths: ne couvre pas : "
              "la PR qui ne touche que ce fichier ne declenchera pas la jambe. "
              "Voir #31204 (volet b).")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
