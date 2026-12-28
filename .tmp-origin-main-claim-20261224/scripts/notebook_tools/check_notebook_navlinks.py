#!/usr/bin/env python3
"""Check broken relative navigation links INSIDE .ipynb notebook markdown cells.

Pourquoi cet outil existe
-------------------------
`scripts/check_docs_links.py` couvre UNIQUEMENT les fichiers markdown
(CLAUDE.md, docs/, .claude/, README.md). Les liens de navigation « precedent /
suivant » qui vivent dans les cellules markdown des notebooks .ipynb
(pattern `**Navigation** : [<< prev](X.ipynb) | [Index](README.md) | [next >>](Y.ipynb)`)
n'ont AUCUN checker. Deux 404 de ce type viennent d'etre fixes a la main
(PR #6801 Search-15-NetworkX-Csharp prev-dir, #6802 App-18b forward-navlink
deplace vers un autre sous-dossier) — il en reste tres probablement d'autres.

Ce tool parse chaque cellule markdown de chaque notebook pedagogique, extrait
les liens relatifs `[txt](target)` (meme regex que check_docs_links.py), resout
la cible RELATIVEMENT au dossier parent du notebook, et signale les cibles
absentes (404).

Comment ca marche
-----------------
- Scope : `MyIA.AI.Notebooks/**/*.ipynb` (sauf _archives, checkpoints, vendores).
- Pour chaque cellule markdown, on cherche `[text](target)` ou target est un
  chemin relatif (pas http/mailto/#anchor/template).
- La cible est resolue relativement au notebook (pas au repo root) — c'est la
  difference cle avec check_docs_links.py, qui scanne des .md au repo root.
- Les ancres `#...` dans un target `foo.ipynb#section` sont depouillees avant
  la resolution (on verifie juste que le fichier existe).
- Read-only : ne touche aucun notebook. Aucun risque de regression.

Modes (convention check_docs_links.py)
---------------------------------------
    python check_notebook_navlinks.py               # scan complet tracked-only (defaut, exit 1 si broken)
    python check_notebook_navlinks.py --baseline    # ecrit scripts/tests/baseline_nb_navlinks.json
    python check_notebook_navlinks.py --check       # check vs baseline (exit 1 si NEW broken)
    python check_notebook_navlinks.py --check --diff-base origin/main  # NEW bloquent seulement s'ils sont imputables au diff
    python check_notebook_navlinks.py --family Search  # limiter a une famille
    python check_notebook_navlinks.py NB.ipynb      # un seul notebook
    python check_notebook_navlinks.py --json        # sortie machine
    python check_notebook_navlinks.py --quiet       # sortie minimale (CI)
    python check_notebook_navlinks.py --include-untracked  # legacy behavior (cf c.530)

Filtrage git-tracked (c.530)
-----------------------------
Depuis c.530 le scanner ignore par defaut les .ipynb NON-TRACKED par git
(artefacts Papermill `_output.ipynb` dans `.gitignore`, clones locaux non
commits, etc.). Pour reproduire l'ancien rapport (tous les fichiers sur
disque), passer `--include-untracked`. Incident fondateur c.529 : 116
broken signales dont 116 sur `_output.ipynb` gitignored = 0 sur
COMMITED (= phantom findings qui brulent les cycles workers).

Exit codes
----------
    0 = tous les liens valides (ou mode --check : aucun NEW broken)
    1 = un ou plusieurs liens casses trouve (ou NEW broken vs baseline)
    2 = erreur d'execution

Voir aussi
----------
- scripts/check_docs_links.py (checker markdown repo-wide, meme convention CLI)
- EPIC #5081 (renumerotation narrative des series — source des deplacements de notebooks)
- PRs #6801 / #6802 (les 2 navlinks .ipynb 404 fixes a la main, cas test)
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
NOTEBOOKS_ROOT = REPO_ROOT / "MyIA.AI.Notebooks"

# Dossiers a ignorer (archives, vendores, caches) -- source unique notebook_walk (#8650).
# navlinks est l'impl de reference du filtre git tracked_only que notebook_walk
# generalise aux 10 autres scanners ; seul son SKIP_DIRS avait derive (manquait
# .claude, node_modules) -- il adopte maintenant le set canonique.
from notebook_walk import SKIP_DIRS  # noqa: E402

BASELINE_PATH = REPO_ROOT / "scripts" / "tests" / "baseline_nb_navlinks.json"


def _load_submodule_paths():
    """Parse .gitmodules -> liste de Path absolus des sous-modules git.

    Les deep-links pointant DANS un sous-module (ex. `../Z3.Linq/solutions/.../Theorem.cs`)
    sont des 404 LOCAUX quand le sous-module n'est pas `git submodule update --init`,
    mais valides sur GitHub (le sous-module y est resolu). On les exclut donc : ce
    ne sont pas de vrais navlinks casses, juste un checkout local incomplet.
    """
    gitmodules = REPO_ROOT / ".gitmodules"
    paths = []
    if not gitmodules.is_file():
        return paths
    try:
        for line in gitmodules.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line.startswith("path = "):
                rel = line[len("path = "):].strip()
                if rel:
                    paths.append((REPO_ROOT / rel).resolve())
    except OSError:
        pass
    return paths


SUBMODULE_PATHS = _load_submodule_paths()


def _git_tracked_notebooks() -> set[str] | None:
    """Return set of git-tracked .ipynb paths under NOTEBOOKS_ROOT, or None if not in a git repo.

    Mirrors generate_catalog.py + scripts/notebook_tools/regression_scan.py:_git_tracked_files
    so axis-2 audits never report on gitignored notebooks (e.g. Papermill `_output.ipynb`
    artefacts, local lean-workspace clones) that live on disk but are never committed
    -> false-positive degradations like the c.529 trap (50 reported, 0 real on COMMITED).
    """
    try:
        result = subprocess.run(
            ["git", "ls-files", "-z", "--", str(NOTEBOOKS_ROOT.relative_to(REPO_ROOT))],
            capture_output=True, text=False, cwd=str(REPO_ROOT),
        )
        if result.returncode != 0:
            return None
        rels = result.stdout.decode("utf-8").strip("\x00").split("\x00")
        return {r.replace("\\", "/") for r in rels if r.endswith(".ipynb")}
    except (FileNotFoundError, OSError):
        return None

# Meme pattern que check_docs_links.py : [text](target) relatif seulement.
# On depouille les ancres `#section` apres capture.
LINK_PATTERN = re.compile(
    r"\[([^\]]*)\]\((?!https?://)(?!mailto:)(?!#)([^)\s#]+(?:#[^)\s]*)?)\)"
)


def _should_skip(path: Path) -> bool:
    """True si le notebook est dans un dossier a ignorer."""
    try:
        rel = path.relative_to(REPO_ROOT)
    except ValueError:
        return True
    return any(part in SKIP_DIRS for part in rel.parts)


def _is_checkable_target(target: str, text: str = "") -> bool:
    """Filtre les targets non-fichiers (template vars, absolus, URL, mailto pur).

    Prend aussi le `text` du link pour filtrer les faux positifs :
    - operators modaux Tweety/KaTeX `[](phi)`, `[](p=>q)` (texte vide)
    - self-references code-as-doc `[`Theorem.cs`](Theorem.cs)` (texte == cible),
      sauf les liens vers un notebook qui restent des liens de navigation
    """
    if not target:
        return False
    if target.startswith(("{", "<", "http:", "https:", "mailto:", "#", "/")):
        return False
    # On verifie les cibles fichiers (.ipynb, .md, images, .py, etc.). Les dossiers
    # nus termines par '/' ne sont pas des cibles de navlink ; on les skip.
    if target.endswith("/"):
        return False
    # FP 1 : operators modaux / KaTeX `[](phi)`, `[](p)`, `[](p=>q)` — texte vide.
    if text is not None and not text.strip():
        return False
    # FP 2 : cible sans extension NI separateur = pas un chemin fichier
    # (ex. `RollingWindow[T](taille)`, `[](10)` -> target "taille", "10").
    # Un vrai navlink relatif a TOUJOURS une extension (.ipynb/.md/.png...) ou un
    # sous-chemin avec '/'.
    target_path = target.partition("#")[0]
    if "%" in target:
        # Un nom de carnet peut encoder ses espaces et accents. Les separateurs
        # encodes, en revanche, appartiennent aux liens web exclus du scan.
        if re.search(r"%(?![0-9a-f]{2})|%(?:2f|5c)", target_path, re.I):
            return False
        try:
            target_path = unquote(target_path, errors="strict")
        except UnicodeDecodeError:
            return False
        if (Path(target_path).suffix.lower() != ".ipynb"
                or re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:", target_path)
                or target_path.startswith("\\")
                or re.search(r"[<>{}]", target_path)):
            return False
    if re.search(r"[\x00-\x1f\x7f-\x9f]", target_path):
        return False
    if "/" not in target_path and "." not in Path(target_path).name:
        return False
    # FP 3 : self-reference code-as-doc `[`Theorem.cs`](Theorem.cs)` (texte == cible).
    # Un libelle egal a une cible .ipynb reste un lien de navigation, a verifier.
    if (text is not None and text.strip().strip("`") == target.strip()
            and Path(target_path).suffix.lower() != ".ipynb"):
        return False
    # Exclure les chemins GitHub-relatifs (remontent au repo root vers /issues/, /pull/,
    # /blob/, /commit/) : ce sont des liens GitHub, pas des fichiers du working tree.
    parts = target_path.replace("\\", "/").split("/")
    if any(seg in ("issues", "pull", "blob", "commit", "releases", "compare") for seg in parts):
        if target_path.count("..") >= 2 or any(seg in ("issues", "pull", "blob", "commit")
                                          for seg in parts[:4]):
            return False
    return True


def _is_in_submodule(resolved: Path) -> bool:
    """True si le chemin resolu tombe DANS un sous-module git (deep-link valide GitHub)."""
    try:
        for sm in SUBMODULE_PATHS:
            if resolved == sm or sm in resolved.parents:
                return True
    except (TypeError, ValueError):
        pass
    return False


def _resolve_target(nb_path: Path, target: str) -> Path:
    """Resout target RELATIVEMENT au dossier parent du notebook (pas repo root).

    Depouille l'ancre `#section` avant resolution.
    """
    # separer l'ancre
    if "#" in target:
        target = target.split("#", 1)[0]
    target = unquote(target)
    # Ne PAS lstrip('./') : cela mangerait aussi le '../' parent-dir (bug v1, 721 FP).
    # On ne retire que le prefixe './' explicite (relatif-courant), pas '../'.
    if target.startswith("./"):
        target = target[2:]
    if not target:
        return nb_path  # ancre seule -> le notebook lui-meme (existe)
    # resolu depuis le dossier du notebook
    return (nb_path.parent / target).resolve()


def scan_notebook(nb_path: Path):
    """Retourne la liste des liens casses dans un notebook.

    Chaque lien casse = dict {notebook, cell_idx, line_no, text, target, kind}.
    `kind` = 'nav' (contient precedent/suivant/index/navigation) ou 'link' (autre).
    """
    try:
        with open(nb_path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError):
        return None  # illisible : signale comme erreur, pas comme broken

    broken = []
    for idx, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", [])
        if isinstance(src, str):
            src = src.splitlines()
        else:
            # liste de fragments -> rejoindre en gardant les fins de ligne pour line_no
            src = "".join(src).splitlines()
        for line_no, line in enumerate(src, start=1):
            for m in LINK_PATTERN.finditer(line):
                text = m.group(1)
                target = m.group(2)
                if not _is_checkable_target(target, text):
                    continue
                resolved = _resolve_target(nb_path, target)
                # FP : deep-link dans un sous-module git (pas checkout localement,
                # mais valide sur GitHub). Skip.
                if SUBMODULE_PATHS and _is_in_submodule(resolved):
                    continue
                if not resolved.exists():
                    low = (text + " " + target).lower()
                    is_nav = any(k in low for k in (
                        "precedent", "précédent", "prec", "préc",
                        "suivant", "suivante", "next", "prev",
                        "navigation", "index", ">>", "<<",
                    ))
                    broken.append({
                        "notebook": str(nb_path.relative_to(REPO_ROOT)).replace("\\", "/"),
                        "cell_idx": idx,
                        "line_no": line_no,
                        "text": text,
                        "target": target,
                        "kind": "nav" if is_nav else "link",
                        "line": line.rstrip(),
                    })
    return broken


def _iter_notebooks(family_filter=None, tracked_only=True):
    """Genere les chemins de notebooks pedagogiques.

    Si tracked_only=True (defaut), restreint aux .ipynb git-tracked
    (filtre les artefacts Papermill `_output.ipynb` et autres gitignored).
    tracked_only=False reproduit l'ancien comportement (audit/debug).
    """
    if not NOTEBOOKS_ROOT.is_dir():
        return
    tracked_set = _git_tracked_notebooks() if tracked_only else None
    if tracked_only and tracked_set is None:
        # Pas en repo git (ou `git ls-files` indisponible) -> on degrade
        # en "tous les fichiers sur disque" pour eviter un faux "0 broken"
        # silencieux. Mais on PREVIENT le caller.
        print("warn: --tracked-only demande mais `git ls-files` indisponible ; "
              "fallback sur decouverte complete (possible false-positifs gitignored).",
              file=sys.stderr)
    for nb in sorted(NOTEBOOKS_ROOT.rglob("*.ipynb")):
        if _should_skip(nb):
            continue
        if tracked_only and tracked_set is not None:
            try:
                rel = nb.relative_to(REPO_ROOT).as_posix()
            except ValueError:
                continue
            if rel not in tracked_set:
                continue
        if family_filter is not None:
            # family = sous-dossier de niveau 1
            try:
                rel = nb.relative_to(NOTEBOOKS_ROOT)
            except ValueError:
                continue
            if len(rel.parts) < 1 or rel.parts[0] != family_filter:
                continue
        yield nb


def run_scan(targets):
    """Scanne une liste de notebooks. Retourne (broken_list, errors_list)."""
    all_broken = []
    errors = []
    for nb in targets:
        result = scan_notebook(nb)
        if result is None:
            errors.append(str(nb.relative_to(REPO_ROOT)).replace("\\", "/"))
            continue
        all_broken.extend(result)
    return all_broken, errors


def _write_baseline(broken):
    """Ecrit le baseline (snapshot courant des broken, suppose connus)."""
    BASELINE_PATH.parent.mkdir(parents=True, exist_ok=True)
    # snapshot deterministe : trie par (notebook, cell_idx, line_no, target)
    snapshot = sorted(
        [{k: b[k] for k in ("notebook", "cell_idx", "line_no", "text", "target", "kind")}
         for b in broken],
        key=lambda x: (x["notebook"], x["cell_idx"], x["line_no"], x["target"]),
    )
    with open(BASELINE_PATH, "w", encoding="utf-8", newline="\n") as f:
        json.dump({"broken_links": snapshot}, f, ensure_ascii=False, indent=2)
        f.write("\n")
    return BASELINE_PATH


def _load_baseline():
    """Charge le baseline existant (ensemble de cles (notebook, cell_idx, line_no, target))."""
    if not BASELINE_PATH.is_file():
        return set()
    try:
        with open(BASELINE_PATH, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, json.JSONDecodeError):
        return set()
    keys = set()
    for b in data.get("broken_links", []):
        keys.add((b["notebook"], b["cell_idx"], b["line_no"], b["target"]))
    return keys


def _changed_since(base):
    """Chemins changes entre `base` et HEAD (`git diff --name-only base...HEAD`).

    Meme diff que le workflow d'origine (`pr_files.txt`). C'est le checker qui
    le calcule a partir de la base, comme les gardes soeurs (`--base` du
    cliquet split-reading, `--diff` de prose-counts) : la voie rapide n'a donc
    pas de jeton de liste a fournir. Git en echec = diff inconnu = ensemble
    vide, fail-closed comme un fichier absent.
    """
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "diff", "--name-only", f"{base}...HEAD"],
        cwd=REPO_ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        print(f"WARN: git diff {base}...HEAD en echec, diff inconnu (fail-closed) : "
              f"{proc.stderr.strip()}", file=sys.stderr)
        return set()
    return {line.strip() for line in proc.stdout.splitlines() if line.strip()}


def _partition_new_by_diff(new, diff):
    """(blocking, warning) sur les NEW findings selon l'imputabilite au diff.

    Imputable = le notebook du finding est dans le diff (le lien casse vit
    DANS le notebook, donc la PR qui touche ce notebook le cause). Plus
    simple que `check_notebook_nav_chain._partition_new_by_diff` (pas de
    logique de serie/README ici : un lien casse est ancre a SON notebook).
    Diff vide = fail-closed : tout NEW bloque (decision c.5854935546
    transposable, navlinks n'a pas de `candidate-delivered` a tolerer).
    """
    blocking, warning = [], []
    for key in new:
        notebook = key[0]  # (notebook, cell_idx, line_no, target)
        if not diff or notebook in diff:
            blocking.append(key)
        else:
            warning.append(key)
    return blocking, warning


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Verifie les liens relatifs casses dans les cellules markdown des notebooks .ipynb."
    )
    parser.add_argument("notebook", nargs="?", help="Un notebook a scanner (defaut: tous)")
    parser.add_argument("--family", help="Limiter a une famille (ex. Search, Sudoku, ML)")
    parser.add_argument("--baseline", action="store_true",
                        help="Ecrire le baseline (snapshot des broken actuels)")
    parser.add_argument("--check", action="store_true",
                        help="Comparer au baseline ; exit 1 si NEW broken (regression)")
    parser.add_argument("--diff-base", metavar="REF", dest="diff_base",
                        help="Avec --check : limite la portee bloquante au diff "
                             "(`git diff --name-only REF...HEAD`). Les NEW hors "
                             "diff deviennent des avertissements ; les NEW "
                             "imputables (notebook du diff) blocquent. C'est la "
                             "forme de la voie rapide (cf #20582 pour nav-chain "
                             "et #21016 pour navlinks).")
    parser.add_argument("--json", action="store_true", help="Sortie JSON machine-readable")
    parser.add_argument("--quiet", action="store_true", help="Sortie minimale (CI)")
    parser.add_argument(
        "--tracked-only", action="store_true", default=True,
        help="Restreint la decouverte aux notebooks git-tracked (exclut artefacts "
             "Papermill `_output.ipynb` gitignored + clones locaux non commits). "
             "DEFAULT ON depuis c.530 (sinon phantom findings massifs). "
             "Utiliser --include-untracked pour forcer l ancien comportement."
    )
    parser.add_argument(
        "--include-untracked", action="store_true", default=False,
        help="Inclut les .ipynb sur disque non-tracked par git (legacy). "
             "Equivalent a forcer --tracked-only=off ; preserve les audits "
             "off-tree ou les catalogues locaux."
    )
    args = parser.parse_args(argv)

    # --include-untracked override le default --tracked-only=ON
    tracked_only = not args.include_untracked

    # collecte des cibles
    if args.notebook:
        p = (REPO_ROOT / args.notebook) if not Path(args.notebook).is_absolute() else Path(args.notebook)
        if not p.is_file():
            print(f"error: notebook introuvable: {args.notebook}", file=sys.stderr)
            return 2
        # Mode notebook ciblé : pas de filtre tracked (l'appelant nomme explicitement)
        targets = [p]
    else:
        targets = list(_iter_notebooks(args.family, tracked_only=tracked_only))
        if not targets:
            where = f"famille {args.family!r}" if args.family else "MyIA.AI.Notebooks/"
            print(f"error: aucun notebook trouve sous {where}", file=sys.stderr)
            return 2

    broken, errors = run_scan(targets)

    if args.baseline:
        path = _write_baseline(broken)
        print(f"baseline ecrit: {path} ({len(broken)} liens casses connus)")
        return 0

    if args.check:
        known = _load_baseline()
        new_broken = [b for b in broken
                      if (b["notebook"], b["cell_idx"], b["line_no"], b["target"]) not in known]
        fixed = [k for k in known
                 if not any(b["notebook"] == k[0] and b["cell_idx"] == k[1]
                            and b["line_no"] == k[2] and b["target"] == k[3] for b in broken)]
        if args.diff_base:
            # Decision c.5854935546 transposable (#21016) : la jambe ne rougit
            # que sur un NEW IMPUTABLE a la PR (notebook du diff). Un NEW sur
            # un notebook hors diff est un avertissement : il n'est pas le fait
            # de cette PR (typiquement un orphelin ne du merge d'une AUTRE PR
            # entre-temps, ou une degradation de baseline deja assumee par
            # une autre lane).
            diff = _changed_since(args.diff_base)
            blocking, warning = _partition_new_by_diff(
                [(b["notebook"], b["cell_idx"], b["line_no"], b["target"]) for b in new_broken],
                diff,
            )
            if warning and not args.quiet:
                print(f"WARN: {len(warning)} NEW broken navlink(s) hors diff "
                      f"(non imputables a cette PR, ne blocquent pas):")
                for nb, ci, ln, tgt in warning:
                    print(f"  {nb} cell{ci} L{ln}: ({tgt})")
            new_broken = [b for b in new_broken
                          if (b["notebook"], b["cell_idx"], b["line_no"], b["target"]) in set(blocking)]
        if new_broken:
            if not args.quiet:
                print(f"FAIL: {len(new_broken)} NEW broken navlink(s) vs baseline"
                      + (" (imputables au diff)" if args.diff_base else "") + ":")
                for b in new_broken:
                    print(f"  {b['notebook']} cell{b['cell_idx']} L{b['line_no']} [{b['kind']}]: "
                          f"[{b['text']}]({b['target']})")
            return 1
        if fixed and not args.quiet:
            print(f"INFO: {len(fixed)} broken link(s) fixed since baseline (update baseline).")
        if not args.quiet:
            print(f"OK: 0 NEW broken navlink vs baseline "
                  f"({len(broken)} connus, {len(targets)} notebook(s) scanne(s)).")
        return 0

    # mode par defaut : liste tous les broken
    if args.json:
        out = {"total_broken": len(broken), "broken": broken, "errors": errors,
               "scanned": len(targets)}
        json.dump(out, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
    else:
        if errors:
            for e in errors:
                print(f"warn: illisible: {e}", file=sys.stderr)
        nav = [b for b in broken if b["kind"] == "nav"]
        other = [b for b in broken if b["kind"] == "link"]
        if not broken:
            print(f"OK: 0 lien casse ({len(targets)} notebook(s) scanne(s)).")
        else:
            print(f"FOUND {len(broken)} lien(s) casse(s) ({len(nav)} navlinks, "
                  f"{len(other)} autres) dans {len(targets)} notebook(s):\n")
            for b in broken:
                print(f"  {b['notebook']} cell{b['cell_idx']} L{b['line_no']} [{b['kind']}]: "
                      f"[{b['text']}]({b['target']})")

    return 1 if broken else 0


if __name__ == "__main__":
    sys.exit(main())
