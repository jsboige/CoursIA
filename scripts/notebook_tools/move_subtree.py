#!/usr/bin/env python3
"""Deplacement d'un sous-arbre de series, liens recalcules (#28764, #29529).

POURQUOI CET ORGANE
-------------------
`rename_notebooks.py` renomme des CARNETS : il reecrit les mentions d'un nom
de fichier, et refuse (#19154) tout lien relatif dont le prefixe change avec le
dossier. Pour le deplacement d'un sous-arbre entier (Physique, Biologie,
Information et calcul passant sous `SciencesCalcul/`), ce refus est la regle,
pas l'exception : le dry-run sur Physique rend 99 liens refuses, dont la
plupart relient deux fichiers qui se deplacent ensemble et restent donc
valides.

Le deplacement d'un sous-arbre obeit a une regle plus simple, sans heuristique
de nom : chaque lien relatif se resout depuis l'emplacement ANCIEN de son
porteur, sa cible est transportee si elle est dans le sous-arbre, et le lien
est recalcule depuis l'emplacement NOUVEAU du porteur.

    lien entre deux fichiers deplaces        -> inchange
    lien d'un fichier deplace vers dehors    -> un `../` de plus (ou de moins)
    lien de dehors vers le sous-arbre        -> chemin vers la destination
    chemin ancre a la racine du depot        -> prefixe remplace

INVARIANTS
----------
  I1  edition au texte : hors les cibles de lien et les chemins ancres, le
      fichier reste identique octet par octet.
  I2  carnets : seules les cellules markdown changent. Apres reecriture, les
      cellules de code (source et sorties) sont comparees a l'original ; un
      carnet dont une cellule de code changerait est refuse et liste.
  I3  fichiers generes (catalogue, `_quarto.yml`) et fichiers qui citent le
      chemin a dessein : exclus. Un test, un ledger ou un document historique
      (`docs/reference/*-detail.md`) nomme le chemin deplace comme donnee ou
      comme trace : le reecrire transformerait l'assertion ou l'histoire
      (#34585). Le plan les liste : un test peut aussi OUVRIR le fichier
      deplace, et ce cas-la se corrige a la main. `_quarto.yml` se regenere par
      `scripts/ci/regen_quarto_render.py`.
  I4  dry-run par defaut ; `--apply` fait le `git mv` (index : renommages purs)
      puis ecrit les reecritures dans l'arbre de travail, NON indexees. Deux
      commits en sortent naturellement : `git commit` (renommages seuls), puis
      `git add` + `git commit` (referents).
      Destination deja presente (un dossier de serie qui recoit une sous-serie,
      #34916) : un `git mv` du dossier entier rangerait la source SOUS elle. Les
      fichiers suivis sont alors renommes un a un, a plat ; tout nom deja pris
      a la destination reste un refus, nomme fichier par fichier. Un composant
      intermediaire de la destination deja occupe par un fichier est refuse de
      meme, avant le premier renommage : sans ce controle, `mkdir(parents=True)`
      echouait en pleine boucle, l'index deja partiellement renomme. Les fichiers
      non suivis de la source (cache d'un lac, p. ex.) ne bougent pas et sont
      signales.
  I5  remontee vers le parent direct (lot 1 de #34916 : les carnets d'une serie
      ranges sous `notebooks/`) : la destination existe deja et CONTIENT la
      source. Le renommage a plat de I4 s'applique tel quel -- tout nom deja
      pris par un frere reste un refus -- et le dossier source disparait une
      fois vide. Un ancetre plus haut que le parent reste refuse : un dossier
      intermediaire vide y resterait sans etre signale (`leftovers()` ne lit
      que le niveau de la source).

USAGE
-----
    python scripts/notebook_tools/move_subtree.py MyIA.AI.Notebooks/Physique \\
        MyIA.AI.Notebooks/SciencesCalcul/Physique            (dry-run)
    python scripts/notebook_tools/move_subtree.py SRC DST --apply
    python scripts/notebook_tools/move_subtree.py MyIA.AI.Notebooks/ML/Serie/notebooks \\
        MyIA.AI.Notebooks/ML/Serie                             (remontee, dry-run)

Sortie : 0 = plan ou execution complets ; 1 = refus (nom deja pris a la
destination, carnet dont le code changerait) ; 2 = erreur d'invocation.
"""
from __future__ import annotations

import argparse
import json
import os
import posixpath
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

# Meme lexique et meme resolution que le controle des chemins cites.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
import check_cited_paths as cited  # noqa: E402

TEXT_SUFFIXES = frozenset({
    ".md", ".qmd", ".ipynb", ".yml", ".yaml", ".json", ".py", ".txt", ".csv",
    ".cs", ".lean", ".sh", ".ps1", ".toml", ".cfg", ".ini", ".rst", ".html",
})

#: Fichiers produits par une automatisation : jamais edites ici.
EXCLUDED_FILES = frozenset({
    "_quarto.yml",
    "COURSE_CATALOG.generated.md",
    "COURSE_CATALOG.generated.json",
    "CURRICULUM.generated.ttl",
    # Le manifeste de dependances et ses projections sont regeneres par le cron,
    # jamais retouches comme effet de bord d'un deplacement de serie (#34971).
    "docs/curriculum/manifeste-dependances.md",
    "docs/curriculum/manifeste-dependances.json",
    "docker-configurations/notebook-runner/requirements-learning.txt",
    "docker-configurations/notebook-runner/requirements-learning.lock.txt",
    # L'organe et son test : leur exemple d'usage et leurs fixtures synthetiques
    # nomment un sous-arbre source qui doit le rester (mesure du deplacement de
    # Physique, #28764 : sans cette exclusion, l'organe reecrivait son propre test).
    "scripts/notebook_tools/move_subtree.py",
    "scripts/notebook_tools/tests/test_move_subtree.py",
})
EXCLUDED_PREFIXES = (
    "scripts/tests/fixtures/",
    # Tests : le chemin nomme est une donnee ou une assertion, pas un
    # consommateur du deplacement (#34585).
    "scripts/tests/",
    "scripts/notebook_tools/tests/",
    # Ledgers : le journal enregistre ce qui s'est passe, il ne suit pas.
    "docs/ledgers/",
)


def is_excluded(path: str) -> bool:
    """Fichier jamais reecrit : genere, test, ledger ou document historique.

    Les `docs/reference/*-detail.md` deportent le detail d'une decision ou
    d'un incident : ils citent l'ancien chemin comme trace (#34585), alors
    que les documents vivants de `docs/reference/` continuent de consommer
    le chemin et suivent le deplacement.
    """
    if path in EXCLUDED_FILES or path.startswith(EXCLUDED_PREFIXES):
        return True
    return path.startswith("docs/reference/") and path.endswith("-detail.md")

#: Carnets dont une cellule de code cite l'ancien chemin comme une CITATION
#: FIGEE : le chemin cite une sortie enregistree d'un carnet jumeau, epinglee
#: par empreinte (SHA-256), donc il doit rester l'ancien ; la mesure du carnet
#: suit deja la destination. Ni reecrit ni refuse -- decision nommee, le refus
#: par defaut reste la regle pour un chemin de code qui viserait l'ancien
#: emplacement (delestage #29533 : ANALYSE-10 C# epingle la table publiee par
#: ANALYSE-10-Python, qui cite knot_lean sous Lean/Noeuds).
CITATION_FIGEE_FILES = frozenset({
    "MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-10-Reflexion-Thurston-CSharp.ipynb",
})

#: Un fichier qui se declare genere dans ses premieres lignes n'est pas edite :
#: il est liste pour etre regenere par son organe (sinon sa garde de fraicheur
#: le trouverait desaligne de toute facon).
GENERATED_MARK_RE = re.compile(r"(?i)ne pas [eé]diter a la main|do not edit")
GENERATED_HEAD = 800

#: Racine des series : les etiquettes `family:` des registres de jumeaux et de
#: conformite Rust sont des chemins relatifs a elle (precedent : la descente de
#: Complexity sous InformationCalcul/, #26901).
NOTEBOOKS_ROOT = "MyIA.AI.Notebooks"

#: Cible de lien markdown `](cible)` ou `](cible "titre")`, et attributs
#: `href=`/`src=` (guillemets eventuellement echappes dans un carnet JSON).
MD_LINK_RE = re.compile(r"\]\((?P<t>[^)\s]+)(?:\s+\"[^\"]*\")?\)")
HTML_LINK_RE = re.compile(r"(?:href|src)=\\?\"(?P<t>[^\"\\\s]+)\\?\"")
SKIP_PREFIXES = ("http:", "https:", "mailto:", "#", "/", "{", "<", "data:")


def repo_root() -> Path:
    out = subprocess.run(["git", "rev-parse", "--show-toplevel"],
                         capture_output=True, text=True, encoding="utf-8",
                         errors="replace", check=True)
    return Path(out.stdout.strip())


def tracked_files(repo: Path) -> list[str]:
    out = subprocess.run(["git", "ls-files", "-z"], cwd=repo,
                         capture_output=True, check=True)
    return [p for p in out.stdout.decode("utf-8").split("\0") if p]


def under(path: str, prefix: str) -> bool:
    return path == prefix or path.startswith(prefix + "/")


def transport(path: str, src: str, dst: str) -> str:
    return dst + path[len(src):] if under(path, src) else path


def new_target(target: str, carrier_old: str, carrier_new: str,
               src: str, dst: str) -> str | None:
    """Cible recalculee, ou None si le lien ne change pas (ou n'est pas relatif)."""
    if not target or target.startswith(SKIP_PREFIXES) or "://" in target:
        return None
    m = re.match(r"^([^#?]*)(.*)$", target, re.DOTALL)
    if m is None or not m.group(1):
        return None
    path, suffix = m.group(1), m.group(2)
    old_dir = posixpath.dirname(carrier_old)
    resolved = posixpath.normpath(posixpath.join(old_dir, path))
    if resolved.startswith("../") or resolved == "..":
        return None  # hors du depot : pas notre affaire
    # Seul un lien dont UN SEUL des deux bouts bouge change de forme : entre
    # deux fichiers deplaces ensemble, ou entre deux fichiers immobiles, le
    # texte du lien reste tel quel (aucune normalisation cosmetique).
    if (carrier_old != carrier_new) == under(resolved, src):
        return None
    moved = transport(resolved, src, dst)
    new_dir = posixpath.dirname(carrier_new)
    rel = posixpath.relpath(moved, new_dir or ".")
    if path.startswith("./") and not rel.startswith("../"):
        rel = "./" + rel
    if path.endswith("/") and not rel.endswith("/"):
        rel += "/"
    if rel == path:
        return None
    return rel + suffix


def rewrite_text(raw: str, carrier_old: str, carrier_new: str,
                 src: str, dst: str) -> tuple[str, int]:
    """Reecrit les cibles de liens relatifs puis les chemins ancres a la racine."""
    count = 0

    def _repl(m: re.Match[str]) -> str:
        nonlocal count
        t = m.group("t")
        nt = new_target(t, carrier_old, carrier_new, src, dst)
        if nt is None:
            return m.group(0)
        count += 1
        start, end = m.span("t")
        base = m.start(0)
        whole = m.group(0)
        return whole[: start - base] + nt + whole[end - base:]

    out = MD_LINK_RE.sub(_repl, raw)
    out = HTML_LINK_RE.sub(_repl, out)
    anchored = re.compile(r"(?<![\w.\-])" + re.escape(src)
                          + r"(?=[/\"'\s)\]`>,;:|]|$)")
    out, n = anchored.subn(dst, out)
    count += n
    root = NOTEBOOKS_ROOT + "/"
    is_yaml = carrier_old.endswith((".yaml", ".yml"))
    if is_yaml and src.startswith(root) and dst.startswith(root):
        srel, drel = src[len(root):], dst[len(root):]
        family = re.compile(r"^(\s*family:\s*[\"']?)" + re.escape(srel)
                            + r"(?=[/\"'\s]|$)", re.MULTILINE)
        out, n = family.subn(lambda m: m.group(1) + drel, out)
        count += n
    return out, count


def code_cells_signature(raw: str) -> dict:
    """Tout le carnet sauf la source des cellules markdown (invariant I2).

    Les metadonnees du carnet et des cellules en font partie : un chemin ancre
    dans `metadata.papermill.input_path` dit ou le carnet a ete EXECUTE, pas ou
    il vit. Le reecrire falsifierait cette trace et deplacerait l'empreinte
    attestee d'une paire de jumeaux sans aucun changement de contenu (mesure du
    deplacement de Physique, #28764 : Chaines-01 et Chaines-15).
    """
    nb = json.loads(raw)
    cells = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") == "markdown":
            cell = {k: v for k, v in cell.items() if k != "source"}
        cells.append(cell)
    return {**nb, "cells": cells}


def markdown_only_rewrite(raw: str, carrier_old: str, carrier_new: str,
                          src: str, dst: str) -> tuple[str, int] | None:
    """Repli carnet : reecrit les seules cellules markdown, ou None si refus.

    Sert quand la reecriture au texte toucherait une cellule de code (une
    chaine qui ressemble a un lien dans un `print`, par exemple). Refus si la
    serialisation nbformat (indent=1, UTF-8) ne reproduit pas le fichier a
    l'octet, ou si une cellule de code cite le chemin ancre du sous-arbre :
    elle dependrait alors de l'ancien emplacement, et cela se repare a la main
    (re-execution comprise), pas par un outil de deplacement.
    """
    try:
        nb = json.loads(raw)
    except json.JSONDecodeError:
        return None
    crlf = "\r\n" in raw
    anchored = re.compile(r"(?<![\w.\-])" + re.escape(src) + r"(?=[/\"'\s]|$)")
    total = 0
    for cell in nb.get("cells", []):
        src_lines = cell.get("source", [])
        text = "".join(src_lines) if isinstance(src_lines, list) else src_lines
        if cell.get("cell_type") == "code":
            if anchored.search(text):
                return None
            continue
        if cell.get("cell_type") != "markdown":
            continue
        new_text, n = rewrite_text(text, carrier_old, carrier_new, src, dst)
        if n:
            total += n
            if isinstance(src_lines, list):
                cell["source"] = new_text.splitlines(keepends=True)
            else:
                cell["source"] = new_text
    if not total:
        return raw, 0  # rien a reecrire en markdown : le carnet reste tel quel
    # La forme canonique n'est exigee que si le fichier doit etre reserialise :
    # un carnet non canonique sans lien a recalculer se deplace tel quel.
    if _dump_nb(json.loads(raw)) != raw.replace("\r\n", "\n"):
        return None
    out = _dump_nb(nb)
    return (out.replace("\n", "\r\n") if crlf else out), total


def _dump_nb(nb: dict) -> str:
    """Serialisation nbformat du depot : indent=1, UTF-8 litteral, saut final."""
    return json.dumps(nb, indent=1, ensure_ascii=False) + "\n"


def _resort(orig, new):
    """Retrie dans `new` chaque dictionnaire dont les cles etaient triees dans `orig`.

    La reecriture au texte garde l'ordre des cles : `orig` et `new` se
    parcourent donc en parallele, position par position. Rend
    `(objet, change)`.
    """
    changed = False
    if isinstance(orig, dict) and isinstance(new, dict) and len(orig) == len(new):
        items = []
        for (_ko, vo), (kn, vn) in zip(orig.items(), new.items()):
            vn, c = _resort(vo, vn)
            changed |= c
            items.append((kn, vn))
        okeys = list(orig)
        if len(okeys) >= 2 and okeys == sorted(okeys):
            ordered = sorted(items, key=lambda kv: kv[0])
            if [k for k, _ in ordered] != [k for k, _ in items]:
                changed = True
            items = ordered
        return dict(items), changed
    if isinstance(orig, list) and isinstance(new, list) and len(orig) == len(new):
        out = []
        for vo, vn in zip(orig, new):
            vn, c = _resort(vo, vn)
            changed |= c
            out.append(vn)
        return out, changed
    return new, changed


def resort_json(raw: str, out: str) -> str | None:
    """Garde triees les cles d'un JSON que la reecriture a desordonnees.

    Un registre trie par chemin (`pedagogy_density_baseline.json`) le reste
    apres le deplacement : une cle renommee sur place casserait l'ordre que
    son organe ecrit et que ses tests verifient (mesure du deplacement de
    Physique, #28764). Rend `out` tel quel si aucun ordre n'est casse, le JSON
    retrie si le fichier d'origine est une serialisation canonique
    (`json.dumps`, indent 1, 2 ou 4, UTF-8 litteral, saut final), et None
    sinon : le fichier se regenere alors par son organe.
    """
    try:
        orig_obj, new_obj = json.loads(raw), json.loads(out)
    except json.JSONDecodeError:
        return out
    fixed, changed = _resort(orig_obj, new_obj)
    if not changed:
        return out
    crlf = "\r\n" in raw
    lf = raw.replace("\r\n", "\n")
    for indent in (2, 1, 4):
        if json.dumps(orig_obj, indent=indent, ensure_ascii=False) + "\n" == lf:
            text = json.dumps(fixed, indent=indent, ensure_ascii=False) + "\n"
            return text.replace("\n", "\r\n") if crlf else text
    return None


@dataclass
class Plan:
    moves: list[tuple[str, str]] = field(default_factory=list)
    rewrites: dict[str, tuple[str, str, int]] = field(default_factory=dict)
    refused: list[str] = field(default_factory=list)
    generated: list[str] = field(default_factory=list)
    #: Fichiers exclus qui nomment le chemin deplace : laisses en place, a relire.
    cited: list[str] = field(default_factory=list)


def build_plan(repo: Path, src: str, dst: str) -> Plan:
    plan = Plan()
    files = tracked_files(repo)
    for p in files:
        if under(p, src):
            plan.moves.append((p, transport(p, src, dst)))
    for p in files:
        if p in EXCLUDED_FILES or p in CITATION_FIGEE_FILES:
            continue
        if Path(p).suffix.lower() not in TEXT_SUFFIXES:
            continue
        try:
            with open(repo / p, encoding="utf-8", newline="") as fh:
                raw = fh.read()  # fins de ligne conservees (CRLF sous autocrlf)
        except (UnicodeDecodeError, FileNotFoundError):
            continue
        if src not in raw and "](" not in raw and "href=" not in raw \
                and "src=" not in raw:
            continue
        new_path = transport(p, src, dst)
        out, n = rewrite_text(raw, p, new_path, src, dst)
        if n == 0 or out == raw:
            continue
        if is_excluded(p):
            plan.cited.append(p)
            continue
        if GENERATED_MARK_RE.search(raw[:GENERATED_HEAD]):
            plan.generated.append(p)
            continue
        if p.endswith(".ipynb"):
            try:
                same = code_cells_signature(raw) == code_cells_signature(out)
            except json.JSONDecodeError:
                same = False
            if not same:
                fallback = markdown_only_rewrite(raw, p, new_path, src, dst)
                if fallback is None:
                    plan.refused.append(p)
                    continue
                out, n = fallback
                if n == 0:
                    continue  # seules des metadonnees auraient change
        elif p.endswith(".json"):
            resorted = resort_json(raw, out)
            if resorted is None:
                plan.refused.append(p)
                continue
            out = resorted
        plan.rewrites[new_path] = (p, out, n)
    # Le jumeau d'un fichier genere (meme nom, autre extension : le `.json`
    # d'un rapport `.md`) sort du meme organe, meme sans en-tete qui le dise.
    stems = {posixpath.splitext(g)[0] for g in plan.generated}
    for new_path, (old, _out, _n) in list(plan.rewrites.items()):
        if posixpath.splitext(old)[0] in stems:
            del plan.rewrites[new_path]
            plan.generated.append(old)
    plan.generated.sort()
    return plan


def report(plan: Plan, src: str, dst: str) -> None:
    print(f"== deplacement {src} -> {dst} : {len(plan.moves)} fichier(s) suivi(s)")
    moved = sum(1 for k, (old, _o, _n) in plan.rewrites.items() if old != k)
    print(f"== referents reecrits : {len(plan.rewrites)} fichier(s) "
          f"({moved} dans le sous-arbre, {len(plan.rewrites) - moved} dehors), "
          f"{sum(n for _p, _o, n in plan.rewrites.values())} occurrence(s)")
    for new_path, (old, _out, n) in sorted(plan.rewrites.items()):
        print(f"   {old} : {n}")
    if plan.generated:
        print(f"== fichiers generes NON edites, a regenerer par leur organe : "
              f"{len(plan.generated)}")
        for p in plan.generated:
            print(f"   {p}")
    if plan.cited:
        print(f"== citations laissees en place (test, registre, historique), "
              f"a relire : {len(plan.cited)}")
        for p in plan.cited:
            print(f"   {p}")
    if plan.refused:
        print(f"== REFUS (une cellule de code changerait, ou un JSON trie ne se "
              f"reserialise pas a l'identique) : {len(plan.refused)}")
        for p in plan.refused:
            print(f"   {p}")


def _git_mv(repo: Path, plan: Plan, src: str, dst: str) -> None:
    """Indexe les renommages purs (I4)."""
    if (repo / dst).is_dir():
        # Destination deja presente : `git mv src dst` rangerait src SOUS dst.
        # Renommages purs, fichier par fichier ; tout nom deja pris a la
        # destination a arrete le plan avant (main).
        for _old, new in plan.moves:
            (repo / new).parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["git", "mv", _old, new], cwd=repo, check=True)
        # `git mv` fichier par fichier laisse les repertoires vides ; celui d'un
        # dossier entier les emporte. `os.rmdir` ne reussit que sur un dossier
        # vide : un fichier non suivi reste, avec son dossier.
        dirs = {posixpath.dirname(old) for old, _new in plan.moves} | {src}
        for d in sorted(dirs, key=lambda s: -s.count("/")):
            try:
                os.rmdir(repo / d)
            except OSError:
                pass
        return
    (repo / dst).parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "mv", src, dst], cwd=repo, check=True)


def leftovers(repo: Path, src: str) -> list[str]:
    """Entrees restant sous la source apres un renommage a plat.

    Un renommage pur ne deplace que les fichiers suivis : un cache de lac non
    suivi reste la. Lecture du seul niveau de la source, jamais recursive --
    une jonction `.lake/packages` vers un cache partage ne se traverse pas.
    """
    return sorted(e.name for e in os.scandir(repo / src)) if (repo / src).is_dir() else []


def blocking_ancestors(repo: Path, plan: Plan) -> list[tuple[str, str]]:
    """Composants intermediaires de la destination deja occupes par un fichier.

    Le controle des noms finaux (`occupied`, main) ne les voit pas : sous un
    fichier, `Path.exists()` rend False. S'ils restent, `mkdir(parents=True)`
    echoue en pleine boucle de renommages, l'index deja partiellement renomme.
    Chaque ancetre est donc lu avant le premier `git mv`.
    """
    found: list[tuple[str, str]] = []
    seen: set[str] = set()
    for _old, new in plan.moves:
        parts = new.split("/")
        for depth in range(1, len(parts)):
            ancestor = "/".join(parts[:depth])
            if ancestor in seen:
                continue
            seen.add(ancestor)
            target = repo / ancestor
            if (target.exists() or target.is_symlink()) and not target.is_dir():
                found.append((ancestor, new))
    return found


def apply(repo: Path, plan: Plan, src: str, dst: str) -> None:
    _git_mv(repo, plan, src, dst)
    for new_path, (_old, out, _n) in plan.rewrites.items():
        with open(repo / new_path, "w", encoding="utf-8", newline="") as fh:
            fh.write(out)


def code_paths_before(repo: Path, plan: Plan) -> tuple[list[tuple[str, int, str]], list[str]]:
    """Captures limitees aux cellules code des carnets effectivement deplaces."""
    found, errors = [], []
    for old, new in plan.moves:
        if not old.lower().endswith(".ipynb"):
            continue
        start = len(found)
        try:
            nb = json.loads((repo / old).read_text(encoding="utf-8"))
            cells = nb["cells"]
            if not isinstance(cells, list):
                raise ValueError("cells n'est pas une liste")
            for number, cell in enumerate(cells, 1):
                if not isinstance(cell, dict):
                    raise ValueError("cellule invalide")
                if cell.get("cell_type") != "code":
                    continue
                source = cell.get("source", [])
                if isinstance(source, list) and all(isinstance(x, str) for x in source):
                    source = "".join(source)
                if not isinstance(source, str):
                    raise ValueError("source de code invalide")
                citations = cited.citations_cellule_code(
                    source, cited.EXPLICIT_CITED_PATH_PATTERN, cited.langue_cellule(nb, cell))
                for line in citations:
                    for _, target in line:
                        try:
                            if cited.resout(target, old, repo):
                                found.append((new, number, target))
                        except (OSError, RuntimeError, ValueError) as exc:
                            errors.append(f"{old} : cellule {number} : {target} : {exc}")
        except (OSError, UnicodeError, ValueError, TypeError, KeyError) as exc:
            del found[start:]
            errors.append(f"{old} : {exc}")
    return found, errors


def report_code_paths(repo: Path, found: list[tuple[str, int, str]],
                      errors: list[str]) -> bool:
    broken = []
    for new, number, target in found:
        try:
            if not cited.resout(target, new, repo):
                broken.append((new, number, target))
        except (OSError, RuntimeError, ValueError) as exc:
            errors.append(f"{new} : cellule {number} : {target} : {exc}")
    qualifier = " (controle incomplet)" if errors else ""
    print(f"== chemins relatifs explicites du code devenus non resolus : {len(broken)}{qualifier}")
    for new, number, target in broken:
        print(f"   {new} : cellule {number} : {target}")
    if errors:
        print("== controle des chemins incomplet :", file=sys.stderr)
        for error in errors:
            print(f"   {error}", file=sys.stderr)
    return not errors


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("src")
    ap.add_argument("dst")
    ap.add_argument("--apply", action="store_true", help="sinon : dry-run")
    args = ap.parse_args(argv)
    repo = repo_root()
    src, dst = args.src.rstrip("/"), args.dst.rstrip("/")
    if under(dst, src) or (under(src, dst) and posixpath.dirname(src) != dst):
        print("source et destination imbriquees", file=sys.stderr)
        return 2
    plan = build_plan(repo, src, dst)
    if not plan.moves:
        print(f"aucun fichier suivi sous {src}", file=sys.stderr)
        return 2
    occupied = [new for _old, new in plan.moves if (repo / new).exists()]
    if occupied:
        print(f"nom deja pris a la destination ({len(occupied)}) : "
              "reprendre le fichier deplace dans celui de la destination, "
              "ou choisir un autre nom, avant le deplacement", file=sys.stderr)
        for new in occupied:
            print(f"   {new}", file=sys.stderr)
        return 1
    blocked = blocking_ancestors(repo, plan)
    if blocked:
        print(f"composant intermediaire de la destination deja pris par un fichier "
              f"({len(blocked)}) : renommer ou retirer ce fichier, ou choisir une "
              "autre destination, avant le deplacement", file=sys.stderr)
        for ancestor, new in blocked:
            print(f"   {ancestor} (necessaire a {new})", file=sys.stderr)
        return 1
    flat = (repo / dst).is_dir()
    report(plan, src, dst)
    if plan.refused:
        return 1
    if flat:
        print(f"== destination deja presente : {len(plan.moves)} renommage(s) a plat, "
              f"fichier par fichier, sous {dst}")
    if args.apply:
        found, errors = code_paths_before(repo, plan)
        apply(repo, plan, src, dst)
        report_code_paths(repo, found, errors)
        left = leftovers(repo, src)
        if left:
            print(f"[apply] non suivi(s), donc non deplace(s), reste(nt) sous {src} : "
                  + ", ".join(left))
        print("[apply] renommages indexes ; reecritures dans l'arbre de travail, "
              "non indexees : `git commit` puis `git add` + `git commit`.")
    else:
        print("[dry-run] rien n'a ete ecrit.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
