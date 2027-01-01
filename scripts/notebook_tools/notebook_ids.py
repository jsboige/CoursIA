#!/usr/bin/env python3
"""Identifiants stables des carnets : un identifiant opaque, independant du chemin.

Chantier #30906 (Epic #24993, tranche 1).  Decision du mainteneur du 06/12 : les
identifiants stables des carnets passent AVANT les noms definitifs.  Tant que
l'identite d'un carnet est son chemin, chaque deplacement casse ce qui s'y
rattache (les 64 CSV de traduction, le registre des renommages, les tables de
jumeaux, lean-material-map, le catalogue).  Cet organe frappe une fois un
identifiant opaque `nb-<10 hex>` dans `metadata.coursia.id`, jamais recalcule
et ne derivant JAMAIS du chemin courant.

Invariants :
  - `mint` ecrit AU TEXTE (invariant I1 de rename_notebooks.py) : l'insertion est
    une sous-chaine ; hors elle le fichier reste identique octet par octet.
    Jamais de json.dump de re-serialisation (c'est par celui-ci qu'une cellule
    ancienne est revenue en #17363).
  - l'identifiant est OPAQUE : `nb-` + 10 caracteres hexadecimaux, tires au sort
    (secrets) et verifies uniques sur l'arbre.  Il ne derive ni du nom ni du
    chemin -- c'est exactement ce qu'`argumentation_lib/_opaque_id.py` ne fait
    pas (son identifiant derive du nom et changerait au premier renommage).
  - dry-run par defaut ; `--apply` explicite.

USAGE
-----
    # frapper UN carnet sans identifiant (fichier unique, dry-run) :
    python scripts/notebook_tools/notebook_ids.py mint --notebook <chemin>
    # frapper les carnets sans identifiant d'une sous-serie (dry-run) :
    python scripts/notebook_tools/notebook_ids.py mint --series SymbolicAI/Lean
    # et ecrire :
    python scripts/notebook_tools/notebook_ids.py mint --series <chemin> --apply
    # re-issu : remplacer l'identifiant (copie) d'UN carnet par un neuf :
    python scripts/notebook_tools/notebook_ids.py mint --reissue <chemin> [--apply]
    # controle d'unicite, de format et de conservation a travers les deplacements :
    python scripts/notebook_tools/notebook_ids.py check [--json]
    # resoudre un identifiant vers son chemin (ou l'inverse) :
    python scripts/notebook_tools/notebook_ids.py resolve nb-0123456789

Sortie : 0 = propre ; 1 = constats ; 2 = instrument casse (fichier illisible).
"""
from __future__ import annotations

import argparse
import json
import re
import secrets
import sys
from collections.abc import Mapping
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS_ROOT = "MyIA.AI.Notebooks"

ID_PREFIX = "nb-"
ID_HEX_LEN = 10
ID_RE = re.compile(rf"^{ID_PREFIX}[0-9a-f]{{{ID_HEX_LEN}}}$")


# ---------------------------------------------------------------------------
# Chemins
# ---------------------------------------------------------------------------

def iter_notebooks(root: Path = REPO_ROOT) -> list[Path]:
    """Tous les `.ipynb` sous <root>/<NOTEBOOKS_ROOT>, tries pour une sortie stable."""
    base = Path(root) / NOTEBOOKS_ROOT
    if not base.is_dir():
        return []
    return sorted(base.rglob("*.ipynb"))


def _notebooks_base(root: Path) -> Path:
    return (Path(root) / NOTEBOOKS_ROOT).resolve()


def rel_notebook(root: Path, path: Path) -> str:
    """Chemin du carnet relatif a la racine des carnets (forme portable)."""
    return path.resolve().relative_to(_notebooks_base(root)).as_posix()


def _under(path: Path, prefix: Path) -> bool:
    try:
        path.resolve().relative_to(prefix)
        return True
    except ValueError:
        return False


def normalize_series(series: str) -> str:
    """Forme portable d'une sous-serie : relative a la racine des carnets.

    Accepte les DEUX formes -- c'est le piège du remède du gate (la garde
    imprime la forme racine du dépôt `MyIA.AI.Notebooks/...`, alors que
    `mint --series` attend la forme portable) : un `--series` recopié tel quel
    ne correspondait à rien et rendait 0 carnet en silence.
    """
    s = series.strip().lstrip("/").replace("\\", "/")
    if s == NOTEBOOKS_ROOT:
        return ""
    if s.startswith(NOTEBOOKS_ROOT + "/"):
        s = s[len(NOTEBOOKS_ROOT):].lstrip("/")
    return s


def resolve_notebook_path(root: Path, query: str) -> Path | None:
    """Chemin absolu d'un carnet, acceptant les deux formes de chemin.

    Comme `resolve` : on essaie d'abord la forme relative a la racine des
    carnets, puis la forme relative a la racine du dépôt.  None si introuvable.
    """
    base = _notebooks_base(root)
    q = query.strip().replace("\\", "/")
    for cand in (base / q, Path(root) / q):
        if cand.is_file():
            return cand
    return None


# ---------------------------------------------------------------------------
# Lecture
# ---------------------------------------------------------------------------

def read_id(path: Path) -> str | None:
    """L'identifiant `metadata.coursia.id` d'un carnet, ou None s'il en est prive.

    Lecture seule : un json.load ici ne re-serialise rien (l'ecriture est au
    texte, voir insert_id_into_text).
    """
    try:
        nb = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return None
    return id_from_notebook(nb)


def id_from_notebook(notebook: Mapping[str, object]) -> str | None:
    """Extrait l'identifiant déclaré sans lecture ni validation du format."""
    metadata = notebook.get("metadata")
    coursia = metadata.get("coursia") if isinstance(metadata, dict) else None
    if isinstance(coursia, dict):
        ident = coursia.get("id")
        if isinstance(ident, str) and ident:
            return ident
    return None


def load_ids(root: Path = REPO_ROOT) -> dict[Path, str | None]:
    """Carte chemin (absolu) -> identifiant (ou None) pour tous les carnets."""
    return {p: read_id(p) for p in iter_notebooks(root)}


# ---------------------------------------------------------------------------
# Frappe
# ---------------------------------------------------------------------------

def generate_id(existing: set[str]) -> str:
    """Un identifiant `nb-<10 hex>` neuf et hors de `existing` (rejeu sur collision)."""
    while True:
        candidate = ID_PREFIX + secrets.token_hex(ID_HEX_LEN // 2)
        if candidate not in existing:
            return candidate


def _indent_of_first_key(raw: str, brace_index: int) -> int:
    """Espaces d'indentation de la premiere cle sur la ligne suivant le `{`.

    Le pas d'indentation VARIE d'un carnet a l'autre (1 ou 2 espaces par niveau,
    mesure sur l'arbre) : on le DETECTE sur le fichier lui-meme, jamais devine.
    """
    nl = raw.find("\n", brace_index)
    if nl == -1:
        return 0
    line = raw[nl + 1:]
    return len(line) - len(line.lstrip(" "))


def _is_empty_block(raw: str, brace_index: int) -> bool:
    """True si le bloc ouvrant a raw[brace_index] est vide (prochain non-blanc = '}')."""
    j = brace_index + 1
    while j < len(raw) and raw[j] in " \t\r\n":
        j += 1
    return j < len(raw) and raw[j] == "}"


def _insert_first_key(
    raw: str,
    brace_index: int,
    key: str,
    value: str | None = None,
    nested: dict[str, object] | None = None,
) -> str:
    """Insere `key` comme PREMIERE cle du bloc ouvrant a raw[brace_index].

    `value` porte une valeur simple ; `nested` un objet imbrique.  L'insertion
    se fait juste apres le `{`, avant la cle existante ; la virgule finale est
    absente seulement si le bloc etait vide.  La fin de ligne inseree est celle
    du fichier (LF ou CRLF), detectee sur `raw` : insérer un LF dans un fichier
    CRLF produirait un fichier a fins de ligne mixtes (#31081).
    """
    nl = "\r\n" if "\r\n" in raw else "\n"
    empty = _is_empty_block(raw, brace_index)
    ind = 0 if empty else _indent_of_first_key(raw, brace_index)
    pad = " " * ind
    if nested is not None:
        inner = " " * (ind + 2)
        body = nl.join(
            f'{inner}"{k}": {json.dumps(v, ensure_ascii=False)}' for k, v in nested.items()
        )
        block = f'{pad}"{key}": {{{nl}{body}{nl}{pad}}}'
    else:
        block = f'{pad}"{key}": {json.dumps(value, ensure_ascii=False)}'
    tail = "" if empty else ","
    return raw[: brace_index + 1] + f"{nl}{block}{tail}" + raw[brace_index + 1 :]


def _top_level_metadata_brace(raw: str) -> int:
    """Position du `{` ouvrant le bloc `metadata` de NIVEAU RACINE.

    Chaque cellule porte son propre `metadata: {}` ; une recherche naive de
    `"metadata": {` tomberait sur la premiere cellule, pas sur le carnet.  On
    ancre l'indentation sur la premiere cle du document, car des metadonnees
    Papermill peuvent elles-memes contenir une cle `nbformat` imbriquee.
    """
    first_nl = raw.find("\n")
    line = raw[first_nl + 1:] if first_nl != -1 else ""
    pad = line[: len(line) - len(line.lstrip(" \t"))]
    for m in re.finditer(r"^" + re.escape(pad) + r'"metadata"\s*:\s*\{', raw, re.M):
        return raw.index("{", m.end() - 1)
    # Repli : l'ancrage ne trouve rien si la premiere cle du document n'a pas
    # l'indentation du bloc `metadata` racine. Le bloc racine est alors celui de
    # plus faible indentation parmi les candidats -- les blocs de cellule sont
    # toujours plus profonds.
    candidates = list(re.finditer(r"^([ \t]*)\"metadata\"\s*:\s*\{", raw, re.M))
    if candidates:
        m = min(candidates, key=lambda mm: len(mm.group(1)))
        return raw.index("{", m.end() - 1)
    raise ValueError("bloc metadata de niveau racine introuvable")


def insert_id_into_text(raw: str, notebook_id: str) -> str:
    """Insere `metadata.coursia.id` dans le texte d'un carnet, au TEXTE.

    Deux formes :
      - un bloc `coursia` existe deja (les 5 carnets historiques) : `id` devient
        la premiere cle de ce bloc ;
      - sinon : un bloc `coursia` est cree comme premiere cle de `metadata`
        (celui de niveau racine, pas celui d'une cellule).
    Hors la sous-chaine inseree, le texte reste identique octet par octet
    (invariant I1) ; l'indentation est detectee sur le fichier, pas imposee.
    """
    m = re.search(r'"coursia"\s*:\s*\{', raw)
    if m:
        brace = raw.index("{", m.end() - 1)
        return _insert_first_key(raw, brace, "id", value=notebook_id)
    brace = _top_level_metadata_brace(raw)
    return _insert_first_key(raw, brace, "coursia", nested={"id": notebook_id})


def mint_into_file(path: Path, notebook_id: str) -> None:
    """Frappe `notebook_id` dans un carnet : ecriture au texte + re-parse de controle.

    Le controle post-ecriture (re-parse + lecture de l'identifiant) est l'organe
    qui empeche une re-serialisation silencieuse : si le JSON ne re-parses pas ou
    si l'identifiant lu ne vaut pas celui frappe, une erreur est levee avant
    l'ecriture (le fichier n'est pas modifie).

    Lecture et ecriture passent par les OCTETS (#31081) : `Path.read_text` /
    `Path.write_text` appliquent la traduction de fin de ligne de la plateforme
    (`\\r\\n` -> `\\n` a la lecture, `\\n` -> `\\r\\n` a l'ecriture sous Windows),
    ce qui reecrivait tout le carnet en CRLF et violait `eol=lf` sur la copie de
    travail.  En octets, la fin de ligne du fichier est conservee telle quelle.
    """
    raw = path.read_bytes().decode("utf-8")
    new_raw = insert_id_into_text(raw, notebook_id)
    parsed = json.loads(new_raw)  # leve si l'insertion a casse le JSON
    metadata = parsed.get("metadata", {})
    got = metadata.get("coursia", {}).get("id") if isinstance(metadata, dict) else None
    if got != notebook_id:
        raise ValueError(f"controle post-insertion echoué : {got!r} != {notebook_id!r}")
    path.write_bytes(new_raw.encode("utf-8"))


def reissue_into_file(path: Path, old_id: str, new_id: str) -> None:
    """Remplace l'identifiant (copie) d'un carnet par un neuf, au TEXTE (I1).

    L'identifiant est opaque et unique dans l'arbre : on substitute la première
    occurrence de la valeur quotée, puis on re-parse de contrôle.  Ce contrôle
    (re-parse + lecture de l'identifiant) est le même organe que dans
    `mint_into_file` : il empeche une re-serialisation silencieuse.  Lecture et
    ecriture en octets, comme `mint_into_file` (#31081).
    """
    raw = path.read_bytes().decode("utf-8")
    needle = f'"{old_id}"'
    if needle not in raw:
        raise ValueError(f"reissue : identifiant {old_id!r} introuvable dans le texte")
    new_raw = raw.replace(needle, f'"{new_id}"', 1)
    parsed = json.loads(new_raw)
    got = parsed.get("metadata", {}).get("coursia", {}).get("id")
    if got != new_id:
        raise ValueError(f"controle post-reissue echoué : {got!r} != {new_id!r}")
    path.write_bytes(new_raw.encode("utf-8"))


def _reissue_one(root: Path, query: str, apply: bool) -> tuple[int, list[str]]:
    """Remplace l'identifiant (copie) d'UN carnet par un neuf.

    Signature alignee sur `mint` (`count`, `plan`) pour la CLI.  L'identifiant
    neuf est genere hors de TOUS les identifiants existants, donc distinct a la
    fois de la copie et de sa source.  `query` accepte les deux formes de chemin.
    """
    path = resolve_notebook_path(root, query)
    if path is None:
        raise ValueError(
            f"reissue : chemin introuvable {query!r} (formes essayees : "
            f"{NOTEBOOKS_ROOT}/{query} et <depot>/{query})")
    current = read_id(path)
    if current is None:
        raise ValueError(f"reissue : {query} n'a pas d'identifiant a re-issu")
    existing = {v for v in load_ids(root).values() if v}
    ident = generate_id(existing)
    rel = rel_notebook(root, path)
    plan = [f"  ~ {rel} : {current} -> {ident} (reissue : l'identifiant etait une copie)"]
    if apply:
        reissue_into_file(path, current, ident)
    return 1, plan


def _mint_one(root: Path, query: str, apply: bool) -> tuple[int, list[str]]:
    """Frappe UN carnet (fichier unique) sans identifiant (dry-run sans `--apply`).

    `query` accepte les deux formes de chemin (racine des carnets ou racine du
    depot), comme `resolve_notebook_path`.  Un carnet deja identifie n'est pas
    retouche : (0, [ligne explicite]), jamais un 0 silencieux.  ValueError si
    le chemin ne resout aucun carnet.
    """
    path = resolve_notebook_path(root, query)
    if path is None:
        raise ValueError(
            f"mint --notebook {query!r} : carnet introuvable (formes essayees : "
            f"{NOTEBOOKS_ROOT}/{query} et <depot>/{query})")
    rel = rel_notebook(root, path)
    current = read_id(path)
    if current is not None:
        return 0, [f"  = {rel} : deja identifie ({current})"]
    existing = {v for v in load_ids(root).values() if v}
    ident = generate_id(existing)
    plan = [f"  + {rel} <- {ident}"]
    if apply:
        mint_into_file(path, ident)
    return 1, plan


def mint(
    root: Path = REPO_ROOT,
    series: str | None = None,
    apply: bool = False,
    exclude: set[str] | None = None,
    reissue: str | None = None,
    notebook: str | None = None,
) -> tuple[int, list[str]]:
    """Frappe les carnets sans identifiant d'une sous-serie (dry-run sans `--apply`).

    `series` borne la frappe a une sous-serie (chemin relatif a la racine des
    carnets) ; `exclude` est l'ensemble des chemins relatifs a laisser de cote
    (carnets touches par une PR ouverte, pour ne creer aucun conflit).  Retourne
    (nombre de carnets a identifier, plan).

    Avec `reissue=<chemin>` : ne frappe PAS en masse, mais remplace
    l'identifiant (copie) d'UN carnet par un neuf -- le remède du doublon par
    copie que la garde signale.  `ValueError` si le `--series` ne correspond a
    aucun carnet (jamais un 0 en silence) ni si le `--reissue` est introuvable.
    """
    if reissue is not None:
        return _reissue_one(root, reissue, apply)
    if notebook is not None:
        return _mint_one(root, notebook, apply)
    plan: list[str] = []
    scoped = iter_notebooks(root)
    if series:
        prefix = (_notebooks_base(root) / normalize_series(series)).resolve()
        scoped = [p for p in scoped if _under(p, prefix)]
        if not scoped:
            raise ValueError(
                f"mint --series {series!r} : aucun carnet ne correspond a ce chemin "
                f"(forme portable attendue : relative a la racine des carnets, "
                f"ex. `mint --series SymbolicAI/Lean`)")
    excluded = set(exclude or set())
    all_ids = load_ids(root)
    existing = {v for v in all_ids.values() if v}
    count = 0
    for path in scoped:
        rel = rel_notebook(root, path)
        if rel in excluded:
            plan.append(f"  - {rel} : exclu (laisse de cote)")
            continue
        if all_ids.get(path):
            continue  # deja identifie
        ident = generate_id(existing)
        existing.add(ident)
        count += 1
        plan.append(f"  + {rel} <- {ident}")
        if apply:
            mint_into_file(path, ident)
    return count, plan


# ---------------------------------------------------------------------------
# Controle
# ---------------------------------------------------------------------------

def _check_conservation(root: Path, ids: dict[Path, str | None]) -> tuple[list[str], list[str]]:
    """Conservation de l'identifiant a travers les deplacements du registre.

    Pour chaque ligne `ancien -> nouveau` du registre des renommages dont le
    chemin nouveau existe en carnet, le carnet y porte un identifiant bien forme
    (il a survive au deplacement).  Limite documentee : la comparaison
    ancien==nouveau exigerait l'historique git du chemin ancien ; cette tranche
    verifie la presence d'un identifiant valide au chemin nouveau.
    """
    failures: list[str] = []
    notes: list[str] = []
    try:
        from nommage import rename_ledger_io  # noqa: E402  (registre partage, #30717)
        import check_rename_ledger  # noqa: E402
    except ImportError:
        return failures, notes
    sources: list[tuple[str, str]] = []
    for rel, path in rename_ledger_io.ledger_sources(Path(root)):
        try:
            sources.append((rel, path.read_text(encoding="utf-8")))
        except OSError:
            continue
    if not sources:
        return failures, notes
    rows, _ = check_rename_ledger.parse_sources(sources)
    base = _notebooks_base(root)
    repo = Path(root).resolve()
    for row in rows:
        nouveau = str(row["nouveau"])
        # le registre peut porter le chemin relatif a la racine des carnets ou a
        # celle du depot : on essaie les deux formes.
        target = (base / nouveau).resolve()
        if not target.is_file():
            target = (repo / nouveau).resolve()
        if not target.is_file():
            continue
        # le registre porte aussi les deplacements de fichiers compagnons
        # (.py, .png, .md) : seuls les carnets portent un identifiant.
        if target.suffix != ".ipynb":
            continue
        ident = ids.get(target)
        if ident is None:
            failures.append(
                f"conservation : {row['ancien']} -> {nouveau} : le carnet au chemin "
                f"nouveau n'a pas d'identifiant (il l'aurait du a travers le deplacement)")
        elif not ID_RE.match(ident):
            failures.append(
                f"conservation : {nouveau} : identifiant {ident!r} hors format apres "
                f"deplacement depuis {row['ancien']}")
    return failures, notes


def check(root: Path = REPO_ROOT) -> tuple[int, list[str], list[str]]:
    """(code, echecs, notes) : unicite, format, conservation a travers les deplacements.

    - format : tout identifiant present doit valoir `nb-<10 hex>` ;
    - unicite : aucun identifiant n'est porte par deux carnets ;
    - conservation : les carnets deplaces (registre) portent un identifiant valide.
    """
    failures: list[str] = []
    notes: list[str] = []
    ids = load_ids(root)
    by_id: dict[str, list[str]] = {}
    for path, ident in ids.items():
        if ident is None:
            continue
        rel = rel_notebook(root, path)
        if not ID_RE.match(ident):
            failures.append(f"{rel} : identifiant {ident!r} hors format {ID_PREFIX}+{ID_HEX_LEN} hex")
            continue
        by_id.setdefault(ident, []).append(rel)
    for ident, paths in sorted(by_id.items()):
        if len(paths) > 1:
            failures.append(
                f"identifiant {ident} porte par {len(paths)} carnets : " + ", ".join(sorted(paths)))
    cons_failures, cons_notes = _check_conservation(root, ids)
    failures.extend(cons_failures)
    notes.extend(cons_notes)
    code = 1 if failures else 0
    return code, failures, notes


# ---------------------------------------------------------------------------
# Resolution
# ---------------------------------------------------------------------------

def resolve(query: str, root: Path = REPO_ROOT) -> tuple[str | None, list[str]]:
    """Resout `query` : un identifiant -> le chemin ; un chemin -> l'identifiant.

    Retourne (resultat, messages) ; `resultat` est None quand la resolution
    echoue (introuvable ou ambigüe).
    """
    ids = load_ids(root)
    if ID_RE.match(query):
        hits = sorted(rel_notebook(root, p) for p, v in ids.items() if v == query)
        if not hits:
            return None, [f"aucun carnet ne porte l'identifiant {query}"]
        if len(hits) > 1:
            return None, [f"identifiant {query} ambigu ({len(hits)} carnets) : " + ", ".join(hits)]
        return hits[0], []
    base = _notebooks_base(root)
    for cand in (base / query, Path(root) / query):
        if cand.is_file():
            ident = read_id(cand)
            if ident is None:
                return None, [f"{query} n'a pas d'identifiant"]
            return ident, []
    return None, [f"chemin introuvable : {query}"]


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)

    p_mint = sub.add_parser("mint", help="frapper les carnets sans identifiant")
    p_mint.add_argument("--notebook", metavar="CHEMIN",
                        help="frapper UN carnet (fichier unique) ; --series reste le cas de masse")
    p_mint.add_argument("--series", help="sous-serie (chemin relatif a la racine des carnets)")
    p_mint.add_argument("--reissue", metavar="CHEMIN",
                        help="re-issu : remplacer l'identifiant (copie) d'UN carnet par un neuf")
    p_mint.add_argument("--apply", action="store_true", help="ecrire (defaut : dry-run)")
    p_mint.add_argument("--exclude", nargs="*", default=[],
                        help="chemins relatifs a laisser de cote (PR ouverte)")
    p_mint.add_argument("--json", action="store_true", help="sortie JSON")

    p_check = sub.add_parser("check", help="unicite, format, conservation")
    p_check.add_argument("--json", action="store_true", help="sortie JSON")

    p_res = sub.add_parser("resolve", help="resoudre identifiant <-> chemin")
    p_res.add_argument("query")
    p_res.add_argument("--json", action="store_true", help="sortie JSON")

    args = parser.parse_args(argv)

    if args.command == "mint":
        if sum(bool(x) for x in (args.notebook, args.series, args.reissue)) > 1:
            print("mint : --notebook, --series et --reissue sont exclusifs",
                  file=sys.stderr)
            return 2
        try:
            count, plan = mint(REPO_ROOT, args.series, args.apply, set(args.exclude),
                               args.reissue, args.notebook)
        except ValueError as e:
            print(f"mint : {e}", file=sys.stderr)
            return 2
        if args.json:
            print(json.dumps({"applied": args.apply, "count": count, "plan": plan},
                             ensure_ascii=False, indent=2))
        else:
            mode = "FRAPPE" if args.apply else "dry-run"
            print(f"mint ({mode}) : {count} carnet(s) a identifier")
            for line in plan:
                print(line)
        return 0
    if args.command == "check":
        code, failures, notes = check(REPO_ROOT)
        if args.json:
            print(json.dumps({"failures": failures, "notes": notes}, ensure_ascii=False, indent=2))
        else:
            for note in notes:
                print(f"[NOTE] {note}")
            for failure in failures:
                print(f"[FAIL] {failure}")
            print("identifiants propres" if code == 0 else f"{len(failures)} constat(s)")
        return code
    # resolve
    result, messages = resolve(args.query, REPO_ROOT)
    if args.json:
        print(json.dumps({"query": args.query, "result": result, "messages": messages},
                         ensure_ascii=False, indent=2))
    else:
        for msg in messages:
            print(f"[NOTE] {msg}")
        if result is not None:
            print(result)
    return 0 if result is not None else 1


if __name__ == "__main__":
    sys.exit(main())
