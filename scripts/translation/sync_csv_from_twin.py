#!/usr/bin/env python3
"""Aligne la memoire de traduction d'un CSV sur le jumeau deja traduit.

Origine : PR #21496. Le CSV ``text_<lang>`` est la SOURCE de T4
(``render_notebook.py`` substitue les cellules markdown depuis cette colonne),
et ``hash_<lang>`` enregistre le texte du jumeau au moment de la synchro. Quand
une cellule du jumeau est corrigee sans que le CSV suive, deux derives
apparaissent :

- ``text_<lang>`` perime : le prochain re-rendu T4 reinjecte l'ancien texte ;
- ``text_<lang>`` **concatene** : l'ancien texte suivi du nouveau. Le hash ne
  correspond plus, la longueur double, et le re-rendu T4 ecrirait les deux
  versions bout a bout dans le carnet. Cette forme est mesurable : le texte du
  CSV se termine par le texte du jumeau sans lui etre egal.

Cet outil enregistre dans le CSV une traduction **deja presente et relue** dans
le jumeau. Il n'invoque aucun moteur de traduction (T3 est gate, #10043) : il
constate. Il ne restaure pas un texte perdu — quand le CSV porte un contenu
absent du jumeau, il le signale (``CSV_ONLY_CONTENT``) et n'ecrit pas.

Cas legacy (#27148) : des CSV portent un ``text_<lang>`` qui est **l'anglais
d'origine du carnet, d'avant la francisation** (titres courts type
"## Initial configuration"), alors que le jumeau porte la traduction complete
de la source francaise actuelle. La garde ``CSV_ONLY_CONTENT`` les refuse a
raison en temps normal ; le mode ``--realign-legacy <motif>`` les aligne
explicitement depuis le jumeau (le jumeau est la traduction relue), avec un
motif non vide journalise dans le rapport. Ce mode s'utilise dans une PR
portant le **double verrou** du protocole translation-override (#10332) :
label ``translation-override`` ET commentaire ``[TRANSLATION-OVERRIDE] <motif>``
— c'est le guard GitHub qui l'exige des deux, l'outil documente le contrat.
Chaque alignement legacy rapporte un apercu du texte remplace
(``replaced_preview``) pour qualifier le residu : anglais pre-francisation vs
derive ordinaire du jumeau corrige apres ecriture CSV.

Perimetre : cellules **markdown** uniquement. Pour une cellule de code, le CSV
ne porte que les commentaires traduits, pas la source : la recopier serait une
falsification du contrat T1.

Le CSV est ecrit sans reordonner ni reformater : le round-trip des lignes
inchangees doit etre byte-identique, sinon l'outil refuse (rc 2) et n'ecrit
rien.

Mode un couple (``--csv`` + ``--pivot`` + ``--twin``) :
    python scripts/translation/sync_csv_from_twin.py \\
        --csv translations/genai/finetuning.csv \\
        --pivot <carnet pivot>.ipynb --twin <carnet jumeau>_en.ipynb \\
        [--lang en] [--cells id1,id2] [--apply] [--realign-legacy MOTIF] [--json]

Mode « PR entiere » (Epic #29530, fille 3 : le sens retour depot de langue ->
hub) : on donne la racine des deux depots et la liste des jumeaux modifies
(chemins relatifs au depot de langue) :
    python scripts/translation/sync_csv_from_twin.py \\
        --twin-root <CoursIA-en> --pivot-root <CoursIA> \\
        [--changed fichier-liste | jumeau1_en.ipynb jumeau2_en.ipynb ...] \\
        [--lang en] [--apply] [--realign-legacy MOTIF] [--json]

Un jumeau ``<chemin>/Carnet_<lang>.ipynb`` vise le pivot ``<chemin>/Carnet.ipynb``
du hub ; le CSV le referencant est cherche par chemin complet (colonne
``notebook``) parmi ``<pivot-root>/translations/**/*.csv``. Verdicts par cellule
en mode batch : ``IN_SYNC`` ; ``ALIGNED`` (markdown corrige, pivot inchange,
ecrit seulement avec ``--apply``) ; ``PIVOT_DRIFT`` (le ``src_hash`` du pivot ne
correspond plus a la ligne : rien n'est ecrit, decision humaine) ; ``CODE_DIFF``
(cellule de code differant du pivot : jamais recopiee, portage manuel) ;
``TWIN_ONLY_CELL`` (cellule du jumeau absente du CSV) ; ``NO_TWIN_CELL`` /
``NO_PIVOT_CELL`` (cellule du CSV absente d'un cote). En mode batch une
correction ordinaire se classe ``CSV_ONLY_CONTENT`` par :func:`classify` (ancien
texte remplace par un nouveau) : elle s'aligne par defaut, la garde etant
``PIVOT_DRIFT`` ; le verdict d'origine est porte dans ``from``. Verdicts par carnet : ``NO_CSV`` (aucun CSV ne
le reference), ``NO_PIVOT``, ``TWIN_MISSING``, ``NOT_A_TWIN``,
``LANG_COLUMN_MISSING``. L'ecriture est tout-ou-rien sur le lot : un seul CSV
du lot dont le round-trip n'est pas byte-identique refuse toute ecriture.

Sortie : 0 si tout est en phase (ou si ``--apply`` a aligne), 1 si une cellule
cible reste hors phase en mode ``--check`` (ou en batch : tant qu'il reste des
alignements en attente ou des points pour decision humaine), 2 si l'entree est
inutilisable.
"""
from __future__ import annotations

import argparse
import csv
import io
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from extract_cells_to_csv import cell_hash  # noqa: E402  (source unique du hash)

TARGET_COLS = ("src_hash", "text_", "hash_", "src_hash_")


def _cells(nb: dict) -> dict[str, tuple[str, str]]:
    """cell_id -> (texte source, cell_type)."""
    out: dict[str, tuple[str, str]] = {}
    for cell in nb.get("cells") or []:
        cid = cell.get("id")
        if not cid:
            continue
        out[cid] = ("".join(cell.get("source") or []), cell.get("cell_type") or "")
    return out


def _read_csv(path: pathlib.Path) -> tuple[list[str], list[dict[str, str]], bytes]:
    raw = path.read_bytes()
    newline = "\r\n" if b"\r\n" in raw else "\n"
    text = raw.decode("utf-8")
    reader = csv.DictReader(io.StringIO(text, newline=""))
    fieldnames = list(reader.fieldnames or [])
    rows = list(reader)
    # Invariant : un round-trip du CSV non modifie doit etre byte-identique.
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=fieldnames, lineterminator=newline)
    writer.writeheader()
    writer.writerows(rows)
    round_trip_ok = buf.getvalue().encode("utf-8") == raw
    return fieldnames, rows, raw if round_trip_ok else b""


def classify(row: dict[str, str], twin_text: str, lang: str) -> str:
    """Verdict pour une ligne au regard du texte du jumeau."""
    csv_text = (row.get(f"text_{lang}") or "").strip()
    twin = (twin_text or "").strip()
    if not twin:
        return "NO_TWIN_TEXT"
    if csv_text == twin:
        return "IN_SYNC"
    if csv_text.endswith(twin):
        return "CONCATENATED"
    if twin in csv_text:
        return "CONTAINS_TWIN"
    if not csv_text:
        return "CSV_EMPTY"
    return "CSV_ONLY_CONTENT"


def _path_targets(brut: object, target_posix: str) -> bool:
    """Vrai si le chemin CSV ``brut`` vise exactement ``target_posix``.

    Jamais le seul basename : dans partner-course.csv, quatre carnets
    distincts partagent ``research.ipynb`` -- le filtre historique par
    basename reecrivait les lignes des autres carnets avec le jumeau
    du pivot (#27148, c.7026312711). Discriminant = chemin complet :
    egalite exacte, ou suffixe dont le cote le plus court porte au
    moins un repertoire (pivot absolu vs ligne relative au depot, et
    inversement).
    """
    nb = str(brut or "").strip()
    if not nb:
        return False
    if nb == target_posix:
        return True
    if "/" in nb and target_posix.endswith("/" + nb):
        return True
    if "/" in target_posix and nb.endswith("/" + target_posix):
        return True
    return False


def _newline_of(path: pathlib.Path) -> str:
    return "\r\n" if b"\r\n" in path.read_bytes() else "\n"


def _serialize(fieldnames: list[str], rows: list[dict[str, str]], newline: str) -> bytes:
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=fieldnames, lineterminator=newline)
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue().encode("utf-8")


# --------------------------------------------------------------------------
# Mode « PR entiere » (Epic #29530, fille 3)
# --------------------------------------------------------------------------

BATCH_COLUMNS = ("text_{lang}", "hash_{lang}", "src_hash_{lang}", "src_hash")
# Verdicts de cellule qui demandent une decision ou un geste humain.
HUMAN_CELL_VERDICTS = ("PIVOT_DRIFT", "CODE_DIFF", "TWIN_ONLY_CELL",
                       "NO_TWIN_CELL", "NO_PIVOT_CELL")
# Verdicts de carnet hors retour automatique.
NOTEBOOK_SKIP_VERDICTS = ("NO_CSV", "NO_PIVOT", "TWIN_MISSING", "NOT_A_TWIN",
                          "LANG_COLUMN_MISSING", "READ_ERROR")


class _CsvDoc:
    """Un CSV du lot : colonnes, lignes, etat de lecture."""

    def __init__(self, path: pathlib.Path) -> None:
        self.path = path
        self.fieldnames: list[str] = []
        self.rows: list[dict[str, str]] = []
        self.round_trip_ok = False
        self.read_error = ""
        try:
            self.fieldnames, self.rows, raw_ok = _read_csv(path)
            self.round_trip_ok = bool(raw_ok)
        except (OSError, UnicodeDecodeError, csv.Error) as exc:
            self.read_error = str(exc)


def _twin_to_pivot_rel(twin_rel: str, lang: str) -> str | None:
    """``a/Carnet_<lang>.ipynb`` -> ``a/Carnet.ipynb`` ; None si pas un jumeau."""
    p = pathlib.PurePosixPath(twin_rel.strip().replace("\\", "/"))
    suffix = f"_{lang}"
    if not p.name.endswith(suffix + ".ipynb") or p.name == suffix + ".ipynb":
        return None
    return (p.parent / f"{p.name[:-len(suffix + '.ipynb')]}.ipynb").as_posix()


def _read_changed_list(path: pathlib.Path) -> list[str]:
    out: list[str] = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            out.append(line)
    return out


def _load_cells(path: pathlib.Path) -> dict[str, tuple[str, str]] | None:
    try:
        return _cells(json.loads(path.read_text(encoding="utf-8")))
    except (OSError, ValueError):
        return None


def _build_csv_index(csv_docs: dict[pathlib.Path, _CsvDoc]) -> dict[str, list[tuple[pathlib.Path, int]]]:
    """pivot (POSIX relatif au hub) -> [(csv, index de ligne)]."""
    index: dict[str, list[tuple[pathlib.Path, int]]] = {}
    for doc in csv_docs.values():
        if doc.read_error:
            continue
        for i, row in enumerate(doc.rows):
            nb = str(row.get("notebook") or "").strip()
            if nb:
                index.setdefault(nb, []).append((doc.path, i))
    return index


def _classify_batch_cell(row: dict[str, str], pivot_cells: dict[str, tuple[str, str]],
                         twin_cells: dict[str, tuple[str, str]], lang: str,
                         realign: bool) -> tuple[str, str | None, dict[str, object]]:
    """Verdict d'une ligne CSV au regard du couple pivot/jumeau du lot.

    Renvoie ``(verdict, verdict_classify, extra)``. Le verdict ``ALIGNED`` ne
    depend pas de ``--apply`` : c'est l'etat propose ; l'ecriture decide plus tard.
    """
    cid = row.get("cell_id") or ""
    extra: dict[str, object] = {}
    twin_cell = twin_cells.get(cid)
    pivot_cell = pivot_cells.get(cid)
    if twin_cell is None:
        return "NO_TWIN_CELL", None, extra
    twin_text, twin_type = twin_cell
    if pivot_cell is None:
        return "NO_PIVOT_CELL", None, extra
    pivot_text, _ = pivot_cell
    if twin_type != "markdown":
        if twin_text != pivot_text:
            return "CODE_DIFF", None, extra
        return "IN_SYNC", "IN_SYNC", extra
    base = classify(row, twin_text, lang)
    if base == "NO_TWIN_TEXT":
        # Source vide du cote langue : comme en mode un couple (SKIP_NO_TWIN_TEXT),
        # rien n'est ecrit -- aligner ici viderait la colonne du CSV.
        return "SKIP_NO_TWIN_TEXT", base, extra
    if base == "IN_SYNC":
        # Traduction inchangee : le retour n'a rien a faire, meme si le pivot a
        # bouge depuis (c'est le T2 du hub qui le signale, pas le sens retour).
        extra["pivot_drift"] = (row.get("src_hash") or "") != cell_hash(pivot_text)
        return "IN_SYNC", base, extra
    if (row.get("src_hash") or "") != cell_hash(pivot_text):
        # Cas 3 du plan : le pivot a bouge depuis la generation ET la
        # traduction a ete corrigee -- aucune resolution automatique.
        return "PIVOT_DRIFT", base, extra
    # Ici le pivot n'a pas bouge : le texte du jumeau est la traduction relue
    # (le declencheur du retour est une PR fusionnee sur le depot de langue).
    # Une correction ordinaire se classe CSV_ONLY_CONTENT (ancien texte remplace
    # par un nouveau) : en mode batch elle s'aligne par defaut, la garde etant
    # PIVOT_DRIFT -- contrairement au mode un couple, ou CSV_ONLY_CONTENT exige
    # --realign-legacy.
    return "ALIGNED", base, extra


def _run_batch(args: argparse.Namespace) -> int:
    lang = args.lang
    realign = args.realign_legacy is not None
    twin_root: pathlib.Path = args.twin_root
    pivot_root: pathlib.Path = args.pivot_root
    if not twin_root.is_dir():
        print(f"ERROR : --twin-root introuvable : {twin_root}", file=sys.stderr)
        return 2
    if not pivot_root.is_dir():
        print(f"ERROR : --pivot-root introuvable : {pivot_root}", file=sys.stderr)
        return 2
    try:
        if args.changed:
            twin_rels = _read_changed_list(args.changed)
        else:
            twin_rels = list(args.twins)
    except OSError as exc:
        print(f"ERROR : lecture de la liste --changed : {exc}", file=sys.stderr)
        return 2
    # Dedup en conservant l'ordre.
    seen: set[str] = set()
    twins: list[str] = []
    for t in twin_rels:
        key = t.strip().replace("\\", "/")
        if key and key not in seen:
            seen.add(key)
            twins.append(key)
    if not twins:
        print("ERROR : mode batch sans jumeau (ni --changed ni chemin en argument).",
              file=sys.stderr)
        return 2

    translations_root = pivot_root / "translations"
    if not translations_root.is_dir():
        print(f"ERROR : {translations_root} introuvable sous --pivot-root.", file=sys.stderr)
        return 2
    csv_docs: dict[pathlib.Path, _CsvDoc] = {
        p: _CsvDoc(p) for p in sorted(translations_root.rglob("*.csv"))}
    index = _build_csv_index(csv_docs)

    notebooks: list[dict[str, object]] = []
    cells: list[dict[str, object]] = []
    pending: dict[pathlib.Path, list[dict[str, str]]] = {}
    touched: set[pathlib.Path] = set()
    required_cols = [c.format(lang=lang) for c in BATCH_COLUMNS]

    for twin_rel in twins:
        nb_entry: dict[str, object] = {"twin": twin_rel, "lang": lang}
        notebooks.append(nb_entry)
        pivot_rel = _twin_to_pivot_rel(twin_rel, lang)
        if pivot_rel is None:
            nb_entry["verdict"] = "NOT_A_TWIN"
            continue
        nb_entry["pivot"] = pivot_rel
        twin_path = twin_root / pathlib.PurePosixPath(twin_rel)
        pivot_path = pivot_root / pathlib.PurePosixPath(pivot_rel)
        # D'abord la reference CSV : un carnet propose dans le depot de langue
        # sans pivot ni ligne (nouveau carnet dans la langue) est NO_CSV, hors
        # retour automatique -- le motif le plus en amont est le plus utile.
        hits = []
        for nb_key, locs in index.items():
            if _path_targets(nb_key, pivot_rel):
                hits.extend(locs)
        if not hits:
            nb_entry["verdict"] = "NO_CSV"
            continue
        if not twin_path.is_file():
            nb_entry["verdict"] = "TWIN_MISSING"
            continue
        if not pivot_path.is_file():
            nb_entry["verdict"] = "NO_PIVOT"
            continue
        csvs = sorted({doc_path for doc_path, _ in hits})
        nb_entry["csvs"] = [p.relative_to(pivot_root).as_posix() for p in csvs]
        lacking = [p.name for p in csvs
                   if any(c not in csv_docs[p].fieldnames for c in required_cols)]
        if lacking:
            nb_entry["verdict"] = "LANG_COLUMN_MISSING"
            nb_entry["detail"] = lacking
            continue
        broken = [p for p in csvs if csv_docs[p].read_error]
        if broken:
            nb_entry["verdict"] = "READ_ERROR"
            nb_entry["detail"] = [f"{p.name} : {csv_docs[p].read_error}" for p in broken]
            continue
        touched.update(csvs)
        twin_cells = _load_cells(twin_path) or {}
        pivot_cells = _load_cells(pivot_path) or {}
        nb_entry["verdict"] = "SCANNED"
        csv_cell_ids: set[str] = set()
        counts: dict[str, int] = {}
        for doc_path, row_idx in hits:
            doc = csv_docs[doc_path]
            row = doc.rows[row_idx]
            cid = row.get("cell_id") or ""
            csv_cell_ids.add(cid)
            verdict, base, extra = _classify_batch_cell(row, pivot_cells, twin_cells,
                                                         lang, realign)
            entry: dict[str, object] = {
                "twin": twin_rel, "csv": doc_path.relative_to(pivot_root).as_posix(),
                "cell": cid, "verdict": verdict,
            }
            if base is not None and base != verdict:
                entry["from"] = base
            entry.update(extra)
            if verdict == "ALIGNED":
                twin_text = twin_cells[cid][0]
                pivot_text = pivot_cells[cid][0]
                if args.apply:
                    row[f"text_{lang}"] = twin_text
                    row[f"hash_{lang}"] = cell_hash(twin_text)
                    row["src_hash"] = cell_hash(pivot_text)
                    row[f"src_hash_{lang}"] = cell_hash(pivot_text)
                    pending.setdefault(doc_path, []).append(row)
                entry["written"] = False
            cells.append(entry)
            counts[verdict] = counts.get(verdict, 0) + 1
        # Cellules du jumeau absentes du CSV (nouvelle cellule proposee dans la
        # langue) : listee, jamais ecrite -- le CSV n'a pas de ligne pour elle.
        for cid, (_, ctype) in twin_cells.items():
            if cid not in csv_cell_ids:
                cells.append({"twin": twin_rel, "csv": None, "cell": cid,
                              "verdict": "TWIN_ONLY_CELL", "cell_type": ctype})
                counts["TWIN_ONLY_CELL"] = counts.get("TWIN_ONLY_CELL", 0) + 1
        nb_entry["cells"] = counts

    # Tout-ou-rien : un CSV du lot au round-trip non byte-identique (ou illisible)
    # refuse toute ecriture.
    bad = sorted(p.relative_to(pivot_root).as_posix() for p in touched
                 if not csv_docs[p].round_trip_ok)
    written: list[str] = []
    post_failed: list[str] = []
    if bad:
        print("ERROR : round-trip CSV non byte-identique pour " + "; ".join(bad)
              + " -- ecriture refusee pour tout le lot (tout-ou-rien).", file=sys.stderr)
    elif args.apply and pending:
        payloads: dict[pathlib.Path, bytes] = {}
        for doc_path in pending:
            doc = csv_docs[doc_path]
            payloads[doc_path] = _serialize(doc.fieldnames, doc.rows, _newline_of(doc_path))
        for doc_path, data in payloads.items():
            doc_path.write_bytes(data)
            written.append(doc_path.relative_to(pivot_root).as_posix())
        # Postcondition : chaque CSV ecrit relit avec un round-trip byte-identique.
        post_failed: list[str] = []
        for doc_path, data in payloads.items():
            if doc_path.read_bytes() != data or not _read_csv(doc_path)[2]:
                # Le lot est deja ecrit : le rapport est emis avant le retour 2,
                # pour que l'etat reel des CSV reste lisible.
                post_failed.append(doc_path.relative_to(pivot_root).as_posix())
                print(f"ERROR : post-condition round-trip non tenue pour "
                      f"{post_failed[-1]}.", file=sys.stderr)
        for c in cells:
            if c["verdict"] == "ALIGNED" and c["csv"] in written:
                c["written"] = True

    human = [c for c in cells if c["verdict"] in HUMAN_CELL_VERDICTS]
    skipped = [n for n in notebooks if n["verdict"] in NOTEBOOK_SKIP_VERDICTS]
    aligned = [c for c in cells if c["verdict"] == "ALIGNED"]
    totals: dict[str, int] = {}
    for c in cells:
        totals[c["verdict"]] = totals.get(c["verdict"], 0) + 1
    for n in notebooks:
        totals[n["verdict"]] = totals.get(n["verdict"], 0) + 1

    if args.json:
        payload: dict[str, object] = {
            "mode": "batch", "lang": lang, "apply": bool(args.apply),
            "notebooks": notebooks, "cells": cells, "totals": totals,
            "aligned": len(aligned), "aligned_written": sum(1 for c in aligned if c.get("written")),
            "pending_human": len(human) + len(skipped),
            "csvs_written": written, "round_trip_failed": bad,
            "post_condition_failed": post_failed,
        }
        if realign:
            payload["realign_legacy_motif"] = args.realign_legacy
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"[batch] jumeaux : {len(notebooks)}  alignements : {len(aligned)}"
              f" (ecrits : {sum(1 for c in aligned if c.get('written'))})"
              f"  decision humaine : {len(human)} cellule(s), {len(skipped)} carnet(s)")
        if realign:
            print(f"mode realign-legacy : {args.realign_legacy}")
        for n in notebooks:
            if n["verdict"] != "SCANNED":
                detail = f" -- {n['detail']}" if n.get("detail") else ""
                print(f"  [{n['verdict']}] {n['twin']}{detail}")
        for c in cells:
            if c["verdict"] != "IN_SYNC":
                mark = " (ecrit)" if c.get("written") else ""
                extra = f" (from {c['from']})" if "from" in c else ""
                print(f"  [{c['verdict']}] {c['twin']} :: {c['cell']}{extra}{mark}")

    if bad or post_failed:
        return 2
    pending_align = [c for c in aligned if not c.get("written")]
    return 0 if not (pending_align or human or skipped) else 1


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--csv", default=None, type=pathlib.Path,
                    help="mode un couple : le CSV a aligner")
    ap.add_argument("--pivot", default=None, type=pathlib.Path,
                    help="mode un couple : le carnet pivot (hub)")
    ap.add_argument("--twin", default=None, type=pathlib.Path,
                    help="mode un couple : le carnet jumeau")
    ap.add_argument("--twin-root", default=None, type=pathlib.Path,
                    help="mode batch : racine du depot de langue")
    ap.add_argument("--pivot-root", default=None, type=pathlib.Path,
                    help="mode batch : racine du hub (contient translations/)")
    ap.add_argument("--changed", default=None, type=pathlib.Path,
                    help="mode batch : fichier liste des jumeaux modifies (un chemin "
                         "relatif par ligne, '#' = commentaire)")
    ap.add_argument("twins", nargs="*", default=[],
                    help="mode batch : chemins relatifs des jumeaux modifies")
    ap.add_argument("--lang", default="en", help="langue cible (defaut en)")
    ap.add_argument("--cells", default=None,
                    help="liste d'ids de cellules separees par des virgules (defaut : toutes)")
    ap.add_argument("--apply", action="store_true", help="ecrire les alignements (defaut : constat seul)")
    ap.add_argument("--realign-legacy", default=None, metavar="MOTIF",
                    help="aligner aussi les CSV_ONLY_CONTENT (anglais pre-francisation, "
                         "#27148) depuis le jumeau ; MOTIF non vide exigé et journalisé — "
                         "la PR porte le double verrou #10332 (label translation-override "
                         "+ commentaire [TRANSLATION-OVERRIDE])")
    ap.add_argument("--json", action="store_true", help="sortie machine")
    args = ap.parse_args(argv)
    realign = args.realign_legacy is not None
    if realign and not args.realign_legacy.strip():
        print("ERROR : --realign-legacy exige un motif non vide (audit trail, #10332).",
              file=sys.stderr)
        return 2

    batch = args.twin_root is not None or args.pivot_root is not None \
        or args.changed is not None or bool(args.twins)
    single = args.csv is not None or args.pivot is not None \
        or args.twin is not None or args.cells is not None
    if batch and single:
        print("ERROR : mode un couple (--csv/--pivot/--twin/--cells) et mode batch "
              "(--twin-root/--pivot-root/--changed/jumeaux) sont exclusifs.",
              file=sys.stderr)
        return 2
    if batch:
        if args.twin_root is None or args.pivot_root is None:
            print("ERROR : mode batch exige --twin-root et --pivot-root.", file=sys.stderr)
            return 2
        return _run_batch(args)
    if not (args.csv is not None and args.pivot is not None and args.twin is not None):
        print("ERROR : mode un couple exige --csv, --pivot et --twin.", file=sys.stderr)
        return 2

    try:
        fieldnames, rows, raw_ok = _read_csv(args.csv)
    except OSError as exc:
        print(f"ERROR : lecture CSV : {exc}", file=sys.stderr)
        return 2
    if not raw_ok:
        print("ERROR : round-trip CSV non byte-identique, ecriture refusee "
              "(format inattendu).", file=sys.stderr)
        return 2

    pivot = _cells(json.loads(args.pivot.read_text(encoding="utf-8")))
    twin = _cells(json.loads(args.twin.read_text(encoding="utf-8")))
    pivot_rel = args.pivot.as_posix()
    pivot_posix = pathlib.PurePosixPath(pivot_rel).as_posix()

    def _row_vise_pivot(brut: object) -> bool:
        """Vrai si la ligne CSV vise exactement le carnet pivot demande (voir
        :func:`_path_targets`, motif #27148)."""
        return _path_targets(brut, pivot_posix)
    wanted = {c.strip() for c in args.cells.split(",")} if args.cells else None
    lang = args.lang

    for col in (f"text_{lang}", f"hash_{lang}", f"src_hash_{lang}", "src_hash"):
        if col not in fieldnames:
            print(f"ERROR : colonne {col!r} absente du CSV.", file=sys.stderr)
            return 2

    report: list[dict[str, object]] = []
    changed = 0
    changed_legacy = 0
    alignable = ("CONCATENATED", "CSV_EMPTY", "NO_TWIN_TEXT")
    if realign:
        alignable = alignable + ("CSV_ONLY_CONTENT",)
    for row in rows:
        if not _row_vise_pivot(row.get("notebook")):
            continue
        cid = row.get("cell_id") or ""
        if wanted is not None and cid not in wanted:
            continue
        twin_text, twin_type = twin.get(cid, ("", ""))
        pivot_text, _ = pivot.get(cid, ("", ""))
        if twin_type != "markdown":
            report.append({"cell": cid, "verdict": "SKIP_NOT_MARKDOWN"})
            continue
        verdict = classify(row, twin_text, lang)
        entry = {
            "cell": cid,
            "verdict": verdict,
            "csv_len": len((row.get(f"text_{lang}") or "").strip()),
            "twin_len": len(twin_text.strip()),
        }
        if verdict in alignable and args.apply:
            if verdict == "NO_TWIN_TEXT":
                entry["verdict"] = "SKIP_NO_TWIN_TEXT"
                report.append(entry)
                continue
            if verdict == "CSV_ONLY_CONTENT":
                # Qualification du residu (#27148, demande 3) : apercu du texte
                # remplace — anglais pre-francisation vs derive ordinaire.
                replaced = (row.get(f"text_{lang}") or "").strip()
                entry["replaced_preview"] = replaced[:80]
            row[f"text_{lang}"] = twin_text
            row[f"hash_{lang}"] = cell_hash(twin_text)
            row["src_hash"] = cell_hash(pivot_text)
            row[f"src_hash_{lang}"] = cell_hash(pivot_text)
            changed += 1
            entry["verdict"] = "ALIGNED_LEGACY" if verdict == "CSV_ONLY_CONTENT" else "ALIGNED"
            entry["from"] = verdict
            if verdict == "CSV_ONLY_CONTENT":
                changed_legacy += 1
        report.append(entry)

    if args.apply and changed:
        buf = io.StringIO()
        newline = "\r\n" if b"\r\n" in args.csv.read_bytes() else "\n"
        writer = csv.DictWriter(buf, fieldnames=fieldnames, lineterminator=newline)
        writer.writeheader()
        writer.writerows(rows)
        args.csv.write_bytes(buf.getvalue().encode("utf-8"))

    blocking = [r for r in report
                if r["verdict"] in ("CONCATENATED", "CSV_ONLY_CONTENT", "CONTAINS_TWIN", "CSV_EMPTY")]
    if args.json:
        payload: dict[str, object] = {"cells": report, "aligned": changed,
                                      "out_of_phase": len(blocking)}
        if realign:
            payload["realign_legacy_motif"] = args.realign_legacy
            payload["aligned_legacy"] = changed_legacy
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"lignes evaluees : {len(report)}  alignees : {changed}  hors phase : {len(blocking)}")
        if realign:
            print(f"mode realign-legacy ({changed_legacy} legacy) : {args.realign_legacy}")
        for r in report:
            if r["verdict"] != "IN_SYNC":
                extra = f" (csv {r.get('csv_len')} vs jumeau {r.get('twin_len')})" if "csv_len" in r else ""
                if "replaced_preview" in r:
                    extra += f" remplace : {r['replaced_preview']!r}"
                print(f"  [{r['verdict']}] {r['cell']}{extra}")

    return 0 if not blocking else 1


if __name__ == "__main__":
    sys.exit(main())
