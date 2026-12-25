#!/usr/bin/env python3
"""Garde d'integrite du ledger des renommages (docs/reference/rename-ledger.tsv).

Le ledger est un TSV append-only (colonnes ancien/nouveau/date/lane) ecrit en
parallele par plusieurs lanes : chaque renommage de carnet y ajoute une ligne en
fin de fichier. Depuis l'entree `.gitattributes` `merge=union`, un merge local
de deux branches qui ont chacune ajoute des lignes **concatene** les deux bouts
sans juger : le driver ne peut pas distinguer une histoire legitime d'un artefact
de fusion. Cette garde est la moitie porteuse du dispositif (GO ai-01,
2026-11-16) : elle echoue sur les deux signatures d'un artefact d'union --

- **cle source dupliquee** : `ancien` apparaissant sur deux lignes (deux lanes
  ayant renomme le meme carnet de deux facons, concatenees sans conflit) ;
- **cycle sans dates strictement croissantes** : un aller-retour X->Y puis Y->X
  dont les dates ne montent pas autour de la boucle. Un cycle a dates
  strictement croissantes est une histoire legitime (renommages iteratifs d'un
  meme carnet, p. ex. les iterations de structure de dossier ICT 2026-10-26 ->
  2026-10-28 -> 2026-11-15) et passe, avec une note.

Echoue aussi sur toute ligne malformee (colonnes != 4, ligne vide, date hors
format ISO YYYY-MM-DD) : une union qui collee des fragments produit aussi ces
formes.

Depuis #30717, le registre est en **un fichier par deplacement** : le fichier
historique `docs/reference/rename-ledger.tsv` est gele (lu, jamais reecrit) et
`docs/reference/rename-ledger.d/*.tsv` recoit les nouveaux deplacements. La
garde controle donc l'UNION des deux, avec les memes regles de forme et
d'unicite, et refuse en plus que le fichier gele gagne une ligne au-dela de sa
base de reference (`FROZEN_ROW_COUNT`) : une PR qui y aurait encore ajoute
doit passer par `nommage/rename_ledger_io.py absorb`.

Codes retour : 0 = propre, 1 = constats, 2 = ledger illisible (chemin,
encodage) ou registre introuvable. Convention des gardes du depot : un
fichier introuvable n'est pas un constat, c'est un instrument casse.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from nommage import rename_ledger_io  # noqa: E402  (import apres le sys.path)

HEADER = "ancien\tnouveau\tdate\tlane"
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
LEDGER_RELPATH = Path(rename_ledger_io.FROZEN_RELPATH)
LEDGER_DIR_RELPATH = Path(rename_ledger_io.DIR_RELPATH)
FROZEN_ROW_COUNT = rename_ledger_io.FROZEN_ROW_COUNT
REPO_ROOT = Path(__file__).resolve().parents[2]


def parse_ledger(text: str) -> tuple[list[str], list[dict[str, str | int]], list[str]]:
    """Decoupe le ledger en lignes, lignes valides, et messages d'erreur.

    Une ligne valide porte exactement 4 colonnes separees par des tabulations,
    une date ISO, et des champs non vides. Les lignes invalides produisent un
    message cite (numero + contenu), pas une exception.
    """
    lines = text.split("\n")
    rows: list[dict[str, str | int]] = []
    errors: list[str] = []
    # La derniere ligne d'un fichier fini par \\n est vide par construction :
    # elle n'est pas une ligne du ledger et ne compte pas comme malformee.
    body = lines[1:-1] if lines and lines[-1] == "" else lines[1:]
    for offset, raw in enumerate(body, start=2):
        if not raw.strip():
            errors.append(f"ligne {offset}: ligne vide (une union ou une edition "
                          f"manuelle a laisse une ligne blanche)")
            continue
        fields = raw.split("\t")
        if len(fields) != 4:
            errors.append(f"ligne {offset}: {len(fields)} colonnes au lieu de 4 "
                          f"(contenu: {raw!r})")
            continue
        ancien, nouveau, date, lane = fields
        if not ancien or not nouveau or not lane:
            errors.append(f"ligne {offset}: colonne vide (contenu: {raw!r})")
            continue
        if not DATE_RE.match(date):
            errors.append(f"ligne {offset}: date {date!r} hors format YYYY-MM-DD")
            continue
        rows.append({"ancien": ancien, "nouveau": nouveau, "date": date,
                     "lane": lane, "line": offset})
    return lines, rows, errors


def _where(row: dict[str, str | int]) -> str:
    """Position d'une ligne : `<source>:<numero>` quand la source est connue."""
    source = str(row.get("source", "") or "")
    return f"{source}:{row['line']}" if source else f"ligne {row['line']}"


def find_duplicate_sources(rows: list[dict[str, str | int]]) -> list[str]:
    """Cle `ancien` vue deux fois : la signature directe d'un artefact d'union.

    Deux lanes qui renomment le meme carnet produisent deux lignes de meme
    source ; le driver union les concatene sans conflit, et le ledger ne dit
    plus lequel des deux renommages a eu lieu. Depuis #30717, la recherche
    porte sur l'UNION du fichier gele et du repertoire : deux PRs qui
    renommeraient le meme carnet dans deux fichiers differents produisent la
    meme duplication.
    """
    seen: dict[str, dict[str, str | int]] = {}
    messages: list[str] = []
    for row in rows:
        ancien = str(row["ancien"])
        if ancien in seen:
            messages.append(
                f"cle source dupliquee {ancien!r}: {_where(seen[ancien])} et "
                f"{_where(row)} -> {row['nouveau']!r} (deux renommages du "
                f"meme carnet coexistent dans le registre)")
        else:
            seen[ancien] = row
    return messages


def find_cycles(rows: list[dict[str, str | int]]) -> tuple[list[list[dict[str, str | int]]], dict[str, int]]:
    """Detecte les cycles du graphe ancien -> nouveau (DFS a marques d'etat).

    Retourne chaque cycle une seule fois, comme une liste de lignes dans
    l'ordre du parcours, plus l'index de chaque ligne dans `rows` (pour
    re-ordonner le cycle par date a l'affichage).
    """
    by_source: dict[str, dict[str, str | int]] = {}
    for row in rows:
        by_source[str(row["ancien"])] = row
    state: dict[str, int] = {}  # 1 = dans le chemin courant, 2 = fini
    path: list[dict[str, str | int]] = []
    index_of: dict[str, int] = {}
    cycles: list[list[dict[str, str | int]]] = []

    def visit(node: str) -> None:
        mark = state.get(node)
        if mark == 1:
            start = next(i for i, r in enumerate(path) if str(r["ancien"]) == node)
            cycles.append(list(path[start:]))
            return
        if mark == 2 or node not in by_source:
            return
        state[node] = 1
        row = by_source[node]
        index_of[str(row["ancien"])] = len(path)
        path.append(row)
        visit(str(row["nouveau"]))
        path.pop()
        state[node] = 2

    for source in by_source:
        if source not in state:
            visit(source)
    return cycles, index_of


def cycle_verdicts(cycles: list[list[dict[str, str | int]]]) -> tuple[list[str], list[str]]:
    """Classe chaque cycle : dates toutes distinctes = histoire legitime.

    Une boucle triee par date est strictement croissante si et seulement si
    ses dates sont toutes distinctes : le carnet a ete renomme, encore renomme
    plus tard, et fini par revenir -- chaque arete plus tardive que la
    precedente. Une union qui colle deux branches qui ont renomme le meme
    jour produit des dates repetees dans la boucle -- c'est le critere
    d'echec. Limite documentee : un artefact a dates toutes distinctes est
    indiscernable d'une histoire coherente et passe.
    """
    failures: list[str] = []
    notes: list[str] = []
    for cycle in cycles:
        if len(cycle) == 1:
            row = cycle[0]
            failures.append(
                f"auto-renommage {row['ancien']}->{row['nouveau']} "
                f"({_where(row)}) : renommer un carnet vers son propre nom "
                f"n'est pas une histoire legitime")
            continue
        ordered = sorted(cycle, key=lambda r: str(r["date"]))
        chain = " -> ".join(f"{r['ancien']}->{r['nouveau']}" for r in ordered)
        dates = [str(r["date"]) for r in ordered]
        loop = dates + [dates[0]]
        if all(dates[i] < dates[i + 1] for i in range(len(dates) - 1)):
            notes.append(f"cycle legitime (dates croissantes {dates}): {chain}")
        else:
            failures.append(
                f"cycle de renommage sans dates croissantes ({dates}): {chain} "
                f"-- signature d'un artefact d'union (aller-retour colle)")
    return failures, notes


def check_ledger(text: str) -> tuple[int, list[str], list[str]]:
    """Retourne (code retour, echecs, notes) pour le contenu du ledger."""
    lines, rows, errors = parse_ledger(text)
    if not lines or lines[0] != HEADER:
        errors.insert(0, f"en-tete attendu {HEADER!r}, lu {lines[0] if lines else '<vide>'!r}")
    failures = list(errors)
    failures.extend(find_duplicate_sources(rows))
    cycles, _ = find_cycles(rows)
    cycle_failures, notes = cycle_verdicts(cycles)
    failures.extend(cycle_failures)
    code = 1 if failures else 0
    return code, failures, notes


def parse_sources(
    sources: list[tuple[str, str]],
) -> tuple[list[dict[str, str | int]], list[str]]:
    """Lignes et erreurs de forme de l'UNION des fichiers du registre.

    `sources` porte `(chemin relatif, texte)`. Chaque fichier doit commencer
    par l'en-tete exact : une union peut le repeter, c'est un constat -- pas
    une ligne de donnees a ignorer. Les error messages citent
    `<source>:<numero>` pour que la ligne se retrouve dans le fichier.
    """
    rows: list[dict[str, str | int]] = []
    errors: list[str] = []
    for source, text in sources:
        lines = text.split("\n")
        if lines and lines[-1] == "":
            lines = lines[:-1]
        if not lines:
            errors.append(f"{source}: fichier vide (en-tete attendu)")
            continue
        has_header = lines[0] == HEADER
        if not has_header:
            errors.append(f"{source}: en-tete attendu {HEADER!r}, lu {lines[0]!r}")
        body = lines[1:] if has_header else lines
        first_number = 2 if has_header else 1
        for number, raw in enumerate(body, start=first_number):
            where = f"{source}:{number}"
            if raw == HEADER:
                errors.append(
                    f"{where}: en-tete repete (une union a concatene deux "
                    f"fichiers du registre)")
                continue
            if not raw.strip():
                errors.append(
                    f"{where}: ligne vide (une union ou une edition manuelle "
                    f"a laisse une ligne blanche)")
                continue
            fields = raw.split("\t")
            if len(fields) != 4:
                errors.append(
                    f"{where}: {len(fields)} colonnes au lieu de 4 "
                    f"(contenu: {raw!r})")
                continue
            ancien, nouveau, date, lane = fields
            if not ancien or not nouveau or not lane:
                errors.append(f"{where}: colonne vide (contenu: {raw!r})")
                continue
            if not DATE_RE.match(date):
                errors.append(f"{where}: date {date!r} hors format YYYY-MM-DD")
                continue
            rows.append({"ancien": ancien, "nouveau": nouveau, "date": date,
                         "lane": lane, "line": number, "source": source})
    return rows, errors


def check_frozen_baseline(
    rows: list[dict[str, str | int]],
    baseline_count: int,
    frozen_source: str = rename_ledger_io.FROZEN_RELPATH,
) -> list[str]:
    """Le fichier gele n'a pas gagne de ligne au-dela de sa base de reference.

    C'est la porte qui force les PRs en vol a passer d'elles-memes au
    repertoire : une ligne ajoutee au fichier gele la fait rougir, et le
    message nomme la commande `absorb` qui la rapatrie.
    """
    frozen_rows = sum(1 for row in rows if str(row.get("source", "")) == frozen_source)
    if frozen_rows <= baseline_count:
        return []
    extra = frozen_rows - baseline_count
    return [
        f"le fichier gele {frozen_source} a gagne {extra} ligne(s) au-dela de "
        f"sa base de reference ({baseline_count}) : il est FROZEN et ne recoit "
        f"plus de deplacement. Rapatrier les lignes ajoutees avec "
        f"`python scripts/notebook_tools/nommage/rename_ledger_io.py absorb --slug <slug>`"
    ]


def check_repo(
    repo_root: Path | None = None,
    baseline_count: int | None = FROZEN_ROW_COUNT,
) -> tuple[int, list[str], list[str]]:
    """(code retour, echecs, notes) pour le registre complet d'un depot.

    `baseline_count=None` desarme la garde de gel : les tests de forme et
    d'unicite restent, la comparaison a la base de reference non.
    """
    root = Path(repo_root) if repo_root is not None else REPO_ROOT
    sources: list[tuple[str, str]] = []
    for rel, path in rename_ledger_io.ledger_sources(root):
        try:
            sources.append((rel, path.read_text(encoding="utf-8")))
        except OSError as exc:
            return 2, [f"{rel} illisible : {exc}"], []
    if not sources:
        return 2, [f"registre introuvable sous {root} "
                   f"({rename_ledger_io.FROZEN_RELPATH} absent)"], []
    rows, errors = parse_sources(sources)
    failures = list(errors)
    if baseline_count is not None:
        failures.extend(check_frozen_baseline(rows, baseline_count))
    failures.extend(find_duplicate_sources(rows))
    cycles, _ = find_cycles(rows)
    cycle_failures, notes = cycle_verdicts(cycles)
    failures.extend(cycle_failures)
    return (1 if failures else 0), failures, notes


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--ledger", type=Path, default=None,
                        help="verifier un seul fichier au lieu du registre "
                             f"(fichier gele + {rename_ledger_io.DIR_RELPATH})")
    parser.add_argument("--baseline-count", type=int, default=FROZEN_ROW_COUNT,
                        dest="baseline_count",
                        help=f"lignes de la base de reference du fichier gele "
                             f"(defaut {FROZEN_ROW_COUNT})")
    parser.add_argument("--json", action="store_true",
                        help="sortie JSON (failures, notes) pour les outils")
    args = parser.parse_args(argv)

    if args.ledger is not None:
        try:
            text = args.ledger.read_text(encoding="utf-8")
        except OSError as exc:
            print(f"ledger illisible ({args.ledger}): {exc}", file=sys.stderr)
            return 2
        code, failures, notes = check_ledger(text)
        label = str(args.ledger)
    else:
        code, failures, notes = check_repo(REPO_ROOT, args.baseline_count)
        label = f"{rename_ledger_io.FROZEN_RELPATH} + {rename_ledger_io.DIR_RELPATH}"
    if args.json:
        print(json.dumps({"ledger": label, "failures": failures,
                          "notes": notes}, ensure_ascii=False, indent=2))
    else:
        for note in notes:
            print(f"[NOTE] {note}")
        for failure in failures:
            print(f"[FAIL] {failure}")
        if code == 0 and notes:
            print(f"registre propre ({len(notes)} cycle(s) legitime(s), notes ci-dessus)")
        elif code == 0:
            print("registre propre")
    return code


if __name__ == "__main__":
    sys.exit(main())
