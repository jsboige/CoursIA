#!/usr/bin/env python3
"""Lecteur et ecrivain partages du registre des renommages de carnets.

Le registre dit, pour chaque carnet deplace, d'ou il vient et ou il vit
desormais. Il etait porte par un seul TSV appendu en fin de fichier
(`docs/reference/rename-ledger.tsv`). Deux PRs de deplacement en vol
ajoutaient chacune leur ligne a la meme fin : `.gitattributes` declare bien
`merge=union`, mais le merge SERVEUR de GitHub n'honore pas les drivers
custom, donc chaque paire de PRs ouvertes conflictuait (mesure : 7 des 8 PRs
de deplacement ouvertes bloquees, #30717).

La forme retenue est celle qui avait deja supprime cette classe de conflit
pour les paires jumelles (#8542, #14911) : **un fichier par entree**.

- `docs/reference/rename-ledger.tsv` est **gele** : jamais reecrit, toujours lu.
  Sa ligne d'en-tete et ses lignes de donnees portent l'histoire anterieure.
- `docs/reference/rename-ledger.d/` recoit un TSV par PR de deplacement,
  nomme `<AAAA-MM-JJ>-<slug>.tsv`, avec la **meme** ligne d'en-tete.

Deux branches qui creent deux fichiers differents dans ce repertoire ne
touchent pas les memes octets : le merge serveur n'a rien a arbitrer.

Ce module est la seule porte d'entree : `iter_rows` / `read_rows` rendent le
fichier gele PUIS les fichiers du repertoire, tries par nom, en sautant
l'en-tete de chacun. Pour `main` aujourd'hui (`rename-ledger.d/` ne contenant
que son `README.md`), les lignes sont exactement celles du fichier gele.

L'ecrivain `append_rows` ne touche JAMAIS le fichier gele. Le sous-commande
`absorb` rapatrie dans le repertoire les lignes qu'une PR en vol aurait
ajoutees au fichier gele, et restaure ce dernier octet pour octet.

Usage :

    python scripts/notebook_tools/nommage/rename_ledger_io.py dump
    python scripts/notebook_tools/nommage/rename_ledger_io.py measure
    python scripts/notebook_tools/nommage/rename_ledger_io.py absorb --slug <slug>

Codes retour : 0 = succes ; 1 = constat (ligne malformee, fichier gele
incoherent) ; 2 = erreur d'invocation ou de lecture.
"""
from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Iterator, Sequence

#: En-tete commun au fichier gele et a chaque fichier du repertoire.
HEADER = "ancien\tnouveau\tdate\tlane"

#: Fichier gele : lu, jamais reecrit.
FROZEN_RELPATH = "docs/reference/rename-ledger.tsv"
#: Repertoire un-fichier-par-deplacement.
DIR_RELPATH = "docs/reference/rename-ledger.d"

#: Nombre de lignes de donnees du fichier gele au moment du gel.
#: Mesure sur `origin/main` e960c66e3216 (2026-12-06) : la garde refuse que
#: le fichier gele en gagne une seule ; `absorb` ramene ses lignes en trop
#: dans le repertoire. Recalculable avec `rename_ledger_io.py measure`.
FROZEN_ROW_COUNT = 985

#: Empreinte du fichier gele au moment du gel (meme tete que ci-dessus).
FROZEN_SHA256 = "a7c41657a8f3d200f29c09e0e7b58f7d25d7ece39e5324dfb0bbc858c5f6919e"

_DEFAULT_ROOT = Path(__file__).resolve().parents[3]


@dataclass(frozen=True)
class LedgerRow:
    """Une ligne de donnees du registre, avec sa provenance.

    `source` est le chemin relatif au depot du fichier qui porte la ligne,
    `line` son numero de ligne dans ce fichier (1-based, l'en-tete comptant
    pour la ligne 1). Les champs sont deja debarrasses des espaces de bord.
    """

    ancien: str
    nouveau: str
    date: str
    lane: str
    source: str
    line: int


@dataclass(frozen=True)
class AbsorbResult:
    """Ce que `absorb` a deplace et ce qu'il a laisse dans le fichier gele."""

    target: Path | None = None
    moved: list[tuple[str, str, str, str]] = field(default_factory=list)
    baseline_restored: bool = False


# ---------------------------------------------------------------------------
# Lecture
# ---------------------------------------------------------------------------

def _as_root(repo_root: str | Path | None) -> Path:
    return Path(repo_root) if repo_root is not None else _DEFAULT_ROOT


def is_header(fields: Sequence[str]) -> bool:
    """Vrai pour la ligne d'en-tete, ou qu'elle se trouve.

    Un fichier gele appendu par plusieurs branches, puis fusionne, peut en
    porter deux ; un fichier du repertoire peut aussi en porter une par
    copie de gabarit. L'en-tete se reconnait donc par sa FORME (`ancien` et
    `nouveau` dans les deux premieres colonnes), jamais par sa position.
    """
    return (len(fields) >= 2
            and fields[0].strip() == "ancien"
            and fields[1].strip() == "nouveau")


def ledger_sources(repo_root: str | Path | None = None) -> list[tuple[str, Path]]:
    """Les fichiers du registre, dans l'ordre de lecture.

    Le fichier gele d'abord (s'il existe), puis les `*.tsv` du repertoire
    tries par nom. Un repertoire absent n'est pas une erreur : c'est l'etat de
    `main` avant le premier deplacement en forme fichier-par-deplacement.
    """
    root = _as_root(repo_root)
    out: list[tuple[str, Path]] = []
    frozen = root / FROZEN_RELPATH
    if frozen.is_file():
        out.append((FROZEN_RELPATH, frozen))
    directory = root / DIR_RELPATH
    if directory.is_dir():
        for path in sorted(directory.glob("*.tsv")):
            rel = path.relative_to(root).as_posix()
            out.append((rel, path))
    return out


def iter_raw_lines(repo_root: str | Path | None = None) -> Iterator[tuple[str, int, str]]:
    """Toutes les lignes brutes de tous les fichiers : (source, numero, texte).

    Les en-tetes et les lignes vides sont rendus tels quels : c'est la garde
    qui decide quoi en faire. `numero` est 1-based dans le fichier source,
    pour que tout message cite une position verifiable.
    """
    for rel, path in ledger_sources(repo_root):
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for number, raw in enumerate(text.splitlines(), start=1):
            yield rel, number, raw


def iter_rows(repo_root: str | Path | None = None) -> Iterator[LedgerRow]:
    """Les lignes de donnees du registre : gele, puis repertoire trie.

    Sautent l'en-tete de chaque fichier (par sa forme) et les lignes vides ou
    sans au moins deux colonnes. Aucune autre regle n'est appliquee ici : les
    lecteurs historiques gardent leurs propres filtres (extension `.ipynb`
    pour le budget de creation, etc.), ce qui preserve leur semantique.
    """
    for rel, number, raw in iter_raw_lines(repo_root):
        if not raw.strip():
            continue
        parts = raw.split("\t")
        if len(parts) < 2 or is_header(parts):
            continue
        ancien, nouveau = parts[0].strip(), parts[1].strip()
        if not ancien or not nouveau:
            continue
        date = parts[2].strip() if len(parts) > 2 else ""
        lane = parts[3].strip() if len(parts) > 3 else ""
        yield LedgerRow(ancien=ancien, nouveau=nouveau, date=date, lane=lane,
                        source=rel, line=number)


def read_rows(repo_root: str | Path | None = None) -> list[LedgerRow]:
    """`iter_rows` materialise : la forme attendue par les appelants."""
    return list(iter_rows(repo_root))


def read_mapping(repo_root: str | Path | None = None) -> dict[str, str]:
    """Table `ancien -> nouveau` de tout le registre, dernier gagnant."""
    return {row.ancien: row.nouveau for row in iter_rows(repo_root)}


# ---------------------------------------------------------------------------
# Ecriture
# ---------------------------------------------------------------------------

def slug_from_branch(branch: str) -> str:
    """Un nom de fichier sur : la branche courante, minuscule et ponctuee de tirets."""
    slug = re.sub(r"[^a-z0-9]+", "-", (branch or "").strip().lower()).strip("-")
    slug = re.sub(r"-{2,}", "-", slug)[:80].strip("-")
    return slug or "lane"


def today_utc() -> str:
    return _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%d")


def rows_file(repo_root: str | Path, date: str, slug: str) -> Path:
    """Le chemin du fichier d'un deplacement : `<repertoire>/<date>-<slug>.tsv`."""
    return _as_root(repo_root) / DIR_RELPATH / f"{date}-{slug_from_branch(slug)}.tsv"


def append_rows(repo_root: str | Path, slug: str,
                rows: Iterable[Sequence[str]],
                date: str | None = None) -> Path:
    """Ajoute des lignes au fichier d'un deplacement, et rend son chemin.

    `rows` porte des couples `(ancien, nouveau)` -- la date est alors celle de
    l'appel -- ou des quadruplets `(ancien, nouveau, date, lane)` deja
    complets (forme utilisee par `absorb`, qui preserve la ligne d'origine).
    Le fichier est cree avec l'en-tete commun s'il n'existe pas ; il n'est
    JAMAIS question du fichier gele.
    """
    stamp = date or today_utc()
    target = rows_file(repo_root, stamp, slug)
    target.parent.mkdir(parents=True, exist_ok=True)
    lines: list[str] = []
    for row in rows:
        fields = [str(field) for field in row]
        if len(fields) == 2:
            fields = [fields[0], fields[1], stamp, ""]
        elif len(fields) == 3:
            fields = [fields[0], fields[1], fields[2], ""]
        if len(fields) != 4:
            raise ValueError(f"ligne de registre attendue a 2 ou 4 colonnes : {fields!r}")
        lines.append("\t".join(fields))
    new_file = not target.exists()
    if not new_file:
        # Un fichier de registre edite a la main peut finir sans saut de
        # ligne : l'entree suivante serait concatenee a la derniere, qui
        # deviendrait illisible pour tout lecteur (#16231).
        tail = target.read_bytes()[-1:]
        if tail and not tail.endswith(b"\n"):
            with target.open("a", encoding="utf-8", newline="") as fh:
                fh.write("\n")
    # `newline=""` : on ecrit des LF tels quels, sans traduction Windows.
    with target.open("a", encoding="utf-8", newline="") as fh:
        if new_file:
            fh.write(HEADER + "\n")
        for line in lines:
            fh.write(line + "\n")
    return target


# ---------------------------------------------------------------------------
# Gel, garde et absorption
# ---------------------------------------------------------------------------

def split_frozen(text: str, baseline_count: int) -> tuple[str, list[str]]:
    """Coupe le contenu du fichier gele en (base de reference, lignes en trop).

    La base de reference est l'en-tete suivi des `baseline_count` premieres
    lignes de donnees, en LF et terminee par un saut de ligne : c'est
    exactement l'octet que la restauration ecrit. Les lignes au-dela sont
    celles qu'une PR en vol a ajoutees et que `absorb` deplace.
    """
    lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if not lines:
        raise ValueError("fichier gele vide : en-tete attendu")
    if not is_header(lines[0].split("\t")):
        raise ValueError(f"en-tete attendu {HEADER!r}, lu {lines[0]!r}")
    data = lines[1:]
    baseline = "\n".join([HEADER, *data[:baseline_count]]) + "\n"
    return baseline, data[baseline_count:]


def measure_frozen(repo_root: str | Path | None = None) -> tuple[int, str]:
    """(nombre de lignes de donnees, sha256) du fichier gele tel qu'il est.

    Sert a re-geler consciemment (le fichier gele ne doit pas bouger tout
    seul) et a verifier les constantes du module.
    """
    root = _as_root(repo_root)
    frozen = root / FROZEN_RELPATH
    raw = frozen.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    count = 0
    for line in raw.decode("utf-8", "replace").splitlines()[1:]:
        if is_header(line.split("\t")):
            continue
        if line.strip():
            count += 1
    return count, sha


def absorb(repo_root: str | Path | None = None, slug: str = "absorb",
           baseline_count: int = FROZEN_ROW_COUNT,
           baseline_text: str | None = None,
           date: str | None = None,
           dry_run: bool = False) -> AbsorbResult:
    """Deplace dans le repertoire les lignes ajoutees au fichier gele.

    Les lignes au-dela de la base de reference passent dans
    `<repertoire>/<date>-<slug>.tsv`, avec leur date et leur lane d'origine.
    Le fichier gele est ensuite restaure a la base de reference, octet pour
    octet (LF, saut de ligne final).

    `baseline_text` permet aux tests de fixer la base sans dependre de la
    taille du vrai fichier ; `baseline_count` la reconstruit depuis le
    fichier gele quand `baseline_text` est absent.
    """
    root = _as_root(repo_root)
    frozen = root / FROZEN_RELPATH
    try:
        current = frozen.read_text(encoding="utf-8", errors="replace")
    except OSError as exc:
        raise FileNotFoundError(f"fichier gele illisible ({frozen}): {exc}") from exc

    if baseline_text is not None:
        baseline = baseline_text.replace("\r\n", "\n").replace("\r", "\n")
        if not baseline.endswith("\n"):
            baseline += "\n"
        # Le nombre de lignes de la base fournie fait foi : on ne devine pas.
        baseline_data = baseline.split("\n")[1:]
        baseline_data = [line for line in baseline_data if line != ""]
        baseline_count = len(baseline_data)
    baseline, extra = split_frozen(current, baseline_count)
    if baseline_text is not None:
        baseline = baseline_text.replace("\r\n", "\n").replace("\r", "\n")
        if not baseline.endswith("\n"):
            baseline += "\n"

    moved: list[tuple[str, str, str, str]] = []
    for offset, line in enumerate(extra, start=1):
        if not line.strip():
            continue
        parts = line.split("\t")
        if len(parts) != 4:
            raise ValueError(
                f"ligne {baseline_count + offset} du fichier gele : "
                f"{len(parts)} colonnes au lieu de 4 ({line!r})")
        moved.append((parts[0].strip(), parts[1].strip(),
                      parts[2].strip(), parts[3].strip()))

    if not moved:
        return AbsorbResult(target=None, moved=[], baseline_restored=False)

    stamp = date or today_utc()
    target = rows_file(root, stamp, slug)
    if dry_run:
        return AbsorbResult(target=target, moved=moved, baseline_restored=False)
    if target.exists():
        append_rows(root, slug, moved, date=stamp)
    else:
        target.parent.mkdir(parents=True, exist_ok=True)
        # Ecriture directe du fichier neuf : en-tete + les lignes deplacees,
        # dans leur forme d'origine.
        body = "".join("\t".join(row) + "\n" for row in moved)
        target.write_bytes((HEADER + "\n" + body).encode("utf-8"))
    # Restauration OCTET pour OCTET : `write_bytes` ne traduit pas les fins
    # de ligne (un `write_text` le ferait sous Windows).
    frozen.write_bytes(baseline.encode("utf-8"))
    return AbsorbResult(target=target, moved=moved, baseline_restored=True)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def _cmd_dump(args: argparse.Namespace) -> int:
    rows = read_rows(args.repo_root)
    payload = [row.__dict__ for row in rows]
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        for row in rows:
            print(f"{row.ancien}\t{row.nouveau}\t{row.date}\t{row.lane}"
                  f"\t# {row.source}:{row.line}")
    return 0


def _cmd_measure(args: argparse.Namespace) -> int:
    count, sha = measure_frozen(args.repo_root)
    print(f"lignes de donnees : {count}")
    print(f"sha256 : {sha}")
    print(f"constantes du module : FROZEN_ROW_COUNT={FROZEN_ROW_COUNT} "
          f"FROZEN_SHA256={FROZEN_SHA256}")
    return 0 if (count, sha) == (FROZEN_ROW_COUNT, FROZEN_SHA256) else 1


def _cmd_absorb(args: argparse.Namespace) -> int:
    try:
        result = absorb(args.repo_root, slug=args.slug,
                        baseline_count=args.baseline_count,
                        date=args.date, dry_run=args.dry_run)
    except (FileNotFoundError, ValueError) as exc:
        print(f"absorb impossible : {exc}", file=sys.stderr)
        return 2
    if not result.moved:
        print("aucune ligne au-dela de la base de reference : rien a absorber")
        return 0
    verb = "deplacerait" if args.dry_run else "a deplace"
    print(f"{verb} {len(result.moved)} ligne(s) vers {result.target}")
    if result.baseline_restored:
        print("fichier gele restaure a sa base de reference (octet pour octet)")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--repo-root", default=None,
                        help="racine du depot (defaut : celle du module)")
    sub = parser.add_subparsers(dest="command", required=True)

    dump = sub.add_parser("dump", help="affiche les lignes lues (gele puis repertoire)")
    dump.add_argument("--json", action="store_true")
    dump.set_defaults(func=_cmd_dump)

    measure = sub.add_parser("measure", help="mesure le fichier gele (lignes, sha256)")
    measure.set_defaults(func=_cmd_measure)

    absorb_cmd = sub.add_parser(
        "absorb",
        help="rapatrie dans le repertoire les lignes ajoutees au fichier gele")
    absorb_cmd.add_argument("--slug", required=True,
                            help="nom du fichier du deplacement")
    absorb_cmd.add_argument("--baseline-count", type=int, default=FROZEN_ROW_COUNT,
                            dest="baseline_count",
                            help=f"lignes de la base de reference (defaut {FROZEN_ROW_COUNT})")
    absorb_cmd.add_argument("--date", default=None,
                            help="date du fichier cible (defaut : aujourd'hui, UTC)")
    absorb_cmd.add_argument("--dry-run", action="store_true", dest="dry_run")
    absorb_cmd.set_defaults(func=_cmd_absorb)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
