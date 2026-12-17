#!/usr/bin/env python3
"""Garde CI en cliquet : tout carnet NOUVEAU naît avec un identifiant stable.

Chantier #30906 (Epic #24993, tranche 1).  Les identifiants stables des carnets
(`metadata.coursia.id`, frappes par `scripts/notebook_tools/notebook_ids.py`)
passent AVANT les noms definitifs : tant que l'identite d'un carnet est son
chemin, tout deplacement casse ce qui s'y rattache (les 64 CSV de traduction,
le registre des renommages, les tables de jumeaux, lean-material-map, le
catalogue).  Cette garde verrouille le cliquet sur les PR : tout carnet
**ajoute** par la PR doit porter un identifiant bien forme, ET unique a
l'arbre -- un carnet cree par copie ne doit pas heriter l'identifiant de sa
source (la garde le detecte et nomme l'autre porteur, avec le remede
`mint --reissue`).

Portee -- les AJOUTS (`A`) seulement.  Un renommage (`R`) ne cree pas de carnet
: la conservation de l'identifiant a travers les deplacements est au registre
des renommages (`notebook_ids.py check`).  Un carnet existant que la PR modifie
simplement (`M`) recevra le sien par fournées de frappe, hors CI.  Viser aussi
les `R`/`M` ferait echouer toute PR de renommage tant que le cliquet de frappe
n'est pas passe -- exactement le faux positif que le cliquet ne doit pas creuser.

Reutilise `filter_pr_introduced_notebooks` (critere d'appartenance a la PR,
fail-open) et `notebook_ids` (lecture + format de l'identifiant).  Un organe
qui **plante** rougit le gate : une liste de changements vide ne doit jamais
etre lue comme « rien a verifier ».

Usage (dans un workflow) :

    git diff --name-status -M "$BASE"...HEAD -- 'MyIA.AI.Notebooks/**/*.ipynb' \
      | python scripts/ci/check_new_notebook_ids.py \
          --base "$BASE" --main-ref origin/main --head-ref HEAD

Sortie : 0 = tout carnet ajoute porte un identifiant ; 1 = au moins un carnet
nouveau en est prive (ou hors format) -- le cliquet ne recule pas ;
2 = instrument casse (un ajoute manque au checkout).
"""
from __future__ import annotations

import argparse
import codecs
import os
import shlex
import sys
from pathlib import Path

_here = str(Path(__file__).resolve().parent)
if _here not in sys.path:
    sys.path.insert(0, _here)
_nbtools = str(Path(__file__).resolve().parents[1] / "notebook_tools")
if _nbtools not in sys.path:
    sys.path.insert(0, _nbtools)

import filter_pr_introduced_notebooks as fpi  # noqa: E402
import notebook_ids  # noqa: E402

# Un carnet « nouveau » pour le cliquet = AJOUTE par la PR.  Un renommage (R)
# ne cree rien ; un simple changement (M) ne fait pas naitre un carnet.
NEW_STATUSES = ("A",)


def new_notebook_paths(
    rows: "list[fpi.Row]",
    owned: "set[str] | None",
) -> "list[str]":
    """Chemins (tete) des carnets AJOUTES par la PR.

    Passe d'abord par le filtre PR-introduit (`filter_rows`, fail-open) :
    `owned=None` ne retire rien, donc tous les `A` sont gardes.  On ne retient
    ensuite que les statuts d'ajout -- ni `M` ni `R` ne font naitre un carnet.
    """
    kept, _ = fpi.filter_rows(rows, owned)
    out: list[str] = []
    for status, base, head in kept:
        if status.startswith(NEW_STATUSES):
            out.append(head or base)
    return out


def _checkout_path(field: str) -> str:
    """Traduit un champ du diff Git en nom de fichier pour le checkout."""
    if not (field.startswith('"') and field.endswith('"')):
        return field
    # Les échappements C de Git représentent des octets. Avec quotePath=false,
    # les accents peuvent aussi être écrits en clair entre les guillemets.
    raw, _ = codecs.escape_decode(os.fsencode(field[1:-1]))
    return os.fsdecode(raw)


def _display_path(path: str) -> str:
    """Garde le chemin lisible dans une annotation sur une seule ligne."""
    return path if path.isprintable() else repr(path)


def _reissue_hint(repo: Path, path: str) -> str:
    """Construit le remède pour le même fichier que celui lu par la garde."""
    if notebook_ids.resolve_notebook_path(repo, path) != repo / path:
        return "mint --reissue ne peut pas resoudre ce chemin litteral"
    if not path.isprintable():
        return "passer le chemin exact en un seul argument a mint --reissue"
    return f"`python scripts/notebook_tools/notebook_ids.py mint --reissue {shlex.quote(path)}`"


def main(argv: "list[str] | None" = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
        epilog=("Invocation canonique d'une branche de PR : "
                "git diff --name-status -M origin/main...HEAD -- "
                "'MyIA.AI.Notebooks/**/*.ipynb' | python "
                "scripts/ci/check_new_notebook_ids.py "
                "--base origin/main --head-ref HEAD"),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("--base", required=True,
                        help="ref de base de la PR (BASE), obligatoire et sans "
                             "defaut ; invocation canonique d'une branche de PR : "
                             "--base origin/main --head-ref HEAD")
    parser.add_argument("--main-ref", default="origin/main")
    parser.add_argument("--head-ref", default="HEAD")
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    args = parser.parse_args(argv)

    rows = fpi.parse_rows(sys.stdin.read())
    owned = fpi.pr_owned_paths(args.base, args.head_ref, args.main_ref)
    new_paths = new_notebook_paths(rows, owned)

    # Un jumeau ou un decoupage cree par COPIE herite l'identifiant de sa source
    # ; la verification de format seule resterait verte.  On charge la carte
    # id -> chemins de l'ARBRE une fois, pour detecter le doublon et nommer
    # l'autre porteur.  Chemins en forme racine-du-depot (celle du diff).
    repo = args.repo_root.resolve()
    by_id: dict[str, list[str]] = {}
    for p, v in notebook_ids.load_ids(args.repo_root).items():
        if v is None:
            continue
        try:
            key = p.resolve().relative_to(repo).as_posix()
        except ValueError:
            continue
        by_id.setdefault(v, []).append(key)

    failures: list[str] = []
    for field in new_paths:
        path = _checkout_path(field)
        rel = _display_path(path)
        nb = repo / path
        if not nb.is_file():
            # Un ajoute manque au checkout : l'instrument ne peut pas conclure.
            print(
                f"::error title=Carnets identifiants::{rel} ajoute par la PR mais "
                f"absent au checkout -- instrument non concluant",
                file=sys.stderr,
            )
            return 2
        ident = notebook_ids.read_id(nb)
        if ident is None:
            failures.append(f"{rel} : carnet nouveau sans identifiant metadata.coursia.id")
        elif not notebook_ids.ID_RE.match(ident):
            failures.append(
                f"{rel} : identifiant {ident!r} hors format "
                f"{notebook_ids.ID_PREFIX}<{notebook_ids.ID_HEX_LEN} hex>"
            )
        else:
            # Doublon par copie : l'identifiant est deja porte par un AUTRE carnet.
            # (Exclusion par chemin absolu, robuste a la forme du chemin.)
            nb_abs = nb.resolve()
            others = [h for h in by_id.get(ident, [])
                      if (args.repo_root / h).resolve() != nb_abs]
            if others:
                failures.append(
                    f"{rel} : identifiant {ident} deja porte par "
                    + ", ".join(_display_path(other) for other in sorted(others))
                    + " (cree par copie ?) -- re-issu : "
                    + _reissue_hint(repo, path)
                )

    if failures:
        for f in failures:
            print(f"::error title=Carnets identifiants::{f}", file=sys.stderr)
        print(
            f"{len(failures)} carnet(s) nouveau(x) sans identifiant "
            f"(cliquet : tout carnet ajoute doit en porter un)",
            file=sys.stderr,
        )
        return 1
    if new_paths:
        print(
            f"cliquet identifiants : {len(new_paths)} carnet(s) ajoute(s), tous identifies",
            file=sys.stderr,
        )
    else:
        print("cliquet identifiants : aucun carnet ajoute -- propre", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
