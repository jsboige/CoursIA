#!/usr/bin/env python3
r"""Garde des cartes de la page d'accueil des series (#35726, critere 3).

La page d'accueil du site (``MyIA.AI.Notebooks/index.qmd``) presente une
carte par serie de premier niveau. Ce controle compare les **dossiers de
premier niveau** du depot aux **cartes** de la page : une serie suivie par git
et posee sur la page d'accueil sans carte est invisible pour le visiteur, et
le lien de navigation qui la relie n'existe pas.

Le perimetre est mesure, pas declare :

* une **serie** est un dossier de premier niveau **suivi par git** qui porte
  un ``README.md`` a sa racine (le point d'entree d'une serie) -- le dossier
  ``cross-series`` en est exclu explicitement (ce n'est pas une serie de
  carnets) ;
* une **carte** est un lien markdown de la page dont la cible commence par le
  nom de la serie (le lien peut viser une sous-serie : ``ML/Apprentissage-
  Renforcement/README.md`` couvre la serie ``ML``).

Echec = une serie sans carte (exit 1). Instrument en panne = exit 2, jamais
un vert par defaut : sans la liste des fichiers suivis, on ne peut pas
conclure.

Deux modes :

* **absolu** (defaut) : toute serie sans carte fait echouer le controle.
  C'est la mesure de l'etat reel de la page ;
* **ecart** (``--base-ref <ref>``) : seules font echouer les series sans
  carte qui n'en manquaient pas a la reference. Un backlog herite ne rougit
  ni ``main`` ni une PR sans rapport (doctrine #18911) ; une carte retiree
  ou une serie creee sans carte rougit toujours.

Mesure de reference (2026-12-30, ``origin/main`` a ``ef495470b7c2``) : 12
series suivies, 10 cartes -- ``NLP`` et ``SciencesCalcul`` sans carte, exit 1.
Le meme controle rend 12 cartes et exit 0 sur la page corrigee de #35733
(tete ``2fddb7d8c5bf``), l'arbre des series etant inchange. Depuis la fusion
de #35733, ``origin/main`` a ``e0d3a6970f477`` rend egalement 12 cartes et
exit 0 : le backlog est solde, et le controle ne rougit plus que sur une
carte retiree ou une serie creee sans carte.

Usage :
    python scripts/ci/check_site_home_cards.py
    python scripts/ci/check_site_home_cards.py --json
    python scripts/ci/check_site_home_cards.py --page <autre-page>
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

EXIT_OK = 0
EXIT_MISSING_CARD = 1
EXIT_INSTRUMENT = 2

DEFAULT_ROOT = "MyIA.AI.Notebooks"
DEFAULT_PAGE = "MyIA.AI.Notebooks/index.qmd"

#: Dossiers de premier niveau qui ne sont pas des series de carnets.
DEFAULT_EXCLUDES = ("cross-series",)

#: Nom du point d'entree d'une serie, a sa racine.
ENTRYPOINT = "README.md"

#: Lien markdown : [texte](cible)
_MD_LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")


@dataclass
class Result:
    """Verdict du controle des cartes."""

    root: str = ""
    page: str = ""
    base_ref: str | None = None
    series: list[str] = field(default_factory=list)
    cards: list[str] = field(default_factory=list)
    missing: list[str] = field(default_factory=list)
    new_missing: list[str] = field(default_factory=list)
    backlog: list[str] = field(default_factory=list)
    instrument_errors: list[str] = field(default_factory=list)

    @property
    def delta(self) -> bool:
        """Vrai quand le verdict porte sur l'ecart avec une base de reference."""
        return self.base_ref is not None

    @property
    def blocking(self) -> list[str]:
        """Series sans carte qui font echouer le controle."""
        return self.new_missing if self.delta else self.missing

    @property
    def ok(self) -> bool:
        return not self.blocking and not self.instrument_errors

    def to_dict(self) -> dict:
        return {
            "root": self.root,
            "page": self.page,
            "base_ref": self.base_ref,
            "delta": self.delta,
            "series": self.series,
            "cards": self.cards,
            "missing": self.missing,
            "new_missing": self.new_missing,
            "backlog": self.backlog,
            "blocking": self.blocking,
            "ok": self.ok,
            "instrument_errors": self.instrument_errors,
        }


def _git(repo_root: Path, *args: str) -> tuple[int, str, str]:
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(repo_root), *args],
        capture_output=True, text=True, encoding="utf-8", timeout=120,
    )
    return proc.returncode, proc.stdout, proc.stderr


def list_tracked_files(repo_root: Path, root: str) -> tuple[list[str], str | None]:
    """Fichiers suivis par git sous ``root`` (relatifs au depot).

    Le listage passe par l'index git, pas par le systeme de fichiers : les
    dossiers de compilation (``.NET``, ``__pycache__``) et les fichiers non
    suivis ne sont pas des series. L'index est complet meme dans un checkout
    clairseme -- les entrees hors cone y sont, marquees ``skip-worktree``.
    """
    code, out, err = _git(repo_root, "ls-files", "--", root)
    if code != 0:
        return [], (err or "git ls-files a echoue").strip()
    return [line for line in out.splitlines() if line.strip()], None


def find_series(tracked: list[str], root: str, excludes: tuple[str, ...]) -> list[str]:
    """Series de premier niveau : dossier suivi portant un README.md racine."""
    prefix = root.rstrip("/") + "/"
    series = set()
    for path in tracked:
        if not path.startswith(prefix):
            continue
        rest = path[len(prefix):]
        if "/" not in rest:
            continue
        name, tail = rest.split("/", 1)
        if name in excludes:
            continue
        if tail == ENTRYPOINT:
            series.add(name)
    return sorted(series)


def find_cards(page_text: str, root: str, series: list[str]) -> list[str]:
    """Series couvertes par une carte de la page.

    Seuls les liens **relatifs** comptent : un lien ``https://...`` ne pointe
    pas une serie du depot. La cible est relative au repertoire de la page
    (``MyIA.AI.Notebooks/``) ; on ne retient que les cibles dont le premier
    segment est une serie connue.
    """
    known = set(series)
    cards = set()
    for raw in _MD_LINK.findall(page_text):
        target = raw.split()[0].strip().strip("<>")
        if not target or target.startswith(("#", "http://", "https://", "//",
                                            "mailto:")):
            continue
        target = target.split("#", 1)[0].split("?", 1)[0]
        if not target:
            continue
        head = target.split("/")[0]
        if head in known:
            cards.add(head)
    return sorted(cards)


def read_page_at_ref(repo_root: Path, page: str, ref: str) -> tuple[str | None, str | None]:
    """Contenu de la page a une reference donnee (``git show <ref>:<page>``)."""
    code, out, err = _git(repo_root, "show", f"{ref}:{page}")
    if code != 0:
        return None, (err or f"git show {ref}:{page} a echoue").strip()
    return out, None


def list_tracked_files_at_ref(repo_root: Path, root: str,
                              ref: str) -> tuple[list[str], str | None]:
    """Fichiers suivis sous ``root`` a une reference donnee.

    Les series de la base se lisent dans l'arbre de la base, pas dans celui
    de la tete : une serie creee par une PR n'a pas de carte dans la page de
    base -- la compter parmi les series de la base la ferait passer pour
    un backlog herite.
    """
    code, out, err = _git(repo_root, "ls-tree", "-r", "--name-only", ref,
                          "--", root)
    if code != 0:
        return [], (err or f"git ls-tree {ref} a echoue").strip()
    return [line for line in out.splitlines() if line.strip()], None


def run_check(repo_root: Path, root: str, page: str,
              excludes: tuple[str, ...],
              base_ref: str | None = None) -> Result:
    result = Result(root=root, page=page, base_ref=base_ref)
    tracked, error = list_tracked_files(repo_root, root)
    if error:
        result.instrument_errors.append(
            f"liste des fichiers suivis illisible sous {root}: {error}")
        return result
    if not tracked:
        result.instrument_errors.append(
            f"aucun fichier suivi sous {root} -- mesure impossible")
        return result
    result.series = find_series(tracked, root, excludes)
    if not result.series:
        result.instrument_errors.append(
            f"aucune serie trouvee sous {root} -- mesure impossible")
        return result

    page_path = Path(page)
    if not page_path.is_absolute():
        page_path = repo_root / page
    if not page_path.is_file():
        result.instrument_errors.append(
            f"page introuvable : {page}")
        return result
    try:
        page_text = page_path.read_text(encoding="utf-8")
    except OSError as exc:
        result.instrument_errors.append(f"page illisible : {exc}")
        return result

    result.cards = find_cards(page_text, root, result.series)
    result.missing = [name for name in result.series if name not in result.cards]

    if base_ref is not None:
        # Mode ecart : on ne rougit que sur une serie **sans carte qui n'en
        # avait pas non plus a la base**. Le backlog herite (les deux series
        # sans carte de la page actuelle, mesurees le 2026-12-30) ne bloque
        # ni `main` ni les PR sans rapport -- doctrine #18911, appliquee au
        # meme predicat sur les deux contenus.
        base_text, base_error = read_page_at_ref(repo_root, page, base_ref)
        if base_error:
            result.instrument_errors.append(
                f"page de la base {base_ref} illisible : {base_error}")
            return result
        base_tracked, base_tree_error = list_tracked_files_at_ref(
            repo_root, root, base_ref)
        if base_tree_error:
            result.instrument_errors.append(
                f"arbre de la base {base_ref} illisible : {base_tree_error}")
            return result
        base_series = find_series(base_tracked, root, excludes)
        base_cards = find_cards(base_text or "", root, base_series)
        base_missing = {name for name in base_series if name not in base_cards}
        result.new_missing = [name for name in result.missing
                               if name not in base_missing]
        result.backlog = [name for name in result.missing
                          if name in base_missing]
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", default=DEFAULT_ROOT,
                        help=f"racine des series (defaut : {DEFAULT_ROOT})")
    parser.add_argument("--page", default=DEFAULT_PAGE,
                        help=f"page d'accueil controlee (defaut : {DEFAULT_PAGE})")
    parser.add_argument("--exclude", action="append", default=None,
                        help="dossier de premier niveau exclu (defaut : "
                             + ", ".join(DEFAULT_EXCLUDES) + ")")
    parser.add_argument("--repo-root", default=None,
                        help="racine du depot git (defaut : racine du script)")
    parser.add_argument("--base-ref", default=None,
                        help="reference git de comparaison (mode ecart) : le "
                             "controle ne rougit que sur les series sans carte "
                             "qui n'en manquaient pas a cette reference ; sans "
                             "cet argument, toute serie sans carte est un echec")
    parser.add_argument("--json", action="store_true",
                        help="sortie JSON structuree")
    parser.add_argument("--quiet", action="store_true",
                        help="n'affiche que le verdict")
    args = parser.parse_args(argv)

    excludes = tuple(args.exclude) if args.exclude else DEFAULT_EXCLUDES
    repo_root = Path(args.repo_root) if args.repo_root else \
        Path(__file__).resolve().parents[2]

    result = run_check(repo_root, args.root, args.page, excludes,
                       args.base_ref)

    if args.json:
        print(json.dumps(result.to_dict(), ensure_ascii=False, indent=2))
    elif not args.quiet:
        print(f"[site-home-cards] page    : {result.page}")
        if result.delta:
            print(f"[site-home-cards] base    : {result.base_ref} (mode ecart)")
        print(f"[site-home-cards] series  : {len(result.series)} "
              f"({', '.join(result.series)})")
        print(f"[site-home-cards] cartes  : {len(result.cards)} "
              f"({', '.join(result.cards)})")
        for name in result.missing:
            # Mode ecart : NOUVELLE (bloquante) ou BACKLOG (herite, non
            # bloquant) ; mode absolu : toute serie sans carte est bloquante.
            if result.delta:
                kind = "NOUVELLE" if name in result.new_missing else "BACKLOG"
            else:
                kind = "BLOQUANTE"
            print(f"[site-home-cards] SANS CARTE : {name} [{kind}] "
                  f"-- serie de premier niveau sans carte sur la page")
    for err in result.instrument_errors:
        print(f"[site-home-cards] INSTRUMENT {err}", file=sys.stderr)

    if result.instrument_errors:
        return EXIT_INSTRUMENT
    if result.blocking:
        if not args.json:
            print(f"[site-home-cards] {len(result.blocking)} serie(s) sans "
                  f"carte : {', '.join(result.blocking)}")
        return EXIT_MISSING_CARD
    if not args.json:
        note = ""
        if result.backlog:
            note = (f" (backlog herite, non bloquant : "
                    f"{', '.join(result.backlog)})")
        print("[site-home-cards] OK -- aucune serie de premier niveau sans "
              f"carte{' hors backlog' if result.delta else ''}.{note}")
    return EXIT_OK


if __name__ == "__main__":
    sys.exit(main())
