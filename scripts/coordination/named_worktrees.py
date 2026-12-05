"""#23500 (remède 2) — la jambe « worktrees nommés » (L1356).

Extraite de `scripts/pick_idle_grain.py` : le cliquet de taille des scripts
(`scripts/ci/script_size_ceilings.json`) exige que le gros du bloc sorte du
script de 16 000 lignes — précédent :
`scripts/coordination/tapis_qualification_fil.py`, extrait de
`scripts/check_lane_claim.py` (#27242).

Deux surfaces, une mesure :

- la **MESURE** (`prepare`) transforme la sortie PORCELAIN de
  `git worktree list` en index {numéro de grain: [worktrees]} : elle est
  locale, sans appel réseau, et elle est faite **hors du réducteur** — depuis
  #22983, `check_claims` ne lance aucun enfant ;
- l'**APPLICATION** (`apply`) réécrit le verdict au moment où il est rendu : le
  grain dont un worktree porte le numéro n'est plus présenté comme « libre ».

Ce module ne lance **aucun processus** : la lecture est faite par l'appelant
(le point de couture `_git_read` de `pick_idle_grain.py`), qui la transmet ici.

Politique (fixée par la coordination, #23500) : la jambe **nomme** le grain et
ne le **retient** pas — retenir un grain dont un worktree porte le numéro
produirait l'idle fabriqué par l'instrument que #23500 décrit, et le worktree
peut être celui de la lane qui tire. Le code livre la mesure et la nomme ; le
reste de la politique appartient à la coordination.

Le vocabulaire des verdicts (codes machine, phrases) reste dans
`pick_idle_grain.py` : ce module ne connaît que la mesure et l'écriture du
code qu'il reçoit.
"""

from __future__ import annotations

import re
import sys

#: Un numéro de grain est un jeton de 4 à 6 chiffres, non adjacent à une
#: lettre ni à un chiffre : `feature/27722-z3-09-rust` -> 27722 (`09` est trop
#: court), `fix/24823-open-cover` -> 24823, `main-baseline` -> aucun.
_NUMERO = re.compile(r"(?<![0-9A-Za-z])(\d{4,6})(?![0-9])")

#: Index mesuré, mémoïsé par processus. `None` = NON MESURÉ (la jambe ne
#: conclut rien) ; `{}` = mesure faite, aucun worktree nommé.
_INDEX: dict[int, list[str]] | None = None


def numeros_de_branche(short: str) -> list[int]:
    """Numéros de grain portés par un nom de branche."""
    return [int(m) for m in _NUMERO.findall(short)]


def blocs_worktree(raw: str) -> list[tuple[str, str | None]]:
    """(chemin, branche) des worktrees d'une sortie `worktree list --porcelain`."""
    blocks: list[tuple[str, str | None]] = []
    path: str | None = None
    branch: str | None = None
    for line in raw.splitlines():
        if line.startswith("worktree "):
            if path is not None:
                blocks.append((path, branch))
            path = line[len("worktree "):].strip()
            branch = None
        elif line.startswith("branch "):
            branch = line[len("branch "):].strip()
    if path is not None:
        blocks.append((path, branch))
    return blocks


def index_de_raw(raw: str) -> dict[int, list[str]]:
    """Index {numéro de grain: [worktrees]} des worktrees nommés pour un grain.

    Le numéro est cherché dans le NOM DE BRANCHE, pas dans le nom du
    répertoire : le répertoire est une convention de travail (les scratch
    `c0202-nav` portent un compteur, pas un numéro de grain), la branche porte
    l'identité du grain (`feature/27722-z3-09-rust`).
    """
    index: dict[int, list[str]] = {}
    for path, branch in blocs_worktree(raw):
        if not branch:
            # worktree détaché : il ne porte aucune identité de grain.
            continue
        short = branch.rsplit("/", 1)[-1]
        for number in numeros_de_branche(short):
            index.setdefault(number, []).append(f"{path} (branche {short})")
    return index


def prepare(raw: str | None) -> dict[int, list[str]]:
    """Enregistre la mesure des worktrees nommés — À APPELER HORS DU RÉDUCTEUR.

    `raw` est la sortie PORCELAIN de `git worktree list` (`None` si la lecture
    locale a échoué). Un `git` muet ou absent ne fabrique aucun verdict : la
    jambe ne conclut rien, et le dit.
    """
    global _INDEX
    if _INDEX is None:
        if raw is None:
            print("[23500] lecture des worktrees illisible — la jambe "
                  "« worktrees nommes » ne conclut rien (le verdict reste "
                  "celui du seul claim)", file=sys.stderr)
            _INDEX = {}
        else:
            _INDEX = index_de_raw(raw)
    return _INDEX


def index() -> dict[int, list[str]]:
    """L'index mesuré (vide si la jambe n'a pas été préparée)."""
    return _INDEX or {}


def reset() -> None:
    """Ouvre la mémoire de la jambe (tests)."""
    global _INDEX
    _INDEX = None


def apply(verdicts: dict[int, tuple[str, str]],
          codes_libres: tuple[str, ...],
          code: str,
          phrase: str) -> dict[int, tuple[str, str]]:
    """Réécrit les verdicts `codes_libres` dont un worktree porte le numéro.

    La jambe change le CODE machine et la phrase lisible : le grain n'est plus
    présenté comme « libre », et le travail antérieur reste visible. Elle ne
    le RETIENT pas (politique fixée dans le docstring du module).
    """
    mesure = _INDEX or {}
    if not verdicts or not mesure:
        return verdicts
    out = dict(verdicts)
    for number, (verdict_code, _human) in list(out.items()):
        if verdict_code not in codes_libres:
            continue
        refs = mesure.get(number)
        if not refs:
            continue
        out[number] = (code, phrase.format(refs=" ; ".join(refs)))
    return out
