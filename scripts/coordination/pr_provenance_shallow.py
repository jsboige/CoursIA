"""Detection d'un clone peu profond, indirection de worktree comprise (#34161)."""
from __future__ import annotations

import os
import sys

#: Code de sortie du refus, distinct des verdicts de claim (0 a 3) : la voie
#: batch le rend sous le nom `EXIT_4`, jamais comme un blocage ni un feu vert.
SHALLOW_CLONE_EXIT = 4


def _find_dotgit(start: str) -> str | None:
    """Premier `.git` (dossier ou fichier) en remontant depuis `start`.

    Git decouvre le depot de la meme facon : un appel lance depuis un
    sous-dossier doit donc rendre le meme verdict que depuis la racine.
    """
    current = os.path.abspath(start)
    while True:
        candidate = os.path.join(current, ".git")
        if os.path.exists(candidate):
            return candidate
        parent = os.path.dirname(current)
        if parent == current:
            return None
        current = parent


def is_shallow_repo() -> bool:
    """Vrai ssi Git marque le clone courant comme peu profond."""
    try:
        dotgit = _find_dotgit(os.getcwd())
        if dotgit is None:
            return False
        if os.path.isdir(dotgit):
            git_dir = dotgit
        else:
            with open(dotgit, encoding="utf-8", errors="replace") as handle:
                first = handle.readline().strip()
            if not first.startswith("gitdir: "):
                return False
            target = first[len("gitdir: "):].strip()
            git_dir = target if os.path.isabs(target) else os.path.join(os.path.dirname(dotgit), target)
        common_dir = git_dir
        try:
            with open(os.path.join(git_dir, "commondir"), encoding="utf-8", errors="replace") as handle:
                target = handle.readline().strip()
            if target:
                common_dir = target if os.path.isabs(target) else os.path.normpath(os.path.join(git_dir, target))
        except OSError:
            pass
        return os.path.isfile(os.path.join(common_dir, "shallow"))
    except OSError:
        return False


def shallow_clone_refusal() -> int:
    """Code de sortie fail-closed du lecteur de claims, avec sa reparation."""
    print("SHALLOW_CLONE: clone peu profond -- provenance Git inverifiable, "
          "aucun verdict rendu (#34161).", file=sys.stderr)
    print("  Repare avec : git fetch --unshallow (ou git fetch --deepen <n> "
          "si un approfondissement partiel suffit), puis relance.", file=sys.stderr)
    return SHALLOW_CLONE_EXIT
