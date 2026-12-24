"""Detection d'un clone peu profond, indirection de worktree comprise (#34161)."""
from __future__ import annotations

import os
import sys


def is_shallow_repo() -> bool:
    """Vrai ssi Git marque le clone courant comme peu profond."""
    try:
        dotgit = os.path.join(os.getcwd(), ".git")
        if os.path.isdir(dotgit):
            git_dir = dotgit
        else:
            with open(dotgit, encoding="utf-8", errors="replace") as handle:
                first = handle.readline().strip()
            if not first.startswith("gitdir: "):
                return False
            target = first[len("gitdir: "):].strip()
            git_dir = target if os.path.isabs(target) else os.path.join(os.getcwd(), target)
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
    return 4
