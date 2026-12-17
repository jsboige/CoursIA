"""Rejeu local des tests en echec sur la base (#32382).

Le module est **isole** du reste de l'organe pour une raison de taille :
`scripts/ci/classify_pr_gate_red.py` ne doit pas depasser le plafond des
scripts neufs (800 lignes, cf. `scripts/tests/test_script_size_ratchet.py`),
et le rejeu local est une **preoccupation distincte** -- il ecrit sur le
depot (worktree jetable), la ou l'organe ne fait que lire GitHub.

Il ne fait qu'un appel a la moitie pure pour lire les identifiants
d'echec dans la sortie de pytest ; il n'invente aucun verdict.
"""

from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile

try:
    import pr_gate_red_classify as _pur
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import pr_gate_red_classify as _pur  # type: ignore[no-redef]

#: Delai d'un rejeu local, en secondes.
REPLAY_TIMEOUT = 1800


def replay_on_base(
    base_ref: str,
    test_files: list[str],
    timeout: int = REPLAY_TIMEOUT,
) -> dict[str, list[str]]:
    """Rejoue des fichiers de test dans un worktree jetable a la base.

    Rend un dictionnaire ``fichier de test -> identifiants en echec sur la
    base``. Le worktree est **retire** a la fin, sans `--force` : un worktree
    sale signifie que le rejeu a modifie l'arbre, et il faut le dire plutot
    que de le vider de force.
    """
    if not test_files:
        return {}
    worktree = tempfile.mkdtemp(prefix="classify-pr-gate-red-")
    shutil.rmtree(worktree, ignore_errors=True)
    created = False
    try:
        add = subprocess.run(
            ["git", "worktree", "add", "--detach", worktree, base_ref],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        if add.returncode != 0:
            raise RuntimeError(f"git worktree add -> {add.returncode}: {add.stderr[:200]}")
        created = True
        out: dict[str, list[str]] = {}
        for test_file in test_files:
            proc = subprocess.run(
                [sys.executable, "-m", "pytest", test_file, "-q"],
                cwd=worktree,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout,
            )
            out[test_file] = _pur.parse_failing_tests(proc.stdout or "")
        return out
    finally:
        if created:
            subprocess.run(
                ["git", "worktree", "remove", worktree],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
        shutil.rmtree(worktree, ignore_errors=True)
