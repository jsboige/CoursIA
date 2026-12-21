"""Rejeu local sur la base dans un worktree jetable (#32382).

La sortie textuelle de pytest ne permet pas de distinguer un test réussi
d'un test absent. Le fils enregistre les phases par identifiant exact.
La décision appartient à pr_gate_red_decide.apply_replay.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

REPLAY_TIMEOUT = 1800

# Ce code est execute dans le processus de la base : aucun import du code de
# la tete ne doit contaminer les imports du worktree.
_COLLECTEUR = r'''
import json
import sys
import pytest

class Collecteur:
    def __init__(self):
        self.rapports = {}
        self.collecte_erreur = False

    def pytest_runtest_logreport(self, report):
        # Un XPASS strict est rendu comme un échec sans attribut wasxfail.
        xfail = hasattr(report, "wasxfail") or (
            report.failed and str(report.longrepr).startswith("[XPASS(strict)]")
        )
        self.rapports.setdefault(report.nodeid, []).append(
            [report.when, report.outcome, xfail]
        )

    def pytest_collectreport(self, report):
        if report.failed:
            self.collecte_erreur = True

collecteur = Collecteur()
code = pytest.main(["-p", "no:cacheprovider", "-q", "--", sys.argv[1]], plugins=[collecteur])
with open(sys.argv[2], "w", encoding="utf-8") as fichier:
    json.dump({"rapports": collecteur.rapports,
               "collecte_erreur": collecteur.collecte_erreur}, fichier)
sys.exit(code)
'''


class Releve(dict[str, list[str]]):
    """Dictionnaire compatible JSON, enrichi de preuves par fichier."""

    def __init__(self) -> None:
        super().__init__()
        self.preuves: dict[str, dict] = {}


def _phases_valides(phases: object) -> bool:
    """Valide uniquement la forme. La décision vérifie les triplets et leur ordre."""
    if not isinstance(phases, list):
        return False
    for phase in phases:
        if not isinstance(phase, list) or len(phase) != 3:
            return False
        moment, resultat, xfail = phase
        if moment not in ("setup", "call", "teardown"):
            return False
        if resultat not in ("passed", "failed", "skipped") or not isinstance(xfail, bool):
            return False
    return True


def _rejouer_fichier(worktree: str, test_file: str, timeout: int) -> dict:
    chemin = (Path(worktree) / test_file).resolve()
    if not chemin.is_relative_to(Path(worktree).resolve()) or not chemin.is_file():
        return {"erreur": "fichier absent du worktree de la base"}
    with tempfile.TemporaryDirectory(prefix="preuve-rejeu-") as dossier:
        preuve = Path(dossier) / "rapports.json"
        try:
            proc = subprocess.run(
                [sys.executable, "-c", _COLLECTEUR, test_file, str(preuve)],
                cwd=worktree, capture_output=True, timeout=timeout,
                env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
            )
        except subprocess.TimeoutExpired:
            return {"erreur": "delai du rejeu depasse"}
        except OSError as exc:
            return {"erreur": f"impossible de lancer pytest ({exc})"}

        # Le code 1 peut couvrir dans le même fichier un échec et des succès.
        if proc.returncode == 5:
            return {"erreur": "aucun test collecte ou selectionne (code 5)"}
        if proc.returncode not in (0, 1):
            return {"erreur": f"collecte ou session pytest interrompue (code {proc.returncode})"}
        try:
            donnees = json.loads(preuve.read_text(encoding="utf-8"))
            rapports = donnees["rapports"]
            if donnees["collecte_erreur"] is not False:
                return {"erreur": "collecte pytest incomplete"}
            if not isinstance(rapports, dict) or not all(map(_phases_valides, rapports.values())):
                raise ValueError("rapports invalides")
        except (OSError, ValueError, KeyError, TypeError):
            return {"erreur": "preuve du rejeu absente ou illisible"}
        return {"rapports": rapports}


def replay_on_base(
    base_ref: str,
    test_files: list[str],
    timeout: int = REPLAY_TIMEOUT,
) -> Releve:
    """Sérialise les échecs par fichier. Les preuves restent dans Releve.preuves, hors JSON."""
    out = Releve()
    if not test_files:
        return out
    worktree = tempfile.mkdtemp(prefix="classify-pr-gate-red-")
    created = False
    try:
        add = subprocess.run(
            ["git", "worktree", "add", "--detach", worktree, base_ref],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if add.returncode != 0:
            raise RuntimeError(f"git worktree add -> {add.returncode}: {add.stderr[:200]}")
        created = True
        for test_file in test_files:
            preuve = _rejouer_fichier(worktree, test_file, timeout)
            out.preuves[test_file] = preuve
            out[test_file] = sorted(
                nodeid for nodeid, phases in preuve.get("rapports", {}).items()
                if phases == [
                    ["setup", "passed", False],
                    ["call", "failed", False],
                    ["teardown", "passed", False],
                ]
            )
        return out
    finally:
        if created:
            # Signaler le worktree conservé sans perdre les verdicts ni
            # mélanger le diagnostic de nettoyage à la sortie JSON.
            try:
                subprocess.run(
                    ["git", "worktree", "remove", worktree], check=True,
                    capture_output=True, text=True, encoding="utf-8", errors="replace",
                )
            except (OSError, subprocess.CalledProcessError) as exc:
                detail = getattr(exc, "stderr", None) or str(exc)
                print(f"Worktree conservé dans {worktree} ({detail.strip()[:200]})",
                      file=sys.stderr)
        elif os.path.isdir(worktree) and not os.listdir(worktree):
            os.rmdir(worktree)
