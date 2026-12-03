"""Garde subprocess : importer ``lean09_sk`` n'execute ni n'affiche rien.

Remede demande par la review Hermes de la PR #29450 : le paquet sorti du
carnet Lean-09 doit rester importable sans effet de bord -- ``rc=0``,
stdout vide, stderr vide -- y compris sans Semantic Kernel. La regression
initiale : les blocs de demonstration (``test_state = ProofState(...)``,
``runner = LeanRunner(...)`` puis appels de plugins) vivaient au niveau
module de ``plugins.py`` et ``agents.py`` et s'executaient a chaque import,
lancaient une verification Lean et faisaient echouer l'import silencieux
(reproduit en labo sur la tete 5a105f5b).

L'absence de Semantic Kernel est SIMULEE dans le premier test par
``sys.modules['semantic_kernel'] = None`` : un None dans sys.modules force
``ImportError`` pour le module et ses sous-modules, ce qui declenche le
repli du paquet exactement comme sur un poste ou la bibliotheque n'est pas
installee. Le second test joue l'import dans l'environnement reel de
l'interpreteur (``-I`` sans ``-S`` : site-packages conserves) : la meme
garde d'import silencieux s'applique que semantic_kernel soit present ou
absent sur le poste.

Le sous-processus tourne avec ``cwd`` = dossier de la serie Lean pour que
la recherche de ``notebook_dir`` dans ``state.py`` (strategie 2 : cwd et
parents) trouve ``lean_runner.py`` sans passer par le repli bruyant
(``warnings.warn`` vers stderr, qui ferait echouer la garde -- voulu : un
import qui avertisse n'est pas un import silencieux).
"""

import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent.parent  # MyIA.AI.Notebooks/SymbolicAI/Lean


def _run_import_subprocess(isolate: bool) -> subprocess.CompletedProcess:
    lines = [
        "import sys",
        # Simulation d'un poste sans Semantic Kernel : None dans sys.modules
        # force ImportError pour le module ET ses sous-modules, debranchant
        # chaque garde try/except ImportError du paquet sur sa branche repli.
        "sys.modules['semantic_kernel'] = None",
        f"sys.path.insert(0, {str(LEAN_DIR)!r})",
        "import lean09_sk",
    ]
    code = "\n".join(lines)
    argv = [sys.executable, "-I"]
    if isolate:
        argv.append("-S")
    argv += ["-c", code]
    return subprocess.run(
        argv,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
        cwd=str(LEAN_DIR),
    )


def _assert_silent_import(proc: subprocess.CompletedProcess) -> None:
    assert proc.returncode == 0, (
        f"import lean09_sk a echoue: rc={proc.returncode} "
        f"stdout={proc.stdout!r} stderr={proc.stderr!r}"
    )
    assert proc.stdout == "", (
        f"import lean09_sk a ecrit sur stdout (effet de bord de module): {proc.stdout!r}"
    )
    assert proc.stderr == "", (
        f"import lean09_sk a ecrit sur stderr (print ou warning de module): {proc.stderr!r}"
    )


def test_import_without_semantic_kernel_is_silent():
    """Sans site-packages ni semantic_kernel : import rc=0, 0 octet en sortie.

    Deterministe sur tout poste (y compris runner CI sans semantic_kernel) :
    ``-S`` retire site-packages, la simulation None couvre le reste.
    """
    _assert_silent_import(_run_import_subprocess(isolate=True))


def test_import_in_real_environment_is_silent():
    """Import dans l'environnement reel de l'interpreteur (site-packages inclus).

    Que semantic_kernel soit installe ou non sur le poste, l'import du paquet
    reste silencieux : la demonstration des cellules 14/24 du carnet vit dans
    le carnet, pas au niveau module du paquet.
    """
    _assert_silent_import(_run_import_subprocess(isolate=False))
