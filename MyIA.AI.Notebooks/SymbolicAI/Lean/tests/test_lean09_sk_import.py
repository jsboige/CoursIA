"""Garde subprocess : importer ``lean09_sk`` n'execute ni n'affiche rien.

Remede demande par la review Hermes de la PR #29450 : le paquet sorti du
carnet Lean-09 doit rester importable sans effet de bord -- ``rc=0``,
stdout vide, stderr vide -- y compris sans Semantic Kernel. La regression
initiale : les blocs de demonstration (``test_state = ProofState(...)``,
``runner = LeanRunner(...)`` puis appels de plugins) vivaient au niveau
module de ``plugins.py`` et ``agents.py`` et s'executaient a chaque import,
lancaient une verification Lean et faisaient echouer l'import silencieux
(reproduit en labo sur la tete 5a105f5b).

L'absence de Semantic Kernel est SIMULEE par
``sys.modules['semantic_kernel'] = None`` : un None dans sys.modules force
``ImportError`` pour le module et ses sous-modules, ce qui declenche le
repli du paquet exactement comme sur un poste ou la bibliotheque n'est pas
installee.

La branche INVERSE (SK present) a son propre test, et il ne suppose rien du
poste : il ecrit une arborescence ``semantic_kernel`` minimale qu'il place
devant site-packages, puis controle les deux faits -- import muet, ET
``SK_AVAILABLE`` bien passe a ``True`` (sans quoi le test « SK present »
rejouerait le scenario « SK absent » sous un autre nom, le trou de
couverture releve par Hermes dans le delta du 03/12).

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


def _run_import_subprocess(
    isolate: bool,
    hide_semantic_kernel: bool = True,
    extra_path: Path | None = None,
) -> subprocess.CompletedProcess:
    lines = ["import sys"]
    if hide_semantic_kernel:
        # Simulation d'un poste sans Semantic Kernel : None dans sys.modules
        # force ImportError pour le module ET ses sous-modules, debranchant
        # chaque garde try/except ImportError du paquet sur sa branche repli.
        lines.append("sys.modules['semantic_kernel'] = None")
    if extra_path is not None:
        # Devant site-packages : un faux semantic_kernel l'emporte sur une
        # installation reelle du poste (test deterministe dans les deux cas).
        lines.append(f"sys.path.insert(0, {str(extra_path)!r})")
    lines.append(f"sys.path.insert(0, {str(LEAN_DIR)!r})")
    lines.append("import lean09_sk")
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

    Ce test rejoue le scenario SANS Semantic Kernel dans l'environnement
    complet (``-I`` sans ``-S``) : il ne couvre que cette branche. La branche
    SK-present a son propre test, ci-dessous.
    """
    _assert_silent_import(_run_import_subprocess(isolate=False))


def _ecrire_faux_semantic_kernel(racine: Path) -> Path:
    """Arborescence ``semantic_kernel`` minimale, suffisante pour ``agents.py``.

    Elle couvre exactement les imports de module du paquet (``Kernel``,
    ``ChatCompletionAgent``, ``FunctionChoiceBehavior``, ``OpenAIChatCompletion``,
    ``KernelArguments``, ``kernel_function``). Aucune classe ne fait quoi que ce
    soit : le test ne mesure que l'import, pas un appel LLM.
    """
    modules = {
        "__init__.py": "class Kernel:\n    pass\n",
        "agents/__init__.py": "class ChatCompletionAgent:\n    pass\n",
        "connectors/__init__.py": "",
        "connectors/ai/__init__.py": "class FunctionChoiceBehavior:\n    pass\n",
        "connectors/ai/open_ai/__init__.py": "class OpenAIChatCompletion:\n    pass\n",
        "functions/__init__.py": (
            "class KernelArguments:\n    pass\n\n"
            "def kernel_function(description='', name=None):\n"
            "    def decorator(func):\n"
            "        return func\n"
            "    return decorator\n"
        ),
    }
    base = racine / "semantic_kernel"
    for rel, contenu in modules.items():
        chemin = base / rel
        chemin.parent.mkdir(parents=True, exist_ok=True)
        chemin.write_text(contenu, encoding="utf-8")
    return racine


def test_import_with_semantic_kernel_present_is_silent(tmp_path):
    """Branche SK PRESENTE : import muet, et ``SK_AVAILABLE`` vaut bien ``True``.

    Deux mesures, parce qu'une seule ne prouve rien : l'import silencieux
    passerait aussi en mode repli. La sonde imprime ``SK_AVAILABLE`` depuis
    un sous-processus : si la branche SK n'etait pas prise, le test « SK
    present » serait le test « SK absent » sous un autre nom (trou de
    couverture releve dans le delta Hermes du 03/12).
    """
    faux = _ecrire_faux_semantic_kernel(tmp_path)
    _assert_silent_import(
        _run_import_subprocess(
            isolate=False, hide_semantic_kernel=False, extra_path=faux
        )
    )

    sonde = subprocess.run(
        [
            sys.executable,
            "-I",
            "-c",
            (
                "import sys\n"
                f"sys.path.insert(0, {str(faux)!r})\n"
                f"sys.path.insert(0, {str(LEAN_DIR)!r})\n"
                "import lean09_sk.agents as a\n"
                "print(a.SK_AVAILABLE)\n"
            ),
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
        cwd=str(LEAN_DIR),
    )
    assert sonde.returncode == 0, sonde.stderr
    assert sonde.stdout.strip() == "True", (
        f"la branche SK n'a pas ete prise avec un semantic_kernel present : "
        f"stdout={sonde.stdout!r} stderr={sonde.stderr!r}"
    )
