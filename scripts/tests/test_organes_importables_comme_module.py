"""#33475 -- les organes de `scripts/` doivent etre importables comme module.

Un organe qui importe ses voisins **a plat** (`from grain_tag import ...`)
ne s'importe que si son propre repertoire est sur `sys.path`. En execution
directe (`python scripts/<organe>.py`) c'est le cas ; en import comme module
(`python -m scripts.<organe>`, ou depuis la racine du depot), ca ne l'est
pas : l'import echoue sur `ModuleNotFoundError`.

Le correctif est **un seul mecanisme** : `scripts/__init__.py` place son
propre repertoire sur `sys.path` (en FIN de liste, convention de
`scripts/grain_tag.py:75`). Un mecanisme par fichier n'aurait pas pu
couvrir les deux organes hors perimetre de la voie rapide : l'un est dans le
diff d'une PR ouverte d'une autre lane, l'autre est une couche de DECISION
dont le contrat de purete interdit `sys` et `pathlib`.

Le temoin mesure la **CLASSE**, pas un fichier : il rejoue l'import de chaque
organe dont l'import plat est de niveau module, dans un sous-processus
neuf dont le `cwd` est la racine du depot (le contexte qui echoue). Un
sous-processus par organe : dans un seul interpreteur, le premier import
reussi AJOUTE le repertoire a `sys.path` et masquerait les suivants.
"""
from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path
from typing import Iterator

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = REPO_ROOT / "scripts"
COORD = SCRIPTS / "coordination"

# Les cinq organes releves en echec dans l'issue #33475.
ORGANES = (
    "candidate_delivered",
    "candidate_delivered_classify",
    "check_lane_claim",
    "variation_signals",
    "verifier_cleanup",
)


def _module_level_imports(tree: ast.AST) -> Iterator[str]:
    """Les modules importes A PLAT au niveau du module (pas dans une fonction).

    Les imports sous condition (try/if) sont comptes : ils s'executent a
    l'import. Les corps de fonction et de classe sont exclus : ils ne
    s'executent pas a l'import.
    """
    def walk(nodes: list[ast.stmt]) -> Iterator[str]:
        for node in nodes:
            if isinstance(node, ast.Import):
                for alias in node.names:
                    yield alias.name.split(".")[0]
            elif isinstance(node, ast.ImportFrom):
                if node.level == 0 and node.module:
                    yield node.module.split(".")[0]
            elif isinstance(node, (ast.Try, ast.If, ast.With)):
                yield from walk(node.body)
                yield from walk(getattr(node, "orelse", []) or [])
                yield from walk(getattr(node, "finalbody", []) or [])
                handlers = getattr(node, "handlers", []) or []
                for handler in handlers:
                    yield from walk(handler.body)

    yield from walk(getattr(tree, "body", []))


def _flat_sibling_scripts() -> list[str]:
    """Les scripts dont l'import de niveau module porte un nom de voisin."""
    stems = {p.stem for p in SCRIPTS.glob("*.py")}
    coord_stems = {p.stem for p in COORD.glob("*.py")}
    out: list[str] = []
    for path in sorted(SCRIPTS.glob("*.py")):
        if path.name.startswith("_"):
            continue
        try:
            tree = ast.parse(path.read_text(encoding="utf-8", errors="replace"))
        except SyntaxError:
            continue
        names = set(_module_level_imports(tree))
        if names & (stems | coord_stems):
            out.append(path.stem)
    return out


def _import_as_module(stem: str) -> tuple[int, str]:
    """Importe `scripts.<stem>` dans un sous-processus neuf, depuis la racine.

    Contrat : (code de retour, sortie d'erreur). 0 = import reussi.
    """
    proc = subprocess.run(
        [
            sys.executable,
            "-c",
            f"import importlib; importlib.import_module('scripts.{stem}')",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return proc.returncode, proc.stderr


def test_les_cinq_organes_de_l_issue_s_importent_comme_module() -> None:
    """#33475 : les cinq organes releves s'importent depuis la racine."""
    echecs: list[str] = []
    for stem in ORGANES:
        rc, err = _import_as_module(stem)
        if rc != 0:
            detail = err.strip().splitlines()[-1] if err.strip() else f"rc={rc}"
            echecs.append(f"{stem} : {detail}")
    assert not echecs, (
        "Ces organes doivent s'importer comme module depuis la racine du "
        "depot (le chemin de repli `python -m scripts.<organe>` l'exige) :\n"
        + "\n".join(echecs)
    )


def test_aucun_organe_a_import_plat_ne_reste_hors_classe() -> None:
    """#33475 : la classe entiere est couverte, sans exemption silencieuse."""
    echecs: list[str] = []
    for stem in _flat_sibling_scripts():
        rc, err = _import_as_module(stem)
        if rc != 0:
            detail = err.strip().splitlines()[-1] if err.strip() else f"rc={rc}"
            echecs.append(f"{stem} : {detail}")
    assert not echecs, (
        "Ces organes ont un import plat de niveau module et ne s'importent "
        "pas depuis la racine du depot. Le paquet `scripts` doit placer son "
        "repertoire sur sys.path (scripts/__init__.py).\n"
        + "\n".join(echecs)
    )


def test_le_paquet_scripts_place_son_repertoire_sur_sys_path() -> None:
    """#33475 : le mecanisme est mesure, pas suppose."""
    programme = "\n".join([
        "import sys",
        "import scripts",
        f"assert {str(SCRIPTS)!r} in sys.path, 'scripts/ absent de sys.path'",
        "print('ok')",
    ])
    resultat = subprocess.run(
        [sys.executable, "-c", programme],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert resultat.returncode == 0, resultat.stderr
    assert "ok" in resultat.stdout, resultat.stdout
