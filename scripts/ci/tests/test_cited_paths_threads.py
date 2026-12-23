"""Le parallélisme d'une passe `git grep` ne change que le COUT, jamais le VERDICT.

La présélection de `scripts/ci/cited_paths_diff.py` garde une passe `git grep
-E` sur les carnets (noms échappés ou coupés entre deux lignes de cellule).
Elle rend un ENSEMBLE de chemins (`git grep -l`) : l'ordre n'a aucune valeur
semantique, le parallélisme ne peut donc pas changer le verdict de l'organe.
La recherche des noms entiers, elle, ne passe plus par `git grep` ; son
équivalence est prouvée dans `test_cited_paths_preselection.py`.

Ce que ces tests prouvent :

1. **le temoin mord** : la passe utilise le nombre de threads de la
   fonction, quel que soit le nombre de noms, jamais un nombre en dur ;
2. **le verdict ne bouge pas** : les DEUX executions rendent le MEME
   ensemble de chemins, sur un depot jetable construit pour l'occasion ;
3. **la valeur est bornee** : elle suit le nombre de coeurs reels, avec un
   plancher de 1 et un plafond de 8.
"""

import os
import pathlib
import subprocess
import sys

import pytest

ICI = pathlib.Path(__file__).resolve().parent
CI = ICI.parent
sys.path.insert(0, str(CI))

import cited_paths_diff as CPD  # noqa: E402


# ---------------------------------------------------------------------------
# Outils
# ---------------------------------------------------------------------------

def _depot(tmp_path: pathlib.Path) -> pathlib.Path:
    """Un depot jetable suivi par git, avec des surfaces qui cite."""
    root = tmp_path / "depot"
    root.mkdir()
    subprocess.run(["git", "init", "-q"], cwd=str(root), check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"],
                   check=True, capture_output=True)
    subprocess.run(["git", "-C", str(root), "config", "user.email",
                    "test@example.invalid"], check=True, capture_output=True)
    # Une surface qui cite un nom present dans une AUTRE surface : la
    # preselection doit la trouver.
    (root / "docs").mkdir()
    (root / "docs").joinpath("page.md").write_text(
        "Voir scripts/outil.py pour le detail.\n", encoding="utf-8")
    (root / "scripts").mkdir()
    (root / "scripts").joinpath("outil.py").write_text("x = 1\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(root), "commit", "-qm", "base"],
                   check=True, capture_output=True)
    return root


def _preselection(root: pathlib.Path, noms: list[str], threads: str):
    """La passe de preselection, avec un nombre de threads impose."""
    arbre = CPD.Arbre(root, "HEAD")
    argv_threads = f"--threads={threads}"
    lignes = ("\n".join(sorted(noms)) + "\n").encode("ascii")
    globs = [":(glob,icase)**/*" + ext for ext in CPD.SURFACES]
    brut = CPD._git(arbre.root, "grep", argv_threads, "--no-textconv", "-z",
                    "-l", "-F", "-f", "-", arbre.rev, "--", *globs,
                    stdin=lignes, codes=(0, 1))
    return {p.removeprefix(arbre.rev + ":")
            for p in CPD._chemins(brut)}


# ---------------------------------------------------------------------------
# 1. le temoin mord
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("nb", [1, 100])
def test_la_passe_ne_reste_pas_serie(monkeypatch, nb):
    """Le temoin mord : une seule passe, au nombre de threads de la fonction.

    On observe l'argv reellement passe a `git`, en interceptant `_git`.
    """
    vus: list[list[str]] = []

    def _espion(root, *args, stdin=None, codes=(0, 1)):
        vus.append(list(args))
        return b""

    monkeypatch.setattr(os, "cpu_count", lambda: 8)
    monkeypatch.setattr(CPD, "_git", _espion)
    arbre = CPD.Arbre.__new__(CPD.Arbre)
    arbre.root = pathlib.Path(".")
    arbre.rev = "HEAD"
    arbre.fichiers = {}
    arbre.liens = {}

    CPD._referents(arbre, [f"outil_{i:03d}.py" for i in range(nb)])

    assert [a[0] for a in vus] == ["grep"], vus
    assert "--threads=8" in vus[0] and "-E" in vus[0], vus


# ---------------------------------------------------------------------------
# 2. le verdict ne bouge pas
# ---------------------------------------------------------------------------

def test_le_parallelisme_ne_change_pas_le_verdict(tmp_path, monkeypatch):
    """Les deux executions rendent le MEME ensemble de chemins.

    C'est le pari de fond : `git grep -l` rend un ensemble, dont l'ordre
    n'a aucune valeur semantique. Si les deux ensembles divergeaient, le
    parallélisme pourrait changer le verdict de l'organe -- et le correctif
    serait alors interdit.
    """
    monkeypatch.setattr(os, "cpu_count", lambda: 8)
    root = _depot(tmp_path)
    noms = ["outil.py", "page.md"]
    serie = _preselection(root, noms, "1")
    parallele = _preselection(root, noms, str(CPD.threads_grep()))
    assert serie, "la fixture doit produire une preselection non vide"
    assert serie == parallele, (
        "le parallélisme a change l'ensemble des chemins : le correctif "
        "changerait le verdict, pas seulement le cout"
    )


# ---------------------------------------------------------------------------
# 3. la valeur est bornee
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(("coeurs", "attendu"), [
    (1, 1),
    (2, 2),
    (8, 8),
    (16, 8),
    (64, 8),
    (None, 1),
])
def test_le_nombre_de_threads_suit_le_nombre_de_coeurs(monkeypatch, coeurs,
                                                        attendu):
    """La valeur suit les coeurs reels, avec un plancher de 1 et un plafond de 8.

    Sans le plancher, une machine a un seul coeur lancerait un `git grep`
    multi-thread sur un disque ou le gain est nul. Sans le plafond, une
    machine a 64 coeurs lancerait 64 threads sur un arbre de 8 000 fichiers,
    ou le cout de synchronisation depasse le gain.
    """
    monkeypatch.setattr(os, "cpu_count", lambda: coeurs)
    assert CPD.threads_grep() == attendu
