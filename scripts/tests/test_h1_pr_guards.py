"""Tests du cablage des deux organs de titres H1 (#32036, trou T2 de #31426).

Le registre de la voie rapide porte desormais deux gardes advisories sur les
titres H1, toutes deux bouclees sur les carnets CHANGES par la PR :

  - `H1 ordinal agreement (changed notebooks, advisory)` : `check_h1_ordinal_
    agreement.py --fail` fait rage sur une DERIVE d'ordinal (le H1 nomme une
    autre identite que le nom de fichier). Les classes `generic`, `ambiguous`
    et `missing_h1` restent RAPPORTES dans la sortie publiee sans faire rage :
    ce sont des decisions de convention de nommage, pas des derives (cf la
    docstring de l'organe, #22291).
  - `H1 hygiene scan (changed notebooks, advisory)` : jambe PR de
    `h1_hygiene_scan.py`. L'organe est advisory par construction (#11840, il
    rend toujours 0) : son signal vit dans la sortie publiee, pas dans un code
    de retour. Le balayage nocturne du stock reste en place.

Ces tests couvrent :
  - le REGISTRE : declaration, perimetre, iteration par carnet, argv qui porte
    le jeton `{changed_paths}` et le substitue ;
  - l'ITERATION : le detecteur n'est PAS passe au detecteur de carnets
    (incident #13220 : la PR qui ajoute la garde echouait dessus) ;
  - le VERDICT CIBLE : un carnet dont le H1 contredit son nom de fichier fait
    rage ; un H1 generique est rapporte sans faire rage ;
  - la JAMBE HYGIENE : un H1 avec markup inline est rapporte, jamais bloquant.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import fast_lane  # noqa: E402
from fast_lane_registry import TRANCHE50  # noqa: E402

ORDINAL_GUARD = "H1 ordinal agreement (changed notebooks, advisory)"
HYGIENE_GUARD = "H1 hygiene scan (changed notebooks, advisory)"

ORGAN_ORDINAL = "scripts/notebook_tools/check_h1_ordinal_agreement.py"
ORGAN_HYGIENE = "scripts/notebook_tools/prose/h1_hygiene_scan.py"


def _guard(name: str):
    found = [g for g in TRANCHE50 if g.name == name]
    assert len(found) == 1, f"garde {name!r} absente ou dupliquee dans TRANCHE50"
    return found[0]


# --- le registre -------------------------------------------------------------

def test_les_deux_gardes_sont_declarees_advisory():
    """Une PR qui touche un carnet est jugee sur ses titres H1, jamais bloquee."""
    for name in (ORDINAL_GUARD, HYGIENE_GUARD):
        guard = _guard(name)
        assert guard.blocking is False, name
        assert guard.needs_base is False, name
        # Le verdict porte sur les carnets CHANGES, pas sur un delta base/tete
        # : l'organe d'ordinal ne compare pas a une base, il lit le carnet.
        assert guard.diff_bounded is False, name


def test_le_perimetre_couvre_les_carnets_et_l_organe():
    for name, organ in ((ORDINAL_GUARD, ORGAN_ORDINAL),
                        (HYGIENE_GUARD, ORGAN_HYGIENE)):
        guard = _guard(name)
        assert "**.ipynb" in guard.paths, name
        assert organ in guard.paths, name
        # L'iteration est restreinte aux carnets : le detecteur et le registre
        # ne sont PAS passes au detecteur (incident #13220).
        assert guard.iterate_paths == ["**.ipynb"], name
        assert organ not in guard.iterate_paths, name


def test_l_argv_porte_le_jeton_de_carnet_change():
    """`{changed_paths}` est substitue par un chemin a la fois (`run_iter`)."""
    guard = _guard(ORDINAL_GUARD)
    assert "{changed_paths}" in guard.argv
    resolved = fast_lane.substitute(list(guard.argv),
                                    {"changed_paths": "Serie-01-X.ipynb"})
    assert resolved[-1] == "Serie-01-X.ipynb"
    # `--fail` est ce qui transforme une derive en verdict : sans lui l'organe
    # est advisory et ne rend jamais 1.
    assert "--fail" in resolved
    assert resolved[resolved.index("--paths") + 1] == "Serie-01-X.ipynb"


def test_la_jambe_hygiene_n_itere_que_sur_les_carnets():
    """Controle negatif de l'iteration : l'organe est dans `paths` (le garde
    repart quand il change) mais jamais dans l'iter-set."""
    guard = _guard(HYGIENE_GUARD)
    assert guard.iterates_paths is True
    assert guard.iterate_paths == ["**.ipynb"]
    assert ORGAN_HYGIENE not in guard.iterate_paths


# --- fixtures ----------------------------------------------------------------

def _notebook(h1: str) -> dict:
    return {
        "cells": [
            {"cell_type": "markdown", "id": "c1", "metadata": {},
             "source": [h1 + "\n"]},
            {"cell_type": "code", "execution_count": 1, "id": "c2",
             "metadata": {}, "outputs": [], "source": ["print(1)\n"]},
        ],
        "metadata": {
            "kernelspec": {"display_name": "Python 3", "language": "python",
                           "name": "python3"},
            "language_info": {"name": "python", "version": "3.11.0"},
        },
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _write(tmp_path: Path, name: str, h1: str) -> Path:
    target = tmp_path / name
    target.write_text(json.dumps(_notebook(h1), ensure_ascii=False),
                      encoding="utf-8")
    return target


def _first_json(text: str):
    """Le premier objet/tableau JSON complet d'une sortie.

    `h1_hygiene_scan.py` imprime son JSON **puis** une ligne `::warning::`
    (son mode advisory, #11840) : la sortie n'est donc pas un JSON pur. Le
    decodage brut s'arrete a la fin du premier document.
    """
    value, _end = json.JSONDecoder().raw_decode(text.lstrip())
    return value


def _run(argv_template: list[str], target: Path) -> subprocess.CompletedProcess:
    """Execute la commande du garde telle que le moteur la substitue.

    `argv[0]` est remplace par l'interpreteur courant : le cablage teste est la
    forme de la commande (jeton, drapeaux, ordre), pas le nom de l'executable.
    """
    argv = fast_lane.substitute(list(argv_template),
                                {"changed_paths": target.as_posix()})
    argv[0] = sys.executable
    return subprocess.run(argv, capture_output=True, text=True,
                          encoding="utf-8", errors="replace", check=False)


# --- le verdict cible : la derive d'ordinal ----------------------------------

def test_une_derive_d_ordinal_est_signalee(tmp_path):
    """Le cas fondateur de #22291 : le H1 nomme une autre identite que le
    fichier. `--fail` le rend visible (rc 1), la garde reste advisory."""
    target = _write(tmp_path, "GameTheory-03c-Chambres.ipynb",
                    "# GameTheory 3b : Chambres")
    proc = _run(_guard(ORDINAL_GUARD).argv, target)
    assert proc.returncode == 1, proc.stdout + proc.stderr
    report = json.loads(proc.stdout)
    assert [f["kind"] for f in report["drift"]] == ["drift"]
    assert report["drift"][0]["file_says"] == "gametheory-3c"
    assert report["drift"][0]["says"] == "gametheory-3b"


def test_un_h1_generique_est_raporte_sans_rager(tmp_path):
    """CONTROLE NEGATIF : « Notebook 9 » est interchangeable, c'est une
    convention de nommage -- rapporte, jamais compte comme derive."""
    target = _write(tmp_path, "Sudoku-09-Resolution.ipynb",
                    "# Notebook 9: Resolution de Sudoku")
    proc = _run(_guard(ORDINAL_GUARD).argv, target)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    report = json.loads(proc.stdout)
    assert report["drift"] == []
    assert [f["kind"] for f in report["generic"]] == ["generic"]


def test_un_carnet_conforme_ne_produit_rien(tmp_path):
    """Le H1 porte la meme identite que le fichier : rien a signaler."""
    target = _write(tmp_path, "KNOTS-01-Conway-Proofs.ipynb",
                    "# KNOTS-01 — Conway")
    proc = _run(_guard(ORDINAL_GUARD).argv, target)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    report = json.loads(proc.stdout)
    assert report["drift"] == [] and report["generic"] == []
    assert report["ambiguous"] == [] and report["missing_h1"] == []


# --- la jambe hygiene ---------------------------------------------------------

def test_un_h1_hygiene_est_raporte_sans_rager(tmp_path):
    """`h1_hygiene_scan.py` est advisory par construction (#11840) : il rend
    toujours 0 et son signal vit dans la sortie publiee."""
    target = _write(tmp_path, "Demo-01-Introduction.ipynb",
                    "# Notebook: Demo **gras**")
    proc = _run(_guard(HYGIENE_GUARD).argv, target)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    findings = _first_json(proc.stdout)
    assert len(findings) == 1
    defects = set(findings[0]["defects"])
    assert "notebook-prefix" in defects
    assert "inline-markdown" in defects
    # La ligne d'avertissement advisory fait partie de la sortie publiee.
    assert "::warning::" in proc.stdout


def test_la_jambe_hygiene_se_tait_sur_un_titre_propre(tmp_path):
    target = _write(tmp_path, "Demo-01-Introduction.ipynb",
                    "# Demo — introduction")
    proc = _run(_guard(HYGIENE_GUARD).argv, target)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert _first_json(proc.stdout) == []
    assert "::warning::" not in proc.stdout


def test_le_pre_controle_de_l_ordinal_est_un_self_test_reel():
    """Le pre-argv prouve que l'organe tire : un detecteur qui ne peut pas
    prouver qu'il tire est indiscernable d'un detecteur debranche (#11685).
    """
    guard = _guard(ORDINAL_GUARD)
    assert guard.pre_argv, ORDINAL_GUARD
    proc = subprocess.run([sys.executable, *guard.pre_argv[1:]],
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "self-test" in proc.stdout


def test_le_pre_controle_de_l_hygiene_est_un_self_test_reel():
    """P3 de la revue NanoClaw sur #32101 : la jambe hygiene avait un pre-argv
    vide — au runtime, sur des carnets propres, l'organe rend une sortie
    identique a celle d'un organe casse ou d'un chemin mal substitue. Le
    remede est un `--self-test` dans l'organe, cable ici comme la jambe soeur.
    """
    guard = _guard(HYGIENE_GUARD)
    assert guard.pre_argv, HYGIENE_GUARD
    proc = subprocess.run([sys.executable, *guard.pre_argv[1:]],
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert "self-test" in proc.stdout