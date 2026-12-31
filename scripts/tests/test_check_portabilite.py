"""Tests du cliquet de portabilité (scripts/ci/check_portabilite.py).

Indépendants du système : aucun ne lance wsl ni un script, et le bit
exécutable est posé dans l'index git (core.filemode=false).
"""
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
import check_portabilite as cp  # noqa: E402


class ArbreFactice:
    modes = {"serie/lac/Cargo.toml": "100644", "serie/Utile.cs": "100644"}
    dossiers = {"serie", "serie/lac"}
    sous_modules = ("serie/externe/",)


def carnet(noyau: str, *cellules: str) -> str:
    return json.dumps({
        "metadata": {"kernelspec": {"name": noyau, "language": ""}},
        "cells": [{"cell_type": "code", "source": c.splitlines(True)}
                  for c in cellules],
        "nbformat": 4, "nbformat_minor": 5}, indent=1)


def familles(chemin: str, texte: str) -> list[str]:
    return [s.famille for s in cp.analyser(chemin, texte, ArbreFactice())]


def py(*cellules: str) -> list[str]:
    return familles("serie/a.ipynb", carnet("python3", *cellules))


def cs(*cellules: str) -> list[str]:
    return familles("serie/a.ipynb", carnet(".net-csharp", *cellules))


def rust(*cellules: str) -> list[str]:
    return familles("serie/a.ipynb", carnet("rust", *cellules))


WSL = 'import subprocess\nsubprocess.run(["wsl", "-e", "bash", "-lc", "lake build"])\n'


# ------------------------------------------------------------------- wsl
@pytest.mark.parametrize("source", [
    WSL,
    'cmd = ["wsl", "-d", distro] + extra\n',
    'subprocess.run("wsl lake build", shell=True)\n',
    # chemin POSIX détourné vers wsl : pas un test du système (MIMO-02)
    'def f(p):\n    if _is_wsl_path(p):\n        subprocess.run(["wsl", "-e", "x"])\n',
])
def test_wsl_nu_est_signale(source):
    assert py(source) == ["wsl"]


@pytest.mark.parametrize("source", [
    'import os, subprocess\nif os.name == "nt":\n    subprocess.run(["wsl", "-e", "x"])\n',
    'P = ["wsl", "-e"] if platform.system() == "Windows" else []\n',
    'windows = platform.system() == "Windows"\nif windows:\n    c = ["wsl", "-e"]\n',
    'if not is_native_platform():\n    c = ["wsl", "-e", "bash"]\n',
    'def f():\n    if sys.platform != "win32":\n        return\n    run(["wsl", "-e"])\n',
    'if shutil.which("wsl"):\n    run(["wsl", "-e"])\n',
    'try:\n    run(["wsl", "--status"])\nexcept FileNotFoundError:\n    pass\n',
    # sonde puis retour, dans la même boucle (Numerique-02)
    'for d in D:\n    try:\n        run(["wsl", "-d", d])\n    except FileNotFoundError:\n'
    '        continue\n    cmd = ["wsl", "-d", d]\n',
    'def _lancer_wsl():\n    run(["wsl", "-e"])\n',
    'print("wsl -d Ubuntu -- bash")\n',
    '# subprocess.run(["wsl", "-e"])\n"""run(["wsl", "-e"])"""\n',
])
def test_wsl_garde_ou_cite_n_est_pas_signale(source):
    assert py(source) == []


def test_variable_de_systeme_definie_dans_une_autre_cellule():
    assert py('NATIF = os.name != "nt"\n',
              'if not NATIF:\n    run(["wsl", "-e"])\n') == []


def test_wsl_en_csharp():
    nu = 'var p = new ProcessStartInfo("wsl", "-e bash");\n'
    assert cs(nu) == ["wsl"]
    assert cs('var p = new ProcessStartInfo { FileName = "wsl.exe" };\n') == ["wsl"]
    assert cs("if (OperatingSystem.IsWindows())\n{\n" + nu + "}\n") == []
    assert cs('bool win = OperatingSystem.IsWindows();\nif (win)\n{\n' + nu + "}\n") == []
    assert cs("if (!OperatingSystem.IsWindows()) return;\n" + nu) == []
    assert cs("// " + nu + 'Console.WriteLine("wsl -e bash");\n') == []


# -------------------------------------------------------------- :dep, #load
def test_dep_path_absent_puis_present():
    assert rust(':dep a = { path = "../lac" }\n') == ["chemin_dep"]
    assert rust(':dep a = { path = "./lac" }\n') == []
    assert rust(':dep a = { path = "./Lac" }\n') == ["chemin_dep"]  # casse
    assert rust(':dep a = { path = "./externe/x" }\n') == []  # sous-module
    assert rust(':dep ndarray = "0.17"\n') == []


def test_load_absent_present_et_hors_perimetre():
    assert cs('#load "./Absent.cs"\n') == ["chemin_load"]
    assert cs('#load "./Utile.cs"\n') == []
    assert cs('#load "Absent.cs"\n') == []  # nu : detect_bare_cross_dir_load
    assert cs('#load "../QuantConnect.csx"\n') == []
    assert cs('#r "../bin/Release/net9.0/A.dll"\n') == []
    assert cs('#r "nuget: Microsoft.Z3, 4.12.2"\n') == []


# ------------------------------------------------------------- consultatif
@pytest.mark.parametrize("source, famille", [
    ('run(["python", "x.py"])\n', "python_nu"),
    ('run("python x.py", shell=True)\n', "python_nu"),
    ('run(["tasklist"])\n', "commande_windows"),
])
def test_familles_consultatives(source, famille):
    assert py(source) == [famille]
    assert famille not in cp.BLOQUANTES


def test_commandes_consultatives_en_csharp():
    assert cs('var p = new ProcessStartInfo("python");\n') == ["python_nu"]
    assert cs('p.FileName = "cmd.exe";\n') == ["commande_windows"]
    assert cs('if (OperatingSystem.IsWindows()) p.FileName = "cmd.exe";\n') == []
    assert py('run([sys.executable, "x.py"])\n', 'R = "D:/dev/x.exe"\n') == []


def test_tests_et_archives_ignores():
    for chemin in ("serie/tests/a.py", "serie/test_a.py", "_archives/a.py",
                   "x/Truc.Tests/a.cs", "x/ext_tools/a.py"):
        assert cp.analyser(chemin, WSL, ArbreFactice()) == []


# ------------------------------------------------------------- dérogation
def test_derogation_avec_et_sans_raison():
    ligne = 'run(["wsl", "-e"])'
    assert py(f"{ligne}  # portabilite: ok outil réservé à Windows\n") == []
    assert py(f"# portabilite: ok outil réservé à Windows\n{ligne}\n") == []
    assert py(f"{ligne}  # portabilite: ok\n") == ["wsl"]
    assert py(f"# portabilite: ok raison\n\n{ligne}\n") == ["wsl"]


# ------------------------------------------------------- sur un vrai dépôt
class Depot:
    def __init__(self, racine: Path) -> None:
        self.racine = racine
        self.git("init", "-q", "-b", "main")
        for cle, valeur in (("user.name", "t"), ("user.email", "t@example.org"),
                            ("core.filemode", "false"),
                            ("core.autocrlf", "false")):
            self.git("config", cle, valeur)

    def git(self, *args: str) -> None:
        subprocess.run(["git", *args], cwd=self.racine, check=True,
                       capture_output=True)

    def ecrire(self, chemin: str, texte: str) -> None:
        cible = self.racine / chemin
        cible.parent.mkdir(parents=True, exist_ok=True)
        cible.write_text(texte, encoding="utf-8", newline="\n")

    def valider(self) -> None:
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "x")


@pytest.fixture
def depot(tmp_path, monkeypatch):
    d = Depot(tmp_path)
    monkeypatch.setattr(cp, "REPO_ROOT", tmp_path)
    d.ecrire("serie/a.ipynb", carnet("python3", "x = 1\n", WSL))
    d.ecrire("serie/r.ipynb", carnet("rust", ':dep a = { path = "../lib" }\n'))
    d.ecrire("lib/Cargo.toml", "[package]\n")
    d.ecrire("outils/go.sh", "#!/bin/sh\n")
    d.ecrire("outils/README.md", "Voir go.sh.\n")
    d.valider()
    d.git("tag", "base")
    return d


def juger(capsys) -> tuple[int, list[dict]]:
    code = cp.main(["--base", "base", "--json"])
    return code, json.loads(capsys.readouterr().out)["sites"]


def test_dette_de_la_base_deplacement_et_indentation(depot, capsys):
    indente = 'if True:\n    ' + WSL.split("\n")[1] + "\n"
    depot.ecrire("serie/a.ipynb",
                 carnet("python3", indente, "import subprocess\n", "x = 2\n"))
    depot.valider()
    assert juger(capsys) == (0, [])


def test_site_nouveau_en_plus_de_la_dette(depot, capsys):
    depot.ecrire("serie/a.ipynb", carnet("python3", "x = 1\n", WSL, WSL))
    depot.valider()
    code, sites = juger(capsys)
    assert code == 1
    assert [(s["famille"], s["cellule"]) for s in sites] == [("wsl", 2)]


def test_renommage_pur_et_avec_modification(depot, capsys):
    depot.git("mv", "serie/a.ipynb", "serie/b.ipynb")
    depot.valider()
    assert juger(capsys) == (0, [])
    texte = (depot.racine / "serie/b.ipynb").read_text(encoding="utf-8")
    depot.ecrire("serie/b.ipynb", texte.replace("x = 1", "x = 3"))
    depot.valider()
    assert juger(capsys) == (0, [])


def test_renommage_qui_casse_un_chemin_relatif(depot, capsys):
    depot.ecrire("serie/loin/.gitkeep", "")
    depot.git("mv", "serie/r.ipynb", "serie/loin/r.ipynb")
    depot.valider()
    code, sites = juger(capsys)
    assert code == 1 and [s["famille"] for s in sites] == ["chemin_dep"]


def test_script_documente_sans_bit(depot, capsys):
    depot.ecrire("outils/README.md", "Lancer :\n\n    ./go.sh\n")
    depot.valider()
    code, sites = juger(capsys)
    assert code == 1
    assert [(s["famille"], s["chemin"]) for s in sites] == [
        ("sh_non_executable", "outils/go.sh")]
    depot.git("update-index", "--chmod=+x", "outils/go.sh")
    depot.git("commit", "-q", "-m", "bit")
    assert juger(capsys) == (0, [])


def test_script_qui_perd_son_bit(depot, capsys):
    depot.ecrire("outils/README.md", "    ./go.sh\n")
    depot.git("add", "-A")
    depot.git("update-index", "--chmod=+x", "outils/go.sh")
    depot.git("commit", "-q", "-m", "bit")
    depot.git("tag", "-f", "base")
    depot.git("update-index", "--chmod=-x", "outils/go.sh")
    depot.git("commit", "-q", "-m", "perte")
    assert juger(capsys)[0] == 1


@pytest.mark.parametrize("readme", [
    "    bash go.sh\n",
    "    chmod +x go.sh\n    ./go.sh\n",
    "<!-- portabilite: ok lancé par bash en CI -->\n    ./go.sh\n",
])
def test_script_non_concerne(depot, capsys, readme):
    depot.ecrire("outils/README.md", readme)
    depot.valider()
    assert juger(capsys) == (0, [])


def test_consultatif_seul_sort_zero(depot, capsys):
    depot.ecrire("serie/c.py", 'run(["python", "x.py"])\n')
    depot.valider()
    code, sites = juger(capsys)
    assert code == 0 and [s["bloquant"] for s in sites] == [False]


def test_mode_fichiers_juge_tous_les_sites(depot, capsys):
    assert cp.main(["serie/a.ipynb"]) == 1
    sortie = capsys.readouterr().out
    assert "serie/a.ipynb, cellule 1, ligne 2" in sortie
    assert "Pourquoi" in sortie and "Correction" in sortie


def test_git_illisible_rend_deux(depot, capsys):
    assert cp.main(["--base", "inconnue"]) == 2
    shutil.rmtree(depot.racine / ".git", ignore_errors=True)
    assert cp.main(["serie/a.ipynb"]) == 2
