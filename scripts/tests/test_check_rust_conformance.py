#!/usr/bin/env python3
"""Temoins du harnais de conformite differentielle Rust (Pli 3, Epic Origami #26510).

Le pli exige DEUX controles :

- **positif** : le pilote `Sudoku/Sudoku-02-DancingLinks-Rust.ipynb` est
  conforme aux cotes declares ;
- **negatif** : une sortie alteree doit etre detectee.

Ces tests sont les temoins : ils rougissent sur un organe qui ne detecte pas
la divergence (controle negatif) ou qui declare conforme un pilote divergent
(controle positif).

Run: python -m pytest scripts/tests/test_check_rust_conformance.py -q
"""
import json
import shutil
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "notebook_tools"))

import check_rust_conformance as crc  # noqa: E402

REGISTRY = ROOT / "scripts" / "notebook_tools" / "rust_conformance.d"
PILOT_PY = "MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Python.ipynb"
PILOT_CS = "MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb"
PILOT_RS = "MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Rust.ipynb"


def _write_registry(directory: Path, entries: list[dict]) -> Path:
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / "entries.yaml"
    path.write_text(yaml.safe_dump(entries, allow_unicode=True, sort_keys=False),
                    encoding="utf-8")
    return directory


def _mini_notebook(path: Path, output_text: str) -> Path:
    """Ecrit un carnet minimal : une cellule de code, une sortie texte."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {
        "cells": [{
            "cell_type": "code",
            "execution_count": 1,
            "metadata": {},
            "outputs": [{"name": "stdout", "output_type": "stream", "text": [output_text]}],
            "source": ["print(1)"],
        }],
        "metadata": {"kernelspec": {"name": "python3"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")
    return path


def _copy_pilot(root: Path) -> dict[str, str]:
    """Copie les trois carnets du pilote dans un depot jetable."""
    sides = {"python": PILOT_PY, "csharp": PILOT_CS, "rust": PILOT_RS}
    out = {}
    for side, rel in sides.items():
        target = root / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / rel, target)
        out[side] = rel
    return out


# --- controle POSITIF --------------------------------------------------------


def test_le_pilote_est_conforme():
    """Le pilote, tel qu'il est commite, est conforme : les deux grandeurs
    declarees coincident sur les cotes qui les publient."""
    rc, report = crc.run(REGISTRY, ROOT)
    assert rc == 0, f"pilote non conforme : {json.dumps(report, ensure_ascii=False)}"
    assert report["divergences"] == 0
    # Le pilote se repere par son nom, pas par sa position : le registre
    # s'enrichit (csp-4-scheduling avant sudoku-02 alphabetiquement) sans
    # que ce temoin doive suivre l'ordre des fichiers.
    entry = next(e for e in report["entries"]
                 if e["name"] == "Sudoku-02 DancingLinks")
    assert entry is not None
    measures = {m["id"]: m for m in entry["measures"]}
    assert measures["solution_grid"]["status"] == "OK"
    assert measures["solution_grid"]["values"]["python"] == \
        measures["solution_grid"]["values"]["rust"]
    assert measures["resolution_ok"]["status"] == "OK"


def test_un_cote_absent_est_signale_sans_echouer():
    """Le cote C# ne materialise pas la grandeur : il est signale (motif lu),
    et sa declaration `absent` n'echoue pas -- l'absence est un fait
    DECLARE, pas une mesure manquante."""
    rc, report = crc.run(REGISTRY, ROOT)
    entry = next(e for e in report["entries"]
                 if e["name"] == "Sudoku-02 DancingLinks")
    grid = next(m for m in entry["measures"] if m["id"] == "solution_grid")
    assert "csharp" in grid["absent"]
    assert grid["absent"]["csharp"].strip()
    assert rc == 0


# --- controle NEGATIF --------------------------------------------------------


def test_une_sortie_alteree_est_detectee(tmp_path):
    """NEGATIF : la grille Rust alteree doit etre detectee.

    Le materiau est le pilote reel (copie dans un depot jetable) : on change un
    seul chiffre de la grille Rust, et l'organe doit signaler la divergence --
    c'est le controle que le pli demande explicitement.
    """
    root = tmp_path / "repo"
    paths = _copy_pilot(root)

    target = root / paths["rust"]
    nb = json.loads(target.read_text(encoding="utf-8"))
    cell = nb["cells"][4]
    text = "".join(
        "".join(o["text"]) for o in cell["outputs"] if "text" in o)
    assert "534678912" in text, "la cellule Rust ne porte pas la grille attendue"
    altered = text.replace("534678912", "534678913")
    cell["outputs"] = [{"name": "stdout", "output_type": "stream",
                        "text": [altered]}]
    target.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")

    registry = _write_registry(tmp_path / "registry", [{
        "name": "Sudoku-02 DancingLinks",
        "python": paths["python"],
        "csharp": paths["csharp"],
        "rust": paths["rust"],
        "measures": [{
            "id": "solution_grid",
            "reference": "python",
            "tolerance": 0,
            "sides": {
                "python": {"cell": 17,
                           "pattern": r"Solution trouvee en [^\n]*:\n(.*?)Solution valide",
                           "transform": "digits"},
                "rust": {"cell": 4, "pattern": r"((?:\d{9}\n){9})",
                         "transform": "digits"},
            },
        }],
    }])

    rc, report = crc.run(registry, root)
    assert rc == 1, "la divergence doit etre detectee (rc=1)"
    entry = report["entries"][0]
    assert entry["status"] == "DIVERGENCE"
    grid = next(m for m in entry["measures"] if m["id"] == "solution_grid")
    assert grid["status"] == "DIVERGENCE"
    assert any("rust != python" in f for f in grid["failures"])


def test_une_extraction_illisible_est_un_finding(tmp_path):
    """fail-CLOSED : un cote declare SANS `absent` dont l'extraction echoue est
    un finding -- l'organe ne peut pas se taire sur une extraction vide."""
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "rien a voir\n")
    _mini_notebook(root / "b.ipynb", "rien a voir\n")
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice",
        "python": "a.ipynb",
        "rust": "b.ipynb",
        "measures": [{
            "id": "absente",
            "reference": "python",
            "sides": {
                "python": {"cell": 0, "pattern": "(pas-la)",
                           "transform": "text"},
                "rust": {"cell": 0, "pattern": "(pas-la)",
                         "transform": "text"},
            },
        }],
    }])
    rc, report = crc.run(registry, root)
    assert rc == 1
    failures = report["entries"][0]["measures"][0]["failures"]
    assert any("motif absent" in f for f in failures)


def test_une_cellule_sans_sortie_est_un_finding(tmp_path):
    """Une cellule vide n'est pas une valeur : l'organe le signale."""
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "")
    _mini_notebook(root / "b.ipynb", "")
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice",
        "python": "a.ipynb",
        "rust": "b.ipynb",
        "measures": [{
            "id": "vide",
            "reference": "python",
            "sides": {
                "python": {"cell": 0, "pattern": "(.*)", "transform": "text"},
                "rust": {"cell": 0, "pattern": "(.*)", "transform": "text"},
            },
        }],
    }])
    rc, report = crc.run(registry, root)
    assert rc == 1
    failures = report["entries"][0]["measures"][0]["failures"]
    assert any("sans sortie" in f for f in failures)


# --- la selection : fail-CLOSED (temoins CLI) --------------------------------


def test_un_entry_inexistant_est_refuse(capsys):
    """NEGATIF CLI : une selection explicite qui ne correspond a aucun triplet
    est REFUSEE (rc=2), jamais un vert muet.

    Sans ce refus, une coquille dans le nom d'une entree (un tiret a la place
    du vide, ici) donnerait une « conformite » sans qu'aucune comparaison ait
    eu lieu.
    """
    rc = crc.main(["--entry", "sudoku-02-dancing-links", "--json",
                   "--registry", str(REGISTRY), "--repo-root", str(ROOT)])
    assert rc == 2, "une selection sans correspondance ne doit pas rendre 0"
    capture = capsys.readouterr()
    rapport = json.loads(capture.out)
    assert "error" in rapport, "le rapport doit nommer l'erreur"
    assert "introuvable" in rapport["error"]
    assert "introuvable" in capture.err, "le diagnostic doit etre lisible"


def test_un_entry_valide_est_controle(capsys):
    """CONTROLE POSITIF CLI : la meme selection, avec le bon nom, controle le
    triplet et rend 0 -- le refus de la selection ne doit pas etre un refus
    general."""
    rc = crc.main(["--entry", "sudoku-02-dancinglinks", "--json",
                   "--registry", str(REGISTRY), "--repo-root", str(ROOT)])
    assert rc == 0, "le pilote declare doit rester conforme"
    capture = capsys.readouterr()
    rapport = json.loads(capture.out)
    assert len(rapport["entries"]) == 1
    assert rapport["entries"][0]["name"] == "Sudoku-02 DancingLinks"


def test_un_registre_vide_est_refuse(tmp_path):
    """Un registre sans aucune entree ne controle rien : il rend 2, pas 0."""
    vide = tmp_path / "registre-vide"
    vide.mkdir()
    rc, rapport = crc.run(vide, tmp_path)
    assert rc == 2, "un registre vide ne peut pas rendre un vert"
    assert "vide" in rapport["error"]


def test_le_cote_non_reference_illisible_est_un_finding(tmp_path):
    """fail-CLOSED sur le cote NON de reference : la reference Python est
    lisible, seule l'extraction Rust echoue.

    L'organe doit signaler la divergence -- il ne peut pas comparer deux fois
    la reference et declarer conforme. C'est le mutant que le temoin
    d'echec d'extraction ne pinait pas : les deux cotes echouaient, donc le
    non-reference n'etait jamais exerce isolement.
    """
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "valeur : 42\n")
    _mini_notebook(root / "b.ipynb", "rien a voir\n")
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice", "python": "a.ipynb", "rust": "b.ipynb",
        "measures": [{
            "id": "rust_illisible",
            "reference": "python",
            "sides": {
                "python": {"cell": 0, "pattern": r"valeur : (\d+)",
                           "transform": "int"},
                "rust": {"cell": 0, "pattern": r"valeur : (\d+)",
                         "transform": "int"},
            },
        }]}])
    rc, report = crc.run(registry, root)
    assert rc == 1, "une extraction Rust illisible doit etre un finding"
    mesure = report["entries"][0]["measures"][0]
    assert mesure["status"] == "DIVERGENCE"
    assert mesure["values"]["python"] == 42, "la reference est lisible"
    assert "rust" not in mesure["values"], "le cote illisible ne doit pas avoir de valeur"
    assert any(f.startswith("rust:") for f in mesure["failures"]), \
        f"la failure doit nommer le cote Rust : {mesure['failures']}"


# --- la tolerance, unite -----------------------------------------------------


def test_la_tolerance_admise_un_ecart_et_le_refuse_au_dela(tmp_path):
    """La tolerance declaree s'applique aux grandeurs numeriques : sous la
    tolerance, conforme ; au-dela, divergence."""
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "valeur : 2.500\n")
    _mini_notebook(root / "b.ipynb", "valeur : 2.502\n")
    measure = {
        "id": "ecart",
        "reference": "python",
        "tolerance": 0.01,
        "sides": {
            "python": {"cell": 0, "pattern": r"valeur : ([\d.]+)", "transform": "float"},
            "rust": {"cell": 0, "pattern": r"valeur : ([\d.]+)", "transform": "float"},
        },
    }
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice", "python": "a.ipynb", "rust": "b.ipynb",
        "measures": [measure]}])

    rc, _report = crc.run(registry, root)
    assert rc == 0, "un ecart sous la tolerance doit etre accepte"

    measure["tolerance"] = 0.001
    registry = _write_registry(tmp_path / "registry2", [{
        "name": "factice", "python": "a.ipynb", "rust": "b.ipynb",
        "measures": [measure]}])
    rc, _report = crc.run(registry, root)
    assert rc == 1, "un ecart au-dela de la tolerance doit etre refuse"


def test_les_chaines_ignoreent_la_casse_si_demande(tmp_path):
    """`case_insensitive: true` compare sans distinguer la casse (les cotes
    n'ecrivent pas `true` de la meme facon)."""
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "resolu=True\n")
    _mini_notebook(root / "b.ipynb", "resolu=true\n")
    sides = {
        "python": {"cell": 0, "pattern": r"resolu=(\w+)", "transform": "text"},
        "rust": {"cell": 0, "pattern": r"resolu=(\w+)", "transform": "text"},
    }
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice", "python": "a.ipynb", "rust": "b.ipynb",
        "measures": [{"id": "ok", "reference": "python", "sides": sides}]}])
    assert crc.run(registry, root)[0] == 1, "sans case_insensitive, la casse compte"

    registry = _write_registry(tmp_path / "registry2", [{
        "name": "factice", "python": "a.ipynb", "rust": "b.ipynb",
        "measures": [{"id": "ok", "reference": "python",
                      "case_insensitive": True, "sides": sides}]}])
    assert crc.run(registry, root)[0] == 0


def test_un_carnet_absent_est_signale(tmp_path):
    """Un chemin declare qui n'existe pas est une anomalie du triplet, pas un
    silence."""
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "x\n")
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice", "python": "a.ipynb", "rust": "absent.ipynb",
        "measures": [{"id": "x", "reference": "python", "sides": {
            "python": {"cell": 0, "pattern": "(x)", "transform": "text"}}}]}])
    rc, report = crc.run(registry, root)
    assert rc == 1
    assert any("fichier absent" in m for m in report["entries"][0]["missing"])


def test_text_lf_neutralise_les_fins_de_ligne_et_rien_d_autre(tmp_path):
    """`text_lf` neutralise la seule difference de plateforme (un carnet C#
    execute sous Windows stocke ses sorties en CRLF) : la paire coincide, et
    tout ecart de contenu reste detecte. Le temoin sous `text` brut prouve que
    c'est bien la transformation qui rapproche les cotes, pas une extraction
    complaisante."""
    root = tmp_path / "repo"
    _mini_notebook(root / "python.ipynb", "ligne 1\nligne 2\n")
    _mini_notebook(root / "windows.ipynb", "ligne 1\r\nligne 2\r\n")
    _mini_notebook(root / "altere.ipynb", "ligne 1\r\nligne 3\r\n")
    pattern = "\\A\\s*(.*?)\\s*\\Z"

    def _entry(rust_notebook: str, rust_transform: str) -> list[dict]:
        return [{
            "name": "fins de ligne", "python": "python.ipynb",
            "rust": rust_notebook,
            "measures": [{
                "id": "texte", "reference": "python", "tolerance": 0,
                "sides": {
                    "python": {"cell": 0, "pattern": pattern, "transform": "text"},
                    "rust": {"cell": 0, "pattern": pattern,
                             "transform": rust_transform},
                }}]}]

    registry = _write_registry(tmp_path / "r_lf", _entry("windows.ipynb", "text_lf"))
    rc, report = crc.run(registry, root)
    assert rc == 0, report["entries"][0]["findings"]
    assert report["entries"][0]["measures"][0]["status"] == "OK"

    registry = _write_registry(tmp_path / "r_raw", _entry("windows.ipynb", "text"))
    rc, report = crc.run(registry, root)
    assert rc == 1, "sous `text` brut, CRLF et LF ne sont pas le meme texte"
    assert report["entries"][0]["measures"][0]["status"] == "DIVERGENCE"

    registry = _write_registry(tmp_path / "r_alt", _entry("altere.ipynb", "text_lf"))
    rc, report = crc.run(registry, root)
    assert rc == 1, "`text_lf` ne doit pas masquer un contenu different"


def test_le_decorateur_figure_en_fin_de_sortie_est_ignore(tmp_path):
    """Le backend inline ajoute `<Figure size ... with ... Axes>` apres
    l'image : la mesure textuelle tolere ce suffixe decoratif seul, sans
    masquer un ecart de contenu (temoin negatif)."""
    root = tmp_path / "repo"
    _mini_notebook(root / "python.ipynb",
                   "resultat final : 3 coups\n<Figure size 1200x450 with 2 Axes>\n")
    _mini_notebook(root / "rust.ipynb", "resultat final : 3 coups\n")
    _mini_notebook(root / "altere.ipynb",
                   "resultat final : 4 coups\n<Figure size 1200x450 with 2 Axes>\n")
    pattern = "\\A\\s*(.*?)\\s*(?:<Figure size \\d+x\\d+ with \\d+ Axes>)?\\s*\\Z"

    def _entry(rust_notebook: str) -> list[dict]:
        return [{
            "name": "decorateur figure", "python": "python.ipynb",
            "rust": rust_notebook,
            "measures": [{
                "id": "texte", "reference": "python", "tolerance": 0,
                "sides": {
                    "python": {"cell": 0, "pattern": pattern, "transform": "text"},
                    "rust": {"cell": 0, "pattern": pattern, "transform": "text"},
                }}]}]

    registry = _write_registry(tmp_path / "r_fig", _entry("rust.ipynb"))
    rc, report = crc.run(registry, root)
    assert rc == 0, report["entries"][0]["findings"]
    assert report["entries"][0]["measures"][0]["status"] == "OK"

    registry = _write_registry(tmp_path / "r_alt", _entry("altere.ipynb"))
    rc, report = crc.run(registry, root)
    assert rc == 1, "le suffixe Figure ne doit pas masquer un contenu different"
    assert report["entries"][0]["measures"][0]["status"] == "DIVERGENCE"


def test_les_etiquettes_se_comparent_independantement_de_leur_ordre(tmp_path):
    """Transformation `labels` : deux cores qui portent les MEMES etiquettes
    dans un ordre different sont conformes.

    L'ordre de retour d'un core n'est pas une garantie de l'API : comparer le
    core en texte strict comparerait la position d'une etiquette, grandeur
    qui n'en est pas une. Compare comme un ENSEMBLE, la mesure porte sur le
    contenu.
    """
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "Core = { x_eq_10  x_le_5 }\n")
    _mini_notebook(root / "b.ipynb", "Core = { x_le_5  x_eq_10 }\n")
    sides = {
        "python": {"cell": 0, "pattern": r"Core = \{ ([^}]*) \}", "transform": "labels"},
        "rust": {"cell": 0, "pattern": r"Core = \{ ([^}]*) \}", "transform": "labels"},
    }
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice", "python": "a.ipynb", "rust": "b.ipynb",
        "measures": [{"id": "core", "reference": "python", "sides": sides}]}])

    rc, report = crc.run(registry, root)
    assert rc == 0, "l'ordre ne doit pas peser sur la comparaison des etiquettes"
    mesure = report["entries"][0]["measures"][0]
    assert mesure["values"]["python"] == mesure["values"]["rust"]
    assert mesure["values"]["python"] == "x_eq_10 x_le_5"


def test_un_ensemble_d_etiquettes_different_est_detecte(tmp_path):
    """NEGATIF : deux cores de MEME taille mais de contenus differents sont
    divergents.

    C'est le miroir du temoin d'ordre : l'independance de l'ordre ne doit pas
    devenir une tolerance de contenu.
    """
    root = tmp_path / "repo"
    _mini_notebook(root / "a.ipynb", "Core = { x_eq_10  x_le_5 }\n")
    _mini_notebook(root / "b.ipynb", "Core = { x_eq_10  x_ge_3 }\n")
    sides = {
        "python": {"cell": 0, "pattern": r"Core = \{ ([^}]*) \}", "transform": "labels"},
        "rust": {"cell": 0, "pattern": r"Core = \{ ([^}]*) \}", "transform": "labels"},
    }
    registry = _write_registry(tmp_path / "registry", [{
        "name": "factice", "python": "a.ipynb", "rust": "b.ipynb",
        "measures": [{"id": "core", "reference": "python", "sides": sides}]}])

    rc, report = crc.run(registry, root)
    assert rc == 1, "des ensembles differents doivent etre detectes"
    mesure = report["entries"][0]["measures"][0]
    assert mesure["status"] == "DIVERGENCE"
    assert any("rust != python" in f for f in mesure["failures"])


def test_le_registre_entier_est_conforme_et_ne_retrecit_pas():
    """Le registre REEL, en entier, ne rend aucune divergence.

    Et surtout il ne retrecit pas : un registre qui perdrait des triplets
    resterait vert en couvrant moins de carnets. Le plancher fixe ici rend cet
    effondrement rouge, parce que c'est une perte de couverture, pas une
    conformite.

    Mesure a la livraison : 91 entrees declarees, 91 conformes, 0 divergence.
    """
    rc, report = crc.run(REGISTRY, ROOT)

    assert rc == 0, [e["findings"] for e in report["entries"] if e["findings"]]
    assert report["divergences"] == 0
    assert report["conformes"] == len(report["entries"])
    assert len(report["entries"]) >= 90, (
        f"le registre reel ne couvre plus que {len(report['entries'])} "
        "triplet(s) : la couverture a recule, ce n'est pas une conformite")
    assert all(e["status"] == "OK" for e in report["entries"]), (
        [e["name"] for e in report["entries"] if e["status"] != "OK"])


def test_le_rapport_json_decrit_le_registre_entier(capsys):
    """`--json` rend un rapport PARSABLE decrivant le registre ENTIER.

    Le rapport JSON est l'interface de l'organe pour ses consommateurs
    automatises (cable CI, sweep). Il doit donc decrire tous les triplets,
    pas une selection, et rester lisible par un tiers : c'est ce que controle
    ce temoin.
    """
    rc = crc.main(["--json"])

    assert rc == 0
    report = json.loads(capsys.readouterr().out)
    assert report["divergences"] == 0
    assert report["conformes"] == len(report["entries"])
    assert len(report["entries"]) >= 90, (
        "le rapport JSON doit decrire le registre entier, pas une selection")
    assert all(e["status"] == "OK" for e in report["entries"])
    assert all(e["source"] for e in report["entries"]), (
        "chaque entree du rapport doit nommer son fichier de registre")


# --- absence falsifiable (#30194) -------------------------------------------


def _absence_case(spec, csharp="result=42", python="result=42"):
    measure = {"id": "result", "reference": "python", "sides": {
        "python": {"cell": 0, "pattern": r"result=(\d+)", "transform": "int"},
        "csharp": spec,
    }}
    return crc.check_measure({}, measure, {"python": {0: python}, "csharp": {0: csharp}})


def test_absence_sans_selecteur_est_non_mesuree():
    for spec in ({"absent": "raison seule"},):
        result = _absence_case(spec)
        assert result["absent_checks"]["csharp"]["status"] == "unmeasured"
        assert result["absent"]["csharp"]


def test_absence_dementie_par_la_valeur_de_reference():
    spec = {"absent": "la valeur manque", "cell": 0,
            "pattern": r"result=(\d+)", "transform": "int"}
    result = _absence_case(spec)
    assert result["status"] == "DIVERGENCE"
    assert result["absent_checks"]["csharp"]["status"] == "contradicted"
    assert any("absence dementie" in f for f in result["failures"])


@pytest.mark.parametrize("output", ["result=43", "aucune valeur ici"])
def test_absence_confirmee_par_une_mesure_distincte(output):
    spec = {"absent": "la valeur manque", "cell": 0,
            "pattern": r"result=(\d+)", "transform": "int"}
    result = _absence_case(spec, output)
    assert result["status"] == "OK"
    assert result["absent_checks"]["csharp"]["status"] == "confirmed"


@pytest.mark.parametrize("spec", [
    {"absent": "raison", "pattern": "x"},
    {"absent": "raison", "cell": "bad"},
    {"absent": "raison", "cell": 0, "pattern": "["},
    {"absent": "raison", "cell": 0, "pattern": ""},
    {"absent": "raison", "cell": 0, "pattern": "absent", "transform": "inconnue"},
    {"absent": "raison", "cell": 99, "pattern": "x"},
    {"absent": "raison", "cell": True, "pattern": "x"},
])
def test_selecteur_absence_invalide_echoue(spec):
    result = _absence_case(spec)
    assert result["status"] == "DIVERGENCE"
    assert result["absent_checks"]["csharp"]["status"] == "invalid"
    assert result["failures"]


def test_absence_cellule_sans_sortie_n_est_pas_confirmee():
    spec = {"absent": "raison", "cell": 0, "pattern": "x"}
    result = _absence_case(spec, "")
    assert result["absent_checks"]["csharp"]["status"] == "unmeasured"


def test_absence_cli_dementie_et_sortie_json(tmp_path, capsys):
    root = tmp_path / "repo"
    for path in ("py.ipynb", "cs.ipynb", "rs.ipynb"):
        _mini_notebook(root / path, "result=42")
    registry = _write_registry(tmp_path / "registry", [{
        "name": "mesure", "python": "py.ipynb", "csharp": "cs.ipynb",
        "rust": "rs.ipynb", "measures": [{"id": "r", "reference": "python",
            "sides": {"python": {"cell": 0, "pattern": r"result=(\d+)", "transform": "int"},
                      "rust": {"cell": 0, "pattern": r"result=(\d+)", "transform": "int"},
                      "csharp": {"absent": "raison contredite", "cell": 0,
                                 "pattern": r"result=(\d+)", "transform": "int"}}}]}])
    rc = crc.main(["--registry", str(registry), "--repo-root", str(root), "--json",
                   "--no-coverage"])
    report = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert report["entries"][0]["measures"][0]["absent_checks"]["csharp"]["status"] == "contradicted"


def test_absence_cellule_localisee_herite_du_motif_reference():
    spec = {"absent": "raison", "cell": 0}
    result = _absence_case(spec)
    assert result["status"] == "DIVERGENCE"
    assert result["absent_checks"]["csharp"]["status"] == "contradicted"
    result = _absence_case(spec, "autre forme")
    assert result["absent_checks"]["csharp"]["status"] == "confirmed"
    assert "motif de reference" in result["absent_checks"]["csharp"]["reason"]


def test_cote_sans_carnet_ni_localisation_reste_non_mesure():
    measure = {"reference": "python", "sides": {
        "python": {"cell": 0, "pattern": "42"},
        "csharp": {"absent": "pas de jumeau"}}}
    result = crc.check_measure({"python": "py.ipynb"}, measure, {"python": {0: "42"}})
    assert result["absent_checks"]["csharp"]["status"] == "unmeasured"
    assert "aucun carnet declare" in result["absent_checks"]["csharp"]["reason"]


def test_registre_shapley_absence_localisee_est_mesuree():
    rc, report = crc.run(REGISTRY, ROOT, "gametheory-22-jeux-stochastiques-shapley")
    assert rc == 0
    measure = next(m for m in report["entries"][0]["measures"]
                   if m["id"] == "v0_formule_analytique")
    assert measure["absent_checks"]["csharp"]["status"] == "confirmed"
    assert "motif de reference" in measure["absent_checks"]["csharp"]["reason"]


def test_sans_cellule_recherche_lexicale_sans_inventer_alignement():
    result = _absence_case({"absent": "raison"}, "texte different")
    assert result["absent_checks"]["csharp"]["status"] == "pattern_not_found"
    assert "autre forme possible" in result["absent_checks"]["csharp"]["reason"]
    result = _absence_case({"absent": "raison"}, "result=42")
    assert result["status"] == "OK"  # occurrence peut concerner une autre cellule
    assert result["absent_checks"]["csharp"]["status"] == "unmeasured"
    assert "non localisee" in result["absent_checks"]["csharp"]["reason"]
    result = _absence_case({"absent": "raison"}, "")
    assert result["absent_checks"]["csharp"]["status"] == "unmeasured"


def test_capture_optionnelle_non_renseignee_est_invalide():
    spec = {"absent": "raison", "cell": 0, "pattern": r"(result=42)?"}
    result = _absence_case(spec, "autre forme")
    assert result["status"] == "DIVERGENCE"
    assert result["absent_checks"]["csharp"]["status"] == "invalid"
    assert "groupe de capture non renseigne" in result["failures"][0]


@pytest.mark.parametrize("reference,absence", [
    ({"cell": 0, "pattern": "["}, {"absent": "raison"}),
    ({"cell": 0, "pattern": "["}, {"absent": "raison", "cell": 0}),
    ({"cell": 0, "pattern": "42", "transform": "inconnue"}, {"absent": "raison"}),
    ({"cell": 0, "pattern": "42"}, {"absent": "raison", "cell": 0, "pattern": "["}),
    ({"cell": 0, "pattern": "42"}, {"absent": "raison", "cell": 0,
                                     "pattern": "42", "transform": "inconnue"}),
])
def test_cli_refuse_configuration_invalide(tmp_path, capsys, reference, absence):
    root = tmp_path / "repo"
    for path in ("py.ipynb", "cs.ipynb", "rs.ipynb"):
        _mini_notebook(root / path, "result=42")
    registry = _write_registry(tmp_path / "registry", [{
        "name": "mesure", "python": "py.ipynb", "csharp": "cs.ipynb",
        "rust": "rs.ipynb", "measures": [{"id": "r", "reference": "python",
            "sides": {"python": reference, "csharp": absence}}]}])
    # Ces temoins portent sur la SEMANTIQUE des mesures, dans un depot jetable
    # qui n'est pas un checkout : la couverture du registre n'y a rien a
    # mesurer, elle est donc explicitement hors jeu -- jamais un vert par
    # defaut.
    rc = crc.main(["--registry", str(registry), "--repo-root", str(root), "--json",
                   "--no-coverage"])
    report = json.loads(capsys.readouterr().out)
    assert rc == 1
    assert report["entries"][0]["measures"][0]["failures"]


def test_text_spaces_neutralise_la_mise_en_page_d_une_table(tmp_path):
    """Transformation `text_spaces` : une table en colonnes alignees (Python) et
    la meme suite de nombres en une ligne (table HTML Rust) sont conformes ;
    un nombre different reste detecte. Sous `text` brut, les deux textes
    different par leurs espaces : c'est bien la transformation qui rapproche."""
    root = tmp_path / "repo"
    _mini_notebook(root / "python.ipynb",
                   "jeu               quota 4  quota 5\npoids President        3        3\n")
    _mini_notebook(root / "rust_compact.ipynb",
                   "jeu quota 4 quota 5 poids President 3 3\n")
    _mini_notebook(root / "altere.ipynb",
                   "jeu quota 4 quota 5 poids President 3 4\n")
    pattern = "\\A\\s*(.*?)\\s*\\Z"

    def _entry(rust_notebook: str, transform: str) -> list[dict]:
        return [{
            "name": "table mise en page", "python": "python.ipynb",
            "rust": rust_notebook,
            "measures": [{
                "id": "table", "reference": "python", "tolerance": 0,
                "sides": {
                    "python": {"cell": 0, "pattern": pattern, "transform": transform},
                    "rust": {"cell": 0, "pattern": pattern, "transform": transform},
                }}]}]

    registry = _write_registry(tmp_path / "r_spaces", _entry("rust_compact.ipynb", "text_spaces"))
    rc, report = crc.run(registry, root)
    assert rc == 0, report["entries"][0]["findings"]
    assert report["entries"][0]["measures"][0]["status"] == "OK"

    registry = _write_registry(tmp_path / "r_raw", _entry("rust_compact.ipynb", "text"))
    rc, report = crc.run(registry, root)
    assert rc == 1, "sous `text` brut, les espaces de colonne comptent"
    assert report["entries"][0]["measures"][0]["status"] == "DIVERGENCE"

    registry = _write_registry(tmp_path / "r_alt", _entry("altere.ipynb", "text_spaces"))
    rc, report = crc.run(registry, root)
    assert rc == 1, "`text_spaces` ne doit pas masquer un nombre different"


def _notebook_with_outputs(path: Path, outputs: list[dict]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {
        "cells": [{
            "cell_type": "code", "execution_count": 1, "metadata": {},
            "outputs": outputs, "source": ["print(1)"],
        }],
        "metadata": {"kernelspec": {"name": "rust"}},
        "nbformat": 4, "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")
    return path


_TABLE_HTML = (
    '<table>\n<thead>\n<tr><th>module</th>'
    '<th style="text-align:right">theoremes</th></tr>\n</thead>\n<tbody>\n'
    '<tr><td>Counting</td><td style="text-align:right">{n}</td></tr>\n'
    '</tbody>\n</table>'
)
_TOOK_HTML = '<span style="color: rgba(0,0,0,0.4);">Took 4809ms</span>'


def test_une_table_html_est_lue_par_son_texte_visible(tmp_path):
    """Une sortie `text/html` sans `text/plain` qui porte une `<table>` (carnet
    Rust : `myia_nb::table::affiche_table`) est lue par son texte visible : la
    mesure retrouve les nombres de la table. Le decorateur `<span>Took Nms</span>`
    d'evcxr, lui, n'entre pas dans le texte de la cellule."""
    root = tmp_path / "repo"
    _mini_notebook(root / "python.ipynb", "module  theoremes\nCounting         4\n")
    rust_outputs = [
        {"output_type": "stream", "name": "stdout", "text": ["Totaux : 4\n"]},
        {"output_type": "execute_result", "execution_count": 1, "metadata": {},
         "data": {"text/html": [_TABLE_HTML.format(n=4)]}},
        {"output_type": "execute_result", "execution_count": 1, "metadata": {},
         "data": {"text/html": [_TOOK_HTML]}},
    ]
    _notebook_with_outputs(root / "rust.ipynb", rust_outputs)
    alt_outputs = [
        {"output_type": "stream", "name": "stdout", "text": ["Totaux : 5\n"]},
        {"output_type": "execute_result", "execution_count": 1, "metadata": {},
         "data": {"text/html": [_TABLE_HTML.format(n=5)]}},
    ]
    _notebook_with_outputs(root / "altere.ipynb", alt_outputs)

    text = crc.read_notebook_outputs(root / "rust.ipynb")[0]
    assert "Counting 4" in text and "Took" not in text

    def _entry(rust_notebook: str) -> list[dict]:
        return [{
            "name": "table html", "python": "python.ipynb", "rust": rust_notebook,
            "measures": [{
                "id": "table", "reference": "python", "tolerance": 0,
                "sides": {
                    "python": {"cell": 0, "pattern": "\\A\\s*(.*?)\\s*\\Z",
                               "transform": "text_spaces"},
                    "rust": {"cell": 0, "pattern": "(?s)(module theoremes.*)\\Z",
                             "transform": "text_spaces"},
                }}]}]

    registry = _write_registry(tmp_path / "r_html", _entry("rust.ipynb"))
    rc, report = crc.run(registry, root)
    assert rc == 0, report["entries"][0]["findings"]
    assert report["entries"][0]["measures"][0]["values"]["rust"] == "module theoremes Counting 4"

    registry = _write_registry(tmp_path / "r_html_alt", _entry("altere.ipynb"))
    rc, report = crc.run(registry, root)
    assert rc == 1, "un nombre de la table HTML qui change doit diverger"
