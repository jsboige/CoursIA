"""Tests unitaires de l'organe manifeste des dependances (#27544).

On teste les fonctions pures (bornes, compatibilite, normalisation) et un
scenario de bout en bout sur un depot git temporaire : deux series, un
conflit de versions, un carnet GPU et une contrainte ``requires-python``.
"""

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from dependances import dependency_manifest as dm
import check_docs_links  # noqa: E402


def test_norm_name_unifies_separators():
    assert dm._norm_name("Z3_Solver") == "z3-solver"
    assert dm._norm_name("Jupyter.Kernel") == "jupyter-kernel"


def test_specifier_bounds_extracts_operators():
    bounds = dm._specifier_bounds(">=1.24,<2.5")
    assert bounds["lower"] == "1.24"
    assert bounds["upper"] == "2.5"
    assert bounds["exact"] == ""


def test_specifier_bounds_exact_pin():
    bounds = dm._specifier_bounds("==2.24.0")
    assert bounds["exact"] == "2.24.0"


def test_norm_ver_collapses_equivalent_spellings():
    assert dm._norm_ver("1.0") == dm._norm_ver("1.0.0")
    assert dm._norm_ver("0.29") == dm._norm_ver("0.29.0")
    assert dm._norm_ver("2.0") != dm._norm_ver("2.1")


def test_specifiers_compatible_detects_empty_intersection():
    bornes = dm._specifier_bounds(">=2.0,<2.12")
    pin = dm._specifier_bounds("==2.14.0")
    assert not dm._specifiers_compatible(bornes, pin)


def test_specifier_bounds_keeps_the_exclusivity_of_the_bounds():
    """`>2.0` exclut 2.0 ; `<3.0` aussi. L'exclusivite se perdait (#27544)."""
    bornes = dm._specifier_bounds(">2.0,<3.0")
    assert bornes["lower"] == "2.0"
    assert bornes["lower_inclusive"] is False
    assert bornes["upper"] == "3.0"
    assert bornes["upper_inclusive"] is False
    inclusives = dm._specifier_bounds(">=2.0,<=3.0")
    assert inclusives["lower_inclusive"] is True
    assert inclusives["upper_inclusive"] is True


def test_specifiers_compatible_detects_an_empty_interval_from_exclusive_bounds():
    """`>=2.0` contre `<2.0` : aucune version ne satisfait les deux.

    Les bornes egales sans exclusivite formaient un point ; des que l'une
    des deux est exclusive, l'intervalle est VIDE (#27544).
    """
    assert not dm._specifiers_compatible(
        dm._specifier_bounds(">=2.0"), dm._specifier_bounds("<2.0")
    )
    assert not dm._specifiers_compatible(
        dm._specifier_bounds(">2.0"), dm._specifier_bounds("<=2.0")
    )
    # les memes bornes, inclusives des deux cotes : un point, pas un vide
    assert dm._specifiers_compatible(
        dm._specifier_bounds(">=2.0"), dm._specifier_bounds("<=2.0")
    )


def test_specifiers_compatible_accepts_overlapping_ranges():
    lower = dm._specifier_bounds(">=1.11,<1.19")
    pin = dm._specifier_bounds("==1.14.1")
    assert dm._specifiers_compatible(lower, pin)


def test_the_published_intersection_keeps_the_exclusivity_of_its_bounds():
    """La chaine publiee garde l'exclusivite des bornes de l'intersection.

    `>2.0` contre `>=1.0` publie `>2.0` : 2.0 reste exclu. `<=3.0` contre
    `<4.0` publie `<=3.0` : 3.0 reste permis. La comparaison des bornes
    gardait deja l'exclusivite ; la publication l'ecrivait en dur `>=` et
    `<`, ce qui rouvrait la borne a l'etape d'emission (#27544).
    """
    exclusives = {
        "a": dm._specifier_bounds(">2.0"),
        "b": dm._specifier_bounds(">=1.0"),
    }
    resolution = dm._propose_resolution(
        "pkg", "specifier_divergent", exclusives, ["a", "b"]
    )
    assert resolution["version"] == ">2.0"

    permises = {
        "a": dm._specifier_bounds("<=3.0"),
        "b": dm._specifier_bounds("<4.0"),
    }
    resolution = dm._propose_resolution(
        "pkg", "specifier_divergent", permises, ["a", "b"]
    )
    assert resolution["version"] == "<=3.0"


def test_the_published_intersection_of_inclusive_bounds_is_unchanged():
    """Des bornes inclusives publient la meme chaine qu'avant l'exclusivite."""
    inclusives = {
        "a": dm._specifier_bounds(">=1.21,<2.0"),
        "b": dm._specifier_bounds(">=1.24,<2.5"),
    }
    resolution = dm._propose_resolution(
        "pkg", "specifier_divergent", inclusives, ["a", "b"]
    )
    assert resolution["version"] == ">=1.24,<2.0"
    # a version egale, la borne exclusive l'emporte
    partagees = {
        "a": dm._specifier_bounds(">=2.0"),
        "b": dm._specifier_bounds(">2.0"),
    }
    resolution = dm._propose_resolution(
        "pkg", "specifier_divergent", partagees, ["a", "b"]
    )
    assert resolution["version"] == ">2.0"


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _notebook(kernel: str, language: str, source: str) -> str:
    return json.dumps(
        {
            "cells": [
                {
                    "cell_type": "code",
                    "execution_count": 1,
                    "outputs": [],
                    "source": source,
                }
            ],
            "metadata": {"kernelspec": {"name": kernel, "language": language}},
        }
    )


@pytest.fixture()
def fake_repo(tmp_path: Path) -> Path:
    """Un depot git minimal : deux series, un conflit, un carnet GPU."""
    repo = tmp_path / "repo"
    repo.mkdir()
    (repo / "scripts/notebook_tools").mkdir(parents=True)
    _write(
        repo / dm.POLICY_RELPATH,
        (Path(dm.__file__).resolve().parent.parent / "dependency_manifest_policy.json")
        .read_text(encoding="utf-8"),
    )
    _write(repo / "MyIA.AI.Notebooks/Search/requirements.txt", "numpy>=1.24\n")
    _write(
        repo / "MyIA.AI.Notebooks/Probas/requirements.txt",
        "numpy>=1.21,<2.0\nscikit-learn==1.5.2\ntorch==2.14.0\n",
    )
    _write(
        repo / "MyIA.AI.Notebooks/Search/A-01.ipynb",
        _notebook("python3", "python", "import numpy\n"),
    )
    _write(
        repo / "MyIA.AI.Notebooks/Probas/A-02.ipynb",
        _notebook("python3", "python", "import numpy\nimport torch\n"),
    )
    _write(
        repo / "MyIA.AI.Notebooks/Probas/A-03.ipynb",
        _notebook("python3", "python", "x = torch.zeros(3).cuda()\n"),
    )
    _write(
        repo / "MyIA.AI.Notebooks/IIT/ICT-Series/pyproject.toml",
        "[project]\nname = \"ict\"\nrequires-python = \">=3.9,<3.10\"\n",
    )
    _write(
        repo / "MyIA.AI.Notebooks/IIT/ICT-Series/A-04.ipynb",
        _notebook("python3", "python", "import torch\nprint('ict')\n"),
    )
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
    subprocess.run(["git", "add", "-A"], cwd=repo, check=True)
    subprocess.run(
        ["git", "-c", "user.email=t@t", "-c", "user.name=t", "commit", "-qm", "init"],
        cwd=repo,
        check=True,
    )
    return repo


def test_end_to_end_conflicts_and_verdicts(fake_repo: Path):
    manifest = dm.build_manifest(fake_repo)

    packages = {conflict["package"] for conflict in manifest["conflicts"]}
    assert "numpy" in packages, "le conflit numpy doit etre nomme"
    numpy_conflict = next(
        conflict for conflict in manifest["conflicts"] if conflict["package"] == "numpy"
    )
    assert numpy_conflict["class"] == "specifier_divergent"
    assert numpy_conflict["resolution"]["version"]

    groups = {group["group"]: group for group in manifest["groups"]}
    probas = groups["MyIA.AI.Notebooks/Probas"]
    assert probas["verdict"] == "exclu"
    assert any(motif["policy"] == "gpu" for motif in probas["motifs"])
    assert any(motif["policy"] == "heavy_distributions" for motif in probas["motifs"])

    ict = groups["MyIA.AI.Notebooks/IIT/ICT-Series"]
    assert ict["requires_python"] == ">=3.9,<3.10"
    assert any("conflit de versions d'interpreteur" in m["text"] for m in ict["motifs"])

    consolidated = {
        record["package"]: record for record in manifest["consolidated_manifest"]
    }
    assert "numpy" in consolidated
    assert consolidated["numpy"]["conflict"] is True


def test_end_to_end_reports_declaration_gap(fake_repo: Path):
    manifest = dm.build_manifest(fake_repo)
    groups = {group["group"]: group for group in manifest["groups"]}
    # torch est importe par un carnet d'IIT mais declare par aucun fichier de
    # dependances de la serie : lacune mesuree.
    assert "torch" in groups["MyIA.AI.Notebooks/IIT/ICT-Series"]["gaps"]


def test_render_markdown_mentions_origine_des_motifs(fake_repo: Path):
    manifest = dm.build_manifest(fake_repo)
    markdown = dm.render_markdown(manifest)
    assert "Origine des motifs" in markdown
    assert "mesure" in markdown and "declaration" in markdown


def test_render_markdown_porte_l_en_tete_de_page_generee(
    fake_repo: Path, tmp_path: Path
):
    """La page du manifeste se declare generee des sa premiere ligne (#32231).

    Sans cet en-tete, `check_cited_paths` demande a une PR de renommage de
    reparer le manifeste, que seul le cron du catalogue regenere (#34971).
    """
    page = tmp_path / "manifeste-dependances.md"
    page.write_text(
        dm.render_markdown(dm.build_manifest(fake_repo)), encoding="utf-8")
    assert check_docs_links._is_generated_source(page)


@pytest.mark.parametrize(
    ("name", "seen"),
    [
        # convention de serie : le comportement d'origine est conserve
        ("requirements.txt", True),
        ("requirements-learning.lock.txt", True),
        ("environment.yml", True),
        ("environment-cpu.yaml", True),
        # convention de carnet `<Carnet>-requirements.txt` (#28878)
        ("KNOTS-02-Invariants-Python-requirements.txt", True),
        ("KNOTS-02-Invariants-Python-requirements-legacy.txt", True),
        ("KNOTS-04-Geometrie-Hyperbolique-Python-environment.yml", True),
        # rien d'autre n'est un fichier de dependances
        ("KNOTS-02-Invariants-Python.ipynb", False),
        ("KNOTS-02-Invariants-Python.py", False),
        ("requirements.md", False),
        ("requirements.txt.bak", False),
    ],
)
def test_is_dependency_file_reads_both_naming_conventions(name: str, seen: bool):
    path = f"MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/{name}"
    assert dm.is_dependency_file(path) is seen


def test_end_to_end_reads_notebook_prefixed_requirements(fake_repo: Path):
    """Un fichier `<Carnet>-requirements.txt` entre dans la table (#28878)."""
    prefixed = "MyIA.AI.Notebooks/Search/A-01-requirements.txt"
    _write(fake_repo / prefixed, "snappy>=3.2\n")
    subprocess.run(["git", "add", "-A"], cwd=fake_repo, check=True)
    subprocess.run(
        ["git", "-c", "user.email=t@t", "-c", "user.name=t", "commit", "-qm", "carnet"],
        cwd=fake_repo,
        check=True,
    )

    manifest = dm.build_manifest(fake_repo)

    search = {group["group"]: group for group in manifest["groups"]}[
        "MyIA.AI.Notebooks/Search"
    ]
    assert prefixed in search["dependency_files"]
    assert "snappy" in search["packages"]
    consolidated = {record["package"] for record in manifest["consolidated_manifest"]}
    assert "snappy" in consolidated


def _commit(repo: Path, message: str) -> None:
    subprocess.run(["git", "add", "-A"], cwd=repo, check=True)
    subprocess.run(
        ["git", "-c", "user.email=t@t", "-c", "user.name=t", "commit", "-qm", message],
        cwd=repo,
        check=True,
    )


def test_an_empty_intersection_publishes_no_bound(fake_repo: Path):
    """Sans arbitrage declare, l'intersection vide ne publie AUCUNE borne.

    L'organe publiait `>=2.0,<2.0` : une borne insatisfiable, que le
    resolveur du verrou ne peut pas satisfaire (#27544).
    """
    _write(
        fake_repo / "MyIA.AI.Notebooks/Search/pandas-a-requirements.txt",
        "pandas>=1.0,<2.0\n",
    )
    _write(
        fake_repo / "MyIA.AI.Notebooks/Probas/pandas-b-requirements.txt",
        "pandas>=2.0\n",
    )
    _commit(fake_repo, "pandas")

    manifest = dm.build_manifest(fake_repo)
    conflict = next(
        conflict for conflict in manifest["conflicts"] if conflict["package"] == "pandas"
    )
    assert conflict["class"] == "incompatible"
    resolution = conflict["resolution"]
    assert resolution["version"] == ""
    assert "<2.0" not in resolution["version"]
    assert resolution.get("origin") != "declaration"


_ARBITRAGE_NUMPY = {
    "spec": ">=1.24,<2.0",
    "motif": "l'image d'apprentissage reste sur numpy 1.x",
    "source": "test : arbitrage apporte par le faux depot",
}


def _declare_arbitration(repo: Path, package: str, entry: dict) -> None:
    """Ecrire un arbitrage declare dans la politique du faux depot.

    La politique versionnee ne porte plus aucun arbitrage actif depuis la
    resolution a la source de #29054 : un test de la voie « arbitrage
    declare » apporte donc le sien, au lieu de dependre d'une entree de
    production.
    """
    policy_path = repo / dm.POLICY_RELPATH
    policy = json.loads(policy_path.read_text(encoding="utf-8"))
    policy["conflict_resolutions"]["entries"][package] = entry
    _write(policy_path, json.dumps(policy, indent=2, ensure_ascii=False) + "\n")
    _commit(repo, f"arbitrage {package}")


def test_declared_arbitration_resolves_an_empty_intersection(fake_repo: Path):
    """Une intersection vide se tranche par un arbitrage DECLARE et source.

    L'arbitrage declare `numpy>=1.24,<2.0` est l'intervalle le plus strict
    qui satisfait les series du corpus SAUF celles qui demandent
    `numpy>=2.0` : le cas de l'issue #29054 avant sa resolution a la source.
    """
    _declare_arbitration(fake_repo, "numpy", _ARBITRAGE_NUMPY)
    _write(
        fake_repo / "MyIA.AI.Notebooks/Search/numpy2-requirements.txt",
        "numpy>=2.0\n",
    )
    _commit(fake_repo, "numpy 2")

    manifest = dm.build_manifest(fake_repo)
    conflict = next(
        conflict for conflict in manifest["conflicts"] if conflict["package"] == "numpy"
    )
    assert conflict["class"] == "incompatible"
    resolution = conflict["resolution"]
    assert resolution["origin"] == "declaration"
    assert resolution["version"] == ">=1.24,<2.0"
    assert resolution["note"] == _ARBITRAGE_NUMPY["motif"]
    assert resolution["source"] == _ARBITRAGE_NUMPY["source"]


def test_declared_arbitration_never_overrides_a_computable_resolution(fake_repo: Path):
    """L'arbitrage declare ne vaut que pour un conflit que l'organe ne sait
    pas resoudre : il n'ecrase jamais une resolution calculable.

    L'arbitrage declare offre `>=1.26,<2.0` ; l'intersection calculee de
    `>=1.24` et `>=1.21,<2.0` est `>=1.24,<2.0`. C'est la seconde qui est
    publiee.
    """
    _declare_arbitration(
        fake_repo, "numpy", {**_ARBITRAGE_NUMPY, "spec": ">=1.26,<2.0"}
    )
    manifest = dm.build_manifest(fake_repo)
    conflict = next(
        conflict for conflict in manifest["conflicts"] if conflict["package"] == "numpy"
    )
    assert conflict["class"] == "specifier_divergent"
    assert conflict["resolution"]["version"] == ">=1.24,<2.0"
    assert conflict["resolution"].get("origin") != "declaration"
