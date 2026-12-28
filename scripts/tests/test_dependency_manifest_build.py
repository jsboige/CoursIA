#!/usr/bin/env python3
"""Tests de la couche de DECISION de la construction du manifeste (#26364, T7).

`scripts/notebook_tools/dependances/dependency_manifest_build.py` porte ce qui se DECIDE
dans la construction du manifeste des dependances : le classement des
fichiers de dependances, le regroupement par repertoire, les faits d un
carnet, le verdict d un groupe et ses motifs, les conflits de versions et
leur resolution, le manifeste consolide et les compteurs.

Ce module ne parle a PERSONNE -- ni reseau, ni disque, ni horloge, ni
journal -- et ses tests le montrent sur son ARBRE SYNTAXTIQUE.

Ce que ces tests prouvent :
  * le module est PUR sur son arbre syntaxique (imports, appels, attributs) ;
  * le module n'importe jamais l'organe ;
  * l'organe APPELLE le module -- il ne se decide plus sur place ;
  * le classement des fichiers de dependances lit les DEUX conventions ;
  * les bornes PEP 440 gardent l'exclusivite, et un intervalle vide est un
    conflit ;
  * un groupe GPU est exclu, un groupe sans carnet ne l'est pas ;
  * les conflits et le manifeste consolide sont decides dans le module.

Run: python -m pytest scripts/tests/test_dependency_manifest_build.py
"""
from __future__ import annotations

import ast
import json
import os
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

from dependances import dependency_manifest_build as dmb  # noqa: E402
from dependances import dependency_manifest_lecture as lecture  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "dependances" / "dependency_manifest_build.py"
ORGAN_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "dependances" / "dependency_manifest_construction.py"
POLICY_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "dependency_manifest_policy.json"

#: Modules que le module de decision est autorise a importer. La liste est
#: une AUTORISATION, pas une interdiction : un module qui parle au monde
#: n'y figure pas.
MODULES_AUTORISES = {
    "__future__",
    "re",
    "collections",
    "pathlib",
    "typing",
    "dependency_manifest_lecture",
    "dependency_manifest_rendu",
    # #32982 fournee 1 : les deux modules ci-dessus vivent desormais dans le
    # paquet `dependances/` ; `from dependances import ...` les nomme.
    "dependances",
}

#: Ce que le module de decision ne doit JAMAIS appeler : les lectures du
#: monde, celles du disque, de git et de l'horloge.
APPELS_INTERDITS = {
    "open",
    "print",
    "run",
    "sleep",
    "system",
    "popen",
    "check_output",
    "urlopen",
    "read_text",
    "write_text",
    "read_bytes",
    "write_bytes",
    "iterdir",
    "glob",
    "rglob",
    "walk",
    "exists",
    "is_file",
    "is_dir",
    "stat",
    "mkdir",
    "unlink",
    "rename",
    "now",
    "utcnow",
    "today",
}

#: Les fonctions de lecture du module `lecture` : le module de decision ne
#: les appelle pas, il recoit les mesures de l'organe.
LECTURES_INTERDITES = {
    "_git",
    "git_ls_files",
    "git_sha",
    "load_policy",
    "read_requirements",
    "_notebook_payload",
    "_companion_sources",
    "_python_constraints",
    "load_lib_manifest",
    "run_census",
}


def _arbre() -> ast.AST:
    """L'ARBRE SYNTAXTIQUE du module de decision."""
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


# --- 1. la purete du module, sur son arbre syntaxique ------------------------


def test_le_module_de_decision_n_importe_que_des_modules_purs():
    """Un module de decision n'importe que ce qui ne parle a personne.

    La liste est une AUTORISATION : ajouter un module qui lit le disque, le
    reseau ou l'horloge est refuse par le test, meme si le nom ne dit rien
    de mal.
    """
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] in MODULES_AUTORISES, (
                    f"le module de decision n'importe pas {alias.name}")
                if alias.name.split(".")[0] == "pathlib":
                    # `PurePosixPath` est LEXICAL : il n'a aucune methode
                    # qui touche le disque. `Path` en a.
                    assert alias.name == "pathlib.PurePosixPath", (
                        f"le module de decision n'importe que PurePosixPath, pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "") in MODULES_AUTORISES, (
                f"le module de decision n'importe pas {noeud.module}")
            if noeud.module == "pathlib":
                # Seuls les chemins LEXICAUX passent : ni `Path`, ni un chemin
                # concret, qui touchent le disque.
                for alias in noeud.names:
                    assert alias.name in ("PurePath", "PurePosixPath"), (
                        "le module de decision n'importe de pathlib que des "
                        f"chemins purs, pas {alias.name}")


def test_le_module_de_decision_n_appelle_rien_qui_lit_le_monde():
    """Aucun appel d'ouverture, de lecture, d'horloge ou de journal.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
    docstring du module parle de disque et d'horloge pour dire ce que le
    module ne fait PAS, et un tri par motif la confondrait avec un appel
    reel.
    """
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in APPELS_INTERDITS, (
                f"le module de decision n'appelle pas {nom}()")


def test_le_module_de_decision_n_appelle_aucune_lecture_du_module_lecture():
    """Le module ne LIT rien : il recoit les mesures de l'organe.

    Les fonctions de lecture de `dependency_manifest_lecture` (la politique,
    git, les carnets, les fichiers de dependances, les `pyproject.toml`)
    restent du ressort de l'organe.
    """
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Attribute):
            if isinstance(noeud.value, ast.Name) and noeud.value.id in {
                "lecture",
                "rendu",
            }:
                assert noeud.attr not in LECTURES_INTERDITES, (
                    f"le module de decision n'appelle pas {noeud.value.id}.{noeud.attr}")


def test_le_module_de_decision_n_importe_jamais_l_organe():
    """La fleche va dans un seul sens : l'organe appelle le module.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE : la docstring du module
    NOMME l'organe pour dire ce que le module ne fait pas, et un tri par
    texte la confondrait avec un import reel.
    """
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "dependency_manifest_construction" not in alias.name, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            assert "dependency_manifest_construction" != (noeud.module or ""), (
                "le module de decision n'importe pas l'organe")


def test_le_module_de_decision_ne_tient_aucun_etat_global_mutable():
    """Un etat global mutable rendrait le module dependent de l'ordre de ses

    appels : deux passes successives ne rendraient pas la meme chose.
    """
    mutables = [
        nom for nom, valeur in vars(dmb).items()
        if not nom.startswith("__") and isinstance(valeur, (dict, list, set))
    ]
    assert mutables == [], f"le module tient un etat global mutable : {mutables}"


# --- 2. l'organe appelle le module -----------------------------------------


def test_l_organe_appelle_le_module_de_decision():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe redeclare en dur une decision qui vit dans
    le module -- il rapporterait alors un resultat different de celui que le
    module produit.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import dependency_manifest_build as manifest_build" in source
    assert "manifest_build.build_manifest(" in source


def test_l_organe_ne_decide_plus_lui_meme():
    """Les decisions extraites ne sont PLUS dans l'organe : sans cela la

    copie pourrait diverger de l'original, et le cliquet de taille
    (`scripts/ci/script_size_ceilings.d/`) ne bornerait plus rien.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for nom in (
        "_specifier_bounds",
        "_bounds_key",
        "_tighter_lower",
        "_tighter_upper",
        "_strictest_lower",
        "_strictest_upper",
        "_specifiers_compatible",
        "_propose_resolution",
        "_record_endpoints",
        "_record_service_calls",
        "is_dependency_file",
    ):
        assert f"def {nom}" not in source, f"l'organe definit encore {nom}"


def test_la_facade_garde_son_chemin_d_appel():
    """La facade n'a pas change : elle relit les memes noms chez l'organe."""
    facade = (REPO_ROOT / "scripts" / "notebook_tools" / "dependances" / "dependency_manifest.py")
    source = facade.read_text(encoding="utf-8")
    for nom in (
        "build_manifest",
        "is_dependency_file",
        "_specifier_bounds",
        "_specifiers_compatible",
        "_propose_resolution",
        "_record_endpoints",
        "_record_service_calls",
    ):
        assert f"    {nom}," in source, f"la facade n'expose plus {nom}"


# --- 3. le classement des fichiers de dependances ---------------------------


@pytest.mark.parametrize(
    ("nom", "attendu"),
    [
        # convention de serie
        ("requirements.txt", True),
        ("requirements-learning.lock.txt", True),
        ("environment.yml", True),
        ("environment-cpu.yaml", True),
        # convention de carnet (`<Carnet>-requirements.txt`, #28878)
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
def test_le_classement_lit_les_deux_conventions(nom: str, attendu: bool):
    """Le classement est une DECISION : elle vit dans le module, et elle lit

    les deux conventions de nom du depot. Lire l'une sans l'autre laisse
    une serie entiere hors du manifeste (#28878).
    """
    chemin = f"MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/{nom}"
    assert dmb.is_dependency_file(chemin) is attendu


def test_un_chemin_a_contre_barres_est_classe_comme_l_organe_d_avant():
    """Le classement de l organe d avant l extraction lisait ``Path(path).name``,
    qui suit le SEPARATEUR de la plateforme (#26364, T7).

    Sur Windows, un chemin a contre-barres nomme bien son fichier, et les
    fichiers de serie y passent. L extraction avait fige le lecteur en
    ``PurePosixPath`` : ``requirements.txt`` et ``environment.yml`` donnaient
    par un chemin Windows sortaient du manifeste.
    """
    cas = [
        # (chemin, attendu sur Windows, attendu ailleurs)
        ("SciencesCalcul\\Mathematiques\\Noeuds\\requirements.txt", True, False),
        ("C:\\depot\\environment.yml", True, False),
        ("C:\\depot\\environment-cpu.yaml", True, False),
        ("SciencesCalcul\\Mathematiques\\Noeuds\\KNOTS-02-Invariants-Python-requirements.txt",
         True, True),
        ("SciencesCalcul\\Mathematiques\\Noeuds\\KNOTS-02-Invariants-Python.ipynb", False, False),
        ("SciencesCalcul\\Mathematiques\\Noeuds\\requirements.md", False, False),
    ]
    for chemin, sur_windows, ailleurs in cas:
        attendu = sur_windows if os.name == "nt" else ailleurs
        assert dmb.is_dependency_file(chemin) is attendu, chemin


# --- 4. les bornes PEP 440 ----------------------------------------------------


def test_les_bornes_gardent_l_exclusivite():
    """`>2.0` exclut 2.0 ; `<3.0` aussi. L'exclusivite se perdait (#27544)."""
    bornes = dmb._specifier_bounds(">2.0,<3.0")
    assert bornes["lower"] == "2.0"
    assert bornes["lower_inclusive"] is False
    assert bornes["upper"] == "3.0"
    assert bornes["upper_inclusive"] is False


def test_un_intervalle_vide_est_un_conflit():
    """`>=2.0` contre `<2.0` ne laisse aucune version : c'est un conflit,

    pas un intervalle reduit a un point.
    """
    assert not dmb._specifiers_compatible(
        dmb._specifier_bounds(">=2.0"), dmb._specifier_bounds("<2.0")
    )
    assert dmb._specifiers_compatible(
        dmb._specifier_bounds(">=2.0"), dmb._specifier_bounds("<=2.0")
    )


def test_la_resolution_publie_l_operateur_de_chaque_borne():
    """La chaine publiee garde l'operateur de ses bornes : `>2.0` reste

    exclusif, meme quand les bornes sont inclusives.
    """
    exclusives = {
        "a": dmb._specifier_bounds(">2.0"),
        "b": dmb._specifier_bounds(">=1.0"),
    }
    resolution = dmb._propose_resolution(
        "pkg", "specifier_divergent", exclusives, ["a", "b"]
    )
    assert resolution["version"] == ">2.0"


def test_la_resolution_superieure_seule_ne_porte_pas_de_virgule_de_tete():
    """Une borne superieure seule ne doit pas produire de virgule de tete :

    `<1.46`, pas `,<1.46` (regression #31940 : opentelemetry-api).
    """
    uppers = {"a": dmb._specifier_bounds("<1.46")}
    resolution = dmb._propose_resolution("pkg", "specifier_divergent", uppers, ["a"])
    assert resolution["version"] == "<1.46"


def test_la_resolution_mixee_garde_la_virgule_de_separation():
    """Bornes inf. ET sup. : la virgule reste le separateur entre les deux."""
    mixed = {
        "a": dmb._specifier_bounds(">=1.0"),
        "b": dmb._specifier_bounds("<2.0"),
    }
    resolution = dmb._propose_resolution("pkg", "specifier_divergent", mixed, ["a", "b"])
    assert resolution["version"] == ">=1.0,<2.0"


# --- 5. le module decide, sans disque ni git ---------------------------------


def _policy() -> dict:
    """La politique versionnee du depot."""
    return json.loads(POLICY_PATH.read_text(encoding="utf-8"))


def _payload(source: str, kernel: str = "python3", language: str = "python") -> dict:
    """Un carnet minimal."""
    return {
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


def _manifeste(
    tracked: list[str],
    payloads: dict | None = None,
    exigences: dict | None = None,
    contraintes: dict | None = None,
    compagnons: dict | None = None,
) -> dict:
    """Fait tourner le module de decision SEUL : aucun disque, aucun git."""
    payloads = payloads or {}
    exigences = exigences or {}
    contraintes = contraintes or {}
    compagnons = compagnons or {}

    def read_notebook(relative: str):
        return payloads.get(relative)

    def read_companions(names: set[str]):
        return [(nom, compagnons[nom]) for nom in sorted(names) if nom in compagnons]

    def read_requirements(relative: str, group: str):
        # Comme la lecture reelle : les dependances resolues portent le
        # GROUPE demande, pas celui du fichier lu (heritage des ancetres).
        return [
            lecture.Requirement(
                name=nom,
                spec=spec,
                source_file=relative,
                group=group,
                raw=f"{nom}{spec}",
            )
            for nom, spec in exigences.get(relative, [])
        ]

    def read_constraints(relative: str):
        return contraintes.get(relative, [])

    return dmb.build_manifest(
        policy=_policy(),
        tracked=tracked,
        read_notebook=read_notebook,
        read_companions=read_companions,
        read_requirements=read_requirements,
        read_constraints=read_constraints,
        generated_from=lambda: "0" * 40,
        read_census=lambda: ({}, ""),
    )


def _groupes(manifeste: dict) -> dict:
    """Les groupes du manifeste, indexes par leur chemin."""
    return {groupe["group"]: groupe for groupe in manifeste["groups"]}


def test_un_groupe_gpu_est_exclu_par_le_module():
    """Le marqueur GPU mesure dans un carnet exclut son groupe."""
    manifeste = _manifeste(
        ["MyIA.AI.Notebooks/Probas/A-01.ipynb"],
        payloads={
            "MyIA.AI.Notebooks/Probas/A-01.ipynb": _payload(
                "import torch\nx = torch.zeros(3).cuda()\n"
            )
        },
    )
    probas = _groupes(manifeste)["MyIA.AI.Notebooks/Probas"]
    assert probas["verdict"] == "exclu"
    assert any(motif["policy"] == "gpu" for motif in probas["motifs"])


def test_un_groupe_sans_carnet_n_est_pas_exclu():
    """L'absence de carnet est une absence de MESURE, pas une exclusion :

    exclure sur cette base ferait disparaitre du manifeste consolide des
    paquets reellement declares.
    """
    manifeste = _manifeste(
        ["MyIA.AI.Notebooks/cross-series/matching-cv/requirements.txt"],
    )
    groupe = _groupes(manifeste)["MyIA.AI.Notebooks/cross-series/matching-cv"]
    assert groupe["verdict"] == "inclus"
    assert groupe["kernel_families_source"] == "non mesure"


def test_le_manifeste_consolide_regroupe_les_groupes_inclus():
    """Le manifeste consolide porte les paquets des groupes inclus."""
    manifeste = _manifeste(
        ["MyIA.AI.Notebooks/Search/requirements.txt"],
        exigences={
            "MyIA.AI.Notebooks/Search/requirements.txt": [("numpy", ">=1.24")]
        },
    )
    consolide = {
        record["package"]: record for record in manifeste["consolidated_manifest"]
    }
    assert "numpy" in consolide
    assert consolide["numpy"]["groups"] == ["MyIA.AI.Notebooks/Search"]


def test_les_dependances_d_un_ancetre_sont_heritees_par_sous_repertoire():
    """Le groupe qui porte les dependances les transmet a ses enfants :

    c'est l'HERITAGE des repertoires ancetres.
    """
    manifeste = _manifeste(
        [
            "MyIA.AI.Notebooks/Series/requirements.txt",
            "MyIA.AI.Notebooks/Series/Sub/A-01.ipynb",
        ],
        payloads={
            "MyIA.AI.Notebooks/Series/Sub/A-01.ipynb": _payload("import numpy\n")
        },
        exigences={
            "MyIA.AI.Notebooks/Series/requirements.txt": [("numpy", ">=1.24")]
        },
    )
    groupes = _groupes(manifeste)
    assert "numpy" in groupes["MyIA.AI.Notebooks/Series"]["packages"]
    assert "numpy" in groupes["MyIA.AI.Notebooks/Series/Sub"]["packages"]


def test_un_conflit_de_versions_est_decide_dans_le_module():
    """Deux specifications incompatibles donnent un conflit, et le module

    propose la resolution : c'est une decision, pas une mesure.
    """
    fichier = "MyIA.AI.Notebooks/Search/requirements.txt"
    manifeste = _manifeste(
        [fichier],
        exigences={
            fichier: [
                ("numpy", ">=1.24,<2.0"),
                ("numpy", ">=2.0"),
            ]
        },
    )
    conflits = {conflit["package"]: conflit for conflit in manifeste["conflicts"]}
    assert "numpy" in conflits
    assert conflits["numpy"]["class"] == "incompatible"
    assert conflits["numpy"]["resolution"]["version"] == ""


def test_le_fichier_de_code_compagnon_unique_est_cite():
    """Un carnet cite son moteur par son nom de fichier : le module le

    decide, et le service que ce fichier appelle est un besoin du carnet.
    """
    manifeste = _manifeste(
        [
            "MyIA.AI.Notebooks/SymbolicAI/Planners/A-01.ipynb",
            "MyIA.AI.Notebooks/SymbolicAI/Planners/FastDownwardBackend.cs",
        ],
        payloads={
            "MyIA.AI.Notebooks/SymbolicAI/Planners/A-01.ipynb": _payload(
                "// voir FastDownwardBackend.cs pour le pont HTTP\n",
                kernel=".net-csharp",
                language="csharp",
            )
        },
        compagnons={
            "MyIA.AI.Notebooks/SymbolicAI/Planners/FastDownwardBackend.cs": (
                'public const string ServiceUrl = "http://localhost:8200";\n'
            )
        },
    )
    planners = _groupes(manifeste)["MyIA.AI.Notebooks/SymbolicAI/Planners"]
    assert any(
        "FastDownwardBackend.cs" in nom
        for nom in planners["needs"]["companion_files"]
    )
    assert "planners-fast-downward" in planners["needs"]["network_services"]


def test_le_manifeste_decide_porte_les_memes_cles():
    """Le module publie le meme squelette que l'organe, clef pour clef."""
    manifeste = _manifeste([])
    assert list(manifeste) == [
        "schema_version",
        "generated_from",
        "policy",
        "counts",
        "groups",
        "conflicts",
        "consolidated_manifest",
        "infra_dependency_files",
        "library_census",
        "library_census_error",
    ]


# --- 6. l'ORDRE des mesures : lectures, puis recensement, puis SHA ------------


def test_le_module_demande_le_sha_et_le_recensement_apres_les_lectures():
    """L'ORDRE de l'organe d'avant l'extraction, decide par le module : le
    recensement #23073 puis le SHA de HEAD sont demandes APRES toutes les
    lectures (#26364, T7) -- par des APPELABLES, jamais comme des valeurs
    prises d'avance."""
    appels: list[str] = []
    fichier = "MyIA.AI.Notebooks/Search/requirements.txt"

    manifeste = dmb.build_manifest(
        policy=_policy(),
        tracked=[fichier],
        read_notebook=lambda relative: appels.append(f"carnet {relative}"),
        read_companions=lambda names: appels.append("compagnons") or [],
        read_requirements=lambda relative, group: (
            appels.append(f"exigences {relative}") or []),
        read_constraints=lambda relative: (
            appels.append(f"contraintes {relative}") or []),
        generated_from=lambda: appels.append("sha") or "0" * 40,
        read_census=lambda: (appels.append("recensement") or {}, ""),
    )

    assert appels[-2:] == ["recensement", "sha"]
    assert f"exigences {fichier}" in appels[:-2]
    assert manifeste["generated_from"] == "0" * 40
    assert manifeste["library_census"] == {}


def test_l_organe_lit_le_sha_et_le_recensement_seulement_apres_les_lectures(
    tmp_path, monkeypatch,
):
    """Une lecture qui LEVE court avant le recensement et le SHA : l'organe
    d'avant l'extraction ne les lisait qu'une fois toutes les lectures
    faites (#26364, T7), et il ne faisait pas tourner le recensement pour
    rien."""
    from dependances import dependency_manifest_construction as organe

    appels: list[str] = []
    fichier = "MyIA.AI.Notebooks/Search/requirements.txt"
    monkeypatch.setattr(organe, "load_policy", lambda root: _policy())
    monkeypatch.setattr(
        organe, "git_ls_files", lambda root: appels.append("ls-files") or [fichier])

    def _lecture_qui_leve(root, relative, group):
        appels.append("exigences")
        raise OSError(f"illisible : {relative}")

    monkeypatch.setattr(organe, "read_requirements", _lecture_qui_leve)
    monkeypatch.setattr(
        organe, "_census", lambda root: (appels.append("recensement") or None, ""))
    monkeypatch.setattr(
        organe, "git_sha", lambda root: appels.append("sha") or "0" * 40)

    with pytest.raises(OSError, match="illisible"):
        organe.build_manifest(tmp_path)
    assert appels == ["ls-files", "exigences"]
