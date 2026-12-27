"""Tests des DECISIONS du garde-fou du verrou (`learning_lock_constraints_decide.py`).

Le module extrait est **pur** : les lectures lui sont injectees. Ces tests
sont les temoins de la scission (cible T7 de #26364) -- ils prouvent que le
module decide sur ce qu'on lui donne, sans jamais lire lui-meme, et que la
dependance va dans un seul sens : le module n'importe jamais l'organe.

Les decisions elles-memes sont verifiees dans
`scripts/tests/test_check_learning_lock_constraints.py` (par l'organe, qui les
re-exporte) ; ici, on verifie le **contrat** du module : sa purete, sa
dependance, et les formes de lecture qu'il rend visibles (les **extras**, les
lignes non lues) -- les trois points que la revue NanoClaw du 2026-12-17 a
signales comme des cas muets.
"""
from __future__ import annotations

import ast
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
MODULE = HERE / "learning_lock_constraints_decide.py"

sys.path.insert(0, str(HERE))
import learning_lock_constraints_decide as decide  # noqa: E402

SOURCE = MODULE.read_text(encoding="utf-8")

#: Bibliotheques qui touching le monde (disque, reseau, horloge, processus).
#: `pathlib` n'y est pas : le module en a besoin pour le chemin de l'organe
#: des versions, et c'est la lecture de fichier qui est interdite (le test
#: suivant), pas le chemin.
BIBLIOTHEQUES_IMPURES = {
    "os",
    "shutil",
    "socket",
    "subprocess",
    "time",
    "datetime",
    "urllib",
    "requests",
    "http",
    "sqlite3",
    "multiprocessing",
    "tempfile",
}


def _imports_du_module() -> set[str]:
    racines: set[str] = set()
    for noeud in ast.walk(ast.parse(SOURCE)):
        if isinstance(noeud, ast.Import):
            racines.update(alias.name.split(".")[0] for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            if noeud.module:
                racines.add(noeud.module.split(".")[0])
    return racines


def test_le_module_pur_n_importe_que_des_bibliotheques_pures() -> None:
    impures = _imports_du_module() & BIBLIOTHEQUES_IMPURES
    assert not impures, f"le module de decisions ne doit pas importer {impures}"


def test_le_module_pur_ne_lit_aucun_fichier() -> None:
    """Aucune lecture : le module decide sur ce qu'on lui donne.

    `pathlib` est importe pour le **chemin** du depot (la comparaison de
    versions y vit) ; il ne doit servir a rien d'autre.
    """
    for interdit in ("open(", "read_text(", "read_bytes(", "os.environ", "getenv"):
        assert interdit not in SOURCE, f"le module de decisions lit : {interdit}"


def test_le_module_pur_n_importe_jamais_l_organe() -> None:
    """La dependance va dans un seul sens : l'organe importe le module.

    On regarde les **imports**, pas la prose : le docstring du module nomme
    l'organe (c'est son reader), cela ne veut pas dire qu'il l'importe.
    """
    for noeud in ast.walk(ast.parse(SOURCE)):
        if isinstance(noeud, ast.Import):
            noms = [alias.name for alias in noeud.names]
        elif isinstance(noeud, ast.ImportFrom):
            noms = [noeud.module or ""]
        else:
            continue
        for nom in noms:
            assert "check_learning_lock_constraints" not in nom, (
                f"le module de decisions importe l'organe : {nom}"
            )


def test_les_extras_sont_un_decor_du_nom() -> None:
    """`nom[extra]` : le paquet reste lisible, l'exigence n'est pas invisible."""
    exigences, non_lues = decide.parse_requirements_report(
        "eth-tester[py-evm]>=0.13.0b1\n"
    )
    assert non_lues == []
    assert exigences["eth-tester"] == ">=0.13.0b1"


def test_une_ligne_non_lue_est_rendue_pas_ignoree() -> None:
    """Le cas muet : une ligne non lue sort du parseur, elle ne disparait pas."""
    exigences, non_lues = decide.parse_requirements_report(
        "werkzeug==3.1.9\nligne que le parseur ne comprend pas\n"
    )
    assert list(exigences) == ["werkzeug"]
    assert non_lues == ["ligne que le parseur ne comprend pas"]


def test_une_borne_du_fichier_d_exigences_contraint_l_epinglage() -> None:
    """R7 ne s'arrete pas aux `==` : les bornes contraignent l'epinglage."""
    epingles = decide.parse_lock("numpy==2.1.0\n")
    exigences = decide.parse_requirements("numpy>=1.24,<2.0\n")
    verdict = decide.classify_drift(
        epingles,
        {"requirements-learning.txt": "a" * 64},
        exigences,
        {"requirements-learning.txt": "a" * 64},
        set(),
    )
    regles = {entree["rule"] for entree in verdict["errors"]}
    assert "R7" in regles, verdict


def test_un_epinglage_dans_les_bornes_ne_produit_pas_de_regle() -> None:
    epingles = decide.parse_lock("numpy==1.26.0\n")
    exigences = decide.parse_requirements("numpy>=1.24,<2.0\n")
    verdict = decide.classify_drift(
        epingles,
        {"requirements-learning.txt": "a" * 64},
        exigences,
        {"requirements-learning.txt": "a" * 64},
        set(),
    )
    regles = {entree["rule"] for entree in verdict["errors"]}
    assert "R7" not in regles, verdict


def test_un_verrou_sans_empreintes_bloque() -> None:
    """Une verification absente n'est pas une verification reussie."""
    verdict = decide.classify_drift(
        decide.parse_lock("werkzeug==3.1.9\n"),
        {},
        {},
        {},
        set(),
    )
    regles = {entree["rule"] for entree in verdict["errors"]}
    assert "N3" in regles, verdict
