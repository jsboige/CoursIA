"""Tests de l'organe de cle unique d'exercice (#31232).

Fixtures en tmp_path : carnets sans et avec identifiant stable, carnets
dont les titres d'exercice sont partages, catalogue de cohorte (dump JSON et
TSV), et registre des renommages pour la resolution d'un chemin perime.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from curriculum import exercise_key  # noqa: E402


def _mk_nb(dirpath: Path, name: str, sources: list[str], metadata: dict | None = None) -> Path:
    dirpath.mkdir(parents=True, exist_ok=True)
    chemin = dirpath / name
    carnet = {
        "cells": [
            {"cell_type": "markdown", "metadata": {}, "source": src} for src in sources
        ],
        "metadata": metadata or {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    chemin.write_text(json.dumps(carnet, ensure_ascii=False), encoding="utf-8")
    return chemin


# --- normalisation -----------------------------------------------------------

def test_norm_texte_retire_accents_et_ponctuation():
    assert exercise_key.norm_texte("Vérifier l'axiome de continuité") == \
        "verifier l axiome de continuite"
    assert exercise_key.norm_texte("Exercice 1 : X") == "exercice 1 x"


def test_ancre_titre_retire_le_prefixe_ordinal():
    assert exercise_key.ancre_titre("Exercice 1 : Verifier l'axiome") == "verifier l axiome"
    assert exercise_key.ancre_titre("Exercice 1bis - Double verification") == "double verification"
    # le numero peut se trouver devant le mot
    assert exercise_key.ancre_titre("2 Exercise : Charger un modele") == "charger un modele"
    # un titre qui ne parle pas d'exercice est garde tel quel
    assert exercise_key.ancre_titre("Modele de marche") == "modele de marche"


def test_ancre_ne_depend_pas_du_numerotation():
    """Le meme contenu, deux numeros differents : une seule ancre."""
    assert exercise_key.ancre_titre("Exercice 1 : Verifier l'axiome") == \
        exercise_key.ancre_titre("Exercice 3 : Verifier l'axiome")


# --- extraction --------------------------------------------------------------

def test_exercices_du_carnet_extrait_titres_et_rangs(tmp_path):
    carnet = _mk_nb(tmp_path, "nb.ipynb", [
        "# Carnet de TP\n",
        "## Exercice 1 : Premier pas\n",
        "## Exercice 2 : Second pas\n",
        "## Un titre qui n'est pas un exercice\n",
    ])
    exercices = exercise_key.exercices_du_carnet(carnet)
    assert [ex.titre for ex in exercices] == ["Exercice 1 : Premier pas", "Exercice 2 : Second pas"]
    assert [ex.ordinal for ex in exercices] == [1, 2]
    assert [ex.cell_index for ex in exercices] == [1, 2]


def test_exercices_du_carnet_dedoublonne_un_titre_repete(tmp_path):
    carnet = _mk_nb(tmp_path, "nb.ipynb", [
        "## Exercice 1 : Premier pas\n",
        "## Exercice 1 : Premier pas\n",
    ])
    assert len(exercise_key.exercices_du_carnet(carnet)) == 1


def test_ancres_desambiguise_un_contenu_partage(tmp_path):
    carnet = _mk_nb(tmp_path, "nb.ipynb", [
        "## Exercice 1 : Diversite dans le pool BoN\n",
        "## Exercice 2 : Diversite dans le pool BoN\n",
    ])
    exercices = exercise_key.exercices_du_carnet(carnet)
    table = exercise_key.ancres(exercices)
    assert table[1] == "diversite dans le pool bon~1"
    assert table[2] == "diversite dans le pool bon~2"


# --- ancre du carnet ---------------------------------------------------------

def test_identifiant_stable_lu_et_rejete_si_malforme(tmp_path):
    bon = _mk_nb(tmp_path, "bon.ipynb", ["x"], {"coursia": {"id": "nb-0123456789"}})
    mauvais = _mk_nb(tmp_path, "mauvais.ipynb", ["x"], {"coursia": {"id": "pas-un-id"}})
    sans = _mk_nb(tmp_path, "sans.ipynb", ["x"])
    assert exercise_key.identifiant_stable(bon) == "nb-0123456789"
    assert exercise_key.identifiant_stable(mauvais) is None
    assert exercise_key.identifiant_stable(sans) is None


def test_ancre_carnet_et_cle():
    assert exercise_key.ancre_carnet("a/b.ipynb", "nb-0123456789") == "nb-0123456789"
    assert exercise_key.ancre_carnet("a/b.ipynb", None) == "p:a/b.ipynb"
    assert exercise_key.cle("nb-0123456789", "verifier l axiome") == \
        "nb-0123456789/verifier l axiome"


def test_chemin_actuel_suit_le_registre_des_renommages(tmp_path):
    racine = tmp_path / "depot"
    (racine / "docs" / "reference" / "rename-ledger.d").mkdir(parents=True)
    (racine / "docs" / "reference" / "rename-ledger.d" / "2026-12-08-test.tsv").write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "MyIA.AI.Notebooks/GenAI/Vieux.ipynb\tMyIA.AI.Notebooks/GenAI/Neuf.ipynb\t"
        "2026-12-08\tmyia-po-2024:CoursIA\n",
        encoding="utf-8")
    assert exercise_key.chemin_actuel("MyIA.AI.Notebooks/GenAI/Vieux.ipynb", racine) == \
        "MyIA.AI.Notebooks/GenAI/Neuf.ipynb"
    # un chemin inconnu reste tel quel
    assert exercise_key.chemin_actuel("MyIA.AI.Notebooks/GenAI/Inconnu.ipynb", racine) == \
        "MyIA.AI.Notebooks/GenAI/Inconnu.ipynb"


# --- catalogue ---------------------------------------------------------------

def _ligne_catalogue(code: str, titre: str, ordinal: str, nb: str, path: str) -> list[str]:
    return [code, f"{code} — {nb} — {titre}", titre, ordinal, "15", nb, "Famille", "Titre", path]


def test_lire_catalogue_dump_json_et_tsv(tmp_path):
    entete = list(exercise_key.COLONNES_CATALOGUE)
    dump = tmp_path / "cat.json"
    dump.write_text(json.dumps({"ex": [entete, _ligne_catalogue(
        "EX-0001", "Exercice 1 : Charger un modele", "1", "NB-001",
        "MyIA.AI.Notebooks/GenAI/A.ipynb")]}, ensure_ascii=False), encoding="utf-8")
    ent, lignes = exercise_key.lire_catalogue(dump)
    assert ent == entete
    assert len(lignes) == 1
    assert lignes[0].code == "EX-0001"
    assert lignes[0].chemin.endswith("A.ipynb")

    tsv = tmp_path / "cat.tsv"
    tsv.write_text("\t".join(entete) + "\n" + "\t".join(_ligne_catalogue(
        "EX-0002", "Exercice 1 : Charger un modele", "1", "NB-002",
        "MyIA.AI.Notebooks/GenAI/B.ipynb")) + "\n", encoding="utf-8")
    _, lignes_tsv = exercise_key.lire_catalogue(tsv)
    assert lignes_tsv[0].code == "EX-0002"


def test_lire_catalogue_refuse_une_entete_inconnue(tmp_path):
    mauvais = tmp_path / "cat.tsv"
    mauvais.write_text("a\tb\n1\t2\n", encoding="utf-8")
    try:
        exercise_key.lire_catalogue(mauvais)
    except ValueError as exc:
        assert "entete" in str(exc)
    else:  # pragma: no cover
        raise AssertionError("une entete inconnue aurait du etre refusee")


def test_cles_du_catalogue_marque_les_chemins_perimes(tmp_path):
    racine = tmp_path / "depot"
    (racine / "MyIA.AI.Notebooks" / "GenAI").mkdir(parents=True)
    (racine / "MyIA.AI.Notebooks" / "GenAI" / "A.ipynb").write_text(
        json.dumps({"cells": [], "metadata": {}}), encoding="utf-8")
    lignes = [exercise_key.LigneCatalogue(
        code="EX-0001", titre="Exercice 1 : Charger un modele", ordinal="1",
        notebook_code="NB-001", chemin="MyIA.AI.Notebooks/GenAI/A.ipynb", ligne=[]),
        exercise_key.LigneCatalogue(
            code="EX-0002", titre="Exercice 2 : Charger un modele", ordinal="2",
            notebook_code="NB-002", chemin="MyIA.AI.Notebooks/GenAI/Perime.ipynb", ligne=[]),
    ]
    cles = exercise_key.cles_du_catalogue(lignes, racine)
    par_code = {e["code"]: e for e in cles}
    assert par_code["EX-0001"]["etat"] == "RESOLU SANS ID"
    assert par_code["EX-0001"]["cle"] == \
        "p:MyIA.AI.Notebooks/GenAI/A.ipynb/charger un modele"
    assert par_code["EX-0002"]["etat"] == "CHEMIN ABSENT"


def test_resoudre_reservation_par_code_puis_par_chemin(tmp_path):
    cles = [
        {"code": "EX-1750", "cle": "p:x.ipynb/exercice un", "ordinal": "1",
         "chemin_catalogue": "p:x.ipynb", "chemin_courant": "p:x.ipynb"},
        {"code": "EX-1751", "cle": "p:y.ipynb/exercice deux", "ordinal": "2",
         "chemin_catalogue": "p:y.ipynb", "chemin_courant": "p:y.ipynb"},
    ]
    assert exercise_key.resoudre_reservation(code="EX-1751", cles=cles)["cle"] == \
        "p:y.ipynb/exercice deux"
    assert exercise_key.resoudre_reservation(chemin="p:y.ipynb", numero=2, cles=cles)["cle"] == \
        "p:y.ipynb/exercice deux"
    # rien ne resout : aucun resultat plutot qu'une correspondance devinee
    assert exercise_key.resoudre_reservation(code="EX-9999", cles=cles) is None
    assert exercise_key.resoudre_reservation(chemin="p:z.ipynb", numero=3, cles=cles) is None


def test_registre_renommages_non_vide_en_lancement_direct() -> None:
    """Lancement en script (`python scripts/notebook_tools/curriculum/exercise_key.py`) :
    l'ancre `parent.parent` doit rendre `nommage` importable, sinon le
    `except Exception` avale le ModuleNotFoundError et le registre est vide
    (regression #34140, 0 entree contre 2212 sur main)."""
    import subprocess

    racine = Path(__file__).resolve().parents[3]
    script = racine / "scripts" / "notebook_tools" / "curriculum" / "exercise_key.py"
    code = (
        "import importlib.util, sys\n"
        "spec = importlib.util.spec_from_file_location('exercise_key_direct', %r)\n"
        "mod = importlib.util.module_from_spec(spec)\n"
        "sys.modules['exercise_key_direct'] = mod\n"
        "spec.loader.exec_module(mod)\n"
        "print(len(mod._mapping_renommages(%r)))\n" % (str(script), str(racine))
    )
    out = subprocess.run([sys.executable, "-c", code], capture_output=True,
                         text=True, encoding="utf-8", errors="replace", check=True)
    assert int(out.stdout.strip()) > 0
