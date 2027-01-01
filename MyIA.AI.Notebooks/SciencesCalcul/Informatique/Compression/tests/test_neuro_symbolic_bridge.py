"""Le pont neuro-symbolique (carnet 05b) confronte a son carnet d'origine.

Regle de lecture : **aucune valeur n'est recopiee dans ce fichier**. Les bornes
sont relues dans le carnet 05b par analyse syntaxique, la provenance des
definitions est prouvee par le nom de fichier du code objet (les definitions
sont compilees depuis le `.ipynb`), et les comportements sont mesures par les
fonctions elles-memes.

Le contrat verifie ici est celui dont depend le carnet 13 : le pont rend le
**meme** DSL que 05b, sans substitut.
"""

from __future__ import annotations

import ast
import hashlib
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import extraction_carnet  # noqa: E402
import neuro_symbolic_bridge as bridge  # noqa: E402


def _noeuds_carnet():
    """Les noeuds des cellules code du carnet 05b, cellule par cellule."""
    for source in extraction_carnet.cellules_code(bridge.NOTEBOOK):
        try:
            arbre = ast.parse(source)
        except SyntaxError:  # pragma: no cover - cellule non analysable
            continue
        for noeud in arbre.body:
            yield source, noeud


def _constante_carnet(nom: str):
    """La valeur d'une constante, lue dans le carnet 05b."""
    for _source, noeud in _noeuds_carnet():
        if isinstance(noeud, ast.Assign) and any(
            getattr(cible, "id", None) == nom for cible in noeud.targets
        ):
            return ast.literal_eval(noeud.value)
    raise AssertionError(f"constante absente du carnet 05b : {nom}")


def _source_carnet(nom: str) -> str:
    """Le source d'une definition, lu dans le carnet 05b."""
    for source, noeud in _noeuds_carnet():
        if isinstance(noeud, (ast.FunctionDef, ast.ClassDef)) and noeud.name == nom:
            return ast.get_source_segment(source, noeud)
    raise AssertionError(f"definition absente du carnet 05b : {nom}")


@pytest.fixture(scope="module")
def suite() -> bytes:
    """La suite lineaire de reference, de la taille du carnet (N)."""
    return bridge.suite_lineaire(7, 13, 251)


@pytest.fixture(scope="module")
def regle(suite: bytes) -> dict:
    recette, statistiques = bridge.decouvrir(suite)
    assert statistiques["classe"] == "lineaire"
    return recette


def test_les_definitions_sont_compilees_depuis_le_carnet():
    """La provenance se lit dans le code objet, pas dans une convention."""
    assert bridge.suite_lineaire.__code__.co_filename == str(bridge.NOTEBOOK)
    assert bridge.verifier.__code__.co_filename == str(bridge.NOTEBOOK)
    assert bridge.decouvrir.__code__.co_filename == str(bridge.NOTEBOOK)


def test_le_pont_expose_la_fermeture_attendue():
    """Une definition attendue et absente doit lever, jamais se substituer."""
    for nom in bridge.NOMS:
        assert hasattr(bridge, nom), nom


def test_empreinte_source_identifie_le_carnet_charge():
    """Deux executions qui affichent la meme empreinte ont charge la meme source."""
    attendu = hashlib.sha256(bridge.NOTEBOOK.read_bytes()).hexdigest()
    assert bridge.empreinte_source() == attendu


def test_les_bornes_viennent_du_carnet_05b():
    """Les bornes sont relues dans le carnet, pas recitees ici."""
    assert bridge.N == _constante_carnet("N")
    assert bridge.FUEL_DEFAUT == _constante_carnet("FUEL_DEFAUT")
    assert bridge.SORTIE_MAX_DEFAUT == _constante_carnet("SORTIE_MAX_DEFAUT")
    assert bridge.INSTR_MAX == _constante_carnet("INSTR_MAX")


def test_suite_lineaire_suit_la_loi_ecrite_dans_le_carnet(suite: bytes):
    """L'octet i vaut (a*i + b) mod p, et la taille par defaut est N."""
    assert len(suite) == bridge.N
    assert suite == bytes((i * 7 + 13) % 251 for i in range(bridge.N))
    assert len(bridge.suite_lineaire(7, 13, 251, n=16)) == 16


def test_le_decouvreur_trouve_la_regle_et_le_verificateur_l_atteste(suite, regle):
    """Le round-trip est exact : la regle reconstruit les octets, bit a bit."""
    assert bridge.verifier(suite, regle)[0] is True
    assert bridge.executer_recette(regle) == suite


def test_le_verificateur_refuse_un_contenu_modifie(suite, regle):
    """Un contenu altere est rejete, avec une raison lisible."""
    altere = bytes([suite[0] ^ 0x01]) + suite[1:]
    ok, raison = bridge.verifier(altere, regle)
    assert ok is False
    assert isinstance(raison, str) and raison


def test_une_recette_litterale_est_plus_cherte_que_la_copie(suite):
    """La convention du carnet : une etiquette d'un octet, plus les octets."""
    litteral = bridge.recette_literal(suite)
    assert litteral["type"] == "literal"
    assert bridge.taille_bits(litteral) // 8 == len(suite) + 1
    assert bridge.taille_bits(litteral) // 8 > len(suite)


def test_le_cout_dune_regle_suit_la_convention_ecrite_dans_le_carnet(regle):
    """Le cout se lit dans le source de `taille_bits`, puis se verifie."""
    source = _source_carnet("taille_bits")
    assert "8 * (4 + len(serialiser" in source
    assert bridge.taille_bits(regle) // 8 == len(bridge.serialiser(regle["prog"])) + 4


def test_le_plafond_du_dsl_refuse_un_programme_trop_long(regle):
    """Controle negatif : au-dela d'INSTR_MAX apres depliage, le DSL refuse."""
    (_, _, bloc) = regle["prog"][0]
    court = [("REP", 16, bloc)]
    assert bridge.deplier(court)  # le deplier du carnet accepte le programme court

    long = [("REP", bridge.INSTR_MAX, bloc)]
    with pytest.raises(bridge.RecetteRefusee):
        bridge.deplier(long)


def test_le_decouvreur_ne_renvoie_jamais_une_approximation():
    """Sur un contenu aleatoire, il rend la copie litterale, exacte."""
    alea = bytes((i * 37 + 11) % 256 for i in range(bridge.N))
    recette, statistiques = bridge.decouvrir(alea)
    if statistiques["classe"] is None:
        assert recette["type"] == "literal"
    assert bridge.verifier(alea, recette)[0] is True


def test_le_verificateur_rattrape_le_refus_du_dsl(suite, regle):
    """Un programme refuse est un echec du verificateur, pas une exception."""
    (_, _, bloc) = regle["prog"][0]
    interdit = {
        "type": "dsl",
        "prog": [("REP", bridge.INSTR_MAX, bloc)],
        "fuel": bridge.FUEL_DEFAUT,
        "sortie_max": bridge.SORTIE_MAX_DEFAUT,
    }
    ok, raison = bridge.verifier(suite, interdit)
    assert ok is False
    assert "refus" in raison.lower()
