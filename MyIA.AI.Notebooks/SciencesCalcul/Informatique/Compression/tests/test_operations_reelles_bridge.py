"""Le pont des operations reelles (carnet 07) confronte a son carnet d'origine.

Regle de lecture : **aucune valeur n'est recopiee dans ce fichier**. Les
constantes sont relues dans le carnet 07 par analyse syntaxique, la provenance
des definitions est prouvee par le nom de fichier du code objet, et les
comportements sont mesures par les fonctions elles-memes.

Le contrat verifie ici est celui dont depend le carnet 13 : la table de codecs
et les decoupages viennent bien du carnet 07, et leur mecanique d'inversion
fonctionne.
"""

from __future__ import annotations

import ast
import hashlib
import subprocess
import sys
from pathlib import Path

import pytest

DOSSIER = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(DOSSIER))

import extraction_carnet  # noqa: E402
import operations_reelles_bridge as bridge  # noqa: E402


def _noeuds_carnet():
    """Les noeuds des cellules code du carnet 07, cellule par cellule."""
    for source in extraction_carnet.cellules_code(bridge.NOTEBOOK):
        try:
            arbre = ast.parse(source)
        except SyntaxError:  # pragma: no cover - cellule non analysable
            continue
        for noeud in arbre.body:
            yield source, noeud


def _noms_apportes_par_les_imports(racines_exclues: set[str]) -> set[str]:
    """Les noms que le carnet 07 recoit de ses imports de ces racines."""
    noms: set[str] = set()
    for _source, noeud in _noeuds_carnet():
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in racines_exclues:
                    noms.add((alias.asname or alias.name).split(".")[0])
        elif isinstance(noeud, ast.ImportFrom) and noeud.module:
            if noeud.module.split(".")[0] in racines_exclues:
                noms.update(alias.asname or alias.name for alias in noeud.names)
    return noms


def _noms_lis(noeud: ast.AST) -> set[str]:
    """Les noms qu'une definition lit, fonctions imbriquees comprises."""
    return {n.id for n in ast.walk(noeud)
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}


def _constante_carnet(nom: str):
    """La valeur d'une constante, lue dans le carnet 07."""
    for _source, noeud in _noeuds_carnet():
        if isinstance(noeud, ast.Assign) and any(
            getattr(cible, "id", None) == nom for cible in noeud.targets
        ):
            return ast.literal_eval(noeud.value)
    raise AssertionError(f"constante absente du carnet 07 : {nom}")


def test_les_definitions_sont_compilees_depuis_le_carnet():
    """La provenance se lit dans le code objet, pas dans une convention."""
    assert bridge.entropie.__code__.co_filename == str(bridge.NOTEBOOK)
    assert bridge.decouper.__code__.co_filename == str(bridge.NOTEBOOK)
    assert bridge.corpus_test.__code__.co_filename == str(bridge.NOTEBOOK)


def test_le_pont_expose_la_fermeture_attendue():
    """Une definition attendue et absente doit lever, jamais se substituer."""
    for nom in bridge.NOMS:
        assert hasattr(bridge, nom), nom


def test_empreinte_source_identifie_le_carnet_charge():
    """Deux executions qui affichent la meme empreinte ont charge la meme source."""
    attendu = hashlib.sha256(bridge.NOTEBOOK.read_bytes()).hexdigest()
    assert bridge.empreinte_source() == attendu


def test_les_constantes_viennent_du_carnet_07():
    """Les constantes sont relues dans le carnet, pas recitees ici."""
    assert bridge.STRATEGIES == _constante_carnet("STRATEGIES")
    assert bridge.MAX_ENFANTS == _constante_carnet("MAX_ENFANTS")
    assert bridge.CLE_RECETTE == _constante_carnet("CLE_RECETTE")


def test_chaque_codec_redecode_son_contenu():
    """Les quatre codecs de la table font l'aller-retour exact."""
    charge = bytes(range(256)) * 8
    for nom, codec in bridge.CODECS.items():
        compresse = codec(charge)
        assert bridge.DECODEURS[nom](compresse) == charge


def test_entropie_d_un_contenu_constant_et_d_un_contenu_equilibre():
    """L'entropie est mesuree : zero pour une source constante, huit pour l'equilibre."""
    assert bridge.entropie(b"\x00" * 1024) == 0.0
    assert bridge.entropie(bytes(range(256)) * 4) == pytest.approx(8.0)


def test_le_decoupage_par_lignes_est_inversible():
    """Le rejeu rend les octets d'origine, sans decision de modele."""
    segment = bridge.Segment("racine", b"alpha\nbeta\ngamma\n", "texte", None)
    enfants = bridge.decouper(segment, "lines")
    assert len(enfants) == 3
    op = {"strategie": "lines", "enfants": [e.id for e in enfants]}
    assert bridge.reconstruire_enfants(op, [e.data for e in enfants]) == segment.data


def test_le_decoupage_par_colonnes_est_inversible():
    """Le rejeu CSV reconstruit le fichier, en-tete compris."""
    segment = bridge.Segment("racine", b"id,nom\n1,un\n2,deux\n", "texte", None)
    enfants = bridge.decouper(segment, "csv_columns")
    op = {"strategie": "csv_columns", "enfants": [e.id for e in enfants]}
    assert bridge.reconstruire_enfants(op, [e.data for e in enfants]) == segment.data


def test_un_decoupage_impossible_leve_explicitement():
    """Le harnais refuse une operation non inversable, et le dit."""
    segment = bridge.Segment("racine", b"une seule ligne\n", "texte", None)
    with pytest.raises(ValueError):
        bridge.decouper(segment, "csv_columns")
    with pytest.raises(ValueError):
        bridge.decouper(segment, "strategie_inconnue")


def test_un_decoupage_trop_fin_leve_a_la_borne_d_enfants():
    """Au-dela de MAX_ENFANTS, le carnet refuse : compresser le tout coute moins."""
    segment = bridge.Segment("racine", b"ligne\n" * (bridge.MAX_ENFANTS + 1), "texte", None)
    with pytest.raises(ValueError):
        bridge.decouper(segment, "lines")


def test_le_banc_est_reproductible_pour_ses_textes():
    """Les fichiers du banc sont tires a graine fixee ; le binaire ne l'est pas."""
    premier = bridge.corpus_test()
    second = bridge.corpus_test()
    for nom in ("journal.log", "ventes.csv", "mesures.json"):
        assert premier[nom] == second[nom]
        assert premier[nom]


def test_la_vue_ne_renvoie_pas_les_octets_bruts():
    """Ce que le modele voit d'un segment : une description, jamais les octets."""
    segment = bridge.Segment("racine", b"ligne secrete\n", "texte", None)
    vue = bridge.vue(segment)
    assert vue["id"] == "racine"
    assert vue["octets"] == len(segment.data)
    assert "octets" not in vue["apercu"]
    assert "ligne secrete" in vue["apercu"]


def test_charger_env_lev_quand_le_fichier_est_absent(tmp_path, monkeypatch):
    """Le contrat d'endpoint : une RuntimeError explicite, jamais un silence."""
    monkeypatch.chdir(tmp_path)
    with pytest.raises(RuntimeError) as exc:
        bridge.charger_env()
    assert ".env" in str(exc.value)


def test_aucune_definition_exposee_ne_lit_un_import_exclu():
    """Ecarter un import n'est sain que si aucune definition chargee ne s'en sert.

    Les noms que le carnet recoit de ses imports ecartes sont lus par analyse
    syntaxique, comme ceux que lisent les definitions exposees. L'intersection
    doit etre vide : un pont qui manquerait d'un nom leverait a l'execution.
    """
    exclus = set(extraction_carnet.IMPORTS_EXCLUS) | set(bridge.IMPORTS_EXCLUS)
    apportes = _noms_apportes_par_les_imports(exclus)
    lus: set[str] = set()
    for _source, noeud in _noeuds_carnet():
        if isinstance(noeud, (ast.FunctionDef, ast.ClassDef)) and noeud.name in bridge.NOMS:
            lus |= _noms_lis(noeud)
    assert not (apportes & lus)


def test_le_pont_s_importe_sans_aucun_des_modules_exclus():
    """Controle negatif, dans un interpreteur neuf : le pont n'a besoin d'aucun d'eux.

    La jambe CI qui joue ce dossier n'installe ni `ict`, ni numpy. Chaque import
    bloque vaut `None` dans `sys.modules` : tenter de l'importer fait echouer
    l'interpreteur, et le test avec lui.
    """
    code = (
        "import sys\n"
        "for nom in sys.argv[2:]:\n"
        "    sys.modules[nom] = None\n"
        "sys.path.insert(0, sys.argv[1])\n"
        "import operations_reelles_bridge as pont\n"
        "print(len(pont.NOMS))\n"
    )
    bloques = ["ict", "numpy", "pandas", "matplotlib"]
    proces = subprocess.run(
        [sys.executable, "-c", code, str(DOSSIER), *bloques],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=120,
    )
    assert proces.returncode == 0, proces.stderr
    assert proces.stdout.strip() == str(len(bridge.NOMS))
