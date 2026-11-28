"""Tests de l'organe de la phase 3 de l'EPIC #20250 (`fix_epic_refs.py`).

Le contrat verifie ici est triple :

- le **retrait** de la clause de coordination est **chirurgical** (le reste de
  la cellule d'en-tete est byte-identique) ;
- la **couture** du retrait se **nettoie** quand il ne reste que de la
  ponctuation mecanique (familles de refus de l'issue #29034) et l'ecriture
  est **refusee** quand le retrait tronquerait la phrase (controle negatif) ;
- la note de pied est **deposee** en derniere cellule markdown.

Un carnet non canonique (round-trip non byte-identique) est reecrit par
l'ecrivain canonique des organes de ``notebook_tools`` au lieu d'etre refuse.
"""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import fix_epic_refs as fer  # noqa: E402


def _notebook(header: str, tail: str = "## Conclusion\n\nUn bilan.\n") -> dict:
    return {
        "cells": [
            {"cell_type": "markdown", "id": "aaaa0001", "metadata": {}, "source": header},
            {"cell_type": "code", "id": "aaaa0002", "metadata": {}, "source": ["x = 1\n"], "outputs": [], "execution_count": 3},
            {"cell_type": "markdown", "id": "aaaa0003", "metadata": {}, "source": tail},
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _write(path: Path, nb: dict) -> None:
    path.write_bytes((json.dumps(nb, ensure_ascii=False, indent=1) + "\n").encode("utf-8"))


def _canonical(nb: dict) -> bytes:
    return (json.dumps(nb, ensure_ascii=False, indent=1) + "\n").encode("utf-8")


def _decannonise(path: Path) -> None:
    """Changer la forme du fichier sans toucher au contenu des cellules.

    Deux ecarts a la forme canonique : une espace parasite dans une source,
    et l'absence de saut de ligne final. Le second est ce qui distingue
    l'ecrivain canonique (qui termine toujours par un saut de ligne) du
    serialiseur interne (qui reproduit la convention du fichier d'origine).
    """
    raw = path.read_text(encoding="utf-8").replace('"x = 1\\n"', '"x = 1\\n"   ')
    path.write_text(raw.rstrip("\n"), encoding="utf-8")


# --- Le geste de base ------------------------------------------------------


def test_retrait_chirurgical_et_note_de_pied(tmp_path: Path) -> None:
    path = tmp_path / "n.ipynb"
    header = (
        "# Titre\n"
        "Une phrase qui explique.\n"
        "Source: https://example.org/spec#section ; revision a1b2c3d4e5f6.\n"
        "> Port pyz3 du notebook C# [`13_X.ipynb`](../Z3-Linq2Z3/13_X.ipynb) (Microsoft.Z3 brut).\n"
        "EPIC #1206, Prong B."
    )
    _write(path, _notebook(header))
    outcome = fer.apply_one(path, dry_run=False)
    assert "en-tete nettoye (#1206)" in outcome
    nb = json.loads(path.read_text(encoding="utf-8"))
    assert "EPIC" not in "".join(nb["cells"][0]["source"])
    assert "Prong" not in "".join(nb["cells"][0]["source"])
    # Le reste de l'en-tete est intact, y compris phrase, lien, URL et SHA.
    header_after = "".join(nb["cells"][0]["source"])
    assert "# Titre" in header_after
    assert "Une phrase qui explique." in header_after
    assert "Port pyz3 du notebook C#" in header_after
    assert "[`13_X.ipynb`](../Z3-Linq2Z3/13_X.ipynb)" in header_after
    assert "https://example.org/spec#section" in header_after
    assert "a1b2c3d4e5f6" in header_after
    # La note de pied est dans la derniere cellule markdown.
    assert "> Carnet issu de l'EPIC #1206." in "".join(nb["cells"][2]["source"])
    # La cellule de code et ses sorties sont intactes.
    assert nb["cells"][1]["source"] == ["x = 1\n"]
    assert nb["cells"][1]["execution_count"] == 3


def test_refus_sans_modifier_phrase_lien_url_ou_sha_non_couverts(tmp_path: Path) -> None:
    """Une reference EPIC hors forme couverte ne doit pas mutiler le texte."""
    path = tmp_path / "n.ipynb"
    header = (
        "# Titre\n"
        "Une phrase complete avec un [lien](https://example.org/spec#section) "
        "et le SHA a1b2c3d4e5f6.\n"
        "PR #1206."
    )
    _write(path, _notebook(header))
    before = path.read_bytes()

    outcome = fer.apply_one(path, dry_run=False)

    assert outcome == "aucune reference d'EPIC en en-tete"
    assert path.read_bytes() == before
    decoded = path.read_text(encoding="utf-8")
    assert "Une phrase complete" in decoded
    assert "https://example.org/spec#section" in decoded
    assert "a1b2c3d4e5f6" in decoded


def test_parenthese_dont_le_contenu_est_la_clause(tmp_path: Path) -> None:
    """Un groupe parenthese dont le contenu est exactement la clause part avec.

    C'est la forme mesuree sur la serie ArgumentAnalysis :
    « de la convention `fallacy_rules.py` (epic #4960), ». Le retrait emporte
    les parentheses -- sinon il laisserait « () ».
    """
    path = tmp_path / "n.ipynb"
    header = (
        "# Titre\n"
        "| **Rung** | 0-init |\n"
        "\n"
        "Ce carnet suit la convention `fallacy_rules.py` (epic #4960), "
        "et montre le graphe.\n"
    )
    _write(path, _notebook(header))
    outcome = fer.apply_one(path, dry_run=False)
    assert "en-tete nettoye (#4960)" in outcome
    nb = json.loads(path.read_text(encoding="utf-8"))
    header_after = nb["cells"][0]["source"]
    assert "fallacy_rules.py`," in header_after
    assert "()" not in header_after
    assert "EPIC" not in header_after


def test_espace_apres_parenthese_ouverte_nettoye(tmp_path: Path) -> None:
    """« (Epic #2137 Phase 2) » doit devenir « (Phase 2) », pas « ( Phase 2) ».

    L'espace residuel apres la parenthese ouvrante est un artefact du
    retrait : il est nettoye localement, la couture reste surgically.
    """
    path = tmp_path / "n.ipynb"
    header = (
        "# Titre\n"
        "| **Rung** | 0-init (Epic #2137 Phase 2, setup environnement) |\n"
    )
    _write(path, _notebook(header))
    outcome = fer.apply_one(path, dry_run=False)
    assert "en-tete nettoye (#2137)" in outcome
    nb = json.loads(path.read_text(encoding="utf-8"))
    header_after = nb["cells"][0]["source"]
    assert "(Phase 2, setup environnement)" in header_after
    assert "( Phase" not in header_after
    assert "EPIC" not in header_after


def test_structure_de_la_source_preservee(tmp_path: Path) -> None:
    """Le retrait ne re-serialise pas la liste de lignes de la cellule.

    Une cellule dont un element contient un saut de ligne vide (« ## Source\\n\\n… »)
    garderait cette forme si l'outil re-serialisait la source : le diff
    montrerait alors un churn de lignes sans changement de texte.
    """
    path = tmp_path / "n.ipynb"
    nb = _notebook("# Titre\n")
    nb["cells"][0]["source"] = [
        "# Titre\n",
        "\n",
        "## Source\n\nCe carnet s'inscrit dans la serie.",
        " EPIC #1206, Prong B.",
    ]
    _write(path, nb)
    outcome = fer.apply_one(path, dry_run=False)
    assert "en-tete nettoye (#1206)" in outcome
    after = json.loads(path.read_text(encoding="utf-8"))
    source = after["cells"][0]["source"]
    assert len(source) == 4
    assert source[3] == ""


def test_refus_si_parentheses_desequilibrees(tmp_path: Path) -> None:
    """Un retrait qui laisse une parenthese orpheline est refuse."""
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\nBloc ((epic #4677)) de la distillation.\n"
    _write(path, _notebook(header))
    outcome = fer.apply_one(path, dry_run=False)
    assert "refus" in outcome
    assert "epic #4677" in path.read_text(encoding="utf-8")


# --- Famille 1 : residu de ponctuation apres retrait -----------------------


def test_residu_de_ponctuation_nettoye_apres_retrait(tmp_path: Path) -> None:
    """La ponctuation que le retrait laisse pendre se nettoie, elle ne refuse plus.

    Deux formes mesurees sur le corpus (36 en-tetes, issue #29034) :

    - la clause etait la premiere valeur d'un groupe qui en garde d'autres
      (« (Epic #4677, jambe Python-large du planificateur #1206) ») : le
      retrait laisserait « (, jambe ... » ;
    - la clause etait seule sur sa ligne (« (Epic #4677) ») : le retrait
      laisserait une ligne vide de sens.
    """
    path = tmp_path / "n.ipynb"
    nb = _notebook("# Titre\n")
    nb["cells"][0]["source"] = [
        "# Titre\n",
        "Cloture du bloc (Epic #4677, jambe Python-large du planificateur #1206).\n",
        "(Epic #4677)\n",
    ]
    _write(path, nb)
    outcome = fer.apply_one(path, dry_run=False)
    assert "en-tete nettoye (#4677, #4677)" in outcome
    source = json.loads(path.read_text(encoding="utf-8"))["cells"][0]["source"]
    assert source[0] == "# Titre\n"
    assert source[1] == "Cloture du bloc (jambe Python-large du planificateur #1206).\n"
    # La ligne reduite a une parenthese vide ne garde plus de ponctuation.
    assert source[2].strip() == ""
    assert "(" not in source[2] and ")" not in source[2]
    assert "EPIC" not in "".join(source)


def test_separateur_en_fin_de_ligne_emporte_son_espace(tmp_path: Path) -> None:
    """« (#4956), EPIC #3801 Prong B. » -> « (#4956) », sans espace finale.

    Le separateur qui attendait la clause retiree tombe en fin de ligne : il
    s'efface avec l'espace qui le suivait (mesure : la ligne se terminait par
    une espace, que le hook de fin de ligne refuse).
    """
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\n> Marathon parite .NET <-> Python (#4956), EPIC #3801 Prong B.\n"
    _write(path, _notebook(header))
    assert "en-tete nettoye (#3801)" in fer.apply_one(path, dry_run=False)
    header_after = "".join(json.loads(path.read_text(encoding="utf-8"))["cells"][0]["source"])
    assert "> Marathon parite .NET <-> Python (#4956)\n" in header_after
    assert "(#4956) \n" not in header_after


def test_le_point_final_de_la_phrase_est_conserve(tmp_path: Path) -> None:
    """« Grain #16372, Epic #11698. » -> « Grain #16372. ».

    Le point final etait celui de la phrase, pas de la clause : la virgule
    qui precedait la clause le redevient.
    """
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\nPort du research note (Derek Melchin). Grain #16372, Epic #11698.\n"
    _write(path, _notebook(header))
    assert "en-tete nettoye (#11698)" in fer.apply_one(path, dry_run=False)
    header_after = "".join(json.loads(path.read_text(encoding="utf-8"))["cells"][0]["source"])
    assert "Grain #16372.\n" in header_after


# --- Famille 2 : ponctuation orpheline a la couture de deux lignes ---------


def test_ponctuation_orpheline_a_la_couture_nettoyee(tmp_path: Path) -> None:
    """La fermeture restee en tete de ligne remonte en fin de ligne precedente.

    Forme mesuree (Argumentation-08f, 2 en-tetes dans l'issue #29034) :
    « (etape 5 du volet B,\\nEpic #4960) : un port ... » -> la fermeture et le
    separateur remontent, la ligne suivante garde son sujet.
    """
    path = tmp_path / "n.ipynb"
    nb = _notebook("# Titre\n")
    nb["cells"][0]["source"] = [
        "# Titre\n",
        "Le catalogue vient de l'organe (etape 5 du volet B,\n",
        "Epic #4960) : un port deterministe.\n",
    ]
    _write(path, nb)
    assert "en-tete nettoye (#4960)" in fer.apply_one(path, dry_run=False)
    source = json.loads(path.read_text(encoding="utf-8"))["cells"][0]["source"]
    assert len(source) == 3
    assert source[1] == "Le catalogue vient de l'organe (etape 5 du volet B) :\n"
    assert source[2] == "un port deterministe.\n"


def test_fermeture_orpheline_sans_separateur_en_fin_de_ligne_restee_refusee(tmp_path: Path) -> None:
    """Controle negatif de la couture : la ligne precedente n'attend rien.

    « ... volet B\\nEpic #4960) : un port » : la fermeture n'a pas de
    separateur a remplacer -- la remontee inventerait une ponctuation.
    """
    path = tmp_path / "n.ipynb"
    nb = _notebook("# Titre\n")
    nb["cells"][0]["source"] = [
        "# Titre\n",
        "Le catalogue vient de l'organe (etape 5 du volet B\n",
        "Epic #4960) : un port deterministe.\n",
    ]
    _write(path, nb)
    before = path.read_bytes()
    outcome = fer.apply_one(path, dry_run=False)
    assert "refus" in outcome
    assert path.read_bytes() == before


# --- Famille 3 : carnet non canonique --------------------------------------


def test_carnet_non_canonique_ecrit_par_lecrivain_canonique(tmp_path: Path) -> None:
    """Un carnet non canonique est reecrit par ``notebook_helpers.write_notebook``.

    Avant l'issue #29034, le round-trip non byte-identique etait un refus : le
    carnet restait hors d'atteinte de l'organe. Il est desormais ecrit comme
    les autres organes de ``notebook_tools`` l'ecrivent.
    """
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\n> Port. EPIC #1206, Prong B."
    _write(path, _notebook(header))
    _decannonise(path)
    assert not fer.analyse(path)["canonical"]

    outcome = fer.apply_one(path, dry_run=False)

    assert "en-tete nettoye (#1206)" in outcome
    assert "byte-identique" not in outcome
    nb = json.loads(path.read_text(encoding="utf-8"))
    assert "EPIC #1206" not in "".join(nb["cells"][0]["source"])
    assert "> Carnet issu de l'EPIC #1206." in "".join(nb["cells"][2]["source"])
    # Le fichier est desormais canonique : la forme de l'ecrivain canonique.
    assert path.read_bytes() == _canonical(nb)


def test_carnet_non_canonique_dont_le_retrait_tronquerait_est_refuse(tmp_path: Path) -> None:
    """Controle negatif de la famille 3 : l'ecrivain canonique ne passe pas
    outre le refus de tronquer une phrase."""
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\nLe driver de l'Epic #1454 entraine un DT.\n"
    _write(path, _notebook(header))
    _decannonise(path)
    before = path.read_bytes()
    outcome = fer.apply_one(path, dry_run=False)
    assert "refus" in outcome
    assert path.read_bytes() == before


def test_scan_et_apply_saccordent_sur_un_carnet_non_canonique(tmp_path: Path) -> None:
    """Le scan annonce « repariable » la ou l'application ecrit : le decompte
    avant/apres d'une fournee garde un sens."""
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\n> Port. EPIC #1206, Prong B."
    _write(path, _notebook(header))
    _decannonise(path)
    info = fer.analyse(path)
    assert info["refs"] == ["1206"]
    assert info["refused"] is None
    assert "en-tete nettoye (#1206)" in fer.apply_one(path, dry_run=True)


def test_le_scan_compte_un_carnet_non_canonique_comme_reparable(tmp_path: Path,
                                                                capsys) -> None:
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\n> Port. EPIC #1206, Prong B."
    _write(path, _notebook(header))
    _decannonise(path)

    rc = fer.main(["--scan", str(tmp_path)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "repairables : 1" in out
    assert "(refuses) : 0" in out


# --- Controle negatif : un retrait qui tronque est toujours refuse ---------

_TRUNCATING = [
    # (en-tete, motif attendu dans le refus)
    ("# Titre\n\nLe driver de l'Epic #1454 entraine un DT.\n",
     fer.REFUS_WORD_JOIN),
    ("# Titre\n\nExtrait de Maupassant -- dataset demo pour l'epic #1028.\n",
     fer.REFUS_GOVERNED),
    ("# Titre\n\nau sens de l'EPIC #11703 : le lake formalise l'apprentissage.\n",
     fer.REFUS_GOVERNED),
    ("# Titre\n\n**Serie QuantConnect / Python -- volet P3 de l'EPIC #19306.**\n",
     fer.REFUS_GOVERNED),
    ("# Titre\n\n**Parent** : Epic #15475 (toolkit multi-instrument ICT).\n",
     fer.REFUS_LABEL),
    ("# Titre\n\nl'[Epic #16774](https://example.org/16774), jointure avec la suite.\n",
     fer.REFUS_EMPTY_LINK),
]


@pytest.mark.parametrize("header, motif", _TRUNCATING,
                         ids=["entre-deux-mots", "complement-fin-de-ligne",
                              "complement-deux-points", "complement-emphase",
                              "valeur-d-etiquette", "lien-vide"])
def test_refus_si_le_retrait_tronquerait_la_phrase(tmp_path: Path, header: str,
                                                   motif: str) -> None:
    """Controle negatif de la famille 1 : la ponctuation se nettoie, le sens
    ne s'invente pas."""
    path = tmp_path / "n.ipynb"
    _write(path, _notebook(header))
    before = path.read_bytes()
    info = fer.analyse(path)
    assert info["refs"]
    assert motif in (info["refused"] or "")
    outcome = fer.apply_one(path, dry_run=False)
    assert outcome == info["refused"]
    assert path.read_bytes() == before


def test_refus_si_la_clause_etait_le_sujet_de_la_phrase(tmp_path: Path) -> None:
    """Controle negatif de la famille 2 : la clause en tete de ligne etait le
    sujet (« L'Epic #1151 a ouvert ... »)."""
    path = tmp_path / "n.ipynb"
    nb = _notebook("# Titre\n")
    nb["cells"][0]["source"] = [
        "# Titre\n",
        "Le catalogue vient de l'organe (etape 5 du volet B,\n",
        "Epic #4960 a ouvert 5 noix moins celebres de Conway.\n",
    ]
    _write(path, nb)
    before = path.read_bytes()
    info = fer.analyse(path)
    assert fer.REFUS_HEAD in (info["refused"] or "")
    assert fer.apply_one(path, dry_run=False) == info["refused"]
    assert path.read_bytes() == before


# --- Predicat unique et controles de destination ---------------------------


def test_scan_signale_les_refus_sans_ecrire(tmp_path: Path) -> None:
    path = tmp_path / "n.ipynb"
    header = "# Titre\n\nLe driver de l'Epic #1454 entraine un DT.\n"
    _write(path, _notebook(header))
    before = path.read_bytes()
    info = fer.analyse(path)
    assert info["refs"] == ["1454"]
    assert info["refused"]
    assert path.read_bytes() == before


def test_scan_et_apply_refusent_le_meme_reference_non_couverte(tmp_path: Path) -> None:
    """Une reference citee mais non retirable est refusee par les deux portes.

    L'en-tete porte la reference coupee sur deux elements de la source
    (['Intro. EP', 'IC #1206.']) : le scan la voyait ('EPIC #1206' sur le texte
    joint), mais aucune clause n'est retirable element par element -- et
    l'application repondait « aucune reference d'EPIC en en-tete » sans que le
    scan le sache.
    """
    path = tmp_path / "n.ipynb"
    nb = _notebook("# Titre\n")
    nb["cells"][0]["source"] = ["Intro. EP", "IC #1206."]
    _write(path, nb)

    info = fer.analyse(path)
    assert info["refs"] == ["1206"]
    assert info["refused"]
    outcome = fer.apply_one(path, dry_run=True)
    assert outcome == info["refused"]
    assert "non couverte" in outcome
    # Le carnet n'a pas ete touche.
    assert "IC #1206." in path.read_text(encoding="utf-8")


def test_scan_et_apply_refusent_le_meme_carnet_a_une_seule_cellule_markdown(tmp_path: Path) -> None:
    """Un carnet d'une seule cellule markdown n'a pas de pied distinct.

    Ces deux controles de DESTINATION vivaient dans `apply_one` : le scan
    annoncait « repariable » la ou l'application refusait d'ecrire. Ils sont
    desormais dans `_plan`, donc les deux portes rendent le MEME motif.
    """
    path = tmp_path / "n.ipynb"
    nb = {
        "cells": [{"cell_type": "markdown", "id": "aaaa0001", "metadata": {},
                   "source": "# Titre\n\nEPIC #1206."}],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    _write(path, nb)

    info = fer.analyse(path)
    assert info["refs"] == ["1206"]
    assert info["refused"]
    outcome = fer.apply_one(path, dry_run=True)
    assert outcome == info["refused"]
    assert "une seule cellule markdown" in outcome
    # Le carnet n'a pas ete touche.
    assert "EPIC #1206." in path.read_text(encoding="utf-8")


def test_scan_et_apply_refusent_le_meme_carnet_a_note_de_pied_deja_presente(tmp_path: Path) -> None:
    """Une note de pied deja deposee rend le carnet non eligible.

    Deuxieme forme du meme residu : le scan annoncait « repariable » la ou
    l'application refusait d'ecrire une seconde fois.
    """
    path = tmp_path / "n.ipynb"
    nb = _notebook("# Titre\n\nEPIC #1206.\n",
                   tail="> Carnet issu de l'EPIC #1206.\n")
    _write(path, nb)

    info = fer.analyse(path)
    assert info["refs"] == ["1206"]
    assert info["refused"]
    outcome = fer.apply_one(path, dry_run=True)
    assert outcome == info["refused"]
    assert "note de pied deja presente" in outcome
    # Le carnet n'a pas ete touche : une seule note de pied.
    assert path.read_text(encoding="utf-8").count("Carnet issu de l'EPIC") == 1


# --- Lecture des carnets : fichiers suivis et carnets illisibles -----------


def _git(*args: str, cwd: Path) -> None:
    subprocess.run(
        ["git", "-c", "user.name=t", "-c", "user.email=t@example.org", *args],
        cwd=str(cwd), check=True, capture_output=True,
    )


@pytest.fixture
def worktree(tmp_path: Path) -> Path:
    """Une copie de travail git : un carnet suivi, deux fichiers non suivis.

    - ``suivi.ipynb`` : suivi, en-tete reparable ;
    - ``casse.ipynb`` : non suivi et non JSON (le constat de l'issue #29034 :
      un tel fichier avortait le census en ``JSONDecodeError``) ;
    - ``oublie.ipynb`` : non suivi mais valide, avec un en-tete reparable.
    """
    if shutil.which("git") is None:
        pytest.skip("git absent : le filtre des fichiers suivis n'est pas testable")
    root = tmp_path / "copie"
    root.mkdir()
    _write(root / "suivi.ipynb", _notebook("# Titre\n\nEPIC #1206, Prong B.\n"))
    _git("init", "-q", cwd=root)
    _git("add", "suivi.ipynb", cwd=root)
    _git("commit", "-q", "-m", "init", cwd=root)
    (root / "casse.ipynb").write_text("{ pas du json", encoding="utf-8")
    _write(root / "oublie.ipynb", _notebook("# Titre\n\nEPIC #1206, Prong B.\n"))
    return root


def test_le_scan_n_avorte_pas_sur_un_carnet_invalide_non_suivi(worktree: Path,
                                                              capsys) -> None:
    """Critere d'acceptation : ``--scan`` finit sans traceback sur une copie
    de travail qui porte un ``.ipynb`` invalide non suivi."""
    rc = fer.main(["--scan", str(worktree)])
    out = capsys.readouterr().out
    assert rc == 0
    assert "suivi.ipynb : en-tete cite #1206" in out
    assert "repairables : 1" in out
    assert "illisibles (ignores) : 0" in out


def test_le_scan_ne_lit_que_les_fichiers_suivis(worktree: Path, capsys) -> None:
    """Defaut : seuls les carnets suivis entrent dans le census."""
    fer.main(["--scan", str(worktree)])
    out = capsys.readouterr().out
    assert "oublie.ipynb" not in out
    assert "casse.ipynb" not in out


def test_disk_rend_le_parcours_du_disque_et_signale_l_illisible(worktree: Path,
                                                                capsys) -> None:
    """``--disk`` lit tout le disque ; l'illisible est compte, jamais fatal."""
    rc = fer.main(["--scan", str(worktree), "--disk"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "oublie.ipynb : en-tete cite #1206" in out
    assert "casse.ipynb : ILLISIBLE (" in out
    assert "JSONDecodeError" in out
    assert "repairables : 2" in out
    assert "illisibles (ignores) : 1" in out


def test_le_scan_n_ecrit_rien(worktree: Path) -> None:
    """``--scan`` mesure : aucun octet du dossier ne bouge, y compris sur
    ``--disk``."""
    before = {p.name: p.read_bytes() for p in sorted(worktree.glob("*.ipynb"))}
    fer.main(["--scan", str(worktree), "--disk"])
    after = {p.name: p.read_bytes() for p in sorted(worktree.glob("*.ipynb"))}
    assert after == before
    assert "EPIC #1206" in after["suivi.ipynb"].decode("utf-8")


def test_apply_ignore_un_carnet_illisible_sans_le_toucher(worktree: Path,
                                                          capsys) -> None:
    rc = fer.main(["--apply", str(worktree / "casse.ipynb")])
    out = capsys.readouterr().out
    assert rc == 0
    assert "ILLISIBLE" in out
    assert "carnet illisible (" in fer.apply_one(worktree / "casse.ipynb", dry_run=False)
    assert (worktree / "casse.ipynb").read_text(encoding="utf-8") == "{ pas du json"


def test_apply_repare_les_carnets_suivis(worktree: Path) -> None:
    rc = fer.main(["--apply", str(worktree)])
    assert rc == 0
    suivi = json.loads((worktree / "suivi.ipynb").read_text(encoding="utf-8"))
    assert "EPIC" not in "".join(suivi["cells"][0]["source"])
    assert "> Carnet issu de l'EPIC #1206." in "".join(suivi["cells"][2]["source"])
    # Le carnet non suivi n'a pas ete touche.
    oublie = (worktree / "oublie.ipynb").read_text(encoding="utf-8")
    assert "EPIC #1206, Prong B." in oublie
