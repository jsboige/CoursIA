#!/usr/bin/env python3
"""Tests pour scripts/sudoku/core/provenance.py -- la provenance des corpus
herites de la serie Sudoku.

Couvre :
- les **epingles** : les trois corpus herites du depot sont conformes a ce que
  `PROVENANCES` declare (nombre de grilles, octets, empreinte du fichier,
  empreinte du contenu) ;
- la **decomposition** d'`Easy51` : une grille isolee, puis le bloc de
  cinquante grilles de Project Euler 96, et rien d'autre ;
- le **temoignage negatif** : un chiffre change, deux lignes echangees, une
  ligne ajoutee, une notation changee -- chaque cas est **nomme** par l'ecart
  qu'il produit, et un cas qui n'a rien change n'en produit aucun ;
- la **lecture des sources** : les formats d'amont (une grille par ligne,
  `Grid NN` plus neuf rangees, neuf rangees plus `========`) sont lus sans se
  confondre, et un fichier mal forme est refuse ;
- la **comparaison amont** : grille a grille, dans l'ordre, insensible a la
  notation et aux fins de ligne ;
- la **parite des organes** : l'empreinte du fichier est celle de
  `path_profile.fingerprint` et celle publiee au paragraphe 10.2 du document
  de pre-enregistrement, et les corpus herites sont ceux que nomme
  `corpus.py` ;
- la **prose** du dossier `Puzzles/PROVENANCE.md` : elle cite les memes
  empreintes que le code, elle ne peut pas en deriver.

Import direct par chemin (comme les tests voisins) pour contourner le
core/__init__.py qui force-importe torch : ces tests restent sans numpy,
sauf celui qui verifie la parite avec `corpus.py`.
"""

import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
CORE_DIR = HERE.parent / "core"
RACINE = HERE.parents[2]
PUZZLE_DIR = RACINE / "MyIA.AI.Notebooks" / "Sudoku" / "Puzzles"
DOSSIER = RACINE / "docs" / "research" / "sudoku-frontiere-inference-pre-enregistrement.md"


def _load_core(name: str):
    """Charge `scripts/sudoku/core/<name>.py` par chemin de fichier.

    Le nom nu ne suffit pas dans la suite complete : des que `scripts/` est sur
    `sys.path`, un homonyme peut resoudre ailleurs, et `sys.modules` conserve
    la premiere resolution pour tout le processus.
    """
    path = CORE_DIR / (name + ".py")
    spec = importlib.util.spec_from_file_location("_sudoku_core_" + name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


provenance = _load_core("provenance")

EASY51 = provenance.PROVENANCES["Sudoku_Easy51.txt"]
HARDEST = provenance.PROVENANCES["Sudoku_hardest.txt"]
TOP95 = provenance.PROVENANCES["Sudoku_top95.txt"]

#: Les trois corpus herites, dans l'ordre de `corpus.py`.
HERITES = ("Sudoku_Easy51.txt", "Sudoku_hardest.txt", "Sudoku_top95.txt")


def _grilles_depot(nom: str) -> list[str]:
    """Grilles d'un corpus du depot, dans l'ordre de lecture."""
    return provenance.lire(PUZZLE_DIR / nom)[0]


def _ecrire(tmp_path: Path, nom: str, lignes: list[str], fin: str = "\n") -> Path:
    chemin = tmp_path / nom
    chemin.write_bytes((fin.join(lignes) + fin).encode("ascii"))
    return chemin


def _changer(grille: str, position: int) -> str:
    """Remplace le chiffre a `position` par un autre."""
    return grille[:position] + ("0" if grille[position] != "0" else "1") + grille[position + 1 :]


# --------------------------------------------------------------------------
# Epingles
# --------------------------------------------------------------------------


def test_les_trois_corpus_herites_sont_conformes():
    """Les trois corpus herites du depot correspondent a leurs epingles."""
    ecarts = provenance.audit(PUZZLE_DIR)
    assert set(ecarts) == set(HERITES)
    fautes = {fichier: notes for fichier, notes in ecarts.items() if notes}
    assert fautes == {}


def test_les_empreintes_publiees_au_paragraphe_10_2_sont_les_epingles():
    """L'empreinte epinglee est celle publiee au paragraphe 10.2 du document."""
    texte = DOSSIER.read_text(encoding="utf-8")
    publie = dict(
        re.findall(r"^- `(Sudoku_\w+\.txt)` : `([0-9a-f]{64})`", texte, re.MULTILINE)
    )
    assert set(HERITES) <= set(publie)
    for fichier in HERITES:
        assert provenance.PROVENANCES[fichier].empreinte == publie[fichier]


def test_les_corpus_herites_sont_ceux_de_corpus_py():
    """La liste des corpus herites est celle de `corpus.py` (source unique)."""
    pytest.importorskip("numpy")
    assert provenance.corpus_herites() == HERITES


def test_empreinte_fichier_egale_la_fonction_de_path_profile():
    """L'empreinte du fichier est celle de `path_profile.fingerprint`."""
    serie = RACINE / "MyIA.AI.Notebooks" / "Sudoku" / "scripts" / "path_profile.py"
    spec = importlib.util.spec_from_file_location("_test_path_profile", serie)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    entree = (PUZZLE_DIR / "Sudoku_top95.txt").read_bytes()
    for brut in (b"", b"a\r\nb\r\n", b"une grille\n", entree):
        assert provenance.empreinte_fichier(brut) == module.fingerprint(brut)


def test_le_repertoire_par_defaut_est_celui_de_corpus_py():
    """Le repertoire par defaut est celui que nomme `corpus.py`."""
    pytest.importorskip("numpy")
    assert provenance.repertoire_des_puzzles() == PUZZLE_DIR


# --------------------------------------------------------------------------
# Decomposition d'Easy51
# --------------------------------------------------------------------------


def test_easy51_se_decompose_en_une_grille_puis_le_bloc_euler():
    """`Easy51` = une grille isolee (indice 0), puis cinquante grilles d'Euler."""
    grilles = _grilles_depot("Sudoku_Easy51.txt")
    assert len(grilles) == EASY51.nb_grilles
    couverture: list[int] = []
    for segment in EASY51.segments:
        tranche = segment.parmi(grilles)
        assert tranche == grilles[segment.indices.start : segment.indices.stop]
        assert len(tranche) == len(segment.indices)
        assert provenance.empreinte_bloc(tranche) == segment.empreinte
        couverture.extend(segment.indices)
    assert couverture == list(range(EASY51.nb_grilles))


def test_le_bloc_euler_est_celui_du_probleme_96():
    """Les cinquante grilles du bloc sont celles du probleme 96 (ordre inchange).

    La premiere grille du bloc est `Grid 01` du fichier de Project Euler, dont
    la solution unique est connue ; elle est reprise telle quelle, sans
    dependance a un reseau.
    """
    grilles = _grilles_depot("Sudoku_Easy51.txt")
    bloc = grilles[1:51]
    assert bloc[0] == (
        "003020600900305001001806400008102900700000008006708200002609500800203009005010300"
    )
    assert provenance.empreinte_bloc(bloc) == EASY51.segments[1].empreinte


def test_le_contenu_ne_depend_pas_de_la_notation():
    """Le point et le zero sont la meme grille : le contenu est identique."""
    point = "85...24..72......9..4.........1.7..23.5...9...4...........8..7..17..........36.4."
    zero = point.replace(".", "0")
    assert provenance.normalise(point) == zero
    assert provenance.empreinte_bloc([point]) == provenance.empreinte_bloc([zero])


# --------------------------------------------------------------------------
# Temoignage negatif
# --------------------------------------------------------------------------


def test_un_chiffre_change_dans_la_grille_isolee_est_nomme(tmp_path):
    """Un chiffre change hors du bloc Euler : seul le segment isolee est nomme."""
    lignes = _grilles_depot("Sudoku_Easy51.txt")
    lignes[0] = _changer(lignes[0], 0)
    chemin = _ecrire(tmp_path, "Sudoku_Easy51.txt", lignes)
    ecarts = provenance.verifier(chemin, EASY51)
    assert ecarts
    assert any("segment 'grille isolee' non conforme" in note for note in ecarts)
    assert any("empreinte du fichier" in note for note in ecarts)
    assert not any("bloc Project Euler 96" in note for note in ecarts)


def test_un_chiffre_change_dans_le_bloc_euler_est_nomme(tmp_path):
    """Un chiffre change dans le bloc Euler : seul ce segment est nomme."""
    lignes = _grilles_depot("Sudoku_Easy51.txt")
    lignes[5] = _changer(lignes[5], 40)
    chemin = _ecrire(tmp_path, "Sudoku_Easy51.txt", lignes)
    ecarts = provenance.verifier(chemin, EASY51)
    assert ecarts
    assert any("segment 'bloc Project Euler 96' non conforme" in note for note in ecarts)
    assert not any("segment 'grille isolee' non conforme" in note for note in ecarts)


def test_deux_lignes_echangees_sont_nommees(tmp_path):
    """Deux lignes echangees : le contenu change, la grille isolee non."""
    lignes = _grilles_depot("Sudoku_Easy51.txt")
    lignes[3], lignes[4] = lignes[4], lignes[3]
    chemin = _ecrire(tmp_path, "Sudoku_Easy51.txt", lignes)
    ecarts = provenance.verifier(chemin, EASY51)
    assert any("empreinte du contenu" in note for note in ecarts)
    assert any("segment 'bloc Project Euler 96' non conforme" in note for note in ecarts)
    assert not any("segment 'grille isolee' non conforme" in note for note in ecarts)


def test_une_ligne_ajoutee_est_nommee(tmp_path):
    """Une grille de plus : le compte s'ecarte."""
    lignes = _grilles_depot("Sudoku_Easy51.txt")
    chemin = _ecrire(tmp_path, "Sudoku_Easy51.txt", lignes + [lignes[0]])
    ecarts = provenance.verifier(chemin, EASY51)
    assert any("52 grilles" in note for note in ecarts)


def test_une_notation_changee_est_nommee_sans_toucher_au_contenu(tmp_path):
    """`hardest` passe en notation `0` : les octets changent, le contenu non."""
    lignes = [grille.replace(".", "0") for grille in _grilles_depot("Sudoku_hardest.txt")]
    chemin = _ecrire(tmp_path, "Sudoku_hardest.txt", lignes)
    ecarts = provenance.verifier(chemin, HARDEST)
    assert any("empreinte du fichier" in note for note in ecarts)
    assert not any("empreinte du contenu" in note for note in ecarts)


def test_un_fichier_crlf_est_conforme(tmp_path):
    """Le meme contenu en CRLF : l'empreinte canonique est la meme."""
    lignes = _grilles_depot("Sudoku_hardest.txt")
    chemin = _ecrire(tmp_path, "Sudoku_hardest.txt", lignes, fin="\r\n")
    assert provenance.verifier(chemin, HARDEST) == []


def test_un_fichier_absent_est_nomme(tmp_path):
    """Un corpus manquant est un ecart, pas une exception."""
    ecarts = provenance.verifier(tmp_path / "Sudoku_top95.txt", TOP95)
    assert ecarts == ["Sudoku_top95.txt : fichier absent"]


# --------------------------------------------------------------------------
# Lecture des sources
# --------------------------------------------------------------------------


def test_les_formats_amont_sont_lus_sans_se_confondre(tmp_path):
    """Les quatre formats se lisent, et rendent la meme grille."""
    grille = _grilles_depot("Sudoku_Easy51.txt")[1]
    rangees = [grille[i : i + 9] for i in range(0, 81, 9)]
    euler = _ecrire(tmp_path, "euler.txt", ["Grid 01"] + rangees)
    norvig = _ecrire(tmp_path, "norvig.txt", rangees + ["========"])
    rangees_seules = _ecrire(tmp_path, "rangees.txt", rangees)
    lignes = _ecrire(tmp_path, "lignes.txt", [grille])
    assert provenance.lire(euler) == ([grille], provenance.EULER)
    assert provenance.lire(norvig) == ([grille], provenance.NORVIG)
    assert provenance.lire(rangees_seules) == ([grille], provenance.RANGEES)
    assert provenance.lire(lignes) == ([grille], provenance.LIGNES)


def test_un_format_melange_est_refuse(tmp_path):
    """Un marqueur de format dans un fichier une-grille-par-ligne est refuse."""
    chemin = _ecrire(tmp_path, "melange.txt", ["Grid 01", _grilles_depot("Sudoku_Easy51.txt")[1]])
    with pytest.raises(ValueError):
        provenance.lire(chemin)


def test_un_en_tete_sans_grille_est_refuse(tmp_path):
    """Un en-tete suivi d'un autre en-tete ne cache pas une grille manquante."""
    chemin = _ecrire(tmp_path, "vide.txt", ["Grid 01", "Grid 02"])
    with pytest.raises(ValueError):
        provenance.lire(chemin)


def test_une_grille_incomplete_est_refusee(tmp_path):
    """Huit rangees ne font pas une grille."""
    grille = _grilles_depot("Sudoku_Easy51.txt")[1]
    rangees = [grille[i : i + 9] for i in range(0, 81, 9)]
    chemin = _ecrire(tmp_path, "court.txt", ["Grid 01"] + rangees[:8])
    with pytest.raises(ValueError):
        provenance.lire(chemin)


def test_la_marque_de_fin_de_fichier_dos_est_toleree(tmp_path):
    """Le `Ctrl-Z` final de la copie magictour ne fait pas perdre une grille."""
    grille = _grilles_depot("Sudoku_Easy51.txt")[1]
    chemin = tmp_path / "dos.txt"
    chemin.write_bytes((grille + "\n\x1a").encode("ascii"))
    assert provenance.lire(chemin) == ([grille], provenance.LIGNES)


# --------------------------------------------------------------------------
# Comparaison amont
# --------------------------------------------------------------------------


def _fichier_euler(grilles: list[str], tmp_path: Path, nom: str = "euler.txt") -> Path:
    """Ecrit des grilles dans le format du fichier de Project Euler (CRLF)."""
    lignes: list[str] = []
    for i, grille in enumerate(grilles, start=1):
        lignes.append(f"Grid {i:02d}")
        lignes.extend(grille[j : j + 9] for j in range(0, 81, 9))
    return _ecrire(tmp_path, nom, lignes, fin="\r\n")


def test_la_comparaison_amont_ignore_notation_et_fins_de_ligne(tmp_path):
    """Le bloc Euler se compare a sa copie amont, CRLF et `Grid NN` compris."""
    bloc = _grilles_depot("Sudoku_Easy51.txt")[1:51]
    amont = _fichier_euler(bloc, tmp_path)
    resultat = provenance.comparer_amont(PUZZLE_DIR, "easy51", "euler96", amont)
    assert resultat["identique"] is True
    assert resultat["nb_local"] == 50
    assert resultat["nb_amont"] == 50
    assert resultat["format_amont"] == provenance.EULER


def test_une_copie_amont_reordonnee_est_nommee(tmp_path):
    """Deux grilles echangees en amont : l'ecart nomme l'indice."""
    bloc = _grilles_depot("Sudoku_Easy51.txt")[1:51]
    permute = list(bloc)
    permute[7], permute[8] = permute[8], permute[7]
    amont = _fichier_euler(permute, tmp_path)
    resultat = provenance.comparer_amont(PUZZLE_DIR, "easy51", "euler96", amont)
    assert resultat["identique"] is False
    assert resultat["nb_ecarts"] == 2
    assert resultat["premiers_ecarts"][0]["indice"] == 7


def test_une_copie_amont_incomplete_est_nommee(tmp_path):
    """Une copie amont a moitie est un ecart, pas une identite."""
    bloc = _grilles_depot("Sudoku_Easy51.txt")[1:51]
    amont = _fichier_euler(bloc[:10], tmp_path)
    resultat = provenance.comparer_amont(PUZZLE_DIR, "easy51", "euler96", amont)
    assert resultat["identique"] is False
    assert resultat["nb_amont"] == 10


# --------------------------------------------------------------------------
# Entree de commande
# --------------------------------------------------------------------------


def _cli(*arguments: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(CORE_DIR / "provenance.py"), *arguments],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )


def test_le_cli_audite_le_depot_et_sort_en_zero():
    """L'audit du depot passe, et la sortie machine dit `conforme`."""
    resultat = _cli("--json", "--repertoire", str(PUZZLE_DIR))
    assert resultat.returncode == 0, resultat.stderr
    rapport = json.loads(resultat.stdout)
    assert rapport["conforme"] is True
    assert set(rapport["corpora"]) == set(HERITES)


def test_le_cli_signale_un_ecart_et_sort_en_un(tmp_path):
    """Une copie alteree est signalee, et le code de sortie vaut 1."""
    for nom in HERITES:
        (tmp_path / nom).write_bytes((PUZZLE_DIR / nom).read_bytes())
    lignes = _grilles_depot("Sudoku_Easy51.txt")
    lignes[0] = _changer(lignes[0], 0)
    (tmp_path / "Sudoku_Easy51.txt").write_bytes(("\n".join(lignes) + "\n").encode("ascii"))
    resultat = _cli("--json", "--repertoire", str(tmp_path))
    assert resultat.returncode == 1
    rapport = json.loads(resultat.stdout)
    assert rapport["conforme"] is False
    assert rapport["corpora"]["Sudoku_Easy51.txt"]["ecarts"]


def test_le_cli_texte_nomme_les_ecarts(tmp_path):
    """En texte, l'ecart est nomme fichier par fichier."""
    (tmp_path / "Sudoku_Easy51.txt").write_bytes(b"pas une grille\n")
    resultat = _cli("--repertoire", str(tmp_path))
    assert resultat.returncode == 1
    assert "NON CONFORME" in resultat.stdout


# --------------------------------------------------------------------------
# La prose du dossier
# --------------------------------------------------------------------------


def test_la_prose_du_dossier_cite_les_empreintes_epinglees():
    """`Puzzles/PROVENANCE.md` cite les memes empreintes que le code."""
    prose = (PUZZLE_DIR / "PROVENANCE.md").read_text(encoding="utf-8")
    for fichier, corpus in provenance.PROVENANCES.items():
        assert fichier in prose
        assert corpus.empreinte in prose
        assert corpus.contenu in prose
        for segment in corpus.segments:
            assert segment.empreinte in prose
