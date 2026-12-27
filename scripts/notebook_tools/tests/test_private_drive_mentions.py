"""Tests de `private_drive_mentions.py` (#34209).

Deux risques à tenir : manquer une mention (la table serait incomplète) et
abîmer une phrase ou un carnet au retrait. Chaque forme retirable a son
témoin, chaque refus aussi.
"""

from __future__ import annotations

import csv
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import private_drive_mentions as organ  # noqa: E402

RACINE = "G:\\Mon Drive\\MyIA\\IA\\Bibliographie IA\\"
FICHIER = "AI\\2020 - Balandat et al - BoTorch (arXiv 1910.06403).pdf"
CHEMIN = RACINE + FICHIER


@pytest.mark.parametrize("ligne", [
    f"Copie : `{CHEMIN}`",
    f'lien [copie](<{CHEMIN}>) ensuite',
    f"copie ({CHEMIN}) ensuite",
    f"chemin nu {CHEMIN} ensuite",
    f'Path("{CHEMIN}")',
    f'Path("/mnt/g/Mon Drive/MyIA/audit/x.csv")',
    "`Mon Drive\\\\MyIA\\\\IA\\\\Bibliographie IA\\\\AI\\\\x.pdf`",
])
def test_mention_is_found(ligne):
    assert len(organ.find_mentions(ligne)) == 1


def test_bare_and_linked_paths_keep_parentheses_of_the_file_name():
    for ligne in (f"voir {CHEMIN} ensuite", f"[copie]({CHEMIN}) ensuite"):
        (mention,) = organ.find_mentions(ligne)
        assert mention.chemin.endswith("(arXiv 1910.06403).pdf")


def test_reader_own_drive_is_not_a_private_path():
    assert organ.find_mentions("/content/drive/Mon Drive/colab/data.csv") == []


def test_identifier_inside_the_path_does_not_count_as_public_address():
    ligne = f"Balandat et al. Copie archivée : `{CHEMIN}`."
    assert organ.public_addresses(ligne) == []
    assert organ.retire_line(ligne) == (ligne, "sans adresse publique")


ADRESSE = "Balandat et al., NeurIPS 2020, arXiv:1910.06403."


@pytest.mark.parametrize("ajout, forme", [
    (f" Copie archivée : `{CHEMIN}`.", "clause"),
    (f" Archive : `{CHEMIN}` (sha8 `428E23E8`).", "clause"),
    (f" Copie archivée dans le gisement partagé : `{CHEMIN}`.", "clause"),
    (f" Bibliothèque canonique privée : `{CHEMIN}` (SHA-256 `c0ae7668...ee6653`).", "clause"),
    (f" Copie déposée au gisement : `{CHEMIN}` (hors dépôt).", "clause"),
    (f" `{CHEMIN}`", "clause"),
    (f" (`{CHEMIN}`)", "parenthese"),
    (f" — [copie archivée]({CHEMIN})", "lien"),
])
def test_retired_forms_leave_the_reference(ajout, forme):
    nouvelle, obtenue = organ.retire_line(ADRESSE + ajout)
    assert obtenue == forme
    assert nouvelle.rstrip(".") == ADRESSE.rstrip(".")


def test_clause_between_two_sentences():
    ligne = f"Voir https://x.org/a.pdf. Copie : `{CHEMIN}`. Lu en entier."
    assert organ.retire_line(ligne)[0] == "Voir https://x.org/a.pdf. Lu en entier."


@pytest.mark.parametrize("avant, attendu", [
    ("Titre, arXiv:1910.06403", "Titre, arXiv:1910.06403. Suite."),
    ("Titre, arXiv:1910.06403.", "Titre, arXiv:1910.06403. Suite."),
])
def test_dash_clause_keeps_exactly_one_period(avant, attendu):
    ligne = f"{avant} — copie archivée : `{CHEMIN}`. Suite."
    assert organ.retire_line(ligne)[0] == attendu


def test_line_that_only_held_the_path_and_its_url_is_kept():
    ligne = f"- <https://x.org/a.pdf>. Copie : `{CHEMIN}`."
    assert organ.retire_line(ligne)[0] == "- <https://x.org/a.pdf>."


@pytest.mark.parametrize("ligne", [
    # une parenthèse qui commenterait le chemin disparu
    f"{ADRESSE} Copie : `{CHEMIN}` (31 pages, identité vérifiée).",
    # le chemin est au milieu d'une phrase
    f"{ADRESSE} La copie `{CHEMIN}` a été relue.",
    # cellule de tableau
    f"| {ADRESSE} | `{CHEMIN}` |",
    # deux mentions dont une non reconnue : rien ne change
    f"{ADRESSE} Copie : `{CHEMIN}`. Voir `{CHEMIN}` aussi.",
])
def test_unrecognised_forms_are_left_to_hand(ligne):
    assert organ.retire_line(ligne) == (ligne, "à la main")


def _notebook(*cellules) -> dict:
    cells = []
    for i, (nature, source) in enumerate(cellules):
        cellule = {"cell_type": nature, "id": f"c{i}", "metadata": {},
                   "source": source.splitlines(keepends=True)}
        if nature == "code":
            cellule.update(execution_count=1, outputs=[
                {"name": "stdout", "output_type": "stream", "text": [source]}])
        cells.append(cellule)
    return {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


LIGNE = f"{ADRESSE} Copie archivée : `{CHEMIN}`.\n"


@pytest.fixture
def carnet(tmp_path: Path) -> Path:
    chemin = tmp_path / "carnet.ipynb"
    texte = json.dumps(_notebook(("markdown", "# Titre\n" + LIGNE + "Fin."),
                                 ("code", LIGNE)), indent=1, ensure_ascii=False)
    # Indentation irrégulière d'une clé, comme en portent des carnets du dépôt.
    chemin.write_bytes((texte.replace('   "id": "c1"', '    "id": "c1"') + "\n")
                       .encode("utf-8"))
    return chemin


def test_apply_changes_only_the_markdown_line(carnet: Path):
    avant = carnet.read_bytes().decode("utf-8").split("\n")
    changements, refus = organ.retire_notebook(carnet, apply=True)
    apres = carnet.read_bytes().decode("utf-8").split("\n")
    assert refus == "" and len(changements) == 1
    assert len(avant) == len(apres)
    assert [b for a, b in zip(avant, apres) if a != b] == [f'    "{ADRESSE}\\n",']
    code = json.loads("\n".join(apres))["cells"][1]
    assert CHEMIN in "".join(code["source"]) and CHEMIN in "".join(code["outputs"][0]["text"])


def test_dry_run_writes_nothing(carnet: Path):
    avant = carnet.read_bytes()
    changements, _ = organ.retire_notebook(carnet, apply=False)
    assert len(changements) == 1 and carnet.read_bytes() == avant


def test_address_that_would_leave_with_the_link_blocks_the_retirement():
    ligne = f"- [copie de https://x.org/a]({CHEMIN})"
    assert organ.retire_line(ligne) == (ligne, "sans adresse publique")


def test_rewrite_refuses_when_a_cell_cannot_be_located():
    nb = json.dumps(_notebook(("markdown", "A"))).replace('"source"', '"sourc\\u0065"')
    assert organ.rewrite_sources(nb, {0: ["B"]}) is None


def test_table_rows_and_readable_reference(carnet: Path, tmp_path: Path):
    lignes = organ.collect_rows(carnet, "a/carnet.ipynb")
    # markdown, source de code, sortie
    assert [l["nature"] for l in lignes] == ["markdown", "code", "sortie"]
    organ.enrich(lignes, {}, None, 0)
    sortie = tmp_path / "table.csv"
    organ.write_table(lignes, sortie)
    with open(sortie, encoding="utf-8-sig", newline="") as flux:
        lue = list(csv.DictReader(flux))
    assert lue[0]["carnet"] == "a/carnet.ipynb"
    assert lue[0]["chemin_gisement"] == FICHIER.replace("\\", "/")
    assert lue[0]["reference"] == "Balandat et al (2020), « BoTorch », arXiv:1910.06403"
    assert lue[0]["identifiant"] == "sûr"
    assert lue[0]["retrait"] == "clause"
    assert lue[1]["retrait"] == "hors markdown"


@pytest.mark.parametrize("premiere, suite", [
    (f"`{RACINE}AI\\2023", "- Park - Agents (arXiv 2304.03442).pdf`."),
    (f"([copie archivée]({RACINE}AI\\2023", "- Park - Agents (arXiv 2304.03442).pdf), lue."),
    (f"`{RACINE}AI\\", "2023 - Park - Agents (arXiv 2304.03442).pdf`."),
])
def test_wrapped_path_is_recorded_whole_and_left_to_hand(tmp_path, premiere, suite):
    chemin = tmp_path / "c.ipynb"
    chemin.write_text(json.dumps(_notebook(
        ("markdown", f"{ADRESSE} {premiere}\n{suite}"))), encoding="utf-8")
    (ligne,) = organ.collect_rows(chemin, "c.ipynb")
    assert ligne["chemin_gisement"] == "AI/2023 - Park - Agents (arXiv 2304.03442).pdf"
    assert ligne["retrait"] == "à la main"
    assert organ.retire_notebook(chemin, apply=False) == ([], "")


def test_closed_path_never_absorbs_the_next_line():
    lignes = [f"Copie : `{CHEMIN}`", "suite de la prose."]
    assert organ.unwrap(lignes, 0) == lignes[0]


def test_first_page_identifier_is_flagged_and_never_merged_with_sure_ones():
    ligne = {"auteur": "A", "annee": "2020", "titre": "T"}
    sur = {"type_id": "doi", "id": "10.1/a", "source": "nom_fichier"}
    page = {"type_id": "doi", "id": "10.1/b", "source": "premiere_page"}
    assert organ.readable_reference(ligne, [sur, page]) == (
        "A (2020), « T », DOI 10.1/a", "sûr")
    assert organ.readable_reference(ligne, [page])[1] == "première page, à confirmer"
    assert organ.readable_reference(ligne, []) == ("A (2020), « T »", "aucun identifiant")


def test_table_is_refused_inside_the_repository(tmp_path: Path):
    with pytest.raises(SystemExit):
        organ.main(["--repo", str(tmp_path), "--out", str(tmp_path / "t.csv")])
