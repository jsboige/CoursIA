"""Image de l'arbre : la legende compte le journal, le cadre suit l'arbre."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

Image = pytest.importorskip("PIL.Image")

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gource"))
import legender_arbre as legende  # noqa: E402

PYTHON, RUST = legende.COULEURS["Python"], legende.COULEURS["Rust"]
JOURNAL = f"""1|x|A|Search/a.ipynb|{PYTHON}
1|x|A|Search/b.ipynb|{PYTHON}
2|x|A|Search/a-rust.ipynb|{RUST}
3|x|M|Search/a.ipynb|{PYTHON}
4|x|D|Search/b.ipynb|{PYTHON}
4|x|A|README.md|3E4440
"""


def _trame(boite=(400, 300, 499, 399)):
    image = Image.new("RGB", (1000, 800), legende.FOND)
    if boite:
        image.paste((79, 191, 124), (boite[0], boite[1], boite[2] + 1, boite[3] + 1))
    return image


def test_comptes_vivants_seulement():
    assert legende.comptes_du_journal(JOURNAL) == {"Python": 1, "Rust": 1}


def test_cadre_suit_l_arbre_et_reste_dans_l_image():
    assert legende.cadre_de_l_arbre(_trame(), marge=20) == (380, 280, 520, 420)
    assert legende.cadre_de_l_arbre(_trame((0, 0, 999, 10)), marge=20) == (0, 0, 1000, 31)


def test_halo_du_fond_ignore():
    image = _trame()
    image.paste(tuple(c + 20 for c in legende.FOND), (0, 0, 50, 50))
    assert legende.cadre_de_l_arbre(image, marge=0) == (400, 300, 500, 400)


def test_trame_vide_refusee():
    with pytest.raises(ValueError, match="trame vide"):
        legende.cadre_de_l_arbre(_trame(None), marge=5)


def test_image_complete(tmp_path):
    (tmp_path / "j.log").write_text(JOURNAL, encoding="utf-8")
    _trame().save(tmp_path / "t.png")
    sortie = tmp_path / "arbre.jpg"
    code = legende.main(
        ["--journal", str(tmp_path / "j.log"), "--trame", str(tmp_path / "t.png"), "--out", str(sortie)]
    )
    assert code == 0
    with Image.open(sortie) as image:
        assert image.width == 1600
        pastilles = [image.getpixel((60, 62 + 50 * rang)) for rang in range(3)]
    attendues = [tuple(bytes.fromhex(legende.COULEURS[nom])) for nom in ("Python", "Rust")]
    for lue, attendue in zip(pastilles, attendues):
        assert max(abs(a - b) for a, b in zip(lue, attendue)) < 20
    assert max(pastilles[2]) < 60, "une troisieme ligne de legende pour un langage absent"
