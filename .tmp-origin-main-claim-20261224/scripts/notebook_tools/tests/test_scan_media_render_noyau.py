"""Sorties RÉELLES d'un noyau Python pour scan_media_render.py (#30546).

Les carnets de `fixtures/scan_media_render_noyau/` ont été exécutés par un
noyau ipykernel (CPU, sans réseau) : chaque cellule de sortie est celle que
Jupyter émet, pas une sortie synthétique. Le test couvre en particulier le cas
où une URI de données n'apparaît que dans la représentation `text/plain` d'un
`execute_result` : elle ne doit compter aucun média.

Régénération (cellules sources conservées dans chaque carnet) : exécuter
chaque carnet avec nbclient ou papermill sous un noyau python3, puis
l'enregistrer dans le même dossier. Les sorties ne sont jamais éditées à la main.

Ce fichier est distinct de `test_scan_media_render.py`, qui porte les
témoins synthétiques existants et reste inchangé.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_media_render import scan_notebook  # noqa: E402

REPO = Path(__file__).resolve().parents[3]
FIXTURES = Path(__file__).resolve().parent / "fixtures" / "scan_media_render_noyau"


def _scan(nom):
    return scan_notebook(FIXTURES / f"{nom}.ipynb", REPO)


def _sorties(nom):
    nb = json.loads((FIXTURES / f"{nom}.ipynb").read_text(encoding="utf-8"))
    return [out for cell in nb["cells"] for out in cell.get("outputs", [])]


# Témoin de fixture : chaque carnet garde la forme de sortie qu'il prétend couvrir.
# Si une régénération change la forme, le test rougit avant le scanner.
@pytest.mark.parametrize(
    "nom, type_sortie, cles",
    [
        ("texte_seul_expression_finale", "execute_result", ["text/plain"]),
        ("texte_seul_print", "stream", None),
        ("html_et_texte_meme_uri", "execute_result", ["text/html", "text/plain"]),
        ("image_natif_display", "display_data", ["image/png", "text/plain"]),
        ("image_natif_expression_finale", "execute_result", ["image/png", "text/plain"]),
        ("html_markdown_meme_uri", "execute_result", ["text/html", "text/markdown", "text/plain"]),
    ],
)
def test_fixture_garde_la_forme_de_sortie_du_noyau(nom, type_sortie, cles):
    sorties = _sorties(nom)
    assert [o["output_type"] for o in sorties] == [type_sortie]
    if cles is not None:
        assert sorted(sorties[0]["data"].keys()) == sorted(cles)


def test_uri_en_text_plain_seul_ne_compte_aucun_media():
    """Expression finale = URI en chaîne : sortie text/plain seule -> pas de média."""
    res = _scan("texte_seul_expression_finale")
    assert res.scan_error is None
    assert res.primitive_calls == ["Image("]
    assert res.data_uris == {}
    assert res.mimes_separated == {}
    assert res.verdict() == "NO_MEDIA_RENDERED"


def test_uri_envoyee_par_print_ne_compte_aucun_media():
    """print(uri) : flux stdout, pas un execute_result -> NO_MEDIA_RENDERED."""
    res = _scan("texte_seul_print")
    assert res.data_uris == {}
    assert res.mimes_separated == {}
    assert res.verdict() == "NO_MEDIA_RENDERED"


def test_meme_uri_en_html_et_texte_compte_une_fois():
    """Même PNG dans text/html et text/plain du même résultat : une seule image."""
    res = _scan("html_et_texte_meme_uri")
    assert res.data_uris == {"image": 1}
    assert res.verdict() == "MEDIA_RENDERED"


def test_meme_uri_en_html_et_markdown_compte_une_fois():
    """Deux représentations non textuelles portent la même URI : une seule image.

    Ce cas exerce le dédoublonnage par résultat, que le filtre `text/plain`
    ne couvre pas (le filtre écarte seulement la représentation texte).
    """
    res = _scan("html_markdown_meme_uri")
    assert res.data_uris == {"image": 1}
    assert res.verdict() == "MEDIA_RENDERED"


def test_affichage_natif_png_reste_compte_en_mime_separe():
    res = _scan("image_natif_display")
    assert res.mimes_separated == {"image/png": 1}
    assert res.data_uris == {}
    assert res.verdict() == "MEDIA_RENDERED"


def test_objet_image_en_expression_finale_reste_compte_en_mime_separe():
    res = _scan("image_natif_expression_finale")
    assert res.mimes_separated == {"image/png": 1}
    assert res.verdict() == "MEDIA_RENDERED"
