# -*- coding: utf-8 -*-
"""Tests du garde d'ancrage des cellules de densite.

Les deux premiers tests sont les **controles positifs** : un garde qui ne peut
pas echouer ne prouve rien quand il rend vert.
"""
import base64
import json
import sys

import pytest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_density_anchor import (  # noqa: E402
    MIN_OUTPUT_BYTES,
    REPO_ROOT,
    BodyNotServed,
    audit,
    decode_payload,
    load_cells_local,
    main,
    output_size,
    repo_relative,
    self_test,
)


def md(text):
    return {"cell_type": "markdown", "source": [text]}


def code(text, out_text=None):
    cell = {"cell_type": "code", "source": [text], "outputs": [], "execution_count": 1}
    if out_text is not None:
        cell["outputs"] = [{"output_type": "stream", "text": [out_text]}]
    return cell


# --- controles positifs : le garde DOIT mordre ---------------------------------

def test_mord_sur_lecture_ancree_sur_stub_sans_output():
    cells = [code("# TODO : votre code ici\npass"),
             md("### Lecture du resultat\nOn observe une convergence nette.")]
    findings = audit(cells, base_cells=[])
    assert len(findings) == 1
    assert findings[0]["anchor"] == 0
    assert findings[0]["stub"] is True
    assert "stub" in findings[0]["reason"]


def test_mord_sur_stub_a_output_residuel():
    cells = [code("# TODO : completer\nprint('a faire')", out_text="a faire\n"),
             md("### Interpretation\nLe score atteint 0.94.")]
    findings = audit(cells, base_cells=[])
    assert len(findings) == 1
    assert 0 < findings[0]["output_bytes"] < MIN_OUTPUT_BYTES


def test_mord_sur_lecture_sans_aucune_cellule_de_code_amont():
    findings = audit([md("### Lecture du resultat\nvoir plus haut.")], base_cells=[])
    assert len(findings) == 1
    assert findings[0]["anchor"] is None


# --- verts legitimes -----------------------------------------------------------

def test_vert_quand_l_ancre_porte_un_vrai_output():
    cells = [code("print(score)", out_text="x" * (MIN_OUTPUT_BYTES + 50)),
             md("### Lecture du resultat\nLe score atteint 0.94.")]
    assert audit(cells, base_cells=[]) == []


def test_vert_sur_un_stub_sans_cellule_de_lecture():
    """Un stub non commente est normal : c'est un exercice."""
    cells = [code("# TODO : votre code ici\npass"),
             md("## Exercice 2\nCompleter la fonction ci-dessus.")]
    assert audit(cells, base_cells=[]) == []


def test_ignore_les_cellules_deja_presentes_dans_la_base():
    """Le verdict est borne au diff : une lecture preexistante n'est pas jugee."""
    lecture = "### Lecture du resultat\nconvergence nette."
    cells = [code("# TODO\npass"), md(lecture)]
    assert audit(cells, base_cells=[md(lecture)]) == []


def test_ancre_saute_les_markdown_intercales():
    cells = [code("print(x)", out_text="y" * 400),
             md("Transition sans lecture."),
             md("### Interpretation\nLe resultat est stable.")]
    assert audit(cells, base_cells=[]) == []


def test_output_size_compte_les_donnees_riches():
    cell = {"cell_type": "code", "source": [""],
            "outputs": [{"output_type": "display_data",
                         "data": {"image/png": "iVBOR" + "A" * 300}}]}
    assert output_size(cell) > MIN_OUTPUT_BYTES


def test_notebook_sans_cellule_de_lecture_est_vert():
    cells = [code("import numpy", out_text="ok"), md("## Titre")]
    assert audit(cells, base_cells=[]) == []


def test_serialisation_json_du_verdict():
    cells = [code("# TODO\npass"), md("### Lecture du resultat\nfoo.")]
    json.dumps(audit(cells, base_cells=[]))


# --- corps non servi : le defaut reproduit sur #16613 (notebook de 6,1 Mo) ------

def _payload(cells, sha="abc123"):
    body = json.dumps({"cells": cells}).encode("utf-8")
    return {"sha": sha, "content": base64.b64encode(body).decode("ascii")}


def test_decode_payload_lit_un_corps_normal():
    assert decode_payload(_payload([md("titre")])) == [md("titre")]


def test_decode_payload_signale_le_corps_vide_et_rend_le_sha():
    """Controle positif : au-dela de 1 Mo, contents rend 200 avec content vide.

    Avant ce garde, le `json.loads` de la ligne suivante levait un
    `JSONDecodeError` opaque et tuait le mode --pr au premier gros notebook.
    """
    with pytest.raises(BodyNotServed) as exc:
        decode_payload({"sha": "deadbeef", "content": "", "encoding": "none"})
    assert str(exc.value) == "deadbeef"


def test_decode_payload_tolere_le_base64_multiligne_de_l_api_blobs():
    """L'API git/blobs rend son base64 decoupe en lignes ; contents non."""
    body = json.dumps({"cells": [md("x")]}).encode("utf-8")
    wrapped = base64.encodebytes(body).decode("ascii")  # decoupe en lignes
    assert chr(10) in wrapped
    assert decode_payload({"sha": "s", "content": wrapped}) == [md("x")]


def test_decode_payload_sans_sha_rend_une_chaine_vide():
    """Sans sha, le rattrapage par l'API blobs est impossible : le code appelant
    doit pouvoir le distinguer d'un sha valide."""
    with pytest.raises(BodyNotServed) as exc:
        decode_payload({"content": ""})
    assert str(exc.value) == ""


# --- mode --base : le cliquet de la voie rapide (#32037) ------------------------

def test_repo_relative_ramene_un_chemin_absolu_sous_la_racine():
    sous = REPO_ROOT / "scripts" / "notebook_tools" / "carnet_test.ipynb"
    assert repo_relative(str(sous)) == "scripts/notebook_tools/carnet_test.ipynb"


def test_repo_relative_laisse_un_chemin_hors_racine_tel_quel():
    assert repo_relative("/quelque/part/ailleurs/x.ipynb") == \
        "/quelque/part/ailleurs/x.ipynb"


def test_load_cells_local_rend_none_sur_un_fichier_qui_n_est_pas_un_carnet():
    # HEAD est un ref valide ; le fichier existe mais n'est pas du JSON de carnet.
    assert load_cells_local(
        "HEAD", "scripts/notebook_tools/check_density_anchor.py") is None


def test_load_cells_local_rend_none_sur_un_ref_inexistant():
    assert load_cells_local("refs/heads/ref-inexistante-32037", "x.ipynb") is None


def test_cli_base_mode_juge_tout_un_carnet_neuf(tmp_path, capsys):
    """Un carnet absent de la base -> base vide -> toutes ses cellules sont des
    ajouts : une lecture non ancree est jugee (rc 1)."""
    nb = tmp_path / "neuf.ipynb"
    nb.write_text(json.dumps({"cells": [
        {"cell_type": "code", "source": ["# TODO\npass"], "outputs": [],
         "execution_count": 1},
        {"cell_type": "markdown",
         "source": ["### Lecture du resultat\nOn observe une convergence."]},
    ]}), encoding="utf-8")
    rc = main(["--base", "HEAD", "--json", str(nb)])
    assert rc == 1
    sortie = json.loads(capsys.readouterr().out)
    assert sortie["results"][0]["findings"]


def test_cli_base_mode_vert_sur_un_carnet_sans_lecture(tmp_path, capsys):
    nb = tmp_path / "propre.ipynb"
    nb.write_text(json.dumps({"cells": [
        {"cell_type": "code", "source": ["print(1)"],
         "outputs": [{"output_type": "stream", "text": ["1"]}],
         "execution_count": 1},
    ]}), encoding="utf-8")
    assert main(["--base", "HEAD", "--json", str(nb)]) == 0


def test_self_test_du_cliquet_passe():
    assert self_test() == 0
