#!/usr/bin/env python3
"""Tests de `scripts/lean/lean_gametheory_lakes.py` (#24183).

Jeux de données construits : les tests ne dépendent pas de l'état de l'arbre.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]


def _load_module():
    path = REPO_ROOT / "scripts" / "lean" / "lean_gametheory_lakes.py"
    spec = importlib.util.spec_from_file_location("lean_gametheory_lakes", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["lean_gametheory_lakes"] = module
    spec.loader.exec_module(module)
    return module


mod = _load_module()


def _nb(path: str, code: str = "", markdown: str = "", lean: bool = False):
    return mod.Notebook(path, lean, code, markdown)


def _page(*rows: str, newline: str = "\n") -> str:
    lines = ["# Titre", "", mod.SECTION_HEADING, "", "Une phrase.", "",
             mod.TABLE_HEADER, mod.TABLE_SEPARATOR, *rows, "", "## Suite", ""]
    return newline.join(lines)


HUB = mod.Lake("hub_lean", ("Alpha", "Beta"))
SOLO = mod.Lake("Sous/solo_lean", ("Solo",))


def test_parse_row_lit_les_lakes_et_le_module():
    row = mod.parse_row("| `Sous/a_lean`, `b_lean` (module Alpha) | p | 01 | a \\| b |")
    assert row.lakes == ("a_lean", "b_lean")
    assert row.module == "Alpha"
    assert row.why == "a \\| b"


@pytest.mark.parametrize("line", ["| a | b | c |", "| a | b | c | d | e |",
                                  "| a | b | c | d"])
def test_parse_row_refuse_une_ligne_illisible(line):
    with pytest.raises(ValueError):
        mod.parse_row(line)


def test_consumes_import_du_module():
    nb = _nb("x.ipynb", code='source = """import Alpha.Sous"""')
    assert mod.consumes(nb, ("hub_lean",), "Alpha", set())
    assert not mod.consumes(nb, ("hub_lean",), "Beta", set())


def test_consumes_lake_entier_par_import_d_une_bibliotheque():
    nb = _nb("x.ipynb", code="import Solo\n")
    assert mod.consumes(nb, ("solo_lean",), None, {"Solo"})


def test_consumes_exige_lake_et_module_ensemble():
    nb = _nb("x.ipynb", code='lake = "hub_lean"  # voir Alpha')
    assert mod.consumes(nb, ("hub_lean",), "Alpha", set())
    assert not mod.consumes(nb, ("hub_lean",), "Beta", set())


def test_la_prose_ne_compte_que_pour_un_kernel_lean():
    prose = "Voir `solo_lean`."
    assert mod.consumes(_nb("x.ipynb", markdown=prose, lean=True),
                        ("solo_lean",), None, set())
    assert not mod.consumes(_nb("x.ipynb", markdown=prose),
                            ("solo_lean",), None, set())


def test_le_nom_de_lake_se_lit_en_mot_entier():
    nb = _nb("x.ipynb", code='"hub_lean_ext"')
    assert not mod.consumes(nb, ("hub_lean",), None, set())


def test_format_notebooks_ecrit_la_famille_une_fois():
    paths = ["Coalitions/Coop-05-b.ipynb", "Coalitions/Coop-04-a.ipynb",
             "GameTheory-17d-x.ipynb", "GameTheory-02b-y.ipynb",
             "Dynamics/Dynamics-02-z.ipynb"]
    assert mod.format_notebooks(paths) == "02b, 17d, Coalitions 04, 05, Dynamics 02"


def test_format_notebooks_hors_dossier_et_vide():
    assert mod.format_notebooks(["MultiAgentRL-02-x.ipynb"]) == "MultiAgentRL 02"
    assert mod.format_notebooks([]) == mod.NO_NOTEBOOK


def test_lake_et_module_manquants_sont_ajoutes():
    rows = [mod.parse_row("| `hub_lean` (module Alpha) | prouve | 99 | raison |")]
    expected, report = mod.build_rows(rows, [HUB, SOLO], [])
    assert report["ajouts"] == ["`Sous/solo_lean`", "`hub_lean` (module Beta)"]
    assert report["a_rediger"] == report["ajouts"]
    assert expected[0].render() == (
        "| `hub_lean` (module Alpha) | prouve | — | raison |")


def test_une_ligne_lake_entier_couvre_toutes_les_bibliotheques():
    rows = [mod.parse_row("| `hub_lean` | prouve | — | raison |")]
    _, report = mod.build_rows(rows, [HUB], [])
    assert report["ajouts"] == []


def test_les_lignes_perimees_sont_marquees_et_conservees():
    rows = [
        mod.parse_row("| `hub_lean` | prouve | — | raison |"),
        mod.parse_row("| `parti_lean` | ancien | 07 | histoire |"),
        mod.parse_row("| `hub_lean` (module Gamma) | ancien | 08 | histoire |"),
    ]
    expected, report = mod.build_rows(rows, [HUB], [])
    assert [item.split(" -- ")[0] for item in report["retraits"]] == [
        "`parti_lean`", "`hub_lean` (module Gamma)"]
    assert [(row.lake_cell, row.proves, row.why) for row in expected[1:]] == [
        (row.lake_cell, row.proves, row.why) for row in rows[1:]]
    assert expected[1].notebooks == mod.STALE % "lake absent : parti_lean"
    assert "module absent" in expected[2].notebooks
    again, _ = mod.build_rows(expected, [HUB], [])
    assert again == expected


def test_listed_keys_est_l_inverse_du_format():
    paths = ["Coalitions/Coop-05-b.ipynb", "Coalitions/Coop-04-a.ipynb",
             "GameTheory-17d-x.ipynb", "Dynamics/Dynamics-02-z.ipynb",
             "Libre.ipynb"]
    keys = mod.listed_keys(mod.format_notebooks(paths))
    assert sorted(keys) == sorted(mod._label_key(path) for path in paths)
    assert mod.listed_keys(mod.NO_NOTEBOOK) == []
    assert mod.listed_keys("") == []


def test_un_renvoi_en_prose_deja_liste_est_conserve():
    rows = [mod.parse_row("| `Sous/solo_lean` | prouve | 07, 09 | raison |")]
    notebooks = [
        _nb("GameTheory-07-x.ipynb", markdown="Formalisé dans `solo_lean/`."),
        _nb("GameTheory-08-y.ipynb", markdown="Voir aussi `solo_lean/`."),
        _nb("GameTheory-09-z.ipynb", markdown="Aucun renvoi."),
    ]
    expected, report = mod.build_rows(rows, [SOLO], notebooks)
    assert expected[0].notebooks == "07"
    assert report["carnets_retires"] == ["`Sous/solo_lean` -- 09"]


def test_une_entree_sans_carnet_est_retiree_et_nommee():
    rows = [mod.parse_row(
        "| `Sous/solo_lean` | prouve | Coalitions 04, 05 | raison |")]
    notebooks = [_nb("Coalitions/Coop-05-b.ipynb", code="import Solo")]
    expected, report = mod.build_rows(rows, [SOLO], notebooks)
    assert expected[0].notebooks == "Coalitions 05"
    assert report["carnets_retires"] == ["`Sous/solo_lean` -- Coalitions 04"]


def test_deux_lakes_de_meme_nom_sont_refuses():
    with pytest.raises(ValueError):
        mod.build_rows([], [mod.Lake("a/x", ()), mod.Lake("b/x", ())], [])


@pytest.mark.parametrize("newline", ["\n", "\r\n"])
def test_regenerate_est_idempotent_et_garde_les_fins_de_ligne(newline):
    text = _page("| `Sous/solo_lean` | prouve | 00 | raison |", newline=newline)
    notebooks = [_nb("GameTheory-03-x.ipynb", code="import Solo")]
    first, report = mod.regenerate(text, [SOLO], notebooks)
    assert len(report["modifiees"]) == 1
    assert "| `Sous/solo_lean` | prouve | 03 | raison |" in first
    assert first == text.replace("| 00 |", "| 03 |")
    second, report = mod.regenerate(first, [SOLO], notebooks)
    assert second == first
    assert report["modifiees"] == []


@pytest.mark.parametrize("text", [
    "# Rien\n",
    mod.SECTION_HEADING + "\n\n### Autre\n\n" + mod.TABLE_HEADER + "\n",
    mod.SECTION_HEADING + "\n\n| Autre | table |\n|---|---|\n",
])
def test_table_introuvable(text):
    with pytest.raises(ValueError):
        mod.table_bounds(text.split("\n"))


def test_collect_lakes_garde_le_lake_epingle_et_ignore_dot_lake(monkeypatch):
    prefix = mod.SERIES_PREFIX
    monkeypatch.setattr(mod, "_git_paths", lambda *patterns: [
        prefix + "SocialChoice/social_choice_lean_peters/lakefile.lean",
        prefix + "hub_lean/.lake/packages/dep/lakefile.lean",
    ])
    monkeypatch.setattr(mod, "libs_of_lakefile", lambda path: ["PetersTour"])
    assert mod.collect_lakes() == [
        mod.Lake("SocialChoice/social_choice_lean_peters", ("PetersTour",))]


@pytest.mark.parametrize("collector", [mod.collect_lakes, mod.collect_notebooks])
def test_une_collecte_vide_est_une_mesure_impossible(monkeypatch, collector):
    monkeypatch.setattr(mod, "_git_paths", lambda *patterns: [])
    with pytest.raises(mod.MesureIndisponible):
        collector()


def _install(monkeypatch, tmp_path, text: str) -> Path:
    page = tmp_path / "README.md"
    page.write_bytes(text.encode("utf-8"))
    monkeypatch.setattr(mod, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(mod, "PAGE", page)
    monkeypatch.setattr(mod, "collect_lakes", lambda: [SOLO])
    monkeypatch.setattr(mod, "collect_notebooks",
                        lambda: [_nb("GameTheory-03-x.ipynb", code="import Solo")])
    return page


def test_check_puis_write_puis_check(monkeypatch, tmp_path, capsys):
    page = _install(monkeypatch, tmp_path,
                    _page("| `Sous/solo_lean` | prouve | 00 | raison |"))
    assert mod.main(["--check"]) == 1
    assert mod.main(["--write"]) == 0
    assert "| 03 |" in page.read_text(encoding="utf-8")
    assert mod.main(["--check"]) == 0
    assert "conforme" in capsys.readouterr().out


def test_apres_write_les_lignes_a_traiter_ne_bloquent_pas(
        monkeypatch, tmp_path, capsys):
    page = _install(monkeypatch, tmp_path,
                    _page("| `parti_lean` | ancien | 07 | histoire |"))
    assert mod.main(["--write"]) == 0
    assert mod.main(["--check"]) == 0
    out = capsys.readouterr().out
    assert "lignes périmées : `parti_lean`" in out
    assert "colonnes à rédiger : `Sous/solo_lean`" in out
    assert "| ancien |" in page.read_text(encoding="utf-8")


def test_une_page_sans_table_est_une_mesure_impossible(monkeypatch, tmp_path):
    _install(monkeypatch, tmp_path, "# Rien\n")
    assert mod.main(["--check"]) == mod.UNMEASURABLE_RC
    assert mod.main(["--json"]) == mod.UNMEASURABLE_RC
