"""Tests for check_factor_graph_default_labels.py -- #30139, axe << noeuds nommes >>.

Pins the discriminating design of the ratchet: only compiler-generated names
(`vbool59`, `vdouble[]48[doc]`) are counted, author names (`variance2`,
`volume3`) are silent, an output carrying BOTH SVG representations counts one
figure, and the verdict compares base vs head instead of measuring an
absolute (equal and decreasing counts are green, an increase fails, an ADDED
notebook is judged against an empty base). The logic under test is the pure
`default_labels` / `count_default_labels` / `evaluate` -- no git, no kernel.
"""
import html
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from check_factor_graph_default_labels import (  # noqa: E402
    DEFAULT_LABEL_RE,
    count_default_labels,
    default_labels,
    evaluate,
    labels_in_svg,
)

SCRIPT = Path(__file__).resolve().parent.parent / "check_factor_graph_default_labels.py"


def svg(*labels):
    body = "".join(
        '<text x="1" y="1">%s</text>' % html.escape(label) for label in labels)
    return '<svg xmlns="http://www.w3.org/2000/svg">%s</svg>' % body


def notebook(*svgs, extra_outputs=()):
    outputs = [
        {"output_type": "display_data", "data": {"image/svg+xml": text}}
        for text in svgs
    ] + list(extra_outputs)
    return {"cells": [{"cell_type": "code", "id": "c1", "outputs": outputs}],
            "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def test_compiler_names_are_detected():
    text = svg("vbool12", "vdouble24", "vint23", "vDiscrete2",
               "vdouble[]48[doc]", "vdouble[]1[vint[]0[index2]]")
    assert default_labels(text) == [
        "vbool12", "vdouble24", "vint23", "vDiscrete2",
        "vdouble[]48[doc]", "vdouble[]1[vint[]0[index2]]",
    ]


def test_author_names_are_silent():
    # Mesure fondatrice : 11 noms d'auteur reels ou plausibles, aucun compte.
    text = svg("dureeDemain", "Gaussian", "0,5", "bruits[composante]",
               "variance2", "volume3", "vMax", "v2", "P1_devant_P2",
               "Gamma(5,114, 0,01585)[mean=0,08106]", "tempsSousLeSeuil")
    assert default_labels(text) == []


def test_regex_keeps_the_measured_shapes():
    # Formes relevees dans les figures du depot (issue #30139) : chacune passe,
    # et le suffixe d'indice compose passe aussi.
    for label in ("vdouble13", "vbool1", "vDiscrete3",
                  "vGaussian59", "vdouble[]2[index2]", "vdouble[]48[doc]"):
        assert DEFAULT_LABEL_RE.match(label), label


def test_both_representations_count_once():
    figure = svg("vbool1")
    nb = {"cells": [{"cell_type": "code", "outputs": [{
        "output_type": "display_data",
        "data": {"image/svg+xml": figure, "text/html": "<div>%s</div>" % figure},
    }]}]}
    assert count_default_labels(nb) == {
        "figures": 1, "labels": 1, "offenders": ["vbool1"]}


def test_html_only_figure_is_read():
    nb = {"cells": [{"cell_type": "code", "outputs": [{
        "output_type": "display_data",
        "data": {"text/html": "<div>%s</div>" % svg("vdouble7")},
    }]}]}
    assert count_default_labels(nb)["labels"] == 1


def test_non_svg_outputs_are_silent():
    nb = notebook(extra_outputs=[
        {"output_type": "stream", "text": "vbool12\n"},
        {"output_type": "display_data", "data": {"text/html": "<table><tr><td>vbool12</td></tr></table>"}},
        {"output_type": "display_data", "data": {"image/png": "iVBORw0KGgo="}},
    ])
    assert count_default_labels(nb) == {"figures": 0, "labels": 0, "offenders": []}


def test_increase_fails():
    verdict = evaluate("nb.ipynb", notebook(svg("vbool1")),
                       notebook(svg("vbool1", "vbool2")))
    assert verdict["finding"] and verdict["delta"] == 1
    assert verdict["head"]["offenders"] == ["vbool1", "vbool2"]


def test_equal_or_decreasing_passes():
    assert not evaluate("a.ipynb", notebook(svg("vbool1", "vbool2")),
                        notebook(svg("vbool1", "vbool2")))["finding"]
    assert not evaluate("b.ipynb", notebook(svg("vbool1", "vbool2", "vbool3")),
                        notebook(svg("vbool1")))["finding"]
    # Une figure retiree de la tete ne cree pas de finding.
    assert not evaluate("c.ipynb", notebook(svg("vbool1")), notebook())["finding"]


def test_added_notebook_is_judged():
    verdict = evaluate("neuf.ipynb", None, notebook(svg("vbool1")))
    assert verdict["finding"] and verdict["base"]["labels"] == 0
    # Un carnet ajoute SANS defaut reste vert.
    assert not evaluate("neuf2.ipynb", None, notebook(svg("dureeDemain")))["finding"]


def test_unreadable_inputs_are_empty_not_crashing():
    assert count_default_labels(None)["labels"] == 0
    assert count_default_labels({"cells": []})["labels"] == 0
    assert labels_in_svg("<svg><text> </text></svg>") == []


def test_self_test_passes():
    done = subprocess.run([sys.executable, str(SCRIPT), "--self-test"],
                          capture_output=True, text=True,
                          encoding="utf-8", errors="replace", timeout=120)
    assert done.returncode == 0, done.stderr
    assert "self-test ok" in done.stdout


def _wire_gate(monkeypatch, changed, store, renames=None):
    """Branche `main` sur des lectures fabriquees : pas de git, meme cablage."""
    import check_factor_graph_default_labels as organ
    monkeypatch.setattr(organ, "resolve_base", lambda ref: "BASE")
    monkeypatch.setattr(organ, "renamed_notebooks", lambda base: renames or {})
    monkeypatch.setattr(organ, "changed_notebooks", lambda base: list(changed))
    monkeypatch.setattr(organ, "read_notebook_at",
                        lambda ref, path: store.get((ref, path)))
    return organ


def test_gate_reads_a_renamed_notebook_at_its_old_path(monkeypatch, capsys):
    # Un renommage sinon passe pour un AJOUT (base vide) et rougirait a tort
    # sur des libelles preexistants : la base est lue a l'ancien chemin.
    organ = _wire_gate(
        monkeypatch, changed=["new.ipynb"],
        renames={"new.ipynb": "old.ipynb"},
        store={("BASE", "old.ipynb"): notebook(svg("vbool1", "vbool2")),
               (None, "new.ipynb"): notebook(svg("dureeDemain"))})
    assert organ.main(["origin/main"]) == 0
    assert "2 -> 0" in capsys.readouterr().out


def test_gate_fails_and_reports_the_added_notebook(monkeypatch, capsys):
    organ = _wire_gate(
        monkeypatch, changed=["added.ipynb"],
        store={(None, "added.ipynb"): notebook(svg("vbool1"))})
    assert organ.main(["origin/main", "--json"]) == 1
    out = capsys.readouterr().out
    assert '"regressed": [' in out and "added.ipynb" in out
    assert '"delta": 1' in out


def test_census_line_has_no_verdict():
    import check_factor_graph_default_labels as organ
    line = organ._format_census([
        {"path": "b.ipynb", "labels": 1, "figures": 1, "offenders": []},
        {"path": "a.ipynb", "labels": 3, "figures": 2, "offenders": ["vbool1", "vbool2"]},
    ])
    assert "[ok]" not in line and "FAIL" not in line
    # Tri par compte decroissant : la liste de travail se lit par en haut.
    assert line.splitlines()[0].startswith("  a.ipynb: 3 libelle(s) dans 2 figure(s)")
    assert "formes : vbool1, vbool2" in line
