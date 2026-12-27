#!/usr/bin/env python3
"""Tests pour ``scripts/translation/generate_localized_repo.py`` (Epic #29530, fille 2).

Construit un mini-hub temporaire (marqueur ``MyIA.AI.Notebooks/``,
``translations/PERIMETER.md``, deux CSV, quelques carnets) et vérifie :

1. Rendu effectif : carnet entierement traduit -> ``<nom>_en.ipynb`` ecrit dans
   la cible, au meme chemin relatif, markdown traduit et code copie.
2. Traductions manquantes : le carnet est **saute** avec le motif
   ``missing_translation`` et les cellules manquantes sont comptees.
3. Refus quand ``--out`` est a l'interieur du hub (exit 2, rien n'est ecrit).
4. Refus sur langue inconnue ou absente des CSV (exit 2).
5. Dry-run : aucun fichier ecrit, rapport identique en comptes.
6. Refus quand le controle de perimetre echoue (violation declaree).
7. Les comptes du rapport sont exacts (references, perimetre, rendus, sautes
   par motif, cellules manquantes, executions de rendu, fichiers copies).
8. Les gabarits contributeur de la fille 7 (``CONTRIBUTING.md``, ``AGENTS.md``)
   sont emis a la racine du depot de langue, byte-identiques au hub, annonces
   dans le rapport, et jamais ecrits en dry-run.
9. Un gabarit absent fait refuser la generation en mode ecriture (``--out`` :
   exit 2, rien n'est ecrit) ; en dry-run, il est annonce dans le rapport
   (``templates_missing``) sans interrompre l'execution.
"""

import csv
import json
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
TRANSLATION_DIR = HERE.parent
sys.path.insert(0, str(TRANSLATION_DIR))

import generate_localized_repo as g  # noqa: E402

NB_DIR = "MyIA.AI.Notebooks"
FIELDS = ["notebook", "cell_id", "cell_type", "src_lang", "src_hash", "text_fr",
          "text_en", "hash_fr", "hash_en"]


def _nb(cells):
    out = []
    for c in cells:
        cell = {"id": c["id"], "cell_type": c["type"], "source": c["source"], "metadata": {}}
        if c["type"] == "code":
            cell["outputs"] = c.get("outputs", [])
            cell["execution_count"] = c.get("execution_count", 1)
        out.append(cell)
    return {"cells": out, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


def _md(cid, fr):
    return {"id": cid, "type": "markdown", "source": fr}


def _write_csv(path, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=FIELDS, lineterminator="\n")
        w.writeheader()
        for r in rows:
            w.writerow(r)


def _row(nb_rel, cid, ctype, fr, en=""):
    return {"notebook": nb_rel, "cell_id": cid, "cell_type": ctype, "src_lang": "fr",
            "src_hash": "h", "text_fr": fr, "text_en": en, "hash_fr": "h", "hash_en": "h"}


@pytest.fixture()
def hub(tmp_path):
    """Mini-hub : deux series, `alpha` declaree pour en, `beta` non declaree."""
    root = tmp_path / "hub"
    nb_root = root / NB_DIR / "Serie"
    nb_root.mkdir(parents=True)
    (root / "LICENSE").write_text("MIT", encoding="utf-8")
    (root / NB_DIR / "Serie" / "data").mkdir()
    (root / NB_DIR / "Serie" / "data" / "x.csv").write_text("a\n", encoding="utf-8")
    (root / NB_DIR / ".claude").mkdir()
    (root / NB_DIR / ".claude" / "settings.json").write_text("{}", encoding="utf-8")

    # Carnet A : deux markdown, tout traduit ; une cellule code.
    a_rel = f"{NB_DIR}/Serie/A.ipynb"
    nb_a = _nb([_md("a1", "# Titre"), _md("a2", "Texte"),
                {"id": "a3", "type": "code", "source": "print(1)"}])
    (root / a_rel).write_text(json.dumps(nb_a), encoding="utf-8")
    # Carnet B : deux markdown, une seule traduction.
    b_rel = f"{NB_DIR}/Serie/B.ipynb"
    (root / b_rel).write_text(json.dumps(_nb([_md("b1", "# Un"), _md("b2", "Deux")])),
                              encoding="utf-8")
    # Carnet absent du disque, reference par le CSV.
    ghost_rel = f"{NB_DIR}/Serie/Ghost.ipynb"
    # Carnet de la serie beta (langue non declaree ; colonne text_en vide,
    # sinon le controle de perimetre refuserait -- #29530 : gate en amont).
    c_rel = f"{NB_DIR}/Beta/C.ipynb"
    (root / c_rel).parent.mkdir(parents=True)
    (root / c_rel).write_text(json.dumps(_nb([_md("c1", "# C")])), encoding="utf-8")

    _write_csv(root / "translations" / "alpha" / "alpha.csv", [
        _row(a_rel, "a1", "markdown", "# Titre", "# Title"),
        _row(a_rel, "a2", "markdown", "Texte", "Text"),
        _row(a_rel, "a3", "code", "print(1)"),
        _row(b_rel, "b1", "markdown", "# Un", "# One"),
        _row(b_rel, "b2", "markdown", "Deux"),
        _row(ghost_rel, "g1", "markdown", "Fantome"),
    ])
    _write_csv(root / "translations" / "beta" / "beta.csv", [
        _row(c_rel, "c1", "markdown", "# C"),
    ])
    perim = root / "translations" / "PERIMETER.md"
    perim.write_text(
        "| CSV | en | es |\n|---|---|---|\n"
        "| `translations/alpha/alpha.csv` | **en** | - |\n"
        "| `translations/beta/beta.csv` | - | - |\n",
        encoding="utf-8",
    )
    return root


def test_render_writes_translated_notebook_and_copies_resources(hub, tmp_path):
    out = tmp_path / "CoursIA-en"
    rc = g.main(["--lang", "en", "--out", str(out), "--repo-root", str(hub)])
    assert rc == 0

    rendered = out / NB_DIR / "Serie" / "A_en.ipynb"
    assert rendered.exists(), "carnet entierement traduit non rendu"
    assert not (out / NB_DIR / "Serie" / "A.ipynb").exists(), "le pivot FR ne doit pas sortir"
    assert not (out / NB_DIR / "Serie" / "B_en.ipynb").exists(), "un carnet partiel ne doit pas sortir"
    nb = json.loads(rendered.read_text(encoding="utf-8"))
    md = ["".join(c["source"]) for c in nb["cells"] if c["cell_type"] == "markdown"]
    assert md == ["# Title", "Text"]
    assert nb["metadata"]["t4"]["lang"] == "en"
    # Ressources copiees telles quelles ; harnais exclu.
    assert (out / NB_DIR / "Serie" / "data" / "x.csv").read_text(encoding="utf-8") == "a\n"
    assert (out / "LICENSE").exists()
    assert not (out / NB_DIR / ".claude").exists()
    assert not (out / "translations").exists()


def test_missing_translation_is_counted_and_notebook_skipped(hub, tmp_path):
    report = g.generate(hub, "en", out=tmp_path / "o")
    alpha = next(s for s in report.series if s.csv == "translations/alpha/alpha.csv")
    b = next(e for e in alpha.entries if e.notebook.endswith("B.ipynb"))
    assert b.status == "skipped"
    assert b.reason == g.SKIP_MISSING_TRANSLATION
    assert (b.md_cells, b.translated_cells, b.missing_translation_cells) == (2, 1, 1)
    assert alpha.missing_translation_cells == 1


def test_refuses_out_inside_repo(hub, capsys):
    inside = hub / "CoursIA-en"
    rc = g.main(["--lang", "en", "--out", str(inside), "--repo-root", str(hub)])
    assert rc == 2
    assert "REFUS" in capsys.readouterr().err
    assert not inside.exists()


def test_refuses_out_that_contains_repo(hub, capsys):
    rc = g.main(["--lang", "en", "--out", str(hub.parent), "--repo-root", str(hub)])
    assert rc == 2
    assert "REFUS" in capsys.readouterr().err


def test_refuses_report_inside_repo(hub, capsys):
    # Review 6126785086 : sans ce temoin, retirer `--report` du controle des
    # destinations laissait la suite verte et ecrivait le rapport dans le hub.
    before = sorted(p.relative_to(hub).as_posix() for p in hub.rglob("*"))
    inside = hub / "translations" / "report.json"
    rc = g.main(["--lang", "en", "--repo-root", str(hub), "--report", str(inside)])
    assert rc == 2
    captured = capsys.readouterr()
    assert "REFUS" in captured.err and "--report" in captured.err
    assert captured.out == ""
    assert not inside.exists()
    assert sorted(p.relative_to(hub).as_posix() for p in hub.rglob("*")) == before


def test_refuses_report_that_contains_repo(hub, capsys):
    rc = g.main(["--lang", "en", "--repo-root", str(hub), "--report", str(hub.parent)])
    assert rc == 2
    captured = capsys.readouterr()
    assert "REFUS" in captured.err and "--report" in captured.err
    assert hub.parent.is_dir()


def test_refuses_unknown_language(hub, capsys):
    rc = g.main(["--lang", "xx", "--repo-root", str(hub)])
    assert rc == 2
    assert "inconnue" in capsys.readouterr().err


def test_refuses_language_without_csv_column(hub, tmp_path, capsys):
    # `es` est une langue cible connue mais aucun CSV ne porte text_es.
    rc = g.main(["--lang", "es", "--repo-root", str(hub)])
    assert rc == 2
    assert "text_es" in capsys.readouterr().err


def test_refuses_on_perimeter_violation(hub, capsys):
    perim = hub / "translations" / "PERIMETER.md"
    perim.write_text(
        "| CSV | en | es |\n|---|---|---|\n"
        "| `translations/alpha/alpha.csv` | - | - |\n"
        "| `translations/beta/beta.csv` | - | - |\n",
        encoding="utf-8",
    )
    rc = g.main(["--lang", "en", "--repo-root", str(hub)])
    assert rc == 2
    assert "PERIMETER_VIOLATION" in capsys.readouterr().err


def test_dry_run_writes_nothing(hub, tmp_path, capsys):
    before = sorted(p.relative_to(hub).as_posix() for p in hub.rglob("*"))
    rc = g.main(["--lang", "en", "--repo-root", str(hub)])
    assert rc == 0
    assert sorted(p.relative_to(hub).as_posix() for p in hub.rglob("*")) == before
    assert [p.name for p in tmp_path.iterdir()] == ["hub"]
    out = capsys.readouterr().out
    assert "rien n'a ete ecrit" in out


def test_report_counts_are_exact(hub, tmp_path):
    out = tmp_path / "o"
    report = g.generate(hub, "en", out=out)
    t = report.totals
    assert t == {
        "csv": 2,
        "notebooks_referenced": 4,  # A, B, Ghost (alpha) + C (beta)
        "notebooks_in_perimeter": 3,  # A, B, C (Ghost absent du disque)
        "rendered": 1,
        "skipped": 3,
        "skipped_by_reason": {g.SKIP_LANG_OUT: 1, g.SKIP_MISSING_TRANSLATION: 1,
                              g.SKIP_SOURCE_MISSING: 1},
        "missing_translation_cells": 1,
        "series_with_lang_in_perimeter": 1,
    }
    assert report.rendering_executions == 1
    # LICENSE + data/x.csv ; .claude/ exclu ; aucun .ipynb copie.
    assert report.copied_candidates == 2
    assert report.copied_files == 2
    assert report.mode == "write" and report.perimeter_verdict == "OK"
    assert sum(s.notebooks_referenced for s in report.series) == 4
    assert sum(s.rendered + s.skipped for s in report.series) == 4

    # Le dry-run donne les memes comptes, sans ecrire.
    dry = g.generate(hub, "en")
    assert dry.totals == t
    assert dry.rendering_executions == 1
    assert dry.copied_files == 0
    assert dry.mode == "dry-run"


def test_report_json_file_written_outside_repo(hub, tmp_path):
    report_path = tmp_path / "r" / "report.json"
    rc = g.main(["--lang", "en", "--repo-root", str(hub), "--report", str(report_path)])
    assert rc == 0
    payload = json.loads(report_path.read_text(encoding="utf-8"))
    assert payload["totals"]["rendered"] == 1
    assert payload["lang"] == "en"


def test_orphan_rows_skip_the_render(hub, tmp_path):
    csv_path = hub / "translations" / "alpha" / "alpha.csv"
    a_rel = f"{NB_DIR}/Serie/A.ipynb"
    _write_csv(csv_path, [
        _row(a_rel, "a1", "markdown", "# Titre", "# Title"),
        _row(a_rel, "a2", "markdown", "Texte", "Text"),
        _row(a_rel, "a3", "code", "print(1)"),
        _row(a_rel, "zzz", "markdown", "Orpheline", "Orphan"),
    ])
    report = g.generate(hub, "en")
    alpha = report.series[0]
    a = next(e for e in alpha.entries if e.notebook.endswith("A.ipynb"))
    assert a.status == "skipped" and a.reason == g.SKIP_ORPHAN_ROWS
    assert report.totals["rendered"] == 0
    assert report.rendering_executions == 1


def test_contributor_templates_are_emitted_at_repo_root(hub, tmp_path):
    # Fille 7 de #29530 : un depot de langue porte les instructions qui disent
    # ou va une correction (prose et code traduit ici, correction de fond au pivot, nouveau carnet au hub).
    out = tmp_path / "CoursIA-en"
    report = g.generate(hub, "en", out=out)
    assert report.templates == list(g.EMITTED_TEMPLATES)
    for name in g.EMITTED_TEMPLATES:
        emitted = out / name
        assert emitted.is_file(), f"gabarit {name} non emis"
        # LF quelle que soit la fin de ligne du checkout (autocrlf) : deux
        # generations du meme hub emettent le meme fichier.
        expected = (g.TEMPLATES_DIR / name).read_bytes().replace(b"\r\n", b"\n")
        assert emitted.read_bytes() == expected, f"{name} : contenu emis different du gabarit"
        assert b"\r\n" not in emitted.read_bytes(), f"{name} : CRLF dans l'arbre genere"
    # Les gabarits ne sont pas des fichiers du hub copie : ils ne comptent pas
    # comme des candidats de `COPIED_TOP_LEVEL`.
    assert report.copied_candidates == 2


def test_templates_announced_in_dry_run_without_writing(hub, tmp_path):
    before = sorted(p.relative_to(hub).as_posix() for p in hub.rglob("*"))
    dry = g.generate(hub, "en")
    assert dry.templates == list(g.EMITTED_TEMPLATES)
    assert sorted(p.relative_to(hub).as_posix() for p in hub.rglob("*")) == before
    assert [p.name for p in tmp_path.iterdir()] == ["hub"]


def test_missing_template_refuses_generation(hub, tmp_path, monkeypatch, capsys):
    # Sans ses gabarits, l'organe ne produit pas un depot muet sur la
    # contribution : il refuse AVANT d'ecrire (aucun arbre a moitie rendu).
    monkeypatch.setattr(g, "TEMPLATES_DIR", tmp_path / "vide")
    out = tmp_path / "CoursIA-en"
    rc = g.main(["--lang", "en", "--out", str(out), "--repo-root", str(hub)])
    assert rc == 2
    assert "gabarit contributeur absent" in capsys.readouterr().err
    assert not out.exists()


def test_missing_template_does_not_refuse_dry_run(hub, tmp_path, monkeypatch, capsys):
    # Reserve 1 de la review hermes du 04/12 : un dry-run n'ecrit rien, donc le
    # refus n'a pas d'objet et priverait le diagnostic (« que produirait cette
    # generation ? ») sur un hub qui n'a pas encore pose ses gabarits. Les
    # gabarits manquants sont annonces dans le rapport.
    monkeypatch.setattr(g, "TEMPLATES_DIR", tmp_path / "vide")
    report = g.generate(hub, "en")
    assert report.templates == []
    assert report.templates_missing == list(g.EMITTED_TEMPLATES)
    rc = g.main(["--lang", "en", "--repo-root", str(hub)])
    assert rc == 0
    printed = capsys.readouterr().out
    assert "gabarits absents (non emis)" in printed
    assert not (tmp_path / "vide").exists()


def test_lone_cr_is_normalised_like_crlf(tmp_path):
    # Reserve 2 de la review hermes du 04/12 : la docstring promet LF quelle que
    # soit la fin de ligne du checkout ; la normalisation ne traitait que CRLF.
    src = tmp_path / "gabarit.md"
    src.write_bytes(b"a\rb\r")
    assert g._template_bytes(src) == b"a\nb\n"
    src.write_bytes(b"a\r\nb\r\n")
    assert g._template_bytes(src) == b"a\nb\n"


def test_overwritten_template_is_counted(hub, tmp_path):
    # Reserve 3 de la review hermes du 04/12 : le rapport distingue un gabarit
    # emis d'un gabarit qui a remplace une correction locale du contributeur.
    out = tmp_path / "CoursIA-en"
    first = g.generate(hub, "en", out=out)
    assert first.templates_overwritten == 0
    second = g.generate(hub, "en", out=out)
    assert second.templates_overwritten == len(g.EMITTED_TEMPLATES)
