#!/usr/bin/env python3
"""Tests du mode « PR entiere » de ``sync_csv_from_twin.py`` (Epic #29530, fille 3).

Le sens retour (depot de langue -> hub) parcourt un lot de jumeaux modifies,
retrouve leur pivot et le CSV qui les reference, et classe chaque cellule :
``ALIGNED`` (markdown corrige, pivot inchange), ``PIVOT_DRIFT`` (cas 3 du plan :
rien n'est ecrit), ``CODE_DIFF`` (jamais recopie), ``NO_CSV`` (carnet hors
retour automatique). L'ecriture est seche par defaut, tout-ou-rien sur le lot.

Fixture : un mini-hub (``hub/translations/<famille>/<serie>.csv`` +
``hub/MyIA.AI.Notebooks/<Serie>/Carnet.ipynb``) et un mini-depot de langue
(``lang/MyIA.AI.Notebooks/<Serie>/Carnet_en.ipynb``), construits dans
``tmp_path`` -- aucune dependance au corpus reel. stdlib + pytest.
"""

from __future__ import annotations

import csv
import io
import json
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import sync_csv_from_twin as sync  # noqa: E402

NB_ROOT = "MyIA.AI.Notebooks"
X_REL = f"{NB_ROOT}/SerieA/x.ipynb"
Y_REL = f"{NB_ROOT}/SerieB/y.ipynb"
COLUMNS = ["notebook", "cell_id", "cell_type", "src_lang", "src_hash",
           "text_en", "hash_en", "src_hash_en"]


def _nb(cells: list[tuple[str, str, str]]) -> dict:
    """carnet minimal depuis (id, cell_type, source)."""
    nb = {"cells": [], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    for cid, ctype, source in cells:
        cell = {"id": cid, "cell_type": ctype, "source": [source], "metadata": {}}
        if ctype == "code":
            cell.update({"outputs": [], "execution_count": None})
        nb["cells"].append(cell)
    return nb


def _write_nb(path: Path, cells: list[tuple[str, str, str]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(_nb(cells)), encoding="utf-8")


def _csv_bytes(rows: list[dict[str, str]], newline: str = "\n") -> bytes:
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=COLUMNS, lineterminator=newline)
    writer.writeheader()
    for row in rows:
        writer.writerow({k: row.get(k, "") for k in COLUMNS})
    return buf.getvalue().encode("utf-8")


def _row(nb: str, cid: str, ctype: str, src: str, text_en: str) -> dict[str, str]:
    return {"notebook": nb, "cell_id": cid, "cell_type": ctype,
            "src_lang": "fr", "src_hash": sync.cell_hash(src),
            "text_en": text_en, "hash_en": sync.cell_hash(text_en),
            "src_hash_en": sync.cell_hash(src)}


# Cellules du carnet x (cote pivot, francais) et du jumeau (anglais).
X_PIVOT_MD = "## Titre\n\nLe pivot ne bouge pas."
X_PIVOT_CODE = "print('bonjour')\n"
X_PIVOT_CODE2 = "x = 1\n"
X_PIVOT_MD3_OLD = "## Ancien paragraphe"
X_PIVOT_MD3_NEW = "## Paragraphe modifie cote hub depuis la generation"
X_PIVOT_MD4 = "## Paragraphe quatre"
X_PIVOT_LEGACY = "## Paragraphe legacy"

X_TWIN_MD_OLD = "## Title\n\nThe pivot does not move."
X_TWIN_MD_NEW = "## Title\n\nThe pivot does not move (corrected)."
X_TWIN_MD3 = "## Paragraph three, corrected in the language repo"
X_TWIN_MD4 = "## Paragraph four, reviewed translation"
X_TWIN_LEGACY = "## Legacy paragraph, full reviewed translation"
X_TWIN_ONLY = "## New cell proposed in the language repo"

Y_PIVOT_MD = "## Un seul paragraphe"
Y_TWIN_MD_OLD = "## A single paragraph"
Y_TWIN_MD_NEW = "## A single paragraph, corrected"


def _build_x_csv() -> bytes:
    return _csv_bytes([
        _row(X_REL, "m1", "markdown", X_PIVOT_MD, X_TWIN_MD_OLD),
        # Cas 3 : le pivot a bouge ET la traduction a ete corrigee.
        dict(_row(X_REL, "m3", "markdown", X_PIVOT_MD3_OLD, "## Paragraph three"),
             src_hash=sync.cell_hash(X_PIVOT_MD3_OLD)),
        _row(X_REL, "c1", "code", X_PIVOT_CODE, ""),
        _row(X_REL, "c2", "code", X_PIVOT_CODE2, ""),
        _row(X_REL, "m4", "markdown", X_PIVOT_MD4, "## Paragraph four, CSV own content"),
        _row(X_REL, "m5", "markdown", X_PIVOT_LEGACY, "## Initial configuration"),
    ])


def _build_y_csv() -> bytes:
    return _csv_bytes([_row(Y_REL, "m1", "markdown", Y_PIVOT_MD, Y_TWIN_MD_OLD)])


def _pivot_x() -> list[tuple[str, str, str]]:
    return [("m1", "markdown", X_PIVOT_MD), ("m3", "markdown", X_PIVOT_MD3_NEW),
            ("c1", "code", X_PIVOT_CODE), ("c2", "code", X_PIVOT_CODE2),
            ("m4", "markdown", X_PIVOT_MD4), ("m5", "markdown", X_PIVOT_LEGACY)]


def _twin_x() -> list[tuple[str, str, str]]:
    return [("m1", "markdown", X_TWIN_MD_NEW), ("m3", "markdown", X_TWIN_MD3),
            ("c1", "code", "print('hello')\n"), ("c2", "code", X_PIVOT_CODE2),
            ("m4", "markdown", X_TWIN_MD4), ("m5", "markdown", X_TWIN_LEGACY),
            ("t1", "markdown", X_TWIN_ONLY)]


@pytest.fixture()
def site(tmp_path: Path) -> dict[str, Path]:
    """Mini-hub + mini-depot de langue ; x est CORRIGE cote hub sur m3 (pivot
    actuel = X_PIVOT_MD3_NEW, le CSV porte encore le hash de l'ancien texte)."""
    hub = tmp_path / "hub"
    lang_repo = tmp_path / "CoursIA-en"
    (hub / "translations" / "fam").mkdir(parents=True)
    (hub / "translations" / "other").mkdir(parents=True)
    (hub / "translations" / "fam" / "seriea.csv").write_bytes(_build_x_csv())
    (hub / "translations" / "other" / "serieb.csv").write_bytes(_build_y_csv())
    _write_nb(hub / X_REL, _pivot_x())
    _write_nb(hub / Y_REL, [("m1", "markdown", Y_PIVOT_MD)])
    _write_nb(lang_repo / X_REL.replace("x.ipynb", "x_en.ipynb"), _twin_x())
    _write_nb(lang_repo / Y_REL.replace("y.ipynb", "y_en.ipynb"),
              [("m1", "markdown", Y_TWIN_MD_NEW)])
    _write_nb(lang_repo / f"{NB_ROOT}/SerieC/orphan_en.ipynb",
              [("m1", "markdown", "## Nobody references me")])
    return {"hub": hub, "lang": lang_repo,
            "x_csv": hub / "translations" / "fam" / "seriea.csv",
            "y_csv": hub / "translations" / "other" / "serieb.csv"}


def _argv(site: dict[str, Path], *twins: str, extra: tuple[str, ...] = ()) -> list[str]:
    return ["--twin-root", str(site["lang"]), "--pivot-root", str(site["hub"]),
            "--lang", "en", *extra, *twins]


X_TWIN = f"{NB_ROOT}/SerieA/x_en.ipynb"
Y_TWIN = f"{NB_ROOT}/SerieB/y_en.ipynb"
ORPHAN_TWIN = f"{NB_ROOT}/SerieC/orphan_en.ipynb"


def _rows(path: Path) -> dict[str, dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as fh:
        return {r["cell_id"]: r for r in csv.DictReader(fh)}


def _cells_by_verdict(payload: dict, verdict: str, twin: str | None = None) -> list[dict]:
    return [c for c in payload["cells"]
            if c["verdict"] == verdict and (twin is None or c["twin"] == twin)]


# --------------------------------------------------------------------------
# Dry-run : classification, rien n'est ecrit
# --------------------------------------------------------------------------

def test_dry_run_classifie_et_n_ecrit_rien(site, capsys):
    before_x, before_y = site["x_csv"].read_bytes(), site["y_csv"].read_bytes()
    rc = sync.main(_argv(site, X_TWIN, Y_TWIN, ORPHAN_TWIN, extra=("--json",)))
    out = capsys.readouterr().out
    assert site["x_csv"].read_bytes() == before_x
    assert site["y_csv"].read_bytes() == before_y
    assert rc == 1, "il reste des alignements en attente et des points humains"
    payload = json.loads(out)
    assert payload["mode"] == "batch" and payload["apply"] is False
    assert payload["csvs_written"] == []
    assert payload["aligned_written"] == 0
    # Carnets : deux scannes, un orphelin hors retour automatique.
    by_twin = {n["twin"]: n for n in payload["notebooks"]}
    assert by_twin[X_TWIN]["verdict"] == "SCANNED"
    assert by_twin[X_TWIN]["pivot"] == X_REL
    assert by_twin[X_TWIN]["csvs"] == ["translations/fam/seriea.csv"]
    assert by_twin[Y_TWIN]["csvs"] == ["translations/other/serieb.csv"]
    assert by_twin[ORPHAN_TWIN]["verdict"] == "NO_CSV"
    # Cellules du carnet x.
    aligned_x = _cells_by_verdict(payload, "ALIGNED", X_TWIN)
    assert [c["cell"] for c in aligned_x] == ["m1", "m4", "m5"]
    assert all(c["written"] is False for c in aligned_x)
    # Une correction ordinaire se classe CSV_ONLY_CONTENT en `from`.
    assert {c["cell"]: c["from"] for c in aligned_x} == {
        "m1": "CSV_ONLY_CONTENT", "m4": "CSV_ONLY_CONTENT", "m5": "CSV_ONLY_CONTENT"}
    assert [c["cell"] for c in _cells_by_verdict(payload, "PIVOT_DRIFT")] == ["m3"]
    assert [c["cell"] for c in _cells_by_verdict(payload, "CODE_DIFF")] == ["c1"]
    assert [c["cell"] for c in _cells_by_verdict(payload, "TWIN_ONLY_CELL")] == ["t1"]
    assert "c2" in [c["cell"] for c in _cells_by_verdict(payload, "IN_SYNC", X_TWIN)]
    assert _cells_by_verdict(payload, "ALIGNED", Y_TWIN)[0]["cell"] == "m1"


def test_rapport_texte_liste_les_categories(site, capsys):
    rc = sync.main(_argv(site, X_TWIN, ORPHAN_TWIN))
    out = capsys.readouterr().out
    assert rc == 1
    for marker in ("[ALIGNED] ", "[PIVOT_DRIFT] ", "[CODE_DIFF] ", "(from CSV_ONLY_CONTENT)",
                   "[TWIN_ONLY_CELL] ", f"[NO_CSV] {ORPHAN_TWIN}"):
        assert marker in out, marker
    assert "[IN_SYNC]" not in out, "les cellules en phase ne sont pas listees"


def test_in_sync_signale_le_pivot_drift_sans_agir(site, capsys):
    """Jumeau inchange sur m1 mais pivot bouge : IN_SYNC (pas de retour a faire),
    le drift du pivot est porte en champ pour le T2 du hub."""
    twin = site["lang"] / X_TWIN.replace("x_en.ipynb", "x_en.ipynb")
    _write_nb(twin, [("m1", "markdown", X_TWIN_MD_OLD)])
    _write_nb(site["hub"] / X_REL, [("m1", "markdown", X_PIVOT_MD + " Modifie.")])
    sync.main(_argv(site, X_TWIN, extra=("--json",)))
    payload = json.loads(capsys.readouterr().out)
    entry = _cells_by_verdict(payload, "IN_SYNC")[0]
    assert entry["pivot_drift"] is True
    assert payload["aligned"] == 0


# --------------------------------------------------------------------------
# Application
# --------------------------------------------------------------------------

def test_apply_aligne_les_deux_csv_et_respecte_les_interdits(site, capsys):
    rc = sync.main(_argv(site, X_TWIN, Y_TWIN, extra=("--apply", "--json")))
    payload = json.loads(capsys.readouterr().out)
    assert rc == 1, "PIVOT_DRIFT / CODE_DIFF / TWIN_ONLY_CELL restent pour decision humaine"
    assert payload["csvs_written"] == ["translations/fam/seriea.csv",
                                       "translations/other/serieb.csv"]
    assert payload["aligned_written"] == 4
    assert all(c["written"] for c in _cells_by_verdict(payload, "ALIGNED"))

    x = _rows(site["x_csv"])
    assert x["m1"]["text_en"] == X_TWIN_MD_NEW
    assert x["m1"]["hash_en"] == sync.cell_hash(X_TWIN_MD_NEW)
    assert x["m1"]["src_hash"] == sync.cell_hash(X_PIVOT_MD)
    # PIVOT_DRIFT : rien n'est ecrit pour cette cellule.
    assert x["m3"]["text_en"] == "## Paragraph three"
    assert x["m3"]["src_hash"] == sync.cell_hash(X_PIVOT_MD3_OLD)
    # CODE_DIFF : jamais recopiee.
    assert x["c1"]["text_en"] == ""
    # Corrections ordinaires (CSV_ONLY_CONTENT au sens de classify) : alignees.
    assert x["m4"]["text_en"] == X_TWIN_MD4
    assert x["m5"]["text_en"] == X_TWIN_LEGACY
    y = _rows(site["y_csv"])
    assert y["m1"]["text_en"] == Y_TWIN_MD_NEW
    # Une cellule du jumeau absente du CSV n'a pas cree de ligne.
    assert "t1" not in x


def test_apply_est_idempotent(site):
    sync.main(_argv(site, X_TWIN, Y_TWIN, "--apply", "--json"))
    first_x, first_y = site["x_csv"].read_bytes(), site["y_csv"].read_bytes()
    rc = sync.main(_argv(site, X_TWIN, Y_TWIN, "--apply", "--json"))
    assert site["x_csv"].read_bytes() == first_x
    assert site["y_csv"].read_bytes() == first_y
    assert rc == 1, "les points humains (m3, c1, t1) subsistent"


def test_realign_legacy_aligne_csv_only_content_dans_le_batch(site, capsys):
    sync.main(_argv(site, X_TWIN, "--apply", "--realign-legacy", "legacy batch",
                    "--json"))
    payload = json.loads(capsys.readouterr().out)
    m4 = _cells_by_verdict(payload, "ALIGNED")[0]
    assert m4["from"] == "CSV_ONLY_CONTENT"
    assert payload["realign_legacy_motif"] == "legacy batch"
    assert _rows(site["x_csv"])["m4"]["text_en"] == X_TWIN_MD4


def test_batch_ne_aligne_jamais_une_cellule_vide_du_jumeau(site, capsys):
    """Reproduction de la reserve Hermes sur #29738 : source vide cote langue."""
    twin = [c for c in _twin_x() if c[0] != "m4"] + [("m4", "markdown", "")]
    _write_nb(site["lang"] / X_REL.replace("x.ipynb", "x_en.ipynb"), twin)
    before = _rows(site["x_csv"])["m4"]
    rc = sync.main(_argv(site, X_TWIN, "--apply", "--json"))
    payload = json.loads(capsys.readouterr().out)
    assert _cells_by_verdict(payload, "SKIP_NO_TWIN_TEXT")[0]["cell"] == "m4"
    assert _rows(site["x_csv"])["m4"] == before, "la ligne ne doit pas etre videe"
    assert rc in (0, 1), "un saut n'est pas une erreur du lot"


def test_changed_list_file_est_accepte(site, tmp_path, capsys):
    listing = tmp_path / "changed.txt"
    listing.write_text(f"# fusionnee sur CoursIA-en\n{X_TWIN}\n\n{Y_TWIN}\n",
                       encoding="utf-8")
    sync.main(_argv(site, extra=("--changed", str(listing), "--json")))
    payload = json.loads(capsys.readouterr().out)
    assert {n["twin"] for n in payload["notebooks"]} == {X_TWIN, Y_TWIN}
    assert payload["aligned"] == 4


# --------------------------------------------------------------------------
# Tout-ou-rien sur le lot
# --------------------------------------------------------------------------

def test_round_trip_non_byte_identique_refuse_tout_le_lot(site, capsys):
    """serieb.csv n'est pas byte-identique a son round-trip (ligne vide finale) :
    seriea.csv, pourtant sain et alignable, n'est pas ecrit non plus."""
    site["y_csv"].write_bytes(_build_y_csv() + b"\n")
    before_x = site["x_csv"].read_bytes()
    before_y = site["y_csv"].read_bytes()
    rc = sync.main(_argv(site, X_TWIN, Y_TWIN, "--apply", "--json"))
    err = capsys.readouterr()
    assert rc == 2
    payload = json.loads(err.out)
    assert payload["round_trip_failed"] == ["translations/other/serieb.csv"]
    assert payload["csvs_written"] == []
    assert payload["aligned_written"] == 0
    assert "tout-ou-rien" in err.err
    assert site["x_csv"].read_bytes() == before_x
    assert site["y_csv"].read_bytes() == before_y


def test_un_csv_du_lot_bloquant_empeche_l_ecriture_meme_sans_alignement(site):
    """Le CSV bloqueur n'a aucun alignement a recevoir (jumeau en phase) : le
    lot est refuse quand meme -- un meme geste ne produit jamais un lot a
    moitie applique."""
    _write_nb(site["lang"] / Y_TWIN, [("m1", "markdown", Y_TWIN_MD_OLD)])
    site["y_csv"].write_bytes(_build_y_csv() + b"\n")
    before_x = site["x_csv"].read_bytes()
    rc = sync.main(_argv(site, X_TWIN, Y_TWIN, "--apply"))
    assert rc == 2
    assert site["x_csv"].read_bytes() == before_x


# --------------------------------------------------------------------------
# Carnets hors retour automatique
# --------------------------------------------------------------------------

def _json_run(site, capsys, *twins, extra=()):
    sync.main(_argv(site, *twins, extra=("--json", *extra)))
    return json.loads(capsys.readouterr().out)


def test_carnets_hors_retour_automatique(site, capsys):
    """NO_CSV (orphelin, carnet fantome, jumeau sans pivot), TWIN_MISSING (la
    ligne existe, le fichier non), NO_PIVOT (la ligne et le jumeau existent, le
    pivot a disparu du hub), NOT_A_TWIN."""
    # ghost : reference par un CSV, pivot present, jumeau absent du disque.
    ghost_rel = f"{NB_ROOT}/SerieZ/ghost.ipynb"
    (site["hub"] / "translations" / "fam" / "ghost.csv").write_bytes(_csv_bytes([
        _row(ghost_rel, "m1", "markdown", "P", "T")]))
    _write_nb(site["hub"] / ghost_rel, [("m1", "markdown", "P")])
    # nopivot : reference par un CSV, jumeau present, pivot absent du hub.
    nopivot_rel = f"{NB_ROOT}/SerieA/nopivot.ipynb"
    (site["hub"] / "translations" / "fam" / "nopivot.csv").write_bytes(_csv_bytes([
        _row(nopivot_rel, "m1", "markdown", "P", "T")]))
    _write_nb(site["lang"] / nopivot_rel.replace(".ipynb", "_en.ipynb"), [("m1", "markdown", "T")])
    _write_nb(site["lang"] / f"{NB_ROOT}/SerieA/x_fr.ipynb", [("m1", "markdown", "P")])
    payload = _json_run(site, capsys, ORPHAN_TWIN,
                        f"{NB_ROOT}/SerieZ/ghost_en.ipynb",
                        f"{NB_ROOT}/SerieA/nopivot_en.ipynb",
                        f"{NB_ROOT}/SerieA/x_fr.ipynb")
    assert [n["verdict"] for n in payload["notebooks"]] == [
        "NO_CSV", "TWIN_MISSING", "NO_PIVOT", "NOT_A_TWIN"]
    assert payload["cells"] == []
    assert payload["csvs_written"] == []


def test_lang_column_missing(site, capsys):
    rows = list(csv.DictReader(io.StringIO(site["y_csv"].read_text(encoding="utf-8"))))
    buf = io.StringIO()
    cols = [c for c in COLUMNS if not c.endswith("_en")]
    writer = csv.DictWriter(buf, fieldnames=cols, lineterminator="\n")
    writer.writeheader()
    writer.writerows({k: r[k] for k in cols} for r in rows)
    site["y_csv"].write_bytes(buf.getvalue().encode("utf-8"))
    sync.main(_argv(site, Y_TWIN, extra=("--json",)))
    payload = json.loads(capsys.readouterr().out)
    assert payload["notebooks"][0]["verdict"] == "LANG_COLUMN_MISSING"


def test_meme_basename_deux_series_ne_se_melent_pas(site, capsys):
    """Discrimination par chemin complet (#27148) : deux carnets ``z.ipynb``
    dans deux series, deux CSV ; le jumeau de SerieA n'aligne que son CSV."""
    for serie, csv_name in (("SerieA", "za.csv"), ("SerieB", "zb.csv")):
        rel = f"{NB_ROOT}/{serie}/z.ipynb"
        (site["hub"] / "translations" / "fam" / csv_name).write_bytes(_csv_bytes([
            _row(rel, "m1", "markdown", "Pivot " + serie, "Twin " + serie)]))
        _write_nb(site["hub"] / rel, [("m1", "markdown", "Pivot " + serie)])
        _write_nb(site["lang"] / rel.replace("z.ipynb", "z_en.ipynb"),
                  [("m1", "markdown", "Twin " + serie + " corrected")])
    sync.main(_argv(site, f"{NB_ROOT}/SerieA/z_en.ipynb", "--apply", "--json"))
    payload = json.loads(capsys.readouterr().out)
    assert _cells_by_verdict(payload, "ALIGNED")[0]["csv"] == "translations/fam/za.csv"
    assert _rows(site["hub"] / "translations" / "fam" / "za.csv")["m1"]["text_en"] == \
        "Twin SerieA corrected"
    assert _rows(site["hub"] / "translations" / "fam" / "zb.csv")["m1"]["text_en"] == "Twin SerieB"


# --------------------------------------------------------------------------
# Entrees inutilisables (rc 2) et helpers
# --------------------------------------------------------------------------

def test_modes_exclusifs(site):
    assert sync.main(["--csv", str(site["x_csv"]), "--pivot", "p", "--twin", "t",
                      "--twin-root", str(site["lang"]), "--pivot-root", str(site["hub"]),
                      X_TWIN]) == 2


def test_batch_sans_racine_ou_sans_jumeau(site):
    assert sync.main(["--twin-root", str(site["lang"]), X_TWIN]) == 2
    assert sync.main(["--twin-root", str(site["lang"]), "--pivot-root", str(site["hub"])]) == 2
    assert sync.main(["--twin-root", str(site["lang"]), "--pivot-root", str(site["hub"]),
                      "--realign-legacy", "  ", X_TWIN]) == 2


def test_batch_se_termine_a_zero_quand_rien_ne_restre(site):
    """Un lot sans point humain : l'application renvoie 0, le passage suivant
    (rien a aligner) aussi."""
    assert sync.main(_argv(site, Y_TWIN, "--apply")) == 0
    assert sync.main(_argv(site, Y_TWIN, "--apply")) == 0


def test_twin_to_pivot_rel():
    assert sync._twin_to_pivot_rel("a/b/Carnet_en.ipynb", "en") == "a/b/Carnet.ipynb"
    assert sync._twin_to_pivot_rel("a\\b\\Carnet_en.ipynb", "en") == "a/b/Carnet.ipynb"
    assert sync._twin_to_pivot_rel("a/b/Carnet.ipynb", "en") is None
    assert sync._twin_to_pivot_rel("a/b/Carnet_es.ipynb", "en") is None
    assert sync._twin_to_pivot_rel("a/b/_en.ipynb", "en") is None


# --------------------------------------------------------------------------
# Non-regression du mode un couple
# --------------------------------------------------------------------------

def test_mode_un_couple_inchange(site):
    """Le mode d'origine (--csv/--pivot/--twin) garde sa semantique : refuse
    CSV_ONLY_CONTENT (contrairement au batch), rc 1."""
    pivot = site["hub"] / X_REL
    twin = site["lang"] / X_TWIN
    rc = sync.main(["--csv", str(site["x_csv"]), "--pivot", str(pivot),
                    "--twin", str(twin), "--apply"])
    assert rc == 1
    x = _rows(site["x_csv"])
    assert x["m1"]["text_en"] == X_TWIN_MD_OLD, "CSV_ONLY_CONTENT refuse sans --realign-legacy"
    assert x["m4"]["text_en"] == "## Paragraph four, CSV own content"
    # Comportement d'origine (PR #21496) : m3 est vu CSV_ONLY_CONTENT, non
    # ecrit -- le mode un couple n'a pas la garde PIVOT_DRIFT du batch.
    assert x["m3"]["text_en"] == "## Paragraph three"
    assert x["m3"]["src_hash"] == sync.cell_hash(X_PIVOT_MD3_OLD)


def test_mode_un_couple_sans_argument_rc2():
    assert sync.main([]) == 2
