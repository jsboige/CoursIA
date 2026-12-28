"""Tests pour scripts/notebook_tools/scan_window_drift.py -- detecteur advisory
de derive de fenetre QC (forme de la borne, D2 #9768/#10230).

Couvre les 4 verdicts (DRIFT/PINNED/INDÉTERMINÉ/N-A), les 4 formes de drift
(T=timedelta, L=lookback, N=now, S=set_start_sans_end), les discriminations
anti-FP (now() dans un print n'est pas une borne ; self.History d'un backtest
n'est pas du drift ; variable litterale resolue -> PINNED), et le CLI
(advisory exit 0 ; --check exit 1 sur DRIFT ; --json shape).

Fragments synthetiques (pas de couplage a un vrai notebook) pour l'isolation.
See #10230, #9772, #9768.
"""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_window_drift import classify_notebook  # noqa: E402


def _nb(cells: list[tuple[str, str]]) -> dict:
    """Construit un notebook minimal depuis une liste (cell_type, source)."""
    return {
        "cells": [
            {"cell_type": ct, "source": src.splitlines(keepends=True), "metadata": {},
             "outputs": [] if ct == "code" else None}
            for ct, src in cells
        ],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }


def _write(tmp_path: Path, cells: list[tuple[str, str]]) -> Path:
    p = tmp_path / "nb.ipynb"
    p.write_text(json.dumps(_nb(cells)), encoding="utf-8")
    return p


# --- N-A : aucune API QC -------------------------------------------------

def test_na_no_qc_api(tmp_path):
    """Un notebook sans aucune API QC -> N-A (set_end_date non-applicable)."""
    p = _write(tmp_path, [
        ("markdown", "# Recherche ML"),
        ("code", "import pandas as pd\ndf = pd.read_parquet('data.pq')\nprint(df.shape)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "N-A"
    assert r["forms"] == []


# --- DRIFT forme T : timedelta ------------------------------------------

def test_drift_form_timedelta(tmp_path):
    """qb.History(sym, timedelta(252*12), ...) -> DRIFT forme T (#10230 c3)."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nsym = qb.add_equity('SPY').symbol"),
        ("code", "h = qb.History(sym, timedelta(252 * 12), Resolution.Daily)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "T" in r["forms"]


# --- DRIFT forme L : lookback entier ------------------------------------

def test_drift_form_lookback(tmp_path):
    """qb.history(syms, 2520, Resolution) -> DRIFT forme L (N barres depuis now)."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nsymbols = {'SPY': qb.add_equity('SPY').symbol}"),
        ("code", "history = qb.history(list(symbols.values()), 2520, Resolution.DAILY)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "L" in r["forms"]


# --- DRIFT forme N : now() borne ----------------------------------------

def test_drift_form_now_assignment(tmp_path):
    """end_date = datetime.now() -> DRIFT forme N (borne ancrée sur l'horloge)."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nstart = datetime(2020, 1, 1)"),
        ("code", "end_date = datetime.now()\nh = qb.History('SPY', start, end_date)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "N" in r["forms"]


def test_now_in_print_is_not_a_bound(tmp_path):
    """now() dans un en-tete de log print() n'est PAS une borne -> pas forme N.

    FP guard (QC-Py-27b/27c, #10230) : la forme N discrimine par CONTEXTE
    (affectation d'une borne ou arg de history), pas par le pattern now() seul.
    """
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nprint(f\"Run - {datetime.now().strftime('%Y-%m-%d')}\")"),
        ("code", "h = qb.History('SPY', datetime(2020,1,1), datetime(2024,1,1))"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "PINNED"
    assert "N" not in r["forms"]


# --- DRIFT forme S : set_start_date sans set_end_date -------------------

def test_drift_form_set_start_no_end_qcalgorithm(tmp_path):
    """self.set_start_date(...) sans set_end_date dans un QCAlgorithm -> DRIFT S.

    Cas QC-Py-Cloud-03 (#10230) : un backtest d'algorithme à fin ouverte dérive.
    Forme S évaluée sur TOUT le code, QCAlgorithm inclus.
    """
    p = _write(tmp_path, [
        ("code", "class Algo(QCAlgorithm):\n    def initialize(self):\n        self.set_start_date(2015, 1, 1)\n        self.add_equity('SPY')"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "S" in r["forms"]


# --- PINNED --------------------------------------------------------------

def test_pinned_set_end_date(tmp_path):
    """set_end_date présent + bornes litterales (pas de forme de drift) -> PINNED.

    NB : set_end_date NE neutralise PAS un appel ``history(..., timedelta(...))``
    qui dérive par ailleurs (forme T dominante). Ce test isole le pin pur.
    """
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nqb.set_start_date(2020, 1, 1)\nqb.set_end_date(2024, 1, 1)"),
        ("code", "h = qb.History('SPY', datetime(2020, 1, 1), datetime(2024, 1, 1), Resolution.Daily)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "PINNED"


def test_set_end_date_does_not_neutralize_timedelta(tmp_path):
    """Falsifiabilité : set_end_date présent MAIS history(timedelta) -> DRIFT.

    La forme T dérive indépendamment de set_end_date : il faut passer start/end
    explicites à history(), pas compter sur set_end_date pour figer (#10230).
    """
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nqb.set_start_date(2020, 1, 1)\nqb.set_end_date(2024, 1, 1)"),
        ("code", "h = qb.History('SPY', timedelta(365), Resolution.Daily)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "T" in r["forms"]


def test_pinned_literal_date_args(tmp_path):
    """qb.History(sym, datetime(2015,1,1), datetime(2020,1,1)) -> PINNED
    (bornes litterales, fenetre figee meme sans set_end_date)."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()"),
        ("code", "h = qb.History('SPY', datetime(2015, 1, 1), datetime(2020, 1, 1), Resolution.Daily)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "PINNED"


def test_pinned_literal_date_variables(tmp_path):
    """start=datetime(2015,1,1); end=date(2020,1,1); qb.History(sym,start,end)
    -> PINNED par resolution de variable-borne litterale (Crypto-MultiCanal)."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nstart_date = datetime(2022, 1, 1)\nend_date = datetime(2025, 4, 21)"),
        ("code", "h = qb.History('BTC', start_date, end_date, Resolution.Hour)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "PINNED"


# --- Falsifiabilité : self.History d'un backtest n'est PAS du drift ------

def test_self_history_in_qcalgorithm_not_drift(tmp_path):
    """self.History(sym, N) dans un QCAlgorithm s'ancre sur self.Time (backtest
    loop) -> lookback glissant INTENDU, pas du drift. Receiver 'self' exclu."""
    p = _write(tmp_path, [
        ("code", "class Algo(QCAlgorithm):\n    def initialize(self):\n        self.set_start_date(2015, 1, 1)\n        self.set_end_date(2024, 1, 1)\n    def on_data(self, data):\n        h = self.History('SPY', 252, Resolution.Daily)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "PINNED"
    assert "L" not in r["forms"]


# --- INDÉTERMINÉ ---------------------------------------------------------

def test_indetermine_qc_api_no_form(tmp_path):
    """API QC présente mais aucune forme résolue et pas de set_end -> INDÉTERMINÉ."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()"),
        ("code", "# configure les données plus loin, fenêtre non résolue statiquement\npass"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "INDÉTERMINÉ"


# --- CLI -----------------------------------------------------------------

def test_cli_advisory_exit_zero(tmp_path):
    """Sans --check, le detecteur advisory exit 0 meme avec du drift."""
    import subprocess
    nb = _write(tmp_path, [("code", "qb = QuantBook()\nh = qb.History('SPY', timedelta(365), Resolution.Daily)")])
    r = subprocess.run(
        [sys.executable, str(Path(__file__).resolve().parent.parent / "scan_window_drift.py"),
         str(nb)],
        capture_output=True, text=True,
    )
    assert r.returncode == 0


def test_cli_check_exit_one_on_drift(tmp_path):
    """--check exit 1 si au moins un DRIFT (CI-ready)."""
    import subprocess
    nb = _write(tmp_path, [("code", "qb = QuantBook()\nh = qb.History('SPY', timedelta(365), Resolution.Daily)")])
    r = subprocess.run(
        [sys.executable, str(Path(__file__).resolve().parent.parent / "scan_window_drift.py"),
         str(nb), "--check", "--json"],
        capture_output=True, text=True,
    )
    assert r.returncode == 1
    payload = json.loads(r.stdout)
    assert payload["records"][0]["verdict"] == "DRIFT"


# --- Toleration notebooks partiellement malformes (defensive) ----------

def test_tolerate_source_none(tmp_path):
    """Un notebook avec `source: None` ne doit PAS faire crasher le scan.

    Bug trouve firsthand ce cycle (#10230 follow-up) : le tree-scan crashait
    sur tout notebook dont une cellule code avait `source: None` au lieu de
    `[]` ou d'une liste de chaines. Sans garde defensive, `"".join(None)`
    leve `TypeError: can only join an iterable`, et le directory-scan s'arrete
    net -> acceptance "lancer sur l'arbre QC entier" non couverte.
    """
    p = tmp_path / "nb.ipynb"
    p.write_text(json.dumps({
        "cells": [
            {"cell_type": "code", "source": None, "metadata": {}, "outputs": []},
        ],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }))
    r = classify_notebook(p)
    assert r["error"] is None
    assert r["verdict"] == "N-A"  # pas d'API QC dans une source vide


def test_tolerate_source_list_with_none_entries(tmp_path):
    """Une cellule `source: [None, 'x = 1\\n']` ne doit PAS crasher non plus.

    nbformat spec autorise `string | list[string]` ; en pratique on trouve
    des listes mixtes (None + str) sur des notebooks generes par d'anciens
    pipelines. Le filtre `s for s in src if isinstance(s, str)` tombe en
    cascade sur la liste et preserve les chaines exploitables.
    """
    p = tmp_path / "nb.ipynb"
    p.write_text(json.dumps({
        "cells": [
            {"cell_type": "code", "source": [None, "qb = QuantBook()\n"],
             "metadata": {}, "outputs": []},
        ],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }))
    r = classify_notebook(p)
    assert r["error"] is None
    # qb = QuantBook() matche l'API QC -> verdict != N-A
    assert r["verdict"] in {"DRIFT", "PINNED", "INDÉTERMINÉ"}


def test_tolerate_mixed_cells_in_tree(tmp_path):
    """Un repertoire mixte (notebooks valides + cellules None-source) scanne
    sans crash et produit un record par notebook (#10230 follow-up acceptance
    'lancer sur l'arbre QC entier')."""
    # 3 notebooks : valide + None-source + list-None-source
    for name, src in [
        ("a.ipynb", "qb = QuantBook()\nh = qb.History('SPY', timedelta(365), Resolution.Daily)"),
        ("b.ipynb", None),  # source: None
        ("c.ipynb", [None, "qb = QuantBook()\n"]),
    ]:
        if isinstance(src, str):
            cells = [{"cell_type": "code", "source": src.splitlines(keepends=True),
                      "metadata": {}, "outputs": []}]
        else:
            cells = [{"cell_type": "code", "source": src, "metadata": {}, "outputs": []}]
        (tmp_path / name).write_text(json.dumps({
            "cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
        }))

    # Simulate tree-scan : itere, classifie chacun
    results = [classify_notebook(p) for p in sorted(tmp_path.rglob("*.ipynb"))]
    assert len(results) == 3
    # Aucun crash, tous ont un verdict
    assert all(r["error"] is None for r in results)
    assert all(r["verdict"] is not None for r in results)

def test_cli_directory_arg_scans_tree_not_crash(tmp_path):
    """Un chemin de répertoire scanne tous les .ipynb dedans (acceptance #10230 :
    « lancer sur l'arbre QC entier ») au lieu de crasher en ERREUR.

    Régression : avant ce fix, ``main`` appelait ``classify_notebook(dir_path)``
    qui faisait ``dir.read_text()`` -> IsADirectoryError -> verdict ERREUR.
    """
    import subprocess
    # arbre synthétique : 2 notebooks (1 DRIFT timedelta, 1 N-A sans API QC)
    # + un sous-dossier + un .ipynb_checkpoints (qui doit être exclu).
    sub = tmp_path / "sub"
    sub.mkdir()
    drift_cells = [("code", "qb = QuantBook()\nh = qb.History('SPY', timedelta(365), Resolution.Daily)")]
    na_cells = [("code", "import pandas as pd\nprint('no QC api here')")]
    (tmp_path / "drift.ipynb").write_text(json.dumps(_nb(drift_cells)), encoding="utf-8")
    (sub / "na.ipynb").write_text(json.dumps(_nb(na_cells)), encoding="utf-8")
    checkpoints = tmp_path / ".ipynb_checkpoints"
    checkpoints.mkdir()
    (checkpoints / "ignored.ipynb").write_text(json.dumps(_nb(drift_cells)), encoding="utf-8")

    r = subprocess.run(
        [sys.executable, str(Path(__file__).resolve().parent.parent / "scan_window_drift.py"),
         str(tmp_path), "--json"],
        capture_output=True, text=True,
    )
    assert r.returncode == 0, f"directory scan crashed: {r.stderr}"
    payload = json.loads(r.stdout)
    records = payload["records"]
    # 2 notebooks classés (le checkpoints est exclu), aucun verdict ERREUR.
    assert len(records) == 2, f"expected 2 records (checkpoints excluded), got {len(records)}: {records}"
    verdicts = {rec["verdict"] for rec in records}
    assert "ERREUR" not in verdicts, f"directory path crashed a record: {records}"
    assert verdicts == {"DRIFT", "N-A"}, f"expected DRIFT+N-A, got {verdicts}"


# --- Forme L ancree sur un set_start_date litteral (mecanisme A, #8772) ----
def test_lookback_anchored_on_literal_start_is_pinned(tmp_path):
    """qb.set_start_date(2020,1,1) puis qb.history(N) -> PINNED : les N barres
    se comptent depuis qb.Time = 2020-01-01, la fenetre ne glisse pas."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nqb.set_start_date(2020, 1, 1)\nqb.set_end_date(2024, 12, 31)\nspy = qb.add_equity('SPY').symbol"),
        ("code", "history = qb.history(spy, 365*5, Resolution.DAILY)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "PINNED", r
    assert "L" not in r["forms"]
    assert [h["lookback"] for h in r["anchored_lookbacks"]] == ["365*5"]


def test_lookback_anchor_same_cell_before_call(tmp_path):
    """SetStartDate plus haut dans la meme cellule ancre aussi (casse C#)."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nqb.SetStartDate(datetime(2020, 1, 1))\nqb.SetEndDate(2024, 12, 31)\nh = qb.History(['SPY'], 252, Resolution.Daily)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "PINNED", r


def test_lookback_start_after_call_still_drifts(tmp_path):
    """Falsifiabilite : un set_start_date pose APRES l'appel n'ancre rien."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nh = qb.history('SPY', 252, Resolution.DAILY)"),
        ("code", "qb.set_start_date(2020, 1, 1)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "L" in r["forms"]


def test_lookback_non_literal_start_still_drifts(tmp_path):
    """Falsifiabilite : un set_start_date relatif a l'horloge n'ancre rien."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nqb.set_start_date(datetime.now() - timedelta(days=365))"),
        ("code", "h = qb.history('SPY', 252, Resolution.DAILY)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "L" in r["forms"]


def test_lookback_other_receiver_still_drifts(tmp_path):
    """Falsifiabilite : l'ancre doit porter sur le meme receiver."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nqb2 = QuantBook()\nqb2.set_start_date(2020, 1, 1)"),
        ("code", "h = qb.history('SPY', 252, Resolution.DAILY)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert "L" in r["forms"]


# --- Forme N par periode yfinance (mecanisme B, #8772) ---------------------
def test_yfinance_period_is_drift_n_even_with_anchored_lookback(tmp_path):
    """Le repli yf.Ticker(t).history(period='5y') se compte depuis NOW : il
    derive meme quand le chemin QuantBook est ancre (Alpha-Correlation-Analysis)."""
    p = _write(tmp_path, [
        ("code", "qb = QuantBook()\nqb.set_start_date(2020, 1, 1)\nqb.set_end_date(2024, 12, 31)"),
        ("code", "try:\n    h = qb.History(sym, 365*5, Resolution.Daily)\nexcept Exception:\n"
                 "    raw = yf.Ticker('SPY').history(period=\"5y\", auto_adjust=True)"),
    ])
    r = classify_notebook(p)
    assert r["verdict"] == "DRIFT"
    assert r["forms"] == ["N"]
    assert len(r["anchored_lookbacks"]) == 1
