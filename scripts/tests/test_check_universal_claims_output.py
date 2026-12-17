#!/usr/bin/env python3
"""Témoins aveugles de la confrontation vainqueur/sortie (#32488).

Chaque témoin est DISCRIMINANT : il passe sur une sortie cohérente et
rouge sur une sortie contredite -- un organe cassé (qui ne trouve rien)
ou bruyant (qui signale tout) échoue au moins ici.

Le cas fondateur (Tweety-02-Basic-Logics-Python, cellules 22/23) est
reproduit en synthèse : une table « Vainqueur » contredisant la sortie
committée. Les carnets réels ne sont PAS épinglés (ils seront corrigés
par la campagne ; un témoin pinné sur l'état actuel casserait au fix).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from universal_claims import (  # noqa: E402
    check_notebook,
    extract_evidence,
    extract_winner_claims,
    instances_match,
    normalize_entity,
)


def _stream_cell(text: str, exec_count: int = 1) -> dict:
    return {
        "cell_type": "code",
        "execution_count": exec_count,
        "outputs": [{"output_type": "stream", "name": "stdout", "text": text}],
        "source": ["# bench\n"],
    }


def _md_cell(source: str) -> dict:
    return {"cell_type": "markdown", "source": source}


# ---------------------------------------------------------------------------
# Témoin 1 (positif) : la table contredit la sortie explicite.
# ---------------------------------------------------------------------------

def test_contradiction_with_explicit_winner_line() -> None:
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Pigeonhole (UNSAT) ---\n"
                "    solverA : UNSAT  400.00ms\n"
                "    solverB : UNSAT  300.00ms\n"
                "- Pigeonhole: SolverB le plus rapide (300.00ms)\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Pigeonhole | SolverA |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CONTRADICTION_DETECTED"
    assert len(result["findings"]) == 1
    f = result["findings"][0]
    assert f["instance"] == "Pigeonhole"
    assert f["declared"] == "SolverA"
    assert f["actual"] == "SolverB"
    assert f["source"] == "explicit"


# ---------------------------------------------------------------------------
# Témoin 2 (négatif) : la table est cohérente avec la sortie.
# ---------------------------------------------------------------------------

def test_consistent_table_is_clean() -> None:
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Pigeonhole (UNSAT) ---\n"
                "    solverA : UNSAT  400.00ms\n"
                "    solverB : UNSAT  300.00ms\n"
                "- Pigeonhole: SolverB le plus rapide (300.00ms)\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Pigeonhole | SolverB |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"
    assert result["claims_scanned"] == 1
    assert result["findings"] == []


# ---------------------------------------------------------------------------
# Témoin 3 : victoire calculée sur les lignes de métrique (pas d'explicite).
# ---------------------------------------------------------------------------

def test_contradiction_from_computed_metrics() -> None:
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Pigeonhole (UNSAT) ---\n"
                "    cadical195 : UNSAT  425.60ms\n"
                "    minisat22  : UNSAT  335.42ms\n"
            ),
            _md_cell(
                "| Test | Vainqueur |\n|---|---|\n"
                "| Pigeonhole 9->8 | CaDiCaL |\n"
            ),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CONTRADICTION_DETECTED"
    f = result["findings"][0]
    assert f["source"] == "computed"
    assert f["actual"] == "minisat22"
    # La normalisation d'entité rend « CaDiCaL » != « minisat22 ».
    assert normalize_entity("CaDiCaL") != normalize_entity("minisat22")


def test_computed_metrics_consistent_is_clean() -> None:
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Pigeonhole (UNSAT) ---\n"
                "    cadical195 : UNSAT  425.60ms\n"
                "    minisat22  : UNSAT  335.42ms\n"
            ),
            _md_cell(
                "| Test | Vainqueur |\n|---|---|\n"
                "| Pigeonhole 9->8 | MiniSat |\n"
            ),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"


# ---------------------------------------------------------------------------
# Témoin 4 : sans preuve, l'organe se tait (précision > rappel).
# ---------------------------------------------------------------------------

def test_no_evidence_is_not_flagged() -> None:
    nb = {
        "cells": [
            _stream_cell("Aucune mesure ici, juste du texte.\n"),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Pigeonhole | SolverA |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"
    assert result["claims_scanned"] == 1
    assert result["findings"] == []


# ---------------------------------------------------------------------------
# Témoin 5 : égalité -> ambigu -> silence.
# ---------------------------------------------------------------------------

def test_tie_is_not_flagged() -> None:
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Pigeonhole (UNSAT) ---\n"
                "    solverA : UNSAT  300.00ms\n"
                "    solverB : UNSAT  300.00ms\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Pigeonhole | SolverA |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"


# ---------------------------------------------------------------------------
# Témoin 6 : table sans colonne vainqueur -> non scannée.
# ---------------------------------------------------------------------------

def test_table_without_winner_column_is_ignored() -> None:
    nb = {
        "cells": [
            _stream_cell("--- Test 1: P (UNSAT) ---\n    s1 : UNSAT  1.00ms\n"),
            _md_cell("| Test | Temps |\n|---|---|\n| P | 1.00ms |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"
    assert result["claims_scanned"] == 0


# ---------------------------------------------------------------------------
# Témoin 7 : table dans un bloc fenced -> ignorée (exemple, pas affirmation).
# ---------------------------------------------------------------------------

def test_fenced_table_is_ignored() -> None:
    nb = {
        "cells": [
            _stream_cell("--- Test 1: P (UNSAT) ---\n    s1 : UNSAT  1.00ms\n"),
            _md_cell(
                "Exemple de table :\n"
                "```\n"
                "| Test | Vainqueur |\n|---|---|\n| P | SolateurPerdu |\n"
                "```\n"
            ),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"
    assert result["claims_scanned"] == 0


# ---------------------------------------------------------------------------
# Témoin 8 : normalisation d'entité et rapprochement d'instances.
# ---------------------------------------------------------------------------

def test_entity_normalization() -> None:
    assert normalize_entity("CaDiCaL") == "cadical"
    assert normalize_entity("cadical195") == "cadical"
    assert normalize_entity("**MiniSat**") == "minisat"
    assert normalize_entity("MiniSat (2.12ms)") == "minisat"
    assert normalize_entity("Solver-A") == "solvera"
    assert normalize_entity("Solver A") == "solvera"
    assert normalize_entity("sat4j") == "sat4j"


def test_instance_matching() -> None:
    assert instances_match("Pigeonhole 9->8 (UNSAT)", "Pigeonhole (UNSAT)")
    assert instances_match("Latin Square 13×13 (SAT)", "Latin Square 13x13")
    assert instances_match("35-Queens (SAT)", "35-Queens (SAT geometrique)")
    assert not instances_match("Pigeonhole", "Latin Square")
    assert not instances_match("", "Pigeonhole")


# ---------------------------------------------------------------------------
# Témoin 9 : forme Tweety-02 (3 instances, 2 contradictions, table double).
# ---------------------------------------------------------------------------

_TWEETY_OUTPUT = (
    "--- Test 1: Pigeonhole 9->8 (UNSAT crafted) ---\n"
    "  72 vars, 297 clauses\n"
    "    cadical195  : UNSAT   425.60ms\n"
    "    glucose42   : UNSAT  3075.10ms\n"
    "    minisat22   : UNSAT   335.42ms\n"
    "\n"
    "--- Test 2: Latin Square 13x13 (SAT combinatoire) ---\n"
    "  2197 vars, 39715 clauses\n"
    "    cadical195  : SAT       2.62ms\n"
    "    glucose42   : SAT       2.71ms\n"
    "    minisat22   : SAT       3.11ms\n"
    "\n"
    "--- Test 3: 35-Queens (SAT geometrique) ---\n"
    "  1225 vars, 69055 clauses\n"
    "    cadical195  : SAT      60.71ms\n"
    "    glucose42   : SAT       4.63ms\n"
    "    minisat22   : SAT       2.12ms\n"
    "\n"
    "Victoires: CaDiCaL=1, Glucose=0, MiniSat=2\n"
    "\n"
    "Conclusion (narrateur data-driven, issu des victoires calculees):\n"
    "- Pigeonhole (UNSAT): MiniSat le plus rapide (335.42ms)\n"
    "- Latin Square 13x13: CaDiCaL le plus rapide (2.62ms)\n"
    "- 35-Queens: MiniSat le plus rapide (2.12ms)\n"
)

_TWEETY_TABLE = (
    "## Interpretation des benchmarks pySAT\n"
    "\n"
    "| Test | Vainqueur | Remarque |\n"
    "|------|-----------|----------|\n"
    "| **Pigeonhole 9->8** (UNSAT) | CaDiCaL | UNSAT crafted difficile |\n"
    "| **Latin Square 13x13** (SAT) | Glucose | Apprentissage de lemmes |\n"
    "| **35-Queens** (SAT) | MiniSat | Geometrie bien exploitee |\n"
    "\n"
    "| Instance | Vainqueur | Ordre de grandeur | Diagnostic |\n"
    "|----------|-----------|-------------------|------------|\n"
    "| Pigeonhole 9->8 (UNSAT) | **CaDiCaL** | CaDiCaL ~7-9x plus rapide | UNSAT |\n"
    "| Latin Square 13x13 (SAT) | **Glucose** | quasi ex-aequo | lemmes prime |\n"
    "| 35-Queens (SAT) | **MiniSat** | MiniSat ~17-20x | geometrie |\n"
)


def test_tweety_shape_two_contradictions_per_table() -> None:
    nb = {"cells": [_stream_cell(_TWEETY_OUTPUT), _md_cell(_TWEETY_TABLE)]}
    result = check_notebook(nb)
    assert result["verdict"] == "CONTRADICTION_DETECTED"
    # 2 tables x 2 contradictions (Pigeonhole + Latin Square) ; 35-Queens OK.
    assert result["claims_scanned"] == 6
    assert len(result["findings"]) == 4
    instances = {f["instance"] for f in result["findings"]}
    assert any("Pigeonhole" in i for i in instances)
    assert any("Latin" in i for i in instances)
    assert not any("Queens" in i for i in instances)
    for f in result["findings"]:
        if "Pigeonhole" in f["instance"]:
            assert f["declared"] == "CaDiCaL"
            assert normalize_entity(f["actual"]) == "minisat"
        else:
            assert f["declared"] == "Glucose"
            assert normalize_entity(f["actual"]) == "cadical"


# ---------------------------------------------------------------------------
# Témoin 10 : la fenêtre de voisinnage borne la preuve.
# ---------------------------------------------------------------------------

def test_window_bounds_evidence() -> None:
    # La preuve est dans une cellule de code PRECEDENTE la table ; la
    # fenêtre de voisinnage (comptee en cellules de code) la borne.
    cells = [
        _stream_cell(
            "--- Test: Bench (UNSAT) ---\n"
            "    solverA : UNSAT  1.00ms\n"
            "    solverB : UNSAT  9.00ms\n"
        ),  # idx 0 : la preuve
        _stream_cell("filler1\n"),  # idx 1
        _stream_cell("filler2\n"),  # idx 2
        _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverB |\n"),
    ]  # idx 3 : la table
    nb = {"cells": cells}
    # window=1 : la seule cellule de code precedente est le filler (idx 2)
    # -> aucune preuve -> pas de constat.
    result = check_notebook(nb, window=1)
    assert result["verdict"] == "CLEAN"
    # window=3 : idx 2, 1, 0 -> la preuve (idx 0) est dans la fenetre
    # -> contradiction (declare SolverB, calcule SolverA).
    result = check_notebook(nb, window=3)
    assert result["verdict"] == "CONTRADICTION_DETECTED"


# ---------------------------------------------------------------------------
# Témoin 11 : extraction directe (unités du module pur).
# ---------------------------------------------------------------------------

def test_extract_winner_claims_strips_decoration() -> None:
    src = "| Instance | Vainqueur |\n|---|---|\n| **P** (UNSAT) | **S1** |\n"
    claims = extract_winner_claims(src, 7)
    assert len(claims) == 1
    assert claims[0]["cell_idx"] == 7
    assert claims[0]["instance"] == "P (UNSAT)"
    assert claims[0]["declared"] == "S1"
    assert claims[0]["declared_norm"] == "s1"


def test_extract_evidence_kinds() -> None:
    out = (
        "--- Test: P (UNSAT) ---\n"
        "    s1 : UNSAT  2.00ms\n"
        "- P: s1 le plus rapide (2.00ms)\n"
    )
    ev = extract_evidence(out, 3)
    kinds = {e["kind"] for e in ev}
    assert kinds == {"metric", "explicit"}
    metric = next(e for e in ev if e["kind"] == "metric")
    assert metric["entity"] == "s1"
    assert metric["value"] == 2.0
    assert metric["unit"] == "ms"
    explicit = next(e for e in ev if e["kind"] == "explicit")
    assert explicit["entity"] == "s1"


# ---------------------------------------------------------------------------
# Témoin 12 : CLI -- codes de sortie et JSON.
# ---------------------------------------------------------------------------

def test_cli_exit_codes(tmp_path: Path) -> None:
    import check_universal_claims_output as cli

    bad = tmp_path / "bad.ipynb"
    bad.write_text(json.dumps({
        "cells": [
            _stream_cell("--- Test: Bench (UNSAT) ---\n    solverA : UNSAT  1.00ms\n"),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverB |\n"),
        ]
    }), encoding="utf-8")
    good = tmp_path / "good.ipynb"
    good.write_text(json.dumps({
        "cells": [
            _stream_cell("--- Test: Bench (UNSAT) ---\n    solverA : UNSAT  1.00ms\n"),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverA |\n"),
        ]
    }), encoding="utf-8")

    argv = ["check_universal_claims_output.py", str(bad), "--json"]
    old = sys.argv
    try:
        sys.argv = argv
        assert cli.main() == 1
        sys.argv = ["check_universal_claims_output.py", str(good)]
        assert cli.main() == 0
        sys.argv = ["check_universal_claims_output.py", str(tmp_path / "nope.ipynb")]
        assert cli.main() == 2
    finally:
        sys.argv = old


# ---------------------------------------------------------------------------
# Témoin 13 : contre-exemples de la revue #32527 (review 6383381895) --
# chaque temoin rouge sur l'organe d'avant correction.
# ---------------------------------------------------------------------------

def test_time_unit_normalization_seconds_vs_ms() -> None:
    # Contre-exemple 1 : A 1 s, B 500 ms. Le minimum brut (1 < 500)
    # proclamerait A ; normalise en ms, B (500) bat A (1000).
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Bench (UNSAT) ---\n"
                "    solverA : UNSAT  1.00s\n"
                "    solverB : UNSAT  500.00ms\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverA |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CONTRADICTION_DETECTED"
    f = result["findings"][0]
    assert f["source"] == "computed"
    assert normalize_entity(f["actual"]) == "solverb"
    # La table coherent (B declare) reste propre : 1 s != 500 ms en ms.
    nb_ok = {
        "cells": [
            _stream_cell(
                "--- Test 1: Bench (UNSAT) ---\n"
                "    solverA : UNSAT  1.00s\n"
                "    solverB : UNSAT  500.00ms\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverB |\n"),
        ]
    }
    assert check_notebook(nb_ok)["verdict"] == "CLEAN"


def test_failed_metrics_excluded_from_victory() -> None:
    # Contre-exemple 1 (statut) : le statut etait perdu par la regex --
    # un TIMEOUT a 1 ms ne doit pas battre un UNSAT a 500 ms.
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Bench (UNSAT) ---\n"
                "    solverA : TIMEOUT    1.00ms\n"
                "    solverB : UNSAT    500.00ms\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverA |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CONTRADICTION_DETECTED"
    f = result["findings"][0]
    assert normalize_entity(f["actual"]) == "solverb"
    # Un groupe ou seul un echec existe : aucune victoire classable.
    nb_all_fail = {
        "cells": [
            _stream_cell(
                "--- Test 1: Bench (UNSAT) ---\n"
                "    solverA : FAIL  1.00ms\n"
                "    solverB : ERROR 2.00ms\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverA |\n"),
        ]
    }
    assert check_notebook(nb_all_fail)["verdict"] == "CLEAN"


def test_slowest_is_not_winner_evidence() -> None:
    # Contre-exemple 2 : « Bench : A le plus lent » n'est PAS une preuve
    # de victoire pour A. Avant correction, la table declarant B etait
    # contredite (faux positif) ; apres, aucune preuve -> silence.
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Bench (UNSAT) ---\n"
                "- Bench: SolverA le plus lent\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverB |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"
    assert result["findings"] == []


def test_wins_verb_form_is_evidence() -> None:
    # La forme documentee « X wins » doit matcher (revu #32527 :
    # « winne?rs? » seul exigeait le double n de « winner »).
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Bench (UNSAT) ---\n"
                "- Bench: SolverA wins\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Bench | SolverB |\n"),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CONTRADICTION_DETECTED"
    f = result["findings"][0]
    assert f["source"] == "explicit"
    assert normalize_entity(f["actual"]) == "solvera"


def test_multi_group_instances_not_mixed() -> None:
    # Contre-exemple 3 : « Latin Square 9x9: A » et « Latin Square
    # 13x13: B » -- le premier match ne doit pas etre attribue aux deux
    # instances. Avant correction, la ligne 13x13 etait contredite par
    # la preuve 9x9 (faux positif).
    nb = {
        "cells": [
            _stream_cell(
                "--- Test 1: Latin Square 9x9 ---\n"
                "- Latin Square 9x9: SolverA le plus rapide\n"
                "--- Test 2: Latin Square 13x13 ---\n"
                "- Latin Square 13x13: SolverB le plus rapide\n"
            ),
            _md_cell(
                "| Test | Vainqueur |\n|---|---|\n"
                "| Latin Square 9x9 | SolverA |\n"
                "| Latin Square 13x13 | SolverB |\n"
            ),
        ]
    }
    result = check_notebook(nb)
    assert result["verdict"] == "CLEAN"
    # Instance generique (sans qualificatif) : les deux preuves
    # matchent avec des winners distincts -> ambigu -> abstention.
    nb_generic = {
        "cells": [
            _stream_cell(
                "--- Test 1: Latin Square 9x9 ---\n"
                "- Latin Square 9x9: SolverA le plus rapide\n"
                "--- Test 2: Latin Square 13x13 ---\n"
                "- Latin Square 13x13: SolverB le plus rapide\n"
            ),
            _md_cell("| Test | Vainqueur |\n|---|---|\n| Latin Square | SolverC |\n"),
        ]
    }
    result = check_notebook(nb_generic)
    assert result["verdict"] == "CLEAN"
    assert result["findings"] == []


def test_instance_matching_rejects_conflicting_qualifiers() -> None:
    # Correspondance precise : des qualificatifs numeriques differents
    # sont deux instances distinctes, meme avec le meme nom de famille.
    assert not instances_match("Latin Square 9x9", "Latin Square 13x13")
    assert not instances_match("35-Queens", "36-Queens")
    # Un qualificatif d'un seul cote n'est pas un conflit (flou permis).
    assert instances_match("Pigeonhole 9->8 (UNSAT)", "Pigeonhole (UNSAT)")
    assert instances_match("Latin Square 13x13", "Latin Square 13x13 (SAT)")