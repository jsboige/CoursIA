"""Tests du garde-fou des contraintes du verrou d'apprentissage (#31519).

Le verrou `requirements-learning.lock.txt` est le point de fuite silencieux de
la chaine `semantic-kernel -> openapi-core -> werkzeug` : une hausse de
`werkzeug` y echoue a la resolution avec un message qui ne nomme pas la cause.
Ce teste verrouille les quatre regles du garde-fou (R1 a R4) sur des
combinaisons synthetiques, et verifie que le verrou **commite** reste
coherent (regle R1/R2/R3).

Chargement du module : meme mecanisme que `test_check_eol_blobs.py` (le
script n'est pas dans un package).
"""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest

_HERE = Path(__file__).resolve().parent
_MOD_PATH = _HERE.parent / "ci" / "check_learning_lock_constraints.py"
_spec = importlib.util.spec_from_file_location("check_learning_lock_constraints", _MOD_PATH)
assert _spec is not None and _spec.loader is not None
mod = importlib.util.module_from_spec(_spec)
sys.modules["check_learning_lock_constraints"] = mod
_spec.loader.exec_module(mod)


# --- Tests du parseur de verrou ---


def test_parse_lock_lit_les_trois_epinglages_surveilles() -> None:
    text = (
        "openapi-core==0.19.5 \\\n"
        "    --hash=sha256:aaa \\\n"
        "    --hash=sha256:bbb\n"
        "semantic-kernel==1.47.0 \\\n"
        "    --hash=sha256:ccc\n"
        "werkzeug==3.1.1 \\\n"
        "    --hash=sha256:ddd\n"
    )
    pinned = mod.parse_lock(text)
    assert pinned["openapi-core"] == "0.19.5"
    assert pinned["semantic-kernel"] == "1.47.0"
    assert pinned["werkzeug"] == "3.1.1"


def test_parse_lock_ignore_les_lignes_de_continuation() -> None:
    """Les lignes `--hash=` ne doivent pas devenir un epinglage."""
    text = "werkzeug==3.1.1 \\\n    --hash=sha256:ddd\n"
    assert mod.parse_lock(text) == {"werkzeug": "3.1.1"}


def test_parse_lock_normalise_le_nom_pep_503() -> None:
    text = "Flask_SQLAlchemy==3.1.1\n"
    assert mod.parse_lock(text) == {"flask-sqlalchemy": "3.1.1"}


# --- Tests des regles ---


def _rules(verdict: dict) -> set[str]:
    return {entry["rule"] for entry in verdict["errors"]}


def test_r1_openapi_0195_avec_werkzeug_319_est_unsatisfaisable() -> None:
    """Le cas exact de dependabot (#27673) : werkzeug 3.1.9 + openapi-core 0.19.5."""
    verdict = mod._classify(
        {"werkzeug": "3.1.9", "openapi-core": "0.19.5", "semantic-kernel": "1.47.0"}
    )
    assert "R1" in _rules(verdict)


def test_r1_ne_declenche_pas_sur_le_verrou_commite() -> None:
    verdict = mod._classify(
        {"werkzeug": "3.1.1", "openapi-core": "0.19.5", "semantic-kernel": "1.47.0"}
    )
    assert "R1" not in _rules(verdict)


def test_r2_openapi_0194_avec_werkzeug_319_casse_a_l_execution() -> None:
    """La resolution aboutit, l'execution casse : c'est le piege du contournement."""
    verdict = mod._classify({"werkzeug": "3.1.9", "openapi-core": "0.19.4"})
    assert "R2" in _rules(verdict)


def test_r2_ne_declenche_pas_avec_openapi_0200() -> None:
    """`openapi-core>=0.20.0` accepte `werkzeug>=3.1.9`."""
    verdict = mod._classify({"werkzeug": "3.1.9", "openapi-core": "0.20.0"})
    assert "R2" not in _rules(verdict)


def test_r3_semantic_kernel_avec_openapi_020_est_impossible() -> None:
    """Aucune version publiee de `semantic-kernel` n'admet `openapi-core>=0.20`."""
    verdict = mod._classify(
        {"werkzeug": "3.1.9", "openapi-core": "0.20.0", "semantic-kernel": "1.47.0"}
    )
    assert "R3" in _rules(verdict)


def test_la_cible_de_31519_sans_semantic_kernel_est_coherente() -> None:
    """`werkzeug 3.1.9` + `openapi-core 0.20.0`, sans `semantic-kernel` : OK."""
    verdict = mod._classify({"werkzeug": "3.1.9", "openapi-core": "0.20.0"})
    assert verdict["errors"] == []
    assert verdict["warnings"] == []


def test_r4_signale_le_werkzeug_avant_le_correctif_cve() -> None:
    verdict = mod._classify({"werkzeug": "3.1.1"})
    warnings = {entry["rule"] for entry in verdict["warnings"]}
    assert "R4" in warnings


def test_r4_silencieux_a_partir_du_correctif_cve() -> None:
    verdict = mod._classify({"werkzeug": "3.1.4"})
    warnings = {entry["rule"] for entry in verdict["warnings"]}
    assert "R4" not in warnings


def test_note_d_impasse_nomme_la_voie_de_sortie() -> None:
    verdict = mod._classify(
        {"werkzeug": "3.1.1", "openapi-core": "0.19.5", "semantic-kernel": "1.47.0"}
    )
    notes = {entry["rule"] for entry in verdict["notes"]}
    assert "N2" in notes


# --- Test d'integration : le verrou commite ---


def test_le_verrou_commite_est_coherent() -> None:
    """Le verrou versionne ne doit jamais porter une contrainte non satisfaite."""
    lock = mod.DEFAULT_LOCK
    assert lock.is_file(), f"verrou absent : {lock}"
    verdict = mod._classify(mod.parse_lock(lock.read_text(encoding="utf-8")))
    assert verdict["errors"] == [], verdict["errors"]


# --- Tests de la CLI ---


def test_cli_sort_1_sur_un_verrou_incoherent(tmp_path: Path) -> None:
    lock = tmp_path / "lock.txt"
    lock.write_text(
        "openapi-core==0.19.5\nsemantic-kernel==1.47.0\nwerkzeug==3.1.9\n",
        encoding="utf-8",
    )
    assert mod.main(["--lock", str(lock)]) == 1


def test_cli_sort_0_sur_un_verrou_coherent(tmp_path: Path) -> None:
    lock = tmp_path / "lock.txt"
    lock.write_text(
        "openapi-core==0.20.0\nwerkzeug==3.1.9\n", encoding="utf-8"
    )
    assert mod.main(["--lock", str(lock)]) == 0


def test_cli_json_est_parseable(tmp_path: Path) -> None:
    lock = tmp_path / "lock.txt"
    lock.write_text("werkzeug==3.1.9\nopenapi-core==0.19.5\n", encoding="utf-8")
    completed = subprocess.run(
        [sys.executable, str(_MOD_PATH), "--lock", str(lock), "--json"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    assert completed.returncode == 1
    payload = json.loads(completed.stdout)
    assert payload["status"] == "KO"
    assert payload["pinned"]["werkzeug"] == "3.1.9"
    assert payload["errors"], payload


def test_cli_verrou_absent_sort_2(tmp_path: Path) -> None:
    assert mod.main(["--lock", str(tmp_path / "absent.txt")]) == 2
