"""Portes de `scripts/ci/run_absorbed_gate.py` (#25510, tranche 61).

Chaque porte absorbee garde deux temoins : une entree fautive qui la fait rougir,
une entree saine qui la laisse verte. Les organes appeles ont leurs propres tests ;
ici on epingle la TRADUCTION -- code de sortie, rapport illisible, corps de PR --,
c'est-a-dire ce que le shell des workflows faisait et qu'un argv ne peut pas porter.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "ci" / "run_absorbed_gate.py"

_spec = importlib.util.spec_from_file_location("run_absorbed_gate", SCRIPT)
assert _spec and _spec.loader
gate = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(gate)


def fini(rc: int = 0, out: str = "", err: str = "") -> subprocess.CompletedProcess[str]:
    return subprocess.CompletedProcess(args=[], returncode=rc, stdout=out, stderr=err)


def git(repo: Path, *args: str) -> str:
    env = dict(
        os.environ,
        GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
        GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL=os.devnull,
    )
    done = subprocess.run(["git", "-C", str(repo), *args], env=env, capture_output=True,
                          text=True, encoding="utf-8", check=True)
    return done.stdout.strip()


# --- twin-attestation-name ---------------------------------------------------
def test_long_components_mesure_le_composant_et_pas_le_chemin() -> None:
    court = "/".join(["a" * 100] * 3)
    assert gate.long_components([court]) == []
    assert gate.long_components(["d/" + "b" * 151, "d/" + "b" * 151]) == ["b" * 151]
    assert gate.long_components(["d/" + "b" * 150]) == []


@pytest.mark.parametrize(("longueur", "attendu"), [(155, 1), (90, 0)])
def test_nom_d_attestation(tmp_path: Path, monkeypatch, capsys, longueur: int, attendu: int) -> None:
    # L'arbre est lu dans git, pas sur le disque : `update-index --cacheinfo` cree
    # l'entree sans materialiser un fichier que Windows refuserait.
    git(tmp_path, "init", "-q")
    blob = subprocess.run(["git", "-C", str(tmp_path), "hash-object", "-w", "--stdin"],
                          input="x", capture_output=True, text=True, encoding="utf-8",
                          errors="replace", check=True).stdout.strip()
    nom = "n" * (longueur - 5) + ".yaml"
    git(tmp_path, "update-index", "--add", "--cacheinfo",
        f"100644,{blob},{gate.ATTESTATION_DIR}{nom}")
    git(tmp_path, "commit", "-q", "-m", "x")
    monkeypatch.chdir(tmp_path)
    assert gate.main(["twin-attestation-name"]) == attendu
    assert ("::error" in capsys.readouterr().out) is bool(attendu)


def test_nom_d_attestation_hors_depot_rougit(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(gate, "run", lambda *a, **k: fini(128, err="not a git repository"))
    assert gate.main(["twin-attestation-name"]) == 1


# --- twin-index-collision ----------------------------------------------------
@pytest.mark.parametrize(("sortie", "attendu"), [
    (json.dumps({"gate_fail": False, "refs": ["HEAD"]}), 0),
    (json.dumps({"gate_fail": True, "gate_reasons": [{"pair": "p", "index": 3, "names": ["a"]}]}), 1),
    ("", 1),
    ("Traceback", 1),
    ("[]", 1),
])
def test_collision_d_index_lit_le_rapport(sortie: str, attendu: int) -> None:
    assert gate.report_twin_index(0, sortie, "") == attendu


def test_revendications_illisibles_n_eteignent_pas_la_porte(monkeypatch, capsys) -> None:
    appels: list[list[str]] = []

    def faux_run(argv, **_):
        appels.append(argv)
        if "twin_open_claims.py" in argv[1]:
            return fini(1, err="HTTP 502")
        return fini(0, json.dumps({"gate_fail": True, "gate_reasons": []}))

    monkeypatch.setattr(gate, "run", faux_run)
    assert gate.main(["twin-index-collision", "--base", "b", "--head", "h", "--pr", "7"]) == 1
    assert "--open-claims" not in appels[1]
    assert "Twin ordinal claims illisibles" in capsys.readouterr().out


def test_revendications_lues_sont_transmises(monkeypatch) -> None:
    appels: list[list[str]] = []

    def faux_run(argv, **_):
        appels.append(argv)
        if "twin_open_claims.py" in argv[1]:
            return fini(0, "{}")
        return fini(0, json.dumps({"gate_fail": False}))

    monkeypatch.setattr(gate, "run", faux_run)
    assert gate.main(["twin-index-collision", "--base", "b", "--head", "h", "--pr", "7"]) == 0
    assert appels[1][appels[1].index("--head-pr") + 1] == "7"
    assert "--open-claims" in appels[1]


# --- twin-attestation-orphan -------------------------------------------------
@pytest.mark.parametrize(("rc", "sortie", "attendu"), [
    (0, json.dumps({"gate_fail": False, "examines": 1}), 0),
    (1, json.dumps({"gate_fail": True, "orphelines": [
        {"attestation": "a/0001-x.yaml", "cle": "python_sha", "sha": "f" * 40}]}), 1),
    # Rapport lisible et code 2 : la porte ne se prononce pas, elle avertit.
    (2, json.dumps({"gate_fail": False}), 0),
    # Code 2 SANS rapport : c'est l'attestation malformee, rouge comme a l'origine.
    (2, "", 1),
    (0, "Traceback", 1),
    (0, "[]", 1),
])
def test_orphelines_lisent_le_rapport_avant_le_code(rc: int, sortie: str, attendu: int) -> None:
    assert gate.report_twin_orphans(rc, sortie, "") == attendu


def _depot_d_attestation(repo: Path, attestation: str) -> tuple[str, str]:
    """Base vide, puis une tete qui ajoute une paire et son attestation."""
    git(repo, "init", "-q")
    git(repo, "commit", "-q", "--allow-empty", "-m", "base")
    base = git(repo, "rev-parse", "HEAD")
    registre = repo / "scripts" / "notebook_tools" / "twin_pairs.d"
    (registre / "paire").mkdir(parents=True)
    (registre / "paire.yaml").write_text(
        "- python: a.ipynb\n  csharp: b.ipynb\n", encoding="utf-8")
    (registre / "paire" / "0001-scelle.yaml").write_text(attestation, encoding="utf-8")
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "tete")
    return base, git(repo, "rev-parse", "HEAD")


@pytest.mark.parametrize(("attestation", "attendu"), [
    # Une attestation en forme de LISTE : l'organe rend 2 sans aucun JSON.
    ("- python_sha: abc\n", 1),
    ("note: rien a sceller\n", 0),
])
def test_orphelines_attestation_malformee_rougit(tmp_path: Path, monkeypatch, capsys,
                                                 attestation: str, attendu: int) -> None:
    pytest.importorskip("yaml")
    base, tete = _depot_d_attestation(tmp_path, attestation)
    monkeypatch.chdir(tmp_path)
    assert gate.main(["twin-attestation-orphan", "--base", base, "--head", tete]) == attendu
    sortie = capsys.readouterr().out
    assert ("Twin attestation orphan report unparseable" in sortie) is bool(attendu)


# --- new-notebook-ids --------------------------------------------------------
def _ids(monkeypatch, *reponses: subprocess.CompletedProcess[str]) -> int:
    suite = iter(reponses)
    monkeypatch.setattr(gate, "run", lambda *a, **k: next(suite))
    return gate.main(["new-notebook-ids", "--base", "b"])


def test_identifiants_les_quatre_sorties(monkeypatch) -> None:
    diff = fini(0, "A\tMyIA.AI.Notebooks/x.ipynb\n")
    assert _ids(monkeypatch, fini(0, "")) == 0
    assert _ids(monkeypatch, diff, fini(0, "")) == 0
    assert _ids(monkeypatch, diff, fini(0, "A\tx.ipynb\n"), fini(0, "ok")) == 0
    assert _ids(monkeypatch, diff, fini(0, "A\tx.ipynb\n"), fini(1, "sans id")) == 1


def test_identifiants_les_pannes_rougissent(monkeypatch) -> None:
    diff = fini(0, "A\tMyIA.AI.Notebooks/x.ipynb\n")
    assert _ids(monkeypatch, fini(128, err="bad revision")) == 1
    assert _ids(monkeypatch, diff, fini(2, "", "base inconnue")) == 1


# --- kernel-drift ------------------------------------------------------------
def test_derive_de_kernel_passe_le_corps_et_le_verdict(tmp_path: Path, monkeypatch) -> None:
    vus: list[str] = []

    def faux_run(_argv, env=None, **_):
        vus.append(env["PR_BODY_FILE"])
        return fini(1 if len(vus) > 1 else 0)

    monkeypatch.setattr(gate, "run", faux_run)
    corps = tmp_path / "corps.md"
    corps.write_text("## Diagnostic derive", encoding="utf-8")
    assert gate.main(["kernel-drift", "--base", "b", "--body-file", str(corps)]) == 0
    assert vus[0] == str(corps)
    # Sans corps : un chemin ABSENT, jamais le `/tmp/pr_body` d'un autre run.
    assert gate.main(["kernel-drift", "--base", "b"]) == 1
    assert not Path(vus[1]).exists()


# --- notebook-structure ------------------------------------------------------
def _carnet(**remplace) -> dict:
    cellule = {"cell_type": "markdown", "id": "abc", "metadata": {}, "source": ["x"], **remplace}
    return {"cells": [cellule], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}


@pytest.mark.parametrize(("contenu", "verdict"), [
    (json.dumps(_carnet()), "OK"),
    ("{", "FAIL"),
    (json.dumps(_carnet(id="")), "FAIL"),
    (json.dumps(_carnet(id="a b")), "FAIL"),
    (json.dumps(_carnet(inconnu=1)), "WARN"),
])
def test_bareme_de_structure(tmp_path: Path, contenu: str, verdict: str) -> None:
    pytest.importorskip("nbformat")
    fichier = tmp_path / "n.ipynb"
    fichier.write_text(contenu, encoding="utf-8")
    assert gate.validate_notebook(fichier)[0] == verdict


@pytest.mark.parametrize(("rapport", "attendu"), [
    (fini(0, json.dumps([{"violations": []}])), 0),
    (fini(1, json.dumps([{"violations": [1, 2]}])), 0),
    (fini(1, "", "ImportError"), 1),
    (fini(0, "{tronque"), 1),
    (fini(0, "[]"), 1),
])
def test_balayage_c2_avertit_mais_un_scanner_mort_bloque(monkeypatch, rapport, attendu) -> None:
    monkeypatch.setattr(gate, "run", lambda *a, **k: rapport)
    assert gate.check_c2() == attendu


def test_arbre_ampute_rougit(tmp_path: Path, monkeypatch) -> None:
    pytest.importorskip("nbformat")
    carnet = tmp_path / gate.NOTEBOOK_TREE / "a.ipynb"
    carnet.parent.mkdir()
    carnet.write_text(json.dumps(_carnet()), encoding="utf-8")
    monkeypatch.setattr(gate, "run", lambda *a, **k: fini(0, f"{gate.NOTEBOOK_TREE}/a.ipynb\n"))
    monkeypatch.chdir(tmp_path)
    assert gate.check_structure("b", tmp_path) == 1
    monkeypatch.setattr(gate, "NOTEBOOK_FLOOR", 1)
    assert gate.check_structure("b", tmp_path) == 0


# --- math-render -------------------------------------------------------------
@pytest.mark.parametrize(("rc", "attendu"), [(0, 0), (1, 0), (2, 1), (-9, 1)])
def test_rendu_math_erreur_du_detecteur_rouge(monkeypatch, rc: int, attendu: int) -> None:
    monkeypatch.setattr(gate, "run", lambda *a, **k: fini(rc))
    assert gate.main(["math-render", "--base", "b", "--head", "h"]) == attendu


# --- cablage -----------------------------------------------------------------
def test_chaque_porte_est_au_registre() -> None:
    """Une sous-commande que personne n'appelle est un verdict perdu."""
    yaml = pytest.importorskip("yaml")
    brut = (ROOT / "scripts/ci/fast_lane_registry.d/tranche61.yaml").read_text(encoding="utf-8")
    appelees = set()
    for garde in yaml.safe_load(brut)["guards"]:
        argv = [str(jeton) for jeton in garde["argv"]]
        if any(jeton.endswith("run_absorbed_gate.py") for jeton in argv):
            position = next(i for i, j in enumerate(argv) if j.endswith("run_absorbed_gate.py"))
            appelees.add(argv[position + 1])
    offertes = set()
    for action in gate.build_parser()._actions:
        if isinstance(getattr(action, "choices", None), dict):
            offertes |= set(action.choices)
    assert appelees == offertes


def test_sous_commande_inconnue_refusee() -> None:
    done = subprocess.run([sys.executable, str(SCRIPT), "inconnue"], capture_output=True, check=False)
    assert done.returncode == 2
