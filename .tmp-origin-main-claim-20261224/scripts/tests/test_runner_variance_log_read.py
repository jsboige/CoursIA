#!/usr/bin/env python3
"""Temoin du LECTEUR du log glissant de la garde de variance (#15574).

Le defaut signale par le coordinateur (review de #34132) : l'etape «
Read the rolling log » du workflow avalait son erreur. Elle faisait
`gh api ... 2>/dev/null | base64 -d > log.json` dans un `if` ; le statut
d'un pipeline est celui de sa derniere commande et `base64` reussit sur
une entree vide, donc un ECHEC de lecture (jeton, reseau, 5xx) devenait
« log vide (premier passage) ». La garde mesurait alors une fenetre
VIDE : le critere « 2 fois sur 24 h » ne voyait plus qu'une occurrence et
le runner lent n'etait plus jamais signale. Une panne du lecteur se
lisait comme une absence de donnees.

Ce temoin verifie deux choses :

1. le LECTEUR (`scripts/ci/read_runner_variance_log.py`) distingue l'absence
   du log d'une lecture IMPOSSIBLE, et sort bruyamment dans le second cas ;
2. le WORKFLOW appelle ce lecteur et ne peut plus avaler l'echec.

Le couple de tests `test_l_ancien_pipeline_avale_echec_de_lecture` /
`test_le_lecteur_echoue_bruyamment_sur_le_meme_echec` est le temoin
ROUGE/VERT : **la meme panne**, deux lecteurs, deux veredicts opposes.
"""

from __future__ import annotations

import base64
import json
import shutil
import subprocess
import sys
import types
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "runner-variance-guard.yml"
LECTEUR = REPO_ROOT / "scripts" / "ci" / "read_runner_variance_log.py"

sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import read_runner_variance_log as lecteur  # noqa: E402


def _gh_simule(stdout: str = "", stderr: str = "", code: int = 0):
    """Un `gh api` simule : rend (stdout, stderr, code)."""
    def _run(cmd, **kwargs):  # noqa: ANN001, ANN202
        return types.SimpleNamespace(
            returncode=code, stdout=stdout, stderr=stderr)
    return _run


def _payload(contenu: str) -> str:
    """La reponse de l'API contents pour un contenu donne."""
    return json.dumps({
        "content": base64.b64encode(contenu.encode("utf-8")).decode("ascii"),
        "encoding": "base64",
    })


def _main(monkeypatch, tmp_path, gh, out: Path | None = None) -> int:
    """Rend le code de sortie de la CLI du lecteur, `gh` etant simule."""
    monkeypatch.setattr(lecteur.subprocess, "run", gh)
    cible = out if out is not None else tmp_path / "log.json"
    return lecteur.main([
        "--repo", "jsboige/CoursIA",
        "--path", "runner-variance-log.json",
        "--ref", "data/runner-variance-guard",
        "--out", str(cible),
    ])


# --- Le lecteur ------------------------------------------------------------


def test_le_lecteur_ecrit_le_log_lu(monkeypatch, tmp_path):
    """Lecture reussie : le contenu est ecrit, sortie 0."""
    gh = _gh_simule(stdout=_payload('{"entries": [], "signaled": {}}'))
    cible = tmp_path / "log.json"
    assert _main(monkeypatch, tmp_path, gh, cible) == 0
    assert json.loads(cible.read_text(encoding="utf-8")) == {
        "entries": [], "signaled": {}}


def test_le_lecteur_accepte_un_log_absent(monkeypatch, tmp_path):
    """Log absent (404) : premier passage, log vide, sortie 0."""
    gh = _gh_simule(stderr="gh: Not Found (HTTP 404)\n", code=1)
    cible = tmp_path / "log.json"
    assert _main(monkeypatch, tmp_path, gh, cible) == 0
    assert cible.read_text(encoding="utf-8") == ""


def test_le_lecteur_echoue_bruyamment_sur_une_lecture_impossible(monkeypatch,
                                                                   tmp_path):
    """Lecture impossible (5xx) : sortie 1 et AUCUN log ecrit.

    C'est le coeur du correctif : une panne du lecteur ne doit pas
    laisser un log vide a la place du log -- la mesure porterait alors
    sur une fenetre vide, indistinguable d'une absence de donnees.
    """
    gh = _gh_simule(stderr="gh: HTTP 500\n", code=1)
    cible = tmp_path / "log.json"
    assert _main(monkeypatch, tmp_path, gh, cible) == 1
    assert not cible.exists(), "un log ne doit pas etre ecrit sur une panne"


def test_le_lecteur_echoue_bruyamment_sur_un_jeton_refuse(monkeypatch,
                                                           tmp_path):
    """Un jeton refuse (403) n'est pas une absence de log."""
    gh = _gh_simule(stderr="gh: Forbidden (HTTP 403)\n", code=1)
    cible = tmp_path / "log.json"
    assert _main(monkeypatch, tmp_path, gh, cible) == 1
    assert not cible.exists()


def test_le_lecteur_signale_un_log_corrompu_sans_echouer(monkeypatch,
                                                          tmp_path, capsys):
    """Un log corrompu est signale mais tolere (contrat de l'organe).

    `parse_log_document` rend un etat VIDE sur un document illisible :
    c'est une decision ecrite de l'organe, ce correctif ne la change
    pas. Le signalement evite seulement qu'une corruption passe
    inaperue.
    """
    gh = _gh_simule(stdout=_payload("{ ceci n'est pas du JSON"))
    cible = tmp_path / "log.json"
    assert _main(monkeypatch, tmp_path, gh, cible) == 0
    assert cible.read_text(encoding="utf-8") == "{ ceci n'est pas du JSON"
    assert "ILLISIBLE" in capsys.readouterr().err


def test_le_lecteur_classe_bien_les_echecs():
    """Seul le 404 est une absence ; tout le reste est une panne."""
    assert lecteur.classer_echec("gh: Not Found (HTTP 404)") == "absent"
    assert lecteur.classer_echec("gh: HTTP 500") == "impossible"
    assert lecteur.classer_echec("gh: Forbidden (HTTP 403)") == "impossible"
    assert lecteur.classer_echec("") == "impossible"


# --- Le couple rouge/vert -------------------------------------------------

ANCIEN_PIPELINE = """
set -euo pipefail
gh() { echo "gh: HTTP 500" >&2; return 1; }
if gh api "repos/jsboige/CoursIA/contents/runner-variance-log.json" 2>/dev/null | base64 -d > log.json; then
  echo "lu"
else
  echo "absent"
  : > log.json
fi
"""


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash absent")
def test_l_ancien_pipeline_avale_echec_de_lecture(tmp_path):
    """Le DEFAUT, reproduit : l'echec de lecture devenait un log vide.

    Ce test n'est pas la preuve d'un correctif : il **constate** le
    defaut de l'ancien lecteur, pour que le temoin vert ci-dessous
    soit interpretable (la meme panne, deux veredicts).
    """
    proc = subprocess.run(["bash", "-c", ANCIEN_PIPELINE],
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", cwd=tmp_path)
    assert proc.returncode == 0, "l'ancien lecteur sortait 0"
    assert "absent" in proc.stdout
    assert (tmp_path / "log.json").exists()
    assert (tmp_path / "log.json").read_text(encoding="utf-8") == ""


def test_le_lecteur_echoue_bruyamment_sur_le_meme_echec(monkeypatch,
                                                          tmp_path, capsys):
    """Le VERT : la MEME panne, lue par le lecteur corrige, sort en erreur."""
    gh = _gh_simule(stderr="gh: HTTP 500\n", code=1)
    cible = tmp_path / "log.json"
    assert _main(monkeypatch, tmp_path, gh, cible) == 1
    assert "IMPOSSIBLE" in capsys.readouterr().err
    assert not cible.exists()


# --- Le contrat du workflow -----------------------------------------------


def _etape_lecture_log() -> str:
    """Le corps bash de l'etape « Read the rolling log »."""
    import yaml

    workflow = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    etapes = workflow["jobs"]["measure-and-signal"]["steps"]
    return next(e["run"] for e in etapes
                if "Read the rolling log" in str(e.get("name") or ""))


def test_le_workflow_appelle_le_lecteur():
    """L'etape appelle le lecteur, qui sort bruyamment sur une panne."""
    etape = _etape_lecture_log()
    assert "read_runner_variance_log.py" in etape
    assert "--ref" in etape and "--out" in etape


def test_le_workflow_ne_peut_plus_avaler_l_echec_de_lecture():
    """Le pipeline qui masquait l'echec de lecture a disparu.

    `gh api ... 2>/dev/null | base64 -d` : avec `pipefail` le pipeline
    echoue bien, mais le `if` le confondait avec « pas de log » et
    ecrivait un log VIDE -- l'echec de `gh` etait donc lu comme une
    absence de donnees. Les commentaires sont ignores : ce qui compte
    est le CODE de l'etape.
    """
    code = "\n".join(ligne for ligne in _etape_lecture_log().splitlines()
                     if not ligne.strip().startswith("#"))
    assert "base64" not in code
    assert "2>/dev/null" not in code


def test_le_lecteur_est_dans_le_sparse_checkout():
    """Le lecteur doit etre present dans le checkout du run."""
    import yaml

    workflow = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    etapes = workflow["jobs"]["measure-and-signal"]["steps"]
    checkouts = [e for e in etapes if str(e.get("uses") or "").startswith("actions/checkout")]
    assert checkouts, "le workflow ne fait pas de checkout"
    sparse = checkouts[0]["with"]["sparse-checkout"]
    assert "scripts/ci" in sparse
    assert LECTEUR.is_file()


if __name__ == "__main__":
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
            except pytest.skip.Exception:
                print(f"SKIP {name}")
                continue
            print(f"PASS {name}")
    print("ALL_TESTS_PASSED")
