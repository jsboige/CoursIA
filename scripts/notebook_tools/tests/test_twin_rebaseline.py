"""Contrat du rebaseline content-free META-ONLY (#32027, tranche 2 de #31988).

Depot git synthetique hermetique (aucun reseau). Le scenario fondateur : une
attestation cite un blob SHA dont le commit n'est PLUS ancre de `main`
(orphelin par squash), alors que l'empreinte de contenu `content_<side>_sha`
est identique au contenu courant -- le verdict META-ONLY de
`check_twin_attestation_squash.py`. Le rebaseline reecrit UNIQUEMENT la ligne
`<side>_sha` vers le blob courant ; `date`, `by` et les empreintes de contenu
sont preserves. Un vrai changement de contenu (ou une empreinte absente) est
REFUSE -- le rebaseline ne masque jamais un drift.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(
    0, str(Path(__file__).resolve().parents[1])
)

from jumeaux import twin_rebaseline as mod  # noqa: E402
from check_twin_parity import _content_sha  # noqa: E402

PY = "MyIA.AI.Notebooks/Serie/A-01-Python.ipynb"
CS = "MyIA.AI.Notebooks/Serie/A-01-CSharp.ipynb"
PAIR = "serie-a-01"
REG = "scripts/notebook_tools/twin_pairs.d"


def _git(repo: Path, *args: str) -> str:
    proc = subprocess.run(["git", "-c", "core.quotePath=false", *args], cwd=repo, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")
    assert proc.returncode == 0, f"git {' '.join(args)} : {proc.stderr}"
    return proc.stdout


def _write(path: Path, contenu: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(contenu, encoding="utf-8")


def _blob(repo: Path, path: str, ref: str = "HEAD") -> str:
    return _git(repo, "ls-tree", ref, "--", path).split()[2]


def _carnet(cellules: list[str], identifiant: str | None = None) -> str:
    """Carnet JSON : cellules + `metadata` de niveau carnet (la frappe
    d'identifiants ne change QUE cette metadata -- le contenu pedagogique est
    identique, l'empreinte `content_*_sha` ne bouge pas)."""
    import json
    metadata: dict = {"coursia": {"id": identifiant}} if identifiant else {}
    return json.dumps(
        {"cells": [{"cell_type": "markdown", "source": [texte]}
                   for texte in cellules],
         "nbformat": 4, "nbformat_minor": 5, "metadata": metadata},
        indent=1, ensure_ascii=False,
    ) + "\n"


def _registre(repo: Path, py_sha: str, cs_sha: str,
              c_py: str | None, c_cs: str | None) -> None:
    """Fichier de paire + attestation file-per-audit (#14911) enregistrant les
    blobs et empreintes donnes. Empreinte `None` = cle absente (forme legacy)."""
    reg = repo / REG
    _write(reg / f"{PAIR}.yaml",
           f'- name: "Serie A 01"\n'
           f'  family: Serie\n'
           f'  python: {PY}\n'
           f'  csharp: {CS}\n')
    lignes = ["date: '2026-12-01'", "by: lane",
              f"python_sha: {py_sha}", f"csharp_sha: {cs_sha}"]
    if c_py is not None:
        lignes.append(f"content_python_sha: {c_py}")
    if c_cs is not None:
        lignes.append(f"content_csharp_sha: {c_cs}")
    _write(reg / PAIR / "0001-2026-12-01-lane.yaml", "\n".join(lignes) + "\n")


def _audit_file(repo: Path) -> Path:
    return repo / REG / PAIR / "0001-2026-12-01-lane.yaml"


def _main(repo: Path, *args: str) -> int:
    return mod.main(["--repo-root", str(repo), "--registry", str(repo / REG),
                     *args])


def _repo_orphelin(tmp_path: Path, contenu_main: bool = False) -> Path:
    """Depot ou le blob atteste est ORPHELIN : les carnets v1 sont commites sur
    `feat` (jamais fusionnee), `main` porte l'attestation puis des carnets v2
    (metadata seule -- ou un vrai changement de contenu si `contenu_main`).
    Le blob atteste n'est ancre d'aucun commit accessible depuis `main`."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _git(repo, "config", "user.email", "t@example.invalid")
    _git(repo, "config", "user.name", "t")
    _git(repo, "commit", "-q", "--allow-empty", "-m", "init")
    # `feat` : carnets v1 -- les blobs attestes vivent ici.
    _git(repo, "checkout", "-q", "-b", "feat")
    _write(repo / PY, _carnet(["# Titre", "Cellule python"]))
    _write(repo / CS, _carnet(["# Titre", "Cellule csharp"]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "carnets v1")
    sha_py = _blob(repo, PY, "feat")
    sha_cs = _blob(repo, CS, "feat")
    c_py = _content_sha(repo, PY, "feat")
    c_cs = _content_sha(repo, CS, "feat")
    # `main` : registre + attestation (carnets pas encore sur main).
    _git(repo, "checkout", "-q", "main")
    _registre(repo, sha_py, sha_cs, c_py, c_cs)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "registre + attestation")
    # `main` : carnets v2 -- metadata seule (ou vrai changement de contenu).
    if contenu_main:
        _write(repo / PY, _carnet(["# Titre corrige", "Cellule python"]))
        _write(repo / CS, _carnet(["# Titre", "Cellule csharp"]))
    else:
        _write(repo / PY, _carnet(["# Titre", "Cellule python"],
                                  "nb-serie-a-01-python"))
        _write(repo / CS, _carnet(["# Titre", "Cellule csharp"],
                                  "nb-serie-a-01-csharp"))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "main frappe les identifiants")
    return repo


def _repo_tolere(tmp_path: Path) -> Path:
    """Depot ou le blob atteste RESTE ancre de `main` : v1 est commitee
    directement sur `main`, puis v2 (metadata seule) par-dessus. Le blob
    diverge de HEAD mais est accessible depuis un commit ancetre -- metadata-only
    drift deja tolere par verify_recorded_sha (#20228), PAS un orphelin."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _git(repo, "config", "user.email", "t@example.invalid")
    _git(repo, "config", "user.name", "t")
    _git(repo, "commit", "-q", "--allow-empty", "-m", "init")
    _write(repo / PY, _carnet(["# Titre", "Cellule python"]))
    _write(repo / CS, _carnet(["# Titre", "Cellule csharp"]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "carnets v1")
    sha_py = _blob(repo, PY)
    sha_cs = _blob(repo, CS)
    c_py = _content_sha(repo, PY)
    c_cs = _content_sha(repo, CS)
    _registre(repo, sha_py, sha_cs, c_py, c_cs)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "registre + attestation")
    _write(repo / PY, _carnet(["# Titre", "Cellule python"], "nb-serie-a-01-python"))
    _write(repo / CS, _carnet(["# Titre", "Cellule csharp"], "nb-serie-a-01-csharp"))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "main frappe les identifiants")
    return repo


def test_dry_run_signale_rebaseline_sans_ecrire(tmp_path):
    repo = _repo_orphelin(tmp_path)
    rc = _main(repo, "--all")
    assert rc == 0
    texte = _audit_file(repo).read_text(encoding="utf-8")
    # Le dry-run n'a RIEN ecrit : l'ancien blob atteste est toujours la.
    assert f"python_sha: {_blob(repo, PY, 'feat')}" in texte


def test_apply_reecrit_seul_le_sha_git(tmp_path):
    repo = _repo_orphelin(tmp_path)
    sha1_py = _blob(repo, PY, "feat")
    sha1_cs = _blob(repo, CS, "feat")
    c_py = _content_sha(repo, PY, "feat")
    rc = _main(repo, "--all", "--apply")
    assert rc == 0
    texte = _audit_file(repo).read_text(encoding="utf-8")
    # Les blob SHAs pointent desormais vers HEAD.
    assert f"python_sha: {_blob(repo, PY)}" in texte
    assert f"csharp_sha: {_blob(repo, CS)}" in texte
    assert f"python_sha: {sha1_py}" not in texte
    assert f"csharp_sha: {sha1_cs}" not in texte
    # Les empreintes de contenu, la date et le lane sont PRESERVES.
    assert f"content_python_sha: {c_py}" in texte
    assert "date: '2026-12-01'" in texte
    assert "by: lane" in texte


def test_vrai_changement_de_contenu_est_refuse(tmp_path):
    repo = _repo_orphelin(tmp_path, contenu_main=True)
    rc = _main(repo, "--all")
    assert rc == 0
    texte = _audit_file(repo).read_text(encoding="utf-8")
    # Le contenu a change : le rebaseline REFUSE (fail-closed), n'ecrit rien.
    assert f"python_sha: {_blob(repo, PY, 'feat')}" in texte
    rc2 = _main(repo, "--all", "--apply")
    assert rc2 == 0
    texte2 = _audit_file(repo).read_text(encoding="utf-8")
    assert texte2 == texte


def test_empreinte_contenu_absente_est_refusee(tmp_path):
    repo = _repo_orphelin(tmp_path)
    # Retire les empreintes de contenu (forme legacy) : identite non prouvee.
    reg = repo / REG / PAIR
    texte = (reg / "0001-2026-12-01-lane.yaml").read_text(encoding="utf-8")
    texte = "\n".join(ligne for ligne in texte.splitlines()
                      if not ligne.startswith("content_"))
    (reg / "0001-2026-12-01-lane.yaml").write_text(texte, encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "attestation legacy sans empreinte")
    rc = _main(repo, "--all")
    assert rc == 0
    # Aucune ecriture : le blob atteste d'origine est toujours la.
    assert f"python_sha: {_blob(repo, PY, 'feat')}" in texte


def test_blob_ancetre_de_main_est_tolere_non_rebasline(tmp_path):
    repo = _repo_tolere(tmp_path)
    rc = _main(repo, "--all")
    assert rc == 0
    texte = _audit_file(repo).read_text(encoding="utf-8")
    # Metadata-only drift (blob ancre) : TOLERE, pas de rebaseline.
    assert f"python_sha: {_blob(repo, PY)}" not in texte
    assert "python_sha: " + _git(repo, "rev-parse", "HEAD~1:" + PY).strip() in texte


def test_selecteur_obligatoire(tmp_path):
    repo = _repo_orphelin(tmp_path)
    with pytest.raises(SystemExit):
        mod.main(["--repo-root", str(repo), "--registry", str(repo / REG)])


def test_paire_inconnue_rend_rc_2(tmp_path):
    repo = _repo_orphelin(tmp_path)
    rc = _main(repo, "--pair", "paire-inconnue")
    assert rc == 2