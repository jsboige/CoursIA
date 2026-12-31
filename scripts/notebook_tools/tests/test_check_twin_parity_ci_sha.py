#!/usr/bin/env python3
"""Mode --ci-strict du registre de parite (#9399 volet b).

Le gate par-PR (twin-parity.yml) ne rougit QUE le drift INTRODUIT par la PR
(cf L8264 precedent : #8282, #8289, #8322, #8372). Pour reperer un worker
qui a oublie `--update` apres une normalisation outillee, ou un SHA declare
a la main devenu faux, il faut un cron fleet-wide qui voit TOUT le drift.

Ces tests pincent les 2 cas du cron :
  - registre aligne sur working tree -> exit 0, breakdown 0 drift ;
  - registre desaligne sur working tree -> exit 1, breakdown contient
    une categorie de drift (drift_blob / drift_content).

Cas supplementaire : distinction erreur d'outil vs constat drift (cf
L948, c.1240) : un tool error (registre illisible, pas de depot git)
doit EXIT 2 (cf Exit codes docstring), pas etre confondu avec un
constat de drift rouge.

Run:
    pytest scripts/notebook_tools/tests/test_check_twin_parity_ci_sha.py
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import check_twin_parity as ctp  # noqa: E402


# --- helpers -----------------------------------------------------------------

def _git_repo(tmp_path: Path) -> Path:
    """Un mini-depot git pret a committer des notebooks."""
    repo = tmp_path / "repo"
    repo.mkdir()
    for args in (("init", "-q"), ("config", "user.email", "t@t"),
                 ("config", "user.name", "t")):
        subprocess.run(["git", *args], cwd=repo, check=True, capture_output=True)
    return repo


def _nb(source: list[str] | None = None, cost: float | None = None) -> dict:
    return {
        "cells": [{
            "cell_type": "markdown",
            "source": source if source is not None else ["# Title\n"],
            "metadata": {},
        }],
        "metadata": ({"cost": {"api_usd_est": cost}} if cost is not None
                     else {"kernelspec": {"name": "python3"}}),
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _commit(repo: Path, rel: str, nb: dict, msg: str) -> None:
    p = repo / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(nb), encoding="utf-8")
    subprocess.run(["git", "add", "-A"], cwd=repo, check=True, capture_output=True)
    subprocess.run(["git", "commit", "-qm", msg], cwd=repo,
                   check=True, capture_output=True)


def _make_pair_yaml(pairs_dir: Path, name: str, py_rel: str, cs_rel: str,
                    py_sha: str, cs_sha: str) -> None:
    """Ecrit une entree registry file-per-entry (cf #8542)."""
    entry = pairs_dir / f"{name}.yaml"
    entry.write_text(
        f"name: {name}\n"
        f"family: Search\n"
        f"python: {py_rel}\n"
        f"csharp: {cs_rel}\n"
        f"parity_level: full\n"
        f"last_audit:\n"
        f"  date: 2026-08-05\n"
        f"  by: myia-po-2023:CoursIA-2\n"
        f"  python_sha: {py_sha}\n"
        f"  csharp_sha: {cs_sha}\n",
        encoding="utf-8",
    )


def _make_pair_yaml_with_content_sha(pairs_dir: Path, name: str, py_rel: str,
                                     cs_rel: str, py_sha: str, cs_sha: str,
                                     cpy: str, ccs: str) -> None:
    """Paire avec content_sha (volet c) en plus des blob SHA legacy."""
    entry = pairs_dir / f"{name}.yaml"
    entry.write_text(
        f"name: {name}\n"
        f"family: Search\n"
        f"python: {py_rel}\n"
        f"csharp: {cs_rel}\n"
        f"parity_level: full\n"
        f"last_audit:\n"
        f"  date: 2026-08-05\n"
        f"  by: myia-po-2023:CoursIA-2\n"
        f"  python_sha: {py_sha}\n"
        f"  csharp_sha: {cs_sha}\n"
        f"  content_python_sha: {cpy}\n"
        f"  content_csharp_sha: {ccs}\n",
        encoding="utf-8",
    )


# --- 1. cas MATCH (registre aligne) : exit 0 --------------------------------

def test_ci_strict_match_exit_zero(tmp_path):
    """Working tree aligne sur le registre -> CI gate vert, exit 0."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    py_blob = ctp._git_blob_sha(repo, py_rel)
    cs_blob = ctp._git_blob_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml(pairs_dir, "Search-A", py_rel, cs_rel, py_blob, cs_blob)

    rc = ctp.main([
        "--ci-strict", "--check", "--json",
        "--registry", str(pairs_dir),
        "--repo-root", str(repo),
    ])
    assert rc == 0, (
        f"working tree aligne sur registre devrait etre vert (exit 0), "
        f"rc={rc}"
    )


def test_ci_strict_match_breakdown_n_ok(tmp_path):
    """Breakdown : 1 paire legacy, content_sha absent -> categorie ok_legacy == 1."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    py_blob = ctp._git_blob_sha(repo, py_rel)
    cs_blob = ctp._git_blob_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml(pairs_dir, "Search-A", py_rel, cs_rel, py_blob, cs_blob)

    # Capture stdout JSON
    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = ctp.main([
            "--ci-strict", "--json",
            "--registry", str(pairs_dir),
            "--repo-root", str(repo),
        ])
    assert rc == 0
    out = json.loads(buf.getvalue())
    assert out["mode"] == "ci_strict"
    ci = out["ci_strict"]
    assert ci["n_ok_legacy"] == 1, (
        f"devrait avoir 1 ok_legacy (paire sans content_sha alignee), got {ci}"
    )
    assert ci["n_drift_blob"] == 0
    assert ci["n_drift_content"] == 0
    assert ci["n_no_audit"] == 0


def test_ci_strict_content_sha_match_exit_zero(tmp_path):
    """Paire avec content_sha enregistre et content_sha aligne -> vert (volet c)."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    py_blob = ctp._git_blob_sha(repo, py_rel)
    cs_blob = ctp._git_blob_sha(repo, cs_rel)
    py_content = ctp._content_sha(repo, py_rel)
    cs_content = ctp._content_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Search-A", py_rel, cs_rel,
        py_blob, cs_blob, py_content, cs_content
    )

    rc = ctp.main([
        "--ci-strict", "--check", "--json",
        "--registry", str(pairs_dir),
        "--repo-root", str(repo),
    ])
    assert rc == 0, f"content_sha aligne devrait etre vert, rc={rc}"


# --- 2. cas MISMATCH (registre desaligne) : exit 1 ----------------------------

def test_ci_strict_legacy_blob_drift_exit_one(tmp_path):
    """Working tree modifie sans rebaseline -> exit 1, drift_blob > 0."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    # Capture SHAs AVANT la modification du working tree
    py_blob_v1 = ctp._git_blob_sha(repo, py_rel)
    cs_blob_v1 = ctp._git_blob_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml(pairs_dir, "Search-A", py_rel, cs_rel, py_blob_v1, cs_blob_v1)

    # Modifie le working tree (NON committe) -> l'index HEAD ne bouge pas,
    # mais on ecrit sur disque avec un contenu different -> _git_blob_sha
    # lit HEAD, donc on committe une nouvelle version et on re-lit.
    _commit(repo, py_rel, _nb(source=["# Title modifie\n"]), "edit py")
    py_blob_v2 = ctp._git_blob_sha(repo, py_rel)
    assert py_blob_v1 != py_blob_v2, "le SHA doit avoir bouge"

    # Le registre pointe encore sur v1, le HEAD est sur v2 -> drift
    rc = ctp.main([
        "--ci-strict", "--check", "--json",
        "--registry", str(pairs_dir),
        "--repo-root", str(repo),
    ])
    assert rc == 1, (
        f"registre desaligne (blob drift) devrait rougir (exit 1), rc={rc}"
    )


def test_ci_strict_legacy_blob_drift_breakdown(tmp_path):
    """Breakdown contient drift_blob > 0 quand blob SHA mismatch."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    py_blob_v1 = ctp._git_blob_sha(repo, py_rel)
    cs_blob_v1 = ctp._git_blob_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml(pairs_dir, "Search-A", py_rel, cs_rel, py_blob_v1, cs_blob_v1)

    _commit(repo, py_rel, _nb(source=["# Title modifie\n"]), "edit py")

    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = ctp.main([
            "--ci-strict", "--check", "--json",
            "--registry", str(pairs_dir),
            "--repo-root", str(repo),
        ])
    assert rc == 1
    out = json.loads(buf.getvalue())
    ci = out["ci_strict"]
    assert ci["n_drift_blob"] >= 1, (
        f"devrait avoir >=1 drift_blob (registre sur v1, HEAD sur v2), got {ci}"
    )
    assert ci["n_ok_legacy"] == 0


def test_ci_strict_content_sha_drift_breakdown(tmp_path):
    """Paire avec content_sha : content_sha mismatch -> drift_content > 0."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    py_blob_v1 = ctp._git_blob_sha(repo, py_rel)
    cs_blob_v1 = ctp._git_blob_sha(repo, cs_rel)
    py_content_v1 = ctp._content_sha(repo, py_rel)
    cs_content_v1 = ctp._content_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Search-A", py_rel, cs_rel,
        py_blob_v1, cs_blob_v1, py_content_v1, cs_content_v1
    )

    # Modifie la PROSE (le content_sha doit bouger)
    _commit(repo, py_rel, _nb(source=["# Title modifie\n"]), "prose edit")

    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = ctp.main([
            "--ci-strict", "--check", "--json",
            "--registry", str(pairs_dir),
            "--repo-root", str(repo),
        ])
    assert rc == 1
    out = json.loads(buf.getvalue())
    ci = out["ci_strict"]
    assert ci["n_drift_content"] >= 1, (
        f"devrait avoir >=1 drift_content, got {ci}"
    )
    assert ci["n_ok_content"] == 0


# --- 3. distinction tool-error vs drift --------------------------------------

def test_ci_strict_no_git_repo_exits_nonzero(tmp_path):
    """Working tree PAS un depot git -> tool error, pas un drift finding.

    On documente la semantique d'exit ici : un tool error leve `SystemExit`
    (registre introuvable, pas un depot git) -- c'est DIFFERENT du drift
    finding qui retourne rc=1. Le workflow CI distingue les deux via
    l'absence de JSON parsable (cf .github/workflows/twin-parity-cron.yml).

    `pytest.raises(SystemExit)` valide la semantique : tool error ≠ drift.
    """
    with pytest.raises(SystemExit):
        ctp.main([
            "--ci-strict", "--check",
            "--registry", "/nonexistent/registre.yaml",
        ])


# --- 4. cross-validation --ci-strict x --verify-recorded-sha ----------------

def test_ci_strict_and_verify_recorded_sha_are_mutually_exclusive():
    """Les deux modes fleet-wide read-only de #9399 volet b sont mutuellement
    exclusifs (post-rebase c.984, steer ai-01) : leurs sorties JSON sont
    disjointes (breakdown 4 categories vs recorded-vs-HEAD mismatch), et
    coupler les deux dans une meme invocation melange deux verdicts pour le
    mainteneur. Le cron les dispatch separement (twin-parity-cron.yml pour
    --ci-strict, twin-parity-sha-mismatch de twin-parity-drift-audit.yml
    #9481/#25510 pour --verify-recorded-sha). SystemExit est valide ici -- argparse.p.error
    leve SystemExit(2) -- on documente la semantique, pas l'exit code numerique.
    """
    with pytest.raises(SystemExit):
        ctp.main(["--ci-strict", "--verify-recorded-sha"])


def test_un_seul_job_verifie_les_sha_enregistres_et_il_peut_finir():
    """Le controle quotidien fleet-wide vit dans UN job, sur un runner ou il aboutit (#25510).

    Retire des poussees de PR, il n'a plus que ce passage : perdu, ou coupe par
    sa borne chaque jour, il disparaitrait sans que rien ne rougisse. Les slots
    locaux ne l'ont jamais mene au bout (14 passages le 22/12).

    Deuxieme porteur admis (#32027) : le cron de rebaseline, qui ne verifie
    que les paires qu'il vient de changer (un `--pair` par attestation
    reecrite) et dispose d'une borne de 90 min. Il ne porte pas le controle
    fleet-wide : sa borne n'a pas a couvrir le maximum mesure sur tout le
    registre, et son echec ne masque rien, car l'audit quotidien reste le
    seul passeur fleet-wide.

    Troisieme porteur admis (#32027) : le gate PR-scopé de
    `twin-parity.yml`, qui ne verifie que les paires touchees par la PR
    et delegue a `verify_touched_pairs.py` (un `--pair` par paire
    touchee). Il ne porte pas non plus le controle fleet-wide : son
    invocation passe par l'organe PR-scopé, jamais par un appel direct
    a `check_twin_parity.py --verify-recorded-sha` dans le step.
    """
    yaml = pytest.importorskip("yaml")
    workflows = Path(__file__).resolve().parents[3] / ".github" / "workflows"
    porteurs = {
        (chemin.name, nom): job
        for chemin in sorted(workflows.glob("*.yml"))
        if "--verify-recorded-sha" in (texte := chemin.read_text(encoding="utf-8"))
        for nom, job in yaml.safe_load(texte)["jobs"].items()
        if any("--verify-recorded-sha" in str(pas.get("run", ""))
               for pas in job.get("steps", []))
    }
    assert set(porteurs) == {
        ("twin-parity-drift-audit.yml", "twin-parity-sha-mismatch"),
        ("twin-rebaseline-cron.yml", "rebaseline"),
        ("twin-parity.yml", "twin-parity"),
    }
    job = porteurs[("twin-parity-drift-audit.yml", "twin-parity-sha-mismatch")]
    assert job["runs-on"] == "ubuntu-latest"
    assert job["timeout-minutes"] * 60 >= 2 * 969, "borne sous deux fois le maximum mesure"
    rebaseline = porteurs[("twin-rebaseline-cron.yml", "rebaseline")]
    assert rebaseline["timeout-minutes"] == 90
    verify_steps = [
        pas for pas in rebaseline.get("steps", [])
        if "--verify-recorded-sha" in str(pas.get("run", ""))
    ]
    assert verify_steps and all("--pair" in str(pas.get("run", "")) for pas in verify_steps), \
        "le cron de rebaseline ne doit verifier que les paires qu'il vient de changer"
    pr_job = porteurs[("twin-parity.yml", "twin-parity")]
    pr_steps = [str(pas.get("run", "")) for pas in pr_job.get("steps", [])]
    assert any("verify_touched_pairs.py" in run for run in pr_steps), \
        "le gate PR-scopé doit passer par verify_touched_pairs.py"
    assert not any(
        "check_twin_parity.py" in ligne and "--verify-recorded-sha" in ligne
        for run in pr_steps for ligne in run.splitlines()
    ), "le gate PR-scopé ne doit pas appeler check_twin_parity.py --verify-recorded-sha directement"

# --- 5. churn metadata-only : INFORMATIF, jamais bloquant ---------------------
#
# `_content_sha` hache les cellules ET leurs outputs, en n'excluant que
# `nb["metadata"]`. Donc « blob SHA bouge / content_sha identique » ne peut
# signifier QUE du churn de metadata carnet (cost, papermill, kernelspec) --
# exactement le faux positif que le volet c a ete construit pour tuer. Le gate
# ne doit donc PAS rougir dessus, sinon il le re-fabrique au niveau du cron.
#
# Incident fondateur : cron rouge sur main le 2026-08-07 pour Sudoku-08 et
# Sudoku-14 BDD (les 2 paires nommees dans la docstring de `_content_sha`),
# avec un `::error DRIFT DETECTED::<none>` qui ne designait aucune paire, et
# dont le remede prescrit (`--update`) refusait en no-op par design.

def test_metadata_only_churn_is_not_blocking(tmp_path):
    """Seul `metadata.cost` bouge -> blob drift, content OK -> exit 0."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"], cost=0.10), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    py_blob_v1 = ctp._git_blob_sha(repo, py_rel)
    cs_blob_v1 = ctp._git_blob_sha(repo, cs_rel)
    py_content_v1 = ctp._content_sha(repo, py_rel)
    cs_content_v1 = ctp._content_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Search-A", py_rel, cs_rel,
        py_blob_v1, cs_blob_v1, py_content_v1, cs_content_v1
    )

    # Re-tampon du seul bloc `metadata.cost` : les CELLULES sont intactes.
    _commit(repo, py_rel, _nb(source=["# Title\n"], cost=0.42), "cost stamp")
    assert ctp._git_blob_sha(repo, py_rel) != py_blob_v1, "le blob doit bouger"
    assert ctp._content_sha(repo, py_rel) == py_content_v1, (
        "le content_sha doit etre STABLE (metadata carnet exclue)"
    )

    rc = ctp.main([
        "--ci-strict", "--check", "--json",
        "--registry", str(pairs_dir),
        "--repo-root", str(repo),
    ])
    assert rc == 0, (
        f"churn metadata-only ne doit PAS rougir le gate (faux positif que le "
        f"volet c elimine, et dont le remede --update est un no-op), rc={rc}"
    )


def test_metadata_only_churn_is_counted_and_named(tmp_path):
    """Non bloquant MAIS compte et NOMME : un compteur sans nom n'est pas actionnable."""
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"

    _commit(repo, py_rel, _nb(source=["# Title\n"], cost=0.10), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    py_blob_v1 = ctp._git_blob_sha(repo, py_rel)
    cs_blob_v1 = ctp._git_blob_sha(repo, cs_rel)
    py_content_v1 = ctp._content_sha(repo, py_rel)
    cs_content_v1 = ctp._content_sha(repo, cs_rel)

    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Search-A", py_rel, cs_rel,
        py_blob_v1, cs_blob_v1, py_content_v1, cs_content_v1
    )
    _commit(repo, py_rel, _nb(source=["# Title\n"], cost=0.42), "cost stamp")

    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = ctp.main([
            "--ci-strict", "--json",
            "--registry", str(pairs_dir),
            "--repo-root", str(repo),
        ])
    assert rc == 0
    out = json.loads(buf.getvalue())
    ci = out["ci_strict"]
    assert ci["n_drift_legacy_after_content"] == 1, (
        f"le churn doit rester COMPTE (visibilite), got {ci}"
    )
    assert out["n_blocking_drift"] == 0, (
        f"mais hors du total bloquant, got n_blocking_drift={out['n_blocking_drift']}"
    )
    assert out["n_total_drift"] == 1, (
        "n_total_drift reste le total de TOUTES les anomalies (reporting)"
    )
    named = [p for p in out["pairs"] if p.get("metadata_only_blob_drift")]
    assert len(named) == 1 and named[0]["name"] == "Search-A", (
        f"la paire doit etre NOMMEE (sinon `::error ...::<none>`), got {named}"
    )


def test_real_content_drift_still_blocks_alongside_metadata_churn(tmp_path):
    """Garde-fou anti-desserrage : une vraie divergence de contenu rougit toujours."""
    repo = _git_repo(tmp_path)
    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()

    # Paire A : churn metadata-only (informatif)
    _commit(repo, "a/py.ipynb", _nb(source=["# A\n"], cost=0.10), "a py")
    _commit(repo, "a/cs.ipynb", _nb(source=["// A\n"]), "a cs")
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Search-A", "a/py.ipynb", "a/cs.ipynb",
        ctp._git_blob_sha(repo, "a/py.ipynb"),
        ctp._git_blob_sha(repo, "a/cs.ipynb"),
        ctp._content_sha(repo, "a/py.ipynb"),
        ctp._content_sha(repo, "a/cs.ipynb"),
    )
    _commit(repo, "a/py.ipynb", _nb(source=["# A\n"], cost=0.42), "a cost stamp")

    # Paire B : vraie edition de prose (content_sha bouge) -> doit rougir
    _commit(repo, "b/py.ipynb", _nb(source=["# B\n"]), "b py")
    _commit(repo, "b/cs.ipynb", _nb(source=["// B\n"]), "b cs")
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Search-B", "b/py.ipynb", "b/cs.ipynb",
        ctp._git_blob_sha(repo, "b/py.ipynb"),
        ctp._git_blob_sha(repo, "b/cs.ipynb"),
        ctp._content_sha(repo, "b/py.ipynb"),
        ctp._content_sha(repo, "b/cs.ipynb"),
    )
    _commit(repo, "b/py.ipynb", _nb(source=["# B modifie\n"]), "b prose edit")

    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        rc = ctp.main([
            "--ci-strict", "--check", "--json",
            "--registry", str(pairs_dir),
            "--repo-root", str(repo),
        ])
    assert rc == 1, "une divergence pedagogique reelle doit TOUJOURS rougir"
    out = json.loads(buf.getvalue())
    ci = out["ci_strict"]
    assert ci["n_drift_content"] == 1, f"Search-B doit etre drift_content, got {ci}"
    assert ci["n_drift_legacy_after_content"] == 1, (
        f"Search-A doit rester informatif, got {ci}"
    )
    assert out["n_blocking_drift"] == 1, (
        f"seule Search-B est bloquante, got {out['n_blocking_drift']}"
    )


# --- 5. garde anti-derive MERGE_HEAD / rebase en cours (#11732) -----------

def test_update_during_merge_aborts_with_systemexit(tmp_path):
    """#11732 : --update pendant un merge non commite atteste l'ANCIENNE tete
    (HEAD pointe sur la tete de branche d'avant le merge), pas le resultat
    du merge. Au commit du merge, les notebooks obtiennent de nouveaux blobs
    et l'attestation fraichement ecrite est deja DRIFT.

    Le garde refuse --update si MERGE_HEAD existe dans `.git/`, et indique
    a l'auteur de commiter d'abord puis re-attester (variante operationnelle
    de #8957). SystemExit est valide -- argparse.p.error leve SystemExit(2),
    et c'est exactement le pattern documente par
    test_ci_strict_and_verify_recorded_sha_are_mutually_exclusive.
    """
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"
    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    py_blob = ctp._git_blob_sha(repo, py_rel)
    cs_blob = ctp._git_blob_sha(repo, cs_rel)
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Probas-X", py_rel, cs_rel,
        py_blob, cs_blob,
        ctp._content_sha(repo, py_rel), ctp._content_sha(repo, cs_rel),
    )
    # Simuler un merge non commite : creer `.git/MERGE_HEAD` avec un SHA
    # bidon. `git rev-parse -q --verify MERGE_HEAD` retourne rc=0 dans cet
    # etat, ce que le garde detecte comme merge en cours.
    (repo / ".git" / "MERGE_HEAD").write_text("0123456789abcdef0123456789abcdef01234567\n")
    with pytest.raises(SystemExit):
        ctp.main([
            "--update", "--pair", "Probas-X",
            "--by", "test",
            "--registry", str(pairs_dir),
            "--repo-root", str(repo),
        ])
    # Cleanup : enlever MERGE_HEAD pour les autres tests utilisant le meme tmp_path
    (repo / ".git" / "MERGE_HEAD").unlink(missing_ok=True)


@pytest.mark.parametrize("state_dir,marker", [
    ("rebase-merge", "head-name"),
    ("rebase-apply", "next"),
])
def test_update_during_rebase_aborts_with_systemexit(tmp_path, state_dir, marker):
    """#11732 : variante rebase en cours. L'indicateur fiable est l'existence
    du repertoire `rebase-merge` (backend interactif/merge) ou `rebase-apply`
    (backend am), PAS le ref REBASE_HEAD -- Git peut laisser un REBASE_HEAD
    orphelin apres un rebase interrompu (signale par le coordinateur
    2026-10-27 : clone portant un REBASE_HEAD du 20/09 sans rebase en cours,
    --update refuse a tort, 3 tests update_guard rouges).

    Avant le correctif, ce test simulait le rebase par le seul ref REBASE_HEAD
    et attendait SystemExit : il verifiait alors le comportement qui refusait
    a tort un depot sain portant un orphelin. Il simule desormais les
    repertoires que git cree reellement pendant un rebase.
    """
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"
    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    py_blob = ctp._git_blob_sha(repo, py_rel)
    cs_blob = ctp._git_blob_sha(repo, cs_rel)
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Probas-Y", py_rel, cs_rel,
        py_blob, cs_blob,
        ctp._content_sha(repo, py_rel), ctp._content_sha(repo, cs_rel),
    )
    # Simuler un rebase en cours : git cree `.git/<state_dir>/` (avec des
    # fichiers d'etat -- `head-name` pour rebase-merge, `next` pour
    # rebase-apply). C'est l'existence de ce repertoire que la garde detecte
    # via `git rev-parse --git-path`.
    state_path = repo / ".git" / state_dir
    state_path.mkdir()
    (state_path / marker).write_text("refs/heads/main\n", encoding="utf-8")
    with pytest.raises(SystemExit):
        ctp.main([
            "--update", "--pair", "Probas-Y",
            "--by", "test",
            "--registry", str(pairs_dir),
            "--repo-root", str(repo),
        ])


def test_update_with_orphan_rebase_head_proceeds(tmp_path):
    """#11732 : un REBASE_HEAD orphelin (ref present, SANS repertoire
    rebase-merge ni rebase-apply) n'est PAS un rebase en cours. Git peut
    laisser ce ref apres un rebase interrompu ; l'ancienne detection
    (`git rev-parse -q --verify REBASE_HEAD`) refusait alors --update a tort
    sur un depot sain (3 tests update_guard rouges sur le siege du
    coordinateur, 2026-10-27). La garde doit laisser passer --update.

    Meme cas nominal que test_update_after_merge_commit_proceeds : update
    no-op (SHAs deja a jour) -> garde no-op du #9399 critere 2 -> rc 0.
    Si la garde #11732 se declenchait a tort, SystemExit serait leve.
    """
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"
    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    py_blob = ctp._git_blob_sha(repo, py_rel)
    cs_blob = ctp._git_blob_sha(repo, cs_rel)
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Probas-Y2", py_rel, cs_rel,
        py_blob, cs_blob,
        ctp._content_sha(repo, py_rel), ctp._content_sha(repo, cs_rel),
    )
    # Ref orphelin SEUL : aucun repertoire rebase-merge/rebase-apply. C'est
    # exactement l'etat mesure sur le clone du coordinateur (REBASE_HEAD du
    # 20/09, `git rev-parse --git-path rebase-merge` inexistant).
    assert not (repo / ".git" / "rebase-merge").exists()
    assert not (repo / ".git" / "rebase-apply").exists()
    (repo / ".git" / "REBASE_HEAD").write_text("0123456789abcdef0123456789abcdef01234567\n")
    rc = ctp.main([
        "--update", "--pair", "Probas-Y2",
        "--by", "test",
        "--registry", str(pairs_dir),
        "--repo-root", str(repo),
    ])
    assert rc == 0, (
        f"REBASE_HEAD orphelin sans rebase en cours ne doit pas refuser "
        f"--update : rc={rc} (la garde #11732 s'est declenchee a tort ?)"
    )
    (repo / ".git" / "REBASE_HEAD").unlink(missing_ok=True)


def test_update_after_merge_commit_proceeds(tmp_path):
    """#11732 inverse : un depot git normal (sans MERGE_HEAD ni rebase en
    cours) n'est PAS affecte par le garde -- --update fonctionne normalement.
    Verifie qu'on n'a pas casse le cas nominal en ajoutant le check.

    Le cas nominal ici est un update no-op : la paire vient d'etre atteste
    avec les memes SHAs qu'a HEAD, donc le garde no-op du #9399 critere 2
    refuse l'ecriture (avec un message sur stderr) et l'invoc retourne 0
    (succes mais « rien a faire »). Ce qui compte pour ce test : on N'arrive
    PAS au garde merge/rebase (qui aurait leve SystemExit).
    """
    repo = _git_repo(tmp_path)
    py_rel = "py/nb.ipynb"
    cs_rel = "cs/nb.ipynb"
    _commit(repo, py_rel, _nb(source=["# Title\n"]), "base py")
    _commit(repo, cs_rel, _nb(source=["// Title\n"]), "base cs")
    pairs_dir = tmp_path / "twin_pairs.d"
    pairs_dir.mkdir()
    py_blob = ctp._git_blob_sha(repo, py_rel)
    cs_blob = ctp._git_blob_sha(repo, cs_rel)
    _make_pair_yaml_with_content_sha(
        pairs_dir, "Probas-Z", py_rel, cs_rel,
        py_blob, cs_blob,
        ctp._content_sha(repo, py_rel), ctp._content_sha(repo, cs_rel),
    )
    # Pas de MERGE_HEAD/REBASE_HEAD -- le depot est dans un etat nominal.
    # Le garde no-op du #9399 critere 2 refuse l'ecriture (avec stderr
    # « Refusees (no-op) : Probas-Z ») et retourne 0. Si le garde #11732
    # etait declenche a tort, SystemExit serait leve -- ce qui n'est PAS
    # le cas attendu.
    rc = ctp.main([
        "--update", "--pair", "Probas-Z",
        "--by", "test",
        "--registry", str(pairs_dir),
        "--repo-root", str(repo),
    ])
    assert rc == 0, f"cas nominal doit retourner 0 (no-op), got {rc}"
