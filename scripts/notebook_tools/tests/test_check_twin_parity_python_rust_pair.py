"""Paire Python+Rust : `csharp` facultatif dans le registre (#27098 organe 2).

Le fichier frere `test_check_twin_parity_rust_side.py` eprouve le TROISIEME
cote d'un triplet ; ce module-ci eprouve la paire a DEUX cotes dont l'un est
Rust -- verdict, attestation, refus fail-closed et recensement. Les fixtures
(`_make_repo`, `_git`, `_triplet`, ...) sont importees de lui.
"""
from __future__ import annotations

import io
import json
import os
import sys
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # fixtures du frere

from test_check_twin_parity_rust_side import (  # noqa: E402
    _MINIMAL_NB,
    _commit_all,
    _git,
    _make_repo,
    _triplet,
    _write_nb,
)

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import check_twin_parity as ctp  # noqa: E402 -- organe en processus (modes CLI)
from jumeaux import twin_parity_base as tpb  # noqa: E402 -- cotes declares d'une entree
from check_twin_parity import (  # noqa: E402
    _content_sha,
    _git_blob_sha,
    _shas_match,
    _slug,
    check_pair,
    update_pair,
    verify_recorded_sha,
)


# --- paire Python+Rust : `csharp` facultatif (#27098, organe 2) -----------------
#
# Defaut fonde (commentaire du 2026-11-27 sur #27098) : une entree `python` +
# `rust` SANS `csharp:` n'etait ni registrable ni attestable. `pair["csharp"]`
# levait `KeyError: 'csharp'` dans `check_pair`, `update_pair` et
# `verify_recorded_sha` ; l'attestation exigeait la cle `csharp_sha` ; le
# recensement `--ci-strict` ne lisait pas le cote rust. Une paire Python/Rust
# devait donc se declarer en triplet fictif. Regle fixee ici : les cotes
# DECLARES seuls sont evalues, et une entree sans AUCUN second cote est
# refusee en fail-closed (un carnet seul n'est pas une paire de jumeaux).

_PY = "nb/py-10.ipynb"
_CS = "nb/cs-10.ipynb"
_RU = "nb/ru-10.ipynb"
_CLES_PY_RUST = ["date", "by", "python_sha", "content_python_sha",
                 "rust_sha", "content_rust_sha"]


def _paire_rust(name, py=_PY, ru=_RU, **extra):
    """Paire Python+Rust : AUCUNE cle `csharp`, pas meme `csharp: null`."""
    return {"name": name, "family": "Fixture", "python": py, "rust": ru,
            "parity_level": "surface", **extra}


def _depot_rust(tmp_path):
    return _make_repo(tmp_path, {_PY: _MINIMAL_NB, _RU: _MINIMAL_NB})


def _ajoute_une_cellule(repo, rel):
    """Changement PEDAGOGIQUE reel du carnet `rel` : une cellule de plus."""
    nb = json.loads(_MINIMAL_NB)
    nb["cells"] = [{"cell_type": "markdown", "metadata": {},
                    "source": "une cellule de plus"}]
    (repo / rel).write_text(json.dumps(nb), encoding="utf-8")
    _commit_all(repo, f"cellule ajoutee : {rel}")


def _pose_origin_main(repo):
    _git(repo, "update-ref", "refs/remotes/origin/main",
         _git(repo, "rev-parse", "HEAD").stdout.strip())


def _registre_dans_depot(repo, entrees):
    """Mini-depot dote d'un registre `twin_pairs.d/` COMMIS."""
    reg = repo / "scripts" / "notebook_tools" / "twin_pairs.d"
    reg.mkdir(parents=True)
    for e in entrees:
        (reg / f"{_slug(e['name'])}.yaml").write_text(
            yaml.safe_dump(e, sort_keys=False, allow_unicode=True),
            encoding="utf-8")
    _commit_all(repo, "registre")
    return reg


def _cli(args, repo, reg):
    """Mode CLI de l'organe, EN PROCESSUS, sur le mini-depot `repo`."""
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        rc = ctp.main([*args, "--registry", str(reg), "--repo-root", str(repo)])
    return out.getvalue(), err.getvalue(), rc


def _update(nom, repo, reg):
    """`--update --pair <nom>`, sans les deux planchers (ils interrogent gh)."""
    return _cli(["--pair", nom, "--update", "--by", "test",
                 "--no-allocate-against", "--no-open-claims-floor"], repo, reg)


def _depot_ci(tmp_path, entree=None, fichiers=None):
    """Mini-depot + registre commis + paire attestee par `--update` lui-meme."""
    repo = _make_repo(tmp_path, fichiers or {_PY: _MINIMAL_NB, _RU: _MINIMAL_NB})
    reg = _registre_dans_depot(repo, [entree or _paire_rust("PR-10")])
    nom = (entree or _paire_rust("PR-10"))["name"]
    _, err, rc = _update(nom, repo, reg)
    assert rc == 0, err
    return repo, reg


def _ci_strict(repo, reg):
    out, err, rc = _cli(["--ci-strict", "--check", "--json"], repo, reg)
    assert out, err
    return json.loads(out), rc


# --- verdict, empreintes et numerotation sur les seuls cotes declares ---------


def test_27098_paire_python_rust_ok_sans_cote_csharp(tmp_path):
    """Deux formes d'attestation, meme verdict : OK sur les cotes declares."""
    repo = _depot_rust(tmp_path)
    legacy = _paire_rust("PR-10")  # forme legacy : blob git seuls
    legacy["last_audit"] = {
        "date": "2026-11-23", "by": "test-fixture",
        "python_sha": _git_blob_sha(repo, _PY, "HEAD"),
        "rust_sha": _git_blob_sha(repo, _RU, "HEAD"),
    }
    cible = _paire_rust("PR-10")  # forme cible : par update_pair, contenu compris
    cible["last_audit"] = update_pair(repo, cible, by="t")[0]
    for pair in (legacy, cible):
        r = check_pair(repo, pair)
        assert r["status"] == "OK", r["details"]
        assert r["drift_sides"] == []
        assert r["no_baseline"] is False
        assert (r["python"], r["rust"]) == (_PY, _RU)
        assert r["csharp"] is None
        assert r["current_csharp_sha"] is None
        assert r["recorded_csharp_sha"] is None
        assert "C#" not in " ".join(r["details"]), r["details"]


def test_27098_update_pair_n_ecrit_que_les_cotes_declares(tmp_path):
    repo = _make_repo(tmp_path, {
        _PY: _MINIMAL_NB, _CS: _MINIMAL_NB, _RU: _MINIMAL_NB})
    audit_rust = update_pair(repo, _paire_rust("PR-10"), by="t")[0]
    assert list(audit_rust) == _CLES_PY_RUST
    assert audit_rust["rust_sha"] == _git_blob_sha(repo, _RU, "HEAD")
    assert audit_rust["content_rust_sha"] == _content_sha(repo, _RU)
    # Retro-compatibilite stricte : l'ordre des cles des deux autres formes ne bouge pas.
    binaire = update_pair(
        repo, _triplet(repo, "PC-10", _PY, _CS, None), by="t")[0]
    assert list(binaire) == ["date", "by", "python_sha", "csharp_sha",
                             "content_python_sha", "content_csharp_sha"]
    triplet = update_pair(
        repo, _triplet(repo, "PCR-10", _PY, _CS, _RU), by="t")[0]
    assert list(triplet) == ["date", "by", "python_sha", "csharp_sha",
                             "content_python_sha", "content_csharp_sha",
                             "rust_sha", "content_rust_sha"]


@pytest.mark.parametrize("non_declare", [None, ""], ids=["null", "chaine_vide"])
def test_27098_csharp_nul_explicite_vaut_non_declare(tmp_path, non_declare):
    """`csharp: null` -- ou `csharp: ""` -- dans un fichier de paire = cote
    absent, pas un carnet manquant."""
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10", csharp=non_declare)
    audit = update_pair(repo, pair, by="t")[0]
    assert list(audit) == _CLES_PY_RUST
    assert check_pair(repo, {**pair, "last_audit": audit})["status"] == "OK"


@pytest.mark.parametrize("cotes", [
    {"csharp": "", "rust": _RU},     # cote C# vide : la paire est Python+Rust
    {"csharp": _CS, "rust": ""},     # cote Rust vide : la paire est Python+C#
    {"csharp": "", "rust": ""},      # les deux vides : aucun second cote
], ids=["csharp_vide", "rust_vide", "deux_vides"])
def test_27098_cotes_declarees_lit_une_chaine_vide_comme_non_declaree(cotes):
    """Une chaine vide est un cote NON DECLARE, pas un chemin."""
    entree = {"name": "X", "python": _PY, **cotes}
    if cotes["csharp"] or cotes["rust"]:
        assert tpb.cotes_declarees(entree)[1:] == (
            cotes["csharp"] or None, cotes["rust"] or None)
        assert tpb.erreurs_cotes(entree) == []
    else:
        # Les deux vides : aucun second cote declare, donc refus.
        assert len(tpb.erreurs_cotes(entree)) == 1


@pytest.mark.parametrize("cote,chemin,jeton", [
    ("python", _PY, "Python a drift"), ("rust", _RU, "Rust a drift")])
def test_27098_drift_nomme_le_seul_cote_en_cause(tmp_path, cote, chemin, jeton):
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10")
    pair["last_audit"] = update_pair(repo, pair, by="t")[0]
    _ajoute_une_cellule(repo, chemin)
    r = check_pair(repo, pair)
    assert r["status"] == "DRIFT", r["details"]
    assert r["drift_sides"] == [cote], r
    assert any(jeton in d for d in r["details"]), r["details"]
    assert "C#" not in " ".join(r["details"]), r["details"]


def test_27098_rust_declare_sans_attestation_est_no_baseline(tmp_path):
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10")
    pair["last_audit"] = {"date": "2026-11-23", "by": "test-fixture",
                          "python_sha": _git_blob_sha(repo, _PY, "HEAD")}
    r = check_pair(repo, pair)
    assert r["status"] == "DRIFT", r["details"]
    assert r["no_baseline"] is True
    assert any("Pas de rust_sha enregistre" in d for d in r["details"]), r["details"]


def test_27098_rust_manquant_de_git_est_MISSING_sans_cote_csharp(tmp_path):
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10")
    pair["last_audit"] = update_pair(repo, pair, by="t")[0]
    _git(repo, "rm", "-q", _RU)
    _commit_all(repo, "retrait du carnet rust")
    r = check_pair(repo, pair)
    assert r["status"] == "MISSING", r["details"]
    assert "rust" in r["drift_sides"], r
    assert any("Rust MANQUANT" in d for d in r["details"]), r["details"]
    assert r["current_csharp_sha"] is None
    assert "C#" not in " ".join(r["details"]), r["details"]


def test_27098_numbering_rust_compare_au_python(tmp_path):
    repo = _make_repo(tmp_path, {_PY: _MINIMAL_NB, "nb/ru-11.ipynb": _MINIMAL_NB})
    pair = _paire_rust("PR-10", ru="nb/ru-11.ipynb")
    pair["last_audit"] = update_pair(repo, pair, by="t")[0]
    r = check_pair(repo, pair)
    assert r["status"] == "NUMBERING-DRIFT", r["details"]
    assert any("rust=11" in d and "python=10" in d for d in r["details"]), r
    pair["numbering_exception"] = "numero 11 deja pris par un compagnon (2026-11-23)"
    r = check_pair(repo, pair)
    assert r["status"] == "OK", r["details"]


def test_27098_verify_recorded_sha_paire_python_rust(tmp_path):
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10")
    pair["last_audit"] = update_pair(repo, pair, by="t")[0]
    assert verify_recorded_sha(repo, pair)["status"] == "OK"
    _git(repo, "rm", "-q", _RU)
    _commit_all(repo, "retrait du carnet rust")
    r = verify_recorded_sha(repo, pair)
    assert r["status"] == "MISMATCH", r["mismatches"]
    assert {m.split(":", 1)[0] for m in r["mismatches"]} == {
        "rust_sha", "content_rust_sha"}, r["mismatches"]
    assert r["current_csharp_sha"] is None


# --- fail-closed : un carnet seul n'est pas une paire --------------------------


@pytest.mark.parametrize("organe", ["check_pair", "update_pair", "verify_recorded_sha"])
def test_27098_entree_sans_second_cote_refusee(tmp_path, organe):
    """`ValueError` qui dit pourquoi -- jamais un verdict sur la moitie d'une paire."""
    repo = _depot_rust(tmp_path)
    seul = {"name": "SEUL-10", "family": "Fixture", "python": _PY,
            "parity_level": "surface"}
    fonc = {"check_pair": check_pair, "update_pair": update_pair,
            "verify_recorded_sha": verify_recorded_sha}[organe]
    with pytest.raises(ValueError, match="sans second cote"):
        fonc(repo, seul)


# Les formes d'une entree SANS second cote declare : cle absente, ou cle
# presente mais vide (`csharp: ""`, `rust: ""`). Les trois valent le meme
# refus -- une chaine vide est un cote non declare, pas un chemin.
_SANS_SECOND_COTE = [
    {},                   # aucun second cote declare
    {"csharp": ""},       # cote C# vide
    {"rust": ""},         # cote Rust vide
]
_IDS_SANS_SECOND_COTE = ["absent", "csharp_vide", "rust_vide"]


@pytest.mark.parametrize("second", _SANS_SECOND_COTE, ids=_IDS_SANS_SECOND_COTE)
@pytest.mark.parametrize("organe", ["check_pair", "update_pair", "verify_recorded_sha"])
def test_27098_second_cote_vide_est_refuse(tmp_path, organe, second):
    """`csharp: ""` ou `rust: ""` seul : cote NON DECLARE, donc refus.

    Le filtre `or None` de `cotes_declarees` rend bien ce verdict, mais
    aucune epreuve ne le fixait : le mutant `cs = pair.get("csharp")` (une
    chaine vide n'est plus filtree) survivait a toute la suite et rendait
    MISSING au lieu du refus de schema (revue Hermes 6102244835 sur #29307,
    point 1, mutant M2).
    """
    repo = _depot_rust(tmp_path)
    vide = {"name": "SEUL-10", "family": "Fixture", "python": _PY,
            "parity_level": "surface", **second}
    fonc = {"check_pair": check_pair, "update_pair": update_pair,
            "verify_recorded_sha": verify_recorded_sha}[organe]
    with pytest.raises(ValueError, match="sans second cote"):
        fonc(repo, vide)


def test_27098_entree_sans_python_refusee(tmp_path):
    repo = _make_repo(tmp_path, {_CS: _MINIMAL_NB, _RU: _MINIMAL_NB})
    with pytest.raises(ValueError, match="sans cote python declare"):
        check_pair(repo, {"name": "SANS-PY", "csharp": _CS, "rust": _RU})
    # Les deux volets du refus disent la meme chose (CLI et ValueError).
    assert len(tpb.erreurs_cotes({"name": "SEUL-10", "python": _PY})) == 1
    assert tpb.erreurs_cotes(_paire_rust("PR-10")) == []


def test_27098_shas_match_sans_second_cote_n_est_jamais_un_no_op():
    sans_second = {"python_sha": "a", "content_python_sha": "c"}
    assert not _shas_match(sans_second, dict(sans_second))
    paire_rust = {"python_sha": "a", "content_python_sha": "c",
                  "rust_sha": "r", "content_rust_sha": "k"}
    assert _shas_match(paire_rust, dict(paire_rust))
    # Une attestation binaire (C#) ne fait jamais un no-op avec une Python+Rust.
    assert not _shas_match({"python_sha": "a", "csharp_sha": "b"}, paire_rust)


# --- no-op d'--update : le cote rust suit la discipline du cote C# --------------


def test_27098_no_op_sur_churn_metadata_seul(tmp_path):
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10")
    pair["last_audit"] = update_pair(repo, pair, by="t")[0]
    _pose_origin_main(repo)
    _write_nb(repo, _PY, {"cost": {"execution": 1}})
    _write_nb(repo, _RU, {"papermill": {"start_time": "2026-11-23T00:00:00"}})
    _commit_all(repo, "churn metadata seul")
    assert update_pair(repo, pair, by="t")[2] is True
    assert check_pair(repo, pair)["status"] == "OK"


@pytest.mark.parametrize("cote,chemin", [("python", _PY), ("rust", _RU)])
def test_27098_changement_reel_n_est_pas_un_no_op(tmp_path, cote, chemin):
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10")
    pair["last_audit"] = update_pair(repo, pair, by="t")[0]
    _ajoute_une_cellule(repo, chemin)
    assert update_pair(repo, pair, by="t")[2] is False


# --- CLI : check, --per-pair, refus de schema -----------------------------------


def test_27098_cli_check_une_paire_python_rust_passe(tmp_path):
    repo = _depot_rust(tmp_path)
    reg = _registre_dans_depot(repo, [_paire_rust("PR-10")])
    out, err, rc = _update("PR-10", repo, reg)
    assert rc == 0, err
    out, err, rc = _cli(["--check", "--json"], repo, reg)
    assert rc == 0, err
    rapport = json.loads(out)
    assert (rapport["total"], rapport["ok"], rapport["drift"],
            rapport["missing"]) == (1, 1, 0, 0), rapport
    assert rapport["pairs"][0]["status"] == "OK"


@pytest.mark.parametrize("champ,valeur", [
    ("bridge_verdict", "RECOVERBLE-LOCAL"),
    ("numbering_exception", True),
], ids=["bridge_verdict_invalide", "numbering_exception_booleen"])
def test_30207_cli_per_pair_refuse_schema_structurel_tete(tmp_path, champ, valeur):
    """Le gate per-pair refuse les champs structurels invalides de HEAD."""
    repo, reg = _depot_ci(tmp_path)
    _commit_all(repo, "base attestee")
    _pose_origin_main(repo)

    entree_path = reg / f"{_slug('PR-10')}.yaml"
    entree = yaml.safe_load(entree_path.read_text(encoding="utf-8"))
    entree[champ] = valeur
    entree_path.write_text(yaml.safe_dump(entree, sort_keys=False), encoding="utf-8")
    _commit_all(repo, f"schema invalide: {champ}")

    out, err, rc = _cli(
        ["--check", "--per-pair", "--base", "origin/main", "--json"], repo, reg,
    )
    assert rc == 2, (rc, out, err)
    assert out == "", out
    assert "SCHEMA ERROR" in err and "PR-10" in err and champ in err, err
    assert "Traceback" not in err, err


def test_27098_cli_per_pair_une_paire_python_rust_ok(tmp_path):
    repo, reg = _depot_ci(tmp_path)
    _commit_all(repo, "attestation")
    _pose_origin_main(repo)
    out, err, rc = _cli(["--per-pair", "--base", "origin/main", "--json"], repo, reg)
    assert rc == 0, err
    rapport = json.loads(out)
    assert rapport["drift_introduced"] == 0, rapport
    assert [p["verdict"] for p in rapport["pairs"]] == ["OK"], rapport


@pytest.mark.parametrize("mode", [
    ["--check", "--json"],
    ["--per-pair", "--base", "origin/main", "--json"],
    ["--pair", "SEUL-10", "--update", "--by", "test",
     "--no-allocate-against", "--no-open-claims-floor"],
    ["--verify-recorded-sha", "--json"],
])
@pytest.mark.parametrize("second", _SANS_SECOND_COTE, ids=_IDS_SANS_SECOND_COTE)
def test_27098_cli_sans_second_cote_est_une_erreur_de_schema(tmp_path, mode, second):
    """Fail-closed a la porte du CLI : « SCHEMA ERROR », rc 2, jamais une trace."""
    repo = _depot_rust(tmp_path)
    seul = {"name": "SEUL-10", "family": "Fixture", "python": _PY,
            "parity_level": "surface", **second}
    reg = _registre_dans_depot(repo, [seul])
    _pose_origin_main(repo)
    out, err, rc = _cli(mode, repo, reg)
    assert rc == 2, (rc, out, err)
    assert "SCHEMA ERROR" in err and "sans second cote" in err, err
    assert "Traceback" not in err, err
    assert not (reg / _slug("SEUL-10")).exists(), "aucune attestation ne doit etre ecrite"


@pytest.mark.parametrize("mode", [
    ["--summary-by-verdict", "--json"],
    ["--coverage", "--json"],
])
@pytest.mark.parametrize("second", _SANS_SECOND_COTE, ids=_IDS_SANS_SECOND_COTE)
def test_27098_cli_modes_de_recensement_sous_garde_de_schema(tmp_path, mode, second):
    """Les modes de recensement lisent le registre : un cote non declare y est
    refuse en SCHEMA ERROR (rc 2), jamais resume ni recense en silence.

    C'est le point 3 de la revue Hermes 6102244835 : `--summary-by-verdict` et
    `--coverage` lisaient le registre SANS la garde que les modes check et
    update ont.
    """
    repo = _depot_rust(tmp_path)
    seul = {"name": "SEUL-10", "family": "Fixture", "python": _PY,
            "parity_level": "surface", **second}
    reg = _registre_dans_depot(repo, [seul])
    _pose_origin_main(repo)
    out, err, rc = _cli(mode, repo, reg)
    assert rc == 2, (rc, out, err)
    assert "SCHEMA ERROR" in err and "sans second cote" in err, err
    assert "Traceback" not in err, err


# --- attestation : la paire Python+Rust est attestable, les gardes couvrent rust


def test_27098_update_atteste_une_paire_python_rust(tmp_path):
    repo = _depot_rust(tmp_path)
    reg = _registre_dans_depot(repo, [_paire_rust("PR-10")])
    out, err, rc = _update("PR-10", repo, reg)
    assert rc == 0, err
    assert "[REFUS]" not in err, err
    fichiers = sorted((reg / _slug("PR-10")).glob("*.yaml"))
    assert len(fichiers) == 1, fichiers
    attestation = yaml.safe_load(fichiers[0].read_text(encoding="utf-8"))
    assert list(attestation) == _CLES_PY_RUST
    assert attestation["rust_sha"] == _git_blob_sha(repo, _RU, "HEAD")
    # Le fichier d'intention ne gagne ni cote C# ni audit inline.
    intention = yaml.safe_load((reg / "pr-10.yaml").read_text(encoding="utf-8"))
    assert "csharp" not in intention and "last_audit" not in intention
    # Lu par le chargeur canonique : la paire est resolue, et verte.
    entrees = ctp.load_registry(reg)
    assert len(entrees) == 1
    assert list(ctp._latest_audit(entrees[0])) == _CLES_PY_RUST
    out, err, rc = _cli(["--check", "--json"], repo, reg)
    assert rc == 0 and json.loads(out)["ok"] == 1, err


@pytest.mark.parametrize("cas,jeton", [
    ("non_commis", "non commis"),
    ("absent", "absent de la racine resolue"),
])
def test_27098_update_refuse_un_rust_indisponible(tmp_path, cas, jeton):
    """Les deux gardes du piege du cwd (#27724) couvrent le cote rust DECLARE."""
    repo = _make_repo(tmp_path, {_PY: _MINIMAL_NB})
    reg = _registre_dans_depot(repo, [_paire_rust("PR-10")])
    if cas == "non_commis":
        (repo / _RU).write_text(_MINIMAL_NB, encoding="utf-8")  # sur disque, pas a HEAD
    out, err, rc = _update("PR-10", repo, reg)
    assert rc == 1, (rc, out, err)
    assert "[REFUS]" in err and "rust" in err and jeton in err, err
    assert not (reg / _slug("PR-10")).exists(), "une paire refusee n'est jamais ecrite"


# --- recensement --ci-strict : le cote rust seul en cause rougit le gate --------


def test_27098_ci_strict_paire_python_rust_ok(tmp_path):
    repo, reg = _depot_ci(tmp_path)
    rapport, rc = _ci_strict(repo, reg)
    assert rc == 0, rapport
    cs = rapport["ci_strict"]
    assert (cs["n_ok_content"], cs["n_missing_csharp"],
            cs["n_drift_rust"]) == (1, 0, 0), cs
    assert rapport["n_blocking_drift"] == 0, rapport


def test_27098_ci_strict_churn_metadata_seul_informatif(tmp_path):
    repo, reg = _depot_ci(tmp_path)
    _write_nb(repo, _PY, {"cost": {"execution": 1}})
    _write_nb(repo, _RU, {"papermill": {"start_time": "2026-11-23T00:00:00"}})
    _commit_all(repo, "churn metadata seul")
    rapport, rc = _ci_strict(repo, reg)
    assert rc == 0, rapport
    cs = rapport["ci_strict"]
    assert (cs["n_drift_legacy_after_content"], cs["n_drift_rust"]) == (1, 0), cs
    assert rapport["n_blocking_drift"] == 0, rapport


def test_27098_ci_strict_drift_rust_seul_bloquant(tmp_path):
    """`status` disait DRIFT : le compteur du cron doit le dire aussi."""
    repo, reg = _depot_ci(tmp_path)
    _ajoute_une_cellule(repo, _RU)
    rapport, rc = _ci_strict(repo, reg)
    assert rc == 1, rapport
    cs = rapport["ci_strict"]
    assert cs["n_drift_rust"] == 1, cs
    assert rapport["n_blocking_drift"] == 1, rapport
    assert (cs["n_ok_content"], cs["n_ok_legacy"], cs["n_drift_content"]) == (0, 0, 0), cs
    assert rapport["pairs"][0]["status"] == "DRIFT"
    assert rapport["pairs"][0]["rust_anomaly"] is True


def test_27098_ci_strict_rust_declare_sans_attestation_bloquant(tmp_path):
    """`status` disait DRIFT (no_baseline) quand le compteur disait « ok_legacy »."""
    repo = _depot_rust(tmp_path)
    pair = _paire_rust("PR-10")
    pair["last_audit"] = {"date": "2026-11-23", "by": "test-fixture",
                          "python_sha": _git_blob_sha(repo, _PY, "HEAD")}
    reg = _registre_dans_depot(repo, [pair])
    rapport, rc = _ci_strict(repo, reg)
    assert rc == 1, rapport
    cs = rapport["ci_strict"]
    assert (cs["n_ok_legacy"], cs["n_drift_rust"]) == (0, 1), cs
    assert rapport["pairs"][0]["status"] == "DRIFT"
    assert rapport["n_blocking_drift"] == 1, rapport


def test_27098_ci_strict_anomalie_rust_d_un_triplet_n_est_pas_ok(tmp_path):
    """Un triplet rouge sur son seul cote rust n'entre dans aucun seau « ok »."""
    fichiers = {_PY: _MINIMAL_NB, _CS: _MINIMAL_NB, _RU: _MINIMAL_NB}
    repo = _make_repo(tmp_path, fichiers)
    reg = _registre_dans_depot(repo, [_triplet(repo, "PCR-10", _PY, _CS, _RU)])
    _, err, rc = _update("PCR-10", repo, reg)
    assert rc == 0, err
    _git(repo, "rm", "-q", _RU)
    _commit_all(repo, "retrait du carnet rust")
    rapport, rc = _ci_strict(repo, reg)
    assert rc == 1, rapport
    cs = rapport["ci_strict"]
    assert (cs["n_ok_content"], cs["n_ok_legacy"], cs["n_drift_rust"]) == (0, 0, 1), cs
    assert rapport["n_blocking_drift"] == 1, rapport
    assert rapport["pairs"][0]["status"] == "MISSING", rapport["pairs"][0]


def test_27098_ci_strict_drift_python_et_rust_compte_une_fois(tmp_path):
    repo, reg = _depot_ci(tmp_path)
    _ajoute_une_cellule(repo, _PY)
    _ajoute_une_cellule(repo, _RU)
    rapport, rc = _ci_strict(repo, reg)
    assert rc == 1, rapport
    cs = rapport["ci_strict"]
    assert (cs["n_drift_content"], cs["n_drift_rust"]) == (1, 0), cs
    assert rapport["n_blocking_drift"] == 1, rapport


def test_schema_documente_la_paire_python_rust():
    """Le second cote est `csharp` OU `rust` (#27098) : la regle, le cas
    Python+Rust et le refus fail-closed se lisent dans `_schema.yaml`."""
    schema = (Path(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
              / "twin_pairs.d" / "_schema.yaml")
    texte = schema.read_text(encoding="utf-8")
    for jeton in ("AU MOINS UN second cote", "Paire Python+Rust", "SCHEMA ERROR",
                  "aucun `csharp_sha` n'est ecrit ni exige"):
        assert jeton in texte, f"_schema.yaml ne documente pas {jeton}"
    assert not yaml.safe_load(texte), "_schema.yaml doit rester des commentaires"
