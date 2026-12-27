"""Tests de la base invite multi-lacs (`--guest-base`, #32239).

Chaque `project-path` rejoint la base donne une racine propre : deux lacs
de la meme PR ne peuvent plus se faire passer pour un seul lac resident.
Les faux builds n'executent ni WSL, ni lake, ni GitHub.
"""

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import attest_local_build as organ  # noqa: E402
import guest_root as guest  # noqa: E402

LACS = [
    {"lake": "search", "project-path": "MyIA.AI.Notebooks/Search/search_lean"},
    {"lake": "finiteness", "project-path": "MyIA.AI.Notebooks/SymbolicAI/Lean/finiteness_lean"},
]


def _prepare(monkeypatch, tmp_path):
    monkeypatch.setattr(organ, "current_login",
                        lambda: organ.attestation.ATTESTATION_AUTHOR)
    monkeypatch.setattr(organ, "pr_head", lambda repo, pr: "a" * 40)
    monkeypatch.setattr(organ, "pr_files", lambda repo, pr: ["Preuve.lean"])
    monkeypatch.setattr(organ, "manifest_at_head", lambda repo, head: {})
    monkeypatch.setattr(organ, "select_lakes", lambda files, head, base: LACS)
    monkeypatch.setattr(organ, "REPO_ROOT", tmp_path)
    monkeypatch.setattr(organ, "_clear_stale_worktree", lambda path: None)
    monkeypatch.setattr(organ, "cleanup_worktree", lambda path: None)
    monkeypatch.setattr(organ, "_run", lambda *args, **kwargs:
                        type("Process", (), {"returncode": 0, "stderr": "", "stdout": ""})())
    monkeypatch.setattr(organ, "_declared_packages", lambda path: False)
    monkeypatch.setattr(organ.attest_build_targets, "resolve_targets",
                        lambda *args, **kwargs: {"ok": True, "targets": ["Preuve"]})


def test_deux_lacs_sont_construits_sur_deux_racines(monkeypatch, tmp_path):
    _prepare(monkeypatch, tmp_path)
    appels = []

    def faux_build(lake, root, *args, **kwargs):
        appels.append((lake["lake"], root))
        return {"lake": lake["lake"], "ok": True, "exit_code": 0, "jobs": 1,
                "guest_root": root}

    monkeypatch.setattr(organ, "build_guest_lake", faux_build)
    monkeypatch.setattr(organ, "post_attestation", lambda *args: "42")
    resultat = organ.attest(32019, "jsboige/CoursIA", 60.0, False,
                            backend="wsl", guest_base="/home/jesse/at/v4333c")
    attendues = [guest.guest_lake_root("/home/jesse/at/v4333c", lac) for lac in LACS]
    assert appels == list(zip(("search", "finiteness"), attendues))
    assert resultat["guest_roots"] == dict(zip(("search", "finiteness"), attendues))
    assert [b["guest_root"] for b in resultat["builds"]] == attendues
    assert resultat["ok"] is True


def test_dry_run_rend_une_mesure_par_lac(monkeypatch, tmp_path):
    _prepare(monkeypatch, tmp_path)
    vues = []

    def faux_check(racines, limite):
        vues.append(racines)
        assert len(racines) == 2
        return {"cache_check": [{"lake": lac["lake"], "ok": True} for lac in LACS],
                "guest_write_paths": [{"lake": lac["lake"], "within_limit": True}
                                      for lac in LACS],
                "ok": True, "reason": "pret"}

    monkeypatch.setattr(guest, "check_guest_roots", faux_check)
    resultat = organ.attest(32019, "jsboige/CoursIA", 60.0, True,
                            backend="wsl", guest_base="/home/jesse/at/v4333c")
    assert len(vues) == 1
    assert len(resultat["cache_check"]) == 2
    assert len(resultat["guest_write_paths"]) == 2
    assert resultat["ok"] is True


def test_exclusivite_et_refus_natif(monkeypatch):
    monkeypatch.setattr(organ, "current_login",
                        lambda: organ.attestation.ATTESTATION_AUTHOR)
    with pytest.raises(organ.OrganError, match="exclusifs"):
        organ.attest(32019, "jsboige/CoursIA", None, True, backend="wsl",
                     guest_root="/home/jesse/un", guest_base="/home/jesse/at")
    with pytest.raises(organ.OrganError, match="wsl"):
        organ.attest(32019, "jsboige/CoursIA", None, True, backend="native",
                     guest_base="/home/jesse/at")


def test_un_lac_absent_empeche_toute_attestation(monkeypatch, tmp_path):
    _prepare(monkeypatch, tmp_path)
    monkeypatch.setattr(organ.guest, "probe_guest_root", lambda root:
                        {"ok": root.endswith("search_lean"), "root": root,
                         "reason": "racine invite absente : finiteness"})
    monkeypatch.setattr(organ.guest, "measure_guest_write_path", lambda root:
                        {"within_limit": True, "root": root, "longest": 50})
    resultat = organ.attest(32019, "jsboige/CoursIA", 60.0, True,
                            backend="wsl", guest_base="/home/jesse/at/v4333c")
    assert resultat["ok"] is False
    assert "finiteness" in resultat["reason"]
    assert resultat["posted"] is False
    assert resultat["comment_id"] == ""
    assert len(resultat["guest_write_paths"]) == 2


def test_build_rend_lechec_nomme_et_ne_poste_pas(monkeypatch, tmp_path):
    _prepare(monkeypatch, tmp_path)

    def faux_build(lake, root, *args, **kwargs):
        return {"lake": lake["lake"], "ok": lake["lake"] == "search",
                "reason": "racine invite absente : finiteness",
                "errors": [], "jobs": 1}

    monkeypatch.setattr(organ, "build_guest_lake", faux_build)
    monkeypatch.setattr(organ, "post_attestation",
                        lambda *args: pytest.fail("attestation interdite sur echec"))
    resultat = organ.attest(32019, "jsboige/CoursIA", 60.0, False,
                            backend="wsl", guest_base="/home/jesse/at/v4333c")
    assert resultat["ok"] is False
    assert resultat["posted"] is False
    assert "finiteness" in resultat["reason"]


def test_measure_paths_rend_une_ligne_par_lac(monkeypatch, tmp_path, capsys):
    """`--measure-paths` avec `--guest-base` : une ligne par lac.

    Les pivots natifs ne servent pas dans ce mode : la grandeur utile est
    le chemin d'ecriture que chaque racine invite porte dans l'invite.
    """
    _prepare(monkeypatch, tmp_path)
    monkeypatch.setattr(guest, "check_guest_roots", lambda racines, limite: {
        "cache_check": [{"lake": lac["lake"], "ok": True} for lac in LACS],
        "guest_write_paths": [
            {"lake": lac["lake"], "guest_root": guest.guest_lake_root(
                "/home/jesse/at/v4333c", lac),
             "longest": 90 + index, "longest_path": "/home/jesse/at/v4333c/x",
             "headroom": 249 - 90 - index, "within_limit": True}
            for index, lac in enumerate(LACS)],
        "ok": True, "reason": "pret"})
    rc = organ.main(["32019", "--backend", "wsl", "--dry-run", "--measure-paths",
                     "--guest-base", "/home/jesse/at/v4333c"])
    assert rc == 0
    lignes = [ligne for ligne in capsys.readouterr().err.splitlines()
              if "mesure lac" in ligne]
    assert len(lignes) == 2, lignes
    assert "search" in lignes[0] and "finiteness" in lignes[1], lignes


def test_la_cli_transmet_la_base_et_le_backend(monkeypatch):
    """Faux negatif vise : sans l'option, `attest` ne voit pas la base."""
    recu = {}

    def faux_attest(pr, repo, timeout, dry_run, **kwargs):
        recu.update(kwargs)
        return {"pr": pr, "ok": True, "dry_run": True, "reason": "stub"}

    monkeypatch.setattr(organ, "attest", faux_attest)
    rc = organ.main(["32019", "--backend", "wsl", "--dry-run",
                     "--guest-base", "/home/jesse/at/v4333c"])
    assert rc == 0
    assert recu["guest_base"] == "/home/jesse/at/v4333c"
    assert recu["guest_root"] is None
    assert recu["backend"] == "wsl"
