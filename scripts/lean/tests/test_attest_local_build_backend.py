"""Tests du backend de l'organe d'attestation (`scripts/lean/attest_local_build.py`).

Le remede du lac `differential_lean` est le **backend WSL** de `lean_exec.py`
(criteres 1 et 2 de #32283). Deux obstacles l'ont rendu muet :

1. **Le diagnostic du refus d'admission etait perdu.** `lean_exec` refuse une
   demande `wsl` quand la racine du lac est deja epinglee `native` -- le
   motif est dans `reason`/`backend_detail`, mais l'organe d'attestation ne
   les recopiait pas : le verdict se lisait « build en echec : <lake> », sans
   cause, et le refus d'admission se confondait avec un echec de
   compilation.

2. **La racine de lake etait la CLE d'epinglage.** Le registre
   `backends.json` epingle le backend **par racine de lac**, et cette racine
   est le chemin du worktree d'attestation -- deterministe par PR. Un
   worktree deja epingle `native` refusait donc `wsl` pour toujours. Donner
   au backend WSL son **propre** worktree rend la racine inconnue de
   l'epinglage : le backend demande est pose en premier-ecrivain, et les
   pivots natifs (leur cache, leur epinglage) ne sont pas touche -- ni
   `--repin`, ni purge.

Fixtures synthetiques sous ``tmp_path``. Aucun lake, aucun reseau, aucun
`lake build` : le test porte la PROPAGATION du diagnostic et le NOM du
worktree, pas la compilation.
"""

import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import attest_local_build as organ  # noqa: E402


#: Le motif que `lean_exec` rend sur un refus d'epinglage non conforme.
MOTIF_REFUS = (
    "backend epingle=native, demande=wsl : changer exige --repin ET un "
    "cache purge (rm -rf .lake/build) — bascule implicite = 1-2 h de "
    "recompilation Mathlib"
)


def _lac(worktree: Path) -> dict:
    """Lake factice : un repertoire de projet et son chemin relatif."""
    chemin = "MyIA.AI.Notebooks/SymbolicAI/Lean/differential_lean"
    (worktree / chemin).mkdir(parents=True)
    (worktree / chemin / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    return {"lake": "differential_lean", "project-path": chemin}


def _refus(monkeypatch, tmp_path):
    """`build_lake` sur un refus d'admission : aucun lake, aucun build."""
    monkeypatch.setattr(
        organ,
        "prepare_lake",
        lambda lake_dir, cache_root: {"ok": True, "cache": "not-needed",
                                       "junction": False},
    )
    monkeypatch.setattr(
        organ,
        "run_lake_build",
        lambda *args, **kwargs: {
            "exit_code": 125,
            "status": "refused",
            "reason": MOTIF_REFUS,
            "lean_backend": None,
            "backend_detail": MOTIF_REFUS,
            "errors": [],
            "stdout_tail": "",
            "stderr_tail": "",
        },
    )
    return organ.build_lake(
        _lac(tmp_path), tmp_path, tmp_path / "pivot", 60.0, backend="wsl"
    )


def test_un_refus_d_admission_nomme_sa_cause(monkeypatch, tmp_path):
    """Le motif du refus d'admission se lit dans le verdict du build."""
    resultat = _refus(monkeypatch, tmp_path)
    assert resultat["ok"] is False
    assert resultat["refused"] is True
    assert resultat["reason"] == MOTIF_REFUS
    assert resultat["status"] == "refused"
    assert resultat["exit_code"] == 125


def test_le_backend_tranche_est_propage(monkeypatch, tmp_path):
    """`lean_backend` et `backend_detail` voyagent avec le verdict."""
    resultat = _refus(monkeypatch, tmp_path)
    assert resultat["lean_backend"] is None
    assert resultat["backend_detail"] == MOTIF_REFUS


def test_un_echec_de_compilation_garde_son_raison_propre(monkeypatch, tmp_path):
    """Un echec de build n'est PAS un refus : la voie d'avant est inchangee."""
    monkeypatch.setattr(
        organ,
        "prepare_lake",
        lambda lake_dir, cache_root: {"ok": True, "cache": "not-needed",
                                       "junction": False},
    )
    monkeypatch.setattr(
        organ,
        "run_lake_build",
        lambda *args, **kwargs: {
            "exit_code": 1,
            "status": "failed",
            "reason": None,
            "lean_backend": "wsl",
            "backend_detail": "epingle=wsl",
            "errors": ["exemple.lean:3:10: erreur de type"],
            "stdout_tail": "erreur de type\n",
            "stderr_tail": "",
        },
    )
    resultat = organ.build_lake(
        _lac(tmp_path), tmp_path, tmp_path / "pivot", 60.0, backend="wsl"
    )
    assert resultat["ok"] is False
    # Pas de refus : le marqueur reste absent, la raison vient de la sortie.
    assert "refused" not in resultat
    assert resultat["lean_backend"] == "wsl"
    assert resultat["errors"] == ["exemple.lean:3:10: erreur de type"]


def test_le_worktree_wsl_a_son_propre_racine():
    """Le backend WSL ne partage pas la racine epinglee du backend natif."""
    natif = organ._worktree_path_backend(23506, "native")
    wsl = organ._worktree_path_backend(23506, "wsl")
    assert natif != wsl
    assert wsl.name.endswith("-wsl")
    # Sous le scratch du clone principal, jamais a la racine d'un disque
    # (#34120), et d'un nom COURT : le chemin que `lean.exe` ecrit compte.
    assert natif == organ.scratch_root() / "wt-23506"
    assert wsl == organ.scratch_root() / "wt-23506-wsl"


def test_le_worktree_reste_deterministe_par_backend():
    """Le determinisme par (PR, backend) est preserve -- c'est lui qui
    rend le cache de build reutilisable d'un essai a l'autre (#26699)."""
    assert organ._worktree_path_backend(23506, "wsl") == organ._worktree_path_backend(23506, "wsl")
    assert organ._worktree_path_backend(23506, "wsl") != organ._worktree_path_backend(23506, "native")


def test_le_worktree_par_defaut_reste_le_natif():
    """Sans backend explicite, le chemin est celui de `_worktree_path` : le
    backend natif garde sa racine propre."""
    assert organ._worktree_path(23506) == organ._worktree_path_backend(23506, "native")


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-q"]))
