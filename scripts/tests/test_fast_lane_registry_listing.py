"""Le registre de la voie rapide se LIT depuis la ligne de commande (#29036).

`python scripts/ci/fast_lane_registry.py` doit lister les gardes : nom,
statut (bloquant, ombre ou conseil), fichier de tranche et argv. Le conseil du
census de prose (`check_prose_walls`, non bloquant) doit y figurer.

Garde-fou : l'import du module ne doit rien ecrire sur la sortie standard.
Le `main()` ne tourne que sous `__main__`.
"""
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
REGISTRY = REPO_ROOT / "scripts" / "ci" / "fast_lane_registry.py"
CI_DIR = REGISTRY.parent

sys.path.insert(0, str(CI_DIR))
import fast_lane_registry as reg  # noqa: E402

CONSEIL_PROSE = "Prose walls census (advisory, non-blocking)"


def _executer_module():
    return subprocess.run(
        [sys.executable, str(REGISTRY)],
        capture_output=True, text=True, encoding="utf-8", cwd=str(REPO_ROOT),
        timeout=120,
    )


def test_ligne_de_commande_liste_les_gardes():
    res = _executer_module()
    assert res.returncode == 0, res.stderr
    lignes = res.stdout.splitlines()
    assert any(CONSEIL_PROSE in ligne for ligne in lignes), res.stdout


def test_conseil_prose_walls_est_non_bloquant_et_cite_sa_tranche():
    res = _executer_module()
    entete = next(
        ligne for ligne in res.stdout.splitlines() if CONSEIL_PROSE in ligne)
    assert entete.startswith("conseil"), entete
    assert "tranche59.yaml" in entete, entete
    argv = next(
        ligne for ligne in res.stdout.splitlines()
        if "check_prose_walls.py" in ligne and "argv:" in ligne)
    assert "scripts/notebook_tools/check_prose_walls.py" in argv, argv


def test_une_ligne_par_garde_et_total_coherent():
    res = _executer_module()
    entetes = [ligne for ligne in res.stdout.splitlines()
               if ligne.startswith(("bloquant", "ombre", "conseil"))]
    attendu = sum(len(getattr(reg, g)) for g in reg._REQUIRED_GROUPS)
    assert len(entetes) == attendu
    assert f"{attendu} gardes" in res.stdout


def test_garde_en_ombre_nest_pas_compte_bloquant():
    """`blocking=True` sans absorption : conclusion neutre, donc `ombre`."""
    gardes = [garde for _, garde, _ in reg.lister_gardes()]
    ombres = [g for g in gardes if g.blocking and not g.absorbed]
    assert ombres, "plus aucun garde en ombre : retirer ce statut"
    assert {reg.statut_affiche(g) for g in ombres} == {"ombre"}
    bloquants = sum(g.blocking and g.absorbed for g in gardes)
    assert f"({bloquants} bloquants, {len(ombres)} en ombre, " in (
        _executer_module().stdout)


def test_import_du_module_est_muet():
    code = ("import sys; sys.path.insert(0, %r); import fast_lane_registry"
            % str(CI_DIR))
    res = subprocess.run(
        [sys.executable, "-c", code],
        capture_output=True, text=True, encoding="utf-8", cwd=str(REPO_ROOT),
        timeout=120,
    )
    assert res.returncode == 0, res.stderr
    assert res.stdout == ""
