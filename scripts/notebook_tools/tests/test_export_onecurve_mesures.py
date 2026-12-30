"""Tests de export_onecurve_mesures : l'artefact versionne ne porte aucun chemin de machine.

Issue #35366 (revue de la PR #35585) : le manifeste embarquait, pour chacun des 21 runs,
les chemins absolus du poste d'entrainement (``run`` et ``ckpt`` du resume de run). La
fonction ``sans_chemins_machines`` les remplace par leur dernier segment.

Temoins verifies :
1. Un chemin POSIX absolu est reduit a son dernier segment.
2. Un chemin Windows absolu aussi, quelle que soit l'ecriture du separateur.
3. La reduction descend dans les dictionnaires et les listes, sans toucher aux cles.
4. Les valeurs qui ne sont pas des chemins absolus sont conservees telles quelles
   (texte, nombre, booleen, None, chemin relatif).
5. Un resume de run reel est sans chemin apres passage, et garde ses mesures.
"""
from __future__ import annotations

import sys
from pathlib import Path

# Permet d'importer le module sans setup pytest
sys.path.insert(0, str(Path(__file__).parent.parent))
import export_onecurve_mesures as ex  # noqa: E402


def test_un_chemin_posix_absolu_est_reduit_a_son_dernier_segment() -> None:
    assert ex.sans_chemins_machines("/home/jesse/onecurve-results/my_runs/atelier_detach_seed0") == "atelier_detach_seed0"


def test_un_chemin_windows_absolu_est_reduit_lui_aussi() -> None:
    assert ex.sans_chemins_machines("C:\\Users\\quelqu\\un\\runs\\bike_detach_seed0") == "bike_detach_seed0"
    assert ex.sans_chemins_machines("D:/un/dossier/checkpoints/ckpt_9999.pt") == "ckpt_9999.pt"


def test_la_reduction_descend_dans_les_dictionnaires_et_les_listes() -> None:
    bloc = {
        "run": "/un/dossier/atelier_detach_seed0",
        "ckpt": "/un/dossier/atelier_detach_seed0/checkpoints/ckpt_9999.pt",
        "vues": [{"chemin": "/un/dossier/val_0000.png", "psnr": 21.5}],
    }
    attendu = {
        "run": "atelier_detach_seed0",
        "ckpt": "ckpt_9999.pt",
        "vues": [{"chemin": "val_0000.png", "psnr": 21.5}],
    }
    assert ex.sans_chemins_machines(bloc) == attendu


def test_les_valeurs_qui_ne_sont_pas_des_chemins_absolus_sont_conservees() -> None:
    bloc = {
        "psnr": 20.815771341323853,
        "ok": True,
        "absent": None,
        "nom": "atelier_detach_seed0",
        "relatif": "rescore/val_metrics.csv",
        "texte": "un run de 10 000 pas prend / quelque part / 6 a 26 minutes",
    }
    assert ex.sans_chemins_machines(bloc) == bloc
    assert ex.sans_chemins_machines(None) is None
    assert ex.sans_chemins_machines(3) == 3


def test_un_resume_de_run_garde_ses_mesures_et_perd_ses_chemins() -> None:
    resume = {
        "psnr": 20.815771341323853,
        "psnr_gtmean": 25.76787567138672,
        "n_views": 8,
        "run": "/home/jesse/onecurve-results/my_runs/atelier_detach_seed0",
        "ckpt": "/home/jesse/onecurve-results/my_runs/atelier_detach_seed0/checkpoints/ckpt_9999.pt",
    }
    apres = ex.sans_chemins_machines(resume)
    assert apres["psnr"] == resume["psnr"]
    assert apres["psnr_gtmean"] == resume["psnr_gtmean"]
    assert apres["n_views"] == 8
    assert apres["run"] == "atelier_detach_seed0"
    assert apres["ckpt"] == "ckpt_9999.pt"
    assert "/home/" not in str(apres)
