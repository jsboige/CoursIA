"""Audit de finitude des J-lens enregistrees (issue 6 amont, #35663) et garde a l'enregistrement.

CPU seul, ``torch`` requis. Le double de serialisation ci-dessous recopie le
couple ``JacobianLens.save`` / ``JacobianLens.load`` du paquet ``jlens`` 0.1.0
(un dictionnaire sans classe) : si le format amont change, il doit suivre.

Ce que ces tests ferment :

* la reproduction publiee de l'issue 6 amont -- ``1e16`` en float32, enregistre
  en fp16 par defaut, relu tout ``inf`` -- est vue NON FINIE par l'audit ;
* une seule entree ``inf`` dans une ``J_l`` ressort dans le top-k du readout :
  c'est le mecanisme du temoin indirect que donnent les traces committees ;
* l'audit lit le fichier avec ``torch`` seul, sans importer ``jlens`` ;
* ``fit_jlens_local.py`` ne dit plus ``FIT_OK`` sur une lentille non finie :
  le cast en fp16 est joue avant d'etre choisi, et le verdict porte sur le
  fichier relu, pas sur l'intention de l'appelant.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest
import torch

SCRIPTS = Path(__file__).resolve().parent.parent
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import check_jlens_fit_finite as cff  # noqa: E402
import fit_jlens_local as fjl  # noqa: E402

D_MODEL = 2
N_PROMPTS = 458


class _LensAmont:
    """Double du couple save/load de ``jlens.lens.JacobianLens`` (jlens 0.1.0)."""

    def __init__(self, jacobians, *, n_prompts: int, d_model: int) -> None:
        self.jacobians = {layer: J.float() for layer, J in jacobians.items()}
        self.source_layers = sorted(self.jacobians)
        self.n_prompts = n_prompts
        self.d_model = d_model

    def save(self, path: str, *, dtype=torch.float16) -> None:
        torch.save(
            {
                "J": {layer: J.to(dtype) for layer, J in self.jacobians.items()},
                "n_prompts": self.n_prompts,
                "source_layers": self.source_layers,
                "d_model": self.d_model,
            },
            path,
        )

    @classmethod
    def load(cls, path: str) -> "_LensAmont":
        checkpoint = torch.load(path, map_location="cpu", weights_only=True)
        if "J" not in checkpoint:
            raise ValueError(f"{path} is not a JacobianLens file")
        return cls(
            checkpoint["J"],
            n_prompts=checkpoint["n_prompts"],
            d_model=checkpoint["d_model"],
        )


def _lens(jacobians) -> _LensAmont:
    return _LensAmont(jacobians, n_prompts=N_PROMPTS, d_model=D_MODEL)


def _ecrire(tmp_path: Path, jacobians, *, dtype=torch.float16, name="lentille.pt") -> Path:
    path = tmp_path / name
    _lens(jacobians).save(str(path), dtype=dtype)
    return path


# --------------------------------------------------------------------------- #
# L'audit : bilans sur des jacobiennes et sur des fichiers
# --------------------------------------------------------------------------- #
def test_reproduction_de_l_issue_6_amont(tmp_path):
    """Le cas publie : 1e16 en float32, enregistre en fp16 par defaut, relu tout inf."""
    path = _ecrire(tmp_path, {0: torch.full((2, 2), 1e16, dtype=torch.float32)})
    relue = _LensAmont.load(str(path))
    assert torch.isinf(relue.jacobians[0]).all()

    bilan = cff.audit_jacobians(relue.jacobians)
    assert bilan["finite"] is False
    assert bilan["n_non_finite"] == bilan["n_inf"] == 4
    assert bilan["n_nan"] == 0
    assert bilan["max_abs_finite"] is None
    assert bilan["layers"]["0"]["n_inf"] == 4


def test_une_lentille_saine_est_finie(tmp_path):
    jacobians = {7: torch.eye(4) * 0.5, 14: torch.full((4, 4), -1.25, dtype=torch.float32)}
    path = _ecrire(tmp_path, jacobians)

    bilan = cff.audit_lens_file(path)
    assert bilan["finite"] is True
    assert bilan["n_layers"] == 2
    assert bilan["n_entries"] == 32
    assert bilan["dtypes"] == ["torch.float16"]
    assert bilan["max_abs_finite"] == 1.25
    assert bilan["n_fp16_overflow"] == bilan["n_fp16_tight"] == 0


def test_les_couches_saines_ne_masquent_pas_les_autres(tmp_path):
    """La forme du cas reel publie : des couches basses infinies, les autres saines."""
    jacobians = {0: torch.full((2, 2), 1e16, dtype=torch.float32), 17: torch.eye(2)}
    bilan = cff.audit_jacobians(_LensAmont.load(str(_ecrire(tmp_path, jacobians))).jacobians)

    assert bilan["finite"] is False
    assert bilan["n_non_finite"] == 4
    assert bilan["n_entries"] == 8
    assert bilan["layers"]["0"]["n_non_finite"] == 4
    assert bilan["layers"]["17"]["n_non_finite"] == 0
    assert bilan["max_abs_finite"] == 1.0


def test_un_nan_est_compte_a_part_d_un_infini():
    jacobians = {0: torch.tensor([[float("nan"), 1.0], [-float("inf"), 2.0]])}
    bilan = cff.audit_jacobians(jacobians)
    assert bilan["n_nan"] == 1
    assert bilan["n_inf"] == 1
    assert bilan["n_non_finite"] == 2
    assert bilan["max_abs_finite"] == 2.0


def test_un_fichier_float32_est_fini_mais_deborderait_en_fp16(tmp_path):
    """Le remede de l'issue 6 : le fichier float32 reste fini ; le cast, lui, casserait."""
    jacobians = {0: torch.tensor([[1e16, 1.0], [65504.0, 70000.0]], dtype=torch.float32)}
    path = _ecrire(tmp_path, jacobians, dtype=torch.float32)
    bilan = cff.audit_jacobians(_LensAmont.load(str(path)).jacobians)

    assert bilan["finite"] is True
    assert bilan["dtypes"] == ["torch.float32"]
    assert bilan["n_fp16_overflow"] == 2
    assert bilan["n_fp16_tight"] == 3
    assert bilan["max_abs_finite"] == pytest.approx(1e16, rel=1e-6)


def test_le_bilan_du_fichier_porte_l_empreinte_de_l_artefact(tmp_path):
    path = _ecrire(tmp_path, {7: torch.eye(2), 14: torch.eye(2)})
    bilan = cff.audit_lens_file(path)
    assert bilan["sha256"] == hashlib.sha256(path.read_bytes()).hexdigest()
    assert bilan["size_bytes"] == path.stat().st_size
    assert bilan["source_layers"] == [7, 14]
    assert bilan["n_prompts"] == N_PROMPTS
    assert bilan["d_model"] == D_MODEL


def test_un_checkpoint_d_ajustement_n_est_pas_une_lentille(tmp_path):
    """Ce que refuse deja ``JacobianLens.load`` : un fichier sans cle ``J``."""
    path = tmp_path / "qwen3-1-7b_fit_ckpt.pt"
    torch.save({"layer": 7, "J_sum": torch.eye(2), "n": 12}, str(path))
    with pytest.raises(cff.LensFileError):
        cff.audit_lens_file(path)


def test_une_jacobienne_entiere_est_refusee():
    with pytest.raises(ValueError):
        cff.audit_jacobians({0: torch.ones(2, 2, dtype=torch.int64)})


def test_aucune_jacobienne_est_refusee():
    with pytest.raises(ValueError):
        cff.audit_jacobians({})


def test_une_seule_entree_infinie_pollue_le_topk_du_readout():
    """Le mecanisme du temoin indirect sur les traces committees : une entree
    ``inf`` dans ``J_l`` ressort dans les logits de la lentille, donc dans le
    top-k d'une trace lue a cette couche (residu et desincrustation gaussiens)."""
    generator = torch.Generator().manual_seed(0)
    jacobienne = torch.eye(8) * 0.5
    jacobienne[2, 5] = float("inf")
    residu = torch.randn(3, 8, generator=generator)
    desincrustation = torch.randn(50, 8, generator=generator)

    transporte = residu @ jacobienne.T
    logits = transporte @ desincrustation.T
    valeurs, _ = torch.topk(logits, 5, dim=-1)

    assert (~torch.isfinite(transporte)).any(dim=1).all()
    assert (~torch.isfinite(valeurs)).any(dim=1).all()


# --------------------------------------------------------------------------- #
# L'audit : ligne de commande
# --------------------------------------------------------------------------- #
def test_la_ligne_de_commande_rend_un_code_par_verdict(tmp_path, capsys):
    saine = _ecrire(tmp_path, {7: torch.eye(2)}, name="saine.pt")
    cassee = _ecrire(tmp_path, {7: torch.full((2, 2), 1e16)}, name="cassee.pt")

    assert cff.main([str(saine)]) == 0
    assert "VERDICT : FINI" in capsys.readouterr().out

    assert cff.main([str(cassee)]) == 1
    sortie = capsys.readouterr().out
    assert "VERDICT : NON FINI (4 entrées non finies sur 4)" in sortie
    assert "couche 7 : 4 entrées | infinies 4 | NaN 0" in sortie

    assert cff.main([str(saine), str(cassee)]) == 1
    assert cff.main([str(tmp_path / "absente.pt")]) == 2


def test_une_couche_saine_ne_se_liste_pas_sans_demande(tmp_path, capsys):
    saine = _ecrire(tmp_path, {7: torch.eye(2), 14: torch.eye(2)})
    assert cff.main([str(saine)]) == 0
    assert "couche 7" not in capsys.readouterr().out

    assert cff.main(["--all-layers", str(saine)]) == 0
    listees = [
        line.strip()
        for line in capsys.readouterr().out.splitlines()
        if line.strip().startswith("couche ")
    ]
    assert [line.split(" :")[0] for line in listees] == ["couche 7", "couche 14"]


def test_le_bilan_json_distingue_fini_non_fini_et_illisible(tmp_path, capsys):
    saine = _ecrire(tmp_path, {7: torch.eye(2)}, name="saine.pt")
    cassee = _ecrire(tmp_path, {7: torch.full((2, 2), 1e16)}, name="cassee.pt")
    absente = tmp_path / "absente.pt"

    assert cff.main(["--json", str(saine), str(cassee), str(absente)]) == 2
    payload = json.loads(capsys.readouterr().out)
    assert payload["all_finite"] is False
    assert [rapport["finite"] for rapport in payload["files"]] == [True, False]
    assert [rapport["n_non_finite"] for rapport in payload["files"]] == [0, 4]
    assert [item["file"] for item in payload["unreadable"]] == [str(absente)]


def test_l_audit_tourne_sans_le_paquet_jlens(tmp_path):
    """Dans un interpreteur ou ``import jlens`` echoue, l'audit rend son verdict."""
    saine = _ecrire(tmp_path, {7: torch.eye(2)})
    cassee = _ecrire(tmp_path, {7: torch.full((2, 2), 1e16)}, name="cassee.pt")
    code = (
        "import sys\n"
        "sys.modules['jlens'] = None\n"
        "import check_jlens_fit_finite as cff\n"
        "try:\n"
        "    import jlens\n"
        "except ImportError:\n"
        "    pass\n"
        "else:\n"
        "    raise AssertionError('jlens importable : le temoin ne mesure rien')\n"
        "ok = cff.main([sys.argv[1]])\n"
        "cassee = cff.main([sys.argv[2]])\n"
        "assert 'jlens' not in sys.modules or sys.modules['jlens'] is None\n"
        "sys.exit(0 if (ok, cassee) == (0, 1) else 3)\n"
    )
    env = dict(os.environ, PYTHONPATH=str(SCRIPTS))
    run = subprocess.run(
        [sys.executable, "-X", "utf8", "-c", code, str(saine), str(cassee)],
        cwd=str(tmp_path),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=300,
    )
    assert run.returncode == 0, run.stderr


# --------------------------------------------------------------------------- #
# La garde a l'enregistrement : ``fit_jlens_local.py``
# --------------------------------------------------------------------------- #
def test_le_plan_garde_le_fp16_quand_le_cast_est_sans_perte():
    jacobians = {7: torch.eye(2), 14: torch.full((2, 2), 65504.0)}
    dtype, plan = fjl.storage_plan(jacobians)
    assert dtype is torch.float16
    assert plan == {"n_non_finite": 0, "n_fp16_overflow": 0}


def test_le_plan_passe_en_float32_si_le_fp16_deborde():
    jacobians = {7: torch.tensor([[1e16, 1.0], [2e16, 0.5]])}
    dtype, plan = fjl.storage_plan(jacobians)
    assert dtype is torch.float32
    assert plan == {"n_non_finite": 0, "n_fp16_overflow": 2}


def test_le_plan_compte_les_entrees_non_finies_de_l_ajustement():
    jacobians = {7: torch.tensor([[float("nan"), 1.0], [float("inf"), 0.5]])}
    dtype, plan = fjl.storage_plan(jacobians)
    assert plan["n_non_finite"] == 2
    assert plan["n_fp16_overflow"] == 0
    assert dtype is torch.float16


def test_l_enregistrement_controle_relit_le_fichier(tmp_path):
    out = tmp_path / "qwen3-1-7b_jacobian_lens.pt"
    bilan = fjl.save_lens_checked(_lens({7: torch.eye(2)}), out, _LensAmont.load)

    assert bilan == {
        "lens_dtype": "torch.float16",
        "fp16_overflow_entries": 0,
        "lens_entries": 4,
        "lens_non_finite": 0,
        "lens_max_abs_finite": 1.0,
    }
    fichier = torch.load(str(out), map_location="cpu", weights_only=True)
    assert fichier["J"][7].dtype is torch.float16


def test_un_ajustement_qui_deborde_est_ecrit_en_float32_et_reste_fini(tmp_path):
    """Sans la garde, ce cas s'enregistrait tout inf (test de reproduction ci-dessus)."""
    jacobians = {7: torch.full((2, 2), 1e16, dtype=torch.float32)}
    lens = _lens(jacobians)
    out = tmp_path / "qwen3-1-7b_jacobian_lens.pt"

    bilan = fjl.save_lens_checked(lens, out, _LensAmont.load)

    assert bilan["lens_dtype"] == "torch.float32"
    assert bilan["fp16_overflow_entries"] == 4
    assert bilan["lens_non_finite"] == 0
    relue = _LensAmont.load(str(out))
    assert torch.isfinite(relue.jacobians[7]).all()
    assert torch.equal(relue.jacobians[7], lens.jacobians[7])


def test_un_ajustement_non_fini_n_est_pas_enregistre(tmp_path):
    out = tmp_path / "qwen3-1-7b_jacobian_lens.pt"
    lens = _lens({7: torch.tensor([[float("inf"), 1.0]])})
    with pytest.raises(cff.LensNotFiniteError):
        fjl.save_lens_checked(lens, out, _LensAmont.load)
    assert not out.exists()


def test_le_verdict_porte_sur_le_fichier_pas_sur_l_intention(tmp_path):
    """Une ecriture qui ignore le dtype demande ne passe pas la relecture."""

    class _EcritureQuiIgnoreLeDtype(_LensAmont):
        def save(self, path: str, *, dtype=torch.float16) -> None:
            super().save(path, dtype=torch.float16)

    lens = _EcritureQuiIgnoreLeDtype(
        {7: torch.full((2, 2), 1e16, dtype=torch.float32)},
        n_prompts=N_PROMPTS,
        d_model=D_MODEL,
    )
    with pytest.raises(cff.LensNotFiniteError):
        fjl.save_lens_checked(lens, tmp_path / "lentille.pt", _LensAmont.load)


def test_le_script_passe_par_l_enregistrement_controle():
    source = (SCRIPTS / "fit_jlens_local.py").read_text(encoding="utf-8")
    assert "save_lens_checked(lens, out, jlens.JacobianLens.load)" in source
    assert "lens.save(str(out))" not in source
    assert '"lens_dtype": audit["lens_dtype"]' in source
    assert '"lens_non_finite": audit["lens_non_finite"]' in source


# --------------------------------------------------------------------------- #
# Provenance : le fichier enregistre ne dit pas de quel ajustement il vient
# --------------------------------------------------------------------------- #
def _fiche(lens: Path, *, model: str, sha256: str | None = None) -> Path:
    """Ecrit le fiche d'ajustement voisin d'une lentille, comme le fit le fait."""
    stats = {
        "model": model,
        "source_layers": [7, 14],
        "d_model": D_MODEL,
        "lens_sha256": sha256 if sha256 is not None else cff.sha256_file(lens),
    }
    chemin = cff.fit_stats_path(lens)
    chemin.write_text(json.dumps(stats, indent=2), encoding="utf-8")
    return chemin


def test_le_fiche_d_ajustement_attribue_la_lentille(tmp_path):
    """Le fichier enregistre ne porte ni modele ni empreinte : le fiche les porte."""
    lens = _ecrire(
        tmp_path, {7: torch.eye(2), 14: torch.eye(2)}, name="qwen3-1-7b_jacobian_lens.pt"
    )
    fiche = _fiche(lens, model="Qwen/Qwen3-1.7B-Base")

    bilan = cff.audit_lens_file(lens)
    assert bilan["provenance"]["status"] == "conforme"
    assert bilan["provenance"]["model"] == "Qwen/Qwen3-1.7B-Base"
    assert bilan["provenance"]["lens_sha256"] == bilan["sha256"]
    assert bilan["provenance"]["stats_path"] == str(fiche)


def test_une_lentille_sans_fiche_est_auditee_mais_non_attribuee(tmp_path):
    lens = _ecrire(tmp_path, {7: torch.eye(2)})
    bilan = cff.audit_lens_file(lens)
    assert bilan["provenance"]["status"] == "absent"
    assert bilan["provenance"]["model"] is None


def test_un_fiche_qui_decrit_un_autre_fichier_est_signale_incoherent(tmp_path):
    lens = _ecrire(tmp_path, {7: torch.eye(2)}, name="qwen3-5-2b_jacobian_lens.pt")
    _fiche(lens, model="Qwen/Qwen3.5-2B-Base", sha256="0" * 64)

    bilan = cff.audit_lens_file(lens)
    assert bilan["provenance"]["status"] == "incoherent"
    assert bilan["provenance"]["model"] == "Qwen/Qwen3.5-2B-Base"


def test_le_code_de_sortie_3_tombe_sur_une_provenance_incoherente(tmp_path, capsys):
    lens = _ecrire(tmp_path, {7: torch.eye(2)}, name="qwen3-5-2b_jacobian_lens.pt")
    _fiche(lens, model="Qwen/Qwen3.5-2B-Base", sha256="0" * 64)

    assert cff.main([str(lens)]) == 3
    assert "provenance : INCOHÉRENTE" in capsys.readouterr().out


def test_l_absence_de_fiche_ne_change_pas_le_code_de_sortie(tmp_path, capsys):
    lens = _ecrire(tmp_path, {7: torch.eye(2)})
    assert cff.main([str(lens)]) == 0
    assert "provenance : non attestée" in capsys.readouterr().out


def test_la_finitude_l_emporte_sur_la_provenance(tmp_path):
    lens = _ecrire(
        tmp_path, {7: torch.full((2, 2), 1e16)}, name="cassee_jacobian_lens.pt"
    )
    _fiche(lens, model="Qwen/Qwen3.5-2B-Base", sha256="0" * 64)
    assert cff.main([str(lens)]) == 1
