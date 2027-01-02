# Tests du separateur de jambes de budget (GRPO/DAPO, #15293).
#
# Temoin synthetique a deux jambes : un meme modele, deux graines au budget
# 384 (delta 0,1) et deux graines au budget 1024 (delta 0,5). La lecture par
# jambe doit tenir 0,1 et 0,5 a part ; l'agregat par modele, lui, les melange
# en 0,3 -- c'est exactement le melange que la campagne doit signaler.
#
# Deux defauts releves en revue (adjoint, 02/01) et figes ici :
#   - le rendu markdown annoncait un tableau « par jambe » et y placait la
#     moyenne d'etage tous budgets confondus ;
#   - le controle de concordance ignorait un modele absent du resume publie,
#     alors que la documentation promet une sortie en erreur.

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

import probe_15099_leg_split as organ  # noqa: E402

MODELE = "qwen3_8b"
ETAGE = organ.harness.MODELS[MODELE]["tier"]


def _graine(seed: int, budget: int, delta: float) -> dict[str, Any]:
    """Un artefact de graine minimal : le separateur ne lit que ces champs.

    `max_steps` vaut le budget de pas du harnais pour que `classify_run`
    rende « seed » ; sans longueur de completion dans `log_history`, la
    courbe est declaree saine des que le delta est positif.
    """
    return {
        "model_key": MODELE,
        "seed": seed,
        "max_steps": organ.harness.MAX_STEPS,
        "max_completion_length": budget,
        "pre_eval": {"reward_mean": 0.0},
        "post_eval": {"reward_mean": delta},
        "log_history": [],
    }


def _ecrire(dossier: Path, graines: list[dict[str, Any]]) -> None:
    dossier.mkdir(parents=True, exist_ok=True)
    for graine in graines:
        nom = f"{MODELE}_seed{graine['seed']}.json"
        (dossier / nom).write_text(json.dumps(graine), encoding="utf-8")


def _deux_jambes(racine: Path) -> Path:
    _ecrire(racine / "c384", [_graine(1, 384, 0.1), _graine(2, 384, 0.1)])
    _ecrire(racine / "c1024", [_graine(3, 1024, 0.5), _graine(4, 1024, 0.5)])
    return racine


def _scores(racine: Path) -> list[tuple[str, Path, dict[str, Any]]]:
    scores, _autres = organ.classer(organ.lire_runs(racine))
    return scores


def test_lecture_par_jambe_tient_les_deux_budgets_a_part(tmp_path: Path) -> None:
    scores = _scores(_deux_jambes(tmp_path))
    assert len(scores) == 4

    par_jambe = organ.table_par_jambe(scores)
    assert sorted(par_jambe) == [384, 1024]
    assert par_jambe[384]["per_model"][MODELE]["delta_mean"] == pytest.approx(0.1)
    assert par_jambe[1024]["per_model"][MODELE]["delta_mean"] == pytest.approx(0.5)

    par_modele = organ.aggregate_par_modele(scores)
    assert par_modele["per_model"][MODELE]["delta_mean"] == pytest.approx(0.3)
    # Le separateur signale le melange, modele par modele.
    ecarts = organ.ecart_agregats(par_jambe, par_modele)
    assert [e["model_key"] for e in ecarts] == [MODELE]
    assert ecarts[0]["ecart_max"] == pytest.approx(0.2)


def test_markdown_etiquette_les_moyennes_d_etage_par_budget(tmp_path: Path) -> None:
    scores = _scores(_deux_jambes(tmp_path))
    markdown = organ.rendre_markdown(organ.table_par_jambe(scores),
                                     organ.aggregate_par_modele(scores))
    lignes = markdown.split("\n")

    titre_global = next(i for i, ligne in enumerate(lignes)
                        if "tous budgets confondus" in ligne)
    en_tete = next(i for i, ligne in enumerate(lignes)
                   if ligne.startswith("| Jambe de budget"))
    jambe = lignes[en_tete:titre_global]

    # Chaque ligne du tableau par jambe porte son budget en premiere cellule,
    # en-tete et separateur exclus.
    for ligne in jambe[2:]:
        if ligne.startswith("|"):
            premiere_cellule = ligne.split("|")[1].strip()
            assert premiere_cellule.startswith(("384", "1024")), ligne

    assert any(ligne.startswith("| 384 : **moyenne etage ")
               and "| 0,1000 |" in ligne for ligne in jambe)
    assert any(ligne.startswith("| 1024 : **moyenne etage ")
               and "| 0,5000 |" in ligne for ligne in jambe)
    # La moyenne tous budgets confondus n'entre pas dans le tableau par jambe :
    # elle figure une seule fois, dans son propre tableau.
    assert sum("0,3000" in ligne for ligne in jambe) == 0
    assert sum("0,3000" in ligne for ligne in lignes[titre_global:]) == 1


def test_une_seule_jambe_rend_les_meme_moyennes_que_l_agregat(tmp_path: Path) -> None:
    _ecrire(tmp_path, [_graine(1, 384, 0.1), _graine(2, 384, 0.3)])
    scores = _scores(tmp_path)
    par_jambe = organ.table_par_jambe(scores)
    par_modele = organ.aggregate_par_modele(scores)

    assert list(par_jambe) == [384]
    assert (par_jambe[384]["tiers"][ETAGE]["delta_mean"]
            == pytest.approx(par_modele["tiers"][ETAGE]["delta_mean"]))
    assert organ.ecart_agregats(par_jambe, par_modele) == []


def _resume(per_model: dict[str, Any]) -> str:
    return json.dumps({"per_model": per_model})


def test_concordance_signale_un_modele_absent_du_resume(tmp_path: Path) -> None:
    _ecrire(tmp_path, [_graine(1, 384, 0.1), _graine(2, 384, 0.2)])
    (tmp_path / "summary.json").write_text(_resume({}), encoding="utf-8")

    lignes = organ.verifier_contre_summary(
        tmp_path, organ.aggregate_par_modele(_scores(tmp_path)))

    assert [ligne["model_key"] for ligne in lignes] == [MODELE]
    assert lignes[0]["concordant"] is False
    assert lignes[0]["ecart"] == "scoree ici, absente du resume publie"


def test_concordance_signale_un_modele_publie_sans_graine_ici(tmp_path: Path) -> None:
    _ecrire(tmp_path, [_graine(1, 384, 0.1), _graine(2, 384, 0.2)])
    publie = {
        MODELE: {"n_seeds": 2, "delta_mean": 0.15, "delta_std": 0.05},
        "minicpm5": {"n_seeds": 2, "delta_mean": 0.02, "delta_std": 0.01},
    }
    (tmp_path / "summary.json").write_text(_resume(publie), encoding="utf-8")

    lignes = organ.verifier_contre_summary(
        tmp_path, organ.aggregate_par_modele(_scores(tmp_path)))
    par_modele = {ligne["model_key"]: ligne for ligne in lignes}

    assert par_modele[MODELE]["concordant"] is True
    assert par_modele[MODELE]["ecart"] is None
    assert par_modele["minicpm5"]["concordant"] is False
    assert par_modele["minicpm5"]["ecart"] == (
        "publiee, absente des artefacts scores ici")


def test_concordance_signale_un_chiffre_different(tmp_path: Path) -> None:
    _ecrire(tmp_path, [_graine(1, 384, 0.1), _graine(2, 384, 0.2)])
    publie = {MODELE: {"n_seeds": 2, "delta_mean": 0.25, "delta_std": 0.05}}
    (tmp_path / "summary.json").write_text(_resume(publie), encoding="utf-8")

    lignes = organ.verifier_contre_summary(
        tmp_path, organ.aggregate_par_modele(_scores(tmp_path)))

    assert lignes[0]["concordant"] is False
    assert lignes[0]["controles"] == {
        "n_seeds": True, "delta_mean": False, "delta_std": True}


def test_main_sort_en_erreur_quand_le_resume_ignore_un_modele(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    _ecrire(tmp_path, [_graine(1, 384, 0.1), _graine(2, 384, 0.2)])
    (tmp_path / "summary.json").write_text(_resume({}), encoding="utf-8")
    monkeypatch.setattr(sys, "argv", [
        "probe_15099_leg_split.py", "--results-dir", str(tmp_path), "--sans-sonde"])

    assert organ.main() == 1

    sortie = capsys.readouterr().out
    assert "DISCORDANCE" in sortie
    assert "scoree ici, absente du resume publie" in sortie
