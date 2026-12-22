"""Tests de l'instrumentation par checkpoint du runner des bras (ICT-25).

Ce que ce test prouve
---------------------
  1. **Sans plan**, le runner garde son comportement historique : sortie
     ephemere, `save_strategy="no"`, aucune mesure. C'est le mode par defaut,
     jamais un chemin degrade.
  2. **Avec un plan**, la sortie est **durable** (racine stable declaree) et la
     strategie devient `"steps"` : c'est ce qui produit une **serie par
     checkpoint** (30 points au reglage `save_steps=4`) et non une serie par
     graine (un point).
  3. Le plan **refuse** une batterie sans racine durable, et une racine sous
     le repertoire temporaire (un artefact ecrit la ne survit pas au run).
  4. Le runner **signale** le cas « aucun checkpoint serialise » plutot que de
     laisser croire a une serie qu'il n'a pas produite.
  5. Le runner **branche** le plan et la callback (verification au niveau
     SOURCE : le runner importe torch/trl/peft, il ne peut pas etre importe
     dans un test CPU).
  6. L'echantillonnage se fait en **mode evaluation** : le dropout du chemin
     LoRA ne doit pas polluer un artefact mesure.

Le module `ict25_instrumentation` est **volontairement sans import lourd** :
sa partie decidable est testable ici, en CI, ou ni torch ni transformers ne
sont installes.
"""
from __future__ import annotations

import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

import ict25a_probe_battery as probe  # noqa: E402
import ict25_instrumentation as instrum  # noqa: E402


def _racine_stable(tmp_path, monkeypatch) -> Path:
    """Racine hors du temporaire *simule* : le test controle le temporaire."""
    faux_temp = tmp_path / "temp-systeme"
    faux_temp.mkdir(parents=True, exist_ok=True)
    monkeypatch.setattr(probe.tempfile, "gettempdir", lambda: str(faux_temp))
    racine = tmp_path / "worktrees" / "ict25_arms"
    racine.mkdir(parents=True, exist_ok=True)
    return racine


def _plan(racine: Path, save_steps: int | None = 4) -> dict:
    return probe.plan_instrumentation(racine, None, save_steps=save_steps)


# --- 1. Le mode par defaut ne change rien ---------------------------------------

def test_sans_plan_le_runner_garde_son_comportement_historique():
    """Sans plan, la sortie reste ephemere et rien n'est serialise."""
    plan = instrum.plan_sauvegardes(
        None, "N-signal", 0, sortie_par_defaut="/tmp/ict25_N-signal_0_42")
    assert plan["output_dir"] == "/tmp/ict25_N-signal_0_42"
    assert plan["save_strategy"] == "no"
    assert plan["save_steps"] is None
    assert plan["instrumented"] is False


def test_un_plan_vide_est_traite_comme_une_absence_de_plan():
    plan = instrum.plan_sauvegardes(
        {}, "N-informe", 1, sortie_par_defaut="/tmp/x")
    assert plan["save_strategy"] == "no"
    assert plan["instrumented"] is False


# --- 2. Le plan instrumente : sortie durable et checkpoints serialises -----------

def test_un_plan_instrumente_choisit_une_sortie_durable_et_serialisee(tmp_path,
                                                                     monkeypatch):
    """La sortie sort de `/tmp` et le trainer serialise tous les `save_steps`."""
    racine = _racine_stable(tmp_path, monkeypatch)
    plan = _plan(racine, save_steps=4)
    sorties = instrum.plan_sauvegardes(
        plan, "N-signal", 0, sortie_par_defaut="/tmp/ict25_N-signal_0_42")
    assert sorties["instrumented"] is True
    assert sorties["save_strategy"] == "steps"
    assert sorties["save_steps"] == 4
    # La sortie est SOUS la racine stable, et elle existe : le trainer y
    # ecrit des checkpoints, il faut donc qu'elle soit la deja.
    assert Path(sorties["output_dir"]) == racine / "N-signal_s0"
    assert Path(sorties["output_dir"]).is_dir()
    # Ni le dossier par defaut du mode temporaire, ni rien sous le temporaire
    # simule. Le chemin reel de tmp_path peut, lui, commencer par /tmp.
    assert sorties["output_dir"] != "/tmp/ict25_N-signal_0_42"
    assert not Path(sorties["output_dir"]).is_relative_to(probe.tempfile.gettempdir())


def test_chaque_graine_a_son_propre_repertoire(tmp_path, monkeypatch):
    """Deux graines du meme bras ne peuvent pas ecrire au meme endroit."""
    racine = _racine_stable(tmp_path, monkeypatch)
    plan = _plan(racine)
    a = instrum.plan_sauvegardes(plan, "N-signal", 0, sortie_par_defaut="/tmp/a")
    b = instrum.plan_sauvegardes(plan, "N-signal", 1, sortie_par_defaut="/tmp/b")
    assert a["output_dir"] != b["output_dir"]


# --- 3. Les refus du plan ---------------------------------------------------------

def test_le_plan_refuse_une_batterie_sans_racine_durable():
    """`--probe-battery` sans `--checkpoint-dir` : les activations ecrites
    dans un repertoire temporaire ne survivraient pas au run."""
    with pytest.raises(ValueError):
        probe.plan_instrumentation(None, "batterie.json")


def test_le_plan_refuse_une_racine_temporaire(tmp_path, monkeypatch):
    """Une racine sous le repertoire temporaire du systeme est refusee."""
    faux_temp = tmp_path / "temp-systeme"
    faux_temp.mkdir(parents=True, exist_ok=True)
    monkeypatch.setattr(probe.tempfile, "gettempdir", lambda: str(faux_temp))
    with pytest.raises(ValueError):
        probe.plan_instrumentation(faux_temp / "runs", None)


def test_une_position_inconnue_est_refusee(tmp_path, monkeypatch):
    racine = _racine_stable(tmp_path, monkeypatch)
    with pytest.raises(ValueError):
        probe.plan_instrumentation(racine, None, position="milieu")


# --- 4. L'avertissement « aucun checkpoint serialise » ---------------------------

def test_avertissement_sans_checkpoint_signale_une_serie_impossible():
    """Sans `save_steps` (ou au-dela du nombre de pas), aucune serie par
    checkpoint ne sortira : le runner doit le dire."""
    avertissement = instrum.avertissement_sans_checkpoint({"save_steps": None}, 120)
    assert avertissement is not None
    assert "save_steps=None" in avertissement
    assert "aucun checkpoint serialise" in avertissement
    # un pas superieur au nombre de pas : meme verdict
    assert instrum.avertissement_sans_checkpoint({"save_steps": 500}, 120) is not None


def test_pas_d_avertissement_quand_les_checkpoints_sont_serialises():
    assert instrum.avertissement_sans_checkpoint({"save_steps": 4}, 120) is None
    assert instrum.avertissement_sans_checkpoint({"save_steps": 120}, 120) is None


# --- 5 et 6. Le branchement dans le runner (verification au niveau SOURCE) -------

def test_le_format_de_ligne_est_unique_et_nomme_le_runner():
    """Les deux runners du panel ecrivent des series qu'on compare : la ligne
    qui dit **ce qui a ete ecrit** doit nommer le runner, et un pas deja ecrit
    doit etre dit comme tel (sinon le log laisse croire a un nouvel echantillon).
    """
    resultat = {"npz": "a.npz", "manifeste": "a.manifeste.json",
                "deja_ecrit": False}
    instr = {"couche": "18", "position": "last"}
    ligne = instrum.message_echantillon(resultat, prefix="ict25a", bras="Np",
                                        graine=7, etape=4, instr=instr)
    assert ligne.startswith("[ict25a:Np] seed 7 : activations echantillonnees")
    assert "a.npz" in ligne and "a.manifeste.json" in ligne
    assert "couche=18" in ligne and "position=last" in ligne
    deja = dict(resultat, deja_ecrit=True)
    ligne_deja = instrum.message_echantillon(deja, prefix="ict25_arms",
                                              bras="N-signal", graine=0,
                                              etape=120, instr=instr)
    assert ligne_deja.startswith("[ict25_arms:N-signal] seed 0 : pas 120 deja ecrit")
    assert "non reecrit" in ligne_deja


def test_le_runner_branche_le_plan_et_ajoute_la_callback():
    """Le runner importe torch/trl/peft : il ne peut pas etre importe dans un
    test CPU. Le controle porte donc sur le texte du runner (meme convention
    que `test_le_runner_branche_le_plan_du_contrat`)."""
    source = (SCRIPTS / "ict25_arms.py").read_text(encoding="utf-8")
    assert "from ict25a_probe_battery import plan_instrumentation" in source
    assert "from ict25_instrumentation import" in source
    assert "plan_instrumentation(" in source
    assert "instr=instr" in source
    assert "plan_sauvegardes(" in source
    assert "save_strategy=sorties[\"save_strategy\"]" in source
    assert "trainer.add_callback(instrumentation)" in source
    assert "avertissement_sans_checkpoint(instr, steps)" in source


def test_le_runner_echantillonne_a_chaque_sauvegarde():
    """La callback s'ecrit sur `on_save` : c'est le point de rendez-vous des
    checkpoints du trainer."""
    source = (SCRIPTS / "ict25_instrumentation.py").read_text(encoding="utf-8")
    assert "class _InstrumentationParCheckpoint(TrainerCallback)" in source
    assert "def on_save(self, args, state, control, **kwargs):" in source
    assert "echantillonner_etape(" in source


def test_le_echantillonnage_se_fait_en_mode_evaluation():
    """Le dropout du chemin LoRA (`lora_dropout=0.05`) est actif en mode
    entrainement : un artefact mesure en mode entrainement porterait ce
    bruit, et deux checkpoints ne seraient pas comparables."""
    source = (SCRIPTS / "ict25_instrumentation.py").read_text(encoding="utf-8")
    assert "model.eval()" in source
    assert "model.train()" in source
    assert "torch.no_grad()" in source


def test_l_artefact_porte_le_plan_d_instrumentation():
    """L'artefact dit ce qui a ete mesure : sans lui, un run instrumente se
    lirait comme un run sans mesure."""
    source = (SCRIPTS / "ict25_arms.py").read_text(encoding="utf-8")
    assert '"instrumentation"' in source
    assert "graines_reprises_sans_serie" in source
