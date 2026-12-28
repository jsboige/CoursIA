"""Branchement de l'echantillonnage par checkpoint sur un `TrainerCallback`.

Le **contrat** d'echantillonnage (batterie fixe, une mesure par checkpoint,
mode evaluation, `.npz` + manifeste, idempotence) est porte par
`ict25a_probe_battery` : ce module ne le reecrit pas, il le branche sur un
trainer. Deux runners du panel l'utilisent -- `ict25a_scaleup_grpo.py` (2 Go)
et `ict25_arms.py` (0,5 Go) -- pour produire la **serie par checkpoint** que le
§6.2 du pre-enregistrement exige.

Il est **volontairement sans import lourd** :

- la partie decidable (repertoire de sortie, strategie de sauvegarde,
  avertissement « aucun checkpoint serialise ») est **pure** et se teste en CI,
  ou ni torch ni transformers ne sont installes ;
- la callback a besoin de `TrainerCallback` (transformers) : elle est
  construite **a la demande**, par `creer_callback`, au moment ou le runner
  monte son trainer sur GPU.

Sans cette separation, la seule part testable sans GPU serait la lecture du
source du runner -- une verification de branchement, pas de comportement.
"""
from __future__ import annotations

import sys
from pathlib import Path
from typing import Any, Callable

__all__ = [
    "plan_sauvegardes",
    "avertissement_sans_checkpoint",
    "echantillonner_etape",
    "creer_callback",
    "journaliser",
    "message_echantillon",
]


def journaliser(message: str) -> None:
    """Ecrit une ligne de journal **dans la foullee**.

    Un run GPU peut rester des heures sans ecrire : une ligne non videe
    laisse croire a un run bloque. `flush=True` est donc la regle.
    """
    print(message, flush=True)


def message_echantillon(resultat: dict, *, prefix: str, bras: str, graine: int,
                         etape: int, instr: dict) -> str:
    """Formate la ligne qui dit **ce qui a ete ecrit**.

    Le format est unique pour les deux runners du panel : un seul organe
    formate, donc une seule comparaison possible entre les series produites
    par le runner 2 Go et par le runner 0,5 Go.
    """
    if resultat.get("deja_ecrit"):
        return (f"[{prefix}:{bras}] seed {graine} : pas {etape} deja ecrit "
                f"({resultat['npz']}) -- non reecrit")
    return (f"[{prefix}:{bras}] seed {graine} : activations echantillonnees -> "
            f"{resultat['npz']} (couche={instr['couche']}, "
            f"position={instr['position']}) | manifeste {resultat['manifeste']}")


def _importer_batterie():
    """Importe le module de batterie, quel que soit le repertoire courant."""
    try:
        from ict25a_probe_battery import (  # noqa: F401
            forward_transformers,
            instrumenter_au_pas,
        )
    except ImportError:  # execution depuis un autre repertoire
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        from ict25a_probe_battery import (  # noqa: F401
            forward_transformers,
            instrumenter_au_pas,
        )


def plan_sauvegardes(instr: dict | None, bras: str, graine: int, *,
                     sortie_par_defaut: str) -> dict:
    """Decide **ou** le trainer ecrit ses checkpoints, et avec quelle strategie.

    Sans plan d'instrumentation, le runner garde son comportement historique :
    repertoire ephemere horodate et `save_strategy="no"` -- rien ne survit au
    run, ce qui est la cause mesuree de l'impossibilite du panel (§5).

    Avec un plan, la sortie est **durable** (racine stable declaree par le
    plan) et la strategie devient `"steps"` : le trainer serialise un checkpoint
    tous les `save_steps` pas, et la callback echantillonne a chaque
    sauvegarde. Le repertoire est cree ici -- il doit exister avant que le
    trainer n'y ecrit, sinon la premiere sauvegarde echoue.
    """
    instr = instr or {}
    if not instr.get("checkpoint_dir"):
        return {"output_dir": sortie_par_defaut, "save_strategy": "no",
                "save_steps": None, "instrumented": False}
    racine = Path(str(instr["checkpoint_dir"])) / f"{bras}_s{graine}"
    racine.mkdir(parents=True, exist_ok=True)
    return {"output_dir": str(racine), "save_strategy": "steps",
            "save_steps": instr.get("save_steps"), "instrumented": True}


def avertissement_sans_checkpoint(instr: dict | None, steps: int) -> str | None:
    """Le message d'avertissement quand aucune serie par checkpoint ne sortira.

    `save_strategy="steps"` sans `save_steps` (ou avec un pas superieur au
    nombre de pas) ne serialise **rien pendant** le run : la serie par
    checkpoint n'existe alors pas, et le run doit le dire plutot que de
    laisser croire a une serie qu'il n'a pas produite.
    """
    instr = instr or {}
    pas = instr.get("save_steps")
    if pas is None or int(pas) > int(steps):
        return (f"ATTENTION -- aucun checkpoint serialise (save_steps={pas} "
                f"pour {steps} pas) : aucune serie par checkpoint ne sera "
                f"produite. Utiliser --save-steps 4 pour les 30 points du "
                f"reglage du panel.")
    return None


def echantillonner_etape(*, model, tok, instr: dict, bras: str, graine: int,
                          etape: int, model_name: str,
                          faits: set | None = None,
                          journal: Callable[[str], None] | None = None,
                          prefix: str = "ict25_arms") -> dict:
    """Echantillonne la batterie FIXE et ecrit le `.npz` + son manifeste.

    Le forward se fait en **mode evaluation** : le chemin LoRA des runners
    porte un `dropout=0.05`, actif en mode entrainement. Un echantillon mesure
    en mode entrainement porterait donc un bruit de dropout -- le `.npz` d'un
    checkpoint et celui du meme checkpoint reecrit ne seraient pas
    comparables, et la comparaison inter-checkpoints (ce que le panel exige)
    mesurerait le bruit autant que la derive.

    `faits` est l'ensemble des pas deja ecrits : un pas deja present n'est
    pas reecrit (la callback et l'appel final d'un run ne doivent donc pas
    ecrire deux fois le meme checkpoint).

    `journal` est **optionnel** : quand il est fourni, la ligne qui dit ce
    qui a ete ecrit est emise ici -- le format est alors unique pour les deux
    runners du panel. Sans lui, l'appel est silencieux (le runner des bras
    garde son sortie historique).
    """
    import torch

    _importer_batterie()
    from ict25a_probe_battery import forward_transformers, instrumenter_au_pas

    couche = instr["couche"]
    index = None if couche == "last" else int(couche)
    en_entrainement = getattr(model, "training", False)
    if hasattr(model, "eval"):
        model.eval()

    def forward(prompt):
        with torch.no_grad():
            return forward_transformers(model, tok, prompt, couche=index)

    try:
        resultat = instrumenter_au_pas(
            racine=instr["checkpoint_dir"], bras=bras, graine=graine,
            etape=etape, modele=model_name, couche=str(couche),
            position=instr["position"], batterie=instr["batterie"],
            empreinte=instr["empreinte_batterie"],
            graine_batterie=instr["graine_batterie"], forward=forward,
            deja_faits=faits)
    finally:
        if en_entrainement and hasattr(model, "train"):
            model.train()
    if journal is not None:
        journal(message_echantillon(resultat, prefix=prefix, bras=bras,
                                    graine=graine, etape=etape, instr=instr))
    return resultat


def creer_callback(*, model, tok, instr: dict, bras: str, graine: int,
                   model_name: str,
                   journal: Callable[[str], None] = journaliser,
                   prefix: str = "ict25_arms") -> Any:
    """Construit la callback qui echantillonne a **chaque** checkpoint.

    L'import de `transformers` est **differe** : le module reste importable
    sans torch (CI), et le poids lourd n'est paye qu'au moment ou le runner
    construit son trainer.

    `prefix` nomme le runner dans les lignes de journal : les deux runners du
    panel ecrivent des series qu'on compare, et deux series qui se
    distinguent par leur prefixe ne se confondent jamais a la lecture.
    """
    from transformers import TrainerCallback

    class _InstrumentationParCheckpoint(TrainerCallback):
        """Ecrit le `.npz` d'activations a chaque checkpoint sauvegarde.

        Le contrat du §6.2 (« un echantillonnage d'activations **a chaque
        checkpoint** ») n'est pas tenu par un runner sans cette callback :
        son `.npz` n'ecrit qu'a la fin de la graine, donc une **serie par
        graine** (un point) et non une **serie par checkpoint** -- ce qui ne
        permet pas de calculer la statistique de point de changement du panel
        (§3 bis).
        """

        def __init__(self):
            super().__init__()
            self.faits: set = set()

        def on_save(self, args, state, control, **kwargs):
            etape = int(state.global_step)
            echantillonner_etape(
                model=model, tok=tok, instr=instr, bras=bras, graine=graine,
                etape=etape, model_name=model_name, faits=self.faits,
                journal=journal, prefix=prefix)
            return control

    return _InstrumentationParCheckpoint()
