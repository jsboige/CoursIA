"""PT-23 : parametres partages du plan factoriel (volet B de #28972).

Deux axes, meme banc type (`LocalLLaMA/typed-decisions`, decisions typees), memes
instruments (`pt18_*.py`, non reecrits) :

  1. taille d'encodeur : `ml-base` (mmBERT-base) vs `mb-large` (ModernBERT-large) ;
  2. volume de donnees : sous-ensembles croissants du jeu d'entrainement.

Le controle zero-shot n'est pas un troisieme axe : chaque execution mesure deja
l'etat `before_T1` du modele de base, sur le meme jeu d'evaluation.
"""
from pt_runs_dirs import pt23_runs_dir

# Surcharge : variable d'environnement PT23_RUNS_DIR (voir pt_runs_dirs.py).
RUNS_ROOT = pt23_runs_dir()

MODELS = {
    # cle       (depot, revision epinglee)
    "ml-base": ("convaiinnovations/laya-multilingual", "e4e9ddf21a7b1903b7acffd8814ad4307bf63a67"),
    # Revision relevee firsthand sur l'organe installe :
    # `laya.revisions.PINNED_REVISIONS` de laya 0.4.6 (voir la sonde d'environnement).
    "mb-large": ("convaiinnovations/laya", "55cf4c4ebb4ebe31b2550e8bdf3bd21b99753851"),
}

# Bras de perte fige a la recette publiee (bras gagnant de PT-18) : le plan
# factoriel fait varier l'encodeur et le volume, pas la composition de la perte.
ARM = "rl_ce"
SEEDS = [0, 1, 7, 42]

# Volumes de donnees (items d'entrainement apres retrait de la tranche de
# calibration). 5600 est le jeu complet : les executions PT-18 tiennent ce point
# d'ancrage et ne sont pas rejouees.
DATA_POINTS = [1400, 2800, 5600]
