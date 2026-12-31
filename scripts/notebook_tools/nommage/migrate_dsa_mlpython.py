#!/usr/bin/env python3
"""#17417 Phase 2 -- migration DataScienceWithAgents -> ML/ML.Python.

Applique la table de correspondance validee (c.5786704244 sur l'issue #17417,
amendement WS retenu par ai-01, DM ai01-dispatch-17417-table-20260923) :

  T5  MyIA.AI.Notebooks/ML/DataScienceWithAgents/  -> MyIA.AI.Notebooks/ML/ML.Python/
  T2  sous-repertoires (04b -> 05, Track1 -> 06-Agents-de-Donnees, Track2 -> 07-Orchestration-d-Agents,
      aplanissement de 01-Python-For-Data-Science/notebooks/)
  T3  notebooks N.M<acc>-Titre -> <Prefixe>-<NN><acc>-<Titre>-<Noyau> (94 mappages ci-dessous)

SEQUENCEMENT PAR FICHIER (decision ai-01 2026-10-23 sur #17417, T2-b) : une PR
ouverte ne retient que les fichiers du plan qu'elle touche (git mv et sweep
confondus) -- un fichier tenu attend sa PR, les autres partent. Le gel sur le
hub entier a ete retire : il ne se levait jamais, la flotte n'etant pas freinee.
Ce script se livre en mode dry-run par defaut : il construit le plan complet,
execute toutes les verifications fail-closed, et n'ecrit rien.

    python scripts/notebook_tools/nommage/migrate_dsa_mlpython.py                # dry-run complet
    python scripts/notebook_tools/nommage/migrate_dsa_mlpython.py --report-gating  # + fichiers retenus, par PR (gh)
    python scripts/notebook_tools/nommage/migrate_dsa_mlpython.py --apply        # execute (saute les fichiers tenus)

Modes inspires de la convention check_* du depot : sortie lisible par defaut,
--json pour la machine. Le dry-run sort 0 si toutes les verifications passent,
1 sinon -- il peut donc servir de garde d'execution avant --apply.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
HUB_OLD = "MyIA.AI.Notebooks/ML/DataScienceWithAgents"
HUB_NEW = "MyIA.AI.Notebooks/ML/ML.Python"

# T2 -- sous-repertoires (ancien -> nouveau), appliques au chemin relatif au hub.
# T2-01 (PR #20274, mergee le 2026-10-17) a deja renomme le dossier 01 sur main :
# la cle de la table suit le nom reel du hub, sinon la branche 01 sort de la table
# en silence (mesure c.2294 : plus aucune entree de la table ne s'appliquait a 01).
# T2-02 (arbitrage Q10, c.6740035569 sur #25327) : les destinations sont des
# noms pedagogiques francais -- un nom de repertoire nomme ce que le repertoire
# ENSEIGNE, jamais l'outil qui y est utilise (LangChain, Google ADK). Les
# exemples 06/07 viennent de l'arbitrage ; 01/03/05 suivent la meme regle ;
# 02-ML-Cours et 04-Vision restent tels quels (deja lisibles en francais).
# T2-06/07 : renommes sur main le 2026-11-13 en avance de phase (Q171 tranche
# ML, acceptance 3 de #25327) -- les cles suivent le nom reel du hub, entrees
# identites au meme titre que 02-ML-Cours (cf. T2-01 ci-dessus).
DIR_MAP = {
    "01-Python-For-Data-Science": "01-Python-pour-la-Data-Science",
    "02-ML-Cours": "02-ML-Cours",
    "03-Deep-Learning": "03-Apprentissage-Profond",
    "04-Vision": "04-Vision",
    "05-Wavelet-Scattering": "05-Scattering-par-Ondelettes",
    "06-Agents-de-Donnees": "06-Agents-de-Donnees",
    "07-Orchestration-d-Agents": "07-Orchestration-d-Agents",
}

# Niveau a aplatir : ces prefixes voient leur segment "notebooks/" retire.
FLATTEN_PREFIX = "01-Python-For-Data-Science/notebooks/"

# T3 -- notebooks mappes (chemin relatif au hub -> chemin relatif a ML.Python).
# Suffixe noyau d'apres kernelspec LU dans chaque notebook (mesure c.5786704244).
NOTEBOOK_MAP: dict[str, str] = {
    "01-Python-For-Data-Science/notebooks/PyDS-01-Python_pour_la_Data_Science-Python.ipynb":
        "01-Python-pour-la-Data-Science/PyDS-01-Python-pour-la-Data-Science-Python.ipynb",
    "01-Python-For-Data-Science/notebooks/PyDS-02-Manipulation_de_Donnees_avec_NumPy-Python.ipynb":
        "01-Python-pour-la-Data-Science/PyDS-02-Manipulation-de-Donnees-avec-NumPy-Python.ipynb",
    "01-Python-For-Data-Science/notebooks/PyDS-03-Analyse_de_Donnees_avec_Pandas-Python.ipynb":
        "01-Python-pour-la-Data-Science/PyDS-03-Analyse-de-Donnees-avec-Pandas-Python.ipynb",
    "01-Python-For-Data-Science/notebooks/PyDS-04-Visualisation_Matplotlib_Seaborn-Python.ipynb":
        "01-Python-pour-la-Data-Science/PyDS-04-Visualisation-Matplotlib-Seaborn-Python.ipynb",
    "01-Python-For-Data-Science/notebooks/PyDS-05-Exploration_Nettoyage_Donnees_Reelles-Python.ipynb":
        "01-Python-pour-la-Data-Science/PyDS-05-Exploration-Nettoyage-Donnees-Reelles-Python.ipynb",
    "01-Python-For-Data-Science/notebooks/PyDS-06-Statistiques_Descriptives-Python.ipynb":
        "01-Python-pour-la-Data-Science/PyDS-06-Statistiques-Descriptives-Python.ipynb",
    "02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb": "02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb",
    "02-ML-Cours/MLC-10-Optimisation-Hyperparametres-Python.ipynb": "02-ML-Cours/MLC-10-Optimisation-Hyperparametres-Python.ipynb",
    "02-ML-Cours/MLC-11-Regularisation-Sparse-LASSO-Python.ipynb": "02-ML-Cours/MLC-11-Regularisation-Sparse-LASSO-Python.ipynb",
    "02-ML-Cours/MLC-11b-Proximal-Operators-From-Scratch-Python.ipynb": "02-ML-Cours/MLC-11b-Proximal-Operators-From-Scratch-Python.ipynb",
    "02-ML-Cours/MLC-11c-Lasso-SOTA-Comparison-Python.ipynb": "02-ML-Cours/MLC-11c-Lasso-SOTA-Comparison-Python.ipynb",
    "02-ML-Cours/MLC-11d-Optimisation-ADMM-From-Scratch-Python.ipynb": "02-ML-Cours/MLC-11d-Optimisation-ADMM-From-Scratch-Python.ipynb",
    "02-ML-Cours/MLC-12-Donnees-Desequilibrees-Python.ipynb": "02-ML-Cours/MLC-12-Donnees-Desequilibrees-Python.ipynb",
    "02-ML-Cours/MLC-13-Analyse-Erreurs-Python.ipynb": "02-ML-Cours/MLC-13-Analyse-Erreurs-Python.ipynb",
    "02-ML-Cours/MLC-14-Explicabilite-SHAP-LIME-Contrefactuels-Python.ipynb": "02-ML-Cours/MLC-14-Explicabilite-SHAP-LIME-Contrefactuels-Python.ipynb",
    "02-ML-Cours/MLC-14b-XAI-Shap-Attribution-Causal-Bridge-Python.ipynb": "02-ML-Cours/MLC-14b-XAI-Shap-Attribution-Causal-Bridge-Python.ipynb",
    "02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb": "02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb",
    "02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb": "02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb",
    "02-ML-Cours/MLC-03b-Naive-Bayes-Generatif-Python.ipynb": "02-ML-Cours/MLC-03b-Naive-Bayes-Generatif-Python.ipynb",
    "02-ML-Cours/MLC-03c-Regression-Grande-Dimension-Python.ipynb": "02-ML-Cours/MLC-03c-Regression-Grande-Dimension-Python.ipynb",
    "02-ML-Cours/MLC-03d-Modele-Gaussien-LDA-QDA-Python.ipynb": "02-ML-Cours/MLC-03d-Modele-Gaussien-LDA-QDA-Python.ipynb",
    "02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb": "02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb",
    "02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb": "02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb",
    "02-ML-Cours/MLC-05b-Calibration-Probabilites-Python.ipynb": "02-ML-Cours/MLC-05b-Calibration-Probabilites-Python.ipynb",
    "02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb": "02-ML-Cours/MLC-05c-Equite-Sous-Groupes-Python.ipynb",
    "02-ML-Cours/MLC-06-Clustering-KMeans-PCA-Python.ipynb": "02-ML-Cours/MLC-06-Clustering-KMeans-PCA-Python.ipynb",
    "02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb": "02-ML-Cours/MLC-07-Modeles-Non-Parametriques-Python.ipynb",
    "02-ML-Cours/MLC-07b-SMO-From-Scratch-Python.ipynb": "02-ML-Cours/MLC-07b-SMO-From-Scratch-Python.ipynb",
    "02-ML-Cours/MLC-07c-SVM-SOTA-Comparison-Python.ipynb": "02-ML-Cours/MLC-07c-SVM-SOTA-Comparison-Python.ipynb",
    "02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb": "02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb",
    "02-ML-Cours/MLC-08b-Theorie-PAC-Lean.ipynb": "02-ML-Cours/MLC-08b-Theorie-PAC-Lean.ipynb",
    "02-ML-Cours/MLC-08c-Borne-Temoin-Concentration-Python.ipynb": "02-ML-Cours/MLC-08c-Borne-Temoin-Concentration-Python.ipynb",
    "02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb": "02-ML-Cours/MLC-08d-Novikoff-Convergence-Lean.ipynb",
    "02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb": "02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb",
    "02-ML-Cours/MLC-09b-GenEFT-Theorie-Effective-Python.ipynb": "02-ML-Cours/MLC-09b-GenEFT-Theorie-Effective-Python.ipynb",
    "02-ML-Cours/MLC-09d-Features-Circulaires-Helice-Nombres-Python.ipynb": "02-ML-Cours/MLC-09d-Features-Circulaires-Helice-Nombres-Python.ipynb",
    # T2-a -- les 8 carnets de 02-ML-Cours que le dry-run refusait (fail-closed mesure c.2294).
    "02-ML-Cours/MLC-09e-MIPS-Extraction-Programme-Python.ipynb": "02-ML-Cours/MLC-09e-MIPS-Extraction-Programme-Python.ipynb",
    "02-ML-Cours/MLC-04b-AdaBoost-From-Scratch-Python.ipynb": "02-ML-Cours/MLC-04b-AdaBoost-From-Scratch-Python.ipynb",
    "02-ML-Cours/MLC-05d-Derive-Distribution-Deploiement-Python.ipynb": "02-ML-Cours/MLC-05d-Derive-Distribution-Deploiement-Python.ipynb",
    "02-ML-Cours/MLC-09c-Grokking-Diagrammes-Phases-Python.ipynb": "02-ML-Cours/MLC-09c-Grokking-Diagrammes-Phases-Python.ipynb",
    "02-ML-Cours/MLC-09f-Grokking-Theorie-Effective-Lean.ipynb": "02-ML-Cours/MLC-09f-Grokking-Theorie-Effective-Lean.ipynb",
    "02-ML-Cours/MLC-09g-Geometrie-de-la-Verite-Python.ipynb": "02-ML-Cours/MLC-09g-Geometrie-de-la-Verite-Python.ipynb",
    "02-ML-Cours/MLC-11e-CVXPY-Optimisation-Python.ipynb": "02-ML-Cours/MLC-11e-CVXPY-Optimisation-Python.ipynb",
    "02-ML-Cours/MLC-11f-Comparaison-Optimisation-Convexe-Python.ipynb": "02-ML-Cours/MLC-11f-Comparaison-Optimisation-Convexe-Python.ipynb",
    "02-ML-Cours/MLC-15-Donnee-Comme-Responsabilite-Python.ipynb": "02-ML-Cours/MLC-15-Donnee-Comme-Responsabilite-Python.ipynb",

    "03-Deep-Learning/DL-00-Theorie-Information-Python.ipynb": "03-Apprentissage-Profond/DL-00-Theorie-Information-Python.ipynb",
    "03-Deep-Learning/DL-00b-Tenseurs-Strides-Vues-Python.ipynb": "03-Apprentissage-Profond/DL-00b-Tenseurs-Strides-Vues-Python.ipynb",
    "03-Deep-Learning/DL-01-Retropropagation-Python.ipynb": "03-Apprentissage-Profond/DL-01-Retropropagation-Python.ipynb",
    "03-Deep-Learning/DL-10-Modeles-Generatifs-Diffusion-SOTA-Python.ipynb": "03-Apprentissage-Profond/DL-10-Modeles-Generatifs-Diffusion-SOTA-Python.ipynb",
    "03-Deep-Learning/DL-02-Optimisateurs-Python.ipynb": "03-Apprentissage-Profond/DL-02-Optimisateurs-Python.ipynb",
    "03-Deep-Learning/DL-03-Regularisation-Python.ipynb": "03-Apprentissage-Profond/DL-03-Regularisation-Python.ipynb",
    "03-Deep-Learning/DL-04-Attention-Transformer-From-Scratch-Python.ipynb": "03-Apprentissage-Profond/DL-04-Attention-Transformer-From-Scratch-Python.ipynb",
    "03-Deep-Learning/DL-04c-MoE-from-scratch-Python.ipynb": "03-Apprentissage-Profond/DL-04c-MoE-from-scratch-Python.ipynb",
    "03-Deep-Learning/DL-05-Phenomenes-de-Generalisation-Python.ipynb": "03-Apprentissage-Profond/DL-05-Phenomenes-de-Generalisation-Python.ipynb",
    "03-Deep-Learning/DL-06-Modeles-Generatifs-Python.ipynb": "03-Apprentissage-Profond/DL-06-Modeles-Generatifs-Python.ipynb",
    "03-Deep-Learning/DL-06b-Modeles-Generatifs-PyTorch-Python.ipynb": "03-Apprentissage-Profond/DL-06b-Modeles-Generatifs-PyTorch-Python.ipynb",
    "03-Deep-Learning/DL-06c-Modeles-Generatifs-Diffusion-from-scratch-Python.ipynb": "03-Apprentissage-Profond/DL-06c-Modeles-Generatifs-Diffusion-from-scratch-Python.ipynb",
    "03-Deep-Learning/DL-06d-Modeles-Generatifs-Score-SDE-from-scratch-Python.ipynb": "03-Apprentissage-Profond/DL-06d-Modeles-Generatifs-Score-SDE-from-scratch-Python.ipynb",
    "03-Deep-Learning/DL-06e-Modeles-Generatifs-Conditionnels-from-scratch-Python.ipynb": "03-Apprentissage-Profond/DL-06e-Modeles-Generatifs-Conditionnels-from-scratch-Python.ipynb",
    "03-Deep-Learning/DL-07-Distillation-Maitre-Eleve-Python.ipynb": "03-Apprentissage-Profond/DL-07-Distillation-Maitre-Eleve-Python.ipynb",
    "03-Deep-Learning/DL-08-Representations-Contrastives-Python.ipynb": "03-Apprentissage-Profond/DL-08-Representations-Contrastives-Python.ipynb",
    "03-Deep-Learning/DL-09-Compression-Quantization-FP-Python.ipynb": "03-Apprentissage-Profond/DL-09-Compression-Quantization-FP-Python.ipynb",
    "03-Deep-Learning/DL-09b-Compression-Pruning-from-scratch-Python.ipynb": "03-Apprentissage-Profond/DL-09b-Compression-Pruning-from-scratch-Python.ipynb",
    "03-Deep-Learning/DL-09c-Pruning-From-Scratch-Python.ipynb": "03-Apprentissage-Profond/DL-09c-Pruning-From-Scratch-Python.ipynb",
    # 3.9e a ete fusionne (#22395 etape 3) : le carnet vivant est
    # `DL-09e-Compression-SOTA-Python.ipynb`, qui porte la Part A (quantization, l'ancien
    # 3.9e-Compression-Quantization-SOTA) et la Part B (pruning, l'ancien 3.9f).
    "03-Deep-Learning/DL-09e-Compression-SOTA-Python.ipynb": "03-Apprentissage-Profond/DL-09e-Compression-SOTA-Python.ipynb",
    # 3.9a, 3.9d et 3.9f sont partis dans `_archive/` (#22395 etapes 2-3) : leurs
    # cles de table sont retirees ici, et les carnets archives sortent du
    # fail-closed T3 (cf. build_plan -- convention `_archive/` : pieces de
    # provenance conservees telles quelles, sans renommage).
    # T2-a -- les 8 carnets de 03-Deep-Learning que le dry-run refusait (fail-closed mesure c.2294).
    "03-Deep-Learning/DL-04d-Fourier-Features-Biais-Spectral-Python.ipynb": "03-Apprentissage-Profond/DL-04d-Fourier-Features-Biais-Spectral-Python.ipynb",
    "03-Deep-Learning/DL-09g-Compression-Comparatif-A-vs-B-Python.ipynb": "03-Apprentissage-Profond/DL-09g-Compression-Comparatif-A-vs-B-Python.ipynb",
    "03-Deep-Learning/DL-11-Budget-Memoire-Entrainement-Python.ipynb": "03-Apprentissage-Profond/DL-11-Budget-Memoire-Entrainement-Python.ipynb",
    "03-Deep-Learning/DL-12-Les-Collectives-Python.ipynb": "03-Apprentissage-Profond/DL-12-Les-Collectives-Python.ipynb",
    "03-Deep-Learning/DL-13-Decouper-le-Modele-DDP-ZeRO-FSDP-Python.ipynb": "03-Apprentissage-Profond/DL-13-Decouper-le-Modele-DDP-ZeRO-FSDP-Python.ipynb",
    "03-Deep-Learning/DL-13b-Deux-Cartes-Reelles-DDP-FSDP-nccl-Python.ipynb": "03-Apprentissage-Profond/DL-13b-Deux-Cartes-Reelles-DDP-FSDP-nccl-Python.ipynb",
    "03-Deep-Learning/DL-14-Debug-Entrainement-N-Apprend-Pas-Python.ipynb": "03-Apprentissage-Profond/DL-14-Debug-Entrainement-N-Apprend-Pas-Python.ipynb",
    "04-Vision/CV-01-Conv-NumPy-Torch-Allclose-Python.ipynb": "04-Vision/Vision-01-Conv-NumPy-Torch-Allclose-Python.ipynb",
    "04-Vision/CV-02-ConvNet-Profonde-Residuelles-Python.ipynb": "04-Vision/Vision-02-ConvNet-Profonde-Residuelles-Python.ipynb",
    "04-Vision/CV-02b-Lean-GradientFlow-Vanishing-Lean.ipynb": "04-Vision/Vision-02b-Lean-GradientFlow-Vanishing-Lean.ipynb",
    "04-Vision/CV-03-TransferLearning-ResNet-Python.ipynb": "04-Vision/Vision-03-TransferLearning-ResNet-Python.ipynb",
    # T2-a -- les 10 carnets de 04-Vision que le dry-run refusait (fail-closed mesure
    # c.2294). Les blocs Detection 4.2c..4.2k ont ete renumerotes 4.4/4.5/4.6 par
    # #19468 (renum 04-Vision, preuve git log --diff-filter=R) : les sept entrees
    # 4.2c..4.2i de la table pointaient des fichiers disparus et sont retirees ici.
    "04-Vision/CV-04-Detection-Anchor-From-Scratch-Python.ipynb": "04-Vision/Vision-04-Detection-Anchor-From-Scratch-Python.ipynb",
    "04-Vision/CV-04b-Detection-AnchorFree-From-Scratch-Python.ipynb": "04-Vision/Vision-04b-Detection-AnchorFree-From-Scratch-Python.ipynb",
    "04-Vision/CV-04c-Detection-FocalLoss-From-Scratch-Python.ipynb": "04-Vision/Vision-04c-Detection-FocalLoss-From-Scratch-Python.ipynb",
    "04-Vision/CV-05-Detection-SOTA-Torchvision-Python.ipynb": "04-Vision/Vision-05-Detection-SOTA-Torchvision-Python.ipynb",
    "04-Vision/CV-05b-Detection-SOTA-Ultralytics-Python.ipynb": "04-Vision/Vision-05b-Detection-SOTA-Ultralytics-Python.ipynb",
    "04-Vision/CV-05c-YOLOv5-Bench-Ultralytics-Python.ipynb": "04-Vision/Vision-05c-YOLOv5-Bench-Ultralytics-Python.ipynb",
    "04-Vision/CV-05d-Detection-SOTA-LibreYOLO-Python.ipynb": "04-Vision/Vision-05d-Detection-SOTA-LibreYOLO-Python.ipynb",
    "04-Vision/CV-06-Detection-Ultralytics-Difficult-Scenes-Python.ipynb": "04-Vision/Vision-06-Detection-Ultralytics-Difficult-Scenes-Python.ipynb",
    "04-Vision/CV-06b-Detection-Adversarial-Camouflage-Python.ipynb": "04-Vision/Vision-06b-Detection-Adversarial-Camouflage-Python.ipynb",
    "04-Vision/CV-06c-Detection-Dazzle-Garment-StyleTransfer-Python.ipynb": "04-Vision/Vision-06c-Detection-Dazzle-Garment-StyleTransfer-Python.ipynb",
    "05-Wavelet-Scattering/WS-00a-Ondelettes-1D-from-scratch-Python.ipynb": "05-Scattering-par-Ondelettes/WS-00a-Ondelettes-1D-from-scratch-Python.ipynb",
    "05-Wavelet-Scattering/WS-00b-Ondelettes-2D-from-scratch-Python.ipynb": "05-Scattering-par-Ondelettes/WS-00b-Ondelettes-2D-from-scratch-Python.ipynb",
    "05-Wavelet-Scattering/WS-00c-Scattering-from-scratch-Python.ipynb": "05-Scattering-par-Ondelettes/WS-00c-Scattering-from-scratch-Python.ipynb",
    "05-Wavelet-Scattering/WS-01-Denoising-SOTA-Python.ipynb": "05-Scattering-par-Ondelettes/WS-01-Denoising-SOTA-Python.ipynb",
    "05-Wavelet-Scattering/WS-02-Scattering-SOTA-Python.ipynb": "05-Scattering-par-Ondelettes/WS-02-Scattering-SOTA-Python.ipynb",
    "05-Wavelet-Scattering/WS-03-Synthese-Scattering-vs-ResNet-Python.ipynb": "05-Scattering-par-Ondelettes/WS-03-Synthese-Scattering-vs-ResNet-Python.ipynb",
}

# Histogramme des noyaux du hub, etendu par T2-a a deux noyaux mesures sur main
# (c.2294) : "coursia-drift" (2.5d -- `kernelspec.language` = "python",
# `language_info.name` = "python" 3.11.16) et "py310-gpu" (4.6c --
# `kernelspec.language` vaut LITTERALEMENT "py310-gpu", c'est `language_info.name`
# qui vaut "python" 3.13.15 : le suffixe se lit la, pas dans `kernelspec.language`).
# Tous deux sont des noyaux Python : suffixe "-Python", mesure et non suppose.
KERNEL_SUFFIX = {
    "python3": "-Python",
    "coursia-ml-training": "-Python",
    "python3-coursia2": "-Python",
    "coursia-drift": "-Python",
    "py310-gpu": "-Python",
    "lean4-wsl": "-Lean",
}

# Suffixes texte balayes pour la reecriture des referents (binaire exclu).
TEXT_SUFFIXES = {".md", ".ipynb", ".yml", ".yaml", ".json", ".csv", ".py", ".txt", ".html", ".qml", ".toml", ".cfg", ".rst"}


def git(*args: str) -> str:
    r = subprocess.run(["git", "-c", "core.quotePath=false", "-C", str(REPO_ROOT), *args], capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} -> {r.returncode}: {r.stderr.strip()}")
    return r.stdout


def read_kernelspec(repo_path: str) -> str | None:
    p = REPO_ROOT / repo_path
    try:
        nb = json.loads(p.read_text(encoding="utf-8"))
    except Exception:
        return None
    ks = nb.get("metadata", {}).get("kernelspec", {})
    return ks.get("name")


def resolve_only(only: str) -> str:
    """Sous-repertoire vise -> nom REEL du hub (cle de DIR_MAP).

    Accepte le nom courant (cle de DIR_MAP) comme le nom cible (valeur) :
    `05-Wavelet-Scattering` (nom reel du hub) et `05-Scattering-par-Ondelettes`
    (cible francaise, arbitrage Q10) designent la meme tranche. Un nom inconnu est refuse (fail-closed) : un `--only` typo
    deployerait zero fichier et se lirait comme une tranche sans objet.
    """
    if only in DIR_MAP:
        return only
    inverse = {v: k for k, v in DIR_MAP.items()}
    if only in inverse:
        return inverse[only]
    raise SystemExit(
        f"--only : sous-repertoire inconnu : {only!r}. "
        f"Choix possibles : {', '.join(sorted(DIR_MAP))} "
        f"(ou leur nom cible : {', '.join(sorted(DIR_MAP.values()))})")


def est_archive(rel: str) -> bool:
    """Le chemin est-il sous un dossier `_archive/` du hub ?

    Convention `_archive/` (docs/reference/_archive-convention.md) : le contenu
    archive est fige (byte-identique, liens internes non reecrits). Il suit donc
    le deplacement du hub sans renommage, et ne releve pas du fail-closed T3.
    """
    return "_archive" in rel.split("/")


def build_plan(only: str | None = None) -> tuple[list[tuple[str, str]], list[str]]:
    """Plan de deplacement : liste (ancien, nouveau) repo-relative + erreurs fail-closed.

    `only` restreint le plan a UN sous-repertoire du hub (arbitrage ai-01 du
    2026-10-23 : les deplacements se font par sous-repertoire, une PR par
    tranche). Sans `only`, le plan couvre tout le hub.
    """
    errors: list[str] = []
    tracked = [l for l in git("ls-files", HUB_OLD).splitlines() if l.strip()]
    if only is not None:
        prefix = f"{HUB_OLD}/{only}/"
        tracked = [l for l in tracked if l.startswith(prefix)]
        if not tracked:
            errors.append(f"aucun fichier suivi sous {prefix} -- tranche vide")
    plan: list[tuple[str, str]] = []
    for old in sorted(tracked):
        rel = old[len(HUB_OLD) + 1:]
        if rel in NOTEBOOK_MAP:
            new_rel = NOTEBOOK_MAP[rel]
        else:
            new_rel = rel
            if new_rel.startswith(FLATTEN_PREFIX):
                new_rel = new_rel[len(FLATTEN_PREFIX):]
            top = new_rel.split("/", 1)[0]
            if top in DIR_MAP:
                new_rel = new_rel.replace(f"{top}/", f"{DIR_MAP[top]}/", 1)
            else:
                # fichier a la racine du hub (README.md etc.) : suit la racine
                pass
            if (rel.endswith(".ipynb")
                    and not rel.startswith(("06-Agents-de-Donnees/", "07-Orchestration-d-Agents/"))
                    and not est_archive(rel)):
                # Les Labs des Tracks suivent T4 (option retenue : deplacement de
                # repertoire seulement, notebooks intacts -- table c.5786704244) :
                # ils ne relevent PAS du fail-closed T3.
                #
                # Les carnets d'un `_archive/` non plus : la convention `_archive/`
                # (docs/reference/_archive-convention.md) en fait des pieces de
                # provenance conservees TELLES QUELLES. Le README de
                # 03-Deep-Learning/_archive/ le verifie (« archive byte-identique a
                # sa version d'origine, aucun octet modifie ») et declare leurs
                # liens internes volontairement figes. Les renommer (suffixe noyau)
                # dementirait cette propriete, qui est la seule raison de les
                # garder. Mesure 2026-11-02 : trois carnets archives (3.9a, 3.9d,
                # 3.9f) bloquaient la tranche 03-Deep-Learning en fail-closed alors
                # qu'ils suivent le deplacement du dossier sans changer de nom.
                errors.append(f"notebook non couvert par la table (fail-closed): {rel}")
        plan.append((old, f"{HUB_NEW}/{new_rel}"))
    return plan, errors


def check_plan(plan: list[tuple[str, str]], only: str | None = None) -> list[str]:
    errors: list[str] = []
    targets = [t for _, t in plan]
    dupes = {t for t in targets if targets.count(t) > 1}
    for t in sorted(dupes):
        errors.append(f"collision de cible: {t}")
    # cible deja existante hors plan (le hub ML.Python n'existe pas encore en principe)
    existing = set(git("ls-files", HUB_NEW).splitlines())
    for t in targets:
        if t in existing:
            errors.append(f"cible deja trackee sur le depot: {t}")
    # cle de table sans fichier dans l'arbre : build_plan ignore silencieusement une
    # cle morte, donc une table qui derive reste verte. Mesure c.2294 : les sept
    # entrees 4.2c..4.2i ont survecu au renumerotage 4.2x -> 4.4/4.5/4.6 (PR #19468)
    # sans qu'aucune verification ne rougisse -- fail-closed ici.
    # Tolérance de sequence : une cle dont le FICHIER a deja ete deplace par une
    # tranche anterieure (cible presente sous HUB_NEW) n'est pas morte -- sans
    # quoi la premiere tranche rendue ferait echouer toutes les suivantes.
    # En mode `--only`, la verifie porte sur la tranche visee : une cle morte
    # d'un AUTRE sous-repertoire ne doit pas bloquer un deplacement sans rapport.
    tracked = {l[len(HUB_OLD) + 1:] for l in git("ls-files", HUB_OLD).splitlines() if l.strip()}
    tracked_new = set(git("ls-files", HUB_NEW).splitlines())
    for key in sorted(NOTEBOOK_MAP):
        if only is not None and not key.startswith(f"{only}/"):
            continue
        if key in tracked:
            continue
        if f"{HUB_NEW}/{NOTEBOOK_MAP[key]}" in tracked_new:
            continue  # deja deplace par une tranche anterieure
        errors.append(f"cle de table sans fichier dans le hub (cle morte): {key}")
    # Forme des VALEURS : le suffixe noyau ne se double pas. Le garde des cles
    # mortes ci-dessus controle les cles contre l'arbre, pas la forme des cibles --
    # il ne pouvait donc pas voir une source dont le titre porte deja le suffixe
    # (`...-Lean`, `...-Python`) et qui le recoit une seconde fois. Mesure
    # 2026-10-23 (revue NanoClaw sur #22195) : cinq cibles sortaient en
    # `...-Lean-Lean` / `...-Python-Python`, figees dans l'arbre ET dans les
    # renvois reecrits par build_replacements. On couvre la classe, sans
    # dependre de la vigilance au prochain carnet ajoute.
    kernel_suffixes = sorted(set(KERNEL_SUFFIX.values()))
    for t in sorted(set(targets)):
        stem = Path(t).stem
        for sfx in kernel_suffixes:
            if stem.endswith(sfx + sfx):
                errors.append(f"suffixe noyau double ({sfx}{sfx}): {t}")
    # kernelspec re-lu vs suffixe noyau de la table
    for old, new in plan:
        rel = old[len(HUB_OLD) + 1:]
        if rel not in NOTEBOOK_MAP:
            continue
        ks = read_kernelspec(old)
        if ks is None:
            errors.append(f"kernelspec illisible: {old}")
            continue
        expected = KERNEL_SUFFIX.get(ks)
        if expected is None:
            errors.append(f"kernelspec hors histogramme connu ({ks}): {old}")
        elif not new.endswith(expected + ".ipynb"):
            errors.append(f"suffixe noyau incoherent (kernelspec={ks}, attendu {expected}): {old} -> {new}")
    return errors


def build_replacements(plan: list[tuple[str, str]], only: str | None = None) -> list[tuple[str, str]]:
    """Regles de reecriture, de la plus longue a la plus courte (anti remplacement partiel).

    En mode `--only`, les regles sont RESTREINTES a la tranche visee : le hub
    lui-meme et les AUTRES sous-repertoires ne sont pas (encore) deplaces, donc
    une regle globale `DataScienceWithAgents/ -> ML.Python/` y reecrirait des
    referents vers un hub qui n'existe pas encore. C'est la raison d'etre du
    mode : une tranche ne reecrit que ce qu'elle deplace.
    """
    reps: list[tuple[str, str]] = []
    for old, new in plan:
        rel_old, rel_new = old[len(HUB_OLD) + 1:], new[len(HUB_NEW) + 1:]
        reps.append((f"{HUB_OLD}/{rel_old}", f"{HUB_NEW}/{rel_new}"))       # chemin complet
        reps.append((f"DataScienceWithAgents/{rel_old}", f"ML.Python/{rel_new}"))  # forme serie-relative
    # formes hub-relatives pour les notebooks mappes T3 uniquement (navlinks internes)
    for rel_old, rel_new in NOTEBOOK_MAP.items():
        if only is not None and not rel_old.startswith(f"{only}/"):
            continue
        reps.append((rel_old, rel_new))
    # prefixes de repertoire (references a un dossier, pas a un fichier)
    for old_dir, new_dir in sorted(DIR_MAP.items(), key=lambda kv: -len(kv[0])):
        if only is not None and old_dir != only:
            continue
        reps.append((f"{HUB_OLD}/{old_dir}", f"{HUB_NEW}/{new_dir}"))
        reps.append((f"DataScienceWithAgents/{old_dir}", f"ML.Python/{new_dir}"))
    if only is None:
        # residu : le hub lui-meme (deplace en T5, pas avant)
        reps.append((HUB_OLD, HUB_NEW))
        reps.append(("DataScienceWithAgents/", "ML.Python/"))
    # formes NOM NU : lien frere-a-frere dans un notebook
    # ("[WS-00a](WS-00a-Ondelettes-1D-from-scratch-Python.ipynb)"), script de repro et
    # prose qui nomment un carnet par son seul nom de fichier. Mesure du
    # 2026-10-30 sur la seule tranche 04b : 34 occurrences dans les 11 fichiers
    # touches, invisibles a toutes les regles ci-dessus -- celles-ci portent
    # toutes un prefixe de dossier, et le renommage T3 les transformait en
    # liens morts en silence.
    # La regle n'est ajoutee que si le nom de base est NON AMBIGU dans le plan :
    # deux carnets de meme nom de base vers deux cibles differentes rendraient
    # le remplacement aveugle (le nom nu ne dit pas lequel des deux on designe).
    cibles: dict[str, set[str]] = {}
    for old, new in plan:
        base_old, base_new = Path(old).name, Path(new).name
        if base_old != base_new:
            cibles.setdefault(base_old, set()).add(base_new)
    for base_old, cibles_new in cibles.items():
        if len(cibles_new) == 1:
            reps.append((base_old, next(iter(cibles_new))))
    # dedup + tri longueur decroissante
    seen, out = set(), []
    for a, b in reps:
        if a != b and a not in seen:
            seen.add(a)
            out.append((a, b))
    return sorted(out, key=lambda ab: -len(ab[0]))


def sweep_files() -> list[str]:
    """Fichiers texte balayes : TOUT le depot, hub inclus.

    Les notebooks du hub portent des navlinks internes RELATIFS (formes T3
    hub-relatives) qui doivent etre reecrits comme les referents externes --
    les exclure laisserait des liens morts apres migration.

    Exclusions :
      - scripts/results/ : artefacts de mesure FIGES a leur date (results-artifact-policy) ;
        le chemin d'une mesure passee est un fait de mesure, pas un lien vivant.
      - COURSE_CATALOG.generated.* : appartient a l'automation (catalog-pr-hygiene) ;
        il suivra le hub par REGENERATION a l'apply, pas par sweep manuel -- et sur
        une branche feature il reste byte-identique a main.
      - le fichier de l'organe lui-meme : il porte les TABLES (DIR_MAP,
        NOTEBOOK_MAP) qui decrivent le hub. Balayer ce fichier le reecrirait
        pendant l'operation qui le consulte -- les cles de table deviendraient
        leur propre cible, le plan de la tranche suivante neragedait plus sur
        le bon repertoire. Une table se met a jour DELIBEREMENT, dans la PR de
        la tranche, pas par un sweep automatique.
      - tout dossier `_archive/` : la convention `_archive/` tient ces pieces
        pour de la provenance conservee TELLE QUELLE (byte-identique, liens
        internes figes -- cf. le README de 03-Deep-Learning/_archive/ qui le
        verifie). Reecrire un renvoi dans un carnet archive dementirait la
        propriete qui justifie de le garder : mieux vaut un lien fige, assume
        et documente, qu'une piece qui n'est plus la preuve de ce qu'elle dit.
    """
    excluded_parts = {".lake", ".git", "_archive", "_archives", "node_modules", ".venv", "venv", "__pycache__", "_peters"}
    try:
        self_rel = Path(__file__).resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        self_rel = ""
    # Le temoin de l'organe porte les ANCIENS noms verbatim : il asserte que la
    # regle `ancien -> nouveau` existe, donc le balayer reecrirait ses fixtures
    # et casserait ses assertions (mesure 2026-10-30 : la tranche 04b le
    # comptait comme referent, et l'organe se bloquait lui-meme).
    fixtures = {self_rel, "scripts/notebook_tools/tests/test_migrate_dsa_gating.py"}
    out = []
    for line in git("ls-files").splitlines():
        p = Path(line)
        if p.suffix.lower() in TEXT_SUFFIXES and not (excluded_parts & set(p.parts)) \
                and not line.startswith("scripts/results/") \
                and not p.name.startswith("COURSE_CATALOG.generated.") \
                and line not in fixtures:
            out.append(line)
    return out


def run_sweep(reps: list[tuple[str, str]], paths: list[str] | None = None) -> tuple[dict[str, int], int]:
    """Mesure (et applique via --apply dans main) les reecritures sur les chemins donnes.

    Pre-filtre : une regex d'alternation (une passe) ecarte la grande majorite
    des fichiers qui ne referencent pas le hub ; la boucle fine sequentielle
    (ordre longueur decroissante) ne tourne que sur les fichiers concernes.
    Rend (fichier -> occurrences remplacees, total) SANS ecrire -- l'ecriture
    est faite par apply_sweep, sur le meme pre-filtre.
    """
    detector = re.compile("|".join(re.escape(a) for a, _ in reps))
    touched: dict[str, int] = {}
    total = 0
    for path in paths if paths is not None else sweep_files():
        p = REPO_ROOT / path
        try:
            raw = p.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        if not detector.search(raw):
            continue
        new = raw
        n = 0
        for a, b in reps:
            if a in new:
                n += new.count(a)
                new = new.replace(a, b)
        if n:
            touched[path] = n
            total += n
    return touched, total


def apply_sweep(reps: list[tuple[str, str]], paths: list[str]) -> int:
    """Applique les reecritures sur les chemins donnes ; rend le total ecrit."""
    detector = re.compile("|".join(re.escape(a) for a, _ in reps))
    total = 0
    for path in paths:
        p = REPO_ROOT / path
        try:
            raw = p.read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        if not detector.search(raw):
            continue
        new = raw
        for a, b in reps:
            if a in new:
                new = new.replace(a, b)
        if new != raw:
            p.write_text(new, encoding="utf-8", newline="")
            total += 1
    return total


# Nombre de PRs ouvertes lues en une passe. `gh pr list` ne pagine pas
# au-dela de cette borne : atteindre la limite est une MESURE PARTIELLE, pas
# une mesure complete (reserve Hermes sur #23114). La valeur est haute (le
# pool tourne autour de 330 PRs ouvertes) mais elle reste une borne, donc
# son atteinte se detecte et se refuse -- cf. report_gating.
GH_PR_LIST_LIMIT = 1000

# Plafond de la liste `files` de `gh pr list --json files` : GraphQL ramene
# 100 entrees par PR. Une PR qui en tient plus perd la fin de sa liste, et un
# fichier du plan qu'elle detient serait alors declare LIBRE sans que rien ne
# le dise -- la classe de defaut que ce mode corrige. On repasse donc par
# l'API REST paginee des que la liste GraphQL atteint ce plafond ; si cette
# mesure echoue, la porte refuse (None), comme pour tout echec de mesure.
GH_PR_FILES_GRAPHQL_CAP = 100


def pr_files_via_rest(pr_number: int) -> list[str] | None:
    """Chemins des fichiers d'une PR via l'API REST paginee.

    None = mesure impossible (gh absent, gh en echec, reponse illisible,
    pagination sans fin). Une liste tronquee serait pire qu'un echec : elle
    ferait passer un fichier tenu pour un fichier libre.
    """
    paths: list[str] = []
    for page in range(1, 31):
        try:
            r = subprocess.run(
                ["gh", "api",
                 f"repos/jsboige/CoursIA/pulls/{pr_number}/files?per_page=100&page={page}"],
                capture_output=True, text=True, encoding="utf-8", errors="replace",
                cwd=str(REPO_ROOT))
        except FileNotFoundError:
            return None
        if r.returncode != 0:
            return None
        try:
            batch = json.loads(r.stdout or "[]")
        except json.JSONDecodeError:
            return None
        if not isinstance(batch, list):
            return None
        if not batch:
            break
        paths.extend(f["path"] for f in batch if isinstance(f, dict) and f.get("path"))
        if len(batch) < 100:
            break
    return paths


def report_gating(concerned: set[str], pr_files: dict[str, set[str]] | None = None) -> dict[str, list[str]] | None:
    """Fichiers du plan retenus par des PRs ouvertes, PAR PR (best-effort via gh).

    Porte par fichier (decision ai-01 2026-10-23, #17417 T2-b) : une PR ouverte
    ne retient que l'INTERSECTION entre ses fichiers et les fichiers concernes
    par la migration (git mv du plan + sweep des referents) -- plus la seule
    presence d'un fichier dans le hub, qui ne se levait jamais.

    Rend {"#N": [chemins retenus tries]} ; {} = mesure faite, aucun fichier
    tenu. None = mesure impossible : gh absent, gh en echec, **liste
    tronquee** (GH_PR_LIST_LIMIT atteinte), ou PR dont la liste de fichiers
    atteint le plafond GraphQL et dont la re-mesure REST echoue. L'appelant
    refuse --apply sur None (fail-closed).

    La troncature est fail-closed pour la meme raison que l'echec gh : une
    PR hors fenetre est indiscernable d'une PR inexistante, donc un fichier
    qu'elle tient serait declare libre en silence. Une mesure partielle qui
    se tait est exactement la classe de defaut que ce mode corrige."""
    prs = fetch_open_pr_files() if pr_files is None else pr_files
    if prs is None:
        return None
    holding: dict[str, list[str]] = {}
    for key, files in prs.items():
        held = sorted(files & concerned)
        if held:
            holding[key] = held
    return holding


def fetch_open_pr_files() -> dict[str, set[str]] | None:
    """`{"#N": {chemins}}` de TOUTES les PRs ouvertes, en UN appel gh.

    Separe de `report_gating` pour que la mesure soit payee une seule fois :
    `--survey` intersecte le meme releve avec la fermeture de chaque
    sous-repertoire (une dizaine), sans refaire un appel gh par tranche.

    None = mesure impossible (gh absent, gh en echec, liste des PRs tronquee,
    ou liste de fichiers d'une PR au plafond GraphQL sans re-mesure REST)."""
    try:
        out = subprocess.run(
            ["gh", "pr", "list", "-R", "jsboige/CoursIA", "--state", "open",
             "--json", "number,files", "--limit", str(GH_PR_LIST_LIMIT)],
            capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=str(REPO_ROOT))
        if out.returncode != 0:
            print(f"[gating] gh a echoue ({out.stderr.strip()[:80]}) -- mesure impossible")
            return None
    except FileNotFoundError:
        print("[gating] gh absent -- mesure impossible")
        return None
    try:
        prs = json.loads(out.stdout or "[]")
    except json.JSONDecodeError:
        # Sortie gh tronquee/illisible : refuser, comme le chemin REST --
        # une liste partielle ferait passer un fichier tenu pour libre.
        print("[gating] sortie gh illisible (JSONDecodeError) -- mesure impossible")
        return None
    if len(prs) >= GH_PR_LIST_LIMIT:
        print(f"[gating] TRONCATURE : {len(prs)} PRs lues (limite {GH_PR_LIST_LIMIT} atteinte) "
              "-- les PRs plus anciennes ne sont pas mesurees, mesure impossible")
        return None
    out_files: dict[str, set[str]] = {}
    for pr in prs:
        files = {f["path"] for f in (pr.get("files") or [])
                 if isinstance(f, dict) and f.get("path")}
        if len(files) >= GH_PR_FILES_GRAPHQL_CAP:
            rest = pr_files_via_rest(pr["number"])
            if rest is None:
                print(f"[gating] PR #{pr['number']} : {GH_PR_FILES_GRAPHQL_CAP} fichiers ou plus, "
                      "mesure REST paginee impossible -- mesure incomplete")
                return None
            files = set(rest)
        out_files[f"#{pr['number']}"] = files
    return out_files


def survey() -> int:
    """Quelle tranche est mergeable AUJOURD'HUI ? Une ligne par sous-repertoire.

    Un deplacement est atomique avec sa fermeture (fichiers deplaces + referents
    reecrits) : la tranche n'est mergeable que si AUCUN fichier de cette
    fermeture n'est tenu par une PR ouverte. La fermeture d'un sous-repertoire
    n'est pas seulement ses carnets -- elle inclut les referents globaux que
    sont `_quarto.yml`, les baselines et la table de traduction, des qu'ils
    citent un de ses fichiers. D'ou cette mesure : elle dit a l'ordonnanceur
    quelle tranche peut partir, au lieu de le supposer.
    """
    pr_files = fetch_open_pr_files()
    if pr_files is None:
        return 1
    print(f"{'sous-repertoire':34s} {'mv':>3s} {'ref':>4s}  etat")
    print("-" * 78)
    libres = []
    for only in sorted(DIR_MAP):
        plan, _ = build_plan(only)
        if not plan:
            print(f"{only:34s} {0:3d} {0:4d}  tranche vide")
            continue
        touched, _n = run_sweep(build_replacements(plan, only))
        concerned = {old for old, _ in plan} | set(touched)
        gating = report_gating(concerned, pr_files)
        if gating is None:
            return 1
        n_held = len({f for files in gating.values() for f in files})
        if gating:
            n_plan = sum(1 for old, _ in plan if any(old in v for v in gating.values()))
            print(f"{only:34s} {len(plan):3d} {len(touched):4d}  "
                  f"TENUE {len(gating):2d} PRs / {n_held:2d} fichiers ({n_plan} du plan)")
        else:
            libres.append(only)
            print(f"{only:34s} {len(plan):3d} {len(touched):4d}  LIBRE -- mergeable aujourd'hui")
    print("-" * 78)
    print(f"{len(libres)} tranche(s) libre(s) : {', '.join(libres) if libres else 'aucune'}")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Migration DataScienceWithAgents -> ML/ML.Python (#17417, sequencement par fichier : un fichier tenu par une PR ouverte attend sa PR)")
    ap.add_argument("--apply", action="store_true", help="execute les git mv et reecritures (defaut: dry-run, aucune ecriture) ; refuse si la fermeture du deplacement -- fichiers deplaces ET referents -- est tenue par une PR ouverte")
    ap.add_argument("--report-gating", action="store_true", help="liste, par PR ouverte, les fichiers du plan qu'elle retient (via gh)")
    ap.add_argument("--survey", action="store_true", help="mesure, pour CHAQUE sous-repertoire, si sa fermeture est libre (tranche mergeable) -- un seul appel gh")
    ap.add_argument("--json", action="store_true", help="sortie machine")
    ap.add_argument("--only", metavar="SOUS_REPERTOIRE", default=None,
                    help="restreint le plan et le sweep a UN sous-repertoire du hub "
                         "(arbitrage ai-01 2026-10-23 : un deplacement par sous-repertoire, "
                         "une PR par tranche). Exemple : --only 04b-Wavelet-Scattering")
    args = ap.parse_args(argv)

    if args.survey:
        return survey()

    only = resolve_only(args.only) if args.only else None
    plan, errors = build_plan(only)
    errors += check_plan(plan, only)
    reps = build_replacements(plan, only)

    measure = args.report_gating or args.apply
    t3_renames = sum(1 for old, _ in plan if old[len(HUB_OLD) + 1:] in NOTEBOOK_MAP)

    if not args.json:
        portee = f"SOUS-REPERTOIRE {only}" if only else "HUB ENTIER"
        print(f"=== PLAN : {len(plan)} fichiers {HUB_OLD} -> {HUB_NEW} ({portee}) ===")
        print(f"--- git mv ({len(plan)}) dont notebooks renommes T3 ({t3_renames}) ---")
        for old, new in plan:
            marker = " [T3]" if old[len(HUB_OLD) + 1:] in NOTEBOOK_MAP else ""
            print(f"  {old} -> {new}{marker}")
        print(f"\n=== SWEEP referents ({len(reps)} regles de remplacement, ordre longueur decroissante) ===")
    touched, total = run_sweep(reps)
    gating = None
    if measure:
        # Fichiers que la migration toucherait : git mv du plan + referents sweep.
        # Une PR ouverte ne retient que cette intersection (porte par fichier).
        concerned = {old for old, _ in plan} | set(touched)
        gating = report_gating(concerned)
    if not args.json:
        print(f"--- {len(touched)} fichiers referents touches, {total} occurrences a reecrire ---")
        for path, n in sorted(touched.items(), key=lambda kv: -kv[1]):
            print(f"  {n:4d}  {path}")
    if not args.json:
        print(f"\n=== VERIFICATIONS ===")
        for e in errors:
            print(f"  ERREUR: {e}")
        if not errors:
            print("  toutes les verifications passent (collisions, cibles, kernelspecs, couverture notebooks)")
        if measure:
            if gating is None:
                print("\n=== FICHIERS RETENUS : mesure impossible (fail-closed) ===")
            elif gating:
                n_held = sum(len(v) for v in gating.values())
                print(f"\n=== FERMETURE TENUE par des PRs ouvertes ({len(gating)} PRs, {n_held} fichiers) : tranche NON MERGEABLE ===")
                for pr_id in sorted(gating, key=lambda k: int(k[1:])):
                    print(f"  {pr_id} retient {len(gating[pr_id])} fichier(s) :")
                    for f in gating[pr_id]:
                        print(f"    {f}")
            else:
                print("\n=== FERMETURE LIBRE : aucune PR ouverte ne touche le plan ni ses referents ===")
        print(f"\nmode {'APPLY' if args.apply else 'DRY-RUN (aucune ecriture)'}")

    if args.json:
        print(json.dumps({
            "plan_size": len(plan), "t3_renames": t3_renames,
            "only": only,
            "sweep_files": len(touched), "sweep_occurrences": total,
            "errors": errors, "gating_prs": gating,
        }, ensure_ascii=False, indent=1))

    if errors:
        return 1
    if args.apply:
        if gating is None:
            print("REFUS : mesure des PRs gelantes impossible (gate #5.4 fail-closed) -- aucun git mv execute.")
            return 1
        if gating:
            # Un deplacement est ATOMIQUE avec sa fermeture : les fichiers deplaces
            # ET les referents reecrits. Sauter les fichiers tenus laisse des liens
            # morts dans les DEUX sens -- un referent libre reecrit vers un carnet
            # reste a son ancien chemin, un referent tenu gardant l'ancien chemin
            # vers un carnet deplace. La mesure du 2026-10-30 sur la tranche 04b
            # montre le cout reel de l'ancien contrat « skip » : 5 des 11 referents
            # sont tenus, dont _quarto.yml (7 lignes de nav), la table de traduction
            # (145 lignes) et 2 baselines -- les sauter en silence rendait le build
            # docs faux sans que rien ne le dise.
            # La porte refuse donc la FERMETURE ENTIERE : une tranche tenue est une
            # tranche NON MERGEABLE, jamais une tranche a moitie appliquee. La lane
            # choisit alors un sous-repertoire dont la fermeture est libre.
            held = {f for files in gating.values() for f in files}
            in_plan = sum(1 for old, _ in plan if old in held)
            print(f"REFUS : la fermeture du deplacement est tenue par des PRs ouvertes "
                  f"({len(gating)} PRs, {len(held)} fichiers dont {in_plan} du plan, "
                  f"{len(held) - in_plan} referents) -- aucun git mv execute.")
            for pr_id in sorted(gating, key=lambda k: int(k[1:])):
                print(f"  {pr_id} retient :")
                for f in gating[pr_id]:
                    print(f"    {f}")
            return 1
        # Ordre : git mv d'abord, puis sweep -- apres le mv, `git ls-files` liste
        # le hub a ses NOUVEAUX chemins (navlinks internes relatifs reecrits la),
        # les referents externes a leurs chemins inchanges.
        for old, new in plan:
            # `git mv` refuse une destination dont le repertoire parent n'existe
            # pas ("fatal: destination directory does not exist") : le hub cible
            # n'existe pas encore au premier deplacement. On cree donc les
            # repertoires cibles AVANT le mv -- sinon l'apply echoue sur son
            # premier fichier (mesure 2026-10-30, premiere execution reelle).
            (REPO_ROOT / Path(new).parent).mkdir(parents=True, exist_ok=True)
            git("mv", old, new)
        all_paths = sweep_files()
        n_out = apply_sweep(reps, [f for f in all_paths if not f.startswith(HUB_NEW)])
        n_hub = apply_sweep(reps, [f for f in all_paths if f.startswith(HUB_NEW)])
        print(f"APPLIQUE : {len(plan)}/{len(plan)} git mv + sweep ({n_out} referents externes + {n_hub} fichiers du hub reecrits). Aucun commit -- la lane reviewe puis commit.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
