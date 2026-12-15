# Recommenders — systèmes de recommandation bayesiens

Dossier commun des deux variantes du sujet *Recommenders* (factorisation matricielle bayésienne, filtrage collaboratif, cold-start, Click Model). Le langage est explicite dans le nom de chaque carnet : les deux moteurs sont visibles côte à côte, comme dans `SMT/Z3-API/` (`Z3-03-Tactics-CSharp.ipynb` / `Z3-03-Tactics-Python.ipynb`).

## Les deux carnets

| Carnet | Noyau | Moteur d'inférence |
|---|---|---|
| [Infer-14-Recommenders-CSharp](Infer-14-Recommenders-CSharp.ipynb) | .NET (C#) | Microsoft Infer.NET — inférence variationnelle déterministe (EP/VMP) |
| [PyMC-14-Recommenders-Python](PyMC-14-Recommenders-Python.ipynb) | Python 3 | PyMC / PyTensor — échantillonnage MCMC (NUTS) + ADVI |

Mêmes concepts (facteurs latents, prior, observations, prediction), paradigmes d'inférence différents : la paire est attestée dans le registre de parité [`twin_pairs.d/probas-14-recommenders.yaml`](../../../scripts/notebook_tools/twin_pairs.d/probas-14-recommenders.yaml) (`parity_level: native-both`, `bridge_verdict: SOTA-OK` — chaque côté atteint le moteur SOTA de son écosystème, cf. #10382).

## Navigation de la série

- Index Probas : [README.md](../README.md)
- Série Infer.NET (côté C#, autres sujets) : [Infer/](../Infer/README.md)
- Série PyMC (côté Python, autres sujets) : [PyMC/](../PyMC/README.md)

## Origine du déplacement

Issue #28540 — « Regrouper les variantes Python et C# des carnets Infer et DecInfer ». Tranche pilote : la paire *Recommenders* uniquement (mapping publié dans le fil de l'issue le 2026-12-13). Aucun numéro ni contenu pédagogique ne change ; le déplacement rend le langage explicite dans les noms et rapproche les deux moteurs dans un dossier commun. Les carnets voisins (`Infer-13`, `Infer-15`, `PyMC-13`, `PyMC-15`, `ML-07c`) gardent leur emplacement d'origine ; leurs liens de navigation vers la paire ont été réorientés.