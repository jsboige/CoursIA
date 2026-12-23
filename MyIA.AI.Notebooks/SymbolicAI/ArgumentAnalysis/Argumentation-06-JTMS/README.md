# Autour de 06 — croyances, conflits et révision

[↑ Argumentation](../README.md) · [Entrée : capstone 06 — JTMS](../Argumentation-06-JTMS-Python.ipynb) · [C#](../Argumentation-06-JTMS-CSharp.ipynb)

Ce dossier rassemble les approfondissements du rung 06 — le maintien de vérité. Le capstone [Truth Maintenance System (JTMS) déterministe](../Argumentation-06-JTMS-Python.ipynb) reste à la racine de la [série](../README.md) : c'est par lui qu'on entre, avec ses justifications, ses étiquettes IN et OUT et sa cascade de rétractation. Les carnets lettrés prolongent chacun une dimension de ce socle : les environnements d'hypothèses d'un ATMS, la révision d'un ensemble de croyances, la propagation d'une révision jusqu'au planificateur, puis la révision d'évidence sur des candidats énumérés.

Ils gardent leur numéro d'origine (06b, 06c, 06f, 06g) : la lettre dit ce que le carnet ajoute au rung 06, le dossier dit seulement où il se trouve.

## Parcours principal — lecture guidée et prérequis

| Étape | Carnet | Ce qu'il ajoute | Noyau | Public |
|-------|--------|-----------------|-------|--------|
| 06b | [ATMS et résolution de conflits](Argumentation-06b-ATMS-Conflits-Python.ipynb) · [C#](Argumentation-06b-ATMS-Conflits-CSharp.ipynb) · [Rust](Argumentation-06b-ATMS-Conflits-Rust.ipynb) | Représenter une croyance par les environnements d'hypothèses qui la dérivent ; lire ce que l'invalidation d'un environnement fait et ne fait pas ; résoudre un conflit entre agents par cinq stratégies, avec leurs replis et leurs garde-fous | Python · C# · Rust | Approfondissement |
| 06c | [Révision de croyances AGM](Argumentation-06c-Revision-Croyances-Python.ipynb) | Appliquer la contraction de noyau et la révision de Levi sur l'organe Tweety de la série, et examiner les écarts réels du portage | Python | Approfondissement |
| 06f | [Révision propagée](Argumentation-06f-Revision-Propagated-Python.ipynb) | Suivre une révision de Tweety jusque dans ses effets : littéraux rejoués dans un JTMS, puis plan recalculé par Fast Downward | Python | Approfondissement |
| 06g | [Évidences résiduelles](Argumentation-06g-Evidences-Residuelles-Python.ipynb) · [jumeau Rust](Argumentation-06g-Evidences-Residuelles-Rust.ipynb) | Énumérer les couples `(latent, bruit)` compatibles avec une observation ; distinguer la présence de l'identification et comparer la révision d'évidence à la révision AGM | Python | Approfondissement |

Le capstone 06 suffit pour lire 06b : ses versions Python et Rust n'emploient que la bibliothèque standard, sa version C# appelle les modules Python via Python.NET. Le carnet 06c suppose en plus le rung 05 pour Tweety ; le carnet 06f suppose 06c et un moteur de planification local ; le carnet 06g ne demande que la bibliothèque standard Python.

## Pour aller plus loin

- **Complaisance auditée** : le carnet [06d](../Argumentation-06d-Complaisance-Auditee-Python.ipynb) se lit à la racine de la série ; il mesure si un modèle servi change une réponse encodée dans un JTMS.
- **Révision de croyances côté Tweety** : [Tweety-04](../../Tweety/Tweety-04-Belief-Revision-Python.ipynb) traite AGM dans la bibliothèque Java ; 06c l'applique avec les écarts du portage.
- **Orchestration** : [07 — Orchestration](../Argumentation-07-Orchestration-Python.ipynb) compose les briques de la série en pipeline.

[Retour à Argumentation](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)