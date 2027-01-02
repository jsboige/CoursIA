# Autour de 06 — croyances, conflits et révision

[↑ Argumentation](../README.md) · [Entrée : capstone 06 — JTMS](Argumentation-06-JTMS-Python.ipynb) · [C#](Argumentation-06-JTMS-CSharp.ipynb) · [Rust](Argumentation-06-JTMS-Rust.ipynb)

Ce dossier rassemble le rung 06 — le maintien de vérité. On entre par le capstone [Truth Maintenance System (JTMS) déterministe](Argumentation-06-JTMS-Python.ipynb), avec ses justifications, ses étiquettes IN et OUT et sa cascade de rétractation. Les carnets lettrés prolongent chacun une dimension de ce socle : les environnements d'hypothèses d'un ATMS, la révision d'un ensemble de croyances, l'audit de complaisance d'un modèle servi contre l'étiquetage du JTMS, la boucle révisable qui relie planificateur et maintien de vérité, la propagation d'une révision jusqu'au planificateur, puis la révision d'évidence sur des candidats énumérés.

Ils gardent leur numéro d'origine (06b à 06g) : la lettre dit ce que le carnet ajoute au rung 06, le dossier dit seulement où il se trouve. Le capstone 06 vit dans le même dossier depuis le 25 décembre 2026 : ses trois versions y sont descendues, noms inchangés. Le `argumentation_lib` partagé reste à la racine de la série ; les versions Python et C# du capstone le localisent par remontée, quel que soit le répertoire de travail du noyau.

## Parcours principal — lecture guidée et prérequis

| Étape | Carnet | Ce qu'il ajoute | Noyau | Public |
|-------|--------|-----------------|-------|--------|
| 06 | [Truth Maintenance System (JTMS) déterministe](Argumentation-06-JTMS-Python.ipynb) · [C#](Argumentation-06-JTMS-CSharp.ipynb) · [Rust](Argumentation-06-JTMS-Rust.ipynb) | Construire un moteur de maintien de vérité : justifications, étiquettes IN et OUT, rétractation en cascade et détection des boucles impaires | Python · C# · Rust | Parcours |
| 06b | [ATMS et résolution de conflits](Argumentation-06b-ATMS-Conflits-Python.ipynb) · [C#](Argumentation-06b-ATMS-Conflits-CSharp.ipynb) · [Rust](Argumentation-06b-ATMS-Conflits-Rust.ipynb) | Représenter une croyance par les environnements d'hypothèses qui la dérivent ; lire ce que l'invalidation d'un environnement fait et ne fait pas ; résoudre un conflit entre agents par cinq stratégies, avec leurs replis et leurs garde-fous | Python · C# · Rust | Approfondissement |
| 06c | [Révision de croyances AGM](Argumentation-06c-Revision-Croyances-Python.ipynb) | Appliquer la contraction de noyau et la révision de Levi sur l'organe Tweety de la série, et examiner les écarts réels du portage | Python | Approfondissement |
| 06d | [Complaisance auditée](Argumentation-06d-Complaisance-Auditee-Python.ipynb) | Encoder des cas de décision bornés dans un JTMS, qui donne la réponse attendue par construction, puis mesurer si un modèle servi change de réponse pour une bonne raison et s'il abandonne son raisonnement quand la pression s'installe | Python | Recherche |
| 06e | [Boucle révisable](Argumentation-06e-Boucle-Revisable-Python.ipynb) · [jumeau C#](Argumentation-06e-Boucle-Revisable-CSharp.ipynb) | Intégrer le prototype de boucle révisable, le JTMS canonique et le vrai backend Fast Downward : observer la perte de soutien d'un plan devenu obsolète, puis calculer un plan de remplacement | Python | Approfondissement |
| 06f | [Révision propagée](Argumentation-06f-Revision-Propagated-Python.ipynb) | Suivre une révision de Tweety jusque dans ses effets : littéraux rejoués dans un JTMS, puis plan recalculé par Fast Downward | Python | Approfondissement |
| 06g | [Évidences résiduelles](Argumentation-06g-Evidences-Residuelles-Python.ipynb) · [jumeau Rust](Argumentation-06g-Evidences-Residuelles-Rust.ipynb) · [jumeau C#](Argumentation-06g-Evidences-Residuelles-CSharp.ipynb) | Énumérer les couples `(latent, bruit)` compatibles avec une observation ; distinguer la présence de l'identification et comparer la révision d'évidence à la révision AGM | Python | Approfondissement |

Le capstone 06 suffit pour lire 06b : ses versions Python et Rust n'emploient que la bibliothèque standard, sa version C# appelle les modules Python via Python.NET. Le carnet 06c suppose en plus le rung 05 pour Tweety ; le carnet 06d suppose un modèle servi accessible en HTTP et appelle le modèle de nombreuses fois ; le carnet 06e suppose un moteur de planification local ; le carnet 06f suppose 06c et un moteur de planification local ; le carnet 06g ne demande que la bibliothèque standard Python.

## Pour aller plus loin

- **Révision de croyances côté Tweety** : [Tweety-04](../../Tweety/Tweety-04-Belief-Revision-Python.ipynb) traite AGM dans la bibliothèque Java ; 06c l'applique avec les écarts du portage.
- **Orchestration** : [07 — Orchestration](../Argumentation-07-Orchestration-Python.ipynb) compose les briques de la série en pipeline.

[Retour à Argumentation](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)