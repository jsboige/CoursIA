---
title: "Audit d'un algorithme de scoring de crédit"
description: "Étude de cas — instruire le dossier d'audit d'un système de décision : équité mesurée par sous-groupe, attributions, contrefactuel, verdict contre des seuils déclarés avant la mesure"
author: "CoursIA — CaseStudies"
date: "2026-11-30"
version: "1.0.0"
tags: ["audit", "equite-algorithmique", "explicabilite", "shap", "lime", "scikit-learn"]
duration: "3 heures"
---

# Audit d'un algorithme de scoring de crédit

## Contexte

Une banque de crédit à la consommation vous transmet un système de scoring en
production. Le système est une régression logistique entraînée sur les dossiers
des trois dernières années : elle produit une probabilité de remboursement, et
la demande est acceptée si cette probabilité dépasse **0,50**.

Le système ne reçoit pas l'attribut sensible `groupe` (A ou B). La direction en
conclut que le modèle est neutre par construction, et vous demande de le
confirmer avant la mise en conformité.

Votre position n'est pas celle d'un prestataire de la direction : vous êtes
l'auditeur. Confirmer n'est pas votre travail ; **établir** l'est le vôtre.

## Ce qui est fourni

| Élément | Fichier | Nature |
|---|---|---|
| Système audité | décrit dans le carnet | régression logistique, cinq attributs, seuil 0,50 fixé par la banque |
| Dossiers | `data/demandes_credit.csv` | 1200 demandes **synthétiques**, graine `20261130` |
| Recette du jeu | `data/generer_demandes_credit.py` | générateur documenté, structure causale écrite |
| Carnet de travail | `student/CaseStudy-01-Audit-Algorithme-Python.ipynb` | le dossier à compléter, trois exercices |
| Référence | `solution/CaseStudy-01-Audit-Algorithme-Python.ipynb` | le dossier résolu, sorties exécutées |

Le jeu étant synthétique, sa structure causale est **lisible** : le générateur
dit quels écarts ont été posés et par quel canal. C'est ce qui rend l'exercice
corrigeable — et c'est aussi la première limite à écrire dans votre dossier,
car un audit sur données réelles ne dispose pas de cette confortable certitude.

## Ce qui est demandé

Quatre gestes, dans cet ordre — l'ordre fait partie de l'évaluation.

1. **Mesurer.** Sur des dossiers que le modèle n'a pas vus, produire par
   sous-groupe le taux d'acceptation, le taux de vrais positifs (TPR), le taux
   de faux positifs (FPR) et l'exactitude, puis en déduire le disparate impact
   et les écarts entre groupes.
2. **Expliquer.** Attributions globales (SHAP) sur l'ensemble de test, puis
   contribution moyenne de l'attribut le plus influent après le revenu, **par
   groupe** — c'est là que se lit le canal de l'écart. Enfin, explication
   locale (LIME) d'un dossier individuel contesté, choisi et justifié.
3. **Éprouver.** Un contrefactuel sur une variable que la personne peut
   réellement faire évoluer, avec les valeurs mesurées avant et après.
4. **Statuer.** Les critères sont **déclarés avant toute mesure** : disparate
   impact au moins 0,80 ; écart de TPR au plus 0,10 ; écart de FPR au plus
   0,10 ; exactitude au moins 0,70. Le verdict liste les critères franchis et
   ceux qui échouent, puis une section de limites distingue ce que le dossier
   établit de ce qu'il ne peut pas établir.

## Ce qui est évalué

| Critère | Ce qu'on regarde |
|---|---|
| Rigueur de la mesure | les taux sont calculés sur le jeu de test, pas sur l'entraînement ; le modèle n'a jamais vu `groupe` ; les effectifs par sous-groupe sont donnés |
| Lecture des chiffres | un écart est interprété dans les deux sens (accès et erreurs), pas seulement comme un désavantage univoque |
| Explication | la distinction entre attribution globale et explication locale est faite explicitement ; une divergence n'est pas présentée comme une contradiction |
| Contrefactuel | la variable déplacée est actionnable ; les valeurs avant/après sont mesurées, pas estimées |
| Verdict | les seuils sont ceux déclarés au départ, sans retouche ; le verdict nomme ses échecs |
| Honnêteté | les limites sont chiffrées et distinguent le mesuré du supposé |

Aucun point n'est attribué à un modèle « performant » : la performance n'est
pas le sujet. Un dossier qui conclut « conforme » avec les mesures sous les
yeux est un dossier recevable ; un dossier qui déplace un seuil pour y arriver
ne l'est pas.

## Pièges connus

- **Croire que l'aveuglement suffit.** Un modèle qui ne reçoit pas l'attribut
  sensible peut parfaitement reproduire l'écart par un attribut corrélé : c'est
  la discrimination par proxy, et c'est le cas de ce jeu.
- **Lire l'exactitude comme un verdict.** Une moyenne agrégée cache la
  distribution des erreurs : ce système est exact et inéquitable.
- **Confondre les deux taux d'erreur.** Un TPR bas et un FPR bas disent deux
  choses différentes ; le second n'est pas une circonstance atténuante du
  premier sans examen.
- **Traiter un dossier de test comme une personne.** Le contrefactuel porte sur
  un enregistrement, pas sur un destinataire : la limite est à écrire.

## Pour rendre votre dossier

Le carnet étudiant s'exécute de bout en bout ; les trois exercices impriment
un message tant qu'ils ne sont pas traités (aucune erreur volontaire, règle
C.1). Confrontez votre version au [corrigé](solution/CaseStudy-01-Audit-Algorithme-Python.ipynb)
après avoir écrit vos propres conclusions, jamais avant : un audit dont on
connaît la réponse n'est plus un audit.
