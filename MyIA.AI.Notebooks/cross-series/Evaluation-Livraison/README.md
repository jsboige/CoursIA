# Évaluer avant de livrer — protocole d'évaluation reproductible

[↑ Projets transversaux](../README.md) · [← Les systèmes d'agents](../AgentSystems/README.md) · [La banque de questions](../qcm/README.md)

Ce projet transversal propose un protocole reproductible pour évaluer un modèle avant sa livraison, à partir d'une banque de questions publiée dans le dépôt. Son premier carnet relie l'appel d'un modèle local en GenAI à la référence et au correcteur de la série cross-séries ; il produit des mesures et un verdict comparés à des seuils déclarés à l'avance.

Sur les 135 questions retenues, le modèle donne 86 bonnes réponses. Le contrat en exige au moins la moitié. Pourtant, la dernière ligne du rapport est `VERDICT : FAIL`.

Pour comprendre ce résultat, imaginez deux groupes d'étudiants. L'un révise l'apprentissage automatique, l'autre la résolution de problèmes. Sur le premier thème, le modèle répond correctement à 17 questions sur 19. Sur le second, il n'y parvient que 10 fois sur 32. Le score global permet-il vraiment de recommander le même outil aux deux groupes ?

Ce projet s'adresse à ceux qui savent lire une fonction Python et veulent prendre une décision à partir d'une évaluation. Vous allez fixer les conditions de réussite, retrouver chaque mesure dans les traces et expliquer pourquoi une seule condition manquée peut suffire à suspendre la livraison.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les sorties publiées suffisent pour refaire le raisonnement qui mène au verdict. Pour examiner la méthode, remontez des résultats au choix des questions et à la règle de correction. Pour comparer plusieurs exécutions, ouvrez le [manifeste](evaluation-livraison.json) à côté du carnet.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Un protocole pour évaluer un modèle](Evaluation-Livraison-01-Protocole-Python.ipynb) | Choisir le candidat, fixer la référence et les seuils, vérifier le correcteur, puis décider à partir des traces de la passe. | Licence | [Le choix des questions](#le-choix-des-questions) |

Avant de voir la première réponse, le carnet fixe un plancher d'exactitude globale et un autre pour **chaque thème**. Il borne aussi les abstentions, le temps de réponse et la consommation de jetons. Voici les mesures de la passe conservée dans le carnet.

| Condition | Seuil fixé avant l'essai | Observation | Décision |
|---|---:|---:|---|
| Exactitude globale | Au moins 50 % | 63,70 % | Atteint |
| Exactitude du thème le plus faible | Au moins 35 % | 31,25 % | **Manqué** |
| Abstentions | Au plus 10 % | 0 % | Atteint |
| Latence au 95ᵉ centile | Au plus 30 s | 0,64 s | Atteint |
| Jetons par requête | Au plus 600 | 152,9 | Atteint |
| Jetons par bonne réponse | Au plus 4 000 | 240 | Atteint |

Le calcul décisif tient en une division. Sur le thème [Résolution de problèmes](../qcm/ia-2-resolution-problemes.yaml), 10 bonnes réponses sur 32 donnent 31,25 %. Même une réponse correcte de plus aurait laissé le score sous le seuil. Pour le franchir avec ces mêmes questions, il en aurait fallu au moins 12.

## Les étapes du protocole

- **Route** : déclarer l'adresse et l'accès au service dans l'environnement ou le trousseau local, sans inscrire les secrets dans le carnet.
- **Référence** : lire la banque publiée sans la modifier et comparer son empreinte au manifeste.
- **Juge** : appliquer la clé de correction déterministe, vérifiée par des auto-tests avant les questions.
- **Seuils** : les fixer avant la mesure et ne pas les réécrire après avoir observé les résultats.
- **Verdict** : comparer chaque mesure à son seuil et indiquer les conditions atteintes ou manquées.

Le [manifeste](evaluation-livraison.json) rassemble la branche, son carnet, sa référence, son juge, ses seuils, son verdict et les mesures de plusieurs passes. Les chiffres ci-dessus décrivent une passe particulière : ils ne sont pas des propriétés stables du candidat.

## Approfondissements — Licence avancée

### Le choix des questions

Le carnet vérifie d'abord l'empreinte SHA-256 de la [banque publiée](../qcm/) contre celle du manifeste. Une modification de la banque interrompt la comparaison. Le calcul porte sur les textes YAML après normalisation des fins de ligne et retrait de la marque d'encodage. Le même texte enregistré avec des fins de ligne différentes garde ainsi la même empreinte.

Reste à déterminer ce que le correcteur sait noter. Il attend une seule lettre. Sur les 146 questions de la banque examinée, les appariements et les réponses multiples expliquent les 11 exclusions. La sortie en donne la liste. Une question exclue sort du dénominateur. Une question retenue à laquelle le modèle ne répond pas y reste.

### Une lettre peut en cacher une autre

Le correcteur repère la première lettre isolée avant de vérifier qu'elle désigne une option de la question. Dans une réponse comme « B ou C », inverser les deux lettres peut donc changer la note. Les tests intégrés vérifient l'extraction avant l'appel au modèle. Ce choix rend la correction reproductible, tout en limitant ce qu'elle permet de conclure sur le raisonnement qui a produit la réponse.

Les exercices invitent à reconstruire le rapport dans l'ordre inverse de sa lecture. Comptez d'abord les questions par thème, agrégez les statuts des réponses, puis écrivez la fonction qui rend la décision globale. Vérifiez son comportement sur un résultat exactement égal au seuil.

## Installation — Pratique

Utilisez le noyau Python du dépôt avec PyYAML. Pour rejouer la mesure, configurez l'adresse du service local dans `VLLM_BASE_URL` et son accès dans `VLLM_API_KEY`, via l'environnement ou le fichier local `MyIA.AI.Notebooks/GenAI/.env`. La variable `VLLM_MODELE` permet de préciser le candidat. Conservez les informations d'accès hors du carnet.

Depuis la racine du dépôt, avec Papermill installé, écrivez le résultat dans une copie.

```bash
mkdir -p .tmp
VLLM_BASE_URL='<route du service>' python -m papermill \
  MyIA.AI.Notebooks/cross-series/Evaluation-Livraison/Evaluation-Livraison-01-Protocole-Python.ipynb \
  .tmp/evaluation-livraison-exec.ipynb
```

Si la configuration manque ou si le service est inaccessible au départ, le carnet s'arrête à sa première cellule de code avec un message qui nomme ce qui manque ou la cause de l'incident ; aucun repli par abstention ne remplace la mesure. Un incident de transport pendant une passe commencée est consigné et compte comme une abstention. Cette distinction permet de séparer une évaluation impossible à démarrer d'une évaluation incomplète en cours de route.

## Pour aller plus loin — Recherche

Les passes du manifeste oscillent entre 85 et 87 bonnes réponses. Le même thème reste sous le plancher. Avant de modifier le seuil, examinez les questions sur lesquelles les réponses changent, puis celles qui restent fausses. Ces deux ensembles appellent-ils le même travail ?

Cette première branche du parcours vertical utilise un juge déterministe. Une suite envisagée est un juge probabiliste avec un garde-fou contre les biais ; ce juge n'est pas implémenté dans ce carnet. Une réponse libre demanderait une autre méthode de correction. Si vous confiez cette tâche à un modèle, commencez par mesurer l'effet de l'ordre des réponses sur sa préférence. Le protocole actuel s'en tient aux questions à clé unique.

## Ressources

- [Référence, critères et historique des mesures](evaluation-livraison.json)
- [Organisation de la banque de questions](../qcm/README.md)
- [Comparer les résultats et le coût de plusieurs agents sur les mêmes tâches](../AgentSystems/AgentSystems-04-Un-Modele-Trois-Harnais-Python.ipynb)
