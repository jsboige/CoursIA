# Atelier 7 — Vérifier le chiffre d'affaires annoncé par un agent

[← Atelier 6 — Le premier outil](../Lab6-First-Agent/README.md) · [↑ Agents de données](../../../README.md) · [Orchestration d'agents →](../../../../OrchestrationAgents/README.md)

« Quel est le chiffre d'affaires total réalisé ? » L'agent répond 1 839,80. La somme des montants représentés dans le graphique de [l'atelier 5](../Lab5-Viz-ML/README.md) donne 1 707,50. L'agent s'est-il trompé ?

Vous savez déjà nettoyer un tableau et suivre un appel d'outil. Cet atelier réunit les deux gestes. Pour juger la réponse, vous allez remonter de la phrase au calcul, puis du calcul aux décisions prises avant même de poser la question.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par lire les sorties enregistrées, accessibles sans clé. Reconstituez [l'écart de 132,30](#avant-la-première-question) avec le fichier brut. Pour aller plus loin, comparez les opérations que deux agents sont autorisés à effectuer.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 07 | [Interroger un tableau en français](AgD-07-Data-Analysis-Agent-Python.ipynb) | Identifier l'action demandée par le modèle, vérifier le résultat de pandas et retrouver la règle qui a déterminé la valeur d'une ligne. | Après les ateliers [4](../Lab4-DataWrangling/README.md) et [6](../Lab6-First-Agent/README.md) | [Revenir au fichier](#avant-la-première-question) |

Le carnet construit l'agent avec `create_pandas_dataframe_agent`, qui lui donne **un seul outil**, `python_repl_ast` : c'est le patron CodeAct, où l'action est du code. Dans la trace de la première question, cet outil exécute `len(df)` et renvoie 6. Pour la deuxième, le modèle propose `df['chiffre_affaires'].sum()`. L'outil renvoie `1839.8`. On peut cette fois vérifier les trois étapes, de l'expression proposée à la réponse rédigée en passant par la valeur calculée.

## Approfondissements — Licence avancée

### Avant la première question

Ouvrez [les transactions](../Lab4-DataWrangling/transactions.csv). Le carnet retire la ligne qui n'indique aucune quantité. Il reste à fixer le prix des trois A101 du 2 octobre. La somme calculée par l'agent dépend entièrement du tableau qu'on lui a confié.

| Préparation | Prix retenu | Montant de la ligne | Total du tableau |
|---|---:|---:|---:|
| Moyenne des prix connus de A101, ateliers 4 et 7 | 120,00 | 360,00 | 1 839,80 |
| Médiane de tous les prix connus après filtrage, atelier 5 | 75,90 | 227,70 | 1 707,50 |

L'écart de 132,30 est déjà présent quand l'agent reçoit les données. La réponse à la dernière question offre un second contrôle. Les montants par catégorie, 1 440 en électronique, 248 en livres et 151,80 pour la maison, redonnent le premier total.

Une autre trace dénombre quatre dates distinctes. Cette fois, le carnet reprend le format de lecture `mixed` de l'atelier 5. Vérifiez le sort de la date entourée d'apostrophes. Une somme par catégorie peut tomber juste même lorsqu'une date manque.

## Installation et précautions — tous niveaux

Le contrôle des calculs se fait avec pandas, sans lancer l'agent. Pour reprendre la préparation, gardez le dossier de l'atelier 4 à côté de celui-ci et démarrez le noyau dans le dossier du carnet. Sous Python 3.10 ou plus récent, installez les [dépendances communes](../../../requirements.txt) pour disposer de pandas et des bibliothèques de l'agent. Le modèle utilisé est `gpt-5-mini`, avec une clé fournie par la variable d'environnement `OPENAI_API_KEY`.

**Le carnet autorise l'exécution de code Python généré.** Avec `allow_dangerous_code=True`, l'interpréteur dispose des droits du processus. Le tableau fourni ne limite pas ces droits. Pour toute exécution, isolez le noyau des fichiers personnels, des secrets et des services internes. Utilisez des données fictives et un accès au modèle limité à l'exercice.

## Pour aller plus loin — Recherche

Les exercices proposent de formuler trois questions (filtrage, analyse temporelle, question complexe), de comparer deux modèles sur la même demande et de changer de tableau. Pour chaque réponse, conservez la question, le calcul et la valeur observée.

Dans [l'atelier 9](../../../../07-Orchestration-d-Agents/Day4-Foundations/OA-09-First-ADK-Agent-Python.ipynb), l'agent dispose de fonctions déjà écrites, comme `revenu_par_region`. Quelle demande exige d'en écrire une nouvelle ? C'est une manière de mesurer la liberté que donne ici l'exécution de code et le travail de vérification qu'elle impose.

La sous-série [07-Orchestration-d-Agents](../../../../07-Orchestration-d-Agents/README.md) passe à **Google ADK** (Agent Development Kit). Son atelier 9 compare explicitement les deux surfaces d'action : des fonctions déclarées à l'avance, ou l'exécution de code qu'il faut encadrer.

## Ressources — tous niveaux

[CodeAct et les actions en Python](https://arxiv.org/abs/2402.01030) · [La boucle ReAct](https://arxiv.org/abs/2210.03629) · [Suite du parcours](../../../../OrchestrationAgents/README.md)
