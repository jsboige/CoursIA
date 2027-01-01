# Journée 2 — Agents documentaires et lecture critique

[← Journée 1 · Les ventes](../Day1-Foundations/Labs/README.md) · [↑ Agents de données](../README.md) · [Journée 3 · Les outils de l’agent →](../Day3-Data-Agents/README.md)

« Python (niveau avancé, 5 ans d'expérience) ». La formule de la réponse paraît fidèle au premier CV. Pourtant, en y retournant, on trouve cinq ans au poste de *data scientist* et, quelques lignes plus bas, la mention « Python (avancé) ». Depuis quand cette personne utilise-t-elle Python ?

Le même glissement se produit dans une proposition commerciale. Le client donne une échéance pour la livraison d’un logiciel. Le brouillon reprend cette date pour annoncer la réduction attendue des surplus de stocks. **Les nombres ont traversé la chaîne intacts. Ce qu’ils mesurent a changé.**

Après avoir calculé une prévision de ventes, vous allez lire la demande d’une entreprise qui voudrait s’équiper d’un tel système, puis les dossiers fictifs de deux personnes qui cherchent un poste en science des données. Dans les deux ateliers, vous écrirez les étapes du traitement avec LangChain. La part la plus délicate du travail consiste à retrouver, dans les pièces d’origine, de quoi soutenir chaque phrase produite.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour mener l’enquête**, ouvrez [l’appel d’offres](Labs/Lab2-RFP-Analysis/appel_offre.txt) et [le premier CV](Labs/Lab3-CV-Screening/cv_candidat_A.txt). À côté de chaque chiffre, notez en toutes lettres ce qu’il qualifie.
- **Pour écrire les chaînes**, suivez les carnets dans l’ordre et repérez [ce que reçoit chaque appel](#ce-que-reçoit-le-modèle).
- **Pour évaluer les réponses**, commencez par [les notes des deux dossiers](#comparer-deux-notes). Cherchez quelles décisions de lecture il faudrait expliciter pour les reproduire.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 02 | [De la demande à la proposition](Labs/Lab2-RFP-Analysis/README.md) | Extraire les besoins du client dans un dictionnaire, en tirer un brouillon de proposition de preuve de concept (PoC) et repérer ce que ce brouillon ajoute à la demande. | Bases de Python | [Carnet de l’appel d’offres](Labs/Lab2-RFP-Analysis/AgD-02-RFP-Analysis-Python.ipynb) |
| 03 | [Deux candidatures pour une offre](Labs/Lab3-CV-Screening/README.md) | Appliquer une même consigne à deux CV et obtenir pour chacun une note et une réponse structurée à comparer. | Après l’atelier 2 | [Carnet des candidatures](Labs/Lab3-CV-Screening/AgD-03-CV-Screening-Python.ipynb) |

## Approfondissements — Licence et master

### Ce que reçoit le modèle

Dans le premier atelier de la journée, la consigne d’extraction réserve un champ à l’objectif métier, un aux exigences techniques et un à la date limite. La sortie conserve la réduction de 15 % des surplus, les séries temporelles, le tableau de bord et la fin du quatrième trimestre 2025. Elle perd déjà une précision. Le client s’intéresse aux ventes de ses « produits phares ».

La consigne de rédaction reçoit ce dictionnaire. Elle n’a plus accès au document. Le brouillon suggère d’enrichir les prévisions avec la météo et rattache la réduction des surplus à l’échéance de livraison, et prévoit aussi trois mois de suivi après le déploiement pour valider l’objectif de -15 %. On peut discuter l’intérêt de la météo avec le client. Pour savoir quand mesurer les surplus, il faut lui poser une question supplémentaire. Le brouillon reste un brouillon : une personne le relit avant tout envoi au client, et la validation finale lui revient.

Dans le second atelier, chaque appel reçoit [l’offre](Labs/Lab3-CV-Screening/offre_datascience.txt) et un seul CV. Comparez le [dossier A](Labs/Lab3-CV-Screening/cv_candidat_A.txt) au [dossier B](Labs/Lab3-CV-Screening/cv_candidat_B.txt). Le premier précise le niveau de Python, le second celui de SQL. L’offre exige une expertise en Python et cite SQL sans préciser de niveau. Comment rendre compte de cette asymétrie dans une grille commune ?

### Comparer deux notes

Le programme lit les réponses avec `json.loads`. Les valeurs `"8"` et `"2/10"` de `score_adequation` sont toutes deux des chaînes de caractères valides. Une conversion directe en entier échoue sur la seconde. Même une fois le format harmonisé, il reste à décider du poids de chaque compétence et du traitement d’une information absente.

Pour chaque critère, relevez une citation, formulez ce qu’elle permet de conclure, puis écrivez la question qui reste ouverte. La note peut alors être discutée. Le choix de prendre contact et le contenu du retour à une personne relèvent d’une lecture humaine du dossier.

### Qui choisit la suite ?

L’expression `prompt | llm` de LangChain envoie une consigne remplie au modèle. Dans l’atelier 2, le programme enchaîne deux opérations différentes. Dans le 3, il répète la même opération sur deux entrées. Le modèle a toute latitude pour rédiger une réponse, tandis que le programme décide du prochain appel. À [l’atelier 6](../Day3-Data-Agents/Labs/Lab6-First-Agent/README.md), le modèle pourra décider lui-même de faire appel à un outil. La [journée 3](../Day3-Data-Agents/README.md) prend le relais avec les ateliers 4 à 7 : préparer des données, les visualiser, puis confier l’analyse à un agent.

## Installation et prérequis

Les documents et les sorties enregistrées se lisent sans clé. Pour relancer les chaînes, utilisez Python 3.10 ou plus récent et les [dépendances communes](../requirements.txt). Ouvrez chaque carnet dans son dossier. Les deux utilisent `gpt-5-mini` et attendent `OPENAI_API_KEY` dans l’environnement du noyau. Les appels peuvent être facturés et transmettent les textes à un service distant. Conservez les documents fictifs fournis. La journée 1 ([les ventes](../Day1-Foundations/Labs/README.md) : pandas, Matplotlib, régression linéaire) est le prérequis conseillé.

## Pour aller plus loin — Recherche

Les exercices à compléter proposent notamment de personnaliser l’extraction et de construire une grille d’évaluation. Essayez de séparer, dès l’extraction, la date de livraison et la date de mesure des surplus. Donnez au modèle le droit de répondre « non précisée ». Comparez ensuite les brouillons obtenus avec chaque consigne. À quelle étape l’incertitude disparaît-elle encore ?

## Ressources — Tous niveaux

[Prévoir des ventes](../Day1-Foundations/Labs/README.md) · [Décider du sort d’une valeur absente dans un tableau](../Day3-Data-Agents/Labs/Lab4-DataWrangling/README.md) · [Interroger les données en français](../Day3-Data-Agents/Labs/Lab7-Data-Analysis-Agent/README.md)
