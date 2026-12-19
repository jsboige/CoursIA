---
pagetitle: "Droit — des règles écrites aux calculs contrôlés"
---

[↑ Parcours de notebooks](../../README.md)

Que fait la mécanisation à une règle écrite ? Le droit énonce des conditions et des exceptions dans une langue naturelle ; le calcul, lui, exige des objets discrets, des gardes booléennes et des paramètres explicites. Cette série prend des textes réglementaires, les traduit en **hypothèses de modélisation déclarées** — jamais en énoncés juridiques —, puis mesure ce que la machine trouve : frontières de conformité, chaînes maximales, témoins. Là où [Physique](../Physique/README.md) et [Bio & Médecine](../Biologie/README.md) contrôlent un modèle du monde, le droit contrôle un modèle d'une **norme** : la question n'est pas « le phénomène est-il bien cela ? » mais « la lecture retenue du texte est-elle celle-là ? ».

La série naît d'une recette avec maîtrise d'ouvrage (issue [#29888](https://github.com/jsboige/CoursIA/issues/29888)) : ce pilote en est la **phase 0**, livrée pour être examinée. Aucune donnée juridique n'est importée dans le dépôt : les articles sont cités par numéro, leur texte consulté à la source (voir « Sources et licences »).

## Comment lire ce README

Ce README suit le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) du dépôt : l'entrée dans le sujet, les approfondissements et la préparation d'un environnement se lisent à des rythmes différents.

- **Vous découvrez** : parcourez la table du [parcours principal](#parcours-principal), puis suivez le carnet Droit-01 dans l'ordre de ses sections — modèle, calcul, contrôle indépendant, contre-témoin, lecture du résultat. Le choix du langage se fait à l'entrée : les jumeaux Python et C# portent le même numéro et le même contenu, seul le noyau d'exécution change.
- **Vous approfondissez** : la section [Approfondissements](#approfondissements) décrit les exercices à compléter dans les carnets et les questions que la formalisation laisse ouvertes. La section « Choisir un parcours » dit ce qui change d'un langage à l'autre.
- **Vous préparez un environnement** : la section « Installation — pratique, tous niveaux » donne les commandes pour le noyau Python et pour le noyau C#.

Les sorties enregistrées dans les carnets sont lisibles sans ré-exécution ; les sections « Sources et licences » et « Statut et gouvernance » séparent ce qui est mesuré, ce qui est cité et ce qui reste ouvert.

## Méthode — le contrat des cinq points

Chaque carnet suit le même contrat que les autres séries du hub :

1. **Modèle** — il énonce les hypothèses de traduction du texte, y compris les points où plusieurs lectures sont possibles et ce que chacune change.
2. **Calcul** — il implémente l'algorithme à partir de zéro, pour qu'on voie ce qu'il fait.
3. **Contrôle indépendant** — il compare le résultat à une voie qui ne partage pas son code : verdicts établis à la main, seconde énumération sans mémoïsation.
4. **Contre-témoin** — il construit une variante volontairement défaillante et montre qu'elle est réfutée.
5. **Statut** — il sépare par écrit ce qui est **mesuré** dans le carnet, ce qui est **cité** d'une source, et ce qui reste **ouvert** — au premier chef, les choix d'interprétation et les seuils que le texte ne fixe pas.

Une règle propre à cette série : **le carnet ne rend aucun verdict juridique**. Il rend des verdicts de conformité *relatifs à ses hypothèses*, rend visibles les choix d'interprétation, et s'arrête là où le jugement professionnel commence.

## Le pilote — successions de CDD

[Droit-01 — Successions de CDD, recherche bornée](Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb) · [jumeau C#](Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb) prend le terrain le plus net de la recette : l'enchaînement de contrats à durée déterminée sur un poste, régi par les articles L. 1242-2, L. 1243-11, L. 1244-1 et L. 1244-3 du code du travail. Le délai de carence s'y compte « en jours d'ouverture de l'entreprise » — un objet discret et borné, donc calculable en entier.

Le carnet mesure : la **frontière de carence** (l'écart minimal requis entre deux contrats, pour chaque couple de motifs et chaque lecture de l'exemption L. 1244-1), et la **plus longue chaîne de CDD conformes** dans un horizon de 24 jours d'ouverture, avec témoin et taux de couverture. Deux lectures du texte sont formalisées — l'une exempte les cas L. 1244-1 de la carence, l'autre l'exige toujours — et l'écart entre elles est mesuré, pas tranché. Le contrôle indépendant confronte la programmation dynamique à une force brute sans mémoïsation et à des verdicts établis à la main ; le contre-témoin, une variante amnésique de la DP, est réfuté par la force brute. Trois exercices accompagnent le carnet (carence de branche L. 1244-4, verdict d'un calendrier, propriété des écarts cumulés — le pont vers les preuves de la phase A).

La suite dépend de la recette : si la maîtrise d'ouvrage retient le terrain, la phase A suivra le geste de [GameTheory-23 — Loopholes fiscaux](../../GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb) — articles écrits en règles exécutables, recherche bornée, puis propriétés prouvées dans un assistant de preuve.

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Successions de CDD, recherche bornée — [Python](Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb) · [C#](Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb) | Un poste décrit sur 24 jours d'ouverture fictifs et des CDD paramétrés par motif, début et durée ; deux gardes — poursuite (L. 1243-11 et L. 1244-1) et carence (L. 1244-3), cette dernière dans deux lectures de L. 1244-1, `exemption` et `toujours` ; l'énumération exhaustive des paires de contrats et la table de la frontière de carence ; la plus longue chaîne de CDD par programmation dynamique, avec témoin et taux de couverture ; le contrôle indépendant par verdicts calculés à la main et par force brute ; le contre-témoin amnésique réfuté par la force brute. | Découverte : Python (bibliothèque standard) ou C# (`.net-csharp`) ; exercices à compléter dans le carnet | Exercices du carnet : carence d'une convention de branche (L. 1244-4), verdict d'un calendrier à juger, propriété des écarts cumulés |

## Approfondissements

### Les exercices des carnets

Les deux jumeaux portent les mêmes exercices, laissés à compléter dans le carnet.

- **Exercice 1 — la convention de branche aménage la carence (L. 1244-4)** : écrire une formule de carence de branche, par exemple un délai forfaitaire de 2 jours d'ouverture quel que soit le contrat, puis reconstruire pour les deux lectures la table de la frontière de carence donnée pour une durée précédente de 6 jours. La structure de la table ne dépend pas de la formule : seule la valeur du délai requis change.
- **Exercice 2 — un calendrier à juger** : déterminer à la main, avant d'exécuter le code, le verdict d'un enchaînement de deux contrats de motifs différents dans chaque lecture, puis comparer la prédiction au verdict rendu par le carnet. Une seule paire est à examiner : l'écart en jours d'ouverture entre la fin du premier contrat et le début du second, la carence de la durée du premier, et l'appartenance du motif du second aux cas de L. 1244-1.
- **Exercice 3 — la propriété des écarts cumulés** : écrire `ecart_cumule` et `borne_carence_cumulee`, puis vérifier sur les témoins et les calendriers du carnet que, dans tout calendrier conforme en lecture `toujours`, l'écart cumulé est au moins la somme des carences des contrats précédents — l'énoncé que la phase A de la recette portera dans un assistant de preuve.

### Le contrôle et son contre-témoin

- **Verdicts calculés à la main** sur les calendriers A à D : l'un est conforme dans les deux lectures, un autre non conforme dans les deux, un troisième change de verdict selon la lecture, le dernier tombe exactement à la frontière.
- **Force brute sur horizon réduit** : la programmation dynamique et l'arbre de recherche sans mémoïsation rendent le même maximum dans les deux lectures.
- **Contre-témoin amnésique** : la variante qui ne mémoïse que le jour de fin, oubliant la durée (donc la carence) et le motif (donc les exemptions), excède le maximum réel en lecture `toujours` et se trouve réfutée par la force brute. En lecture `exemption`, sur l'horizon réduit, les deux comptes coïncident.

### Ce que la formalisation laisse ouvert

- **La lecture de L. 1244-1** vis-à-vis de la carence, `exemption` ou `toujours` : l'écart entre les deux est mesuré, le choix appartient à la maîtrise d'ouvrage.
- **Le seuil de L. 1242-1** (« pourvoir durablement ») : la chaîne maximale en lecture `exemption` couvre l'horizon entier tout en respectant les gardes de carence et de poursuite ; le taux de couverture est mesuré et remis au lecteur, le seuil n'est pas dans le texte.
- **La formule décrétale exacte de la carence** : paramètre du modèle, à remplacer par la formule en vigueur une fois lue dans une source adéquate.

### Hors du modèle du pilote

Le carnet nomme ce qu'il ne garde pas : les renouvellements (la durée portée est la durée totale, renouvellements compris ; le nombre maximal de renouvellements, L. 1243-13, n'est pas gardé), la distinction entre même salarié et salarié différent (hypothèse dite : même salarié), les conventions collectives (L. 1244-4 laisse à une branche le soin d'aménager la carence), la jurisprudence de la requalification, et le motif L. 1242-1, mesuré plutôt que gardé.

## Sources et licences

| Source | Contenu consulté | Licence | Fraîcheur retenue |
|---|---|---|---|
| [lexifina/france-law](https://github.com/lexifina/france-law) | droit consolidé de LEGI — articles du code du travail cités dans le pilote | données DILA (LEGI) sous Licence Ouverte 2.0 (Etalab) ; outils du dépôt sous MIT | construction du 2026-10-28, contenu consolidé annoncé au 2026-11-17, vérifications internes non relancées pour cette construction (dit par `REPRODUCE.md` du dépôt) |

La qualification complète des sources ouvertes de la recette (LEGI, KALI, ACCO, Judilibre, les six dépôts de jurisprudence Lexifina, croisement avec data.gouv.fr) vit sur l'issue [#29888](https://github.com/jsboige/CoursIA/issues/29888). **Aucun texte juridique, décision ou donnée n'est recopié dans le dépôt** ; la voie officielle d'accès est la DILA (data.gouv.fr, API PISTE).

## Choisir un parcours

- **Python** : suivre le modèle, l'énumération des paires et la programmation dynamique avec la seule bibliothèque standard.
- **C#** : relire le même problème dans un second langage. Pour comparer les deux carnets, partir du même calendrier fictif et vérifier d'abord les frontières de carence, puis la couverture du poste dans la chaîne témoin. Les deux sorties enregistrées donnent 24 jours couverts si l'exemption est retenue, contre 16 si la carence est toujours exigée. Cet écart compare deux hypothèses du modèle, pas deux décisions juridiques.

La comparaison des langages ne remplace pas le contrôle indépendant : dans chaque carnet, revenir à la section « Contrôle indépendant » pour confronter la programmation dynamique à l'énumération sans mémoïsation, puis lire le contre-témoin pour voir ce que le contrôle détecte.

## Installation — pratique, tous niveaux

### Python (`python3`)

Le calcul utilise uniquement la bibliothèque standard (`dataclasses` incluse), sans GPU ni réseau après installation de l'environnement. Les sorties sont visibles sans ré-exécution.

```bash
python -m venv .venv-droit
source .venv-droit/bin/activate
python -m pip install jupyterlab ipykernel
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb
```

Sous Windows PowerShell, activer l'environnement avec `.\.venv-droit\Scripts\Activate.ps1` à la place de `source`. Dans JupyterLab, sélectionner le noyau `python3` fourni par l'environnement.

### C# (`.net-csharp`)

Avec Jupyter installé comme ci-dessus, préparer le SDK .NET et .NET Interactive en suivant la [procédure du dépôt](../../../docs/reference/kernels-runtime.md). Après l'installation de l'outil, enregistrer ses noyaux et vérifier que `.net-csharp` figure dans la liste :

```bash
dotnet interactive jupyter install
jupyter kernelspec list
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb
```

Sélectionner le noyau `.net-csharp` dans JupyterLab, puis exécuter les cellules dans l'ordre. Voir aussi les [commandes communes](../../../docs/reference/common-commands.md).

## Statut et gouvernance

- Un carnet ne se déclare livré qu'exécuté de bout en bout, avec ses sorties réelles committées.
- Les totaux de la série et du dépôt appartiennent à la régénération automatique du catalogue ; ce README ne les recopie pas.
- La spécification définitive de la série attend les réponses de la maîtrise d'ouvrage au canevas de cadrage de [#29888](https://github.com/jsboige/CoursIA/issues/29888) ; ce pilote est livré pour examen, pas comme une série achevée.
- Les conseils juridiques ne relèvent pas de cette série : elle enseigne la formalisation et le contrôle des règles, et le carnet le dit dès sa première cellule.

[Retour aux notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
