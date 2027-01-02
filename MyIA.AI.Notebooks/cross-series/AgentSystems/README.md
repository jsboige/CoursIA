# AgentSystems — systèmes d'agents composables

[↑ Projets transversaux](../README.md) · [Tous les carnets](../../README.md) · [Évaluer avant de livrer →](../Evaluation-Livraison/README.md)

Cette série construit et évalue des systèmes d'agents composables, de la perception à l'action. Elle étudie les interfaces entre composants, les garde-fous d'exécution, la valeur d'une observation, la comparaison de décideurs ou de harnais, et la révision d'une décision devenue fausse. Les carnets 01 et 02 existent en Python, C# et Rust ; les autres sont en Python.

La boucle étudiée sépare perception, représentation, inférence, décision, vérification, exécution et observation. Un décideur déterministe ou un modèle peut prendre place derrière une interface, tandis que les vérifications du système restent explicites.

Le premier fichier de ventes a demandé du travail. Il a fallu reconnaître un tableau, décider de le séparer en colonnes, puis choisir comment traiter chacune d'elles. Un autre fichier arrive. Ses chiffres ont changé, sa forme vous est familière. Faut-il reprendre toute l'analyse ?

En réutilisant ses décisions, un agent peut traiter le second fichier sans consulter une seule fois le mécanisme qui les a produites. Il peut aussi reproduire, avec une grande efficacité, un choix devenu coûteux. Toute la difficulté est de savoir **ce qui doit rester vrai pour qu'une décision soit réutilisable**.

Cette série s'adresse aux lecteurs qui connaissent les classes et les interfaces dans un langage de programmation. Elle part d'une règle déterministe. Vous apprendrez à isoler la partie qui décide, à contrôler le plan obtenu et à mesurer ce que change le remplacement d'un composant. Les probabilités conditionnelles sont utiles pour étudier le prix d'une observation au deuxième palier.

## Objectifs d'apprentissage

À l'issue de la série, vous pourrez :

1. Décrire la boucle perception → action comme un squelette réutilisable.
2. Remplacer un décideur derrière une interface et comparer les coûts et les décisions obtenus.
3. Vérifier la couverture d'un plan et limiter une recherche qui ne converge pas.
4. Mesurer l'amortissement d'une politique découverte puis rejouée sans nouvelle inférence.
5. Calculer la valeur attendue d'une observation et la comparer à son coût avant de la demander.
6. Détecter qu'une décision rejouée ne convient plus, réviser la croyance qui la justifiait et retirer ce qui en dépendait.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) en fonction de la question qui vous intéresse.

- **Construire un premier agent.** Commencez par 01 et 02 dans la langue de votre choix. Ces expériences se jouent sans service de modèles.
- **Comparer des stratégies.** Après 01, passez à 03 pour remplacer le décideur tout en gardant les mêmes fichiers et les mêmes opérations.
- **Étudier les erreurs d'un modèle.** Le 04 fait l'expérience inverse. Le modèle reste le même, les programmes qui organisent ses appels changent. Les traces enregistrées permettent de mener l'enquête sans lancer le service.
- **Se remettre d'une erreur apprise.** Après 01, passez à 05. Un agent y découvre que sa meilleure habitude ne vaut plus, et doit décider ce qu'il garde. Aucun service n'est nécessaire.

## Parcours principal — De la découverte à l'expérimentation

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | De la perception à l'action · [Python](AgentSystems-01-Perception-Vers-Action-Python.ipynb) · [C#](AgentSystems-01-Perception-Vers-Action-CSharp.ipynb) · [Rust](AgentSystems-01-Perception-Vers-Action-Rust.ipynb) | Décomposer une entrée, vérifier qu'aucun fragment n'est oublié et réutiliser les décisions déjà prises. | Découverte | [Le plan incomplet](#autour-de-01--le-plan-incomplet) |
| 02 | La valeur d'une observation · [Python](AgentSystems-02-Perception-Active-Valeur-Information-Python.ipynb) · [C#](AgentSystems-02-Perception-Active-Valeur-Information-CSharp.ipynb) · [Rust](AgentSystems-02-Perception-Active-Valeur-Information-Rust.ipynb) | Calculer ce qu'une information peut faire gagner avant de payer pour l'obtenir. | Licence | [Le prix d'un renseignement](#autour-de-02--le-prix-dun-renseignement) |
| 03 | [Trois décideurs sur le même corpus](AgentSystems-03-Trois-Cerveaux-Meme-Banc-Python.ipynb) | Comparer la place occupée, les appels au modèle et la reconstruction des fichiers. | Licence avancée | [Une mauvaise généralisation](#autour-de-03--une-mauvaise-généralisation) |
| 04 | [Un modèle et trois façons de guider ses appels](AgentSystems-04-Un-Modele-Trois-Harnais-Python.ipynb) | Lire la trace d'un appel d'outil, diagnostiquer une erreur et évaluer le coût d'une tentative de réparation. | Recherche | [Les limites d'une reprise](#autour-de-04--les-limites-dune-reprise) |
| 05 | [Reprise et révision d'une décision rejouée](AgentSystems-05-Reprise-Revision-Decision-Rejouee-Python.ipynb) | Constater qu'une recette rejouée ne convient plus, restreindre la croyance fautive, puis réparer le plan ou déclarer l'impossibilité. | Licence avancée | [La recette qui ne vaut plus](#autour-de-05--la-recette-qui-ne-vaut-plus) |
| 06 | [Trois agents, une seule source](AgentSystems-06-Accord-Sources-Python.ipynb) | Comparer à prix égal quatre politiques de lecture et mesurer l'effet d'une panne commune. | Licence | [L'accord et ses sources](#autour-de-06--laccord-et-ses-sources) |

### Progression, prérequis et exercices

Le carnet 01 pose la boucle, ses interfaces et la *safety bound* qui arrête une découverte divergente. Le 02 y ajoute le choix des observations : leur valeur attendue d'information (EVOI) est la baisse moyenne du risque bayésien ; l'agent observe si l'EVOI dépasse le coût. Le 03 reprend l'interface `Cerveau` et le catalogue du 01 pour comparer trois décideurs, dont une cascade hybride, et produire un verdict qui nomme le gagnant et son coût. Le 04 reprend la boucle du 01 pour comparer des harnais, dont un harnais minimal Semantic Kernel. Le 05 reprend le catalogue du 01 et le confie à un système de maintien de vérité (JTMS), pour savoir quoi retirer quand une décision apprise échoue. Les versions d'un même carnet 01 ou 02 portent chacune le parcours complet et ses exercices.

- **01** : environ 1 h 30 ; connaissance des classes et du polymorphisme. Les exercices proposent notamment d'étendre la perception, d'écrire une opération inversible et de brancher un autre décideur.
- **02** : après le 01 ; les exercices et la bibliographie du carnet approfondissent la valeur de l'information.
- **03** : après le 01 ; environ 2 h. Les exercices explorent notamment une clé de catalogue plus fine et le routage par forme.
- **04** : après le 01 ; environ 1 h 30. Les exercices invitent à lire les divergences entre harnais, ajouter une calculatrice et mesurer la stabilité d'un verdict sur plusieurs graines.
- **05** : après le 01 ; environ 1 h 45 ; le 02 aide pour la section sur l'observation supplémentaire. Les exercices proposent d'écrire une opération qui respecte les fins de ligne, de mesurer ce que coûte un contrôle au hasard et de distinguer un trait d'une cause.

## Approfondissements — Licence et recherche

- **02b — [Perception active à deux étapes](AgentSystems-02b-Perception-Active-Deux-Etapes-Python.ipynb)** : après le 02, comparez une règle myope et une politique qui tient compte de la possibilité d'acheter une seconde lecture. Vérifiez le coût de chaque politique sur toutes les branches, puis ramenez le budget à une seule lecture pour isoler l'effet de l'horizon.

### Autour de 01 — Le plan incomplet

Un agent perçoit un segment, lui attribue une forme et consulte son catalogue. Quand il rencontre une forme inconnue, il pose la question à un composant nommé `Cerveau`. Celui-ci peut proposer de traiter directement le segment ou de le découper. Chaque morceau produit réclame à son tour une décision. Le plan conserve la recette qui permettra de reconstruire l'entrée.

La découverte sur le premier corpus demande 13 inférences. Au passage suivant, la forme `csv` suffit pour retrouver la découpe en colonnes. Le compteur d'inférences reste à zéro. Vous pouvez maintenant éprouver ce gain de deux façons.

1. Retirez le traitement final d'un fragment. La vérification de couverture désigne le morceau oublié et refuse le plan avant son exécution.
2. Faites proposer au décideur une nouvelle découpe à chaque appel. Le budget interrompt l'expérience après huit inférences, avec un fragment encore en attente.

Ces contrôles répondent à deux questions distinctes. Le travail est-il complet ? La recherche d'une solution finira-t-elle par s'arrêter ? Pour savoir si la recette choisie est **bonne**, il faut encore convenir d'une mesure.

### Autour de 02 — Le prix d'un renseignement

Une équipe hésite à lancer une campagne. Une campagne défavorable lui ferait perdre 100. Renoncer à une bonne campagne lui coûterait 30. Si `q` est la probabilité d'une campagne défavorable, les pertes attendues sont `100 × q` pour le lancement et `30 × (1 − q)` pour le renoncement. Au départ, `q = 0,40`. Les pertes valent 40 et 18. Le choix le moins coûteux consiste à renoncer.

Pour savoir si un test de marché mérite son prix, imaginez chaque réponse possible du test. Recalculez la meilleure décision dans chaque cas, puis faites la moyenne des pertes correspondantes en tenant compte des probabilités des réponses. La réduction attendue de la perte vaut 10,40. Le test coûte 10. Sa valeur nette est donc de 0,40.

Le carnet déroule ensuite le scénario où chaque observation prend sa valeur la plus probable. Le test est favorable. L'agent décide de lancer la campagne après avoir dépensé 10. La politique qui achète aussi l'analyse concurrentielle arrive à la même décision pour 20. Le gain de 10 décrit **ce scénario**. La valeur de 0,40 répond à la question que l'on pouvait poser **avant de connaître le résultat**.

Pour l'exercice du seuil, revenez aux deux pertes. Le lancement est préférable en dessous de `30/130`. La consigne de l'exercice Rust inverse les actions de part et d'autre du seuil. Vérifiez aussi l'analyse concurrentielle avant et après le test favorable. Sa valeur d'information est nulle dans les deux cas.

### Autour de 03 — Une mauvaise généralisation

Le banc d'essai fournit les mêmes données synthétiques à une règle déterministe, à une stratégie hybride et à un modèle de langue. Chacun choisit les opérations à appliquer et construit son propre catalogue. Le banc additionne le volume des données produites, de la recette et du dictionnaire éventuel. Il vérifie ensuite chaque fichier reconstruit.

| Décideur | Volume obtenu | Appels au modèle comptés | Décisions rejouées |
|---|---:|---:|---:|
| Règles déterministes | 66 006 octets | 0 | 57,1 % |
| Stratégie hybride | 85 449 octets | 6 | 47,4 % |
| Modèle de langue | 65 199 octets | 8 | 50,0 % |

Le banc suit aussi, pour chaque décideur, l'issue de l'invariant de couverture : chaque segment original doit recevoir un traitement final. Cette quatrième mesure est distincte de la restitution à l'identique, que réussissent les trois passages. Pour expliquer le volume plus élevé de la stratégie hybride, suivez la première décision qu'elle réutilise à mauvais escient. Elle a appris à conserver tel quel un segment binaire aléatoire avec l'opération `store`. Sa clé de catalogue range ensuite un fichier mixte sous la même étiquette. L'agent économise une consultation et perd l'occasion de compresser des données qui s'y prêtaient.

Le modèle de langue économise 807 octets par rapport aux règles. Ce classement ne vaut qu'entre ces trois décideurs. Sur le même corpus, [Compression-07b](../../SciencesCalcul/Informatique/Compression/Compression-07b-Triage-LLM-Semantic-Kernel-Python.ipynb) compresse les huit fichiers d'un seul bloc avec `lzma` en 64 888 octets, soit moins que les trois passages et sans aucun appel. Ce total ne contient pas la table des noms et des longueurs qu'il faudrait pour séparer à nouveau les fichiers, mais elle est trop petite pour combler l'écart de 311 octets avec le modèle de langue.

Pour décider si ces octets valent huit appels, il faudrait chiffrer le calcul lui-même. Le compteur suit les consultations de haut niveau pendant le banc. La sonde de démarrage et les éventuels échanges internes du connecteur restent hors de ce total.

### Autour de 04 — Les limites d'une reprise

Le décor change. Une boutique simulée possède des commandes que l'on peut consulter avec des outils. Le programme qui organise le dialogue, choisit les appels autorisés et réagit à leurs résultats s'appelle ici le *harnais*. Le banc soumet les mêmes tâches au même modèle, d'abord seul, puis avec différentes façons d'organiser son travail.

| Condition | Tâches réussies sur huit | Jetons comptés |
|---|---:|---:|
| Modèle seul | 0 | 1 267 |
| Accès minimal aux outils | 3 | 8 073 |
| Boucle avec budget et reprises | 6 | 13 960 |
| Plan, exécution, inspection et réécriture | 5 | 7 175 |

La colonne des jetons reprend les compteurs d'usage fournis par le serveur. Dans la première condition, le modèle est privé à la fois des outils et des consignes qui en encadrent l'emploi. On ne peut donc pas isoler le seul effet de l'accès aux outils par comparaison avec cette ligne.

Dans cet essai, la boucle avec reprises réussit une tâche de plus que la planification, pour presque deux fois autant de jetons. Lisez maintenant une trace où l'agent doit agréger des commandes. Avant de vérifier l'addition, vérifiez **quelles commandes ont été retenues**. Une calculatrice irréprochable pourrait encore donner le mauvais total.

Une autre épreuve fait renvoyer à un outil une valeur plausible mais fausse. Les trois programmes qui ont accès à cet outil l'acceptent. Une erreur explicite peut déclencher une nouvelle tentative. Pour détecter une réponse fausse qui a toutes les apparences d'un succès, quelle seconde source d'information faudrait-il consulter ?

### Autour de 05 — La recette qui ne vaut plus

Une livraison de six fichiers revient le lendemain. Un seul a changé : la table des ventes, exportée cette fois avec des fins de ligne Windows. L'agent y reconnaît la forme `csv`, rejoue la découpe apprise la veille et produit une archive sans la moindre erreur. La table reconstruite n'a pourtant plus les mêmes octets.

Repartir de zéro ne suffit pas à corriger cela. Consulté à neuf, le même décideur propose la même découpe. Il faut un **témoin** : appliquer la recette, l'inverser, comparer les octets. Une fois l'échec constaté, l'agent demande à un autre fichier `csv` si la recette y tient toujours. La croyance « cette forme appelle cette recette » se restreint alors aux tables dont les lignes finissent comme celle-là.

| Second lot | Inférences | Fichiers rendus | Volume annoncé | Volume réel |
|---|---:|---:|---:|---:|
| Rejeu sans témoin | 0 | 5 sur 6 | 2 535 | 2 535 |
| Reprise, sans retirer ce qui dépendait de la croyance | 1 | 6 sur 6 | 2 535 | 3 793 |
| Reprise, avec retrait des dépendances | 1 | 6 sur 6 | 2 759 | 2 759 |
| Remise à zéro, avec témoins | 9 | 6 sur 6 | 2 759 | 2 759 |

Regardez la deuxième ligne. Tous les fichiers sont rendus et la vérification de couverture du 01 passe. L'archive garde pourtant des fragments dont plus rien ne dépend, et le total annoncé date d'avant la révision. Que se passe-t-il si l'on demande ensuite à l'agent de tenir dans 2 700 octets ? Il répond que c'est fait. Celui qui a propagé la rétractation échange des recettes jusqu'à y parvenir ; à 2 600 octets, il déclare l'impossibilité et donne la meilleure valeur atteignable.

Le carnet confronte enfin ses résultats à des prévisions publiées avant le calcul. Deux sont démenties. Avant d'ouvrir la section 12, essayez de deviner lesquelles.

### Autour de 06 — L'accord et ses sources

Trois agents consultent le même cache de stock : leur unanimité ne corrige pas une erreur commune. Le [carnet 06](AgentSystems-06-Accord-Sources-Python.ipynb) compare quatre politiques à prix égal, dont une troisième lecture uniquement en cas de désaccord. Il fait varier la probabilité d'une panne commune et confronte fréquence et fiabilité de l'unanimité. Les coûts et l'indépendance sont des hypothèses explicites ; aucun appel à un modèle de langage n'est simulé comme réel.

## Installation — Pratique

- **01 et 02.** Choisissez Python 3.10 ou plus avec `python3`, C# avec .NET Interactive et `.net-csharp`, ou Rust avec le noyau `rust`. Les versions Python et Rust utilisent la bibliothèque standard de leur langage.
- **03.** Prévoyez Python, `semantic-kernel` et `openai`. Le carnet attend le modèle `swift-1.5-27b` sur le service vLLM déclaré par `VLLM_BASE_URL` dans la [configuration GenAI](../../GenAI/.env.example), avec les droits d'accès nécessaires. La sonde initiale vérifie le service. Conservez les données synthétiques pour l'essai, car des extraits de segments sont transmis au modèle.
- **04.** Ajoutez `httpx` et `matplotlib`. La capture utilise `qwen2.5:7b` sur Ollama à l'adresse `http://localhost:11434/v1`. Les variables `OLLAMA_BASE` et `OLLAMA_MODEL` permettent de changer la destination et le modèle. Le client emploie une clé factice adaptée au service local. Une API authentifiée demanderait aussi de modifier la configuration du client.
- **05.** Python 3.10 ou plus et `matplotlib` pour la figure. Le carnet charge les primitives du 01 et le module `truth_maintenance.py` de la série ICT : lancez-le depuis son dossier, dans un clone complet du dépôt.
- **06.** Python 3.10 ou plus et `matplotlib` pour la figure ; aucun service de modèles n'est nécessaire pour le modèle fini.

### Jumeaux C# et Rust

Les carnets 01 et 02 suivent le même plan en Python, C# et Rust ; le premier portage Rust ajoute une section sur les particularités du langage. Les carnets 02b, 03, 04 et 05 sont disponibles en Python seulement. Le 03 s'appuie sur le connecteur Semantic Kernel de Compression-07b ; son portage demanderait un harnais équivalent.

Les sorties Rust sont comparées à la référence Python à l'aide du [registre de conformité différentielle](../../../scripts/notebook_tools/rust_conformance.d/). Commencez par vérifier qu'on récupère les octets d'origine. En C#, Brotli prend la place de LZMA pour le traitement binaire. En Rust, le flux zlib stocke les données sans compression et l'opération nommée `lzma` les recopie. Ces variantes peuvent toutes réussir l'aller-retour. Pour comparer des taux de compression, il faudrait d'abord rendre les traitements équivalents.

## Pour aller plus loin — Recherche

Essayez d'enrichir la clé du catalogue avec une caractéristique qui distingue le fichier mixte du binaire aléatoire. Avant de relancer le banc, écrivez ce qui vous ferait adopter cette clé. Combien d'octets doit-elle économiser ? Combien de consultations supplémentaires êtes-vous prêt à payer ? Reprenez la même démarche pour comparer les harnais sur plusieurs tirages. Le [protocole d'évaluation](../Evaluation-Livraison/README.md) montre comment arrêter les critères avant de lire les résultats.

Vous pouvez aussi extraire les primitives de 01 dans un module et les réutiliser sur une autre tâche, comme proposé dans l'[EPIC #26930](https://github.com/jsboige/CoursIA/issues/26930). La difficulté consiste à décider quelles vérifications restent valables lorsque l'on remplace les segments de fichiers par des objets d'un autre domaine.

## Position dans les séries

Ce projet présente une méthode transversale : il assemble perception, raisonnement symbolique, recherche et rejeu d'une politique, plutôt que de traiter un seul domaine métier. Ce projet mobilise les séries Search, SymbolicAI, GenAI, ML et Compression. Il s'appuie notamment sur les primitives de Compression-07b et se distingue des études de cas centrées sur un domaine et des autres projets transversaux.

## Ressources

- [Un maintien de vérité construit pas à pas](../../SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS/Argumentation-06-JTMS-Python.ipynb), le mécanisme que le 05 réutilise
- [La sélection des opérations dans Compression-07b](../../SciencesCalcul/Informatique/Compression/Compression-07b-Triage-LLM-Semantic-Kernel-Python.ipynb)
- [Les comparaisons entre sorties Python et Rust](../../../scripts/notebook_tools/rust_conformance.d/)
- [Les projets transversaux](../README.md), dont [l'appariement de profils](../matching-cv/) et [la description d'un système par ses métadonnées](../socle-metadata-driven/)
- [Les études de cas par domaine](../../CaseStudies/)
