# Vibe Coding — Que reste-t-il du travail quand on ferme la conversation ?

<!-- CATALOG-STATUS
series: GenAI-Vibe-Coding
pedagogical_count: 7
breakdown: Vibe-Coding=7
maturity: BETA=7
-->

[↑ IA générative](../README.md) · [Première conversation dans VS Code](Roo-Code/01-decouverte/README.md) · [Premier projet en ligne de commande](Claude-Code/01-decouverte/README.md)

Imaginez la demande suivante. « Peux-tu ajouter au rapport le chiffre des ventes de janvier et un formulaire pour l’envoyer par courriel ? » L’assistant écrit le programme. Le montant affiché est celui que vous attendiez. Vous renseignez votre adresse, le formulaire l’accepte. La démonstration a duré moins longtemps que la préparation de votre demande.

Le lendemain, une collègue veut adapter le rapport au mois de février. Elle a le programme, les données et le compte rendu de la séance. **Que lui avez-vous laissé pour qu’elle puisse changer le mois sans avoir à vous croire sur parole ?**

Le *vibe coding* commence par la possibilité de décrire un logiciel dans la langue de son utilisateur et de l’essayer presque aussitôt. Ce raccourci donne le temps de faire quelque chose de précieux. Pendant que l’assistant prépare une solution, vous pouvez imaginer une situation dans laquelle elle aurait toutes les apparences de la réussite et produirait pourtant une erreur.

Pour construire cette séance, nous rapprocherons deux ateliers indépendants. Chez Roo Code, deux calculs donnent exactement **71 500 €**. Dans le projet fourni avec Claude Code, la fonction que nous pourrions réutiliser pour notre formulaire accepte une adresse que nous avions décidé de refuser. Vous pouvez faire les deux découvertes en ouvrant des fichiers, sans compte ni modèle.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour essayer**, [changez une vente et une adresse](#un-rapport-pour-février). Une personne prépare la démonstration, l’autre choisit ce qu’elle va changer.
- **Pour développer**, retrouvez [le modèle qui a répondu](#le-trajet-dune-question) et [la règle qui a cessé de signaler une erreur](#quand-le-compilateur-se-tait). Les carnets ont conservé les résultats de ces expériences.
- **Pour travailler à plusieurs**, [reprenez une tâche interrompue](#la-relève). Il faudra décider qui a le droit de la poursuivre et comment le suivant retrouvera le résultat.
- **Pour étudier le travail collectif**, ouvrez [deux images du dépôt à la même date](#deux-images-pour-une-même-date). Elles donnent des mesures différentes. L’enquête peut commencer par ces images.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Roo Code](Roo-Code/README.md) | Passer d’une conversation sur un document à une tâche dont un collègue peut refaire le calcul. | Découverte | [Les ventes](#un-rapport-pour-février) |
| 02 | [Claude Code](Claude-Code/README.md) | Lire un projet, proposer une correction, conserver un test et organiser la revue du changement. | Programmation | [Le formulaire](#un-rapport-pour-février) |
| 03 | [Claudish](Claudish/README.md) | Suivre une demande depuis le client Python jusqu’au service qui choisit le moteur de génération. | Licence | [La réponse attendue](#le-trajet-dune-question) |
| 04 | [Analyseurs Roslyn](analyzers/README.md) | Examiner ce que le compilateur C# sait de l’expression qu’un assistant vient d’écrire. | Licence et master | [La correction proposée](#quand-le-compilateur-se-tait) |
| 05 | [Claw Systems](Claw-Systems/README.md) | Organiser le travail d’un agent qui peut recevoir des messages et agir entre deux visites de son utilisateur. | Systèmes distribués | [La reprise du travail](#la-relève) |

## Approfondissements — Licence et recherche

### Un rapport pour février

Donnez à votre binôme le [fichier mensuel](Roo-Code/03-assistant-pro/analyse-donnees/exemple-dataset.csv) et le [fichier trimestriel](Roo-Code/Corrections/03-assistant-pro/demo-1-analyse/ressources/exemple-donnees-ventes.csv). Demandez-lui de reproduire le montant de janvier 2024 pour le mobilier et l’électronique dans le Nord, le Sud, l’Est et l’Ouest. Le périmètre importe. Le fichier mensuel comprend aussi des ventes dans le Centre et le Nord-Est. Quand il vous donne le bon chiffre, demandez-lui de vous montrer **une ligne qui a contribué au résultat**.

Dans le premier fichier, vous pouvez désigner la vente de mobilier du Nord en janvier. Augmentez-la d’un euro dans une copie. La somme des ventes de mobilier et d’électronique des quatre régions passe à 71 501 €. Dans l’autre fichier, les valeurs centrales de la colonne `Ventes` restent 70 000 € et 73 000 €. Leur moyenne donne toujours 71 500 €. Votre binôme avait-il calculé le total d’un mois ou la médiane d’une série de ventes trimestrielles ?

Laissez maintenant la copie de côté. En février, sur le même périmètre que celui de janvier, le total attendu est de 74 800 €. Une bonne façon de préparer le prochain rapport consiste à enregistrer ensemble le fichier source, les choix de lignes et le calcul qui permet de retrouver les deux mois. Suivez ce document depuis [la répartition des tâches](Roo-Code/02-orchestration-taches/README.md) jusqu’à [la préparation du support](Roo-Code/04-creation-contenu/README.md). À quel moment le nom du fichier risque-t-il de se perdre ?

Pour construire le formulaire, commencez par appeler directement [`validate_email`](Claude-Code/01-decouverte/demo-2-references-contexte/ressources/projet-exemple/src/utils.py). Le programme principal des fiches s’arrête à l’import du module manquant `models.user`. Vous pouvez tester cette fonction séparément. Pour cet exercice, convenez que `a@b.c` doit passer et que `a@b.` doit être refusé. La fonction accepte les deux. Dans [l’atelier Claude Code](Claude-Code/README.md), on peut déjà avoir exécuté toutes les instructions de la fonction quand on ajoute le test qui révèle l’erreur. Le taux de couverture reste alors à 100 % et la suite de tests passe au rouge.

Essayez à présent d’inverser les rôles. Donnez à l’assistant le programme et la règle. Gardez pour vous un exemple qui les départage. Lisez [sa proposition de modification](Claude-Code/03-assistant-developpeur/README.md), exécutez le test sur les deux versions, puis [documentez le comportement retenu](Claude-Code/04-creation-code/README.md). Si une autre personne peut reproduire l’échec sur l’ancienne version et la réussite sur la nouvelle, vous lui avez transmis une décision sur le produit.

### Le trajet d’une question

Supposons que deux assistants aient proposé la même correction. Avez-vous recueilli deux avis indépendants ? Ouvrez [le carnet Claudish](Claudish/notebooks/Vibe-01-claude-code-via-claudish-Python.ipynb). Le client connaît six noms de modèles. Le service consulté en annonce cinq. Quelle réponse attribuer à chacun ? Dans la séance enregistrée, la demande de génération s’arrête faute de configuration d’accès. Le catalogue est bien parvenu au client. La question attend toujours sa réponse.

Le [guide du proxy](Claudish/docs/Claudish-Proxy.md) explique comment un nom demandé peut conduire à un autre moteur si le premier devient indisponible. Selon l’interface, l’indication du remplacement voyage dans le texte ou dans un en-tête HTTP. Un programme qui n’archive que le texte risque d’effacer cette distinction. Les [tests du client](Claudish/notebooks/helpers/) permettent d’étudier la réception des messages sur des réponses simulées.

Pour comparer les avis, gardez la question, la révision du projet et les tests identiques. Notez le modèle demandé, les indications disponibles sur le moteur effectif et les éventuels remplacements. Si l’un des assistants a lu la proposition de l’autre, ajoutez-le au compte rendu. Vous venez de comparer une première lecture et une révision.

### Quand le compilateur se tait

Dans le [carnet C#](analyzers/Vibe-01-Roslyn-Code-Guardrails-CSharp.ipynb), cherchez `Process.Start`. Vous trouverez deux appels. Un seul reçoit un avertissement. Roslyn peut établir la valeur constante du premier argument dans un cas. Dans l’autre, il faudra attendre l’exécution pour connaître la valeur de `userCmd`. L’analyseur attire l’attention du lecteur sur cette différence. Il lui reste à examiner si la commande est autorisée.

Regardez ensuite ce que devient la requête SQL après la correction proposée. L’interpolation remplace la concaténation. L’avertissement disparaît, mais la valeur rejoint encore le texte de la requête. Pour vérifier le paramétrage, demandez à voir séparément le texte transmis et la valeur liée à la commande. Le [projet d’analyseur](analyzers/AgentSafetyAnalyzer/) et ses [tests](analyzers/AgentSafetyAnalyzer.Tests/) permettent de remonter du signal à la règle exacte qui l’a produit, puis de recompiler le code transformé.

### La relève

Le formulaire est corrigé. Une demande arrive par message vocal pendant votre absence. « Renvoie le rapport de février. » Le destinataire a-t-il déjà reçu une première copie ? Faut-il le renvoyer à la même adresse ? Le coût d’une mauvaise interprétation change dès qu’un agent peut agir pendant que personne ne regarde l’écran.

Suivez le trajet du message dans [NanoClaw](Claw-Systems/docs/02-NanoClaw-Architecture.md), de la [transcription](Claw-Systems/docs/04-ASR-Integration.md) à la proposition d’action. Le récit [Tout est message](Claw-Systems/docs/M1-tout-est-message.md) explique pourquoi le service et ses agents échangent par messages et comment ils se répartissent les écritures. Dans l’architecture décrite, chaque fichier SQLite a un seul écrivain. Cette règle évite des écritures concurrentes. Que se passe-t-il si le même ordre arrive deux fois ?

Le cas d’[Hermes](Claw-Systems/docs/05-Hermes-Architecture.md) sépare le rôle de passerelle et celui de [coordination](Claw-Systems/docs/07-Hermes-Cluster-Coordinator-Role.md). On peut lire l’état d’un autre projet et prévenir son responsable avec des droits très limités. Le récit des origines d’OpenClaw, dans [Claw Systems](Claw-Systems/README.md), pose la question du point de vue de la personne qui supervise ces services. À quel moment souhaite-t-elle être interrompue ?

Pour jouer la scène, travaillez avec des messages fictifs sur papier. Une personne reçoit la demande, une autre prépare le rapport, une troisième autorise ou suspend l’envoi. Interrompez la partie après la préparation. Confiez les notes à un nouveau groupe. Peut-il distinguer un ordre reçu, un document prêt, un envoi autorisé et un envoi confirmé ? Comparez son choix aux [mécanismes de coordination](Claw-Systems/docs/08-Multi-Bot-Coordination.md) et aux [incidents décrits par les opérateurs](Claw-Systems/docs/09-Patterns-Anti-Patterns.md).

### La mémoire du groupe

Dans [l’organisation décrite pour CoursIA](docs/CLUSTER-ORCHESTRATION.md), des agents travaillent sur des machines différentes. Un coordinateur répartit les travaux, relit les propositions et décide de leur intégration. Un message direct permet de confier une tâche à quelqu’un. Un tableau partagé permet à ceux qui arrivent plus tard de retrouver l’engagement. Une révision Git désigne les fichiers précis sur lesquels un test a été exécuté.

Demandez à un agent de retrouver « le rapport corrigé ». Une recherche sémantique peut très bien ramener le compte rendu qui commentait encore la mauvaise version. Ouvrez [RAG et mémoire sémantique](../RAG-et-Memoire-Semantique/README.md) pour étudier comment les textes sont découpés, indexés dans Qdrant et retrouvés par similarité. Revenez ensuite à la révision citée et rejouez le test. Même une excellente correspondance entre la question et le texte laisse ouverte la question de sa date.

<details>
<summary>Retrouver les outils de coordination derrière un échange</summary>

Le protocole MCP (*Model Context Protocol*) permet au client de découvrir les outils que lui offre un serveur et de connaître leurs arguments. Dans [le catalogue de référence](https://github.com/jsboige/roo-extensions/blob/main/docs/harness/HARNESS-OVERVIEW.md), `roo-state-manager` réunit plusieurs actions derrière un même outil. Pour lire un tableau de bord, cherchez `roosync_dashboard` et consultez la valeur `read` du paramètre `action`. Un client qui compose un nom d’outil en ajoutant le verbe au nom du tableau risque d’appeler un outil inexistant.

| Question à la reprise | Outils décrits dans le catalogue |
|---|---|
| Qui a reçu la tâche et qui est encore disponible ? | `roosync_dashboard` pour les vues globale, par machine et par projet, `roosync_messages` pour les échanges directs et `roosync_inventory` pour l’état des machines. |
| Les deux postes ont-ils la même configuration ? | `roosync_config`, `roosync_baseline` et `roosync_compare_config` pour recueillir les réglages, retrouver une référence et examiner un écart. |
| Où retrouver le code et la décision ? | `codebase_search` pour le code, `roosync_search` et `conversation_browser` pour les échanges, `roosync_indexing` pour les index. |
| Que reste-t-il à examiner en cas de panne ? | `roosync_diagnose`, `roosync_mcp_management`, `roosync_storage_management` et `read_vscode_logs` pour l’environnement, les serveurs, le stockage et les journaux. `export_data` permet de conserver une trace à relire avant partage. |

Les tâches spécialisées ont leurs propres serveurs. `jupyter-papermill` peut exécuter un carnet avec des paramètres imposés. `qc-mcp-lite` suit une compilation et une simulation distante de stratégie. `sk-agent` donne accès à des agents locaux capables, entre autres, d’examiner une image. Avant de prévoir une séance, consultez les schémas que publie le serveur disponible et les droits associés. Une installation peut n’offrir qu’une partie de ce catalogue.

La [description des serveurs MCP](../../../docs/reference/architecture_mcp_roo.md) précise comment ils démarrent. La [carte des espaces](docs/CARTE-ESPACES.md) et [l’inventaire des machines](docs/ROSTER-MACHINES.md) sont des études datées. Pour établir qu’un service est joignable aujourd’hui, il faut une observation récente.

</details>

## Installation — Choisir une expérience

Un tableur, un éditeur et les sorties enregistrées des carnets suffisent pour la lecture. Pour exécuter une expérience, ne préparez que l’environnement dont vous avez besoin.

| Expérience | Préparation et premier contrôle |
|---|---|
| Dialoguer dans l’éditeur | Suivez [l’installation de Roo Code](Roo-Code/docs/INSTALLATION-ROO.md) dans VS Code. Ouvrez un dossier d’essai, choisissez un modèle accessible et vérifiez les opérations qu’il peut lancer sans demander. |
| Travailler dans un terminal | Suivez [l’installation native de Claude Code](Claude-Code/docs/INSTALLATION-CLAUDE-CODE.md), ouvrez un nouveau terminal et vérifiez `claude --version`. Node.js sert à la variante npm. L’extension VS Code offre une autre entrée. |
| Relire des appels ou essayer le routage | Ouvrez les [carnets Claude Code](Claude-Code/notebooks/README.md) dans Jupyter avec Python. Seuls Vibe-01 et Vibe-02 transmettent leur réglage de simulation au module de commande. Les suivants démarrent en mode réel dans un noyau neuf. Pour éviter tout appel, lisez les sorties enregistrées. Pour les tests de Claudish, prévoyez `httpx` et `pytest`. |
| Examiner du C# | Le carnet utilise .NET Interactive et NuGet. Le [projet d’essai](analyzers/README.md) détaille les commandes de compilation et les prérequis .NET des tests. |
| Faire vivre un service | Commencez par le [déploiement de NanoClaw](Claw-Systems/docs/03-NanoClaw-Deploy.md) ou celui [d’Hermes](Claw-Systems/docs/06-Hermes-Deploy-s6-Overlay.md). Les configurations Docker, les accès à la messagerie et le routage des modèles diffèrent. Fixez la limite de dépense et le moyen d’arrêter le service avant de le lancer. |

Le [guide OpenRouter](Claude-Code/docs/OPENROUTER_SETUP.md) décrit une connexion directe de Claude Code à `https://openrouter.ai/api`. Claudish sert à étudier un autre choix d’architecture. Si le service refuse l’accès, vérifiez l’adresse, le mode d’authentification et la présence de la clé dans le processus concerné sans en afficher la valeur. Gardez les clés, les documents personnels et les journaux bruts hors des supports partagés.

Pour une séance collective, partez de copies neuves. Les scripts PowerShell de [Roo Code](Roo-Code/Scripts/prepare-workspaces.ps1) et de [Claude Code](Claude-Code/Scripts/prepare-workspaces.ps1) peuvent remplacer des travaux existants. Dans le second, accepter le remplacement peut supprimer tout l’espace du participant même si vous n’avez sélectionné qu’un atelier. Conservez une copie indépendante.

## Pour aller plus loin — Recherche

### Deux images pour une même date

Le groupe a terminé le rapport. Vous aimeriez savoir comment ses membres se sont réparti le travail. Git conserve les modifications apportées aux fichiers et [Gource](https://gource.io/) sait en faire un film. Avant de vous fier à l’impression d’activité que produit l’animation, essayez de résoudre cette petite énigme sur l’historique de CoursIA.

| À la seconde 172 | À la fin du film |
|---|---|
| ![Le 26 novembre 2026 à 14 h 46 min 43 s, plusieurs noms jalonnent une branche qui descend à droite](assets/gource/12-2026-11-trame-172s-v5-noms.jpg) | ![Au même instant Git, la caméra s’est stabilisée et les noms se sont estompés](assets/gource/11-2026-11-trame-finale-v5.jpg) |

Ouvrez les deux images en grand. Le bandeau marque dans les deux cas le 26 novembre 2026 à 14 h 46 min 43 s. La première donne envie de suivre la longue branche qui descend sur la droite. On y reconnaît des fragments de noms, dont `notebook_tools`. Dans la seconde, la forme de l’arbre ressort mieux. **Quelle part de l’image occupe le dessin ?**

Avec Python et Pillow, lancez depuis le répertoire de ce README la mesure sur les JPEG de la variante v5.

```bash
python assets/gource/mesurer_equilibre.py trame \
  assets/gource/12-2026-11-trame-172s-v5-noms.jpg \
  assets/gource/11-2026-11-trame-finale-v5.jpg
```

La part d’encre passe de **13,17 % à 7,86 %**. Le journal Git s’est arrêté avant que les dernières étiquettes aient fini de s’effacer. Le rendu continue une dizaine de secondes. Des noms s’effacent, des points lumineux s’éteignent et la caméra finit de cadrer l’arbre.

Le [programme de mesure](assets/gource/mesurer_equilibre.py) réduit chaque dimension d’un facteur quatre en moyennant les pixels. Il compte comme encre les points dont la moyenne des canaux rouge, vert et bleu dépasse 60 sur 255. Sur l’image finale, le rectangle qui contient cette encre, date comprise, occupe 45 % de la largeur et 92 % de la hauteur. Sur la grille de douze colonnes et huit lignes, la case la plus dense contient 86 % d’encre. On peut donc avoir une petite surface éclairée, une grande hauteur et des zones localement presque pleines.

Pour comparer des réorganisations, fixez la résolution, le seuil et les paramètres de rendu. Retenez la dernière image, caméra stabilisée. Pour savoir ce qui pèse sur une branche, changez d’instrument. La commande `poids` du même programme compte séparément les fichiers et les sous-répertoires directement rattachés à chaque dossier dans une révision Git. Le poids désigne ici un nombre de chemins. La taille des fichiers et l’effort de développement restent inconnus. Comparez les fichiers directement rattachés à `scripts/notebook_tools/twin_pairs.d` et ceux de ses voisins. Avec `--contre`, choisissez une seconde révision présente dans votre clone. Comment le dessin changerait-il si on redistribuait les mêmes fichiers entre plusieurs sous-répertoires ?

### Quatre ans en trois minutes

Le film part du premier commit de CoursIA et s’arrête à la [révision du 26 novembre 2026](https://github.com/jsboige/CoursIA/commit/c65f61c8320afd7ed71b785a640644562941181e). Un point représente un fichier, un disque représente un auteur enregistré dans Git. Les noms des auteurs et des fichiers sont masqués. Les noms des répertoires apparaissent à mesure que l’arbre change. Derrière un même compte peuvent travailler une personne, un agent ou les deux. Un sous-module tient en un point, celui de la référence que le dépôt conserve vers lui.

Regardez la première transition. Dans le relevé du film v4, entre les secondes quatre et cinq, le bandeau saute du 6 septembre 2022 au 16 mai 2024. Gource abrège les périodes inactives. Le premier carnet est déjà arrivé quand on le découvre à l’écran. Pour dater sa création, il faut revenir à Git.

<details>
<summary>Feuilleter l’histoire du dépôt et retrouver les premiers ajouts dans Git</summary>

Les vignettes suivantes proviennent du rendu v4. Lisez d’abord les bandeaux, puis comparez-les aux dates d’auteur des premiers ajouts. La première image porte une date postérieure de deux jours au premier commit.

| Août 2022 | Mai 2024 |
|---|---|
| ![21 août 2022, fichiers groupés à la racine](assets/gource/01-2022-08-naissance.jpg) | ![16 mai 2024, apparition de la branche des carnets](assets/gource/02-2024-05-premiers-carnets.jpg) |
| Le 19 août, `9278c78` pose les premiers fichiers à la racine. | Le 14 mai, `190682b` ajoute un carnet et un projet .NET. Un fichier C# les rejoint le 20 mai dans `3d806da`. |

| Novembre 2024 | Février 2025 |
|---|---|
| ![20 novembre 2024, le nom Search se lit dans le dessin](assets/gource/03-2024-11-premieres-series.jpg) | ![1er février 2025, arbre après l’arrivée de GenAI](assets/gource/04-2025-02-entree-genai.jpg) |
| Le 18 novembre, `a15299d` ouvre la série Search. | GenAI arrive le 31 janvier dans `a7848f0`. Sur l’image du lendemain, Search est encore le nom le plus facile à lire. |

| Janvier 2026 | Juin 2026 |
|---|---|
| ![25 janvier 2026, l’arbre aux nombreuses ramifications après l’arrivée de Lean](assets/gource/05-2026-01-serie-lean.jpg) | ![14 juin 2026, le lendemain du déplacement de Z3 sous SMT](assets/gource/06-2026-06-z3-smt.jpg) |
| Le 23 janvier, `c3bf482` ajoute les premiers fichiers Lean. Les noms GameTheory et QuantConnect apparaissent le 27 janvier et le 2 février dans `ec61fd5` et `806ecf1`. | Le dossier Z3 apparaît le 11 juin dans `34d9dba`. Son déplacement sous SMT date du 13 juin, dans `9aaad5c`. |

| Septembre 2026 | Novembre 2026 |
|---|---|
| ![6 septembre 2026, foisonnement des noms de répertoires](assets/gource/07-2026-09-densification.jpg) | ![26 novembre 2026, dernière vue d’ensemble du film v4](assets/gource/08-2026-11-etat-final.jpg) |
| Le 6 septembre, la densité de légendes approche son maximum. | Le 26 novembre, les projets .NET sont regroupés sous `dotnet/`. Le cadrage révèle la disproportion entre les branches. |

Depuis la racine d’un clone complet, essayez successivement les deux motifs suivants.

```bash
git log --reverse --no-renames --diff-filter=A --format='%ai %h' --name-only c65f61c8 -- '*Z3*'
git log --reverse --no-renames --diff-filter=A --format='%ai %h' --name-only c65f61c8 -- MyIA.AI.Notebooks/SymbolicAI/Z3/
```

Vous pouvez retrouver un carnet `Sudoku-4-Z3.ipynb` dès le 19 mai 2024 dans `1617c61`. Un déplacement compte ici comme un ajout au nouveau chemin. Selon le motif, vous datez l’usage d’un nom ou l’existence d’un dossier. Pour établir quand la notion a été enseignée, il reste à ouvrir les carnets.

Le journal du film utilise la date de commit. Le bandeau suit l’horloge de la simulation et peut tomber entre deux événements. Pour rapprocher la scène et l’arbre Git, relevez l’heure du bandeau, contrôlez son fuseau et les trames voisines, puis examinez avec `git ls-tree -r` le dernier commit atteint à cet instant. Certaines heures du relevé ont demandé une lecture des chiffres sur l’image, la reconnaissance automatique n’ayant pas suffi.

</details>

### Quel nom a disparu de l’image ?

À la seconde 151 de deux rendus, observez la même fenêtre de 1 920 × 1 080 pixels, découpée à partir du point (600, 400) dans l’image 4K. Ouvrez chaque découpe à sa taille d’origine. Choisissez un nom lisible dans la première. Le retrouvez-vous dans la seconde ?

| Tous les noms candidats | Après sélection |
|---|---|
| ![Le 6 septembre, à gauche du centre plusieurs noms sont imprimés les uns sur les autres](assets/gource/09-2026-09-controle-hubs-echelle-1.jpg) | ![Des espaces séparent les étiquettes restantes dans la même fenêtre du rendu v4](assets/gource/10-2026-09-controle-decollision-echelle-1.jpg) |

Les bandeaux de ces deux rendus indiquent respectivement 21 h 43 min 06 s et 22 h 44 min 12 s le 6 septembre. Pour isoler l’effet de la sélection à un instant donné, il faut donc une autre comparaison. Le moteur de la seconde version enregistre la place que chaque nom aurait prise, même quand il renonce à le dessiner. Dans la fenêtre de droite, il a retenu 46 noms sur 166 candidats. Les rectangles des candidats auraient formé 991 paires en chevauchement. Ceux qu’il garde n’en forment aucune. **Un nom écarté disparaît de l’image.** Sa branche peut être très active.

<details>
<summary>Comprendre le choix des noms et mesurer le clignotement</summary>

Dans Gource 0.53, une modification de fichier relance le minuteur de ses répertoires ancêtres. Sur un grand projet, les premiers niveaux restent presque toujours éclairés. Régler la profondeur maximale avec `--dir-name-depth` laisse ce mécanisme intact. Quant à `--filename-time`, il concerne les noms de fichiers, déjà masqués ici.

Le [correctif sur les noms](assets/gource/patches/0002-dir-name-labels.patch) expose la durée du fondu (`--dir-name-time`) et permet de suivre les changements directs d’un dossier (`--dir-name-direct`). Les répertoires qui contiennent directement au moins cent fichiers visibles gardent un repère gris avec `--dir-name-hubs 100 --dir-name-hub-alpha 0.35`. La profondeur est réglée à cinq. Sur les essais préliminaires, accroître la durée du fondu de 0,3 à 0,6 puis 1 seconde faisait lire en moyenne 10,3 puis 12,2 puis 15,5 étiquettes par trame sur un extrait dense. À la dernière valeur, les superpositions gênaient déjà la lecture.

Le [correctif de sélection](assets/gource/patches/0003-dir-name-decollide.patch) donne priorité aux changements hors des grands répertoires ainsi repérés, puis aux repères eux-mêmes, puis aux changements sous ces repères. Dans chaque groupe, il tient compte du rang précédent, puis de l’opacité, de la profondeur et de l’ordre alphabétique. Avec `--dir-name-decollide --dir-name-gap 8`, une marge de huit pixels sépare les rectangles retenus. `--dir-name-max` permettrait aussi de plafonner leur nombre.

En départageant d’abord par opacité, un candidat gagne sa place dès que son voisin commence à pâlir. Dans l’essai intermédiaire v3, 87,9 % des noms retenus le restent au pas suivant. Avec la priorité au rang précédent en v4, cette proportion atteint 98,4 %. La durée moyenne de présence passe de 8,23 à 61,01 pas de simulation. Le gain de stabilité a une contrepartie. Un nom déjà visible peut empêcher l’apparition d’un voisin qui vient de changer.

</details>

### Trois façons de mesurer la lisibilité

Le moteur sait quelles étiquettes il a gardées. La reconnaissance optique de caractères (OCR) fournit les fragments qu’un programme a pu lire dans l’image encodée. Le spectateur, lui, pourrait avoir besoin de retrouver un répertoire précis et de suivre son évolution. Laquelle de ces mesures choisir pour régler la durée d’affichage d’un nom ?

Le tableau reprend les relevés des films v4 et v5, produits à partir du même journal Git avec deux durées de fondu. Le moteur compte à chaque pas de simulation. L’OCR échantillonne une image par seconde, en excluant la date du compte des étiquettes.

| Mesure du relevé historique | v4, 0,6 s | v5, 0,3 s |
|---|---:|---:|
| Noms candidats en moyenne par pas | 67,1 | 44,2 |
| Noms retenus en moyenne par pas | 15,7 | 12,8 |
| Durée moyenne de présence d’un nom retenu | 1,02 s | 0,48 s |
| Paires de rectangles qui se recouvrent après sélection, selon le moteur | 0 | 0 |
| Trames portant du texte prises en compte par l’OCR | 179 | 176 |
| Étiquettes lues en moyenne par trame | 9,4 | 7,4 |
| Étiquettes lues en moyenne entre les secondes 150 et 159 | 31,7 | 24,0 |
| Paires de rectangles qui se recouvrent selon l’OCR | 1 | 4 |

La paire relevée par l’OCR en v4 à la seconde 156 correspond à deux fragments du même nom. Un rectangle dessiné par le moteur peut donner plusieurs fragments, voire aucun. Le rapport entre les deux moyennes ne constitue donc pas un taux de lecture.

Pour comparer les films auprès de lecteurs, choisissez quelques répertoires avant le visionnage. Vérifiez dans le journal quand leurs noms étaient candidats et quand ils ont été affichés. Alternez l’ordre des films entre les groupes, en particulier sur les secondes 150 à 172. Demandez à chacun de relever le nom qu’il a reconnu et de montrer où la modification a eu lieu. Séparez les occasions manquées par le lecteur de celles que le rendu ne lui a jamais offertes.

<details>
<summary>Reproduire le journal, les deux rendus et le relevé</summary>

Les films et le journal `gource-main.log` sont conservés hors dépôt. Le mainteneur peut en donner l’accès. Les rendus de référence v4 et v5 comptent chacun 5 474 images en 3 840 × 2 160 à 30 images par seconde, soit environ 182,5 secondes. Les [images et instruments](assets/gource/) permettent de commencer sans télécharger ces films.

**Préparer le moteur.** Les [sources de Gource 0.53](https://github.com/acaudwell/Gource/releases/tag/gource-0.53) sont distribuées sous licence GPL v3 ou ultérieure. Le [script de construction](assets/gource/build-gource.sh) indique les dépendances Debian et Ubuntu, contrôle l’empreinte de l’archive avant extraction, applique le [correctif de compatibilité Boost](assets/gource/patches/0001-boost-190-compat.patch) et les deux correctifs de rendu. L’option `--tarball` accepte une archive locale. Il faut aussi FFmpeg, un affichage OpenGL fonctionnel et un clone complet du projet. Un clone superficiel peut donner un film tronqué sans signaler d’erreur. Les rendus Linux décrits ici ont utilisé WSLg.

**Figer l’entrée.** Lancez les commandes depuis la racine d’un clone dédié, dans lequel les noms de sortie sont libres. La capture crée puis retire un arbre de travail temporaire et lance `git worktree prune`. Si vous avez déjà le journal de référence, omettez la capture. L’option `--check` contrôle les prérequis et le journal existant avant tout rendu.

```bash
outils=MyIA.AI.Notebooks/GenAI/Vibe-Coding/assets/gource
bash "$outils/build-gource.sh"
export PATH="$HOME/gource-0.53-labels/bin:$PATH"
bash "$outils/render-film.sh" --capture
bash "$outils/render-film.sh" --check
```

Le [script de rendu](assets/gource/render-film.sh) attend la révision `c65f61c8320afd7ed71b785a640644562941181e` et l’empreinte SHA-256 `f7692da995cdc665c88ceb27562cd275bdd076e8f34c723904f48e6b92e170a2` pour le journal. Celui-ci décrit 97 251 événements de fichier. Chaque ligne associe heure de commit, auteur, action et chemin. Les commits sans modification de chemin dans cette extraction ne laissent aucune trace. Le masquage des noms dans le rendu laisse les données d’origine dans le journal. Conservez-le en lieu sûr.

**Rendre et comparer.** Les appels suivants écrivent les vidéos et les journaux des rectangles. FFmpeg peut remplacer une sortie existante. Gource transmet les images directement à l’encodeur. La cadence nominale de 0,25 seconde par jour s’accompagne de sauts après les périodes sans activité. L’option `-a` attend un délai en secondes. Le flux OpenGL utilise le multi-échantillonnage. L’empreinte permet de contrôler l’entrée de l’expérience, sans garantir deux vidéos identiques à l’octet.

```bash
bash "$outils/render-film.sh"
bash "$outils/render-film.sh" --dir-name-time 0.3 --boxes boxes-v5.tsv \
  --out gource-coursia-history-v5-2160p-dirname03.mp4
```

**Relire les mesures.** `--dir-label-boxes-every 1` conserve tous les pas de simulation. [L’analyse du journal](assets/gource/analyse_journal.py) compte les intersections avant et après sélection. Le relevé v4 porte sur 10 949 pas, avec 7 749 124 paires avant sélection. Pour la comparaison par les pixels, extrayez les trames entières en 4K à une seconde d’intervalle. Le [script OCR](assets/gource/ocr_trames.ps1) s’appuie sur la reconnaissance de texte de Windows. [L’analyse des étiquettes](assets/gource/analyse_etiquettes.py) isole la date à partir de la position verticale et regroupe les autres lectures par trame. [La lecture nom par nom](assets/gource/lire_noms.py) confronte les régions désignées par le moteur au texte reconnu. Gardez les résolutions d’origine pour comparer les coordonnées. Une découpe traitée isolément peut changer la segmentation du texte.

</details>

Revenez au rapport de février. Un film peut vous montrer le répertoire où quelqu’un a travaillé. Un test ajouté dans ce répertoire peut vous apprendre quel cas l’équipe redoutait. Pour retrouver la raison de ce choix, vous aurez peut-être besoin de la question posée au début de la séance. Lorsque vous préparerez la suivante, quelle trace choisirez-vous de laisser à votre collègue ?

## Ressources — Tous niveaux

- [Introduction à l’IA générative](docs/INTRO-GENAI.md), [activités](../activites/) et [séances de formation](docs/sessions/) pour organiser un premier atelier.
- [Comparaison des assistants](docs/COMPARAISON-CLAUDE-ROO.md), [guides Claude Code](Claude-Code/docs/) et [guides Roo Code](Roo-Code/docs/) pour préparer deux essais comparables.
- [Préparation du poste sous Linux et macOS](../../../docs/reference/setup-linux-macos.md) et [configuration de Claudish](Claudish/configs/claudish.env.secrets.example) pour choisir les services à raccorder.
- [Organisation des agents](../../../docs/reference/cluster-agents.md), [rôle du coordinateur](../../../.claude/rules/coordinator-discipline.md) et [répartition du travail](../../../.claude/rules/proactive-coordination.md) pour comparer les règles écrites aux traces d’une séance.
