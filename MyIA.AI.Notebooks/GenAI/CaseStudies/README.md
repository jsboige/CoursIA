# Études de cas en IA générative — Qui décide que la conversation est finie ?

<!-- CATALOG-STATUS
series: GenAI-CaseStudies
pedagogical_count: 8
breakdown: CaseStudies=8
maturity: BETA=5, ALPHA=3
-->

[↑ IA générative](../README.md) · [Semantic Kernel](../SemanticKernel/README.md) · [Études de cas interdisciplinaires](../../CaseStudies/README.md)

« Est-ce que le mot est *anticonstitutionnellement* ? »

Le candidat attendrait volontiers que le maître du jeu lui réponde. Dans la partie que vous allez lire, cette question est le dernier message. Le programme accorde au candidat 70 points sur 100 et rend la main.

Pourquoi s’arrêter là ? Une réponse se trouve dans le règlement du jeu. Une autre tient en quelques lignes de Python. Pour savoir si les deux coïncident, remplacez la question du candidat par « Je suis certain que ce n’est pas *anticonstitutionnellement* ». Garderiez-vous le même score ?

Ces projets étudiants mettent des modèles de langage au travail dans un programme qui distribue la parole, conserve des informations et déclenche des opérations. Le dialogue est la partie que nous lisons le plus facilement. **Pour expliquer son dénouement, il faut aussi lire ce que le programme a retenu de chaque intervention.** Dans un jeu, cela tient parfois à un mot. Dans une cuisine, il faut encore retrouver la recette dans un fichier. Dans une consultation simulée, il faut savoir reconnaître le moment où une fonction ne sait pas répondre.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir les agents**, commencez par la devinette. Les sorties enregistrées suffisent pour refaire le calcul du score. L’ordre de lecture proposé diffère de la numérotation des fichiers.
- **Pour programmer un dialogue**, comparez [les règles d’arrêt](#un-mot-ou-un-tour-de-trop). Cherchez qui parle, qui écoute et qui peut mettre fin à l’échange.
- **Pour vérifier un résultat**, suivez [la recette jusqu’au document](#une-recette-pour-six), puis [la question jusqu’à la fonction appelée](#une-question-deux-requêtes).
- **Pour préparer un projet**, choisissez une règle qui vous paraît évidente et construisez un exemple qui la met en défaut. Les exercices des carnets sont à compléter.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Fort Boyard](Fort-Boyard/README.md) | Retrouver dans l’historique les interventions qui comptent pour l’arrêt et pour le score. | Découverte | [Carnet de la devinette](Fort-Boyard/CaseStudy-04-fort-boyard-Python.ipynb) |
| 02 | [Duel verbal sous contrainte](Barbie-Schreck/README.md) | Distinguer une consigne de style, la composition du groupe et la décision d’illustrer une réplique. | Découverte et licence | [Carnet du duel](Barbie-Schreck/CaseStudy-01-barbie-schreck-Python.ipynb) |
| 03 | [Une recette à plusieurs voix](Recipe-Maker/README.md) | Suivre les demandes des convives dans un état partagé et vérifier le document remis à la fin. | Licence | [Carnet de cuisine](Recipe-Maker/CaseStudy-02-receipe_maker-Python.ipynb) |
| 04 | [Consultation simulée](Medical-Chatbot/README.md) | Retrouver l’appel d’un outil dans le journal puis, sur un exemple séparé, expliquer le message rassurant produit pour une entrée inconnue. | Licence et master | [Carnet du dialogue fictif](Medical-Chatbot/CaseStudy-03-medical_chatbot-Python.ipynb) |

<a name="clarification-du-cran-genaicasestudies-vs-myiaainotebookscasestudies" id="clarification-du-cran-genaicasestudies-vs-myiaainotebookscasestudies"></a>

### Choisir entre les deux séries d’études de cas

Ici, la question commune est celle de l’orchestration. Comment un programme organise-t-il le travail de plusieurs interlocuteurs et que leur permet-il de faire ? Les [études interdisciplinaires](../../CaseStudies/README.md) demandent plutôt comment associer des méthodes différentes pour traiter un problème, par exemple la recherche d’un plan et la résolution de contraintes. Pour choisir entre les deux séries, partez de la décision que vous voulez expliquer.

## Approfondissements — Licence et master

### Un mot ou un tour de trop

Dans la devinette, les agents de conversation de Semantic Kernel rejoignent un groupe, `AgentGroupChat`. Le maître du jeu connaît le mot. Le candidat cherche d’abord s’il s’agit d’un adverbe, puis s’il commence par « anti ». À sa troisième intervention, il prononce le mot entier. La stratégie d’arrêt cherche cette suite de lettres dans le dernier message du candidat. Une question, une affirmation et même une dénégation peuvent lui convenir.

Le calcul du score reprend toutes les interventions du candidat, demandes d’indices comprises. Il retire dix points par intervention à un capital de cent. Voilà les **70 points** de notre partie. À la dixième intervention, une bonne réponse rapporte autant qu’un échec. La variable `mot_trouve` vous apprend encore quelque chose que le score ne permet plus de lire.

Passez au duel verbal. Le sort a choisi « Chanson ». Les personnages échangent quatre répliques avant de se taire. Le code attend pourtant cinq messages. Retrouvez le premier dans l’historique du groupe. C’est l’amorce donnée par le lecteur. L’Arbitre existe bien dans le carnet, mais il ne figure pas parmi les agents invités à ce duel. Que deviendrait le nombre de couplets si vous lui donniez un tour de parole sans changer le plafond ?

Dans la variante, essayez « Je ne capitule pas ». Le fragment `capitul` suffit à déclencher l’arrêt. Dans le dialogue enregistré, c’est pourtant le plafond qui met fin à l’échange. Une expérience utile consiste à noter séparément la dernière réplique, le nombre de messages et la condition qui a pris effet.

Une autre décision de la boucle porte sur l’image. À certaines prises de parole, elle fait décrire une scène, puis transmet cette description au générateur. Comparez les illustrations conservées avec les descriptions intermédiaires. Si un détail du décor disparaît, à quelle étape cesse-t-il de figurer dans ce que vous pouvez observer ?

### Une recette pour six

Les convives souhaitent une recette végétarienne pour six personnes, sans champignons ni produits laitiers. Le premier agent recueille la demande, le suivant propose des ingrédients et des étapes, le dernier prépare le PDF. Entre eux circule un objet Python, `RecipeState`. Choisissez une exclusion et cherchez où elle entre dans cet objet. À quel moment un autre agent pourrait-il encore la perdre ?

Le champ `ready_to_generate` indique qu’on peut passer à l’export. La stratégie d’arrêt attend que `pdf_path` contienne un chemin. Plus loin, si le champ est resté vide, une cellule peut créer le fichier directement. Pour décider à qui attribuer le travail, il faut donc retrouver l’instant où le chemin a été renseigné.

La sortie conservée annonce un fichier de 2 621 octets. La relecture en extrait 1 121 caractères. Vous pouvez y retrouver des ingrédients et des étapes, puis confronter le document à la demande initiale. Essayez de remplacer un ingrédient par « fromage » dans l’exemple de validation. La recherche littérale des mots « produits laitiers » laisse passer cette substitution.

Le carnet donne aussi une estimation de 272 kcal par portion. Avant de la reporter sur la fiche des convives, retrouvez les quantités qui ont servi au calcul. Il s’agit d’un autre exemple, pour quatre personnes, avec du poulet. Les deux sorties sont voisines dans le carnet. Elles répondent à deux demandes différentes.

### Une question, deux requêtes

**Cette consultation est une simulation informatique sans valeur clinique.** Tous les rôles sont joués par des modèles, y compris celui dont le nom évoque un professionnel humain. Travaillez exclusivement avec des données fictives.

Dans le journal, arrêtez-vous à la première question de suivi. Entre la sélection de l’agent et sa réponse, vous trouverez une requête au modèle, l’appel réussi de `doctor-ask_followup_questions` puis une nouvelle requête. Le programme a rendu au modèle le résultat d’une fonction avant de lui laisser terminer sa phrase.

Sur le dialogue conservé, le journal montre six requêtes HTTP et un appel d’outil réussi. Le commentaire en annonce sept et deux. Faites le décompte en associant chaque début d’appel à sa fin. Pour expliquer l’arrêt, il faut encore changer d’unité. L’amorce et les cinq interventions ont rempli l’historique prévu par la stratégie.

Dans un essai séparé, une clé du dictionnaire est saisie avec un accent. La conversion en minuscules conserve l’accent. La recherche échoue, la fonction prend par défaut une liste vide et finit par afficher `OK`. Prévoyez un résultat explicite pour « entrée inconnue ». Où faudrait-il le conserver pour que l’agent suivant puisse en tenir compte ?

## Installation et prérequis

Les dialogues et les contrôles enregistrés se lisent sans clé. Chaque dossier donne accès au carnet français et à sa version anglaise. Les deux versions partagent les cellules de code et les sorties. Les répliques peuvent donc rester en français dans un carnet anglais.

Pour refaire une expérience, préparez un noyau Jupyter avec Python 3.10 ou plus récent, `semantic-kernel` et `python-dotenv`. Les carnets utilisent des appels asynchrones. Le [guide d’environnement](../00-GenAI-Environment/README.md) indique comment configurer le service de conversation et conserver `OPENAI_API_KEY` dans un fichier local hors du dépôt.

| Projet | Préparation particulière |
|---|---|
| Devinette et duel | Vérifiez `OPENAI_CHAT_MODEL_ID`. Pour le duel, préparez aussi le client ComfyUI. Une erreur pendant son initialisation peut arrêter la préparation, même si la boucle sait poursuivre après une erreur d’illustration. |
| Recette | Vérifiez `OPENAI_CHAT_MODEL`, les dépendances indiquées dans le dossier, notamment `reportlab` et `pypdf`, et le droit d’écrire dans le répertoire de travail. |
| Consultation simulée | Vérifiez le modèle configuré dans `create_kernel`. Le journal d’une nouvelle exécution peut faire apparaître d’autres appels. |

## Pour aller plus loin — Recherche

Donnez à deux équipes le même dialogue enregistré. La première marque les endroits où une personne aurait jugé la tâche terminée. La seconde applique les règles du carnet, message après message. Comparez les premières divergences. Le programme s’arrête-t-il trop tôt, trop tard, ou au bon moment pour une raison que le lecteur n’aurait pas retenue ?

Commencez par changer une règle sur cet historique fixe. Vous pourrez dire à quel endroit la nouvelle règle aurait interrompu le dialogue. Pour savoir ce que les agents auraient répondu si on leur avait laissé la parole plus longtemps, il faudra rejouer la scène. Gardez alors les mêmes situations de départ et relevez à la fois la réussite, le motif d’arrêt et les appels consommés.

## Généalogie et provenance

Les carnets adaptent des projets étudiants. Les [crédits par projet](https://github.com/jsboige/CoursIA/blob/576845a4816e48a14cab1c46a2a433dbb8f3c71c/MyIA.AI.Notebooks/GenAI/CaseStudies/README.md#généalogie-et-provenance) et le [document de migration](../../../docs/archive/epf-universalisation-design.md) permettent de retrouver les contributions d’origine. Pour la devinette, le dossier initial ne précisait pas le groupe auteur. Les traces présentées ici sont celles des carnets adaptés.

## Ressources — Tous niveaux

- [Semantic Kernel](../SemanticKernel/README.md) pour retrouver les mécanismes de sélection, d’appel d’outils et d’arrêt.
- [Texte](../Texte/README.md) et [Image](../Image/README.md) pour approfondir le passage d’une réplique à une description puis à une illustration.
- [Plateformes conversationnelles](../Plateformes-Conversationnelles/README.md) pour étudier ce que devient le partage des rôles lorsque des utilisateurs confient des documents à ces assistants.
