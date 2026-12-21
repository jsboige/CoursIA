# Automatiser avec Claude Code — Le livre que le catalogue ne connaît pas

[← Création de code](../04-creation-code/README.md) · [Claude Code](../README.md) · [Carnets →](../notebooks/README.md)

Imaginez que vous cherchiez *La Jetée* dans un petit catalogue. Le terminal affiche « Titre inconnu ». Une seconde indication apparaît presque aussitôt. « Catalogue consulté. » Laquelle de ces réponses faut-il transmettre à la personne qui attend le livre ?

Les deux sont exactes. L’une concerne le contenu de la bibliothèque, l’autre le travail accompli par votre assistant. Si vous déclenchez une réservation dès que la consultation a réussi, vous promettrez à votre lecteur un livre dont vous ignorez encore si la bibliothèque le possède.

Dans l’atelier de [découverte](../01-decouverte/README.md), vous avez choisi les consignes à transmettre à la prochaine session. Ici, vous allez décider quand une consigne doit s’appliquer, à qui confier le travail et **quelle observation autorise à passer à la suite**. Le catalogue sera votre dernier essai. Commencez par une décision que vous pouvez examiner sans quitter votre éditeur.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour gagner du temps sur une tâche familière**, transformez une demande répétée en [commande personnelle](#une-commande-et-un-point-darrêt). Essayez-la sur une copie de votre projet.
- **Pour organiser une revue**, faites prédire [un résultat numérique](#la-valeur-qui-devrait-rester-la-même) à deux personnes avant de l’exécuter. Confiez ensuite l’une des lectures à un sous-agent.
- **Pour étudier les outils**, partez du [catalogue](#deux-réponses-à-conserver). Vous pouvez faire dialoguer le client et le serveur Python sans utiliser de modèle.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Commandes personnalisées](demo-1-slash-commands/README.md) | Conserver une demande, lui passer un argument et réserver une décision à la personne qui l’invoque. | Découverte | [Avant l’écriture](#une-commande-et-un-point-darrêt) |
| 02 | [Compétences et sous-agents](demo-2-skills-subagents/README.md) | Délimiter une méthode de revue et préparer une seconde lecture indépendante. | Licence | [Un calcul de référence](#la-valeur-qui-devrait-rester-la-même) |
| 03 | [MCP et hooks](demo-3-mcp-hooks/README.md) | Relier la trace d’un appel d’outil et l’action déclenchée à son retour. | Licence | [La consultation](#deux-réponses-à-conserver) |

## Approfondissements — Licence et recherche

### Une commande et un point d’arrêt

Une commande comme `/explain` tient dans un fichier Markdown. La démonstration vous propose de préparer `.claude/commands/explain.md` puis de varier la valeur de `$ARGUMENTS`. Essayez « une moyenne » et « un écart-type ». Quelle partie du plan d’explication souhaitez-vous retrouver chaque fois ? Quelle partie dépend de l’exemple choisi ?

Passez à `/test-this`. Son intérêt apparaît au moment où la liste des tests est prête. L’assistant doit vous montrer ce qu’il propose et dans quel fichier il compte l’écrire. Avant de donner votre accord, cherchez le cas qui pourrait faire échouer le programme. Vous allez bientôt en rencontrer un pour lequel tous les petits nombres semblent convenir.

Pour terminer la démonstration, préparez vos propres commandes en vous aidant aussi de `/lint` et de `/commit-msg`. Cette dernière examine les changements placés dans l’index de Git. Comparez les messages proposés au résultat de `git diff --cached`. Où chercheriez-vous ensuite la preuve qu’un commit a été enregistré ?

### La valeur qui devrait rester la même

Prenez les nombres 0, 1 et 2. Ajoutez un milliard à chacun. Vous venez de déplacer leur moyenne d’un milliard. Les distances à la moyenne, elles, sont restées identiques. Dans les deux séries, la moyenne des carrés des écarts vaut deux tiers. L’écart-type de population vaut donc environ 0,8165.

Dans le programme de la deuxième démonstration, la série décalée peut donner zéro. La soustraction finale porte sur deux grands nombres déjà arrondis. Demandez une vérification qui commence par soustraire la moyenne à chaque mesure. L’écart entre les deux résultats justifie à lui seul un nouveau test.

Vous pouvez désormais écrire une compétence, ou *skill*, pour relire des calculs de dispersion. Le fichier `.claude/skills/revue-calcul/SKILL.md` précise la méthode et les limites de son emploi. Essayez-la sur le calcul, puis sur un programme qui affiche simplement « Bonjour ». Comment reconnaissez-vous une bonne réponse dans ce second cas ?

Pour obtenir une autre lecture, donnez à un sous-agent le fichier et la grandeur à vérifier. Gardez votre diagnostic pour la mise en commun. Dans la trace de session, repérez l’appel au sous-agent, la mission confiée et le résultat retourné. Si vous ne voyez que le récit de Claude, la délégation reste à vérifier. Le [carnet Vibe-04](../notebooks/Vibe-04-Claude-CLI-Agents-Python.ipynb) permet de comparer ces indices à des rôles simulés par des consignes. Cherchez aussi le nom de la fonction sur laquelle portent les tests réussis du carnet. Que vous apprennent-ils sur la dispersion ?

### Deux réponses à conserver

Le protocole MCP (*Model Context Protocol*) permet ici au client de découvrir l’outil `pages` du serveur local et de l’appeler. Un *hook* permet de réagir à un événement de la session. Dans la démonstration, la règle de `PostToolUse` filtre les appels réussis à cet outil. Voici ce que vous chercherez à observer une fois le serveur et le hook reliés à Claude Code.

| Essai | Réponse attendue de l’outil | Avis attendu du hook |
|---|---|---|
| Demander *Le Pont* | 80 pages | Catalogue consulté |
| Demander *La Jetée* | Titre inconnu | Catalogue consulté |
| Ouvrir un fichier avec `Read` | Le contenu du fichier | Aucun avis de consultation |

Le client Python permet d’abord de vérifier les réponses du catalogue. Vous pouvez ensuite donner au programme du hook des événements fictifs. Un événement fictif bien choisi suffit à faire afficher « Catalogue consulté ». Ces essais séparés aident à chercher une erreur de configuration. Pour vérifier la liaison, observez enfin une vraie session et relevez le nom de l’outil, son argument, sa réponse et l’avis qui suit.

## Installation — Un projet local pour chaque essai

Réservez une demi-journée pour l’ensemble du parcours. Les démonstrations donnent les textes des commandes, du skill, du serveur et du hook à créer dans vos dossiers d’essai. Pour les parties interactives, partez de [Claude Code configuré](../docs/INSTALLATION-CLAUDE-CODE.md). Vérifiez la version installée, les autorisations et les réglages déjà présents avant d’ajouter les vôtres. Gardez les clés hors des fichiers partagés.

Python 3 suffit pour l’expérience de dispersion. Le catalogue utilise Python 3.11 ou ultérieur et le SDK MCP de la branche 1.x à partir de la version 1.29. La procédure de connexion est donnée pour Bash. Le [mode sûr des carnets](../notebooks/README.md) désactive notamment les compétences, les serveurs MCP et les hooks. Tenez compte de cette différence lorsque vous comparez vos observations aux sorties enregistrées.

Avant de brancher le catalogue, lancez `claude mcp list` depuis le répertoire de l’exercice. Une fois la connexion ajoutée, comparez les deux listes et inspectez le serveur avec `claude mcp get nom`, où `nom` désigne celui que vous avez choisi. La présence d’une entrée prouve que le client connaît le serveur. Seule une requête au catalogue permet de vérifier qu’il répond. Retrouvez dans [l’aide-mémoire](../docs/CHEAT-SHEET.md) les variantes de `claude mcp add` pour HTTP et pour un processus local. Vérifiez la syntaxe de votre version avec `claude mcp --help` avant de retirer la configuration de l’exercice avec `claude mcp remove nom`.

## Pour aller plus loin — Recherche

Ajoutez *La Jetée* au catalogue fictif et redémarrez la connexion. Avant de refaire la demande, prédisez ce qui doit changer dans la réponse et ce qui doit rester identique dans l’avis. Imaginez maintenant qu’une personne ne conserve que les avis pour estimer les demandes satisfaites. Pourrait-elle détecter la différence entre les deux expériences ?

Reprenez la même question avec le [carnet Vibe-05](../notebooks/Vibe-05-Claude-CLI-Automatisation-Python.ipynb). Une fonction y simule un contrôle avant écriture. Quelle observation supplémentaire vous permettrait d’affirmer que le contrôle s’applique à chaque modification réalisée dans une session ?

## Ressources — Tous niveaux

- [Exercices de conception et de délégation](taches-demo.md)
- [Référence des compétences](https://code.claude.com/docs/en/skills)
- [Événements et filtres des hooks](https://code.claude.com/docs/en/hooks)
- [Clients et serveurs MCP](https://modelcontextprotocol.io/) et [serveurs de référence](https://github.com/modelcontextprotocol/servers) pour comparer les outils exposés et les autorisations qu’ils demandent.
