# Première session avec Claude Code — Reprendre le fil

[← Découverte](../README.md) · [Ateliers Claude Code](../../README.md) · [Références et contexte →](../demo-2-references-contexte/README.md)

« Comment choisir entre une liste et un tuple en Python ? » La réponse arrive. Vous fermez le terminal en vous promettant de continuer demain. Le lendemain, vous tapez « Et si je veux éliminer les doublons ? ». À quoi renvoie ce « et » ?

Pour votre première séance, gardez la même question et changez la manière d’ouvrir la conversation. Vous allez apprendre à distinguer trois réussites assez différentes. Le terminal trouve le programme, un modèle répond à une demande et une nouvelle réponse tient compte d’un échange antérieur. Prévoyez environ 45 minutes, installation comprise.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous souhaitez voir un exemple.** Suivez les [trois essais](#parcours-principal--découverte) dans les sorties des carnets.
- **Vous avez déjà accès à un modèle.** Passez à [la comparaison des réponses](#approfondissements--retrouver-la-part-du-contexte) et préparez votre compte rendu.
- **Vous partez d’un poste neuf.** Commencez par [l’installation](#installation--du-terminal-au-premier-échange). Gardez le [diagnostic](#pour-aller-plus-loin--recherche) à portée de main.

## Parcours principal — Découverte

Dans un dossier de travail vide, ouvrez un terminal, par exemple celui de VS Code. Les commandes ci-dessous se tapent dans le terminal. Une fois la session ouverte, écrivez vos questions directement dans Claude Code. Les appels au modèle peuvent être facturés.

| Essai | Geste | Ce qu'on y apprend |
|---|---|---|
| Une question isolée | `claude -p "Quand choisir une liste ou un tuple en Python ?"` | Le programme affiche la réponse puis rend la main au terminal. Vous disposez d’un premier texte à comparer. |
| Un dialogue | Lancez `claude`. Reposez la question, puis demandez un exemple qui conserve l’ordre et les doublons. | Le second message peut s’appuyer sur une contrainte énoncée dans la session. Notez le petit jeu de données proposé. |
| Une reprise | Quittez la session avec `/exit` si cette commande figure dans `/help`. Dans le même dossier, lancez `claude -c` puis demandez « Et si je veux éliminer les doublons ? Reprends le même exemple. » | Vérifiez si les données et la contrainte d’ordre réapparaissent. La simple mention d’un ensemble Python ne suffit pas à reconnaître la conversation. |

Le [carnet Vibe-02](../../notebooks/Vibe-02-Claude-CLI-Sessions-Python.ipynb) conserve deux reprises de conversation sur les collections Python. Dans le même carnet, l’appel `claude /sessions` effectué par le [module Python](../../notebooks/helpers/claude_cli.py) reçoit `Unknown skill: sessions`. Cette observation ne tranche pas ce que propose le menu interactif. Un essai de bifurcation dépasse le délai de 60 secondes. Si une commande manque, consultez l’aide de la version installée avant de la reprendre dans un exercice.

## Approfondissements — Retrouver la part du contexte

Ouvrez une nouvelle conversation avec `/clear` et posez seulement la dernière question. Quelles données faudrait-il redonner pour obtenir une réponse comparable ? Cette commande ouvre un nouveau contexte. Ne comptez pas sur elle pour supprimer les conversations conservées sur le poste.

Variez maintenant le format de sortie.

```bash
claude -p "Donne une boucle Python qui double les nombres de 1 à 3." --output-format json
```

Le [carnet Vibe-01](../../notebooks/Vibe-01-Claude-CLI-Bases-Python.ipynb) montre la différence entre le texte de la réponse et l’objet JSON qui l’accompagne de métadonnées. Retrouvez le résultat dans cet objet. Avant de partager un extrait, retirez les identifiants de session et toute information propre à votre poste.

### Cinq questions pour un carnet de bord

Créez `mes-premieres-questions.md` dans votre espace de travail. Pour chaque échange, conservez la question, l’extrait utile, une vérification personnelle et la relance qui vous a fait progresser.

1. Demandez une définition du modèle MVC. Associez chaque responsabilité à un écran que vous connaissez.
2. Comparez REST et GraphQL pour afficher une fiche utilisateur. Demandez quel besoin justifierait de changer d’approche.
3. Demandez quelle bibliothèque Python apprendre en premier, puis précisez le projet envisagé. La recommandation change-t-elle ?
4. Faites proposer une classe d’utilisateur avec un nom et une adresse fictive. Cherchez une entrée que sa validation accepterait à tort.
5. Faites traduire `[1, 2, 3].map(x => x * 2)` en Python. Vérifiez que vous retrouvez `[2, 4, 6]` et faites préciser le type du résultat.

## Installation — Du terminal au premier échange

Suivez le [guide d’installation](../../docs/INSTALLATION-CLAUDE-CODE.md) pour votre système. L’installation native se fait sans Node.js. L’alternative npm demande Node.js. Après l’installation, ouvrez un nouveau terminal et vérifiez que le programme est accessible.

```bash
claude --version
claude --help
```

Si la commande est introuvable sous Linux ou WSL, vérifiez que le dossier d’installation, souvent `~/.local/bin`, figure dans le `PATH`.

Pour le parcours avec OpenRouter, suivez la [configuration de l’accès direct](../../docs/OPENROUTER_SETUP.md). La valeur de `ANTHROPIC_BASE_URL` est `https://openrouter.ai/api`. Ce parcours se passe de proxy local. Gardez le jeton privé, y compris pendant le dépannage. Si vous obtenez une erreur d’authentification, vérifiez la destination et la présence du paramètre attendu sans en afficher la valeur.

Dans une session, `/help` liste les commandes et `/status` renseigne sur la configuration. Testez ensuite une question courte. Le choix du modèle par `--model` dépend des modèles accessibles avec votre configuration. Vérifiez le nom disponible et le coût avant de multiplier les essais.

## Pour aller plus loin — Recherche

Pour mesurer l’effet d’une reprise, choisissez trois nombres peu usuels dont un doublon. Posez votre question de suivi dans une conversation neuve et dans la conversation reprise, avec le même modèle. Comparez séparément le rappel des nombres, la conservation de leur ordre et la justesse du code. Que concluriez-vous si la réponse rappelait parfaitement la liste tout en produisant un résultat faux ?

## Ressources — Tous niveaux

- Les [exemples de questions](ressources/exemples-questions.md) et les [conseils de formulation](ressources/conseils-prompts-efficaces.md) permettent d’adapter l’exercice à votre niveau.
- La [référence de la CLI](https://code.claude.com/docs/en/cli-reference) détaille les options de sortie et de reprise.
- L’[atelier suivant](../demo-2-references-contexte/README.md) remplace le souvenir de la conversation par une source que vous pouvez rouvrir, un fichier du projet.
