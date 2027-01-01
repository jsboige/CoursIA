# 💬 Demo 1 - Conversation avec Roo

## Objectif de la démo

Cette démo vous permet de découvrir les bases de l'interaction avec Roo en mode conversation. Vous apprendrez comment poser des questions efficaces et explorer différents cas d'usage, tant professionnels que personnels.

## Prérequis

- Avoir accès à Roo dans VSCode
- Aucune connaissance préalable en IA n'est nécessaire

## Instructions pas à pas

### 1. Préparation de l'environnement

1. Depuis `Roo-Code/`, préparez votre espace de travail :
   ```powershell
   ./Scripts/prepare-workspaces.ps1 -UserName "VotreNom"    # Windows
   ```
   ```bash
   ./Scripts/prepare-workspaces.sh --user-name "VotreNom"   # Linux / macOS
   ```
   Remplacez "VotreNom" par votre nom d'utilisateur souhaité.

2. Dans l'explorateur de fichiers VSCode, naviguez jusqu'au dossier `workspaces/VotreNom/01-decouverte/demo-1-conversation`

3. Ouvrez le panneau Roo en cliquant sur l'icône Roo dans la barre latérale

4. Sélectionnez le mode "Conversation" (💬 Ask)

### 2. Votre première conversation

Commencez par une question simple pour vous familiariser avec Roo :

```
Bonjour Roo, comment peux-tu m'aider dans mon travail quotidien ?
```

Observez comment Roo répond et présente ses capacités.

### 3. Explorer les cas d'usage professionnels

Essayez ces exemples de questions professionnelles :

- **Assistance administrative** :
  ```
  Aide-moi à rédiger un email professionnel pour demander un report de réunion.
  ```

- **Analyse et synthèse** :
  ```
  Comment puis-je structurer efficacement un rapport d'analyse pour mon équipe ?
  ```

- **Préparation de présentations** :
  ```
  Donne-moi des conseils pour créer une présentation plus engageante.
  ```

### 4. Explorer les cas d'usage personnels

Essayez ces exemples de questions personnelles :

- **Organisation** :
  ```
  Peux-tu me suggérer un système simple pour organiser mes documents personnels ?
  ```

- **Apprentissage** :
  ```
  Explique-moi simplement comment fonctionne [un sujet qui vous intéresse].
  ```

- **Loisirs** :
  ```
  Donne-moi des idées d'activités créatives à faire ce weekend.
  ```

### 5. Améliorer vos questions

Pratiquez l'art de poser des questions efficaces :

#### Exemple 1 : Question vague vs. question précise

❌ **Inefficace** : "Aide-moi avec mon projet."  
✅ **Efficace** : "Aide-moi à organiser les étapes de mon projet de développement d'application mobile."

#### Exemple 2 : Ajouter du contexte

❌ **Inefficace** : "Comment rédiger un email ?"  
✅ **Efficace** : "Comment rédiger un email pour demander un délai supplémentaire à un client important ?"

#### Exemple 3 : Questions de suivi

Après avoir reçu une réponse, approfondissez avec des questions comme :
- "Peux-tu développer ce point ?"
- "Comment appliquer ce conseil dans mon cas spécifique ?"
- "As-tu un exemple concret de cette approche ?"

## Exercice pratique

Créez un nouveau fichier dans le répertoire workspace nommé `mes_questions.md` et notez-y :

1. Trois questions professionnelles que vous pourriez poser à Roo
2. Trois questions personnelles que vous pourriez poser à Roo
3. Une question vague que vous pourriez améliorer
4. La version améliorée de cette question

Posez ensuite ces questions à Roo et observez les réponses.

## Parcours guidé : un voyage à 1 500 €, puis un report de réunion

Dix jours en Italie, trois villes et 1 500 € tout compris. Vous recevez un itinéraire qui consacre exactement 150 € par jour au logement, aux repas et aux visites. Le calcul tombe juste. Reste à savoir comment vous allez rejoindre la première ville.

Dans cet atelier, vous allez mener une conversation en mode **Ask**. Vous apprendrez à préciser une demande, puis à reconnaître le moment où une réponse bien écrite appelle une nouvelle question. Le voyage vient du corrigé de la démonstration. La répartition des dépenses est une hypothèse que nous allons mettre à l’épreuve.

### Parcours principal

Ouvrez le panneau de Roo Code dans VS Code. Sélectionnez le mode **Ask** si votre configuration le propose. Vous pouvez commencer par demander à Roo ce qu’il pourrait vous aider à préparer dans une journée de travail. Parmi les usages proposés, choisissez-en un dont vous sauriez reconnaître une bonne réponse.

| Étape | Ce que vous faites | Ce qu'on y apprend |
|---|---|---|
| Ouvrir la discussion | Demander de l’aide sans imposer de solution | Repérer les décisions que l’assistant prend à votre place |
| Donner un contexte | Préciser le projet, le public et une contrainte | Voir quelles informations changent réellement le conseil |
| Choisir une forme | Demander un tableau ou un court message | Faciliter la comparaison avec les éléments de départ |
| Relancer | Demander ce qui reste à confirmer | Séparer les données fournies des hypothèses de la réponse |

#### Une question qui laisse le choix

Commencez par écrire simplement ceci.

> Aide-moi à préparer mes vacances.

Une liste de choses à prévoir peut être très utile à ce stade. Si Roo vous demande où vous souhaitez partir, relevez sa première question. S’il propose d’emblée un séjour, notez ce qu’il a dû supposer sur la durée, la destination ou vos moyens.

Gardez cette première réponse. Dans une nouvelle conversation, pour éviter de reprendre à votre insu les précisions du premier échange, essayez la demande suivante.

> Je voyage seul en Italie pendant dix jours en mai. J’aimerais découvrir Rome, Florence et Venise, surtout pour leur histoire et leur cuisine. Je dispose de 1 500 € au total, trajets compris. Propose un itinéraire sous forme de tableau, avec les jours, les étapes et les dépenses à prévoir. Avant de chiffrer le voyage, signale les renseignements qui te manquent.

Comptez les jours. Vérifiez la présence des trois villes. Faites la somme des dépenses annoncées. Le texte permet-il de savoir d’où vous partez ? Une réponse qui vous demande votre ville de départ a peut-être déjà rendu un service plus précieux qu’un horaire détaillé.

#### Refaire l’essai dans un contexte professionnel

Imaginez qu’il faille reporter une réunion. La demande « Rédige un courriel de report » laisse le destinataire, la cause et la date de remplacement à la discrétion du rédacteur. Essayez plutôt ceci.

> Notre équipe doit reporter la réunion de mardi. Deux créneaux sont possibles, jeudi matin et vendredi après-midi. Rédige un message de quatre lignes aux participants pour leur demander leurs disponibilités. Le motif du report est confidentiel.

Soulignez les phrases qui engagent l’équipe. Un créneau est-il présenté comme déjà confirmé ? Une explication du report a-t-elle été inventée ? Demandez de réviser la seule phrase en cause. Vous pouvez garder les autres si elles conviennent. Cet exercice se termine avec un brouillon dans votre fichier de travail.

### Préparer la séance

Aucune connaissance préalable en intelligence artificielle n’est nécessaire. Pour l’échange interactif, utilisez une installation de VS Code où Roo Code est déjà configuré avec un modèle accessible. Les commandes et les permissions disponibles dépendent de cette installation. Ici, vous pouvez saisir les questions et recopier vos observations vous-même.

Ouvrez un dossier d’essai neuf et créez-y `mes_questions.md`. Gardez cette page ouverte à côté de votre fichier. Sans accès à l’extension, vous pouvez déjà annoter les deux formulations du voyage et comparer vos choix à [l’exemple de recueil](../../Corrections/01-decouverte/demo-1-conversation/mes_questions.md).

Si votre atelier utilise le [script PowerShell de préparation](../../Scripts/prepare-workspaces.ps1), cherchez la copie sous `Roo-Code/workspaces/<identifiant>/01-decouverte/demo-1-conversation/`. Le paramètre `-UserName` désigne cet espace. Le filtre facultatif `-Workshop` porte sur les chemins. **Conservez vos travaux ailleurs avant toute réinitialisation.** Une nouvelle préparation avec le même identifiant peut supprimer des dossiers entiers ou écraser des fichiers. Les liens vers les autres ateliers et les corrigés se consultent depuis le dépôt.

### Approfondissement : le prix du trajet

Reprenez la conversation sur l’Italie. Supposons que le trajet aller-retour entre votre domicile et l’Italie coûte 300 €. Pour cet essai, le montant est donné. Il ne s’agit pas d’un tarif relevé en ligne.

> Réserve ces 300 € dans le budget initial. Quelle somme reste disponible par jour pour toutes les autres dépenses, y compris les trains entre les villes ? Montre le calcul et indique les postes qui restent à estimer.

Il reste **1 200 €**, soit **120 € par jour en moyenne**. Une journée à 160 € reste envisageable si les autres journées compensent l’écart. Demandez un exemple de répartition qui respecte le total. Puis cherchez un poste compté deux fois ou oublié. Si l’assistant avance un tarif précis, vérifiez le trajet, la date et les conditions auprès de la source qui propose ce tarif.

Dans le [corrigé](../../Corrections/01-decouverte/demo-1-conversation/mes_questions.md), vous trouverez les deux formulations qui ont inspiré ce cas. Le recueil donne les questions. C’est à vous de garder la réponse reçue, le détail qui vous a fait hésiter et la relance qui vous a permis de trancher.

### Pour aller plus loin : échanger son recueil

Constituez votre propre `mes_questions.md`. Utilisez des situations fictives ou anonymisées. Écartez les coordonnées personnelles et les documents de travail confidentiels.

- **Trois questions professionnelles** peuvent porter sur la rédaction d’un message, la synthèse d’un rapport et la préparation d’une présentation.
- **Trois questions personnelles** peuvent concerner le classement de documents, l’apprentissage d’une notion et l’organisation d’un week-end.
- **Une paire de formulations** doit permettre de comparer une question vague et sa version retravaillée. Indiquez à quel lecteur s’adresse la réponse et à quoi elle lui servira.

Posez vos questions. Pour l’une d’elles, conservez l’extrait décisif de la réponse, votre objection et la vérification effectuée. Donnez ensuite le fichier à un autre lecteur en masquant votre conclusion. Relève-t-il la même hypothèse implicite ?

## Ressources supplémentaires

Dans le répertoire `ressources`, vous trouverez :
- Une liste étendue d'exemples de questions
- Des conseils pour formuler des questions efficaces
- Des cas d'usage spécifiques à différents domaines professionnels
- Des [commandes de conversation](../commandes-basiques.md) pour recentrer, simplifier ou résumer un échange

## Documentation pour les agents

Dans le répertoire `docs`, vous trouverez :
- Des explications détaillées sur le fonctionnement du mode conversation
- Des conseils pour guider les utilisateurs dans leur découverte de Roo
- Des réponses aux questions fréquemment posées

## Prochaines étapes

Après avoir exploré cette démo, vous pouvez :
- Passer à la [Demo 2 - Vision avec Roo](../demo-2-vision/README.md) pour découvrir les capacités visuelles de Roo
- Explorer les autres sections du dossier [01-decouverte](../../01-decouverte/README.md) pour plus d'exemples et de cas d'usage
- Découvrir les fonctionnalités avancées dans [02-orchestration-taches](../../02-orchestration-taches/README.md) et [03-assistant-pro](../../03-assistant-pro/README.md)
