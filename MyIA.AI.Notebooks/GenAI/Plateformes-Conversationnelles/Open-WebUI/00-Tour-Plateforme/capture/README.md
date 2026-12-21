# Open WebUI — Refaire les captures du tour avec Playwright

[← Tour de la plateforme](../README.md) · [Lire les captures](../assets/README.md) · [Architecture](../architecture.md)

Vous voulez montrer comment organiser des conversations. Playwright cherche « Nouveau dossier » sur toute la page, clique sur le premier bouton qui correspond et enregistre une image impeccable. Ouvrez [la vue obtenue](../assets/03-dossier-equipe.png). Le champ s’est ouvert dans « Fichiers ». Comment éviter de légender cette image comme si on venait de partager une conversation ?

Refaire les illustrations d’un cours demande de reproduire à la fois un cadrage et une situation. Le script fixe la taille de la fenêtre, la langue et les gestes. À vous de vérifier, avant de publier, **quel panneau a répondu au geste et ce qu’un lecteur y verra**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez le tour.** Suivez le [parcours](#parcours-principal--découverte) avec les images existantes. Aucun compte n’est nécessaire.
- **Vous renouvelez les illustrations.** Préparez une instance de démonstration, puis suivez [l’installation](#installation--préparer-une-séance) depuis ce dossier.
- **Vous adaptez le script.** Examinez les [prises de vue facultatives](#approfondissements--choisir-les-vues) et les [contrôles avant diffusion](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape | Repère | Ce qu'on y apprend |
|---|---|---|
| Avant la connexion | [Formulaire](../assets/01-connexion.png) | Le script attend le bouton de connexion. Comme il poursuit même si le délai expire, vérifiez que les champs sont visibles. |
| Après la connexion | [Accueil](../assets/01-premiere-vue.png) | Un compte neuf peut voir des suggestions, des fichiers ou des libellés propres à l’instance. |
| Pendant un échange | [Poème et commentaire](../assets/02-chat-streaming.png) | Une invite fictive permet de lire la réponse. Il reste à identifier le modèle qui a effectivement répondu. |
| Dans les réglages | [Général](../assets/05-parametres.png) et [Personnalisation](../assets/05-memoire.png) | Le titre de l’onglet et les valeurs visibles permettent de vérifier où la navigation a abouti. |

Le [projet de capture](package.json) fonctionne indépendamment des tests de l’interface. Il faut une page de connexion sans session pour la première figure. Le [scénario](tour-captures.spec.ts) ouvre ensuite une session au début de chaque test authentifié. Une nouvelle session retrouve les données que le compte a laissées sur le serveur.

## Approfondissements — Choisir les vues

Le chat tente de sélectionner un tuteur puis envoie une demande de poème sur la mer. L’échange peut rester dans l’historique. Plusieurs clics et attentes tolèrent un échec. Si le tuteur manque, vérifiez quel interlocuteur est resté sélectionné. De même, le scénario du dossier ne contrôle ni la création ni le nettoyage d’un éventuel dossier. Vérifiez le compte en fin de séance.

Deux réglages du [gabarit](.env.example) étendent la visite.

| Option | Images que le script tente alors de produire |
|---|---|
| `DEMO_OWUI_CAPTURE_REAL_CONTENT=1` | `02-selecteur-modele.png`, `03-workspace-modele.png`, `03-base-connaissances.png` et `04-canal.png`. Réservez cette option à une instance entièrement fictive, jusque dans les noms et le contenu des canaux. |
| `DEMO_OWUI_REASONING_MODEL` renseigné | `02-raisonnement-direct.png`. Le scénario cherche le modèle, choisit la première option et demande pourquoi le ciel est bleu. Vérifiez que le bloc attendu est visible. |

Même quand la première option est désactivée, le chat essaie d’ouvrir le sélecteur pour choisir le tuteur. De plus, certains scénarios facultatifs se connectent avant de vérifier leur option. Si l’environnement ne convient pas, étudiez les droits et la recherche documentaire à partir des [schémas de la plateforme](../architecture.md).

## Installation — Préparer une séance

### Vérifier le projet hors connexion à Open WebUI

Munissez-vous d’une version maintenue de Node.js, par exemple la 24, et de npm. Depuis `capture/`, installez les [dépendances verrouillées](package-lock.json) et demandez la liste des scénarios.

```bash
npm ci
npm test -- --list
```

Vous devez retrouver neuf scénarios. Pour essayer `npm test` sans contacter l’instance, assurez-vous d’abord que les trois paramètres de connexion sont absents de l’environnement du processus et du fichier `.env`. Les variables déjà exportées ont priorité sur le fichier. Dès qu’il manque une des trois valeurs, Playwright indique `9 skipped`. Cette exécution ne renouvelle aucune image. Une erreur d’installation ou de chargement peut toujours interrompre la commande.

### Capturer sur une instance autorisée

Choisissez un **compte non administrateur**, de préférence neuf, et vérifiez que seules des données fictives lui sont accessibles. Le script ne contrôle ni ces droits ni ces données. Vérifiez aussi l’adresse et le certificat de l’instance au préalable. La [configuration Playwright](playwright.config.ts) ignore les erreurs de certificat HTTPS.

```bash
npx playwright install chromium
test -e .env || cp .env.example .env
```

Renseignez localement `DEMO_OWUI_URL`, `DEMO_OWUI_EMAIL` et `DEMO_OWUI_PASSWORD`. Gardez `.env` hors du dépôt et des journaux. Partez d’une copie de travail où les images sont inchangées. Les nouveaux PNG remplacent les fichiers de même nom.

```bash
npm test
git status --short -- ../assets
```

Le script npm exécute `playwright test`. Vous pouvez aussi le lancer directement avec `npx playwright test`. Les scénarios passent l’un après l’autre sous Chromium, en français, à 1 440 × 900 pixels, avec une limite de deux minutes par test. Comparez le compte rendu aux [images du tour](../assets/README.md). Une vue ignorée peut laisser en place une ancienne capture.

## Pour aller plus loin — Recherche

Reprenez le cas du dossier. Délimitez d’abord la zone des conversations, puis cherchez le bouton dans cette zone. Quel indice visible permettrait de vérifier que le dossier concerne bien une conversation ? Quelle observation supplémentaire établirait que le groupe peut y accéder ? Répétez cette vérification après chaque changement de version.

Avant diffusion, examinez deux ensembles de fichiers séparément.

- Dans `../assets/`, la fonction `capture` désactive les animations et masque notamment les commandes du compte, les textes contenant `@` et le bouton du terminal. Inspectez aussi les notifications, les noms de ressources, les URL et le texte du chat. Écartez toute donnée privée et faites relire chaque image en revue de contribution.
- En cas d’échec, Playwright peut enregistrer sa propre capture dans `test-results/`, en dehors de cette fonction et de ses masques. Gardez ces fichiers privés et contrôlez les pièces jointes avant tout partage d’un rapport.

## Ressources — Tous niveaux

- Le [manifeste](../assets/readme/MANIFEST.md) situe les illustrations existantes dans la version de l’interface utilisée.
- Le [script de prise de vue](tour-captures.spec.ts) relie chaque geste au nom du fichier produit.
- Le [tour guidé](../README.md) donne la légende et le contexte à vérifier avant de remplacer une image.
