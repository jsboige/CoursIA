# Playwright 01 — Que prouve une page qui s'ouvre ?

[↑ Playwright et Open WebUI](../README.md) · [Le parcours de contrôle qualité](../00-Parcours-QA-OWUI.ipynb) · [02 — Navigation et session →](../02-navigation-authentification/README.md)

Vous ouvrez Open WebUI. Le sélecteur de modèles est visible. Vous cliquez et la liste est vide. Le premier test peut réussir et le deuxième échouer sur cette même page. Où placeriez-vous la frontière entre les deux ?

Pour débuter en test de bout en bout, choisissez une action familière et cherchez **ce qui doit devenir observable** après cette action. Un peu de Python suffit pour explorer le carnet. Le passage au navigateur introduit les assertions de Playwright en TypeScript.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par lire les scénarios dans le carnet. Pour écrire votre premier contrôle, suivez [l'ouverture du sélecteur](#du-bouton-à-la-première-option). Pour interpréter un rapport, revenez à la capture en fin de parcours.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Découvrir les tests d'interface](01-Decouverte-QA-OWUI.ipynb) | Relier une action à une attente, puis retrouver dans le rapport ce que le navigateur a vu. | Première lecture de Python | [Du bouton à la première option](#du-bouton-à-la-première-option) |

Le carnet lit le [fichier de tests](01-decouverte.spec.ts). Sa sortie d'inventaire ajoute aux quatre scénarios une ligne `authenticate`. Elle vient de la [préparation de session](../fixtures/auth.setup.ts), commune à la série. La commande `--list` énumère ces cas sans ouvrir de navigateur. Les deux réussites, l'échec et le saut affichés plus loin proviennent d'un exemple construit en Python.

## Approfondissements — Licence avancée

### Du bouton à la première option

Le premier scénario attend que le bouton apparaisse. Le second ouvre le menu, attend la liste puis sa première option avant de compter les modèles. Compter dès le clic pourrait donner zéro le temps que l'interface se mette à jour. C'est l'intérêt d'une assertion comme `toBeVisible()`, que Playwright réessaie jusqu'à satisfaction ou expiration du délai.

Le troisième scénario cherche une entrée de réglages dans le menu utilisateur. Le quatrième joint une capture de la page entière au rapport. Une capture aide à comprendre ce qui s'est passé. Pour faire échouer le test si un élément manque, il faut encore écrire l'assertion correspondante.

## Installation — tous niveaux

Prévoyez deux à trois heures. Pour les exercices Python, ouvrez le carnet dans Jupyter depuis ce dossier. Pour recenser les scénarios avec Node.js 18 ou plus récent et npm, placez-vous dans [Playwright-OWUI](../README.md).

```bash
npm ci
npm run typecheck
npx playwright test 01-decouverte --list
```

Pour une exécution réelle, préparez un compte de cours sur une instance de test et renseignez un fichier local `.env` à partir du [modèle](../.env.example). Gardez les paramètres, la session et les captures hors du dépôt. Installez Chromium avec `npx playwright install chromium`. Lancez `npm run test:module1` puis `npm run report`. Ajoutez `--headed` à la commande Playwright à la place de `--list` pour voir les actions.

## Pour aller plus loin — Recherche

Le carnet propose de classer des sélecteurs, d'associer chaque test à son objectif et d'écrire une assertion de titre. Comparez ensuite un rôle accessible et une classe CSS pour repérer le même bouton. Prédisez lequel survivra à un changement de langue, puis à une refonte graphique. Quelle information une capture limitée au bouton ferait-elle perdre ?

## Ressources — tous niveaux

[Sélecteurs de la série](../helpers/selectors.ts) · [Configuration et rapports](../playwright.config.ts) · [Évolutions de l'interface en v0.11](../WHATS-NEW-v0.11.md)
