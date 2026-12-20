# Playwright 02 — Quand la bonne adresse mène au mauvais diagnostic

[← 01 — Découverte](../01-decouverte/README.md) · [↑ Playwright et Open WebUI](../README.md) · [03 — Chat et réponses progressives →](../03-chat-streaming/README.md)

Le lien « Réglages » apparaît. Le test le voit et réussit. Trois secondes plus tard, une redirection ramène le navigateur à l'accueil et le lien disparaît. Sur une machine un peu plus lente, le même test échoue. Lequel des deux résultats décrit les réglages que l'utilisateur peut ouvrir ?

Après les premiers sélecteurs, ce module invite à suivre une session d'une page à l'autre. On y apprend à séparer trois questions. Le navigateur a-t-il retrouvé la session ? Quel espace le compte peut-il ouvrir ? Quelle partie de cet espace le test vérifie-t-il vraiment ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Partez de la carte des routes dans le carnet. Pour suivre une redirection, ouvrez [les deux onglets Général](#deux-onglets-général). Pour analyser un échec, comparez le dernier écran à l'adresse demandée.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 02 | [Navigation et authentification](02-Navigation-Auth-QA-OWUI.ipynb) | Distinguer une session restaurée, une route demandée et une fonction disponible à l'écran. | Après le module 01 | [Choisir un repère durable](#deux-onglets-général) |

La [préparation commune](../fixtures/auth.setup.ts) remplit le formulaire, attend la redirection et enregistre l'état du navigateur. Les [scénarios de navigation](02-navigation-auth.spec.ts) repartent de cet état. `storageState` permet notamment de retrouver les cookies et le stockage local. Les données de `sessionStorage` ne sont pas restaurées par ce mécanisme.

Le premier scénario attend le sélecteur de modèles et vérifie que la page de connexion n'est plus visible. Les suivants explorent l'administration, les bases de connaissances, les modèles personnalisés, les consignes, les fonctions et les canaux. Pour les bases de connaissances, l'assertion porte seulement sur la visibilité du corps de page. Une liste vide pourrait donc passer inaperçue.

## Approfondissements — Licence avancée

### Deux onglets Général

Depuis la [version 0.11](../WHATS-NEW-v0.11.md), l'adresse des réglages peut rediriger vers l'accueil et ouvrir une fenêtre à onglets. Le fichier de tests rapporte une observation précise. Le lien apparaît à 7,5 s et disparaît à 10,7 s. Le test actuel attend jusqu'à trente secondes que l'adresse change et tolère l'expiration de ce délai pour les anciennes versions. La condition décisive vient ensuite.

« Général » peut désigner les préférences personnelles ou les réglages d'administration. L'onglet « Authentification » distingue ces deux espaces. Essayez de justifier le choix de ce repère avant de lire son [sélecteur](../helpers/selectors.ts).

## Installation — tous niveaux

Prévoyez deux à trois heures. Le carnet Python lit les huit scénarios sur disque. La sortie enregistrée signale l'absence de `node_modules`. Pour obtenir aussi l'inventaire Playwright, suivez [l'installation du module 01](../01-decouverte/README.md), puis lancez cette commande depuis le dossier de la série.

```bash
npx playwright test 02-navigation-authentification --list
```

Sur une instance de cours, `npm run test:module2` suppose un compte de test ayant les droits nécessaires aux contrôles d'administration. Gardez `.auth/owui.json` privé. Si la préparation rencontre un statut HTTP 429, examinez d'abord la fréquence des connexions avant d'interpréter les résultats de navigation.

## Pour aller plus loin — Recherche

Le bilan simulé du carnet attribue un échec à un changement de libellé. Après les exercices sur les routes et l'assertion d'URL, imaginez deux captures prises de part et d'autre de la redirection. Quel élément permettrait de conclure que la bonne fenêtre est ouverte, même si les deux adresses diffèrent ?

## Ressources — tous niveaux

[Parcours de contrôle qualité](../00-Parcours-QA-OWUI.ipynb) · [Distinguer une panne de service d'un défaut du test](../TRIAGE-INFRA-VS-TEST.md)
