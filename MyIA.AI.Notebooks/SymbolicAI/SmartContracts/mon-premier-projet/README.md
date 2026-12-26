# Premier projet Foundry — jusqu’où peut descendre un compteur ?

[↑ Contrats intelligents](../README.md) · [SC-01 · Prendre en main Foundry](../00-Foundations/SC-01-Setup-Foundry-Python.ipynb) · [Préparer les outils](../scripts/README.md)

Le compteur vaut zéro. Vous demandez de retirer une unité, puis vous relisez zéro. Deux explications restent possibles. Le contrat a pu accepter l’appel en laissant le compteur inchangé. Il a aussi pu refuser l’opération. **Comment distinguer ces deux comportements dans un test ?**

L’exercice de SC-01 commence ici, dans [`Counter.sol`](src/Counter.sol). Le carnet affiche les sources d’un premier exemple nommé `Hello`. Dans ce projet, on suit une valeur entière et on apprend à vérifier à la fois le changement d’état et le motif d’un refus.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Crayon en main, [prévoyez le résultat des appels](#suivre-le-compteur), puis confrontez vos réponses aux assertions. Pour exécuter les tests, [vérifiez les imports](#retrouver-la-bibliothèque-de-test) dans ce projet avant de [compiler](#compiler-et-tester-en-local).

## Suivre le compteur

Le contrat conserve un entier non signé `uint256`. À la création, il vaut zéro. Appelez deux fois `increment()` puis une fois `decrement()`. La suite des états est `0 → 1 → 2 → 1`. La déclaration publique de `count` donne automatiquement une fonction de lecture `count()`. Le contrat en définit une seconde, `getCount()`.

Dans [`Counter.t.sol`](test/Counter.t.sol), `setUp()` crée un compteur neuf pour chaque test. On peut donc lire les quatre expériences dans n’importe quel ordre.

| Test | Observation attendue | Ce qu'on y apprend |
|---|---|---|
| `testIncrement` | Les lectures donnent 0, puis 1, puis 2. | Vérifier aussi l’état initial et la valeur intermédiaire. |
| `testDecrement` | Après deux ajouts et un retrait, il reste 1. | Préparer l’état nécessaire pour isoler l’opération étudiée. |
| `testDecrementZero` | Le retrait à zéro échoue avec `Cannot decrement below zero`. | Annoncer à Foundry le refus attendu avant de provoquer l’appel. |
| `testPublicGetter` | Les deux lectures donnent 1 après un ajout. | Comparer une valeur connue et l’accord des deux accès au même état. |

La condition `require(count > 0, …)` intervient avant la soustraction. Si l’on se contentait du contrôle arithmétique de Solidity, le retrait à zéro échouerait encore, avec un autre motif. C’est pourquoi `vm.expectRevert` précise ici le message attendu.

## Approfondissements — Licence et Master

### Retrouver la bibliothèque de test

Placez-vous dans `mon-premier-projet`. La [configuration locale](foundry.toml) cherche les bibliothèques dans `lib/`. Le test importe `forge-std/Test.sol` et le script de création importe `forge-std/Script.sol`. La seule présence de `forge` dans le terminal ne résout aucun de ces imports.

Le [script principal du cours](../scripts/setup.sh) installe `forge-std` dans le projet voisin `foundry-lib`. Si le fichier `../foundry-lib/lib/forge-std/src/Test.sol` existe et si `lib/forge-std` est libre, vous pouvez réutiliser cette copie sous Linux, macOS ou WSL. Le chemin du lien part du dossier `lib` qui va le contenir.

```bash
mkdir -p lib
ln -s ../../foundry-lib/lib/forge-std lib/forge-std
```

Vérifiez que `lib/forge-std/src/Test.sol` est maintenant lisible. Si la bibliothèque manque aussi dans le projet voisin, installez la version de [référence du cours](../foundry-lib/foundry.lock) dans le projet courant avec `forge install --no-git foundry-rs/forge-std@v1.15.0`. Cette autre option télécharge la dépendance dans `lib/`.

### Compiler et tester en local

Le contrat et ses tests demandent une version compatible avec `^0.8.28`. Le projet ne fixe aucune version précise du compilateur. Pour reproduire l’essai avec Solidity 0.8.28, utilisez les commandes suivantes. Le premier lancement peut télécharger le compilateur.

```bash
forge build --use 0.8.28
forge test --use 0.8.28 -vv
forge fmt --check
```

Avec Forge 1.7.1, Solidity 0.8.28 et `forge-std` 1.15.0, les quatre tests passent sur une copie locale du projet reliée à la bibliothèque voisine. L’option `--check` contrôle le format sans réécrire les fichiers. Le [script de création](script/Counter.s.sol) contient une séquence de diffusion. Les tests se suffisent à eux-mêmes et ne demandent ni compte ni déploiement.

Pour poursuivre, proposez un cinquième test qui ramène le compteur de 1 à 0, provoque le refus, puis relit la valeur. Le [guide des tests Foundry](https://book.getfoundry.sh/forge/tests) détaille les assertions disponibles, et le [Foundry Book](https://book.getfoundry.sh/) documente l’ensemble des commandes `forge`.

## Auteurs

Nabil Chartouni, Lucas Majerczyk, Wilfrid Wangon Zekou — TP Smart Contracts 2026.
