# Solidity — que reste-t-il après un appel ?

[← Fondations](../00-Foundations/README.md) · [↑ SmartContracts](../README.md) · [Solidity avancé →](../02-Solidity-Advanced/README.md)

Le solde d’Alice vaut 1 000. Une fonction le porte à 2 000, une autre lui attribue 9 999. Les deux appels aboutissent. Quand on interroge le contrat, le solde vaut toujours 2 000. Où est passée la dernière écriture ?

Pour répondre, il faut suivre une valeur depuis son entrée dans une fonction jusqu’à la lecture suivante. On apprend d’abord à distinguer ce que le contrat conserve, ce qu’il reçoit et ce qu’il calcule en cours de route. Puis on se demande qui peut modifier cette valeur, quelles règles le contrat hérite de ses parents et quelle trace une opération laisse aux applications qui la suivent.

Le parcours s’adresse à qui sait déjà [compiler un contrat, le déployer et l’interroger](../00-Foundations/SC-02-Setup-Web3py-Python.ipynb). Vous pouvez y écrire vos premières lignes de Solidity. Les expériences utilisent les comptes de test d’Anvil, sur une chaîne locale.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le parcours suit la vie d’une donnée. Les approfondissements permettent de revenir sur une expérience précise.

- **Vous découvrez** Solidity en suivant les [carnets 03 à 06](#parcours-principal--licence). Choisissez Python ou C# pour les deux premiers.
- **Vous creusez un palier** en comparant [les écritures, les appels et leurs traces](#approfondissements--licence-avancée).
- **Vous cherchez la recherche en cours** dans [Pour aller plus loin](#pour-aller-plus-loin--recherche), où un exemple de transfert devient une propriété à vérifier.

## Objectifs d’apprentissage

À l’issue de cette partie, vous pourrez :

1. Écrire un contrat simple en choisissant ses types et conversions.
2. Choisir une localisation des données et une visibilité, puis comparer leurs coûts en gaz.
3. Composer des comportements par héritage et interfaces.
4. Expliquer un refus avec les mécanismes d’erreur et retrouver une opération dans les événements.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 03 | Types et variables · [Python](SC-03-Solidity-Basics-Python.ipynb) · [C#](SC-03-Solidity-Basics-CSharp.ipynb) | Choisir le type d’une valeur et reconnaître ce qui subsiste entre deux appels. | Découverte | [Le moment de la lecture](#autour-de-03--attendre-le-reçu) |
| 04 | Fonctions et état · [Python](SC-04-Functions-State-Python.ipynb) · [C#](SC-04-Functions-State-CSharp.ipynb) | Suivre une modification dans une structure et mesurer ce que coûte la copie des arguments. | Licence | [Le solde d’Alice](#autour-de-04--modifier-une-copie) |
| 05 | [Héritage et interfaces](SC-05-Inheritance-Python.ipynb) | Composer plusieurs comportements et suivre le chemin d’un appel à `super`. | Licence | [La pause des transferts](#autour-de-05--composer-les-règles) |
| 06 | [Erreurs et événements](SC-06-Errors-Events-Python.ipynb) | Expliquer un refus et retrouver une opération dans les journaux du contrat. | Licence | [La trace d’une commande](#autour-de-06--retrouver-une-commande) |

## Approfondissements — Licence avancée

### Autour de 03 — Attendre le reçu

Le contrat `StateVariables` contient d’abord la valeur 42. Après `setData(100)`, une seconde lecture rend 100. Pour interpréter ce résultat, distinguez l’instant où le nœud accepte la transaction de celui où elle figure dans un bloc. Entre les deux, une lecture peut encore rendre 42.

Les carnets Python s’appuient sur [`transact_and_wait`](../web3_tx.py). Cette fonction attend le reçu et signale l’échec lorsque le reçu porte un statut nul. Le reçu permet aussi de retrouver la consommation de gaz, l’unité qui mesure le travail demandé à la machine virtuelle.

Reprenez les exemples sur les entiers, les booléens, les adresses, les suites d’octets et les chaînes de caractères. Pour chaque valeur, essayez de prédire si un nouvel appel pourra la relire. Une variable locale disparaît à la fin de l’appel. Une variable d’état reste accessible au contrat dans les blocs suivants.

Le carnet Python aborde aussi les conversions de types. Convertir explicitement un `uint256` trop grand en `int256` change son signe sans annuler l’exécution : la borne se vérifie avant la conversion.

### Autour de 04 — Modifier une copie

`updateBalanceGood` conserve une référence `storage` vers la fiche d’Alice. L’écriture de 2 000 atteint donc la fiche du contrat. Dans `updateBalanceBad`, la fonction travaille sur une copie en `memory`. À la fin de l’appel, la copie portant 9 999 disparaît avec la mémoire de travail.

Ce choix a aussi un coût en lecture. Les deux versions du carnet additionnent les entiers de 1 à 5 et trouvent 15. Le jumeau C# affiche les estimations de gaz pour les mêmes entrées. La fonction `public` qui reçoit un tableau en `memory` demande 25 761 unités, la fonction `external` qui lit les arguments en `calldata` en demande 24 286. Les deux signatures diffèrent à la fois par leur visibilité et par le traitement des données. Pour isoler le coût de la copie, comparez `memory` et `calldata` à visibilité et calcul identiques, puis faites varier la taille du tableau.

La visibilité (`public`, `external`, `internal` ou `private`) détermine qui peut appeler une fonction. `view` et `pure` précisent ses rapports avec l’état, `payable` permet de recevoir de l’éther. Les exemples guidés de banque et de mise en pause préparent les exercices du coffre, de la calculatrice et du registre.

### Autour de 05 — Composer les règles

Un jeton hérite d’une règle de propriété et d’un mécanisme de pause. Le transfert de 500 unités aboutit, puis un transfert tenté pendant la pause échoue. Pour savoir où s’applique chaque condition, remontez des fonctions du jeton vers les contrats dont il hérite.

Une interface indique les opérations qu’un autre contrat peut appeler. L’héritage apporte aussi une mise en œuvre. Un contrat `abstract` se place entre les deux : il peut fournir du code et laisser des fonctions à écrire. `virtual` autorise la redéfinition d’une fonction, `override` la déclare chez l’enfant. Quand plusieurs parents redéfinissent la même fonction, la linéarisation C3 détermine la suite des appels à `super`. Dans l’exemple en losange, `D.foo()` construit la chaîne `A B C D`. Comparez l’ordre d’entrée dans les fonctions à celui dans lequel les lettres sont ajoutées au retour.

### Autour de 06 — Retrouver une commande

Pour une commande réussie, un programme extérieur peut filtrer les événements par identifiant de commande, acheteur ou vendeur. Ces champs portent le mot-clé `indexed`. Le montant de 500 et la référence `PROD-001` se lisent ensuite dans les données de l’événement. Ce partage dépend des questions que l’application voudra poser au journal.

Que voit-elle en cas d’échec ? `require` vérifie une condition, `revert` interrompt l’exécution avec une raison éventuellement structurée et `assert` exprime une propriété interne censée tenir. Depuis Solidity 0.8.4, un contrat peut aussi déclarer ses propres erreurs, comme `error InsufficientBalance(uint256 available, uint256 required)` : les données d’annulation portent alors un identifiant de quatre octets et les paramètres, ce qui coûte moins de gaz qu’un message texte. Une annulation efface les écritures et les événements de la partie annulée. Le gaz déjà consommé reste à la charge de l’émetteur. Le dernier exemple montre comment le contrat appelant peut traiter l’échec d’un appel externe avec `try/catch`.

## Installation — tous niveaux

Suivez les [fondations](../00-Foundations/README.md) pour installer Foundry, puis lancez `anvil` dans un terminal dédié. Vérifiez que le nœud écoute sur `127.0.0.1:8545` et annonce la chaîne locale `31337`. Les comptes y sont préfinancés en éther fictif. Aucune clé d’API ni aucun fonds réel n’est nécessaire, et les sorties enregistrées viennent d’exécutions sur un nœud local de ce type. Si `anvil` n’est pas lancé, les carnets Python s’arrêtent dès la connexion, sur une assertion qui demande de le démarrer.

Depuis le répertoire de cette série, dans un environnement Python 3.10 ou plus récent, lancez le premier carnet. Conservez l’arborescence du dépôt pour que Python retrouve le module partagé dans le dossier parent.

```bash
python -m pip install jupyterlab ipykernel web3 py-solc-x
jupyter lab SC-03-Solidity-Basics-Python.ipynb
```

Le premier lancement peut télécharger `solc` 0.8.28. Les jumeaux C# de 03 et 04 utilisent le même nœud, .NET 9 avec .NET Interactive, `Nethereum.Web3` 7.1.0 restauré par NuGet et `solc` 0.8.28 accessible dans le `PATH`.

## Pour aller plus loin — Recherche

Si le destinataire reçoit 500 unités, que peut-on affirmer de la quantité totale de jetons ? Il faut encore regarder le solde de l’émetteur et distinguer un transfert d’une création ou d’une destruction. [Le carnet sur les standards de jetons](../02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb) et ses [prolongements en Lean](../02-Solidity-Advanced/README.md) (lake [`erc20_lean`](../erc20_lean/README.md)) donnent un cadre à cette question de conservation.

L’autre piste est expérimentale. Relevez séparément les estimations de gaz et les consommations inscrites dans les reçus en gardant la version du compilateur et ses options constantes. [Les origines des chaînes de blocs](../00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb) éclairent la raison économique de cette comptabilité.

## Ressources — tous niveaux

- [Documentation de Solidity](https://docs.soliditylang.org/), pour les types de référence, l’héritage et les événements.
- [Foundry Book](https://getfoundry.sh/), pour manipuler une chaîne locale et lire ses reçus.
- [Ethereum Yellow Paper](https://ethereum.github.io/yellowpaper/paper.pdf) (G. Wood), pour le modèle d’exécution de la machine virtuelle.


[↑ SmartContracts](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
