# D’une chaîne à l’autre — où vit l’état et qui peut le modifier ?

[← Confidentialité et cryptographie](../04-Privacy-Cryptography/README.md) · [↑ SmartContracts](../README.md) · [Déploiement et gouvernance →](../06-Real-World/README.md)

Alice possède 75 unités. Elle en envoie 30 à Bob et paie une unité de frais. Son solde passe à 44. Pour expliquer le résultat, faut-il ouvrir sa fiche dans un registre ou retrouver les deux sorties de transactions qu’elle peut encore dépenser ?

La question paraît comptable. Elle décide pourtant de la forme d’un programme. Sur une chaîne, on modifie une valeur dans un contrat. Sur une autre, on consomme une sortie antérieure et on en crée de nouvelles. Ailleurs, le compilateur contrôle ce qu’il est permis de faire d’un objet, ou le programme reçoit la liste des comptes sur lesquels il va agir.

Si vous connaissez les [bases de Solidity](../01-Solidity-Foundation/README.md), commencez par conserver la machine virtuelle d’Ethereum et changer seulement le langage. Vous pourrez ensuite isoler ce qui change avec le registre, la représentation de la valeur et les règles de propriété.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les carnets se lisent dans l’ordre ou par comparaison de deux modèles.

- **Vous découvrez** le sujet en suivant [le parcours de Vyper à Solana](#parcours-principal--licence).
- **Vous creusez un palier** en ouvrant [les expériences](#approfondissements--licence-avancée). Les versions de 21 et 22 permettent de garder le même problème en changeant de langage hôte.
- **Vous cherchez la recherche en cours** dans [Pour aller plus loin](#pour-aller-plus-loin--recherche), autour des différentes façons de garantir la conservation d’un actif.

## Objectifs d’apprentissage

À l’issue de cette partie, vous pourrez :

1. Comparer les modèles de comptes, d’UTXO et de ressources ainsi que leurs modes de consensus.
2. Suivre l’évaluation de scripts Bitcoin simples avec le mini-interpréteur du carnet.
3. Expliquer des compromis d’expressivité, de sécurité et de performance entre modèles de chaîne.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 18 | [Vyper sur la machine virtuelle d’Ethereum](SC-18-Vyper-Python.ipynb) | Retrouver un contrat de stockage familier et repérer ce que le langage autorise à exprimer. | Licence | [Le stockage local](#autour-de-18--changer-de-langage) |
| 19 | [Le registre XRP](SC-19-Ripple-XRP-Python.ipynb) | Distinguer un paiement, une ligne de confiance, une offre et un canal de paiement. | Licence | [Le résultat inscrit au registre](#autour-de-19--lire-un-paiement) |
| 20 | [Bitcoin et son langage à pile](SC-20-Bitcoin-Scripting-Python.ipynb) | Reconstituer un solde à partir de sorties disponibles et lire les conditions qui en permettent la dépense. | Licence | [La monnaie rendue](#autour-de-20--rendre-la-monnaie) |
| 21 | Move sur Sui · [Python](SC-21-Move-Sui-Python.ipynb) · [Rust](SC-21-Move-Sui-Rust.ipynb) · [C#](SC-21-Move-Sui-CSharp.ipynb) | Examiner ce que le type d’une ressource permet de copier, de conserver ou de laisser disparaître. | Licence avancée | [Les deux paquets Move](#autour-de-21--interroger-le-compilateur) |
| 22 | Solana et Anchor · [Python](SC-22-Solana-Anchor-Python.ipynb) · [Rust](SC-22-Solana-Anchor-Rust.ipynb) · [C#](SC-22-Solana-Anchor-CSharp.ipynb) | Séparer le programme qui exécute une instruction du compte qui porte les données. | Licence avancée | [L’autorité du compteur](#autour-de-22--retrouver-le-bon-compte) |

## Approfondissements — Licence avancée

### Autour de 18 — Changer de langage

Le contrat de stockage reprend une expérience du [premier carnet de Solidity](../01-Solidity-Foundation/SC-03-Solidity-Basics-Python.ipynb). Sa valeur passe de 42 à 100 et le propriétaire reste le compte qui l’a déployé. Le carnet compile le code avec Vyper 0.4.3 et affiche pour le déploiement sur Anvil une consommation de 165 655 unités de gaz.

Vyper est volontairement restrictif, sans héritage ni assembleur en ligne, pour réduire la surface d’attaque et faciliter l’audit. La machine virtuelle étant la même, on peut concentrer la comparaison sur le code source. Où lit-on les droits d’accès ? Comment organiser le contrat de jeton quand le langage exclut l’héritage de classes à la manière de Solidity ? L’exercice consiste à retrouver la règle derrière la syntaxe. Le coût d’un seul déploiement dépend aussi du contrat et des options de compilation.

### Autour de 19 — Lire un paiement

Sur le réseau de test du XRP Ledger, Alice envoie 25 XRP. Son solde passe de 100 à 74,999990. La différence avec 75 correspond aux frais de dix *drops*, le millionième de XRP étant l’unité de base du registre. On peut reconstituer ce bilan à partir des soldes et du reçu. Le XRP Ledger n’emploie ni minage ni mise : un registre est validé quand au moins 80 % des validateurs d’une liste de confiance (*Unique Node List*, ou UNL) s’accordent sur les mêmes transactions.

Le registre sait aussi inscrire une relation de crédit. Dans l’exemple, Bob ouvre une ligne de confiance pour recevoir des euros émis par Alice. Le carnet montre ensuite le dépôt d’une offre dans le carnet d’ordres de l’échange décentralisé intégré au registre. Une offre acceptée par le registre peut encore attendre sa contrepartie.

Le même soin s’applique aux canaux de paiement. La sortie atteste l’ouverture du canal de test et les demandes de paiement hors chaîne sont simulées. Une dernière section décrit le principe des *Hooks*, l’équivalent des contrats intelligents, que le réseau principal XRPL n’a pas activé et qui sont en production sur Xahau.

### Autour de 20 — Rendre la monnaie

Revenons aux 75 unités du début. Dans le modèle local, Alice possède deux sorties de transactions encore disponibles, ou *UTXO*, de 50 et 25. Pour payer Bob, elle dépense celle de 50 en entier. Une nouvelle sortie de 30 revient à Bob et une autre de 19 à Alice. L’unité manquante paie les frais. La sortie de 25 est restée intacte. Alice peut donc encore dépenser $25+19=44$.

Le mini-interpréteur permet ensuite de suivre la pile pendant l’évaluation des conditions de dépense. Bitcoin Script n’a pas de boucles : ce langage est volontairement non Turing-complet, et toute évaluation se termine. Les scripts avancés ajoutent une signature à plusieurs clés (deux sur trois), un verrou temporel et P2SH, où la sortie ne porte que le condensat du script. Une autre cellule assemble une représentation de transaction de 117 octets. L’interpréteur, la signature simulée et la sérialisation servent à étudier les étapes du traitement. Aucune transaction de cette expérience n’a été soumise au réseau Bitcoin.

### Autour de 21 — Interroger le compilateur

Move est né chez Meta, pour le projet Diem. Pour suivre un objet dans ce langage, demandez d’abord quelles opérations son type autorise. Les capacités `copy`, `drop` et `store` régissent respectivement la copie, l’abandon d’une valeur et son stockage dans une autre structure. Sur Sui, `key` intervient dans la définition d’un objet doté d’une identité.

Ouvrez côte à côte les deux paquets partagés par les trois carnets.

- Le [paquet principal](sc21-move-sui/) fournit une monnaie, un objet de collection et un séquestre. Les [tests Move](sc21-move-sui/tests/sc21_sui_tests.move) suivent notamment un objet de sa création à sa destruction et vérifient que le séquestre refuse l’intervention d’un tiers. Les trois sorties de compilation et de test rapportent cinq réussites.
- Le [paquet de contre-exemples](sc21-move-sui-violations/) met le système de types à l’épreuve. Dans [le cas du badge](sc21-move-sui-violations/sources/public_transfer_without_store.move), l’absence de `store` empêche la compilation du transfert public. Identifiez à quel moment la règle intervient, avant même qu’une transaction puisse exister.

Chaque langage hôte appelle le même compilateur, et les trois carnets s’arrêtent avec un message s’il manque. Le carnet C# le lance comme un processus, sans paquet NuGet. Pour la sérialisation locale, Python avec `pysui` et C# avec la bibliothèque standard encodent aussi la même adresse sur 32 octets en BCS. Le carnet Rust se concentre sur le travail du compilateur et les tests.

### Autour de 22 — Retrouver le bon compte

Sur Solana, le programme du compteur reçoit un compte qui contient la valeur et l’autorité autorisée à la modifier. Le modèle local fait passer le compteur de 0 à 1, puis à 2, avant de le ramener à 1. Une instruction émise sous une autre autorité est refusée.

Comment retrouver le compte associé à un utilisateur ? La simulation d’une adresse dérivée du programme, ou PDA, produit deux fois le même résultat pour Alice et un autre pour Bob. Elle utilise une convention simplifiée. Pour obtenir une adresse utilisable sur Solana, il faudrait appliquer les règles du SDK. Les extraits Anchor sur les appels entre programmes, ou CPI, sont donnés à lire. La sortie du jumeau C# contrôle les exemples et les simulations, sans compilation Anchor.

## Installation — tous niveaux

Avec Python 3.10 ou plus récent, installez JupyterLab et `ipykernel` dans un environnement dédié. Depuis ce répertoire, `jupyter lab SC-20-Bitcoin-Scripting-Python.ipynb` ouvre l’expérience comptable qui se suffit de la bibliothèque standard. La comparaison avec `python-bitcoinlib` est facultative.

| Expérience | Environnement de reproduction |
|---|---|
| Vyper | `python -m pip install vyper web3` et un nœud local `anvil`. Gardez [le module de suivi des transactions](../web3_tx.py) dans le répertoire parent. |
| XRP Ledger | `python -m pip install xrpl-py`. Les appels au réseau de test nécessitent une connexion et des comptes alimentés en fonds de test. |
| Move | Gardez les paquets voisins du carnet. Rendez `sui` accessible dans le `PATH` du noyau ou indiquez son chemin dans `SUI_BIN`. Pour la partie Python, installez aussi `pysui`. |
| Solana | Les simulations se lisent dans le noyau choisi. Compiler et tester les programmes Anchor demanderait en plus Rust, les outils Solana et Anchor, ce dernier par son gestionnaire de versions `avm`. |

Les jumeaux utilisent le noyau Rust ou .NET Interactive avec .NET 10. Les sorties de 21 proviennent de Sui CLI 1.85.2 pour Windows, appelé directement pour Python et C# et depuis WSL pour Rust. Avec le CLI Linux natif de la même version, `sui move build` et `sui move test` réussissent sur le paquet [`sc21-move-sui`](sc21-move-sui/) ; les carnets eux-mêmes n’y ont pas été exécutés. Les sous-chemins du [fichier de verrouillage](sc21-move-sui/Move.lock) s’écrivent avec `/`, car un CLI Linux refuse les antislashs. La compilation des dépendances peut demander un téléchargement. Les tests Move restent locaux.

## Pour aller plus loin — Recherche

Reprenez la règle « une même valeur ne doit pas être dépensée deux fois ». Que faut-il conserver pour la vérifier ? Dans le modèle UTXO, on examine les sorties encore disponibles. Dans Move, on peut interdire la copie d’une ressource dès la définition de son type. Une ressource impossible à copier peut toutefois être créée par une opération autorisée. Il faut donc étudier aussi les règles d’émission.

Comparez ce raisonnement à celui d’un [jeton ERC-20](../02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb). Puis suivez [le passage entre deux chaînes](../06-Real-World/SC-23-Cross-Chain-Python.ipynb). Comment compter la valeur totale quand un dépôt bloqué sur une chaîne a une représentation échangeable sur une autre ?

## Ressources — tous niveaux

- [Documentation de Vyper](https://docs.vyperlang.org/) et [mécanismes du XRP Ledger](https://xrpl.org/docs/concepts).
- [Guide des transactions Bitcoin](https://developer.bitcoin.org/devguide/transactions.html).
- [The Move Book](https://move-book.com/) et [documentation de Sui](https://docs.sui.io/).
- [Comptes et programmes Solana](https://solana.com/docs/core) et [documentation d’Anchor](https://www.anchor-lang.com/docs).


[↑ SmartContracts](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
