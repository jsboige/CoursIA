# Déploiement et gouvernance — que peut-on encore annuler ?

[← Autres modèles de chaîne](../05-Alternative-Chains/README.md) · [↑ SmartContracts](../README.md)

Une assemblée vote le passage d’un tarif de 5 à 50. Un second vote le ramène à 5. À la fin de l’expérience, la lecture du contrat rend exactement la valeur de départ. Pourtant, trois usagers ont payé trop cher et aucun n’a été remboursé. Que faudrait-il observer pour raconter toute l’histoire ?

La fin du parcours SmartContracts apprend à distinguer ce qu’on a programmé, ce qu’on a effectivement envoyé à un réseau et ce qui reste inscrit après l’opération. On suit d’abord un actif entre deux registres simulés. On lit ensuite un paiement sur un réseau de test, on établit un budget de déploiement et on prépare un projet de vote. Pour comprendre ce qu’une décision collective engage, on revient enfin sur une chaîne locale où chaque reçu est disponible.

Ce parcours suppose de savoir lire un contrat Solidity et une transaction. Le carnet 23 demande d’avoir terminé les carnets [SC-3](../01-Solidity-Foundation/SC-03-Solidity-Basics-Python.ipynb) à [SC-10](../02-Solidity-Advanced/SC-10-Account-Abstraction-Python.ipynb) ; le 25 vient après le 24, et le projet 26 mobilise toute la série. Un envoi sur un réseau principal ne se tente qu’après un essai sur un réseau de test. Pour le dernier carnet, reprenez le [mécanisme de gouvernance de 09](../02-Solidity-Advanced/SC-09-DAO-Governance-Python.ipynb).

> **Avant toute exécution.** Les carnets 24 et 25 lisent tous deux `DEPLOYER_PRIVATE_KEY`. Avec une clé approvisionnée et une connexion, la cellule de déploiement de 25 peut envoyer une transaction sur un réseau principal et engager des fonds réels. Pour étudier les sorties et les estimations, laissez cette variable absente du noyau et de ses fichiers `.env`. Le carnet 27 utilise uniquement les comptes locaux d’Anvil.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Vous pouvez lire les résultats enregistrés sans connecter de portefeuille.

- **Vous découvrez** le parcours en suivant [les carnets 23 à 27](#parcours-principal--licence).
- **Vous creusez un palier** en revenant sur [les reçus, les hypothèses de coût et les exercices](#approfondissements--licence-avancée).
- **Vous cherchez la recherche en cours** dans [Pour aller plus loin](#pour-aller-plus-loin--recherche), autour du quorum et de la réversibilité.

## Objectifs d’apprentissage

À l’issue de cette partie, vous pourrez :

1. Distinguer les étapes d’un déploiement sur réseau de test puis sur réseau principal, y compris la vérification du code source.
2. Décomposer un projet de vote en contrat, confidentialité, preuve et tests, en identifiant ce qui reste à intégrer.
3. Mesurer les coûts d’une décision et distinguer le retour d’un paramètre de l’annulation de ses effets.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 23 | Pont entre chaînes · [Python](SC-23-Cross-Chain-Python.ipynb) · [Rust](SC-23-Cross-Chain-Rust.ipynb) · [C#](SC-23-Cross-Chain-CSharp.ipynb) | Suivre les deux écritures qui représentent un même actif dans un modèle de pont. | Licence | [L’aller-retour simulé](#autour-de-23--compter-un-actif-une-seule-fois) |
| 24 | [Réseaux de test](SC-24-Testnet-Deploy-Python.ipynb) | Distinguer une compilation locale, un envoi et un paiement confirmé. | Licence | [La preuve du paiement](#autour-de-24--lire-les-deux-sorties) |
| 25 | [Coût sur les réseaux principaux](SC-25-Mainnet-Deploy-Python.ipynb) | Reconstituer une estimation et retrouver les hypothèses dont elle dépend. | Licence avancée | [Les unités du budget](#autour-de-25--dater-une-estimation) |
| 26 | [Projet de vote vérifiable](SC-26-Final-Project-Python.ipynb) | Articuler la gouvernance, la confidentialité du scrutin et les tests dans un cahier de projet. | Master | [Les étapes à réaliser](#autour-de-26--préparer-un-scrutin) |
| 27 | [Dette et irréversibilité](SC-27-Dette-Irreversibilite-Python.ipynb) | Refaire un vote en sens inverse et mesurer ce que le retour au tarif initial laisse à la charge des usagers. | Master | [Le registre des coûts](#autour-de-27--refaire-le-vote) |

## Approfondissements — Licence avancée

### Autour de 23 — Compter un actif une seule fois

Alice immobilise 100 unités sur la chaîne de départ et reçoit 100 unités représentatives sur la chaîne d’arrivée. Si l’on additionne les deux inscriptions comme deux avoirs disponibles, on double sa richesse sur le papier. Pour revenir, elle rend les unités représentatives, qui sont détruites. Le pont libère alors le dépôt. Le montant immobilisé et la quantité représentée retombent ensemble à zéro.

Ce scénario provient d’un travail pratique étudiant repris dans les trois versions du carnet. La simulation s’exécute en mémoire. Les extraits Solidity qui présentent CCIP, la messagerie entre chaînes de Chainlink, sont fournis à la lecture. Le résultat du simulateur concerne sa comptabilité interne. Le passage effectif d’un message entre deux réseaux reste à expérimenter.

Le carnet passe aussi en revue les attaques propres aux ponts : réentrance d’une chaîne à l’autre, double dépense, oracle manipulé, faille du contrat de pont. Son exemple guidé, une solution d’étudiants à signature ECDSA, empêche le rejeu d’un message avec un numéro d’opération unique (*nonce*) et l’identifiant de chaîne placé dans le condensat signé. L’exercice l’étend à un pont à plusieurs validateurs.

### Autour de 24 — Lire les deux sorties

Du côté de Sepolia, `SimpleStorage` compile. Le carnet affiche l’interface du contrat et la longueur du code produit. Faute de configuration, le déploiement et l’interaction sont omis. Il manque donc une adresse issue d’un déploiement confirmé pour interroger cette instance.

Du côté du XRP Ledger, la sortie du réseau de test rapporte un paiement de 25 XRP. Le destinataire reçoit 25 000 000 de *drops* et l’expéditeur en dépense 25 000 010. Les dix unités d’écart sont les frais. Le [carnet consacré au registre XRP](../05-Alternative-Chains/SC-19-Ripple-XRP-Python.ipynb) permet de retrouver la même opération à partir des soldes.

### Autour de 25 — Dater une estimation

Avant le prix vient le choix du réseau. Base et Arbitrum sont des *rollups* optimistes, dont la sécurité s’appuie sur Ethereum. Polygon PoS est une chaîne parallèle (*sidechain*) qui a ses propres validateurs et n’hérite pas de cette sécurité.

Supposons un déploiement consommant 300 000 unités de gaz. Au prix relevé sur Base dans la sortie, environ 0,006 gwei par unité, le produit vaut environ 0,0000018 ETH. Avec l’hypothèse de 2 500 dollars par ETH retenue dans le carnet, cela représente 0,0045 dollar.

Ce calcul combine une quantité supposée, un prix observé à un bloc donné et un taux de conversion choisi. Pour refaire la comparaison avec Polygon et Ethereum, relevez aussi la devise de chaque réseau. Pour actualiser le budget, il faudra relever à nouveau les prix et les taux de conversion. Le carnet compile le contrat et indique que le déploiement est indisponible. Le prix réellement acquitté demanderait un reçu et la prise en compte des frais propres au réseau.

Le carnet propose aussi une liste à parcourir avant un réseau principal : tests verts, essai préalable sur Sepolia, aucune clé privée en clair dans le code, gaz estimé avant de signer, contrat mandataire (*proxy*) s’il doit évoluer, portefeuille à plusieurs signatures pour les montants importants. La vérification du code source sur [BaseScan](https://basescan.org/) ou [PolygonScan](https://polygonscan.com/) reste une étape manuelle.

### Autour de 26 — Préparer un scrutin

Le projet demande de construire une application de vote. Pour le découper, partez des questions qu’un électeur ou un observateur pourrait poser.

| Question | Travail à relier au projet |
|---|---|
| Qui peut voter et quand la décision prend-elle effet ? | Reprendre les règles de [gouvernance](../02-Solidity-Advanced/SC-09-DAO-Governance-Python.ipynb) pour spécifier le contrat. |
| Comment protéger le bulletin au cours du dépouillement ? | Décrire ce qui doit rester confidentiel à partir du [chiffrement homomorphe](../04-Privacy-Cryptography/SC-16-Homomorphic-Encryption-Python.ipynb). |
| Que peut contrôler une personne extérieure ? | Articuler [preuve de validité](../04-Privacy-Cryptography/SC-15-Zero-Knowledge-Proofs-Python.ipynb) et [vérifiabilité du vote](../04-Privacy-Cryptography/SC-17-E2E-Verifiable-Voting-Python.ipynb). |
| Comment savoir si les pièces fonctionnent ensemble ? | Définir les résultats attendus et les traduire en [tests Foundry](../03-Foundry-Testing/README.md). |
| Où déployer ? | Sur Anvil d’abord, jusqu’à ce que le scrutin complet fonctionne ; Sepolia vient ensuite, en bonus, avec la démarche du [carnet 24](SC-24-Testnet-Deploy-Python.ipynb). |

Le carnet fournit des squelettes de contrat, de preuve et de tests. Le volet de chiffrement signale une dépendance absente dans la sortie enregistrée. L’intégration et la vérification de bout en bout restent à réaliser.

### Autour de 27 — Refaire le vote

La chaîne locale permet de suivre le tarif du début. La proposition est mise au vote pendant cinq blocs. Une fois approuvée, elle attend encore cinq blocs avant de pouvoir être exécutée. Le retour à l’ancien tarif exige une seconde décision, avec ses propres transactions et son propre délai.

| Opération | Valeur du tarif après exécution | Gaz de la boucle, paiements d’usage du délai compris |
|---|---|---|
| Hausse | 50 wei | 849 801 unités |
| Rétablissement | 5 wei | 781 545 unités |

Pour la hausse, la gouvernance seule (proposition, votes, finalisation, exécution) consomme 655 146 unités ; le reste vient des paiements passés pendant le délai.

Pendant la première période au tarif majoré, trois usagers paient chacun 50 wei au lieu de 5. Les 135 wei de supplément restent dans la trésorerie. D’autres paiements ont encore lieu pendant le délai qui précède le retour au tarif initial.

Les reçus permettent de tenir une comptabilité distincte du coût des deux décisions. Les unités de gaz mesurent le travail effectué, les wei une somme d’argent. Il faut le prix du gaz pour passer de l’un à l’autre.

Le carnet étudie ensuite un changement de logique et une migration de fonds. Rétablir un pointeur peut remettre en service l’ancienne logique. Rappeler des fonds déjà transmis peut exiger la coopération de leur destinataire. C’est en examinant **qui a encore le pouvoir d’agir** que l’on peut préciser le sens de « réversible ».

## Installation — tous niveaux

Depuis ce répertoire, préparez un environnement Python dédié et ouvrez le carnet de gouvernance pour commencer en local.

```bash
python -m pip install jupyterlab ipykernel web3 py-solc-x
jupyter lab SC-27-Dette-Irreversibilite-Python.ipynb
```

Pour exécuter 27, lancez au préalable une instance neuve d’`anvil` avec ses comptes de test, sur la chaîne `31337`. Le carnet utilise `solc` 0.8.28 et le [module partagé de suivi des reçus](../web3_tx.py). Le premier téléchargement du compilateur peut nécessiter un accès réseau. Les versions de 23 se lisent avec le noyau Python, Rust ou .NET Interactive correspondant.

Les expériences de 24 et 25 emploient `python-dotenv`, ainsi que `xrpl-py` pour le réseau de test XRP. Les points d’accès sont lus dans `SEPOLIA_RPC`, `BASE_RPC`, `POLYGON_RPC` et `ETH_RPC`. Les requêtes de prix peuvent contacter des services publics. Isolez les environnements de test, gardez les secrets hors du dépôt et examinez chaque cellule d’envoi avant de l’exécuter. Pour 26, le volet de chiffrement importe `phe` et les tests proposés demandent Foundry.

Pour envoyer une transaction sur Sepolia avec 24, renseignez `SEPOLIA_RPC` (une clé gratuite d’Alchemy ou d’Infura) et `DEPLOYER_PRIVATE_KEY` avec une clé de test, puis demandez de l’ETH de test à un distributeur (*faucet*) : [Google Cloud](https://cloud.google.com/application/web3/faucet/ethereum/sepolia) ou [Alchemy](https://sepoliafaucet.com/). Le carnet 25 lit la même variable : cette clé ne doit détenir aucun fonds sur un réseau principal.

## Pour aller plus loin — Recherche

**Une décision unanime peut-elle être rejetée ?** Dans la dernière expérience, dix jetons donnent initialement dix voix et le quorum exige quatre voix favorables. Après la destruction de sept jetons, les trois voix qui restent approuvent la proposition. Elle est rejetée. Le contrat étudié ne prévoit aucun moyen de recréer les jetons manquants.

Reprenez l’expérience sur le papier avec un quorum qui dépend du nombre de jetons en circulation. Dans quels cas la décision redevient-elle possible ? Que devient le pouvoir de chacun quand cette quantité diminue ? Le [parcours de choix social](../../../GameTheory/SocialChoice/README.md), théorème d’Arrow compris, permet de préciser les propriétés que l’on attend d’une règle collective. [Lean](../../Lean/README.md) fournit un cadre pour les énoncer et en étudier les hypothèses.

## Ressources — tous niveaux

- [Documentation de CCIP](https://docs.chain.link/ccip) pour la messagerie entre chaînes.
- [Réseaux de test Ethereum](https://ethereum.org/fr/developers/docs/networks/) et [réseaux de test du XRP Ledger](https://xrpl.org/resources/dev-tools/xrp-faucets).
- [Documentation de Base](https://docs.base.org/) et [de Polygon](https://docs.polygon.technology/) pour interpréter les coûts et les reçus.
- [Foundry et Anvil](https://getfoundry.sh/anvil/) pour les expériences de gouvernance locale.


[↑ SmartContracts](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
