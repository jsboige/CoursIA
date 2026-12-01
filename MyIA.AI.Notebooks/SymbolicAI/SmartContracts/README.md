# Smart Contracts — des cypherpunks aux blockchains modernes

[← Planners](../Planners/README.md) | [↑ SymbolicAI](../README.md) | [ArgumentAnalysis →](../ArgumentAnalysis/README.md)

<!-- CATALOG-STATUS
series: SymbolicAI-SmartContracts
pedagogical_count: 37
breakdown: SmartContracts=37
maturity: BETA=35, ALPHA=1, DRAFT=1
-->

Série de carnets éducatifs couvrant les fondements cryptographiques, le développement Solidity, les tests, la cryptographie au service de la vie privée (preuves à divulgation nulle, chiffrement homomorphique, vote vérifiable) et les blockchains alternatives.

Un smart contract est un programme qui s'exécute tout seul sur une blockchain : une fois déployé, son code fait foi, transfère de la valeur et applique des règles sans intermédiaire ni possibilité de revenir en arrière. C'est ce qui fait sa puissance — des écosystèmes entiers (DeFi, NFT, DAO) reposent dessus — et son danger : un bug n'est pas un patch à pousser le lendemain, c'est une faille immuable qui peut coûter des millions (le hack de The DAO en 2016, les exploits de ponts cross-chain). D'où le poids accordé dans cette série aux **tests, au fuzzing et à la vérification formelle** autant qu'au développement.

**À qui s'adresse cette série** : développeurs Solidity, ingénieurs DeFi, spécialistes security/blockchain, étudiants en IA symbolique intéressés par la vérification formelle. Un niveau intermédiaire en programmation est recommandé — les bases de Python sont suffisantes — et aucune connaissance des blockchains n'est requise : Solidity et les concepts de chaîne sont introduits au fil des carnets. La partie cryptographique profite de notions élémentaires en algèbre et probabilités.

## Objectifs d'apprentissage — découverte

À l'issue de cette série, vous saurez :

1. **Construire** des smart contracts Solidity fonctionnels (types, fonctions, héritage, standards ERC).
2. **Déployer** et interagir avec des contrats sur une chaîne locale (Anvil) puis des testnets publics (Sepolia, XRP testnet).
3. **Tester** rigoureusement (tests unitaires, fuzzing, invariants) avec Foundry.
4. **Vérifier** formellement la correction de contrats (SMTChecker, Certora).
5. **Implémenter** des primitives cryptographiques from scratch (ZKP, chiffrement homomorphique, signatures).
6. **Explorer** les blockchains alternatives (Vyper, XRP, Bitcoin Script, Move/Sui, Solana).
7. **Déployer** en production sur un réseau principal de second rang (L2), puis mesurer ce que la gouvernance rend irréversible.

## Vue d'ensemble — découverte

Le parcours ne suit pas une liste de sujets : il suit le **cycle de vie d'un smart contract**, chaque étape ajoutant une couche de robustesse jusqu'à un contrat *digne de confiance*.

```mermaid
flowchart LR
    P1["<b>00 à 02 · Fondations</b><br/>primitives crypto :<br/>hash, Merkle, PoW, signatures"]
    P2["<b>03 à 11 · Solidity</b><br/>types → ERC-20/721/1155,<br/>DeFi, gouvernance DAO"]
    P3["<b>12 à 14 · Sécurité</b><br/>Foundry : tests, fuzzing,<br/>vérification formelle SMT"]
    P4["<b>15 à 17 · Vie privée</b><br/>ZKP, chiffrement<br/>homomorphique, vote"]
    P5["<b>18 à 22 · Alternatives</b><br/>Vyper · XRP · Bitcoin<br/>· Move · Solana"]
    P6["<b>23 à 27 · Déploiement</b><br/>cross-chain, testnet,<br/>mainnet L2, capstone"]
    P1 -->|"comprendre pourquoi une blockchain tient"| P2
    P2 -->|"construit, il faut sécuriser"| P3
    P3 -->|"sécurisé, explorer la confidentialité"| P4
    P4 -->|"élargir à d'autres paradigmes"| P5
    P5 -->|"prêt pour le monde réel"| P6
```

## Comment lire ce README — découverte

Le parcours suit le principe [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture) : les numéros nus donnent la progression, les lettres approfondissent un palier.

- **Vous découvrez** : suivez la table du parcours principal, de haut en bas. Les jumeaux Python, C# et Rust d'un même numéro partagent une ligne.
- **Vous creusez un palier** : ouvrez l'approfondissement correspondant — 02b autour de 02, 07b et 07c autour de 07, 08b autour de 08. Chacun dit ce qu'il ajoute et le prérequis qu'il suppose en plus.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » porte la formalisation Lean, les limites connues et les ponts avec les autres séries.

Si vous venez pour un objectif précis : la **sécurité** suit les fondations (00 à 02), les bases de Solidity (03 à 06) puis tests et vérification (12 à 14) ; la **cryptographie** se lit dans l'ordre 15, 16, 17 sans passer par Solidity, les primitives y étant introduites ; les **chaînes alternatives** (18 à 22) sont autonomes et leur ordre n'est pas critique. DeFi et gouvernance se lisent dans l'ordre 07, 08, 09.

## Parcours principal — découverte et pratique

Chaque numéro ne suppose que ce qui le précède ; lu de haut en bas, il donne le parcours complet de la série. Les durées sont les estimations pédagogiques du précédent tableau pour les versions Python : elles ne mesurent ni l'installation ni un temps d'exécution ; les jumeaux C# indiquent leur propre durée dans leur introduction. Un jumeau se lit seul ; choisir un langage n'impose pas de lire les deux.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 00 | [Origines cypherpunk](00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb) — 60 min | Le mouvement cypherpunk, puis les primitives qu'il a léguées : hachage SHA-256 et effet avalanche, chaîne de hachage, arbre de Merkle, preuve de travail, signatures ECDSA, DHT Kademlia, jusqu'à une mini-blockchain complète | Découverte | — |
| 01 | [Environnement et Foundry](00-Foundations/SC-01-Setup-Foundry-Python.ipynb) — 30 min | Installer `forge`, `cast` et `anvil`, vérifier `solc`, créer un premier projet Foundry et tester un contrat ; où le noyau Python doit trouver `forge` sous Windows et WSL | Découverte | — |
| 02 | [Python et la blockchain](00-Foundations/SC-02-Setup-Web3py-Python.ipynb) — 40 min | Avec web3.py et py-solc-x : compiler un contrat, le déployer sur anvil, l'appeler en lecture et en écriture, et établir le schéma de déploiement repris par les carnets suivants | Découverte | [02b](00-Foundations/SC-02b-Bac-ASable-Institutionnel-Python.ipynb) |
| 03 | Fondements Solidity : [Python](01-Solidity-Foundation/SC-03-Solidity-Basics-Python.ipynb) · [C#](01-Solidity-Foundation/SC-03-Solidity-Basics-CSharp.ipynb) — 40 min | Structure d'un contrat, types de valeur, variables d'état, locales et globales, conversions ; chaque contrat est compilé, déployé sur anvil et appelé | Découverte | — |
| 04 | Fonctions et état : [Python](01-Solidity-Foundation/SC-04-Functions-State-Python.ipynb) · [C#](01-Solidity-Foundation/SC-04-Functions-State-CSharp.ipynb) — 45 min | Emplacements de données (`storage`, `memory`, `calldata`), visibilité, `view`, `pure`, `payable` et modificateurs personnalisés | Pratique | — |
| 05 | [Héritage et interfaces](01-Solidity-Foundation/SC-05-Inheritance-Python.ipynb) — 35 min | Héritage simple et multiple, ordre des constructeurs, interfaces, contrats abstraits et linéarisation C3 | Pratique | — |
| 06 | [Erreurs et événements](01-Solidity-Foundation/SC-06-Errors-Events-Python.ipynb) — 30 min | `require`, `revert`, `assert`, erreurs personnalisées, événements indexés et `try/catch` sur un appel externe | Pratique | — |
| 07 | [Standards de jetons](02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb) — 50 min | ERC-20 et son mécanisme d'`allowance`, ERC-721, ERC-1155, et ce qu'apportent les implémentations d'OpenZeppelin | Pratique | [07b](02-Solidity-Advanced/SC-07b-ERC20-Lean-Verification-Companion.ipynb) · [07c](02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) |
| 08 | [Primitives DeFi](02-Solidity-Advanced/SC-08-DeFi-Primitives-Python.ipynb) — 55 min | Un marché automatisé à produit constant `x·y = k`, l'impact sur le prix et le glissement, un pool de prêt simplifié et son facteur de santé | Pratique | [08b](02-Solidity-Advanced/SC-08b-MEV-LP-Python.ipynb) |
| 09 | [Gouvernance DAO](02-Solidity-Advanced/SC-09-DAO-Governance-Python.ipynb) — 45 min | Un jeton de gouvernance à checkpoints et délégation, un contrat gouverneur (proposition, vote, quorum), un vote quadratique et un timelock | Pratique | — |
| 10 | [Abstraction de compte](02-Solidity-Advanced/SC-10-Account-Abstraction-Python.ipynb) — 50 min | ERC-4337 v0.9 : une `PackedUserOperation`, l'EntryPoint, un compte intelligent et un paymaster déployés sur anvil ; ce qu'une preuve locale démontre et ce qu'elle omet face à un pipeline bundler complet | Approfondissement | — |
| 11 | [Contrats assistés par modèle de langage](02-Solidity-Advanced/SC-11-LLM-Assisted-Python.ipynb) — 45 min | Des patrons de prompt pour générer du Solidity, une génération vérifiée par compilation et test sur une EVM locale, un audit de vulnérabilités, la documentation NatSpec, une boucle auto-corrigée ; un LLM local en option. La clé `OPENAI_API_KEY` est nécessaire aux appels | Pratique | — |
| 12 | [Tests Foundry](03-Foundry-Testing/SC-12-Foundry-Testing-Python.ipynb) — 45 min | La structure d'un projet Foundry, des tests en Solidity, les cheatcodes pour simuler identité, solde, temps et `expectRevert`, les assertions et `vm.expectEmit` | Pratique | — |
| 13 | [Fuzzing et invariants](03-Foundry-Testing/SC-13-Fuzz-Invariants-Python.ipynb) — 40 min | Tests à paramètres aléatoires, tests d'invariants, `vm.assume` contre `require`, configuration du fuzzer ; une campagne `forge test` réelle exhibe un contre-exemple : une moyenne naïve `(a + b) / 2` qui déborde (`panic 0x11`) sur des opérandes proches du maximum de `uint256` | Pratique | — |
| 14 | [Vérification formelle](03-Foundry-Testing/SC-14-Formal-Verification-Python.ipynb) — 50 min | Pourquoi une preuve diffère d'un test ; écrire une spécification CVL pour Certora Prover, puis ce que SMTChecker, intégré au compilateur Solidity, démontre réellement ; les limites des deux | Approfondissement | — |
| 15 | [Preuves à divulgation nulle](04-Privacy-Cryptography/SC-15-Zero-Knowledge-Proofs-Python.ipynb) — 60 min | Les trois propriétés d'une preuve à divulgation nulle, un protocole interactif de logarithme discret, Schnorr et la transformation de Fiat-Shamir, les protocoles sigma et Chaum-Pedersen, une OR-proof, et une vue d'ensemble des zk-SNARKs et du format R1CS | Approfondissement | — |
| 16 | [Chiffrement homomorphe](04-Privacy-Cryptography/SC-16-Homomorphic-Encryption-Python.ipynb) — 50 min | Les trois niveaux d'homomorphie, Paillier additif avec `phe`, CKKS sur des nombres réels avec TenSEAL, un aperçu de la FHE avec Concrete, le partage de secrets de Shamir et le calcul multipartite | Approfondissement | — |
| 17 | [Vote vérifiable de bout en bout](04-Privacy-Cryptography/SC-17-E2E-Verifiable-Voting-Python.ipynb) — 70 min | Le paradoxe du vote électronique ; des bulletins chiffrés avec Paillier, un décompte homomorphe, une preuve de validité, un tableau d'affichage publiquement vérifiable ; ce qu'apporte ElectionGuard | Approfondissement | — |
| 18 | [Vyper](05-Alternative-Chains/SC-18-Vyper-Python.ipynb) — 45 min | La philosophie de Vyper et ce qu'il n'a volontairement pas ; sa syntaxe, la compilation et le déploiement d'un compteur et d'un jeton, et la comparaison avec Solidity sur des exemples équivalents | Pratique | — |
| 19 | [XRP Ledger](05-Alternative-Chains/SC-19-Ripple-XRP-Python.ipynb) — 50 min | L'architecture du XRP Ledger et son consensus UNL, comptes, paiements, lignes de confiance et offres via `xrpl-py`, canaux de paiement, et les Hooks ; travaille sur le testnet XRP | Pratique | — |
| 20 | [Bitcoin Script](05-Alternative-Chains/SC-20-Bitcoin-Scripting-Python.ipynb) — 50 min | Le modèle UTXO contre le modèle à comptes, un mini-interpréteur de Bitcoin Script écrit en Python, la construction manuelle d'une transaction, puis multisig, timelock et P2SH | Approfondissement | — |
| 21 | Move et Sui : [Python](05-Alternative-Chains/SC-21-Move-Sui-Python.ipynb) · [Rust](05-Alternative-Chains/SC-21-Move-Sui-Rust.ipynb) — 50 min | Le langage Move et ses `abilities`, un module pour la pièce native de Sui, le modèle objet et un NFT, les commandes du CLI Sui | Approfondissement | — |
| 22 | Solana et Anchor : [Python](05-Alternative-Chains/SC-22-Solana-Anchor-Python.ipynb) · [Rust](05-Alternative-Chains/SC-22-Solana-Anchor-Rust.ipynb) — 55 min | L'architecture de Solana (comptes, programmes), un programme Anchor, les adresses dérivées de programme (PDA) et les appels interprogrammes (CPI) ; le jumeau Rust emploie le langage du programme on-chain là où le jumeau Python le simule | Approfondissement | — |
| 23 | Interopérabilité : [Python](06-Real-World/SC-23-Cross-Chain-Python.ipynb) · [Rust](06-Real-World/SC-23-Cross-Chain-Rust.ipynb) — 45 min | Les enjeux du cross-chain, Chainlink CCIP et ses sélecteurs de chaîne, un pont lock-and-mint, et la sécurité des ponts ; suppose un compte sur un testnet Ethereum | Approfondissement | — |
| 24 | [Déploiement sur testnets](06-Real-World/SC-24-Testnet-Deploy-Python.ipynb) — 50 min | Se connecter à Sepolia via un fournisseur RPC, préparer un portefeuille et des fonds de testnet, déployer et interagir avec un contrat, puis envoyer des transactions sur le testnet XRP | Pratique | — |
| 25 | [Déploiement mainnet](06-Real-World/SC-25-Mainnet-Deploy-Python.ipynb) — 40 min | Choisir un L2 (Base, Arbitrum) ou une sidechain EVM (Polygon PoS), estimer le coût d'un déploiement dans le jeton natif de la chaîne, vérifier un contrat sur l'explorateur, et la liste de contrôle de sécurité avant production | Approfondissement | — |
| 26 | [Projet final](06-Real-World/SC-26-Final-Project-Python.ipynb) — 90 min | Un système de vote décentralisé complet : contrat Solidity à machine à états, chiffrement des votes en Paillier, preuve ZKP de validité, intégration, déploiement et tests Foundry | Approfondissement | — |
| 27 | [Dette d'irréversibilité](06-Real-World/SC-27-Dette-Irreversibilite-Python.ipynb) — 45 min | Dérouler la boucle proposition, vote, timelock, exécution sur anvil en mesurant le coût de chaque étape ; tenter le retour arrière ; établir la table de dette pour trois formes de changement | Approfondissement | — |

### Concepts clés

| Concept | Description | Carnets |
|---|---|---|
| **Smart contract** | Programme autonome sur une chaîne : une fois déployé, son code fait loi | dès 03 |
| **EVM et gas** | Machine virtuelle à pile d'Ethereum ; tarification du calcul | 03, 04 |
| **`storage`, `memory`, `calldata`** | Les trois emplacements de données d'un contrat | 04 |
| **Héritage et interfaces** | Héritage multiple, contrats abstraits, linéarisation C3 | 05 |
| **Standards ERC** | ERC-20 (fongible), ERC-721 (NFT), ERC-1155 (multi-jetons), ERC-4337 (abstraction de compte) | 07, 10 |
| **Marché automatisé (AMM)** | Réserves à produit constant, impact sur le prix, glissement | 08 |
| **Fuzzing** | Entrées aléatoires pour casser un invariant ; le carnet 13 en exhibe un contre-exemple | 13 |
| **Vérification formelle** | Preuve d'une propriété sur un modèle (SMTChecker, Certora) | 14 |
| **Preuve à divulgation nulle** | Prouver sans révéler (Schnorr, Fiat-Shamir) | 15 |
| **Chiffrement homomorphe** | Calculer sur des données chiffrées (Paillier, CKKS) | 16 |
| **Vote vérifiable de bout en bout** | Bulletin secret, décompte vérifiable, tableau public | 17 |
| **UTXO** | Le modèle transactionnel de Bitcoin, sans comptes | 20 |
| **Move** | Langage à ressources et modèle objet de Sui | 21 |
| **Pont inter-chaînes** | Faire passer messages et valeur d'une chaîne à l'autre | 23 |

## Approfondissements

Lecture d'approfondissement : chaque carnet lettré ajoute une dimension à son numéro porteur et suppose un prérequis de plus que le parcours principal. Le palier 07c, qui travaille sous le noyau Lean, est de niveau recherche.

### Autour de 02 — acteurs et institutions

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|--------|----------|-----------------|-------------------|--------|
| 02b | [Bac à sable institutionnel](00-Foundations/SC-02b-Bac-ASable-Institutionnel-Python.ipynb) | Trois acteurs à clé délibèrent par contrat (proposer, voter, clôturer) sur un anvil à mnémonique déterminée ; chaque transaction est signée, la séquence est capturée dans un journal pandas et rejouable à l'identique ; une coalition capture l'institution sans violer aucune règle | 02 accompli ; `pandas` | Approfondissement |

### Autour de 07 — l'invariant de conservation de l'ERC-20

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|--------|----------|-----------------|-------------------|--------|
| 07b | [Compagnon de vérification](02-Solidity-Advanced/SC-07b-ERC20-Lean-Verification-Companion.ipynb) | Observe l'invariant « somme des soldes = offre totale » sur les traces réelles du jeton de 07, puis le confronte à la garantie formelle du lake `erc20_lean` ; aucun code Lean n'est exécuté, le lake sert d'illustration | 07 ; aucune connaissance de Lean requise | Approfondissement |
| 07c | [Compagnon natif Lean](02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) | Le même invariant sous le noyau Lean : état et opérations `mint`, `burn`, `transfer`, lemmes de sommation, théorèmes de préservation, fermeture par atteignabilité, `#print axioms` et une trace `#eval` du lake `erc20_lean` | Notation Mathlib (`Fin n`, `Finset.sum`, `decide`), noyau `lean4-wsl`, lake construit | Recherche |

### Autour de 08 — qui paie l'extraction de valeur

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|--------|----------|-----------------|-------------------|--------|
| 08b | [MEV et fournisseur de liquidité](02-Solidity-Advanced/SC-08b-MEV-LP-Python.ipynb) | Reprend le noyau de swap de 08, chiffre ce que gagne (frais) et perd (perte non permanente) un déposant, puis simule le sandwich et le backrun pour demander qui paie l'extraction ; tout se fait hors chaîne, sans anvil | Le produit constant de 08 ; Python seul | Approfondissement |

## Sous-séries — découverte

Les dossiers rangent les carnets par thème ; chacun a son propre README au même format que celui-ci, et le parcours principal les traverse dans l'ordre.

| Dossier | Ce qu'on y apprend | Entrée | README |
|---|---|---|---|
| [00-Foundations](00-Foundations/) | Origines cypherpunk, environnement, premier déploiement | [00](00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb) | [README](00-Foundations/README.md) |
| [01-Solidity-Foundation](01-Solidity-Foundation/) | Le langage Solidity : types, fonctions, héritage, erreurs | [03](01-Solidity-Foundation/SC-03-Solidity-Basics-Python.ipynb) | [README](01-Solidity-Foundation/README.md) |
| [02-Solidity-Advanced](02-Solidity-Advanced/) | Jetons, DeFi, gouvernance, abstraction de compte, assistance par LLM | [07](02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb) | [README](02-Solidity-Advanced/README.md) |
| [03-Foundry-Testing](03-Foundry-Testing/) | Tests, fuzzing, invariants et vérification formelle | [12](03-Foundry-Testing/SC-12-Foundry-Testing-Python.ipynb) | [README](03-Foundry-Testing/README.md) |
| [04-Privacy-Cryptography](04-Privacy-Cryptography/) | Preuves à divulgation nulle, chiffrement homomorphe, vote vérifiable | [15](04-Privacy-Cryptography/SC-15-Zero-Knowledge-Proofs-Python.ipynb) | [README](04-Privacy-Cryptography/README.md) |
| [05-Alternative-Chains](05-Alternative-Chains/) | Vyper, XRP Ledger, Bitcoin Script, Move, Solana | [18](05-Alternative-Chains/SC-18-Vyper-Python.ipynb) | [README](05-Alternative-Chains/README.md) |
| [06-Real-World](06-Real-World/) | Interopérabilité, déploiement, projet final, dette d'irréversibilité | [23](06-Real-World/SC-23-Cross-Chain-Python.ipynb) | [README](06-Real-World/README.md) |

## Installation — pratique, tous niveaux

### Prérequis

Toutes les dépendances sont décrites dans `requirements.txt` et les scripts de setup `scripts/`. Un environnement Python 3.10+ est requis. Foundry est installé via le script d'installation inclus.

| Compétence | Utilité dans la série | Niveau requis |
|------------|---------------------|---------------|
| **Python de base** (fonctions, classes, modules) | Tous les carnets (kernel Jupyter) | Intermédiaire |
| **Lignes de commande** (bash, git) | Setup (carnet 01), testing (12 à 14) | Intermédiaire |
| **Concepts d'API / HTTP** | Interaction web3.py (02, 24) | Élémentaire |
| **Structures de données** (tables de hachage, listes) | Algorithmes crypto (00, 15) | Intermédiaire |
| **Notions de base en probabilités** | ZKP (15), chiffrement homomorphe (16) | Élémentaire |
| **Notions de base en algèbre** | Cryptographie (00, 15, 16) | Élémentaire |

**Pas nécessaire en prérequis** : Solidity (enseigné dans la série), cryptographie avancée (introduite in-context), connaissance des blockchains (introduite dès le carnet 00).

### Outils couverts

Les dépendances Python figurent dans [requirements.txt](requirements.txt) ; [requirements-optional.txt](requirements-optional.txt) commente celles qui ont une contrainte de plateforme ou de compatibilité.

| Outil | Rôle | Installation |
|-------|------|--------------|
| **Foundry** (`forge`, `cast`, `anvil`) | Compiler, tester et déployer ; chaîne locale | `curl -L https://foundry.paradigm.xyz \| bash` puis `foundryup` |
| **web3.py** | Interagir avec l'EVM depuis Python | `pip install web3` |
| **py-solc-x** | Compiler du Solidity depuis Python (télécharge `solc`) | `pip install py-solc-x` |
| **pycryptodome** | Hachage, signatures, courbes | `pip install pycryptodome` |
| **phe** | Chiffrement de Paillier (additif) | `pip install phe` |
| **TenSEAL** | CKKS sur des vecteurs chiffrés | `pip install tenseal` |
| **mpyc** | Calcul multipartite sécurisé | `pip install mpyc` |
| **xrpl-py** | Client du XRP Ledger | `pip install xrpl-py` |
| **vyper** | Contrats dans un langage proche de Python | `pip install vyper` |
| **python-bitcoinlib** | Transactions et scripts Bitcoin | `pip install python-bitcoinlib` |
| **openai** | Modèle de langage pour le carnet 11 | `pip install openai` |

Deux paquets optionnels sont commentés dans `requirements.txt` : `concrete-python` (FHE, Linux ou WSL uniquement) et `electionguard`, qui exige `pydantic<2` alors que `web3>=7` exige `pydantic>=2.4` — l'installer dans un environnement virtuel séparé.

La plupart des carnets utilisent un noyau Python ; le script de configuration en enregistre un nommé `smartcontracts`, que le carnet 19 attend. Les carnets 03 et 04 proposent en plus un jumeau C# qui demande .NET Interactive, Nethereum et `solc` ; les jumeaux Rust des carnets 21 à 23 demandent un noyau Rust, installé comme le décrit [la référence des noyaux](../../../docs/reference/kernels-runtime.md#rust-notebooks-rust-via-evcxr) ; le carnet 07c demande le noyau `lean4-wsl`. Le carnet 16 indique un noyau Python dédié sous WSL pour Concrete. Les carnets 21 et 22 présentent les outils Sui et Solana/Anchor ; leur installation est détaillée dans les carnets. Le jumeau Rust 22 exécute des modèles Rust mais ne compile pas les programmes Anchor complets.

### Démarrage rapide

Depuis le dossier de la série, sous Linux ou macOS :

```bash
bash scripts/setup.sh
# Ou : python setup_env.py --setup
python setup_env.py --check
python setup_env.py --start-anvil
```

Sous Windows, le projet fournit des scripts pour WSL : depuis le dossier de la série dans WSL, exécuter `bash scripts/setup_wsl_smartcontracts.sh`, puis sous PowerShell `./scripts/setup_wsl_kernel.ps1`. Le noyau exécutant les carnets doit pouvoir accéder à `forge` et `anvil` ; consulter [le carnet 01](00-Foundations/SC-01-Setup-Foundry-Python.ipynb) pour les variantes Windows et WSL, et le [README des scripts](scripts/README.md) pour le détail de chaque commande.

Le dossier [mon-premier-projet/](mon-premier-projet/) est le projet Foundry de démarrage que le carnet 01 crée ; [foundry-lib/](foundry-lib/) est l'espace de travail Foundry de la série, dont le script de configuration installe les dépendances (forge-std, OpenZeppelin, le contrat EntryPoint ERC-4337) par `forge install`.

Les accès à des testnets nécessitent une connexion réseau et, selon le carnet, un point d'accès RPC, une clé d'API et des fonds de test. Le mainnet engage de la valeur réelle : vérifier le réseau, les frais et les autorisations avant toute transaction. Garder les clés privées dans un fichier d'environnement ignoré par Git, jamais dans un carnet.

### FAQ — installation et diagnostic

**Foundry introuvable (`forge: command not found`).** Installer Foundry, puis vérifier que les exécutables sont joignables depuis l'environnement du noyau :

```bash
curl -L https://foundry.paradigm.xyz | bash
foundryup
forge --version && anvil --version
# Si déjà installé mais absent du PATH
export PATH="$HOME/.foundry/bin:$PATH"
```

Sous Windows, Foundry s'exécute via WSL : vérifier `which forge && which anvil` dans la distribution où tourne le noyau.

**Compilateur Solidity introuvable.** `py-solc-x` télécharge `solc` à la première utilisation ; un proxy ou un pare-feu peut bloquer ce téléchargement. Forcer une version et vérifier :

```python
import solcx
solcx.install_solc("0.8.20")
print(solcx.get_installed_solc_versions())
```

Si le téléchargement reste bloqué, placer le binaire depuis [github.com/ethereum/solidity/releases](https://github.com/ethereum/solidity/releases) dans le répertoire rendu par `solcx.get_solcx_install_folder()`.

**Anvil inaccessible ou port 8545 occupé.** Vérifier si Anvil tourne déjà (`ps aux | grep anvil`, `tasklist | findstr anvil`) et si le port est pris (`lsof -i :8545`, `netstat -ano | findstr 8545`). Tuer l'instance existante (`pkill anvil`) ou lancer `anvil --port 8546` et adapter l'adresse RPC du carnet.

**Transaction refusée.** Les comptes qu'Anvil préfinance à son lancement sont réinitialisés à chaque redémarrage.

| Erreur | Cause | Solution |
|---|---|---|
| `insufficient funds` | Compte non financé | Redémarrer Anvil ou lancer `anvil --accounts 10 --balance 10000` |
| `nonce too low` | Nonce déjà utilisé | Lire le nonce courant avec `w3.eth.get_transaction_count(address)` |
| `execution reverted` | Condition du contrat non satisfaite | Examiner les `require()` et les données de l'appel |

**Import cryptographique impossible (`Crypto`, `phe`, `tenseal`, `xrpl`).** Vérifier que les paquets sont installés dans l'environnement du noyau : `pycryptodome` fournit `Crypto`, `phe` fournit Paillier, `tenseal` (et non `tensile`) fournit CKKS, `xrpl-py` fournit `xrpl`. Éviter la coexistence de `pycrypto` et `pycryptodome` dans le même environnement : l'ancien écrase l'espace de noms.

**Scripts WSL inaccessibles ou `permission denied`.** Vérifier `wsl --list --verbose`, donner les droits d'exécution au script (`chmod +x`) et citer les chemins contenant des espaces. Cloner le dépôt directement dans le système de fichiers WSL reste une alternative à `/mnt/c`.

## Pour aller plus loin — recherche

### Limites connues

- **Tests et preuve ne disent pas la même chose.** Un test témoigne d'une exécution ; une preuve porte sur une propriété et un modèle. Le carnet 14 montre ce que SMTChecker démontre réellement et où il s'arrête. Les solveurs SMT (Z3, CVC5) sont automatiques mais bornés ; la preuve interactive (Lean 4, Curry-Howard, types dépendants) est expressive mais demande un utilisateur.
- **Une démonstration locale n'est pas un réseau.** Le carnet 10 prouve des contrats sur le véritable EntryPoint sans faire tourner un bundler complet ; le carnet 08b simule sandwich et backrun hors chaîne ; le carnet 02b joue une institution sur un anvil à mnémonique fixée et dit ce que son résultat nul veut dire, et ce qu'il ne veut pas dire.
- **Les montants mesurés sont des ordres de grandeur datés.** Les coûts de gas des carnets 25 et 27 sont pris sur une exécution réelle, à l'instant de l'exécution : ils ne se recopient pas comme des constantes.
- **Un contrat généré n'est pas un contrat vérifié.** Le carnet 11 ne retient le Solidity produit par un modèle de langage qu'après compilation et test sur une EVM locale.

### Formalisations Lean

Le lake [`erc20_lean`](erc20_lean/README.md) formalise l'invariant de conservation d'un jeton fongible : la somme des soldes égale l'offre totale, et chaque opération standard (`transfer`, `mint`, `burn`) le préserve. Le carnet 07b le cite sans l'exécuter ; le carnet 07c visite ses modules sous le noyau Lean. Modules, toolchain et mesure des `sorry` vivent dans [`LEAN_INVENTORY.md`](LEAN_INVENTORY.md), qui n'est pas recopié ici.

### Ponts avec les autres séries

| Série | Ce que le pont apporte |
|---|---|
| [Lean](../Lean/README.md) | Le carnet 14 oppose les solveurs SMT, automatiques mais bornés, à la preuve interactive ; [Lean-07](../Lean/Lean-07-LLM-Integration-Lean-Python.ipynb), [Lean-08](../Lean/Lean-08-Agentic-Proving-Python.ipynb) et [Lean-09](../Lean/Lean-09-SK-Multi-Agents-Lean-Python.ipynb) portent le même paradigme d'assistance par modèle de langage que le carnet 11, appliqué aux preuves |
| [Théorie des jeux](../../GameTheory/README.md) | Le vote sur chaîne (09, 17) rencontre ses limites formelles : [Arrow.lean](../../GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean) et [Voting.lean](../../GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Voting.lean) ; la mesure des `sorry` est dans [l'inventaire Lean de GameTheory](../../GameTheory/LEAN_INVENTORY.md) |
| [Probabilités](../../Probas/README.md) | La théorie de la décision (index de Gittins, échantillonnage de Thompson) pour raisonner sur des choix de paramètres face à un marché incertain : slippage, garanties, réserves |
| [La mer qui monte](../../../docs/cadrage/grothendieckian-lens.md) | Une grille de lecture grothendieckienne du dépôt : changement de représentation, certification A/B/C |

La série se tient ainsi au croisement de trois préoccupations que peu de séries du dépôt réunissent : la **confiance** (tests Foundry, fuzzing, vérification formelle), la **confidentialité** (preuves à divulgation nulle, chiffrement homomorphique, vote de bout en bout) et la **décision collective** (gouvernance DAO, vote, théorème d'Arrow).

Les outils changent — Solidity évoluera, de nouvelles chaînes émergeront — mais le triptyque *construire → tester → prouver* reste : c'est lui que vous emportez au-delà de cette série.

## Ressources — tous niveaux

### Références académiques

| Référence | Couverture |
|-----------|------------|
| Nakamoto, « Bitcoin: A Peer-to-Peer Electronic Cash System » (2008) | 00, 20 |
| Buterin, « Ethereum White Paper » (2014) | Fondements d'Ethereum, 01 à 10 |
| Wood, « Ethereum: A Secure Decentralised Generalised Transaction Ledger » (2014) | EVM et gas, 03 et 04 |
| Ben-Sasson et al., « Scalable Zero Knowledge with No Trusted Setup » (2019) | 15 |
| Gentry, « Fully Homomorphic Encryption Using Ideal Lattices » (2009) | 16 |
| Appel, « Verification of a Cryptographic Primitive: SHA-256 » (2015) | 14 |
| Daian et al., « Flash Boys 2.0: Frontrunning in Decentralized Exchanges » (2020) | 08, 08b |
| Atzei, Bartoletti & Cimoli, « A Survey of Attacks on Ethereum Smart Contracts » (2017) | 12, 14 |

### Ressources en ligne

- [Foundry Book](https://book.getfoundry.sh/)
- [Solidity Docs](https://docs.soliditylang.org/)
- [web3.py Docs](https://web3py.readthedocs.io/)
- [OpenZeppelin Contracts](https://docs.openzeppelin.com/contracts/)
- [ElectionGuard](https://www.electionguard.vote/)
- [XRP Ledger Docs](https://xrpl.org/docs.html)

### Dans le dépôt

- [README de la série SymbolicAI](../README.md) — l'arc au-dessus de SmartContracts
- [Inventaire Lean de la série](LEAN_INVENTORY.md) — modules, pins et mesure des `sorry`
- [Principe des vitesses de lecture](../../../README.md#choisir-sa-vitesse-de-lecture) — à la racine du dépôt
- [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) — décompte des carnets et maturité de la série, régénérés automatiquement

---

[↑ SymbolicAI](../README.md) · [← Planners](../Planners/README.md) · [ArgumentAnalysis →](../ArgumentAnalysis/README.md)
