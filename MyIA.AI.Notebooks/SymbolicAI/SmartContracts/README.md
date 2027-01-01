# Smart Contracts — des cypherpunks aux blockchains modernes

[← Planners](../Planners/README.md) | [↑ SymbolicAI](../README.md) | [ArgumentAnalysis →](../ArgumentAnalysis/README.md)

<!-- CATALOG-STATUS
series: SymbolicAI-SmartContracts
pedagogical_count: 44
breakdown: SmartContracts=44
maturity: BETA=41, DRAFT=2, ALPHA=1
-->

**Ce que vous y apprenez.** Des primitives cryptographiques aux contrats déployés, cette série relie construction, tests et preuve. Hachage, signatures et arbres de Merkle introduisent les mécanismes des chaînes ; Solidity donne ensuite les moyens d'écrire des jetons, des marchés et des règles de gouvernance. Tests, fuzzing et vérification formelle posent des questions distinctes sur leur fiabilité. Les preuves à divulgation nulle et le chiffrement homomorphe montrent comment concilier confidentialité et vérifiabilité, notamment pour le vote ; les autres architectures de chaînes, les ponts et les déploiements ouvrent enfin le regard au-delà de l'EVM.

Le parcours suit le fil annoncé par le titre : on part des **primitives cryptographiques** des cypherpunks (hachage, arbres de Merkle, preuve de travail, signatures) pour comprendre *pourquoi* une blockchain tient, puis on construit en **Solidity** (types, héritage, standards ERC, DeFi, gouvernance), on **sécurise** (Foundry, invariants, vérification formelle), on explore la **cryptographie pour la vie privée** (ZKP, chiffrement homomorphique, vote vérifiable de bout en bout), avant d'élargir aux **chaînes alternatives** (Vyper, XRP, Bitcoin Script, Move/Sui, Solana) et au **déploiement réel** sur testnet puis mainnet. L'objectif final n'est pas seulement de savoir écrire un contrat, mais de savoir le rendre digne de confiance.

La gouvernance traverse ce parcours : une institution peut appliquer fidèlement ses règles et produire une exclusion, comme le montre le bac à sable 02b ; après le projet de vote 26, le carnet 27 mesure le coût d'une décision et les limites de son retour arrière. Les compagnons 07b et 07c distinguent quant à eux l'observation d'un invariant ERC-20 sur des traces et sa démonstration dans un modèle Lean.

Un smart contract est un programme qui s'exécute tout seul sur une blockchain : une fois déployé, son code fait foi, transfère de la valeur et applique des règles sans intermédiaire ni possibilité de revenir en arrière. C'est ce qui fait sa puissance — des écosystèmes entiers (DeFi, NFT, DAO) reposent dessus — et son danger : un bug n'est pas un patch à pousser le lendemain, c'est une faille immuable qui peut coûter des millions (le hack de The DAO en 2016, les exploits de ponts cross-chain). D'où le poids accordé dans cette série aux **tests, au fuzzing et à la vérification formelle** autant qu'au développement.

**À qui s'adresse cette série** : développeurs Solidity, ingénieurs DeFi, spécialistes security/blockchain, étudiants en IA symbolique intéressés par la vérification formelle. Un niveau intermédiaire en programmation est recommandé — les bases de Python sont suffisantes — et aucune connaissance des blockchains n'est requise : Solidity et les concepts de chaîne sont introduits au fil des carnets. La partie cryptographique profite de notions élémentaires en algèbre et probabilités.

## Objectifs d'apprentissage

**Découverte.** À l'issue de cette série, vous saurez :

1. **Construire** des smart contracts Solidity fonctionnels (types, fonctions, héritage, standards ERC).
2. **Déployer** et interagir avec des contrats sur une chaîne locale (Anvil) puis des testnets publics (Sepolia, XRP testnet).
3. **Tester** rigoureusement (tests unitaires, fuzzing, invariants) avec Foundry.
4. **Vérifier** formellement la correction de contrats (SMTChecker, Certora).
5. **Implémenter** des primitives cryptographiques from scratch (ZKP, chiffrement homomorphique, signatures).
6. **Explorer** les blockchains alternatives (Vyper, XRP, Bitcoin Script, Move/Sui, Solana).
7. **Déployer** en production sur un réseau principal de second rang (L2), puis mesurer ce que la gouvernance rend irréversible.

## Vue d'ensemble

**Découverte.** Le parcours suit le **cycle de vie d'un smart contract** : chaque étape apporte des outils pour examiner sa fiabilité, sans remplacer un audit adapté à son usage.

| Repère | Dans la série |
|--------|---------------|
| Langages et noyaux | Python en Jupyter ; jumeaux C#, Rust et compagnon Lean |
| Développement | Foundry (`forge`, `cast`, `anvil`), web3.py, py-solc-x |
| Cryptographie | pycryptodome, `phe`, TenSEAL |
| Niveaux | Découverte, pratique, approfondissement et recherche |

Le [catalogue des cours](../../../COURSE_CATALOG.generated.md), régénéré automatiquement, tient le décompte et la durée cumulée des carnets.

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

## Comment lire ce README

**Découverte.** Le parcours suit le principe [« Choisir sa vitesse de lecture »](../../../README.md#choisir-sa-vitesse-de-lecture) : les numéros nus donnent la progression, les lettres approfondissent un palier.

- **Vous découvrez** : suivez la table du parcours principal, de haut en bas. Les jumeaux Python, C# et Rust d'un même numéro partagent une ligne.
- **Vous creusez un palier** : ouvrez l'approfondissement correspondant — 02b autour de 02, 07b et 07c autour de 07, 08b autour de 08. Chacun dit ce qu'il ajoute et le prérequis qu'il suppose en plus.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » porte la formalisation Lean, les limites connues et les ponts avec les autres séries.

Si vous venez pour un objectif précis : la **sécurité** suit les fondations (00 à 02), les bases de Solidity (03 à 06) puis tests et vérification (12 à 14) ; la **cryptographie** se lit dans l'ordre 15, 16, 17 sans passer par Solidity, les primitives y étant introduites ; les **chaînes alternatives** (18 à 22) sont autonomes et leur ordre n'est pas critique. DeFi et gouvernance se lisent dans l'ordre 07, 08, 09.

### Suivre un jeton pendant toute la durée du contrat

Avant de déployer le moindre programme, écrivez un petit livre de comptes. Une colonne par détenteur, une ligne par opération, puis deux colonnes finales pour la somme des soldes et l’offre totale annoncée. Quelle égalité voulez-vous retrouver après chaque opération acceptée ?

Dans [les standards de jetons](02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb), un transfert modifie deux soldes, la création augmente la quantité en circulation et la destruction la réduit. Une autorisation de dépense permet à un tiers de réaliser certaines opérations. Accorder l’autorisation n’a pourtant déplacé aucun jeton. Gardez donc les autorisations dans un tableau distinct. Avec [les erreurs et événements](01-Solidity-Foundation/SC-06-Errors-Events-Python.ipynb), vérifiez aussi ce que l’appelant voit lorsqu’une opération est refusée.

[Le compagnon expérimental](02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb) enregistre deux cents traces de cinquante opérations sans violation de l’égalité. [Le compagnon Lean](02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) change de question. Si l’état initial vérifie l’égalité et qu’une transition satisfait les conditions du modèle, l’état suivant la vérifie-t-il encore ? Dans [la preuve de l’invariant](erc20_lean/ERC20/Invariant.lean), retrouvez la contribution de chaque opération aux deux dernières colonnes. Pour appliquer ce raisonnement au programme déployé, il reste à établir la correspondance entre le modèle et les transitions effectivement réalisées.

## Parcours principal

**Pratique.** Le tableau présente le fil principal ; les prérequis propres à chaque carnet restent indiqués dans son introduction. Un jumeau se lit seul : les versions C# de 03 et 04 utilisent Nethereum avec .NET Interactive, tandis que les versions Rust de 21 à 23 explorent les mêmes paliers dans un noyau Rust. Les durées associées aux entrées Python sont des estimations pédagogiques, non des mesures d'exécution.

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 00 | [Origines cypherpunk](00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb) — 60 min | Le mouvement cypherpunk, puis les primitives qu'il a léguées : hachage SHA-256 et effet avalanche, chaîne de hachage, arbre de Merkle, preuve de travail, signatures ECDSA, DHT Kademlia, jusqu'à une mini-blockchain complète ; une frise des briques fondatrices, de l'échange de clés de Diffie-Hellman à Ethereum, lue en trois phases | Découverte | — |
| 01 | [Environnement et Foundry](00-Foundations/SC-01-Setup-Foundry-Python.ipynb) — 30 min | Installer `forge`, `cast` et `anvil`, vérifier `solc`, créer un premier projet Foundry et tester un contrat ; où le noyau Python doit trouver `forge` sous Windows et WSL | Découverte | — |
| 02 | [Python et la blockchain](00-Foundations/SC-02-Setup-Web3py-Python.ipynb) — 40 min | Avec web3.py et py-solc-x : compiler un contrat, le déployer sur anvil, l'appeler en lecture et en écriture, et établir le schéma de déploiement repris par les carnets suivants | Découverte | [02b](00-Foundations/SC-02b-Bac-ASable-Institutionnel-Python.ipynb) |
| 03 | Fondements Solidity : [Python](01-Solidity-Foundation/SC-03-Solidity-Basics-Python.ipynb) · [C#](01-Solidity-Foundation/SC-03-Solidity-Basics-CSharp.ipynb) — 40 min | Structure d'un contrat, types de valeur et variables ; les démonstrations de types et variables sont déployées sur anvil, tandis que le contrat de conversions Python est présenté sans compilation ni déploiement | Découverte | — |
| 04 | Fonctions et état : [Python](01-Solidity-Foundation/SC-04-Functions-State-Python.ipynb) · [C#](01-Solidity-Foundation/SC-04-Functions-State-CSharp.ipynb) — 45 min | Emplacements de données (`storage`, `memory`, `calldata`), visibilité, `view`, `pure`, `payable` et modificateurs personnalisés | Pratique | — |
| 05 | [Héritage et interfaces](01-Solidity-Foundation/SC-05-Inheritance-Python.ipynb) — 35 min | Héritage simple et multiple, ordre des constructeurs, interfaces, contrats abstraits et linéarisation C3 | Pratique | — |
| 06 | [Erreurs et événements](01-Solidity-Foundation/SC-06-Errors-Events-Python.ipynb) — 30 min | `require`, `revert`, `assert`, erreurs personnalisées, événements indexés et `try/catch` sur un appel externe | Pratique | — |
| 07 | [Standards de jetons](02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb) — 50 min | ERC-20 et son mécanisme d'`allowance`, ERC-721, ERC-1155, et ce qu'apportent les implémentations d'OpenZeppelin | Pratique | [07b](02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb) · [07c](02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) |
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

**Tous niveaux.** Chaque concept est rattaché au carnet où il est introduit ; la colonne de droite indique où l'ouvrir.

| Concept | Description | Carnets |
|---|---|---|
| **Smart contract** | Programme autonome sur une chaîne : une fois déployé, son code fait loi | dès 03 |
| **EVM et gas** | Machine virtuelle à pile d'Ethereum, exécutant du bytecode ; tarification du calcul | 01, 03, 04, 24, 25 |
| **`storage`, `memory`, `calldata`** | Les trois emplacements de données d'un contrat | 03, 04 |
| **Héritage et interfaces** | Héritage multiple, contrats abstraits, linéarisation C3 | 05 |
| **Standards ERC** | ERC-20 (fongible), ERC-721 (NFT), ERC-1155 (multi-jetons), ERC-4337 (abstraction de compte) | 07, 10 |
| **Marché automatisé (AMM)** | Réserves à produit constant (modèle Uniswap V2), impact sur le prix, glissement | 08 |
| **Fuzzing** | Entrées aléatoires pour casser un invariant ; le carnet 13 en exhibe un contre-exemple | 13 |
| **Vérification formelle** | Preuve d'une propriété sur un modèle (SMTChecker, Certora) | 14 |
| **Preuve à divulgation nulle** | Prouver sans révéler (Schnorr, Fiat-Shamir) | 15 |
| **Chiffrement homomorphe** | Calculer sur des données chiffrées (Paillier, CKKS) | 16 |
| **Vote vérifiable de bout en bout** | Bulletin secret, décompte vérifiable, tableau public | 17 |
| **UTXO** | Le modèle transactionnel de Bitcoin, sans comptes | 20 |
| **Move** | Langage à ressources et modèle objet de Sui | 21 |
| **Pont inter-chaînes** | Faire passer messages et valeur d'une chaîne à l'autre | 23 |
| **Abstraction de compte** | ERC-4337 : comptes intelligents, `EntryPoint`, paymaster | 10 |
| **zk-SNARK** | Preuve succincte non interactive pour des calculs arbitraires (circuit, R1CS) ; comparaison avec Groth16 et PLONK | 15 |
| **Dette d'irréversibilité** | Ce qu'une gouvernance rend coûteux ou impossible à défaire : coût, quorum, délai, absence de retour arrière | 27 |

### Parcours selon votre objectif

**Tous niveaux.** Les quatre parcours alternatifs ci-dessous recomposent les mêmes carnets selon une cible ; un carnet y gagne à être relu dans un autre ordre, sans être dupliqué.

| Objectif | Parcours recommandé |
|----------|-------------------|
| Découvrir la blockchain | 00 → 01 → 02 → 03 |
| Devenir développeur Solidity | Parcours Solidity intensif |
| Se spécialiser en sécurité | Parcours Security-first |
| Cryptographie avancée | Parcours Cryptographie |
| Explorer les chaînes non-EVM | Parcours Alternatives |
| Se déployer en production | Parcours complet + 23 à 26 |
| Comprendre DeFi | 07, 08, 09 |
| Gouvernance DAO | 09, 10, 17 |

**Parcours Solidity intensif.** Les fondations (00 à 02), les bases du langage (03 à 06), les cas d'usage (07 à 11), puis les tests (12 à 14). Idéal pour maîtriser rapidement le développement Ethereum ; la cryptographie et les chaînes alternatives attendront.

**Parcours Cryptographie.** Les carnets 15, 16, 17 : preuves à divulgation nulle, chiffrement homomorphe, vote vérifiable. Prérequis : notions de base en algèbre et probabilités. Il n'est pas nécessaire de passer par Solidity, les primitives y étant introduites au fil de l'eau.

**Parcours Blockchains alternatives.** Les carnets 18 à 22 : Vyper, XRP, Bitcoin, Move, Solana. Chacun est autonome et l'ordre n'est pas critique ; ils confrontent Solidity à d'autres langages et architectures.

**Parcours Security-first.** Les fondations (00 à 02), Solidity de base (03 à 06), tests avancés (12 à 14) et vérification formelle (14). C'est la base d'un cheminement vers l'audit de smart contracts : relire 12, 13 et 14 comme une liste d'attaques à anticiper.

### Le fil, partie par partie

**Licence et recherche.** Chaque partie du parcours ajoute une couche de robustesse et se referme sur un livrable.

| Partie | Objectif principal | Livrable attendu |
|--------|-------------------|------------------|
| Fondations (00 à 02) | Installer l'environnement et comprendre les primitives | Anvil en marche, un premier contrat déployé |
| Solidity — fondements (03 à 06) | Maîtriser le langage | Contrats types, fonctions, héritage fonctionnels |
| Solidity — avancé (07 à 11) | Construire des protocoles DeFi complets | Jeton ERC-20, AMM et DAO déployés |
| Tests et vérification (12 à 14) | Tester et vérifier un contrat | Suite de tests, fuzzing, vérification formelle |
| Cryptographie (15 à 17) | Cacher des données sur une chaîne publique | ZKP et chiffrement homomorphe fonctionnels |
| Alternatives (18 à 22) | Comprendre les architectures alternatives | Contrats sur Vyper, XRP, Bitcoin, Move, Solana |
| Monde réel (23 à 27) | Déployer en production | Contrat sur testnet ou mainnet, projet capstone |

**Fondations.** Les carnets 00 à 02 posent les bases historiques et techniques : 00 explore les primitives cryptographiques qui fondent la blockchain (hachage, arbres de Merkle, preuve de travail, signatures, DHT), 01 installe Foundry — `forge`, `cast`, `anvil` — l'outil de développement principal, 02 configure web3.py et py-solc-x pour compiler et déployer des contrats Solidity réellement sur Anvil. Son compagnon 02b retourne ensuite le point de vue : trois acteurs à clé délibèrent par contrat sur un bac à sable rejouable — et l'on voit une institution adopter une exclusion sans violer aucune règle. À l'issue de cette partie, vous avez un environnement fonctionnel, votre premier contrat déployé, et le pattern multi-acteurs qui servira à l'analyse institutionnelle.

**Solidity — fondements.** Les carnets 03 à 06 couvrent les bases de Solidity : types et variables (03), fonctions et état (04), héritage et interfaces (05), erreurs et événements (06). Chaque carnet déploie réellement ses contrats sur Anvil. Cette partie vise la maîtrise du langage : aucune ligne de Solidity sérieuse ne s'écrit sans ces fondamentaux.

**Solidity — avancé.** Les carnets 07 à 11 abordent les standards de jetons (ERC-20, ERC-721, ERC-1155), les primitives DeFi (AMM, prêt), la gouvernance DAO, l'abstraction de compte (ERC-4337) et l'assistance par modèle de langage. C'est le cœur technique de la série : chaque concept est illustré par un contrat déployable.

**Tests et vérification.** Les carnets 12 à 14 traitent de la sécurité : tests unitaires Foundry (12), fuzzing et invariants (13), vérification formelle (14). La campagne de fuzzing de 13 s'exécute sur le **vrai** Foundry (`forge test --fuzz-runs`) et **trouve un contre-exemple concret** — un débordement arithmétique (`panic 0x11`) sur un calcul de moyenne naïf que les seuls tests unitaires laissaient passer : la démonstration que le fuzzing attrape les bugs qu'on n'avait pas anticipés. Un smart contract non testé n'est pas un contrat déployable en production. La vérification formelle (solveurs SMT, Certora) est le pont vers la preuve mathématique de correction.

**Cryptographie et vie privée.** Les carnets 15 à 17 construisent des primitives cryptographiques from scratch : preuves à connaissance nulle (Schnorr, Fiat-Shamir, protocoles sigma), chiffrement homomorphique (Paillier, CKKS et TenSEAL), et un système de vote vérifiable de bout en bout (ElectionGuard). C'est la partie la plus théorique mais la plus puissante : elle montre comment protéger la vie privée sur des blockchains transparentes.

**Blockchains alternatives.** Les carnets 18 à 22 explorent des alternatives de langage et de chaîne : Vyper (smart contracts Python-like sur EVM), XRP Ledger (xrpl-py, lignes de confiance), Bitcoin Script (modèle UTXO), Move/Sui (modèle objet), et Solana avec le framework Anchor. Chaque carnet est autonome et illustre un paradigme de programmation différent.

**Monde réel.** Les carnets 23 à 26 couvrent l'interopérabilité cross-chain, le déploiement sur testnet (Sepolia et XRP testnet), le déploiement mainnet (L2 Base, Arbitrum, Polygon), et le projet capstone intégré. C'est la partie de transition vers le monde réel : tout le travail précédent sert à construire, tester et déployer un projet complet. Le carnet 27 referme la boucle en revenant au bac à sable pour **mesurer** ce que la gouvernance rend irréversible.

### Parcours recommandé

**Tous niveaux.** Le schéma montre la progression d'ensemble ; les parties Alternatives sont reliées entre elles parce que leurs carnets se lisent dans n'importe quel ordre.

```text
  Partie Fondations (00 à 02)
      │
      ▼
  Partie Solidity — fondements (03 à 06)
      │
      ▼
  Partie Solidity — avancé (07 à 11) ───────┐
      │                                     │
      ▼                                     │
  Partie Tests et vérification (12 à 14) ───┤
      │                                     │
      ▼                                     │
  Partie Cryptographie (15 à 17) ───────────┤
      │                                     │
      ▼                                     │
  Partie Alternatives (18 à 22) ────────────┤  (chaque carnet est autonome)
      │                                     │
      ▼                                     │
  Partie Monde réel (23 à 26) ──────────────┘
      │
      ▼
  26 (Projet capstone)
      │
      ▼
  27 (Épilogue mesuré : la dette d'irréversibilité)
```

### Ce que le parcours vous aura appris

**Découverte.** En parcourant cette série des **cypherpunks aux blockchains modernes**, vous aurez traversé l'ensemble du cycle de vie d'un smart contract — de la primitive cryptographique qui le fonde au déploiement mainnet qui l'anime :

- **Pourquoi une blockchain tient** : les primitives de 00 (hachage, Merkle, preuve de travail, signatures) ne sont pas un hors-sujet historique — elles sont la *raison* pour laquelle un contrat déployé est immuable et vérifiable sans tiers de confiance.
- **Construire en Solidity** : types, héritage, standards ERC, primitives DeFi, gouvernance — un langage et ses tournures idiomatiques, déployés réellement sur Anvil à chaque étape.
- **Sécuriser avant de déployer** : tests unitaires, fuzzing, invariants, et surtout la **vérification formelle** (14) — le pont entre l'ingénierie blockchain et la preuve mathématique de correction.
- **Protéger la vie privée** : ZKP, chiffrement homomorphique, vote E2E vérifiable — montrer que transparence et confidentialité ne sont pas incompatibles sur une chaîne publique.
- **Élargir le regard** : des paradigmes alternatifs (Vyper sur EVM, XRP, Bitcoin, Move, Solana) puis le passage au monde réel (cross-chain, testnet, mainnet), couronné par le **projet capstone 26** et refermé par l'**épilogue mesuré 27** — la dette d'irréversibilité de la gouvernance, quantifiée sur anvil.

## Approfondissements

**Licence et recherche.** Lecture d'approfondissement : chaque carnet lettré ajoute une dimension à son numéro porteur et suppose un prérequis de plus que le parcours principal. Le palier 07c, qui travaille sous le noyau Lean, est de niveau recherche.

### Autour de 02 — acteurs et institutions

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|--------|----------|-----------------|-------------------|--------|
| 02b | [Bac à sable institutionnel](00-Foundations/SC-02b-Bac-ASable-Institutionnel-Python.ipynb) | Trois acteurs à clé délibèrent par contrat (proposer, voter, clôturer) sur un anvil à mnémonique déterminée ; chaque transaction est signée, la séquence est capturée dans un journal pandas et rejouable à l'identique ; une coalition capture l'institution sans violer aucune règle | 02 accompli ; `pandas` | Approfondissement |

### Autour de 07 — l'invariant de conservation de l'ERC-20

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|--------|----------|-----------------|-------------------|--------|
| 07b | [Compagnon de vérification](02-Solidity-Advanced/SC-07b-ERC20-Invariant-Verification-Python.ipynb) | Observe l'invariant « somme des soldes = offre totale » sur les traces réelles du jeton de 07, puis le confronte à la garantie formelle du lake `erc20_lean` ; aucun code Lean n'est exécuté, le lake sert d'illustration | 07 ; aucune connaissance de Lean requise | Approfondissement |
| 07c | [Compagnon natif Lean](02-Solidity-Advanced/SC-07c-ERC20-Lean.ipynb) | Le même invariant sous le noyau Lean : état et opérations `mint`, `burn`, `transfer`, lemmes de sommation, théorèmes de préservation, fermeture par atteignabilité, `#print axioms` et une trace `#eval` du lake `erc20_lean` | Notation Mathlib (`Fin n`, `Finset.sum`, `decide`), noyau `lean4-wsl`, lake construit | Recherche |

### Autour de 08 — qui paie l'extraction de valeur

| Lettre | Notebook | Ce qu'il ajoute | Prérequis en plus | Public |
|--------|----------|-----------------|-------------------|--------|
| 08b | [MEV et fournisseur de liquidité](02-Solidity-Advanced/SC-08b-MEV-LP-Python.ipynb) | Reprend le noyau de swap de 08, chiffre ce que gagne (frais) et perd (perte non permanente) un déposant, puis simule le sandwich et le backrun pour demander qui paie l'extraction ; tout se fait hors chaîne, sans anvil | Le produit constant de 08 ; Python seul | Approfondissement |

## Sous-séries

**Tous niveaux.** Les dossiers rangent les carnets par thème ; chacun possède son README, et le parcours principal les traverse dans l'ordre.

| Dossier | Ce qu'on y apprend | Entrée | README |
|---|---|---|---|
| [00-Foundations](00-Foundations/) | Origines cypherpunk, environnement, premier déploiement | [00](00-Foundations/SC-00-Cypherpunk-Origins-Python.ipynb) | [README](00-Foundations/README.md) |
| [01-Solidity-Foundation](01-Solidity-Foundation/) | Le langage Solidity : types, fonctions, héritage, erreurs | [03](01-Solidity-Foundation/SC-03-Solidity-Basics-Python.ipynb) | [README](01-Solidity-Foundation/README.md) |
| [02-Solidity-Advanced](02-Solidity-Advanced/) | Jetons, DeFi, gouvernance, abstraction de compte, assistance par LLM | [07](02-Solidity-Advanced/SC-07-Token-Standards-Python.ipynb) | [README](02-Solidity-Advanced/README.md) |
| [03-Foundry-Testing](03-Foundry-Testing/) | Tests, fuzzing, invariants et vérification formelle | [12](03-Foundry-Testing/SC-12-Foundry-Testing-Python.ipynb) | [README](03-Foundry-Testing/README.md) |
| [04-Privacy-Cryptography](04-Privacy-Cryptography/) | Preuves à divulgation nulle, chiffrement homomorphe, vote vérifiable | [15](04-Privacy-Cryptography/SC-15-Zero-Knowledge-Proofs-Python.ipynb) | [README](04-Privacy-Cryptography/README.md) |
| [05-Alternative-Chains](05-Alternative-Chains/) | Vyper, XRP Ledger, Bitcoin Script, Move, Solana | [18](05-Alternative-Chains/SC-18-Vyper-Python.ipynb) | [README](05-Alternative-Chains/README.md) |
| [06-Real-World](06-Real-World/) | Interopérabilité, déploiement, projet final, dette d'irréversibilité | [23](06-Real-World/SC-23-Cross-Chain-Python.ipynb) | [README](06-Real-World/README.md) |

```text
SmartContracts/
├── 00-Foundations/              # Histoire, primitives et setup
├── 01-Solidity-Foundation/      # Fondements Solidity
├── 02-Solidity-Advanced/        # Solidity avancé, jetons, DeFi, gouvernance
├── 03-Foundry-Testing/          # Tests, fuzzing et vérification
├── 04-Privacy-Cryptography/     # ZKP, chiffrement homomorphe, vote E2E
├── 05-Alternative-Chains/       # Vyper, XRP, Bitcoin, Move, Solana
├── 06-Real-World/               # Cross-chain, déploiement testnet/mainnet, épilogue mesuré
├── foundry-lib/                 # Espace de travail Foundry (forge-std, OpenZeppelin, EntryPoint ERC-4337)
├── erc20_lean/                  # Lake Lean 4 : invariant de conservation de l'ERC-20
├── greffe4-vote/                # Projet Foundry du vote sur chaîne (greffe 4)
├── mon-premier-projet/          # Projet Foundry de démarrage (squelette)
├── scripts/                     # Setup multi-plateforme (setup.sh, WSL, noyau Jupyter)
├── requirements.txt             # Dépendances Python
├── requirements-optional.txt    # Dépendances à contrainte de plateforme ou de compatibilité
├── web3_tx.py                   # Transaction web3 attendue jusqu'au reçu
├── forge_helper.py              # Compilation et déploiement via Foundry depuis Python
├── LEAN_INVENTORY.md            # Modules, pins et mesure des `sorry` du lake
└── setup_env.py                 # Orchestrateur Python (--setup / --check / --start-anvil / --stop-anvil)
```

Les projets auxiliaires complètent ces dossiers : [foundry-lib](foundry-lib/) regroupe les dépendances Foundry, [erc20_lean](erc20_lean/README.md) formalise la conservation du jeton, [greffe4-vote](greffe4-vote/) accompagne le vote sur chaîne, et [mon-premier-projet](mon-premier-projet/) fournit un squelette de démarrage. Les [scripts](scripts/README.md), `setup_env.py`, `web3_tx.py` et `forge_helper.py` facilitent l'installation et les expériences.

### Ce qu’une conservation des soldes ne vous dit pas

Deux transactions peuvent respecter toutes les règles comptables et conduire à des résultats différents selon leur ordre. Les [exemples de marché](02-Solidity-Advanced/SC-08b-MEV-LP-Python.ipynb) font apparaître les prix et les intérêts des participants à côté des invariants du contrat. Pour une même suite d’opérations, séparez la validité technique de chaque transition et la répartition des gains.

En passant à [Move sur Sui](05-Alternative-Chains/SC-21-Move-Sui-Python.ipynb) puis à [Solana avec Anchor](05-Alternative-Chains/SC-22-Solana-Anchor-Python.ipynb), reprenez le livre de comptes de départ. Où l’état réside-t-il ? Qui peut le modifier ? Quelle condition est imposée par le langage et laquelle doit être vérifiée par le programme ? Les versions C# et Rust permettent de reconstruire les contrôles du modèle indépendamment de l’interface de déploiement.

## Installation

**Pratique.** Préparez l'environnement du noyau avant de suivre les carnets et vérifiez que les exécutables lui sont accessibles.

### Prérequis

Toutes les dépendances sont décrites dans `requirements.txt` et les scripts de setup `scripts/`. Un environnement Python 3.10+ est requis. Foundry est installé via le script d'installation inclus.

Cette série suppose un **niveau intermédiaire en programmation** :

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
| **Foundry (`forge`)** | Compilation, tests et déploiement Solidity | `curl -L https://foundry.paradigm.xyz \| bash` puis `foundryup` |
| **anvil** | Nœud Ethereum local | Inclus dans Foundry |
| **cast** | Ligne de commande Ethereum : lecture et écriture sur une chaîne | Inclus dans Foundry |
| **web3.py** | Interagir avec l'EVM depuis Python | `pip install web3` |
| **py-solc-x** | Compiler du Solidity depuis Python (télécharge `solc`) | `pip install py-solc-x` |
| **pycryptodome** | Hachage, signatures, AES, arbres de Merkle | `pip install pycryptodome` |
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

Sous Windows, le projet fournit des scripts pour WSL. Une commande lance le script `setup.sh` dans la distribution Ubuntu, en remplacement du chemin par celui du clone dans cette distribution :

```bash
wsl -d Ubuntu -- bash /chemin/vers/CoursIA/MyIA.AI.Notebooks/SymbolicAI/SmartContracts/scripts/setup.sh
```

L'alternative tient en deux étapes : dans WSL, `bash scripts/setup_wsl_smartcontracts.sh` ; puis sous PowerShell, `./scripts/setup_wsl_kernel.ps1`, qui enregistre un noyau affiché comme « Python (SmartContracts WSL + Foundry) ». Sous Linux ou macOS, `setup.sh` enregistre le même sous le nom « Python (SmartContracts + Foundry) » ; les deux portent l'identifiant `smartcontracts`. Le noyau exécutant les carnets doit pouvoir accéder à `forge` et `anvil` ; consulter [le carnet 01](00-Foundations/SC-01-Setup-Foundry-Python.ipynb) pour les variantes Windows et WSL, et le [README des scripts](scripts/README.md) pour le détail de chaque commande. `python setup_env.py --stop-anvil` arrête la chaîne locale.

Le dossier [mon-premier-projet/](mon-premier-projet/) est le projet Foundry de démarrage que le carnet 01 crée ; [foundry-lib/](foundry-lib/) est l'espace de travail Foundry de la série, dont le script de configuration installe les dépendances (forge-std, OpenZeppelin, le contrat EntryPoint ERC-4337) par `forge install`.

Les accès à des testnets nécessitent une connexion réseau et, selon le carnet, un point d'accès RPC, une clé d'API et des fonds de test. Le mainnet engage de la valeur réelle : vérifier le réseau, les frais et les autorisations avant toute transaction. Garder les clés privées dans un fichier d'environnement ignoré par Git, jamais dans un carnet.

### FAQ — installation et diagnostic

**Foundry introuvable (`forge: command not found`).** Les carnets 01 et 12 échouent avec `forge not found` ou `anvil not found`. Installer Foundry, puis vérifier que les exécutables sont joignables depuis l'environnement du noyau :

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
solcx.set_solc_version("0.8.20")
```

Si le téléchargement reste bloqué, placer le binaire depuis [github.com/ethereum/solidity/releases](https://github.com/ethereum/solidity/releases) dans le répertoire rendu par `solcx.get_solcx_install_folder()`.

**Anvil inaccessible ou port 8545 occupé.** Un `ConnectionRefusedError` survient lors des déploiements à partir du carnet 02. Vérifier si Anvil tourne déjà (`ps aux | grep anvil`, `tasklist | findstr anvil`) et si le port est pris (`lsof -i :8545`, `netstat -ano | findstr 8545`). Tuer l'instance existante (`pkill anvil`) ou lancer `anvil --port 8546` et adapter l'adresse RPC du carnet (`Web3(Web3.HTTPProvider("http://127.0.0.1:8546"))`).

**Transaction refusée.** Les transactions échouent au déploiement. Les comptes qu'Anvil préfinance à son lancement (10000 ETH chacun) sont réinitialisés à chaque redémarrage : si les fonds semblent manquants, redémarrer Anvil.

| Erreur | Cause | Solution |
|---|---|---|
| `insufficient funds` | Compte non financé | Redémarrer Anvil ou lancer `anvil --accounts 10 --balance 10000` |
| `nonce too low` | Nonce déjà utilisé | Lire le nonce courant avec `w3.eth.get_transaction_count(address)` |
| `replacement fee too low` | Frais insuffisants pour remplacer une transaction | Augmenter le `gasPrice` d'au moins 10 % |
| `execution reverted` | Condition du contrat non satisfaite | Examiner les `require()` et les données de l'appel |

**Import cryptographique impossible (`Crypto`, `phe`, `tenseal`, `xrpl`).** Symptôme : une `ImportError` à l'import de ces modules ; cause : dépendance non installée dans l'environnement du noyau, ou conflit de nom de paquet. Installer les paquets manquants :

```bash
pip uninstall pycrypto   # si installé par erreur
pip install pycryptodome # fournit Crypto ; attention, pas pycrypto, obsolète
pip install tenseal      # nom du paquet = tenseal, PAS tensile
pip install phe          # Paillier
pip install xrpl-py      # XRP
```

Si `import Crypto` échoue alors que `pycryptodome` est installé, vérifier que `pycrypto` n'est pas installé en parallèle : il écrase l'espace de noms. Désinstaller `pycrypto` et réinstaller `pycryptodome`.

**Scripts WSL inaccessibles ou `permission denied`.** Les scripts `setup.sh` ou `setup_wsl_smartcontracts.sh` échouent sous Windows. Vérifier `wsl --list --verbose`, donner les droits d'exécution au script (`chmod +x`) et citer les chemins contenant des espaces :

```bash
wsl -d Ubuntu -- chmod +x /chemin/vers/CoursIA/MyIA.AI.Notebooks/SymbolicAI/SmartContracts/scripts/setup.sh
wsl -d Ubuntu -- bash /chemin/vers/CoursIA/MyIA.AI.Notebooks/SymbolicAI/SmartContracts/scripts/setup.sh
```

Cloner le dépôt directement dans le système de fichiers WSL (`~/CoursIA/`) plutôt que sous `/mnt/c` reste une alternative.

### Outils propres à la série

**Tous niveaux.** Deux modules à la racine de la série factorisent ce que les carnets répètent. [`web3_tx.py`](web3_tx.py) fournit `transact_and_wait` : sous anvil, un envoi revient dès que la transaction est acceptée dans la mempool, sans attendre son minage ; la fonction attend le reçu et vérifie son `status`, pour qu'un échec d'exécution ne passe pas pour un succès. [`forge_helper.py`](forge_helper.py) compile et déploie par Foundry (`forge_compile`, `forge_compile_and_deploy`) depuis l'espace de travail [foundry-lib/](foundry-lib/), dont le `foundry.lock` épingle forge-std, OpenZeppelin et le contrat EntryPoint ERC-4337 ; le `solc` y est fixé à la version 0.8.28, optimiseur activé.

## Pour aller plus loin

**Recherche.** Les rapprochements suivants permettent de poursuivre le parcours au-delà des démonstrations locales, en distinguant les modèles et les garanties.

### Limites connues

- **Tests et preuve ne disent pas la même chose.** Un test témoigne d'une exécution ; une preuve porte sur une propriété et un modèle. Le carnet 14 montre ce que SMTChecker démontre réellement et où il s'arrête. Les solveurs SMT (Z3, CVC5) sont automatiques mais bornés ; la preuve interactive (Lean 4, Curry-Howard, types dépendants) est expressive mais demande un utilisateur.
- **Une démonstration locale n'est pas un réseau.** Le carnet 10 prouve des contrats sur le véritable EntryPoint sans faire tourner un bundler complet ; le carnet 08b simule sandwich et backrun hors chaîne ; le carnet 02b joue une institution sur un anvil à mnémonique fixée et dit ce que son résultat nul veut dire, et ce qu'il ne veut pas dire.
- **Les montants mesurés sont des ordres de grandeur datés.** Les coûts de gas des carnets 25 et 27 sont pris sur une exécution réelle, à l'instant de l'exécution : ils ne se recopient pas comme des constantes.
- **Un contrat généré n'est pas un contrat vérifié.** Le carnet 11 ne retient le Solidity produit par un modèle de langage qu'après compilation et test sur une EVM locale.

### Formalisations Lean

Le lake [`erc20_lean`](erc20_lean/README.md) formalise l'invariant de conservation d'un jeton fongible : la somme des soldes égale l'offre totale, et chaque opération standard (`transfer`, `mint`, `burn`) le préserve. Le carnet 07b le cite sans l'exécuter ; le carnet 07c visite ses modules sous le noyau Lean. Les [compagnons de la série VERIF](../../SciencesCalcul/Informatique/Verification/README.md) reprennent cette distinction entre observation de traces et preuve native. Modules, toolchain et mesure des `sorry` vivent dans [`LEAN_INVENTORY.md`](LEAN_INVENTORY.md), qui n'est pas recopié ici.

### Ponts avec les autres séries

Les techniques de vérification formelle de cette série (le carnet 14, le fuzzing du carnet 13) complètent les méthodes de preuve formelle de la série Lean : deux approches de la même idée -- prouver mathématiquement la correction d'un programme. Les mécanismes de vote et de gouvernance on-chain (09, 17) sont des instances concrètes des résultats formels de la série GameTheory, et la gestion des incertitudes on-chain (réserves DeFi, slippage, garanties) s'appuie sur les mêmes outils de décision que la série Probas.

| Carnet | Série voisine | Ce que le pont apporte |
|---|---|---|
| SC-12 Foundry Testing | [Lean](../Lean/README.md) (types dépendants, Curry-Howard) | Vérification formelle = même ambition (prouver la correction), deux faces : SMT automatique (SMTChecker) vs interactif expressif (Lean 4) |
| SC-14 Formal Verification | [Lean](../Lean/README.md) + [GameTheory](../../GameTheory/README.md) ([`GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/`](../../GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/)) | Pont vérification : Certora/SMTChecker prouvent les invariants Solidity ; Lean 4 prouve les théorèmes économiques (Arrow, Voting). Même méthodologie, deux domaines |
| SC-15 ZKP / SC-16 HE / SC-17 E2E Voting | [Lean](../Lean/README.md) | Cryptographie avancée : ZKP = preuve sans divulgation ; HE = calcul sur chiffré ; vote E2E = anonymat + vérifiabilité. Les propriétés que ces carnets vérifient sur des exemples relèvent, côté Lean, de la preuve interactive, dont le carnet 07c montre le geste sur l'invariant ERC-20 |
| SC-11 LLM-Assisted Contracts | [ArgumentAnalysis](../ArgumentAnalysis/README.md) | Un modèle de langage propose du Solidity ; la structure des prompts et le contrôle par compilation et test sur une EVM locale reprennent la même articulation entre proposition d'un modèle et vérification par un outil |
| SC-11 LLM-Assisted Contracts | [Lean-07](../Lean/Lean-07-LLM-Integration-Lean-Python.ipynb), [Lean-08](../Lean/Lean-08-Agentic-Proving-Python.ipynb), [Lean-09](../Lean/Lean-09-SK-Multi-Agents-Lean-Python.ipynb) | Le même paradigme d'assistance par modèle de langage, appliqué à la génération de smart contracts d'un côté, aux preuves de l'autre |
| SC-9 DAO Governance / SC-17 E2E Voting | [GameTheory](../../GameTheory/README.md) ([Arrow.lean](../../GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean), [Voting.lean](../../GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Voting.lean)) | Les hypothèses du théorème d'Arrow éclairent les limites de certaines règles de choix social ; elles doivent être vérifiées avant de les appliquer à un vote donné. Des propriétés de règles de vote (ensemble de Banks, monotonie, STV) sont étudiées dans Voting.lean. Le chiffrement homomorphique (16) et les ZKP (15) sont les briques cryptographiques qui rendent le vote E2E possible |
| SC-15 ZK-SNARKs / SC-23 Cross-Chain Bridges | [SemanticWeb](../SemanticWeb/README.md) | Une ontologie OWL ou des contraintes SHACL décrivent un domaine comme une interface décrit un contrat : les deux séries séparent la définition des connaissances de leur vérification |
| 07, 07b et 07c | [Lean — companions VERIF](../../SciencesCalcul/Informatique/Verification/README.md) | [VERIF-02](../../SciencesCalcul/Informatique/Verification/VERIF-02-ERC20-Invariant-Lean-Python.ipynb) démontre l'invariant que 07b observe sur des traces ; [VERIF-03](../../SciencesCalcul/Informatique/Verification/VERIF-03-ERC20-Invariant-Lean.ipynb) en donne la version native |
| 08 et 09 | [Probas — Décision](../../Probas/DecisionTheory/README.md) | Minimax Regret ([DecPyMC-06](../../Probas/DecisionTheory/DecPyMC/DecPyMC-06-Expert-Systems-Python.ipynb)), indice de Gittins ([DecInfer-07b](../../Probas/DecisionTheory/DecInfer/DecInfer-07b-Gittins-Lean.ipynb)) et échantillonnage de Thompson ([DecInfer-07c](../../Probas/DecisionTheory/DecInfer/DecInfer-07c-Thompson-Sampling-CSharp.ipynb)) : choisir des paramètres (slippage, garanties, réserves) sous incertitude |
| 09 et 17 | [Tweety](../Tweety/README.md) | Les préférences et règles de vote ([Tweety-09](../Tweety/Tweety-09-Preferences-Python.ipynb)) donnent leur formalisme aux mécanismes de vote exécutés sur chaîne |
| 02b et 26 | [ICT — Greffe 4](../../IIT/ICT-Series/ICT-Greffe4-VoteOnChain-Python.ipynb) | Ferme la boucle argumentation → choix social → SmartContracts en branchant le graphe argumentatif, les règles de vote et le comptage exécutable ; pilote le projet [`greffe4-vote`](greffe4-vote/) |
| Tous | [La mer qui monte](../../../docs/cadrage/grothendieckian-lens.md) | Une grille de lecture grothendieckienne du dépôt (changement de représentation, certification A/B/C) |

La mesure des `sorry` des fichiers Lean cités vit dans [l'inventaire Lean de GameTheory](../../GameTheory/LEAN_INVENTORY.md), non recopiée ici.

Là où Planners est le carrefour **simulation/proof intra-série** (Python ⇄ Lean 4 sur l'admissibilité d'heuristique), SmartContracts est le carrefour **trust/privacy inter-séries** : la **confiance** (vérification formelle Lean + tests Foundry + fuzzing), la **confidentialité** (ZKP + chiffrement homomorphe + vote E2E), et la **décision collective** (Arrow + Voting + DAOs).

Le parcours fait avancer la **frontière de vérification** à mesure que les paradigmes de blockchain se succèdent — de Bitcoin aux L2 et aux rollups à preuve succincte — : tests unitaires → fuzzing → vérification formelle SMT → potentielle preuve Lean. Chaque carnet est un maillon du triptyque *construire → tester → prouver*.

### Prochaines étapes

- **Consolidez avec le capstone** : si vous êtes arrivé au bout du parcours recommandé, le [carnet 26](06-Real-World/SC-26-Final-Project-Python.ipynb) intègre l'ensemble (conception → Solidity → tests → vérification → déploiement). C'est le livrable qui transforme la lecture en compétence.
- **Approfondissez la vérification formelle** : le carnet 14 ouvre la porte de la série **[Lean](../Lean/README.md)** — où les solveurs SMT automatiques mais bornés laissent place à la preuve interactive expressive (types dépendants, Curry-Howard). Deux faces d'une même ambition : certifier la correction d'un programme.
- **Croisez avec la théorie des jeux** : les mécanismes de gouvernance on-chain (09, 17) rencontrent leurs limites formelles dans le **théorème d'Arrow** (formalisé dans la série [GameTheory](../../GameTheory/README.md)) et la théorie du choix social. Comprendre *pourquoi* un design de vote est fondamentalement imparfait est aussi important que savoir l'implémenter.
- **Décidez sous incertitude** : la conception de contrats robustes face à des marchés incertains (slippage, garanties, réserves) relève du **Minimax Regret et de la décision sous incertitude** traités dans la série [Probas](../../Probas/DecisionTheory/README.md).
- **Spécialisez-vous en sécurité** : le parcours Security-first ci-dessus est la base d'un cheminement vers l'audit de smart contracts — relire alors 12, 13 et 14 non comme des carnets, mais comme une liste d'attaques à anticiper.

### Le fil rouge

Le titre annonce un fil — *des cypherpunks aux blockchains modernes* — que le capstone referme. Mais le sous-titre implicite de la série est ailleurs : **rendre un smart contract digne de confiance**. Les outils changent (Solidity évoluera, de nouvelles chaînes émergeront), mais le triptyque *construire → tester → prouver* reste. C'est lui que vous emportez au-delà de cette série.

## Ressources

**Tous niveaux.** Les sources ci-dessous prolongent les carnets : articles fondateurs, documentations des outils et documents du dépôt.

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
- [README du lake erc20_lean](erc20_lean/README.md) — l'invariant de conservation et ses modules
- [Compagnons VERIF de la série Lean](../../SciencesCalcul/Informatique/Verification/README.md) — observation de traces et preuve native de l'invariant ERC-20
- [Inventaire Lean de la série](LEAN_INVENTORY.md) — modules, pins et mesure des `sorry`
- [Principe des vitesses de lecture](../../../README.md#choisir-sa-vitesse-de-lecture) — à la racine du dépôt
- [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) — décompte des carnets et maturité de la série, régénérés automatiquement

## Licence

**Tous niveaux.** Le dépôt est distribué sous la [licence MIT](../../../LICENSE) ; consultez son texte pour les conditions applicables.

---

[↑ SymbolicAI](../README.md) · [← Planners](../Planners/README.md) · [ArgumentAnalysis →](../ArgumentAnalysis/README.md)
