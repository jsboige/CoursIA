# Tester un contrat Solidity — de l’exemple à la propriété

[← Solidity avancé](../02-Solidity-Advanced/README.md) · [↑ SmartContracts](../README.md) · [Confidentialité et cryptographie →](../04-Privacy-Cryptography/README.md)

La moyenne de 10 et 20 vaut 15. Le test passe. Une seconde expérience demande simplement que la moyenne reste comprise entre les deux nombres de départ. Sur le même code, cette question plus modeste suffit à faire échouer le calcul.

Ce parcours apprend à lire un résultat de test en remontant à la question posée. Qui a choisi les entrées ? Quel état du contrat a-t-on préparé ? Quelles conditions un solveur a-t-il réellement vérifiées ? On passe d’un scénario écrit à la main à des essais générés par Foundry, puis à l’examen des obligations de preuve produites par le compilateur Solidity.

Il faut savoir lire une fonction Solidity, un événement et un refus d’exécution. Les [fondements du langage](../01-Solidity-Foundation/README.md) et la pratique d’un terminal suffisent pour commencer. Les exemples de jetons et de coffres prolongent [Solidity avancé](../02-Solidity-Advanced/README.md).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Gardez les sorties des carnets ouvertes pour confronter chaque conclusion à son expérience.

- **Vous découvrez** les méthodes de vérification en suivant les [carnets 12 à 14](#parcours-principal--licence).
- **Vous creusez un palier** en revenant sur [le scénario, les essais et les diagnostics](#approfondissements--licence-avancée).
- **Vous cherchez la recherche en cours** dans [Pour aller plus loin](#pour-aller-plus-loin--recherche), autour de la conservation des soldes.

## Objectifs d’apprentissage

À l’issue de cette partie, vous pourrez :

1. Préparer des tests Foundry avec assertions et commandes de simulation.
2. Formuler une propriété, la soumettre au fuzzing et lire un contre-exemple.
3. Lire une règle CVL et distinguer les garanties d’un test, du fuzzing et d’une preuve sous hypothèses.

```mermaid
flowchart LR
    U["Tests unitaires · SC-12<br/>scénarios choisis"] --> F["Fuzz · SC-13<br/>entrées générées"]
    F --> V["Vérification formelle · SC-14<br/>conditions et hypothèses du modèle"]
    V --> L["Prolongement Lean<br/>énoncés et preuves mathématiques"]
```

Chaque étape pose une question différente : une preuve ne vaut que pour les propriétés et le modèle effectivement vérifiés. Le carnet 12 illustre les tests sans les lancer ; le carnet 14 présente CVL sans rapport Certora associé.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 12 | [Tests unitaires avec Foundry](SC-12-Foundry-Testing-Python.ipynb) | Préparer un état, choisir l’appelant et vérifier ce qui doit se produire au bloc suivant. | Licence | [L’horloge du test](#autour-de-12--faire-avancer-le-temps) |
| 13 | [Entrées générées et invariants](SC-13-Fuzz-Invariants-Python.ipynb) | Formuler une propriété de la moyenne et interpréter un contre-exemple produit par Forge. | Licence | [La portée des essais](#autour-de-13--lire-un-échec) |
| 14 | [Vérification formelle](SC-14-Formal-Verification-Python.ipynb) | Relier une assertion aux diagnostics de SMTChecker et lire une spécification en CVL. | Master | [Le contenu de la preuve](#autour-de-14--examiner-les-assertions) |

## Approfondissements — Licence avancée

### Autour de 12 — Faire avancer le temps

Un coffre doit rester fermé jusqu’à une date convenue. Comment tester cette règle sans attendre ? Dans un test Foundry, `vm.warp` déplace l’horloge, `vm.roll` change le numéro du bloc et `vm.prank` choisit l’identité de l’appelant pour l’appel suivant. On peut ainsi garder le même déposant et ne faire varier que le temps, puis garder la même date et changer de déposant.

Le détail important se trouve avant le déplacement de l’horloge. Le test conserve l’instant initial pour le comparer à l’instant obtenu. Si les deux valeurs sont lues après le déplacement, la comparaison perd son point de repère. Pour le coffre, essayez de préciser à quel instant exact un retrait doit cesser d’être refusé. `vm.expectRevert` permet d’exprimer le refus attendu. Les assertions comme `assertEq` acceptent un message, affiché dans la trace lorsqu’elles échouent.

La sortie du carnet confirme la présence des outils, dont Forge 1.8.6. Les contrats et les lignes `[PASS]` illustrent la lecture d’une suite de tests. Le carnet ne lance pas cette suite : pour l’exécuter avec `forge test`, recopiez les contrats dans `src/` et les tests, en `.t.sol`, dans `test/` d’un projet Foundry. Les exercices sur les accès, les événements et les délais invitent à compléter les scénarios.

### Autour de 13 — Lire un échec

Pour deux entiers positifs ou nuls, la moyenne entière doit rester comprise entre le plus petit et le plus grand. Cette propriété fournit un critère de contrôle même quand personne n’a calculé à l’avance la réponse pour chaque paire. Le *fuzzing* consiste ici à laisser Forge choisir les valeurs de la paire et à appliquer ce critère à chaque essai.

Le rapport du mini-projet contient deux réussites et un échec. Le cas fixé à 10 et 20 passe. Pour la formule `(a + b) / 2`, le rapport indique 19 essais et montre deux grands entiers dont la somme dépasse la capacité de `uint256`. La division arrive trop tard. La seconde formule calcule la moyenne en séparant les bits communs des bits différents. Elle satisfait le test sur les 512 essais enregistrés.

Le contre-exemple suffit à réfuter la première version. Pour la seconde, la sortie délimite les cas examinés. Lisez aussi les hypothèses passées à `vm.assume` dans les exemples du carnet. Elles déterminent quelles entrées participent au test.

Un invariant de transfert pose une question supplémentaire. La quantité totale de jetons reste-t-elle constante au fil d’une suite d’opérations ? L’exercice à compléter imprime zéro violation pour **zéro opération simulée**. Avant de commenter le verdict, vérifiez que le scénario a effectivement fait évoluer les soldes.

### Autour de 14 — Examiner les assertions

Le coffre `VaultSMT` tient à jour un total et un solde par déposant. Une annotation exprime l’idée que le total doit égaler la somme des soldes. Comparez cette phrase à l’assertion `totalDeposits >= 0`. Un total non signé peut rester positif alors même qu’un dépôt a été compté deux fois.

Le carnet fait travailler SMTChecker avec Z3. Le compilateur annonce trois conditions prouvées pour ce coffre. Ce résultat porte sur les conditions générées. L’égalité entre le total et la somme de toutes les entrées du registre reste à établir. Pour le compteur en arithmétique `unchecked`, le diagnostic montre un cas où le compteur vaut zéro alors que l’assertion exige une valeur strictement positive.

Les avertissements sur les références aux tables associatives précisent les limites du modèle. En lisant les sorties, distinguez une condition démontrée, une condition encore indécise et un contre-exemple explicite. Le carnet présente aussi des règles en CVL, le langage de spécification de Certora Prover. Il en donne le texte et les commandes, sans rapport de vérification associé.

## Installation — tous niveaux

Pour lire et modifier les exemples, ouvrez le premier carnet depuis ce répertoire avec Python 3.10 ou plus récent.

```bash
python -m pip install jupyterlab ipykernel
jupyter lab SC-12-Foundry-Testing-Python.ipynb
```

Pour reproduire l’expérience de 13, installez [Foundry](https://getfoundry.sh/) et vérifiez que `forge` est accessible. Sous macOS ou Linux, les deux commandes suivantes suffisent. Sous Windows, lancez-les dans Git Bash ou WSL, car `foundryup` ne gère ni PowerShell ni l’invite de commandes.

```bash
curl -L https://foundry.paradigm.xyz | bash
foundryup
```

La cellule cherche aussi `lib/forge-std/src/Test.sol` dans les projets locaux. Si cette dépendance manque, installez `forge-std` dans le [projet d’initiation](../mon-premier-projet/README.md). Le carnet prépare son exemple dans un répertoire temporaire et fixe la graine à `0x53432d3133`. Le premier lancement peut nécessiter le téléchargement du compilateur.

Pour 14, il faut une version de `solc` capable de charger Z3. La sortie enregistrée utilise `solc` 0.8.28 et Z3 4.12 sous WSL. La cellule de préparation teste les outils disponibles et peut télécharger les dépendances manquantes sous WSL. L’essai des règles CVL passe par le service distant Certora Prover, un produit commercial : il faut un compte Certora et sa clé dans `CERTORAKEY`. Les calculs locaux de Forge et de SMTChecker se font sans fonds ni compte sur un réseau public.

## Pour aller plus loin — Recherche

**Comment exprimer une somme sur un registre qui grandit ?** Un transfert ne modifie d’ordinaire que deux soldes. On peut chercher à prouver que leurs variations se compensent et que les autres soldes restent inchangés. Pour en déduire une conservation globale, il faut aussi préciser l’état initial, les créations et les destructions de jetons.

Les [prolongements de l’ERC-20](../02-Solidity-Advanced/README.md) et le [parcours Lean](../../Lean/README.md) permettent d’étudier le rôle de ces hypothèses dans une preuve. Pour une autre approche, Halmos interprète symboliquement des tests Solidity. Un bon exercice consiste à énoncer la même propriété dans chaque cadre et à comparer les états accessibles dans les modèles retenus.

## Ressources — tous niveaux

- [Foundry Book](https://getfoundry.sh/forge/), pour les tests, les entrées générées et les invariants.
- [SMTChecker](https://docs.soliditylang.org/en/latest/smtchecker.html), pour les moteurs de vérification et leurs diagnostics.
- [Documentation de CVL](https://docs.certora.com/en/latest/docs/cvl/index.html), pour les règles et les invariants.
- [Halmos](https://github.com/a16z/halmos), pour l’exécution symbolique des tests.


[↑ SmartContracts](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
