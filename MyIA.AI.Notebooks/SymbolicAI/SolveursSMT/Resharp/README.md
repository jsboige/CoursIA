# RE-sharp — reconnaître une ligne de Sudoku

[↑ Contraintes et automates symboliques](../README.md) · [Sudoku en C#](../../../Sudoku/Sudoku-13-SymbolicAutomata-CSharp.ipynb) · [Variante Python](../../../Sudoku/Sudoku-13-SymbolicAutomata-Python.ipynb)

Les chaînes `123456789` et `123456788` ont la bonne longueur. Leurs chiffres sont tous compris entre 1 et 9. Pourtant, une seule peut former une ligne de Sudoku. Pour écarter la seconde, on peut chercher le chiffre en double. On peut aussi se demander **quel chiffre manque**. Avec neuf places pour neuf chiffres imposés, il suffit d’exiger que chacun apparaisse.

C’est cette seconde lecture que le carnet C# traduit en une intersection d’expressions régulières. Les bibliothèques nécessaires se trouvent ici, dans [`.deploy`](.deploy/). L’expérience se déroule dans le carnet du cours de Sudoku.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par prédire les réponses sur les deux chaînes. Pour suivre le calcul dans les deux langages, passez au [motif commun](#un-motif-à-lire-comme-une-conjonction). Pour rétablir un noyau C# qui ne trouve plus le moteur, vérifiez [les références locales](#chargement-dans-le-noyau-c).

## Parcours principal — Licence

| Étape | Support | Ce qu'on y apprend |
|---|---|---|
| Se repérer | [Resharp-01 — Introduction](Resharp-01-Introduction-Python.ipynb) · [jumeau Rust](Resharp-01-Introduction-Rust.ipynb) | Lire un motif comme une conjonction : présence par assertions, ordre par assertion enchaînée. |
| Reconnaître | [Sudoku-13 en C#](../../../Sudoku/Sudoku-13-SymbolicAutomata-CSharp.ipynb) | Réunir la longueur et les conditions de présence en un seul motif RE#. |
| Traduire | [Sudoku-13 en Python](../../../Sudoku/Sudoku-13-SymbolicAutomata-Python.ipynb) | Exprimer les mêmes conditions par des assertions d’anticipation avec `re`, puis passer aux chaînes de Z3. |
| Chercher | [Chaînes et expressions régulières dans Z3](../Z3/Z3-04-Strings-Regex-Python.ipynb) | Demander au solveur de trouver une chaîne qui appartient à un langage. |

## Approfondissements — Licence

### Un motif à lire comme une conjonction

Voici le motif utilisé dans le carnet C#.

```text
[1-9]{9}&.*1.*&.*2.*&.*3.*&.*4.*&.*5.*&.*6.*&.*7.*&.*8.*&.*9.*
```

Le premier terme impose neuf chiffres de 1 à 9. Chacun des suivants exige la présence d’un chiffre particulier. Le `&` demande que **la même suite de caractères** satisfasse tous les termes. Sur `123456788`, c’est le dernier qui échoue. Le 8 répété a pris la place du 9. Dans les sorties du carnet, `534678912` et `987654321` passent le test. `12345678` est trop court et `123456780` contient un zéro.

Le carnet interroge `Matches` et vérifie s’il existe une correspondance. Ses exemples tiennent dans neuf cases. Si vous acceptez du texte libre, vérifiez aussi que la correspondance couvre l’entrée entière. Essayez de prédire l’effet d’un caractère ajouté devant une ligne valide.

### Un témoin, puis une grille

Z3 propose `987654321` comme témoin d’une contrainte de chaîne. RE# le reconnaît. Plus loin, le carnet soumet au même motif les neuf lignes d’une grille produite par Z3. Toutes passent. On peut mesurer la portée exacte de ce contrôle en répétant neuf fois la première ligne. Chaque copie serait acceptée, et chaque colonne contiendrait neuf fois le même chiffre. La [modélisation de la grille](../Z3/Z3-02-Sudoku-Python.ipynb) ajoute les contraintes de colonnes, de blocs et d’indices.

Pour pousser l’expérience, reprenez l’exercice « 5 avant 7 ». Dans la sortie C# enregistrée, `987654321` passe encore alors qu’elle devrait être rejetée. Le motif à compléter n’exige encore que neuf chiffres. La contrainte de ligne valide, elle, garantit déjà que 5 et 7 sont présents. Quelle condition permettrait de contrôler leur ordre, sans imposer qu’ils soient voisins ?

## Chargement dans le noyau C#

Depuis le répertoire du carnet `Sudoku-13`, les références sont relatives à `Sudoku/`. Conservez les fichiers ensemble et dans l’ordre utilisé par le carnet.

```csharp
#r "../SymbolicAI/SolveursSMT/Resharp/.deploy/FSharp.Core.dll"
#r "../SymbolicAI/SolveursSMT/Resharp/.deploy/Resharp.Runtime.dll"
#r "../SymbolicAI/SolveursSMT/Resharp/.deploy/Resharp.dll"
```

Le carnet associe les bibliothèques `net8.0` à `FSharp.Core` de version d’assemblage `10.0.0.0`. Après le chargement, essayez d’abord l’intersection `.*5.*&.*7.*` sur des chaînes contenant les deux chiffres, puis un seul. Ce petit essai sépare une difficulté de chargement d’une erreur dans le motif de Sudoku. La variante Python explore le même raisonnement sans charger ces DLL.

### Carnet d’accueil et dépendances

Le carnet d’accueil est [Resharp-01 — Introduction](Resharp-01-Introduction-Python.ipynb) : en Python pur, il traduit l’intersection `&` par des assertions d’anticipation et montre, sur les mêmes six lignes, ce que la présence de chiffres garantit et ce que seule une assertion enchaînée peut dire sur l’ordre. Il ne charge pas les assemblages C# du dossier `.deploy/` ; la reconnaissance complète avec le paquet compilé se fait dans le parcours Sudoku ci-dessus. Le [README parent](../README.md#re-sharp-point-darrivée-de-larc) présente cet état et les consommateurs des bibliothèques. En particulier, le carnet C# référence directement les trois DLL : les retirer sans adapter ces références casserait son chargement. Les mentions de `ReSharper` dans les fichiers `Config/` sont des commentaires d'un autre outil, et ne démontrent pas une dépendance aux DLL RE-sharp.

## Ressources — Recherche

RE-sharp, publié à POPL 2025 par Varatalu, Veanes et Ernits, est le point d’arrivée 2025 de l’arc SFA (automates symboliques) de Margus Veanes. Le [moteur RE#](https://github.com/ieviev/resharp-dotnet) et les [fondements bibliographiques du cours SMT](../README.md#fondements-bibliographiques) situent cette expérience dans l’étude des automates symboliques et de la reconnaissance par dérivées. Le dossier contient les assemblages utilisés par le cours. L’introduction aux constructions du moteur est dans [Resharp-01](Resharp-01-Introduction-Python.ipynb).
