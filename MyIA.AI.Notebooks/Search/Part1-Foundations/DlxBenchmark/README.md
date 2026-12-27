# Banc de comparaison DlxLib / moteur DLX du dépôt

Ce dossier rend **reproductible** la confrontation entre la bibliothèque
[DlxLib](https://github.com/taylorjg/DlxLib) (MIT, NuGet) et le moteur Dancing Links
écrit en Python dans ce dépôt (`MyIA.AI.Notebooks/Sudoku/dlx_certificates.py`), sur des
instances communes de **couverture exacte générale** et de **Sudoku**.

DlxLib ne cible que .NET Framework 4.0 (`lib/net40`), et elle s'exécute néanmoins sous
.NET 10 :

| Environnement | Cible | Résultat mesuré |
|---|---|---|
| Application console `net10.0` | DlxLib 1.3.0 | s'exécute, avec l'avertissement `NU1701` (paquet `net40` accepté par le runtime .NET 10) |
| Application console `net48` | DlxLib 1.3.0 | s'exécute sans avertissement (le SDK .NET moderne compile `net48` grâce à `Microsoft.NETFramework.ReferenceAssemblies`) |
| Kernel .NET Interactive des carnets [Search-08](../Search-08-DancingLinks-CSharp.ipynb) (section 8) et [Sudoku-02](../../../Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb) (section 6.3) | `#r "nuget: DlxLib"` | DlxLib **1.3.0.0** s'exécute sous .NET 10 (sorties commises) |

Deux matrices de couverture exacte générale sont partagées avec la section 8 de
Search-08 :

| Instance | Origine | Couvertures exactes |
|---|---|---|
| `knuth` (6 × 7) | matrice (3) du papier [Dancing Links](https://arxiv.org/abs/cs/0011047) de Knuth ; c'est aussi l'exemple de la documentation XML de DlxLib | une seule : `{0, 3, 4}` (les lignes 1, 4 et 5) |
| `readme_dlxlib` (6 × 4) | exemple du [README de DlxLib](https://github.com/taylorjg/DlxLib), qui le présente comme celui du papier | trois : `{0, 3, 4}`, `{1, 2}` et `{2, 4, 5}` |

Le test `test_reference_matrix.py` vérifie ces couvertures par énumération de tous les
sous-ensembles de lignes.

## Ce que contient le dossier

| Fichier | Rôle |
|---|---|
| `DlxBenchmark.csproj` | Projet du banc, qui référence DlxLib 1.3.0 : `net48` sous Windows, `net10.0` sous Linux et macOS |
| `Program.cs` | Le banc : lit des instances sur l'entrée standard, rend le coût d'encodage **séparé** du coût de résolution |
| `run_comparison.py` | Pilote : compile le banc, construit les instances, fait tourner les trois moteurs, compare et écrit les résultats |
| `results/dlx_comparison.json` | Mesures brutes (machines, versions, temps, verdicts de concordance) |
| `results/dlx_comparison.md` | Tableau de synthèse lisible |

## Les trois moteurs

1. **DlxLib** (processus .NET séparé, `net48` ou `net10.0` selon le système) :
   bibliothèque tierce, Algorithm X de Knuth avec structure toroidale, sélection de la
   colonne de taille minimale, énumération paresseuse de **toutes** les solutions.
2. **Moteur Python du dépôt** (`dlx_certificates.DancingLinks`) : même algorithme écrit à la
   main, dans le module qui sert les carnets Sudoku.
3. **Témoins indépendants** : l'énumération de tous les sous-ensembles de lignes pour
   les deux matrices (`witness_matrix`), l'énumération par force brute du dépôt pour le
   4 × 4 (`enumerate_4x4_independent`) et le second encodeur du dépôt pour le 9 × 9
   (`DLXSudokuSolver`, qui n'applique pas le filtrage des candidats incompatibles).
   Aucun moteur n'est son propre témoin : chaque comptage est confronté à une
   implémentation qui ne partage pas son code.

## Protocole de mesure

- **Instances communes** : les deux matrices de couverture exacte générale ci-dessus,
  trois grilles 4 × 4 (unique, à 288 solutions, insoluble) et cinq grilles 9 × 9 prises
  dans le corpus du dépôt (`Puzzles/Sudoku_top95.txt`, `Puzzles/Sudoku_hardest.txt`).
- **Encodage séparé de la résolution** : dans les deux moteurs, l'encodage (construction
  de la matrice 0/1 de couverture exacte) est chronométré à part ; la résolution (montage
  de la structure et parcours) est l'autre phase. L'API générique de DlxLib ne sépare pas
  les deux : sa phase « résolution » inclut donc la construction de sa structure interne,
  de même que la phase « résolution » du moteur Python inclut la construction du
  `DancingLinks` — les deux mesures portent donc sur le même travail.
- **Échauffement et répétitions** : deux exécutions d'échauffement, cinq répétitions
  mesurées, **médiane** retenue (les valeurs de `results/` ont été produites avec trois
  répétitions mesurées et un échauffement, pour rester sous un temps de session raisonnable).
- **Comparaison par contenu, pas par ordre** : les deux moteurs explorent les colonnes
  dans un ordre différent — la colonne de taille minimale n'est pas la même des deux côtés —
  donc l'ordre d'énumération des solutions n'est pas une donnée comparable. Ce sont les
  **ensembles de placements** qui sont comparés.
- **Machines et versions imprimées** : les résultats consignent la version de DlxLib, le
  runtime, la version de Python et la machine.

## Résultats

Voir [`results/dlx_comparison.md`](results/dlx_comparison.md) pour le tableau complet. Sur
toutes les instances, DlxLib, le moteur Python et le témoin s'accordent : **comptes de
solutions identiques** et **ensembles de solutions identiques**, y compris sur la grille
insoluble (0 solution des trois côtés) et sur la grille à 288 solutions.

Deux observations, à lire comme des mesures de machine et non comme des propriétés des
algorithmes :

- l'encodage en C# coûte nettement moins cher que l'encodage en Python, alors que les deux
  font le même travail algorithmique : la matrice dense `bool[,]` du banc et la liste de
  listes du pilote n'ont pas le même coût de construction ;
- la résolution des deux moteurs est du même ordre de grandeur, DlxLib étant le plus
  rapide des deux sur les instances 9 × 9 de ce banc.

## Ce que ce banc ne dit pas

- Il mesure **une** machine et **un** processus par moteur ; il ne compare pas des
  implémentations optimisées à la main (structure creuse, réduction avant recherche), que
  la section 6.3 de [Sudoku-02-DancingLinks-CSharp](../../../Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb)
  mesure de son côté, moteur par moteur.
- Les temps dépendent de la charge de la machine : seule la comparaison **dans une même
  exécution** est porteuse de sens.
- Le moteur Python du dépôt arrête sa recherche sur un plafond de solutions ; le pilote
  passe un plafond hors de portée quand aucun plafond n'est demandé, faute de quoi il
  s'arrêterait à la première solution.

## Ce qui est ailleurs dans le dépôt

- L'**inventaire des autres implémentations** de Dancing Links (dépôts Epita, EPF et ECE,
  avec chemin, révision épinglée et licence) et le **classement des leviers**
  génériques / spécifiques au Sudoku sont dans la section 6 du carnet
  [Sudoku-02-DancingLinks-CSharp](../../../Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb)
  (livrée par la PR #30439). Ce dossier ne les recopie pas : il les complète par la
  comparaison **inter-langages** (C# ↔ Python) et par les instances de **couverture
  exacte générale**, absentes de la mesure du carnet.
- Le **moteur Python** comparé ici est `MyIA.AI.Notebooks/Sudoku/dlx_certificates.py` ; son
  jumeau distille la même structure en Lean (`MyIA.AI.Notebooks/Sudoku/sudoku_lean/Sudoku/ExactCover.lean`).

## Exécution

```bash
cd MyIA.AI.Notebooks/Search/Part1-Foundations/DlxBenchmark
python run_comparison.py            # 5 répétitions mesurées, 2 échauffements
python run_comparison.py --repeats 3 --warmup 1
```

Le pilote compile le banc (`dotnet build`), le lance, écrit
`results/dlx_comparison.json` et `results/dlx_comparison.md`, et sort en code 1 si deux
moteurs divergent sur une instance.

| Système | Cible | Prérequis | Lancement du banc |
|---|---|---|---|
| Windows | `net48` | SDK .NET et .NET Framework 4.8 | `build/DlxBenchmark.exe` |
| Linux, macOS | `net10.0` | SDK .NET 10 (Mono n'est pas nécessaire) | `dotnet build/DlxBenchmark.dll` |

Les fichiers de `results/` versionnés ont été mesurés sous Windows (`net48`). Une
exécution locale les remplace : ne les committez que pour publier de nouvelles mesures.
