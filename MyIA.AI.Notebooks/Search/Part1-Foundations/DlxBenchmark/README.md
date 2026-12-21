# Dancing Links — deux moteurs trouvent-ils les mêmes solutions ?

[↑ Fondements de la recherche](../README.md) · [Dancing Links en C#](../Search-08-DancingLinks-CSharp.ipynb) · [Dancing Links en Python](../Search-08-DancingLinks.ipynb)

Le carnet Search-08 trouve trois façons de couvrir exactement une matrice de six lignes et quatre colonnes. Le banc de ce dossier en trouve trois lui aussi. Essayez pourtant de reporter les numéros de lignes du carnet dans le banc. Dès la première solution, une colonne est couverte deux fois. **Les deux matrices ont les mêmes dimensions et le même nombre de solutions, mais leurs coefficients diffèrent.**

Ce petit piège explique le protocole de comparaison. Avant de chronométrer [DlxLib](https://github.com/taylorjg/DlxLib) et le [moteur Python du dépôt](../../../Sudoku/dlx_certificates.py), il faut leur soumettre la même instance, donner le même sens à chaque ligne et comparer ce que chacun a effectivement trouvé.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour commencer sur papier, cherchez les lignes complémentaires dans [la matrice du pilote](#trois-paires-de-lignes). Pour interpréter une mesure, ouvrez le [tableau des résultats](results/dlx_comparison.md) et gardez à portée de main [le protocole de chronométrage](#que-mesurent-les-deux-chronomètres). Pour répéter l’expérience, vérifiez [la cible .NET et les options du pilote](#exécution).

## Parcours principal — Licence

| Étape | Support | Ce qu'on y apprend |
|---|---|---|
| Former une couverture | [`build_instances` dans le pilote](run_comparison.py) | Choisir des lignes telles que chaque colonne contienne exactement un 1 parmi les lignes retenues. |
| Coder un placement | [Programme C#](Program.cs) et [construction Python](run_comparison.py) | Traduire la position et la valeur d’un chiffre en contraintes de couverture exacte. |
| Comparer | [Résultats détaillés](results/dlx_comparison.json) | Distinguer accord des comptes, égalité des ensembles et intervention d’un témoin. |
| Mesurer | [Expériences du carnet Sudoku-02](../../../Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb) | Étudier l’effet de la représentation et de l’arrêt à la première solution. |

### Trois paires de lignes

L’instance `knuth` de ce banc vient de la constante `KNUTH_MATRIX` du [pilote](run_comparison.py). Les numéros commencent à zéro.

| Ligne | A | B | C | D |
|---|---|---|---|---|
| 0 | 1 | 0 | 0 | 1 |
| 1 | 0 | 1 | 1 | 0 |
| 2 | 0 | 1 | 0 | 1 |
| 3 | 1 | 0 | 1 | 0 |
| 4 | 1 | 1 | 0 | 0 |
| 5 | 0 | 0 | 1 | 1 |

La ligne 0 couvre A et D. Il reste B et C, exactement les colonnes de la ligne 1. Chaque ligne apporte deux colonnes. Une couverture exacte en requiert donc deux, sans chevauchement. On peut ainsi épuiser les possibilités à la main. Les couples sont **{0, 1}, {2, 3} et {4, 5}**.

Dans [Search-08 en C#, section 8](../Search-08-DancingLinks-CSharp.ipynb), la variable `dlxRef` commence par `1 0 0 0`. Les ensembles de lignes y sont {0, 3, 4}, {1, 2} et {2, 4, 5}. Dans le tableau ci-dessus, les lignes 0 et 3 couvriraient déjà A deux fois. Pour vérifier ce que compare une expérience, la première donnée à relire est donc la matrice elle-même.

### De la matrice à la grille

Un placement de Sudoku désigne une case, une ligne qui reçoit ce chiffre, une colonne qui le reçoit et un bloc qui le reçoit. Ces quatre obligations deviennent des colonnes à couvrir. Une solution rassemble les placements qui les satisfont chacune exactement une fois. Le pilote ramène les identifiants internes des deux moteurs aux mêmes placements. Ainsi, deux parcours de recherche peuvent énumérer les solutions en sens inverse et s’accorder entièrement.

Les sorties enregistrées distinguent plusieurs cas.

| Instance | Solutions par moteur | Contrôle supplémentaire |
|---|---:|---|
| Matrice `knuth` | 3 | La vérification manuelle ci-dessus est possible. Le JSON ne fournit aucun troisième calcul. |
| `s4_unique`, grille 4 × 4 déjà remplie | 1 | Énumération indépendante par force brute. |
| `s4_multi`, grille 4 × 4 vide | 288 | Comparaison avec l’ensemble obtenu par force brute. |
| `s4_none`, indices incompatibles | 0 | La recherche exhaustive confirme l’absence de solution. |
| Trois grilles de [top95](../../../Sudoku/Puzzles/Sudoku_top95.txt) et deux de [hardest](../../../Sudoku/Puzzles/Sudoku_hardest.txt) | 1 chacune | Un second encodage utilise le même moteur Python et limite la recherche à deux solutions. |

## Approfondissements — Licence et Master

### Quelle vérification est indépendante

Les champs `counts_equal` et `solutions_equal` du [rapport JSON](results/dlx_comparison.json) sont vrais sur les neuf instances. Le pilote compare les solutions en mémoire et conserve le verdict de cette comparaison. Pour retrouver les ensembles complets, il faut refaire le calcul.

Sur les grilles 4 × 4, la force brute change de méthode. Sur les grilles 9 × 9, le deuxième encodeur fournit un contrôle plus ciblé. Il conserve des candidats que le premier écarte en amont et utilise à nouveau Dancing Links. Le rapport donne sa première solution, mais le pilote compare seulement son compte plafonné à deux à celui de DlxLib. Vérifiez le champ `witness_count_equal` séparément. Le code de sortie 1 sanctionne un désaccord entre les deux moteurs principaux. Une divergence isolée du témoin ne le déclenche pas.

### Que mesurent les deux chronomètres

Le premier temps porte sur la construction de la représentation de l’instance. Le second inclut le montage des structures internes et la recherche. Pour la grille vide 4 × 4, le tableau donne 0,018 ms en C# et 0,661 ms en Python à l’encodage, puis 3,140 ms et 26,709 ms à la résolution. L’énumération des 288 solutions fait partie de ce second travail. Sur la première grille de `top95`, les temps de résolution affichés sont 2,535 ms et 11,059 ms. Ces mesures dépendent notamment des structures de données, du moteur d’exécution et de la machine.

Le tableau emploie le mot « médiane » pour les deux langages. Vérifiez cette étiquette dans les sources. Python appelle `statistics.median`. La fonction `Median` de [Program.cs](Program.cs) prend la valeur du milieu **dans l’ordre d’arrivée** sans trier les durées. Sur une suite de 5, 2 et 4 ms, elle retiendrait 2 ms alors que la médiane vaut 4 ms. Les résultats publiés, obtenus après un échauffement avec trois répétitions, ne conservent pas le détail des temps individuels. Impossible de retrouver après coup la médiane C# à partir de la seule valeur affichée.

## Exécution

Le [projet](DlxBenchmark.csproj) cible `net48` et référence DlxLib 1.3.0. Pour reproduire le banc enregistré sous Windows, prévoyez Python, le SDK .NET pour la compilation et un environnement capable d’exécuter le programme .NET Framework 4.8. Le paquet d’assemblages de référence permet au SDK de compiler cette cible. Le pilote lance ensuite l’exécutable dans un processus distinct.

Depuis ce répertoire, travaillez dans une copie si vous souhaitez conserver les mesures de départ. Le pilote réécrit les deux fichiers de `results/`.

```bash
python run_comparison.py --repeats 3 --warmup 1
```

Sans options, le pilote effectue deux échauffements et cinq répétitions mesurées. Avec `--limit` positif, on peut arrêter tôt la recherche. Deux moteurs peuvent alors atteindre le même plafond en ayant vu des solutions différentes. Consultez `capped` avant de conclure à un dénombrement exhaustif.

### Compatibilité et prolongements

La cible du banc et la possibilité de charger la bibliothèque dans un carnet sont deux questions distinctes. La section 6.3 de [Sudoku-02 en C#](../../../Sudoku/Sudoku-02-DancingLinks-CSharp.ipynb) montre DlxLib 1.3.0.0 sous .NET 10.0.8. Un essai en console `net10.0` a également rapporté trois solutions avec l’avertissement de compatibilité `NU1701`. La cible `net48` reste celle des mesures de ce dossier.

Pour explorer les optimisations, reprenez dans ce même carnet la comparaison entre lignes denses, matrice réduite et représentation creuse. Pour étudier ce qui rend une couverture vérifiable, rapprochez le [certificat Python](../../../Sudoku/dlx_certificates.py) de la [formalisation en Lean](../../../Sudoku/sudoku_lean/Sudoku/ExactCover.lean).
