# QuantConnect — jumeaux C#

Les carnets de cette section sont les **jumeaux .NET** des carnets Python de
[QuantConnect](../Python/README.md) avec le même contrat pédagogique. Les calculs analytiques sont comparables et les simulations utilisent leurs propres générateurs. Les carnets sont
écrits en **C# / .NET Interactive**, BCL pur, sans package externe.

Chaque jumeau est enregistré au registre des parités
(`scripts/notebook_tools/twin_pairs.d/`), qui porte son niveau de parité et
les différences connues entre les deux côtés.

### Pourquoi reprendre ces deux calculs en C# ?

Les deux carnets étudient une incertitude sur un nombre affiché par le logiciel. Pour le prix d’une option européenne, la formule de Black et Scholes donne une référence sous les hypothèses du modèle. Pour le ratio de Sharpe d’une stratégie, on ne dispose en général que d’une histoire de marché. Il faut donc apprendre à mesurer la variabilité de l’estimateur.

L’environnement .NET Interactive suffit pour refaire les calculs. Vous pouvez isoler une fonction de valorisation ou un estimateur avant de reprendre la stratégie complète dans LEAN.

## Comment lire ce README

| Carnet | Ce qu'on y apprend |
|--------|--------------------|
| [QC-06b-Valorisation-Derives-CSharp](QC-06b-Valorisation-Derives-CSharp.ipynb) | Les trois moteurs de valorisation d'un dérivé (Black-Scholes en forme fermée, arbre binomial CRR, Monte-Carlo) reconduits en C# : fonction normale implémentée depuis le bas, convergence oscillante de l'arbre, put américain et prime d'exercice anticipé, intervalle de confiance de la simulation — **les mêmes chiffres que le jumeau Python** |
| [QC-12b-Validite-Backtests-CSharp](QC-12b-Validite-Backtests-CSharp.ipynb) | Pourquoi un Sharpe positif n'est jamais une preuve d'avantage : erreur-type du Sharpe mesurée par simulation, distribution du pur bruit, PSR (Probabilistic Sharpe Ratio) et ses deux pièges de saisie, surapprentissage par balayage de paramètres, dérive d'une fenêtre ouverte — et le seuil de référence que le moteur LEAN applique réellement, lu dans sa source |

### Organiser la comparaison avec Python

Pour la [valorisation](QC-06b-Valorisation-Derives-CSharp.ipynb), fixez les mêmes dates, la même volatilité et les mêmes conventions de taux. Augmentez la profondeur de l’arbre binomial puis le nombre de tirages de Monte-Carlo. Le premier calcul se rapproche de la référence par discrétisation, le second donne une estimation avec un intervalle d’incertitude. Autoriser l’exercice anticipé change le contrat lui-même. Écartez alors la formule européenne comme arbitre universel.

Pour [la validité du backtest](QC-12b-Validite-Backtests-CSharp.ipynb), reproduisez d’abord les calculs analytiques. Les générateurs aléatoires propres aux deux langages peuvent produire des trajectoires différentes. Comparez les distributions du Sharpe estimé, puis regardez ce que devient la meilleure valeur quand vous augmentez le nombre de paramètres essayés. Que resterait-il de la sélection si vous deviez annoncer le paramétrage avant de voir la fenêtre suivante ?

## Approfondissements

| Carnet | Rattaché à | Ce qu'on y apprend |
|--------|------------|--------------------|
| [QC-06b-Valorisation-Derives-CSharp](QC-06b-Valorisation-Derives-CSharp.ipynb) | [06b Python](../Python/QC-Py-06b-Derivatives-Valuation-From-Scratch-Python.ipynb) | Le port C# du carnet de valorisation from-scratch : mêmes moteurs, mêmes verdicts, en .NET |
| [QC-12b-Validite-Backtests-CSharp](QC-12b-Validite-Backtests-CSharp.ipynb) | [12b Python](../Python/QC-Py-12b-Backtest-Validity-Python.ipynb) | Le port C# du carnet de validité du backtest : mêmes calculs analytiques au dixième, simulations propres à son générateur, et ce que la source du moteur ajoute au seuil du PSR |

Le jumeau Python se lit d'abord : la version C# en reprend le contrat et les
mesures, et n'y ajoute — outre le langage d'exécution — que ce qui se lit dans
une source citée (pour QC-12b, le seuil de référence du moteur).
