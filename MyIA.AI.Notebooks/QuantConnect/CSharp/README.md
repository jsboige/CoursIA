# Finance en C# — quel crédit accorder à un chiffre simulé ?

[↑ QuantConnect](../README.md) · [Parcours en Python](../Python/README.md) · [Options](../Python/QC-Py-06-Options-Trading-Python.ipynb) · [Analyse des simulations historiques](../Python/QC-Py-12-Backtesting-Analysis-Python.ipynb)

Ces deux travaux sont les jumeaux .NET des carnets Python : même contrat, mêmes calculs analytiques, même pédagogie, écrits en C# avec la bibliothèque standard, sans paquet externe. Le carnet QC-06b compare la forme fermée de Black-Scholes, l'arbre binomial CRR et Monte-Carlo ; QC-12b mesure l'erreur-type du Sharpe, le bruit du meilleur essai, le PSR et la dérive d'une fenêtre ouverte.

Un programme estime le prix d'une option à 10,454572. Un rapport publié donne à une stratégie un ratio de Sharpe de 0,787. Ces décimales donnent une impression de précision. Combien d'entre elles sauriez-vous défendre ?

Pour le prix de l'option, on peut partir d'un contrat assez simple pour disposer d'une formule de référence. On mesure alors directement l'erreur d'une approximation. Pour une stratégie, son rendement futur reste inconnu. Il faut inventer une autre expérience de contrôle. **Que pourrait obtenir, par le seul jeu du hasard, quelqu'un qui essaie plusieurs stratégies et ne publie que la meilleure ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Ces deux travaux prolongent les étapes 06 et 12 du parcours en Python. Commencez par la question financière qui vous intéresse. Lisez la version Python pour poser les hypothèses, puis ouvrez le carnet C# en regard pour retrouver le calcul avec la bibliothèque standard de .NET.

## Approfondissements — Licence avancée

| Carnet C# | Repère dans le parcours Python | Ce qu'on y apprend |
|---|---|---|
| [Valoriser un produit dérivé](QC-06b-Valorisation-Derives-CSharp.ipynb) | [06b — Trois méthodes de valorisation](../Python/QC-Py-06b-Derivatives-Valuation-From-Scratch-Python.ipynb) | Séparer l'erreur due au découpage du temps, le prix du droit d'exercer plus tôt et l'incertitude d'une simulation. |
| [Évaluer un test historique](QC-12b-Validite-Backtests-CSharp.ipynb) | [12b — Validité d'un backtest](../Python/QC-Py-12b-Backtest-Validity-Python.ipynb) | Quantifier la dispersion d'un ratio de Sharpe et mesurer l'effet de la sélection du meilleur résultat. |

### Autour de 06 — Une référence pour trois méthodes

Le sous-jacent vaut 100 et le prix d'exercice est lui aussi de 100. L'échéance est à un an, le taux à 5 % et la volatilité à 20 %, sans dividende. Pour suivre le calcul, il est utile de connaître l'espérance, l'actualisation et la loi normale.

Le carnet écrit d'abord une approximation de la fonction de répartition de la loi normale. La formule de Black-Scholes donne alors **10,450575** pour l'option d'achat européenne et **5,573518** pour l'option de vente. La parité entre les deux prix donne un premier contrôle. Les sensibilités du prix permettent ensuite de demander ce qui changerait si le cours ou la volatilité variait.

L'arbre binomial CRR découpe la même année en pas successifs. Pour l'option d'achat, l'écart absolu à la formule passe de 0,197166 à 10 pas à 0,000992 à 2 000 pas. Regardez la colonne des tailles avant de conclure sur l'allure de la convergence. Toutes les valeurs retenues sont paires. Pour observer une éventuelle alternance, intercalez les tailles impaires voisines.

L'intérêt de l'arbre apparaît quand on donne au détenteur d'une option de vente la liberté d'exercer avant l'échéance. À chaque nœud, on compare le gain immédiat à la valeur de l'attente. Avec 1 600 pas, le même arbre donne 5,572276 pour l'option européenne et 6,089893 pour l'américaine. Le carnet mesure une prime d'exercice anticipé de **0,517616**, calculée avant l'arrondi des prix.

La simulation de Monte-Carlo revient à l'option d'achat initiale. À un million de tirages, on retrouve les 10,454572 de départ. La demi-largeur de l'intervalle de confiance à 95 % est de 0,028818. L'écart à la formule tient largement dans cette marge. Comparer les six décimales des deux estimations aurait détourné l'attention de l'information utile.

### Autour de 12 — Quand on garde le meilleur essai

Le ratio de Sharpe rapporte un rendement excédentaire moyen à sa volatilité. Le carnet part de quatre ratios publiés et de la durée des historiques correspondants. Les intervalles approximatifs à 95 % contiennent tous zéro. Pour voir comment la durée joue, le programme simule des rendements journaliers gaussiens indépendants de moyenne nulle, à raison de 252 séances par an.

Sur les séries simulées de sept ans, le ratio annualisé a un écart-type de 0,378. Même sans avantage, certaines réalisations sont flatteuses. Le carnet tire alors plusieurs variantes et conserve le plus grand ratio.

| Expérience sous l'hypothèse de bruit seul | Fréquence d'un résultat au moins égal à 0,787 |
|---|---:|
| Examiner une seule variante | 1,9 % |
| Retenir la meilleure parmi huit | 14,2 % |

Ces fréquences décrivent la procédure de sélection simulée. Elles ne donnent pas la probabilité que le résultat historique soit dû au hasard. Pour interpréter un chiffre publié, il faudrait notamment connaître les essais écartés et les dépendances entre les variantes.

### Lire un ratio de Sharpe probabiliste

Le *Probabilistic Sharpe Ratio* (PSR) évalue la plausibilité d'un dépassement de seuil à partir d'un échantillon. Avant de reproduire un chiffre, relevez trois conventions.

- **Le seuil.** L'extrait de source du moteur LEAN cité dans le carnet utilise un Sharpe de référence de 1,0 annualisé. Un calcul contre zéro répond à une autre question. Vérifiez la version du moteur qui a produit le rapport.
- **La période.** Si l'effectif compte des jours, exprimez les ratios à l'échelle journalière. L'asymétrie et les moments d'ordre supérieur empêchent de corriger toute la formule par une simple annualisation finale.
- **La kurtose.** La formule présentée attend une kurtose brute. Une bibliothèque qui renvoie l'excès de kurtose lui retranche 3. L'effet de cette différence dépend des autres valeurs saisies.

Pour les paramètres choisis dans le carnet, le PSR dépasse 95 % dès la 127ᵉ observation dans le cas gaussien. Avec les queues épaisses de l'autre exemple, il reste sous ce seuil à la 252ᵉ. La durée nécessaire dépend donc aussi de la distribution supposée.

## Installation — Pratique

Préparez [Jupyter et .NET Interactive](../../../docs/reference/kernels-runtime.md), puis sélectionnez le noyau `.net-csharp`. Depuis la racine du dépôt, ces commandes enregistrent les noyaux après installation de l'outil et ouvrent le dossier des deux carnets.

```bash
dotnet interactive jupyter install
jupyter kernelspec list
python -m jupyter lab MyIA.AI.Notebooks/QuantConnect/CSharp
```

Exécutez les cellules dans l'ordre. Les calculs utilisent la bibliothèque de base de .NET, sans paquet financier supplémentaire, compte distant ni téléchargement de cours. Les chiffres historiques servent d'entrées à l'analyse. Le code simule des trajectoires et des rendements localement, sans lancer de backtest LEAN.

Pour comparer les langages, vérifiez d'abord le contrat, la parité des options et les conventions de calcul du PSR. Les simulations C# emploient `System.Random`. Entre deux générateurs différents, comparez les dispersions et les intervalles en tenant compte du nombre de tirages.

## Pour aller plus loin — Recherche

Dans le carnet sur les options, complétez l'exercice de couverture empirique. Sur de nombreuses répétitions, combien d'intervalles annoncés à 95 % contiennent le prix de référence ? Reprenez ensuite le calcul avec des tirages antithétiques, qui associent à chaque choc son opposé. Comparez les largeurs à budget de calcul égal.

Dans le carnet sur les tests historiques, modifiez le nombre de variantes en concurrence. Puis revenez au tableau qui compare plusieurs horizons. À chaque durée, le programme effectue des tirages indépendants. Pour étudier l'évolution d'une stratégie au fil du temps, comment construiriez-vous des fenêtres de longueur croissante sur une **même** trajectoire ?

## Ressources

- Les fiches du registre `scripts/notebook_tools/twin_pairs.d/` documentent le niveau de parité et les différences connues entre les langages : [valorisation des dérivés](../../../scripts/notebook_tools/twin_pairs.d/QuantConnect/qc-06b-valorisation-derives.yaml) et [validité des backtests](../../../scripts/notebook_tools/twin_pairs.d/QuantConnect/qc-12b-validite-backtests.yaml).
- Le jumeau Python se lit d'abord : la version C# reprend son contrat et ses mesures. Outre le langage, elle n'ajoute que ce qui se lit dans une source citée, notamment le seuil de référence du moteur dans QC-12b.
- [Poursuivre vers les contrats à terme et le marché des changes](../Python/QC-Py-07-Futures-Forex-Python.ipynb) après l'étude des options.
