# Double momentum — suivre la tendance a-t-il payé ?

Le double momentum pose deux questions chaque mois. Quel actif a le plus monté sur douze mois ? Et cet actif a-t-il vraiment monté, ou a-t-il seulement moins baissé que les autres ? Si rien ne monte, le capital part en obligations.

L'idée est simple et sa protection est réelle, mais elle coûte cher sur la période étudiée. De 2015 à 2025, la version classique du [carnet de recherche](research.ipynb) multiplie le capital par 2,40, contre près de 4 pour le fonds SPY simplement conservé. Sa perte maximale est un peu plus faible : 19,8 % contre 23,9 %.

**Statut** : stratégie remplacée par [DualMomentumNoTLT](../DualMomentumNoTLT/README.md), gardée ici comme cas d'étude.

## La règle de `main.py`, pas à pas

Le programme [main.py](main.py) (version v6b) décide une fois par mois, trente minutes après l'ouverture de la première séance. Il examine six fonds : SPY, EFA et EEM pour les actions, TLT pour les obligations longues, GLD pour l'or, DBC pour les matières premières.

1. **Filtrer.** Un fonds n'est retenu que si son cours dépasse sa moyenne des 200 dernières séances et si son rendement sur 126 séances est positif.
2. **Classer.** Les fonds retenus sont rangés par rendement sur 252 séances, du plus fort au plus faible.
3. **Répartir.** Le poids suit le rang, et non l'ampleur du rendement.

| Fonds retenus | Répartition |
|---|---|
| aucun | 100 % en BND |
| un seul | 25 % dans ce fonds, 75 % en BND |
| deux | 2/3 et 1/3 |
| trois | 1/2, 1/3 et 1/6 |

Le refuge est donc **BND**, un fonds obligataire de maturité moyenne. TLT n'est pas un refuge dans ce programme : c'est un candidat comme les autres, qui doit franchir le filtre pour entrer en portefeuille.

Un détail du code mérite un coup d'œil avant de réutiliser la règle. La garde accepte un fonds dès qu'il possède 80 % des barres attendues, soit 202 sur 252, alors que le calcul lit la barre de rang `-252`. Un fonds qui aurait entre 202 et 251 barres ferait échouer la lecture. Les six fonds choisis cotent depuis bien plus longtemps, ce qui cache le défaut ; un fonds récent le révélerait.

## Performance — mesures vérifiées (multi-source)

> **Note honnête (#1621, drainage #9434)** : les anciens chiffres `0.350 / 9.2 % / 33.6 %` affichés avant cette PR étaient **stale** (datent d'avant les itérations `v4→v6b` de `main.py`) et **non-attribués** à un backtest reproductible. Le tableau ci-dessous cite **les mesures actuellement reproductibles** depuis trois sources distinctes du dossier — **trois implémentations différentes** du dual momentum (3-asset naïve, 6-asset avec filtres, exploration paramétrique). Toutes les valeurs sont issues d'une **exécution réelle** des notebooks/fichiers présents sur `main` au moment de cette PR.

| Source | Sharpe | CAGR | Max DD | Période | Univers |
|--------|--------|------|--------|---------|---------|
| [`research.ipynb`](research.ipynb) cell[10/25] (default 12m, 5 bps TC) | **0.460** | **7.89 %** | **-19.81 %** | 2015-2026 | SPY/EFA/BND |
| [`main.py`](main.py) v6b (LEANT backtest, IBKR margin, mode `strategy`) | **0.372** | **7.754 %** | **-15.10 %** | 2015-2024 | SPY/EFA/EEM/TLT/GLD/DBC |
| [`quantbook.ipynb`](quantbook.ipynb) cell[3] (default 12m, 0 TC) | **0.213** | **6.2 %** | **-34.1 %** | 2007-2025 | SPY/EFA/BND |

**Face à SPY conservé**, aucune des deux versions des carnets ne gagne :

| Carnet | Stratégie (Sharpe, rendement annuel, perte maximale) | SPY conservé |
|---|---|---|
| `research.ipynb`, 2015-2025 | 0,460 · 7,89 % · −19,81 % | 0,761 · 13,38 % · −23,93 % |
| `quantbook.ipynb`, 2007-2025 | 0,213 · 6,2 % · −34,1 % | 0,284 · 8,6 % · −56,5 % |

La seconde ligne montre le mieux l'intérêt de la méthode. Sur une période qui contient 2008, la perte maximale passe de 56,5 % à 34,1 %. Le prix payé est de 2,4 points de rendement par an.

**Comparer une colonne de Sharpe d'un carnet à l'autre n'a pas de sens ici**, pour trois raisons :

- le taux sans risque retranché est de 2 % dans `research.ipynb` et de 3 % dans `quantbook.ipynb` ;
- le premier travaille sur des rendements mensuels et compte 0,05 % de frais par changement, le second sur des rendements journaliers sans frais ;
- le premier décide sur la clôture du mois précédent. Le second décide sur la clôture du jour de rotation et applique la nouvelle position au rendement **de ce même jour** : il profite d'une séance qu'il ne pouvait pas connaître. Décaler la position d'une séance corrigerait ce point, et c'est un bon exercice.

**Lecture honnête** : la divergence entre les trois mesures **n'est pas un bug** — ce sont **trois implémentations distinctes** du même concept dual-momentum :
- `research.ipynb` utilise la définition classique Antonacci (3-asset, lookback 12m, seuil absolu 0, 5 bps TC).
- `main.py` v6b utilise une version enrichie (6-asset, filtre SMA200 + 6m, momentum tilt weighting) — **itération retenue** parmi les variantes testées (cf log v4→v6b dans le docstring).
- `quantbook.ipynb` utilise la version 3-asset sans coûts de transaction sur **19 ans** (incl. GFC 2008 + COVID 2020 + bear 2022).

Pour un usage pédagogique en 2026, **`research.ipynb` est la référence** (période complète 2015-2026, méthode Antonacci pure). Pour étudier un programme complet exécuté sur QuantConnect, prendre **`main.py` v6b**. Pour comprendre la sensibilité aux paramètres, **`quantbook.ipynb` cell[3-7]** montre la grille lookback × seuil × refuge × univers × régime. Provenance détaillée : [`MANIFEST.md`](assets/readme/MANIFEST.md).

## Figures du notebook de recherche

Le notebook [`research.ipynb`](research.ipynb) documente l'analyse du dual momentum : exploration, comparaison des drawdowns entre configurations, robustesse au lookback (H2) et Sharpe glissant. Ces figures portent sur la version à trois fonds (SPY, EFA, BND), sans TLT. Provenance détaillée : [`MANIFEST.md`](assets/readme/MANIFEST.md).

**Exploration — cartographier les régimes avant de calibrer.** L'analyse exploratoire examine la dynamique des actifs de l'univers (rendements, volatilité, corrélations) pour distinguer les régimes où le signal de momentum est fiable de ceux où il se retourne — le diagnostic préalable à tout calibrage.

<p align="center">
  <img src="assets/readme/dm-exploration.png" alt="Analyse exploratoire dual-panel 2015-2026 — gauche : rendements cumulés Buy & Hold base 1 sur 11 ans, BND bleu termine ~1.25, EFA orange ~2.20, SPY vert ~4.0 (le grand gagnant) ; droite : volatilité réalisée 63j annualisée, pic commun mars 2020 (COVID) vers 0.60 pour SPY vert, rebond vers 0.34 vers 2024, BND reste la moins volatile (~0.05-0.10) sur toute la période (axe Y gauche 1.0→4.0, axe Y droite 0→0.60, axe X 2016→2026)" width="900"/><br>
  <em>Exploration — dual-panel BND/EFA/SPY 2015-2026 : gauche = rendements cumulés (SPY ~4.0, EFA ~2.20, BND ~1.25), droite = volatilité 63j annualisée avec pic COVID mars 2020 (~0.60 SPY). BND = valeur refuge structurellement moins volatile (cellule 4 du notebook, audit vision c.438).</em>
</p>

**Pertes — ce que la protection change, et ce qu'elle ne change pas.** En mars 2020, la stratégie perd autant que SPY, un peu plus de 19 % : la chute est trop rapide pour une décision mensuelle. En 2022, elle limite la perte à moins de 20 %, contre près de 24 % pour SPY. Elle met ensuite plus longtemps à revenir à son sommet, parce qu'elle est encore en obligations quand les actions remontent.

<p align="center">
  <img src="assets/readme/dm-drawdown.png" alt="Diagnostic complet Dual Momentum vs SPY Buy &amp; Hold 2015-2026, triple-panel empile : haut = equity cumulee Dual Momentum bleu plein termine ~2.25 vs SPY B&amp;H orange tirets termine ~3.9 (le B&amp;H gagne sur la periode complete, rally 2017+2020+2024) ; milieu = Holdings par mois en barres verticales empilees, SPY vert domine quand momentum US positif, EFA bleu sur periodes Europe forte (2017), BND gris sert de refuge lors des stress (2022) ; bas = Drawdown comparison, Dual Momentum bleu avec aire bleu clair descend au plus bas a -19,8% fin 2023, SPY B&amp;H orange tirets descend a -23,9% en 2022 ; les deux perdent environ 19% en mars 2020, et Dual Momentum reste plus longtemps sous son sommet en 2016, 2019 et 2023 (axe Y haut 1.0→4.0, axe Y bas -25%→0%)" width="900"/><br>
  <em>Drawdown — triple-panel equity/holdings/drawdown Dual Momentum vs SPY B&amp;H 2015-2026 : haut = equity (Dual ~2.25 vs SPY ~3.9), milieu = holdings mensuels empilés (SPY/EFA/BND selon régime), bas = pertes depuis le dernier sommet, au plus −19,8 % pour Dual Momentum (fin 2023) et −23,9 % pour SPY (2022) (cellule 14 du notebook).</em>
</p>

**H2 — robustesse au *lookback*, ou la stabilité du signal.** La deuxième hypothèse teste si la performance tient quand on change la fenêtre de momentum (*lookback period*). Une courbe plate signe un signal robuste ; une courbe qui s'effondre révèle un sur-ajustement à une fenêtre unique.

<p align="center">
  <img src="assets/readme/dm-h2-lookback.png" alt="Test robustesse H2 impact du lookback period, dual-panel bar charts avec 6 lookbacks testes (3, 6, 9, 12, 18, 24 mois) : gauche = Sharpe Ratio barres bleues (axe Y 0→0.85) 3 mois ~0.62, 6 mois ~0.39 le pire, 9 mois ~0.46, 12 mois ~0.46, 18 mois ~0.60, 24 mois ~0.88 le meilleur ; droite = Max Drawdown absolu barres saumon/orange (axe Y 0→0.27) 3 mois ~0.20, 6 mois ~0.24, 9 mois ~0.20, 12 mois ~0.20, 18 mois ~0.27 le pire, 24 mois ~0.24. Conclusion visuelle : lookback 24 mois offre le meilleur couple Sharpe/MaxDD (~0.88 Sharpe pour ~24% DD), tandis que 18 mois est a eviter (Sharpe 0.60 mais DD 27%). Pas de correlation monotone entre longueur du lookback et performance, la robustesse est non-lineaire" width="900"/><br>
  <em>H2 — dual-panel robustesse Sharpe/MaxDD par lookback 3-24 mois : gauche = Sharpe Ratio (axe Y 0→0.85, barres bleues, winner 24 mois ~0.88), droite = Max Drawdown abs (axe Y 0→0.27, barres saumon, pire 18 mois ~0.27). Conclusion : 24 mois = meilleur couple Sharpe/MaxDD, 18 mois à éviter (cellule 16 du notebook, audit vision c.438).</em>
</p>

**Sharpe glissant — le résultat dépend de l'année.** Le ratio de Sharpe est recalculé chaque mois sur les douze mois précédents, pour la stratégie et pour SPY conservé. Les deux courbes montent et descendent ensemble, et celle de la stratégie passe le plus souvent en dessous. Aucune autre variante n'y figure.

<p align="center">
  <img src="assets/readme/dm-sharpe.png" alt="Analyse stabilite temporelle du Sharpe Ratio glissant sur 12 mois (axe Y -2→+5, axe X 2016→2025) : deux courbes plus ligne de reference. Dual Momentum bleu plein oscille autour de SPY B&amp;H orange tirets, mais sous-performe presque toujours (Dual Momentum plus bas sur la majeure partie de la periode). Pics conjoints vers +4.5 en 2017 (rally synchronise) ; Dual Momentum touche -1.8 vers 2018-2019 (sous-performance marquee), remonte vers +1.5 vers 2024, finit vers +1.2 vs SPY ~+1.4 fin 2025. Sharpe=0.5 target ligne horizontale verte pointillee = seuil de rentabilite ajustee au risque, les 2 strategies passent au-dessus en 2017, 2020, 2021, 2024, et plongent en dessous en 2018-2019, 2022-2023 (stress periods ou momentum defavorable). Demontre la forte variance temporelle du momentum (fenetre de lookback glissante = signal bruite)" width="900"/><br>
  <em>Sharpe — line plot unique Sharpe Ratio glissant 12 mois 2016-2025 (axe Y -2→+5) : Dual Momentum bleu plein vs SPY B&amp;H orange tirets, ligne horizontale verte pointillée Sharpe=0.5 target. Pics conjoints +4.5 en 2017, creux Dual Momentum -1.8 vers 2018-2019, fin +1.2 vs SPY +1.4 fin 2025. Forte variance temporelle du momentum (cellule 21 du notebook, audit vision c.438).</em>
</p>

## Le remplacement tient-il ses promesses ?

[DualMomentumNoTLT](../DualMomentumNoTLT/README.md) change l'univers (SPY, QQQ, IEF, GLD, XLP) et la répartition (deux fonds à 50 %). Les deux programmes ont été mesurés sur QuantConnect de 2015 à 2024 :

| Programme | Sharpe | Rendement annuel | Perte maximale |
|---|---|---|---|
| `DualMomentum` v6b | 0,372 | 7,754 % | 15,10 % |
| `DualMomentumNoTLT` | 0,446 | 10,05 % | 21,4 % |

Le remplacement rapporte davantage, avec un meilleur Sharpe, mais **sa perte maximale est plus forte**. Retirer TLT n'a donc pas réduit le risque : les deux programmes diffèrent par l'univers, le nombre de lignes et les poids, et l'écart ne peut pas être attribué à TLT seul. La page du remplacement conclut d'ailleurs qu'il ne bat ni SPY ni un portefeuille 60/40 (`NO BEATS`).

> **Chiffres périmés (#1621, #9434)** : d'anciennes versions de cette page donnaient 0,350 / 9,2 % / 33,6 % pour `DualMomentum` et 0,469 / 11,0 % / 23,6 % pour le remplacement. Aucun backtest identifié ne les reproduit, et la baisse de la perte maximale qu'ils annonçaient est contredite par le tableau ci-dessus.

## Ce que 2022 apprend sur les obligations longues

On présente souvent TLT comme une valeur refuge. Cela suppose que les obligations montent quand les actions baissent. L'hypothèse a tenu pendant le choc de mars 2020, puis elle a cédé en 2022 : la hausse des taux a fait baisser les actions et les obligations en même temps.

Plus une obligation est longue, plus son prix réagit aux taux ; c'est le risque de **duration**. TLT, qui détient des échéances de plus de vingt ans, y est très exposé. IEF, entre sept et dix ans, l'est moins, mais il l'est aussi. Remplacer TLT par IEF diminue ce risque sans le supprimer.

Le filtre de `main.py` répond à une partie du problème : un fonds qui passe sous sa moyenne de 200 séances n'est plus candidat. Il ne protège pas contre la baisse de BND, que le programme achète sans condition quand aucun fonds ne monte. Le `quantbook.ipynb` compare quatre refuges de 2007 à 2025 : Sharpe de 0,213 avec BND, 0,204 avec IEF, 0,192 avec SHY et 0,348 avec GLD. L'or arrive en tête, mais il est aussi le plus risqué des quatre, et le choix est fait après avoir vu les résultats.

## Ce qu'il faut retenir

1. **Une protection se paie.** Sortir du marché réduit la pire perte et fait manquer une partie des rebonds.
2. **Le signal peut se tromper de sens.** De 2015 à 2025, SPY a gagné en moyenne 0,97 % le mois suivant un signal positif, et 2,57 % après un signal négatif. Il n'y a que 17 mois de signal négatif : c'est une alerte, pas une loi.
3. **Un réglage ne fait pas une preuve.** Entre 3 et 24 mois de mémoire, le Sharpe va de 0,389 à 0,878 sans ordre apparent. Retenir 24 mois parce que c'est le maximum serait choisir après coup.
4. **Un chiffre sans source ne se compare pas.** Cette page a affiché des mesures qu’aucun backtest identifié ne permettait de refaire.

## Pour continuer

- [DualMomentumNoTLT](../DualMomentumNoTLT/README.md) : le remplacement, ses ordres et ses tests statistiques.
- [SectorMomentum](../SectorMomentum/README.md) : la même idée appliquée à des secteurs.
