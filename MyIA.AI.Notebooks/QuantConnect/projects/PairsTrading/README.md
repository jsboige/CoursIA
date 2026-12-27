# PairsTrading Strategy

**Statut** : BROKEN — contre-exemple à visée pédagogique

## Performance mesurée (version livrée)

| Métrique | Valeur |
|----------|--------|
| Sharpe Ratio | **-0.323** |
| CAGR | 1,2 % |
| Max Drawdown | 11,3 % |
| Rendement net rapporté | +13,1 % |
| PSR | 0,0 % |
| Ordres | 496 |
| Jours tradables | 2 516 |
| Période | 2015-01-01 → 2024-12-31 |

Provenance : backtest QC Cloud, projet `41588496`, run
`774046a861d016e219fff9211c4e5b7c`, exécuté sur une copie exacte du
`main.py` de ce dépôt. La fenêtre fait partie de la mesure : un chiffre
sans son code ni sa fenêtre ne vaut rien. Le rapport MCP retourne aussi
`netProfitAbsolute` ($15,019.88), qui ne se raccorde pas au rendement net
rapporté ; seul le pourcentage est présenté comme rendement.

## Le code livré, sans embellissement

`main.py` ne calibre **aucun ratio de couverture** : le spread est le
ratio logarithmique des prix (coefficient fixe à 1). Fenêtre roulante de
60 jours, entrée à |z| > 2, sortie quand z recroise 0, stop-loss à
|z| > 4, positions dollar-neutres à 15 % par jambe. Toute mention d'un
hedge ratio OLS dans les versions antérieures de cette documentation
décrivait une v2 qui n'a jamais été livrée dans le dépôt.

## Mesures supersédées (ne pas citer comme résultat de ce code)

| Chiffre | Fenêtre | Code | Statut |
|---------|---------|------|--------|
| -0.361 | 2010 → 2026-03-05 | v2 non livrée | abandonné |
| -0.280 | 2015 → 2024 | v2 non livrée | abandonné |

La v2 (hedge ratio OLS + filtre de cointégration d'Engle-Granger,
paires GLD/SLV et TLT/IEF, lookbacks 120/252) n'existe pas dans le
dépôt : ses chiffres ne sont pas reproductibles depuis ce qui est
versionné. Seule la mesure de la version livrée, ci-dessus, fait foi.

## Pourquoi cette stratégie a échoué

### Cause racine : spread non stationnaire

L'hypothèse fondamentale du pairs trading est que le spread entre les
deux titres est **stationnaire et mean-reverting**. Cette stratégie
suppose :

1. Que le spread revient à sa moyenne
2. Que des opportunités d'arbitrage statistique existent durablement

**Mesuré sur 2015-2024** :

- Les paires d'ETF US n'ont montré **aucune relation de cointégration
  stable** sur la fenêtre
- Le spread a divergé durablement au lieu de revenir à sa moyenne
- Résultat : un Sharpe négatif sur dix ans, sans avantage (edge)

### Leçons retenues

1. **La cointégration est rare dans les actions US** : la plupart des
   actifs qui paraissent corrélés ne sont PAS cointégrés
2. **Changements de régime** : la fenêtre 2015-2024 inclut bull, bear,
   COVID et choc inflationniste — des ruptures qui brisent la
   stationnarité du spread
3. **Coûts de transaction** : le spread trading nécessite des
   rééquilibrages fréquents, ce qui érode tout avantage théorique
4. **Une mesure sans provenance n'est pas une mesure** : deux chiffres
   publiés ici pendant des mois venaient d'un code absent du dépôt.
   La correction est la mesure de la version livrée, pas un nouveau
   chiffre de remplacement

## Quand le pairs trading PEUT fonctionner

Cette classe de stratégies peut fonctionner dans :

- **Des classes d'actifs différentes** : matières premières, futures, FX
  où la cointégration est plus fréquente
- **Des régimes de marché spécifiques** : certains environnements de
  volatilité
- **Des fenêtres temporelles plus courtes** : une cointégration
  in-sample peut exister sur des périodes limitées

**Pour les actions US (2015-2024)** : cette approche a échoué de façon
constante sur la version livrée.

## Valeur pédagogique

Cette stratégie est conservée comme **contre-exemple** pour illustrer :

- Le danger de supposer que corrélation = cointégration
- Pourquoi le backtesting doit couvrir la période complète
  (2015-2024, pas seulement 2015-2020)
- L'importance de la conscience du régime dans la conception de
  stratégies
- Quand abandonner une idée de stratégie (après 2-3 itérations ratées)
- La discipline de provenance : run id + code + fenêtre, toujours

## Références

- **QuantBook** : `quantbook.ipynb` — notebook de recherche avec tests
  de cointégration
- **Research** : `research.ipynb` — analyse exploratoire

---

**Note** : cette stratégie n'est PAS recommandée pour le trading en
live. Elle sert d'avertissement sur l'importance de valider les
hypothèses fondamentales (cointégration) avant de déployer du capital.
