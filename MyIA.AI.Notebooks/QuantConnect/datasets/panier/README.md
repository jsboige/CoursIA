# Panier multi-actifs — de quels cours dispose-t-on vraiment ?

[↑ QuantConnect](../../README.md) · [Apprentissage sur les marchés](../../ML-Training-Pipeline/README.md) · [Comparer les calendriers crypto](../yfinance/crypto_panier/README.md)

Le dimanche, le bitcoin cote. Le fonds obligataire dont on voudrait comparer le rendement à celui du bitcoin n’a pas de nouvelle clôture. Faut-il supprimer cette journée, reporter le dernier prix connu ou attendre la prochaine séance commune ? Avant de calculer le moindre rendement, on a déjà commencé à choisir ce que le modèle apprendra.

Ce dossier décrit comment constituer un panier journalier pour étudier ces choix. À la première ouverture du dépôt, **les séries du panier restent à construire**. La liste des symboles fixe l’univers visé. Les fichiers effectivement lus et les dates auxquelles chacun contient un prix déterminent l’échantillon de l’expérience.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour découvrir la composition du panier, partez des [sept groupes](#sept-groupes-pour-varier-les-expositions). Pour préparer les données, suivez [la construction](#construire-le-panier), puis [vérifiez les colonnes](#du-rapport-aux-colonnes-lues). Si vous souhaitez commencer hors ligne avec des cours déjà disponibles, le [panier crypto](../yfinance/crypto_panier/README.md) propose un exercice autonome.

## Sept groupes pour varier les expositions

| Groupe | Symboles attendus | Ce qu'on y apprend |
|---|---|---|
| Actions américaines | `SPY`, `RSP`, `IWM` | Mesurer ce qui change avec la pondération des grandes valeurs ou la taille des sociétés suivies. |
| Secteurs | `XLF`, `XLK`, `XLV`, `XLY`, `XLP`, `XLI`, `XLU`, `XLB`, `XLRE`, `XLC` | Distinguer une tendance de marché d’une rotation entre secteurs. |
| Volatilité | `VIX`, demandé sous `^VIX` | Lire un indice de volatilité comme une information de marché. Sa variation ne donne pas directement le rendement d’une position négociable. |
| Obligations américaines | `TLT`, `IEF`, `SHY` | Comparer des sensibilités différentes à une même variation des taux. |
| Matières premières | `GLD`, `USO`, `DBA` | Confronter les dynamiques de l’or, du pétrole et des produits agricoles à travers des fonds. |
| International | `EFA`, `EEM` | Étudier des expositions géographiques dont les séances ne coïncident pas toujours. |
| Cryptoactifs | `BTC-USD`, `ETH-USD`, `LTC-USD`, `XRP-USD` | Rendre visibles les effets d’une cotation sept jours sur sept. |

La règle dite « anti-biais » écarte les actions individuelles `AAPL`, `MSFT`, `GOOG`, `AMZN`, `NVDA`, `TSLA` et `META` de l’univers d’entraînement. Les fonds peuvent encore détenir ces titres. Écarter une poignée de valeurs très étudiées laisse donc ouvertes les questions de concentration, de sélection rétrospective des instruments et de surapprentissage.

## Construire le panier

Depuis la racine du dépôt, dans un environnement Python avec `pandas`, `yfinance` et un moteur Parquet comme `pyarrow`, lancez le [constructeur](../../../../scripts/datasets/build_panier_anti_bias.py). Fixez la fin de la demande pour pouvoir la décrire lors d’une comparaison. Sans `--end`, le constructeur prend la date du jour.

```bash
python scripts/datasets/build_panier_anti_bias.py --start 2015-01-01 --end 2026-05-23
```

Le [téléchargeur](../../../../scripts/datasets/download_yfinance.py) demande des prix ajustés, utilise un cache Parquet dans `MyIA.AI.Notebooks/QuantConnect/datasets/yfinance_cache/` et écrit un CSV par symbole. La borne de fin est exclue de la demande. Les fichiers indiquent la période demandée. Les premières observations de `XLRE` et `XLC`, par exemple, sont postérieures à janvier 2015. Relevez les bornes effectives dans les données.

Chaque ligne suit le schéma `Date,Open,High,Low,Close,Volume`. La date est au format `AAAA-MM-JJ`. Pour les instruments cotés en dollars, les quatre prix sont l’ouverture, le plus haut, le plus bas et la clôture. Le volume se lit à part. Pour un indice, vérifiez le sens de chaque champ avant de l’assimiler à un prix ou à un volume échangé.

Pour repartir des CSV locaux sans nouveau téléchargement, utilisez la commande suivante.

```bash
python scripts/datasets/build_panier_anti_bias.py --skip-download
```

Avec `--skip-download` comme avec `--validate-only`, le programme écrit `panier_report.json` et, s’il trouve des clôtures, reconstruit `panier_close_all.csv`. Il peut donc remplacer une synthèse existante. Si plusieurs versions d’un symbole cohabitent, le premier fichier correspondant au motif peut être retenu. Utilisez `--output-dir` pour isoler des millésimes différents, puis passez ce répertoire au chargeur avec `panier_dir`.

## Approfondissements — Licence et Master

### Du rapport aux colonnes lues

Le rapport donne, par instrument, le fichier retenu, le groupe, les dates extrêmes, le nombre de lignes et `nan_close`. L’état `ok` indique qu’un fichier a été trouvé et lu. Il reste à vérifier la présence de la clôture, ses valeurs manquantes et l’alignement final. Une clôture absente du fichier donne `nan_close = -1`.

Un cas permet de tester toute la chaîne. Le fichier `^VIX_…csv` est reconnu par la validation et par le [chargeur individuel](../../ML-Training-Pipeline/scripts/panier_loader.py). La fonction `generate_summary_csv` cherche uniquement `VIX_*.csv` pour cet indice. On peut ainsi obtenir **26 symboles reconnus et 25 colonnes de clôture**. Pour le constater sur vos données, placez-vous dans `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline/scripts/`.

```python
from panier_loader import get_panier_symbols, load_panier, load_panier_closes

attendus = set(get_panier_symbols())
series = load_panier(auto_fetch=False)
clotures = load_panier_closes(auto_fetch=False)
print("Fichiers absents", sorted(attendus - set(series)))
print("Colonnes absentes", sorted(attendus - set(clotures)))
print(clotures.isna().sum())
```

Sans filtre de groupe, `load_panier_closes` lit en priorité la synthèse existante, même avec `auto_fetch=True`. Sans synthèse, la lecture individuelle ignore les fichiers manquants et, hors ligne, l’absence de toute série de clôtures provoque une `FileNotFoundError`. Pour examiner l’indice séparément, utilisez `load_panier_closes(group="volatility", auto_fetch=False)`. La lecture par groupe contourne la synthèse. Le filtre de lecture `end` inclut sa borne, à la différence de la demande de téléchargement.

### Choisir une séance commune

L’assemblage des clôtures conserve l’union des dates. `clotures.dropna(how="all")` élimine uniquement les dates sans aucun prix. `clotures.dropna()` exige au contraire un prix pour chaque colonne présente. Avant cette seconde opération, vérifiez que les colonnes sont bien celles annoncées. Écarter un actif sans le voir peut allonger artificiellement la période commune.

Dans [L1, tendance temporelle](../../ML-Training-Pipeline/QCPipeline-04-L1-TSMOM-Python.ipynb), on compare chaque actif à son propre passé. Dans [L2, double momentum](../../ML-Training-Pipeline/QCPipeline-05-L2-Dual-Momentum-Python.ipynb), on classe aussi les actifs les uns par rapport aux autres. Une clôture manquante peut alors modifier le rang de tous les autres titres. Pour expliquer une différence de résultat, conservez avec le calcul les symboles, les bornes et la règle d’alignement retenus.
