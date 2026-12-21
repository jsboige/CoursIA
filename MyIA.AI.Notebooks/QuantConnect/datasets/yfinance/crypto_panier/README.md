# Panier crypto — combien de jours séparent deux clôtures ?

[↑ QuantConnect](../../../README.md) · [Panier multi-actifs](../../panier/README.md) · [Version anglaise](README.en.md)

Ouvrez [le fichier AVAX](AVAX-USD_2018-01-01_2026-05-01.csv) et lisez ses trois premières dates. Le 13 juillet 2020 est suivi du 14 juillet, puis du 22 septembre. Un calcul de variation entre lignes consécutives mettrait ainsi sur le même plan un mouvement d’une journée et un mouvement de soixante-dix jours.

Cette petite rupture de calendrier change la lecture de toute l’expérience. Si vous classez les actifs par rendement quotidien, à quelle date pouvez-vous les comparer pour la première fois ? La réponse dépend de la présence des cours du jour **et de ceux de la veille**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les [fichiers du panier](#les-fichiers-du-panier) se consultent sans installation. Pour tester votre réponse, [alignez les calendriers](#aligner-les-calendriers) avec Python et `pandas`. La [nouvelle collecte](#conserver-une-nouvelle-collecte-à-part) est facultative. Toutes les mesures ci-dessous se refont hors ligne.

## Les fichiers du panier

Les cours journaliers ont été recueillis le 6 mai 2026 avec `yfinance`. Le suffixe commun `2018-01-01_2026-05-01` décrit la demande, borne de fin exclue. Les deux colonnes de dates du tableau donnent les observations réellement présentes. Les nombres de lignes excluent l’en-tête.

| Fichiers | Première date | Dernière date | Lignes | Ce qu'on y apprend |
|---|---|---|---|---|
| [BTC-USD](BTC-USD_2018-01-01_2026-05-01.csv), [ETH-USD](ETH-USD_2018-01-01_2026-05-01.csv), [LTC-USD](LTC-USD_2018-01-01_2026-05-01.csv), [XRP-USD](XRP-USD_2018-01-01_2026-05-01.csv), [ADA-USD](ADA-USD_2018-01-01_2026-05-01.csv), [LINK-USD](LINK-USD_2018-01-01_2026-05-01.csv) | 2018-01-01 | 2026-04-30 | 3 042 par actif | Suivre le même calendrier complet sur des actifs différents. |
| [SOL-USD](SOL-USD_2018-01-01_2026-05-01.csv) | 2020-04-10 | 2026-04-30 | 2 212 | Observer l’entrée d’une série en cours de période. |
| [MATIC-USD](MATIC-USD_2018-01-01_2026-05-01.csv) | 2019-04-28 | 2025-03-24 | 2 158 | Traiter une fin de série avant la fin de la demande. |
| [AVAX-USD](AVAX-USD_2018-01-01_2026-05-01.csv) | 2020-07-13 | 2026-04-30 | 2 049 | Chercher une interruption à l’intérieur de la série. |
| [DOT-USD](DOT-USD_2018-01-01_2026-05-01.csv) | 2020-08-20 | 2026-04-30 | 2 080 | Distinguer le dernier démarrage de la première date commune. |

Chaque ligne contient `Date,Open,High,Low,Close,Volume`. La date suit le format `AAAA-MM-JJ`. Les prix en dollars décrivent l’ouverture, le plus haut, le plus bas et la clôture. Le volume fournit une autre mesure de l’activité. Les dix fichiers sont ordonnés et les dates sont uniques dans chacun.

La fin de `MATIC-USD` invite à examiner un changement de symbole. Avant d’envisager une continuité avec POL, il faudrait documenter les conditions de conversion et l’origine des deux séries. L’arrêt du fichier, à lui seul, ne justifie ni une perte totale ni un raccord automatique.

## Approfondissements — Licence et Master

### Aligner les calendriers

Exécutez ce bloc depuis le dossier des CSV. Il rend visibles les jours absents avant toute suppression de lignes et empêche qu’une variation traverse une lacune.

```python
from pathlib import Path
import pandas as pd

cours = {}
for fichier in sorted(Path(".").glob("*-USD_2018-01-01_2026-05-01.csv")):
    serie = pd.read_csv(fichier, index_col="Date", parse_dates=["Date"])["Close"]
    assert serie.index.is_unique and serie.index.is_monotonic_increasing
    complet = pd.date_range(serie.index[0], serie.index[-1], freq="D")
    lacunes = complet.difference(serie.index)
    if len(lacunes):
        print(fichier.stem, len(lacunes), lacunes[0], lacunes[-1])
    cours[fichier.name.split("_")[0]] = serie

assert len(cours) == 10
prix = pd.DataFrame(cours).sort_index().asfreq("D")
communs = prix.dropna()
rendements = prix.pct_change(fill_method=None).dropna()
for table in (communs, rendements):
    print(len(table), table.index.min().date(), table.index.max().date())
```

Il manque 69 dates dans AVAX, du 15 juillet au 21 septembre 2020 inclus. DOT est déjà présent le 20 août. Il faut pourtant attendre le **22 septembre 2020** pour disposer de dix clôtures le même jour. Jusqu’au 24 mars 2025 inclus, on obtient 1 645 journées communes. Le premier rendement quotidien commun est calculable le lendemain, le 23 septembre. Il reste 1 644 observations pour comparer les rendements.

Refaites le calcul en conservant uniquement les six historiques complets. Vous gagnez des dates, mais vous sélectionnez les actifs en sachant déjà lesquels resteront observables jusqu’à la fin. Pour tester la généralisation à une nouvelle série, fixez plutôt la date d’apprentissage, la durée d’historique requise et la règle d’entrée avant de regarder la période suivante.

Dans le [panier multi-actifs](../../panier/README.md), seuls BTC, ETH, LTC et XRP figurent dans le groupe crypto. Son [chargeur](../../../ML-Training-Pipeline/scripts/panier_loader.py) consulte par défaut un autre répertoire. Ces dix CSV constituent un jeu de données autonome pour étudier la diversité des parcours et les limites d’une sélection rétrospective.

### Conserver une nouvelle collecte à part

Pour confronter les observations du dépôt à une nouvelle réponse du fournisseur, installez aussi `yfinance`. Depuis ce même répertoire, le bloc suivant crée un dossier voisin et s’arrête si celui-ci existe déjà. Il demande les prix ajustés et conserve le nom des fichiers pour faciliter la comparaison.

```python
from pathlib import Path
import pandas as pd
import yfinance as yf

destination = Path("../crypto_panier_comparaison")
destination.mkdir()
for source in sorted(Path(".").glob("*-USD_2018-01-01_2026-05-01.csv")):
    symbole = source.name.split("_")[0]
    donnees = yf.download(symbole, start="2018-01-01", end="2026-05-01",
                          auto_adjust=True, progress=False)
    if donnees.empty:
        print("Aucune donnée reçue pour", symbole)
        continue
    if isinstance(donnees.columns, pd.MultiIndex):
        donnees.columns = donnees.columns.get_level_values(0)
    donnees.index.name = "Date"
    donnees[["Open", "High", "Low", "Close", "Volume"]].to_csv(destination / source.name)
```

Notez la date de collecte et la version de la bibliothèque. Comparez les dates, puis les valeurs aux mêmes dates. Deux fichiers de longueur identique peuvent encore différer par une correction de cours.
