# RiskKernel — suivre une position du signal à la sortie

[↑ Projets QuantConnect](../README.md) · [Allocation sur six fonds](../HAR-RV-Kelly/README.md) · [Ciblage de volatilité](../Cloud-VolTargeting/README.md)

Une stratégie demande 80 % du capital sur un fonds et 40 % sur un autre. Le portefeuille ne doit engager que 90 %. Faut-il sacrifier une ligne, ou réduire les deux ? Le module [`risk_kernel.py`](risk_kernel.py) conserve le rapport entre les deux propositions. Il ramène les cibles à **60 % et 30 %**. La stratégie garde sa préférence pour le premier fonds.

C’est la première des trois décisions que ce noyau peut prendre. À l’entrée, il peut aussi protéger chaque ligne par un seuil de vente. À la clôture, il peut décider de sortir du portefeuille entier. Ces décisions interviennent à des instants différents. Pour en mesurer les effets, il faut pouvoir les activer séparément.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [choisir les protections](#objectif--isoler-les-protections). Pour intégrer le module, [suivez les appels de la stratégie](#utilisation-dans-une-stratégie). Pour contrôler une modification, [comparez les fichiers et les ordres](#fichiers-et-contrôles).

## Objectif — isoler les protections

Le paramètre `kernel` sélectionne une des quatre combinaisons de `MODES`. Les deux stratégies démarrent en mode `off`.

| Valeur | Cibles plafonnées | Stop par ligne | Coupe-circuit | Ce qu'on y apprend |
|---|---|---|---|---|
| `off` | Non | Non | Non | Retrouver les ordres de la stratégie seule. |
| `cap90` | Oui | Non | Non | Mesurer ce qu’apporte une exposition plus faible. |
| `kernel_nocb` | Oui | Oui | Non | Observer les sorties individuelles et le temps hors du marché. |
| `kernel` | Oui | Oui | Oui | Isoler le coût ou le bénéfice d’une interruption générale après une forte perte. |

**Le plafond porte sur les cibles.** Dans `cap`, le calcul additionne les poids avec leur signe. Avec des positions acheteuses, cette somme mesure l’exposition brute visée. Avec +80 % et −40 %, elle vaudrait 40 % pour une exposition brute de 120 %. La règle est conçue pour les allocations acheteuses de ces projets. Même dans ce cadre, les prix peuvent ensuite déplacer l’exposition au-delà de la cible.

**Le stop porte sur une ligne.** Avant de demander le changement de position, `enter` retranche du prix courant deux fois l’amplitude vraie moyenne sur quatorze séances, ou ATR(14). À un prix de 100 et pour un ATR de 2, le seuil vaut 96. L’indicateur doit être prêt, le niveau positif et des titres effectivement détenus. Le prix d’entrée exécuté peut différer du prix observé. Le stop au marché peut lui aussi être exécuté au-delà du seuil.

**Le coupe-circuit porte sur le portefeuille.** Si la valeur à la clôture passe de 1 000 à 970 et que le portefeuille détient encore des titres, la perte atteint le seuil de 3 %. Le noyau annule les stops et demande la liquidation à l’ouverture suivante. Il laisse passer une séance à plat, puis reprend les dernières cibles trente minutes après l’ouverture de la séance suivante. Une baisse nocturne reste possible entre la décision et la vente. Le seuil, `CB_THRESHOLD`, vaut −3 %. En données journalières la clôture n’est connue qu’après coup : c’est pourquoi la liquidation attend l’ouverture suivante.

L’extraction du module date de #24698. Avant, chaque projet portait sa propre copie du noyau dans `main.py`. Les deux copies faisaient la même chose sur tous les chemins que les backtests empruntent ; elles différaient sur des chemins sans effet, par exemple un stop qu’on annule alors qu’aucun n’est posé, ou la liquidation d’une ligne déjà à plat. Le module reprend la version de `HAR-RV-Kelly`, qui gère plusieurs lignes.

## Approfondissements — Licence et Master

### Utilisation dans une stratégie

La stratégie calcule ses signaux et fixe ses dates de rééquilibrage. Enregistrez d’abord ce calendrier. La construction de `RiskKernel` peut ajouter une tâche quotidienne au même horaire. Le jour où les deux coïncident, les nouvelles cibles doivent être connues avant une éventuelle reprise.

Dans `initialize`, après avoir ajouté les titres et programmé le rééquilibrage, le [projet sur six fonds](../HAR-RV-Kelly/main.py) construit le noyau selon ce principe.

```python
from risk_kernel import RiskKernel, check_mode

self.kernel = self.get_parameter("kernel", "off")
check_mode(self.kernel)
symboles = {t: self.symbols[t] for t in self.tickers}
self.risk = RiskKernel(self, self.kernel, symboles, self.symbols["SPY"])
```

Au rééquilibrage, conservez l’ordre du dictionnaire des symboles `{ticker: Symbol}`. Il détermine la séquence des ordres et peut changer les quantités exécutées.

```python
weights = self.risk.cap(weights)
if self.risk.rebalance(weights):
    return
# En modes off et cap90, la stratégie passe elle-même les ordres.
```

Un retour vrai signifie que le noyau prend la décision en charge. Pendant une coupure, il peut mémoriser les poids sans passer immédiatement d’ordre. Transmettez ensuite chaque clôture à `self.risk.on_close()` et les événements d’ordre à `self.risk.on_order_event(event)`. Un stop exécuté suspend la ligne jusqu’au rééquilibrage suivant.

Dans [la variante à un seul fonds](../Cloud-VolTargeting/main.py), seule la version 1 accepte le noyau. Le plafond agit directement sur `max_allocation`. Le rééquilibrage est mensuel. Avec un mode qui active le stop, `reentry=week` appelle `reopen_stopped()` en début de semaine pour retrouver la dernière cible sans attendre le mois suivant.

### Mesures — que faut-il comparer ?

`statistics()` fournit six valeurs textuelles pour `set_runtime_statistic`. `Noyau` identifie la variante. `Stops`, `Coupures` et `Ordres invalides` comptent les événements. `Exposition max` mesure la valeur absolue des lignes détenues rapportée à la valeur du portefeuille aux clôtures observées. `Seances a plat` s’écrit `nombre/total`. Séparez ces deux nombres avant tout calcul. Toutes les valeurs sont des chaînes, directement utilisables par `set_runtime_statistic` ; pour un tracé numérique, convertissez explicitement la valeur concernée.

Les résultats du noyau par stratégie (statistiques, coût, lecture) sont dans la section « Noyau de risque déterministe » du README de chaque projet : [HAR-RV-Kelly](../HAR-RV-Kelly/README.md#noyau-de-risque-déterministe-24698), [Cloud-VolTargeting](../Cloud-VolTargeting/README.md#noyau-de-risque-déterministe-24698).

La comparaison publiée le 16 novembre 2026 sur QuantConnect Cloud concerne le passage du code intégré à la bibliothèque partagée. L’extraction ne change aucun ordre. Les ordres et les statistiques sont rapportés identiques sur les six paires suivantes.

| Stratégie | Fenêtre | Variantes comparées avant et après extraction |
|---|---|---|
| [HAR-RV-Kelly](../HAR-RV-Kelly/README.md) · six fonds, le lundi | 2015–2024 | `off`, `cap90`, `kernel` |
| [Cloud-VolTargeting](../Cloud-VolTargeting/README.md) · SPY, en début de mois | 2018–2024 | `off`, `kernel`, `kernel` avec `reentry=week` |

Ce rapprochement contrôle la fidélité de l’extraction. Pour estimer l’effet des protections, comparez les modes d’une même stratégie à période constante. Le [portage sur dix fonds](../DeterministicRiskKernel-QC/README.md), `DeterministicRiskKernel-QC` (#25221), poursuit cette question avec un plafond par groupe et sa propre implémentation : il n’est pas concerné par ce module.

### Fichiers et contrôles

Le projet Cloud doit disposer du module au lancement. Chaque stratégie embarque une copie à côté de son `main.py`, ce qui évite de dépendre d’un rattachement manuel de bibliothèque. Le fichier de référence est [`RiskKernel/risk_kernel.py`](risk_kernel.py). On y trouve également `check_mode` et les constantes qui définissent les seuils : `MODES`, `EXPOSURE_CAP` (0,90), `STOP_ATR` (2,0), `ATR_PERIOD` (14), `CB_THRESHOLD` (−0,03) et `MIN_WEIGHT` (0,001) ; sous ce dernier poids, la ligne est soldée.

On aurait pu attacher ce dossier comme bibliothèque de projet QC, à l’exemple de `SharedPCM`. Ce n’est pas le choix fait ici. L’attachement est un geste manuel dans l’éditeur QC, à refaire pour chaque projet consommateur. Et un projet dont la bibliothèque manque compile quand même : l’erreur n’apparaît qu’au lancement du backtest, dans `Initialize()`. Passer à une bibliothèque reste possible plus tard, si le nombre de projets consommateurs le justifie.

Après une modification de la source, vérifiez les écarts locaux avant de reporter la même modification dans les copies [HAR-RV-Kelly](../HAR-RV-Kelly/risk_kernel.py) et [Cloud-VolTargeting](../Cloud-VolTargeting/risk_kernel.py). À la racine du dépôt, lancez le [contrôle des copies](../../../../scripts/quantconnect/check_risk_kernel_copies.py).

```bash
python scripts/quantconnect/check_risk_kernel_copies.py
```

La modification se reporte ensuite dans les deux copies, depuis la racine du dépôt :

```bash
cp MyIA.AI.Notebooks/QuantConnect/projects/RiskKernel/risk_kernel.py MyIA.AI.Notebooks/QuantConnect/projects/HAR-RV-Kelly/
cp MyIA.AI.Notebooks/QuantConnect/projects/RiskKernel/risk_kernel.py MyIA.AI.Notebooks/QuantConnect/projects/Cloud-VolTargeting/
```

Le contrôle normalise les fins de ligne. Il signale une divergence (`COPY_DRIFT`), un import sans fichier local (`COPY_MISSING`) ou une source absente (`CANONICAL_MISSING`). Ses [tests](../../../../scripts/quantconnect/tests/test_check_risk_kernel_copies.py) illustrent ces trois cas. Pour vérifier le comportement, comparez ensuite pour chaque stratégie les horaires, titres, quantités, types, étiquettes et prix d’exécution avant et après modification.

La garde cherche tous les fichiers `risk_kernel.py` sous `projects/` et les compare à la copie canonique. En CI, elle s’appelle `risk-kernel-copies-guard` : elle tourne dans la voie rapide, elle est bloquante, et elle part dès qu’un fichier Python sous `projects/` change.

### Références

Le modèle de référence est [Steward](https://arxiv.org/abs/2610.30557) (arXiv 2610.30557). Le code de ce dossier précise quelles règles sont appliquées ici.
