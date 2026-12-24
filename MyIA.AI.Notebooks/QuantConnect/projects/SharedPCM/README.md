# SharedPCM — quand deux stratégies demandent le même titre

[↑ Projets QuantConnect](../README.md) · [Du poids cible à l’exécution](../../Python/QC-Py-14-Portfolio-Construction-Execution-Python.ipynb) · [Code du constructeur](pouches_pcm.py)

Une stratégie dispose de 60 % du capital et partage ce budget également entre SPY et IEF. Une autre dispose des 40 % restants. Elle veut en consacrer 70 % à SPY et 30 % à QQQ. Les deux instructions sur SPY se complètent. Si le premier modèle change d’avis un instant plus tard, sa nouvelle instruction remplace la sienne seule.

Comment distinguer ces deux situations quand le moteur ne transmet qu’une demande par titre ? C’est le rôle de `MultiStrategyPouchesPCM`, le modèle de construction de portefeuille (*Portfolio Construction Model*, PCM) que plusieurs projets du cours utilisent en commun.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Refaites l’addition](#objectif--calculer-une-position-par-titre), puis [changez une seule instruction](#quand-un-modèle-se-retire). Pour lancer un projet, vérifiez [les paramètres et la bibliothèque](#exécution--relier-un-projet-à-la-bibliothèque). Le [tableau des projets](#fichiers-et-projets-utilisateurs) permet de retrouver la règle dans chaque programme.

## Objectif — calculer une position par titre

Un modèle de signal, ou *alpha*, émet une prévision (`Insight`). Elle porte le symbole du titre, le nom du modèle (`source_model`), une direction et parfois un poids. La part du capital confiée au modèle s’appelle ici une poche. Le dictionnaire `alpha_allocations` fixe ces budgets.

| Étape du calcul | SPY | IEF | QQQ |
|---|---:|---:|---:|
| Première poche, 60 % en deux parts égales | 30 % | 30 % | 0 % |
| Seconde poche, 40 % répartis à 70/30 | 28 % | 0 % | 12 % |
| Cibles après addition | **58 %** | **30 %** | **12 %** |

Le calcul se lit dans [`pouches_pcm.py`](pouches_pcm.py). Avec `additive=True`, `determine_target_percent` retrouve dans l’algorithme les prévisions encore actives. Il garde la plus récente pour chaque couple *symbole, modèle*. En cas d’égalité des dates, la dernière rencontrée l’emporte. `_weights_by_source` répartit le budget de chaque modèle. Les contributions de même symbole sont ensuite additionnées. LEAN reçoit ainsi une cible unique pour chaque titre qui figure dans les prévisions transmises au constructeur.

Avec `additive=False`, réglage par défaut de la classe, le calcul se limite aux prévisions transmises par LEAN. Si la seconde demande sur SPY est la seule des deux à lui parvenir, la première poche n’a plus qu’IEF à financer. Elle lui attribue ses 60 %. SPY reçoit 28 % et QQQ 12 %. **La somme reste égale à 100 % dans les deux cas.** Regarder seulement le montant investi ne suffit donc pas à détecter la différence.

### Quand un modèle se retire

Reprenez la première ligne du tableau. Si ce modèle envoie maintenant `FLAT` pour SPY, sa contribution à SPY tombe à zéro. En mode additif, le second modèle continue d’apporter 28 % sur ce titre. IEF, désormais seul titre actif sans poids imposé dans la première poche, passe à 60 %. Si tous les signaux d’une poche sont plats, elle ne contribue plus aux positions.

### Qui garantit le respect du budget ?

Le constructeur écarte les signaux plats avant de choisir la répartition. Une source sans budget positif reçoit des poids nuls. Pour les autres, deux règles s’appliquent.

- Si **chaque signal actif** de la poche porte un poids strictement positif, le code multiplie directement ce poids par le budget et par la direction. La somme des poids fournis appartient à la stratégie qui les émet.
- Si un poids manque ou vaut zéro, la poche entière est répartie à parts égales entre les signaux actifs, en tenant compte de leur direction.

Pour une poche de 60 %, deux demandes d’achat dont l’une indique 0,9 et l’autre aucun poids donnent chacune 30 %. Donner 0,9 aux deux produit deux cibles de 54 %, soit 108 % du capital. La méthode ne renormalise pas ces poids. Pour borner l’exposition brute par la somme des budgets, vérifier les poids à la source ou appliquer un plafond explicite.

### Pourquoi le choix du mode s’écrit toujours

Le mode `base` (`additive=False`) est le comportement historique : une prévision par symbole, et le dernier modèle à émettre gagne. Il reste disponible pour les comparaisons A/B. Le mode additif, appelé aussi *mode intent*, se demande. Depuis [#20188](https://github.com/jsboige/CoursIA/issues/20188), le défaut est `False`, et chaque projet utilisateur écrit pourtant son mode : aucun ne dépend du défaut, qui peut donc changer sans modifier un seul résultat. La garde `scripts/quantconnect/check_pcm_single_source.py` refuse les deux écarts possibles, un défaut `additive=True` dans ce module et un projet qui crée le constructeur sans écrire `additive`.

## Exécution — relier un projet à la bibliothèque

Sur QuantConnect Cloud, ajouter `Library/SharedPCM` au projet utilisateur avec **Add Library**. Le nom `SharedPCM` respecte la règle observée le 17 octobre 2026 qui autorise lettres, chiffres et barre oblique dans les noms de bibliothèque. Dans la méthode `initialize` du projet, une fois les modèles de signal installés, on peut par exemple demander l’addition suivante.

```python
from SharedPCM.pouches_pcm import MultiStrategyPouchesPCM

self.set_portfolio_construction(MultiStrategyPouchesPCM(
    alpha_allocations={"SectorMomentum": 0.60, "RegimeSwitching": 0.40},
    additive=True,
    algorithm=self,
))
```

Le délai de construction par défaut est de 31 jours. Les clés doivent reprendre exactement les noms émis par les modèles. Pour reconstruire les prévisions actives, `additive=True` exige `algorithm=self`. Son absence déclenche une `ValueError`. Pour étudier le comportement historique, écrire explicitement `additive=False`.

<details>
<summary>Vérifier l’attachement et diagnostiquer un échec au lancement</summary>

La [documentation des bibliothèques](https://www.quantconnect.com/docs/v2/cloud-platform/projects/shared-libraries) décrit le geste dans l’interface. Lors du [déploiement du 25 novembre 2026](https://github.com/jsboige/CoursIA/issues/28076), l’API `POST /projects/update` acceptait dans `libraries` les identifiants numériques des bibliothèques. Le nom seul était refusé. Un rattachement entre organisations a aussi été observé avec `access: true`.

Contrôler la présence de la bibliothèque dans `read_project` et celle de `pouches_pcm.py` avec `isLibrary: true` dans `/files/read`. La compilation peut réussir sans résoudre l’import. Une bibliothèque manquante peut donc se révéler seulement par une `ImportError` au lancement.

**Une compilation verte ne prouve rien.** Mesuré le 4 novembre 2026 sur un projet jetable (#20188) : sans la bibliothèque, la compilation passe, puis le lancement échoue dans `initialize()` sur `No module named 'SharedPCM'`. L’échec est explicite, et jamais remplacé en silence par une copie locale du module. Un backtest court qui franchit `initialize()` confirme l’attachement.

Deux messages de refus aident au diagnostic. « Given library ID is not valid » signale un nom envoyé à la place de l’identifiant numérique. « Only letters, numbers and '/' are supported in library names » signale un tiret bas dans le nom, d’où `SharedPCM` en un seul mot, pour le dossier comme pour l’import.

Si le projet utilisateur est ouvert dans l’éditeur web, fermer l’onglet de chaque fichier avant de l’envoyer par l’API : l’éditeur réécrit sinon sa propre copie par-dessus l’envoi ([mesure et geste complet](../../../../docs/qc/qc-pieges-mesures.md)).

</details>

## Fichiers et projets utilisateurs

Ces réglages se lisent dans les programmes. Les intervalles sont ceux demandés au constructeur. Un modèle de signal peut avoir son propre calendrier. Ces huit projets sont ceux du déploiement suivi dans [#28076](https://github.com/jsboige/CoursIA/issues/28076).

| Projet | Budget dans la configuration étudiée | Intervalle |
|---|---|---:|
| [Croisement de moyennes](../EMA-Cross-Alpha/main.py), `EMA-Cross-Alpha` | EMACross seul, 100 % | 1 jour |
| [Tendance sur actions](../TrendStocks-Alpha/README.md), `TrendStocks-Alpha` | TrendStocks seul, 100 % | 7 jours |
| [Croisement et tendance](../Framework_Composite_EMATrend/main.py), `Framework_Composite_EMATrend` | EMACross 70 %, TrendStocks 30 % | 7 jours |
| [Momentum et régimes](../Framework_Composite_MomentumRegime/README.md), `Framework_Composite_MomentumRegime` | SectorMomentum 60 %, RegimeSwitching 40 % | 31 jours |
| [Variante à 85/15](../MomentumRegime-AdaptiveWeights/README.md), `MomentumRegime-AdaptiveWeights` | SectorMomentum 85 %, RegimeSwitching 15 % (paramètres `sm_allocation` et `rs_allocation`) | 31 jours |
| [Rotation factorielle](../Framework_Composite_FamaFrenchAllWeather/README.md), `Framework_Composite_FamaFrenchAllWeather` | FamaFrench 20 %, AllWeather 80 % | 31 jours |
| [TrendWeather](../Framework_Composite_TrendWeather/README.md), `Framework_Composite_TrendWeather` | TrendStocks 75 %, AllWeather 25 % | 31 jours |
| [Portefeuille multi-actifs](../composite-c1-multiasset/main.py), `composite-c1-multiasset` | Un tiers pour chacun des modèles Momentum, MACD et RelStrength. La [sous-classe](../composite-c1-multiasset/portfolio_construction.py) `CappedPouchesPCM` plafonne chaque position à 40 %. | 7 jours |

### D’où vient ce module

C’est la première brique de la ligue de stratégies ([#19821](https://github.com/jsboige/CoursIA/issues/19821)). Avant l’extraction, chaque projet composite portait sa propre classe `MultiStrategyPCM` dans un fichier `portfolio_construction.py`. Quatre copies avaient divergé sur `main` : deux connaissaient le mode additif (`Framework_Composite_EMATrend` et `Framework_Composite_MomentumRegime`), deux l’ignoraient (`Framework_Composite_FamaFrenchAllWeather` et `Framework_Composite_TrendWeather`). Ces copies sont retirées, et une correction se fait maintenant à un seul endroit.

## Mesures et contrôles

Pour observer un modèle, régler `watch_source` et éventuellement `watch_tickers`. Les compteurs `calls`, `calls_with_watch` et `watch_up_seen` décrivent les appels non vides et les signaux reçus **avant** reconstruction. Un compteur nul peut donc coexister avec une position financée par la poche surveillée.

La [vérification de source unique](../../../../scripts/quantconnect/check_pcm_single_source.py) contrôle la valeur par défaut et le choix explicite de `additive` dans les programmes. Le [manifeste](../../../../scripts/quantconnect/pcm_single_source.json) répertorie deux copies Python conservées à dessein. Le [kit de cours](../../partner-course-quant-trading/kit-transitoire/03-Framework-Composite/main.py) doit fonctionner de façon autonome. Le [suivi à univers daté](../TrendWeatherPointInTime/README.md) conserve le fichier identifié par `6c325cd73df0` pour rejouer la version de référence `tw-pit`. Ce gel est délibéré : le suivi en ombre ([#18923](https://github.com/jsboige/CoursIA/issues/18923)) rejoue chaque mois le code tel qu’il a été figé. La copie de `TrendWeatherPointInTime` pourra donc rejoindre le module à la fin de cette campagne. Le carnet pédagogique [QC-Py-14](../../Python/QC-Py-14-Portfolio-Construction-Execution-Python.ipynb) permet d’étudier la construction dans une cellule.

Sur la fenêtre du 1er janvier 2018 au 25 septembre 2026, le [rejeu du 4 novembre](https://github.com/jsboige/CoursIA/pull/24631) de `tw-pit` (#24631) retrouve les mêmes valeurs de portefeuille avec la copie et le module partagé, au bit près. Le Sharpe net vaut 0,92, la croissance annualisée 19,9 % et la pire baisse 36,6 %. La copie pourra donc disparaître sans changer un résultat. Les deux poches de ce projet détiennent des titres distincts. Pour éprouver le cas où deux modèles demandent SPY, revenez à l’exemple d’ouverture.
