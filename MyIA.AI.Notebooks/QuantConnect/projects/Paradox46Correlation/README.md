# Paradox46Correlation — que vaut une semaine à cheval sur deux mois ?

[↑ Projets QuantConnect](../README.md) · [Stratégie 46](../Paradox46VolScaledMomentum/README.md) · [Comparaison avec deux indices](../Paradox46Benchmarks/README.md)

Prenons quatre fonds aux cours fictifs. D’un vendredi au suivant, aucun prix ne bouge. Jusqu’à la version 3, ce programme calculait pourtant une perte de 2,91 % si un nouveau mois commençait entre les deux. L’erreur touchait 82 semaines sur 349. Elle faisait lire une corrélation de 0,32 là où il fallait lire 0,55.

La question de départ concerne la diversification ([protocole #18906, point 4](https://github.com/jsboige/CoursIA/issues/18906)). Quand la stratégie 46 gagne ou perd de l’argent, dans quelle mesure les portefeuilles de fonds négociés en bourse (ETF) du cours évoluent-ils dans le même sens ? On peut déjà apprendre beaucoup en regardant quelles positions chacun détient et à quel moment elles changent.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [les portefeuilles](#objectif--comparer-des-rendements-hebdomadaires), reprenez [le calcul sur trois vendredis](#trois-vendredis-pour-vérifier-la-mesure), puis lisez [les coefficients](#résultats-pour-20182024). Les anciennes mesures sont conservées en fin de page pour isoler les effets des corrections successives.

## Objectif — comparer des rendements hebdomadaires

La stratégie 46 passe des ordres dans le simulateur. En mode `unlevered`, elle choisit chaque jour au plus un fonds parmi SPY, QQQ, DIA, XLK, SMH et XLF : c’est la même réimplémentation déclarée que dans `Paradox46VolScaledMomentum`. Les trois portefeuilles témoins sont tenus à part, en quantités théoriques. Leur valorisation ne déclenche aucun ordre.

| Panier | Répartition au début du mois | Portée de la comparaison |
|---|---|---|
| VT2 | SPY, QQQ, IEF et GLD à 25 % chacun | Approximation à parts égales de la [variante 2 de ciblage de volatilité](../Cloud-VolTargeting/README.md). L’égalité des contributions au risque reste à vérifier. |
| AW | SPY, IEF et GLD à 30 % chacun, XLP à 10 % | Allocation cible de [AllWeather](../AllWeather/README.md) v5.0. |
| TW | Mêmes fonds, mêmes poids que dans AW | Seule la composante AllWeather de [TrendWeather](../Framework_Composite_TrendWeather/README.md) est représentée. La sélection d’actions, qui reçoit 75 % du capital dans la stratégie complète, reste hors du calcul. |

Les deux dernières lignes produisent nécessairement le même rendement. Une corrélation identique pour AW et TW permet donc de vérifier le calcul. Elle ne dit rien sur la diversification qu’apporteraient les actions choisies par TrendWeather.

La fenêtre par défaut, du 1er janvier 2018 au 31 décembre 2024, est la fenêtre commune aux trois allocations du dépôt : VT2 y est décrite sur 2018–2025, AW sur 2015–2024 et TW sur 2015–2025.

## Trois vendredis pour vérifier la mesure

Dans [`main.py`](main.py), `_reset_baskets` convertit chaque part du capital en quantité de titres au prix du rééquilibrage. Avec deux prix de 100 et 10 et une allocation moitié-moitié, on achète dix fois plus de titres du second fonds. Si lui seul double, le portefeuille gagne 50 %. Pondérer directement les deux prix donnerait à tort 9,09 %.

D’un rééquilibrage au suivant, les quantités restent fixes et les poids dérivent. Voici un exemple avec AW. Chaque fonds vaut initialement 100 et seul SPY monte, de 100 à 110. Les trois lignes reprennent le calcul de `_sample_week` avec des prix fictifs.

| Date | Événement | Valeur d’AW | Rendement, versions 2 et 3 | Rendement, version 4 |
|---|---|---:|---:|---:|
| 19 janvier 2024 | Premier relevé, dont 3 000 parts de SPY | 1 000 000 | — | — |
| 26 janvier | Les 3 000 parts gagnent chacune 10 | 1 030 000 | +3,00 % | +3,00 % |
| 2 février | Rééquilibrage intervenu le 1er, tous les cours inchangés depuis le 26 | 1 030 000 | −2,91 % | 0,00 % |

Les versions 2 et 3 recalculaient les quantités sur un capital fixe d’un million au début de chaque mois, tout en gardant en mémoire la valeur du vendredi précédent. Le quotient 1 000 000 / 1 030 000 explique la perte apparente. La version 4 répartit la valeur que le panier a acquise : le rééquilibrage change les quantités sans changer la valeur ([#34552](https://github.com/jsboige/CoursIA/issues/34552)). [Le test du projet](tests/test_monthly_reset.py) rejoue cet exemple. Il échoue sur l’ancien code avec exactement −2,91 %.

**Pourquoi cette erreur abaisse la corrélation.** Le quotient fautif efface d’un coup ce que le panier a gagné ou perdu depuis le rééquilibrage précédent. Il agit de deux façons sur VT2 :

- il ajoute des variations que le panier n’a pas connues : la volatilité hebdomadaire passe de 1,72 % à 2,19 % ;
- il retire aussi les mouvements des derniers jours du mois, que la stratégie a vécus en même temps : la covariance entre les deux séries perd un quart de sa valeur.

La corrélation est la covariance divisée par le produit des deux volatilités. Numérateur plus petit, dénominateur plus grand : 0,548 devient 0,324. Sur les seules semaines à cheval sur deux mois, la corrélation juste vaut 0,56, et l’ancien calcul donnait −0,04. Un résultat séduisant, « ces deux portefeuilles bougent peu ensemble », venait en partie de l’instrument.

La [rotation en trois zones](../ThreeZone781Correlation/README.md) emploie une autre convention de pondération et ne porte pas ce défaut.

## Résultats pour 2018–2024

Les mesures antérieures restent publiées, séparées, comme mesures historiques ; les conclusions ne portent que sur la v4.

Sur les vendredis communs, le programme calcule la corrélation linéaire de Pearson entre les rendements de la stratégie et ceux de chaque panier. Il écarte les lignes incomplètes et laisse le coefficient indéfini pour moins de trois observations ou une série constante. Le résultat global porte sur toutes les semaines retenues, soit 349, du 9 février 2018 au 27 décembre 2024. Janvier 2018 manque : au premier rééquilibrage, aucun cours n’est encore disponible.

| Panier | Corrélation hebdomadaire avec la stratégie 46 sans levier | Intervalle à 95 % | Version 3, pour mémoire |
|---|---:|---:|---:|
| VT2 | **0,548** | 0,45 à 0,66 | 0,324 |
| AW | 0,442 | 0,34 à 0,56 | 0,256 |
| TW | 0,442 | 0,34 à 0,56 | 0,256 |

Les intervalles viennent d’un rééchantillonnage par blocs de huit semaines, répété 5 000 fois sur la série enregistrée.

| Année | VT2 | AW/TW | VT2, version 3 | AW/TW, version 3 |
|---|---:|---:|---:|---:|
| 2018 | 0,755 | 0,717 | 0,652 | 0,628 |
| 2019 | 0,506 | 0,231 | 0,185 | −0,013 |
| 2020 | 0,523 | 0,422 | 0,266 | 0,201 |
| 2021 | 0,497 | 0,413 | 0,233 | 0,138 |
| 2022 | 0,489 | 0,459 | 0,220 | 0,209 |
| 2023 | 0,632 | 0,474 | 0,533 | 0,476 |
| 2024 | 0,655 | 0,512 | 0,389 | 0,327 |

**La diversification existe, mais elle est plus modeste qu’annoncé.** Les coefficients de VT2 tiennent entre 0,49 et 0,76 selon l’année. Celui d’AW ne s’approche de zéro en aucune année ; l’année 2019, proche de zéro dans la version 3, remonte à 0,231. À titre de comparaison, la rotation en trois zones de la stratégie 781 affiche des corrélations hebdomadaires de 0,74 à 0,80 avec ces paniers (projet [`ThreeZone781Correlation/`](../ThreeZone781Correlation/README.md)). L’écart entre les deux stratégies subsiste : il passe d’environ 0,48 à 0,25 pour VT2 et à 0,30 pour AW. Le verdict sur la stratégie elle-même se lit dans [`Paradox46VolScaledMomentum/`](../Paradox46VolScaledMomentum/README.md).

### Ce qui permet de croire ces chiffres

Deux simulations ont tourné le 24 décembre 2026 dans le projet `41599083`, avec le code de la version 3 puis avec le code corrigé.

| Contrôle | Résultat |
|---|---|
| L’ancien code redonne les coefficients de la version 3 | 0,3241 et 0,2559 (exécution `b053bfc8888c7430912cfea9a99a73f6`) |
| La stratégie ne change pas (exécution corrigée `e6fd317cadb40ea5a7d5717254ea2782`) | 731 ordres, aucun refus ni appel de marge, Sharpe 0,455, croissance annualisée 11,673 %, pire baisse 19,700 % dans les deux cas ; rendements hebdomadaires identiques |
| Seules les semaines à cheval changent | 82 semaines modifiées, toutes à cheval sur deux mois ; écart nul sur les 267 autres |
| Les paniers recalculés hors de QuantConnect, sur des clôtures ajustées publiques | corrélation supérieure à 0,9999 avec la série corrigée, écart maximal de 0,06 point |

Le dernier contrôle apprend autre chose. L’accord n’est obtenu qu’avec les clôtures du **jeudi**. Une minute avant la clôture du vendredi, un programme en données journalières ne connaît encore que le cours de la veille. Les deux séries sont lues au même instant, la corrélation n’en souffre pas, mais les semaines mesurées vont de jeudi à jeudi.

Quatre prédictions ont été écrites sur [#34552](https://github.com/jsboige/CoursIA/issues/34552) avant les simulations. Trois sont vérifiées. Celle qui plaçait les coefficients corrigés entre 0,35 et 0,50 est fausse pour VT2.

## Fichiers et règles de rotation

[La configuration](config.json) désigne le projet Cloud `37331103` créé le 4 octobre 2026. Dans [le programme](main.py), le portefeuille démarre avec 100 000 et prend SPY pour référence. Le paramètre `fee_mult` multiplie les frais IBKR, avec 1 par défaut.

Trente minutes après l’ouverture, le programme moyenne les rendements sur 21, 63 et 126 séances et divise cette moyenne par la volatilité sur 20 séances. Il exige un cours supérieur à la moyenne mobile sur 50 séances et réduit le score si l’indice de force relative (RSI sur 14 séances) dépasse 70. Il retient le meilleur score positif, sinon il liquide les positions. Lors d’une rotation, il vend l’ancienne ligne puis vise 98 % du portefeuille sur la nouvelle. Il complète une position conservée si son poids tombe sous 97 %.

## Exécution et lecture du journal

Dans QuantConnect, conserver `universe_mode=unlevered`, `start_date=2018-01-01` et `end_date=2024-12-31`. Avec [LEAN configuré](../../GETTING-STARTED.md), lancer depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Paradox46Correlation"
```

Le premier jour de marché du mois, le programme recalcule les paniers 45 minutes après l’ouverture. Le vendredi, il relève les valeurs une minute avant la clôture. Inspecter `refused` et `margin_calls` puis la ligne `CORRELATIONS` du journal. Les champs `full` et `by_year` se retrouvent aussi dans `paradox46_correlations.json` si l’écriture dans l’Object Store a réussi. Les coefficients globaux s’affichent parmi les statistiques de la simulation (`corr_VT2`, `corr_AW`, `corr_TW`). Le graphique `Rendements hebdomadaires` conserve la série complète : un contrôle se fait sans relancer la simulation.

<details>
<summary>Comparer les anciennes mesures sur la même période et retrouver leurs journaux</summary>

### Paniers rebasés sur un million, version 3

L’exécution `00505ff942dd9248f21b216d95328575` du 15 octobre 2026, projet de calcul `37847852`, enregistre 731 ordres, aucun refus ni appel de marge, une seule ligne détenue à chaque clôture selon le relevé, un ratio de Sharpe de 0,455, une croissance annualisée de 11,678 % et une pire baisse de 19,700 %. Sa jambe stratégie est la bonne ; ses paniers portent l’erreur du début de mois. Les coefficients figurent dans les tableaux de comparaison plus haut.

Sur la période pleine, ils tenaient entre 0,256 et 0,324, contre 0,229 à 0,305 dans la v2 et 0,339 à 0,381 dans la v1. On en avait conclu que la décorrélation était peu sensible au correctif de rotation. La comparaison reste valable entre la v2 et la v3, qui portent la même erreur de panier. Le niveau, lui, était trop bas. La jambe stratégie avait changé davantage : Sharpe 0,455 contre 0,124, pire baisse 19,700 % contre 45,3 %.

### Rotation antérieure, version 2

L’exécution `5bc6e8102a95a81881333994489580f2` en mode `unlevered` couvre 1 761 dates et 433 ordres. La conversion du capital en quantités, les fenêtres et le sens des rendements avaient été repris à la révision `1d3584d8` (revue adjointe [#19082](https://github.com/jsboige/CoursIA/issues/19082)). La rotation tentait encore d’investir 100 % sur la nouvelle cible par `set_holdings(cible, 1.0)` sans vendre l’ancienne. Le compte sur marge autorisait un levier de 2. On observe jusqu’à trois lignes, 178 refus d’achat et 36 ordres d’appel de marge. Le Sharpe rapporté vaut 0,124 et la pire baisse atteint 45,3 %. Ce défaut de rotation est corrigé dans la v3 par [#20388](https://github.com/jsboige/CoursIA/issues/20388), avec la même rotation que dans `Paradox46VolScaledMomentum`.

La correction renforce la décorrélation : sur la période pleine, les coefficients passent de 0,34–0,38 dans la v1 à 0,23–0,31, et ceux de 2019 basculent sous zéro. Sur le compte sur marge par défaut, la jambe dont on mesurait la corrélation n’était pas la stratégie 46. Mais la jambe stratégie elle-même s’affaiblit fortement, à 0,124 de Sharpe contre 0,463 dans la v1 : le potentiel de diversification existait toujours, porté par un moteur au rendement corrigé plus faible.

| Panier | Corrélation hebdo avec la stratégie 46 sans levier |
|---|---:|
| VT2 | **0,305** |
| AW | 0,229 |
| TW | 0,229 |

| Année | VT2 | AW/TW |
|---|---:|---:|
| 2018 | 0,615 | 0,536 |
| 2019 | **−0,010** | −0,198 |
| 2020 | 0,227 | 0,135 |
| 2021 | 0,209 | 0,173 |
| 2022 | 0,307 | 0,293 |
| 2023 | 0,324 | 0,246 |
| 2024 | 0,530 | 0,452 |

### Valorisation antérieure, version 1

L’exécution `3632c4a5f4ea219e3714cd27d32012d6` du 4 octobre 2026 couvre 1 761 dates et 305 ordres en mode `unlevered`. Elle pondérait les prix directement et mesurait la variation depuis le début du mois. Son Sharpe de 0,463 et sa pire baisse de 28,3 % accompagnent les coefficients suivants, conservés dans le journal et l’Object Store.

| Panier | Corrélation hebdo avec la stratégie 46 sans levier |
|---|---:|
| VT2 | **0,381** |
| AW | 0,339 |
| TW | 0,339 |

| Année | VT2 | AW/TW |
|---|---:|---:|
| 2018 | 0,535 | 0,513 |
| 2019 | 0,288 | 0,169 |
| 2020 | 0,336 | 0,298 |
| 2021 | 0,395 | 0,352 |
| 2022 | 0,251 | 0,260 |
| 2023 | 0,459 | 0,394 |
| 2024 | 0,494 | 0,438 |

Sur la période pleine, le noyau sans levier de la stratégie 46 est peu corrélé aux allocations du dépôt : 0,34–0,38, jamais au-dessus de 0,54 par année. La rotation sectorielle quotidienne avec passage en liquidités décorrèle naturellement des paniers statiques mêlant actions, obligations et or. Le potentiel de diversification apparaît donc ; c’est le risque, avec une pire baisse de 28,3 %, qui manque pour trancher en sa faveur.

</details>
