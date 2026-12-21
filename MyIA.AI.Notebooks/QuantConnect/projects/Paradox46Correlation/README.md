# Paradox46Correlation — que vaut une semaine à cheval sur deux mois ?

[↑ Projets QuantConnect](../README.md) · [Stratégie 46](../Paradox46VolScaledMomentum/README.md) · [Comparaison avec deux indices](../Paradox46Benchmarks/README.md)

Prenons quatre fonds aux cours fictifs. D’un vendredi au suivant, aucun prix ne bouge. Dans cet exemple, le programme calcule pourtant une perte de 2,91 %. Pour comprendre comment une telle semaine peut entrer dans une corrélation, il faut suivre le capital que le programme attribue au panier le premier jour du mois.

La question de départ concerne la diversification. Quand la stratégie 46 gagne ou perd de l’argent, dans quelle mesure les portefeuilles de fonds négociés en bourse (ETF) du cours évoluent-ils dans le même sens ? On peut déjà apprendre beaucoup en regardant quelles positions chacun détient et à quel moment elles changent.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [les portefeuilles](#objectif--comparer-des-rendements-hebdomadaires), reprenez [le calcul sur trois vendredis](#trois-vendredis-pour-vérifier-la-mesure), puis lisez [les coefficients](#résultats-rapportés-pour-20182024). Les anciennes mesures sont conservées en fin de page pour isoler les effets des corrections successives.

## Objectif — comparer des rendements hebdomadaires

La stratégie 46 passe des ordres dans le simulateur. En mode `unlevered`, elle choisit chaque jour au plus un fonds parmi SPY, QQQ, DIA, XLK, SMH et XLF. Les trois portefeuilles témoins sont tenus à part, en quantités théoriques. Leur valorisation ne déclenche aucun ordre.

| Panier | Répartition au début du mois | Portée de la comparaison |
|---|---|---|
| VT2 | SPY, QQQ, IEF et GLD à 25 % chacun | Approximation à parts égales de la [variante 2 de ciblage de volatilité](../Cloud-VolTargeting/README.md). L’égalité des contributions au risque reste à vérifier. |
| AW | SPY, IEF et GLD à 30 % chacun, XLP à 10 % | Allocation cible de [AllWeather](../AllWeather/README.md) v5.0. |
| TW | Mêmes fonds, mêmes poids que dans AW | Seule la composante AllWeather de [TrendWeather](../Framework_Composite_TrendWeather/README.md) est représentée. La sélection d’actions, qui reçoit 75 % du capital dans la stratégie complète, reste hors du calcul. |

Les deux dernières lignes produisent nécessairement le même rendement. Une corrélation identique pour AW et TW permet donc de vérifier le calcul. Elle ne dit rien sur la diversification qu’apporteraient les actions choisies par TrendWeather.

## Trois vendredis pour vérifier la mesure

Dans [`main.py`](main.py), `_reset_baskets` convertit chaque part du capital en quantité de titres au prix du rééquilibrage. Avec deux prix de 100 et 10 et une allocation moitié-moitié, on achète dix fois plus de titres du second fonds. Si lui seul double, le portefeuille gagne 50 %. Pondérer directement les deux prix donnerait à tort 9,09 %.

D’un rééquilibrage au suivant, les quantités restent fixes et les poids dérivent. Voici un exemple avec AW. Chaque fonds vaut initialement 100 et seul SPY monte, de 100 à 110. Les trois lignes reprennent le calcul de `_sample_week` avec des prix fictifs.

| Date | Événement | Valeur d’AW | Rendement enregistré |
|---|---|---:|---:|
| 19 janvier 2024 | Premier relevé, dont 3 000 parts de SPY | 1 000 000 | — |
| 26 janvier | Les 3 000 parts gagnent chacune 10 | 1 030 000 | +3,00 % |
| 2 février | Rééquilibrage intervenu le 1er, tous les cours inchangés depuis le 26 | 1 000 000 | −2,91 % |

Au début du mois, le programme recalcule les quantités sur un capital fixe d’un million. Il conserve en mémoire la valeur du vendredi précédent. Le quotient 1 000 000 / 1 030 000 explique la perte apparente. Un portefeuille qui réinvestit toute sa valeur à prix constants aurait conservé 1 030 000.

**Cette rupture de la série peut modifier la corrélation.** Pour en mesurer l’effet, il faudrait refaire le calcul en répartissant à chaque début de mois la valeur acquise par chaque panier, puis comparer les deux séries semaine par semaine. La [rotation en trois zones](../ThreeZone781Correlation/README.md) emploie encore une autre convention de pondération.

## Résultats rapportés pour 2018–2024

Sur les vendredis communs, le programme calcule la corrélation linéaire de Pearson entre les rendements de la stratégie et ceux de chaque panier. Il écarte les lignes incomplètes et laisse le coefficient indéfini pour moins de trois observations ou une série constante. Le résultat global porte sur toutes les semaines retenues. Chaque ligne annuelle utilise les dates de fin de semaine de cette seule année.

| Panier | Corrélation hebdo avec la stratégie 46 sans levier |
|---|---:|
| VT2 | **0,324** |
| AW | 0,256 |
| TW | 0,256 |

| Année | VT2 | AW/TW |
|---|---:|---:|
| 2018 | 0,652 | 0,628 |
| 2019 | 0,185 | −0,013 |
| 2020 | 0,266 | 0,201 |
| 2021 | 0,233 | 0,138 |
| 2022 | 0,220 | 0,209 |
| 2023 | 0,533 | 0,476 |
| 2024 | 0,389 | 0,327 |

En 2018, les deux coefficients distincts dépassent 0,62. En 2019, celui d’AW devient proche de zéro. Les chiffres de l’ensemble de la période masquent cette variation. Leur interprétation reste soumise à la convention de rééquilibrage illustrée plus haut.

Ces valeurs proviennent du journal de la simulation v3 du 15 octobre 2026, projet de calcul `37847852`, exécution `00505ff942dd9248f21b216d95328575`. Du 1er janvier 2018 au 31 décembre 2024, la rotation corrigée enregistre 731 ordres, aucun refus ni appel de marge, une seule ligne détenue à chaque clôture selon le relevé, un ratio de Sharpe de 0,455, une croissance annualisée de 11,678 % et une pire baisse de 19,700 %. Ces trois dernières mesures décrivent la stratégie 46.

## Fichiers et règles de rotation

[La configuration](config.json) désigne le projet Cloud `37331103` créé le 4 octobre 2026. Dans [le programme](main.py), le portefeuille démarre avec 100 000 et prend SPY pour référence. Le paramètre `fee_mult` multiplie les frais IBKR, avec 1 par défaut.

Trente minutes après l’ouverture, le programme moyenne les rendements sur 21, 63 et 126 séances et divise cette moyenne par la volatilité sur 20 séances. Il exige un cours supérieur à la moyenne mobile sur 50 séances et réduit le score si l’indice de force relative (RSI sur 14 séances) dépasse 70. Il retient le meilleur score positif, sinon il liquide les positions. Lors d’une rotation, il vend l’ancienne ligne puis vise 98 % du portefeuille sur la nouvelle. Il complète une position conservée si son poids tombe sous 97 %.

## Exécution et lecture du journal

Dans QuantConnect, conserver `universe_mode=unlevered`, `start_date=2018-01-01` et `end_date=2024-12-31`. Avec [LEAN configuré](../../GETTING-STARTED.md), lancer depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Paradox46Correlation"
```

Le premier jour de marché du mois, le programme recalcule les paniers 45 minutes après l’ouverture. Le vendredi, il relève les valeurs une minute avant la clôture. Inspecter `refused` et `margin_calls` puis la ligne `CORRELATIONS` du journal. Les champs `full` et `by_year` se retrouvent aussi dans `paradox46_correlations.json` si l’écriture dans l’Object Store a réussi.

<details>
<summary>Comparer les anciennes mesures sur la même période et retrouver leurs journaux</summary>

### Rotation antérieure, version 2

L’exécution `5bc6e8102a95a81881333994489580f2` en mode `unlevered` couvre 1 761 dates et 433 ordres. La conversion du capital en quantités, les fenêtres et le sens des rendements avaient été repris à la révision `1d3584d8`. La rotation tentait encore d’investir 100 % sur la nouvelle cible sans vendre l’ancienne. Le compte sur marge autorisait un levier de 2. On observe jusqu’à trois lignes, 178 refus d’achat et 36 ordres d’appel de marge. Le Sharpe rapporté vaut 0,124 et la pire baisse atteint 45,3 %.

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

</details>
