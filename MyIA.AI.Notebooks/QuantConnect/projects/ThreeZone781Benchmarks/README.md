# ThreeZone781Benchmarks — ce que changent 40 % d’obligations

[↑ Projets QuantConnect](../README.md) · [Rotation en trois zones](../ThreeZoneSPYDrawdownRotation/README.md) · [Corrélations hebdomadaires](../ThreeZone781Correlation/README.md)

Sur un portefeuille de 100 000 dollars, on place 60 000 dollars en actions américaines et 40 000 en obligations du Trésor. Les actions gagnent 10 % et les obligations restent stables. À la fin du mois, les actions valent 66 000 dollars. Pour revenir à 60 % des 106 000 dollars disponibles, il faut en ramener la valeur à 63 600 dollars. **Qui a décidé de vendre pour 2 400 dollars ?** Le calendrier et la proportion choisie au départ suffisent à l’expliquer.

La stratégie 781, elle, attend que SPY s’éloigne de son sommet pour modifier ses positions. Le projet fournit deux points de comparaison pour apprécier l’effet de cette décision.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par [les deux allocations](#objectif--choisir-le-témoin). Pour les reproduire, consultez [les paramètres](#exécution-des-deux-simulations). Pour comparer les pertes, lisez [les mesures corrigées](#résultats--le-prix-de-la-protection).

## Objectif — choisir le témoin

Ces témoins répondent au point 3 du [protocole #18905](https://github.com/jsboige/CoursIA/issues/18905). Le projet est le compagnon de [ThreeZoneSPYDrawdownRotation](../ThreeZoneSPYDrawdownRotation/), la stratégie évaluée.

Le paramètre de backtest `mode` sélectionne les deux allocations ci-dessous.

| Mode | Cible | Ce qu'on y apprend |
|---|---|---|
| `spy` | 100 % de SPY | Mesurer ce qu’aurait donné la détention du fonds qui sert de signal à la rotation. |
| `6040` | 60 % de SPY et 40 % d’IEF | Observer le rôle d’une part obligataire ramenée à sa cible chaque mois. |

Dans les deux cas, le programme redemande les mêmes proportions trente minutes après l’ouverture de la première séance mensuelle de SPY. Avec un fonds unique déjà entièrement investi, cette demande peut laisser le portefeuille intact. Avec deux fonds, leur évolution relative commande la taille de l’ajustement.

## Fichiers

[`main.py`](main.py) fixe les dates, le capital et les frais. La méthode `_rebalance` envoie les cibles ensemble. [`config.json`](config.json) conserve l’identifiant local 37319408. Les résultats des simulations sont rapportés ci-dessous. Le dossier ne contient pas les journaux d’ordres.

## Exécution des deux simulations

Dans un [espace LEAN configuré](../../GETTING-STARTED.md), lancez `lean backtest "ThreeZone781Benchmarks"` depuis le dossier des projets. Gardez `fee_mult=1` pour le modèle de frais IBKR de référence. Lancez une première simulation avec `mode=spy` puis une seconde avec `mode=6040`. Vérifiez la présence d’IEF dans cette dernière. Toute autre valeur du paramètre, y compris une faute de frappe, sélectionne SPY seul.

## Résultats — le prix de la protection

Sur la période codée du 1er janvier 2018 au 25 septembre 2026, voici les statistiques de la plateforme. Le CAGR est le rendement annuel composé. La pire baisse mesure le recul maximal depuis un sommet propre à chaque portefeuille.

| Simulation | Sharpe | CAGR | Pire baisse | Total |
|-----|--------|------|-------------|-------|
| bench-spy-2018-2026 (`43fa2e07`) | 0,499 | 13,91 % | 33,6 % | +212 % |
| bench-6040-2018-2026 (`d4a2b089`) | 0,383 | 8,86 % | 21,2 % | +110 % |

La part obligataire s’accompagne d’un recul maximal inférieur de **12,4 points** et d’un rendement annuel inférieur de 5,05 points. Pour apprécier la stratégie 781, on peut maintenant poser une question précise. En revenant vers des actions à dividendes quand SPY baisse, conserve-t-on la protection du 60/40 ?

## Approfondissements — Licence et Master

La [rotation corrigée](../ThreeZoneSPYDrawdownRotation/README.md) (`bf0655ac`, v4) affiche un Sharpe de 0,426 et un CAGR de 11,48 %, au-dessus des 0,383 et 8,86 % du 60/40. Son recul maximal atteint toutefois 27,7 %, soit 6,5 points de plus. La réponse dépend de la mesure choisie.

Un ancien relevé de la rotation donnait 0,404 de Sharpe, 9,22 % de CAGR et seulement 16,4 % de recul. L’historique de dividendes était inaccessible au filtre, qui éliminait alors toutes les actions individuelles. La part défensive restait liquide. Ces résultats décrivent une alternance entre SPY et liquidités et ne permettent pas d’évaluer la sélection d’actions à dividendes.

## Sources et prolongements

Le [protocole de comparaison #18905, point 3](https://github.com/jsboige/CoursIA/issues/18905) fixe la même fenêtre, 2018-01-01 → 2026-09-25, et le même modèle de frais Interactive Brokers que la stratégie évaluée, pour une comparaison ceteris paribus. Pour savoir si les baisses surviennent les mêmes semaines que dans d’autres allocations, passez aux [corrélations sur 2018–2024](../ThreeZone781Correlation/README.md).
