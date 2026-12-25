# EMA-Cross-Alpha — du signal d’une action au poids du portefeuille

[↑ Projets QuantConnect](../README.md) · [Modèle de signal](alpha_models.py) · [Construction du portefeuille](../SharedPCM/README.md) · [QuantBook](quantbook.ipynb)

AAPL et MSFT sont les seules actions en tendance haussière. Chaque ligne reçoit la moitié du portefeuille. Demain, la tendance d’AAPL reste intacte, mais MSFT perd la sienne. L’instruction sur AAPL est la même qu’hier. Pourquoi sa cible a-t-elle doublé ?

Un modèle se prononce sur chaque titre séparément. Le constructeur de portefeuille voit toutes les réponses à la fois. C’est à lui que revient la décision de partager le capital entre les titres encore retenus.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Suivez une prévision pendant une journée](#objectif--suivre-une-prévision-pendant-une-journée), puis [comparez la simulation du carnet à celle du programme](#fichiers--repérer-la-clôture-qui-déclenche-le-signal). Pour apprécier l’effet du filtre, [gardez la liste des actions constante](#résultats--quel-témoin-choisir).

## Objectif — suivre une prévision pendant une journée

[`EMACrossAlpha`](alpha_models.py) suit AAPL, MSFT, GOOGL, AMZN et NVDA, cinq actions technologiques américaines de grande capitalisation. À chaque mise à jour après initialisation, il compare deux moyennes mobiles exponentielles (EMA) journalières. Si l’EMA de période 20 dépasse celle de période 50, le modèle émet une prévision `UP` valable un jour. Tant que l’inégalité persiste, il renouvelle cette prévision. L’égalité ou le passage en dessous produit `FLAT`. Un indicateur encore indisponible ne donne lieu à aucune prévision.

Dans [`main.py`](main.py), le modèle `EMACross` dispose de tout le capital. Ses prévisions n’indiquent aucun poids. Le [constructeur partagé](../SharedPCM/pouches_pcm.py) (`MultiStrategyPouchesPCM`) répartit donc le budget également entre les titres en hausse. Depuis la PR #21140, `main.py` importe ce constructeur depuis `SharedPCM/pouches_pcm.py` au lieu de la copie locale `portfolio_construction.py` ; le module est la brique 1 de l’issue #19821. Le modèle d’exécution immédiate reçoit ensuite les cibles.

| Prévisions actives | Cible AAPL | Cible MSFT | Liquidités visées |
|---|---:|---:|---:|
| AAPL et MSFT en hausse, les autres à `FLAT` | 50 % | 50 % | 0 % |
| AAPL seule en hausse | 100 % | 0 % | 0 % |
| Tous les titres à `FLAT` | 0 % | 0 % | 100 % |

Comparer la première ligne à [EMA-Cross-Stocks](../EMA-Cross-Stocks/README.md). Sa règle directe demande 47,5 % par action et tolère cinq points d’écart. Elle attend aussi une cotation avant de traiter la séance. Ici, si le moteur appelle `update` sans nouvelle barre de cotation, les indicateurs déjà prêts peuvent encore produire les mêmes prévisions. Pour connaître les achats effectifs, rapprocher les heures des appels, les cibles et les ordres exécutés.

## Fichiers — repérer la clôture qui déclenche le signal

Le [carnet QuantBook](quantbook.ipynb) contient les cinq actions et SPY sur 2 766 dates du 2 janvier 2015 au 31 décembre 2025. Ouvrir la comparaison des périodes, puis celle du filtre supplémentaire. La première retient 10/40. La seconde repart de 20/50 et exige, pour chaque action, un cours au-dessus de sa moyenne simple sur 200 séances.

| Variante enregistrée | Sharpe du carnet | Croissance annualisée | Pire baisse |
|---|---:|---:|---:|
| 10/40 | 1,670 | 55,8 % | −22,5 % |
| 20/50 | 1,284 | 44,3 % | −35,2 % |
| 20/50 avec filtre à 200 séances | 1,674 | 54,7 % | −28,8 % |

La comparaison finale à SPY reprend le 10/40, avec 55,8 % de croissance annualisée contre 13,8 % pour SPY. Le carnet retranche 3 % à la croissance annualisée puis divise par la volatilité. Il débute après 200 observations et crédite les titres retenus de la variation qui vient de déterminer leur signal.

Pour tester ce décalage, garder deux cours à 100 pendant 201 séances, puis faire passer l’un à 110 et le laisser à ce niveau. `backtest_ema_cross` affiche un gain de 10 %. Avec `signals.shift(1)`, le gain tombe à zéro. Cette expérience indique pourquoi il faut dater les décisions avant de comparer les variantes au programme LEAN.

## Résultats — quel témoin choisir

Le 26 octobre 2026, trois simulations QC ont comparé le code du dépôt, un panier des mêmes titres rééquilibré à parts égales le premier jour de bourse du mois et SPY seul. Elles couvrent le 1ᵉʳ janvier 2015 au 31 décembre 2024 avec le même capital initial et les mêmes frais de courtage. Le code mesuré est celui du dépôt (`main.py`, `alpha_models.py`, `SharedPCM/pouches_pcm.py`), sans modification, et la règle de lecture a été fixée avant le lancement ([#22654](https://github.com/jsboige/CoursIA/issues/22654#issuecomment-6416680701)). QC déduit un taux sans risque pour son Sharpe.

| Métrique | Stratégie | Mêmes titres, détention passive | SPY |
|----------|-----------|---------------------------------|-----|
| Sharpe (QC) | 1,12 | 1,134 | 0,536 |
| CAGR | 35,7 % | 37,3 % | 13,0 % |
| Pire baisse | 37,4 % | 41,7 % | 33,7 % |
| Ordres | 3812 | 500 | 2 |

Le portefeuille filtré devance SPY, mais les cinq actions choisies rétrospectivement font déjà mieux sans filtre. **Sur cette période, le filtre ne dépasse pas le Sharpe du panier passif.** Le recul maximal est moindre, avec un nombre d’ordres multiplié par plus de sept. Cette réduction de la pire baisse n’est pas le critère de la règle de lecture. Une seule période ne permet pas de généraliser cette réduction du risque.

<details>
<summary>Retrouver les simulations et distinguer les versions déployées</summary>

| Simulation | Identifiant |
|---|---|
| Code du dépôt | `53725277efdb46e58d4d04f3083c2d78` |
| Panier passif | `16ff085263bd75e752f8f6e915da3da0` |
| SPY | `c0967e1598a659a37a50aaff8006b02a` |

Le 5 août 2026, le projet distant `28885488` hébergeait une autre version. C’est elle qui a produit le Sharpe de −0,01 en 314 ordres (`8119728de11270cec45b8db81ed30a0b`). La mesure d’octobre porte sur les fichiers du dépôt : le code du dépôt n’y était pas encore installé lors de la vérification du 26 octobre 2026 ([#22654](https://github.com/jsboige/CoursIA/issues/22654)). Le déploiement de ces fichiers et le rattachement de la bibliothèque au projet distant sont documentés au 25 novembre 2026 ([#28076](https://github.com/jsboige/CoursIA/issues/28076)).

</details>

## Exécution — relier les deux modules

Vérifier [la configuration](config.json) et l’accès à [SharedPCM](../SharedPCM/README.md). Dans un projet distant, utiliser `Add Library` pour attacher la bibliothèque, ou l’appel `POST /projects/update` avec le champ `libraries`. En local, préparer [LEAN et les données](../../GETTING-STARTED.md) et rendre `SharedPCM.pouches_pcm` importable avant de lancer la commande depuis la racine.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Alpha"
```

Depuis le dossier du projet, `lean backtest --project .` lance la même simulation.

Le programme initialise les indicateurs sur 60 séances et part de 100 000. Le modèle de courtage par défaut est IBKR sur marge. Le paramètre `brokerage=none` conserve le modèle par défaut de LEAN. Le programme utilise une poche unique avec `additive=False`.

<details>
<summary>Vérifier que le changement de bibliothèque conserve les ordres</summary>

Le contrôle du 26 octobre 2026 (#20188) compare le module partagé de la révision `54f9b9eec1` à l’ancienne copie `portfolio_construction.py` issue de `fb3d05db0a^`. La copie locale ne connaissait pas l’argument `additive`. Les deux programmes ont enregistré les ordres et les valeurs à minuit, initialisation comprise ; l’instrumentation commune ne passe aucun ordre et calcule en fin de backtest une empreinte SHA-256 par année des ordres (identifiant, date, titre, quantité, statut, prix) et des valeurs relevées.

| | A (module partagé) | B (ancienne copie) |
|---|---|---|
| Ordres | 3 812 | 3 812 |
| Valeurs relevées | 3 739 | 3 739 |
| Dernière valeur relevée | 2 145 082,06 | 2 145 082,06 |
| Sharpe (QC) | 1,12 | 1,12 |
| CAGR | 35,691 % | 35,691 % |
| Pire baisse | 37,4 % | 37,4 % |

Les empreintes annuelles concordent sur dix années d’ordres et onze années de relevés. Les 27 statistiques QC, rotation comprise, concordent également. Les traces `QC-traces/20188-nr/` sont conservées hors dépôt.

</details>

## Références

Le code suit le cadre QC « modèle alpha + modèle de construction de portefeuille ». Pour retrouver les règles de moyenne mobile étudiées dès 1992, voir *Simple Technical Trading Rules and the Stochastic Properties of Stock Returns* (Brock et al., 1992). Pour prolonger l’expérience avec deux modèles qui choisissent le même titre, ouvrir [MomentumRegime-AdaptiveWeights](../MomentumRegime-AdaptiveWeights/README.md).
