# Retour à la moyenne sur bitcoin — attendre le rebond, mais combien de temps ?

Après deux jours de forte baisse, le bitcoin paraît survendu. Acheter revient à parier sur un rebond rapide. Si le prix continue de baisser, le même indicateur peut rester bas pendant des jours. Cette expérience fixe donc une date de sortie dès l’entrée, au cas où le signal de reprise ne viendrait jamais.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

[Comptez les barres](#objectif--deux-façons-de-sortir) à partir d’un achat, puis [comparez la stratégie à la détention de bitcoin](#mesures--le-coût-du-temps-passé-en-liquidités). Pour reproduire la fenêtre annoncée, vérifiez la [date de fin](#exécution) avant de lancer LEAN.

## Objectif — deux façons de sortir

Candidat crypto de la ligue de stratégies (#19821), ce projet mesure l'idée « retour à la moyenne à court terme, qui devrait se décorréler d'une tendance ». La règle de mesure a été pré-inscrite sur #21129 avant le premier backtest : défauts `2/10/60` et garde de 10 du canon, aucun paramètre réglé sur les données, pas de filtre de tendance. Le verdict est **NO BEATS**.

Le programme observe chaque jour BTCUSDT, week-end compris, sur un compte au comptant en USDT. L’indice de force relative (RSI) est calculé sur deux périodes avec le lissage `WILDERS`. La stratégie peut acheter quand cet indice descend sous 10, même si la tendance longue est baissière. L’absence de filtre sur la moyenne mobile à 200 jours permet d’observer directement la réaction aux reculs récents.

Prenez un solde fictif de 1 000 USDT et un prix de 100. À 10 exactement, aucune entrée. À 9,9, si le compte ne détient aucun bitcoin, la cible de 95 % des liquidités donne un ordre de 9,5 unités avant frais. Appelez cette barre `k`.

| Observation après l’achat | Décision |
|---|---|
| Aucune barre BTCUSDT | Le compteur de clôtures reste inchangé |
| RSI de 60 à `k+9` | La position reste ouverte |
| RSI de 60 à `k+10` | Vente au titre de la durée maximale |
| RSI de 60,1 à `k+10` | Vente attribuée au rebond, testé en premier |

Le délai de dix barres **commence après la barre d’entrée**. Il borne le temps pendant lequel le programme attend. Il ne garantit aucun prix de sortie. Une fois la position soldée, un RSI toujours inférieur à 10 peut conduire à une nouvelle entrée dès la prochaine barre disponible.

## Mesures — le coût du temps passé en liquidités

La simulation rapportée le 16 octobre 2026 compte 312 ordres. La fenêtre demandée va du 1er janvier 2018 au 25 septembre 2026. La première barre disponible date du 2 mai 2018. Le relevé indique 3 070 observations et 3 069 rendements communs. Du 2 mai 2018 au 25 septembre 2026 inclus, on compte 3 069 jours civils. Il faudrait vérifier le dernier horodatage et la convention de datation des barres pour expliquer l’observation supplémentaire. La stratégie supporte les frais du courtier simulé, tandis que le témoin conserve le bitcoin sans frais.

| Essai | Sharpe | CAGR | Pire baisse |
|---|---|---|---|
| `base` | 0,106 | −2,4 % | −57,1 % |
| BTC détenu | 0,742 | +30,3 % | −76,6 % |

Le portefeuille subit une baisse maximale moins profonde, mais sa croissance annuelle composée est négative. Une stratégie qui passe du temps en liquidités évite aussi bien des hausses que des baisses. Pour évaluer la qualité des entrées, il faudrait mesurer ce que rapportent les périodes effectivement investies et les comparer à une exposition de durée comparable.

### Une différence de Sharpe à vérifier

Le [relevé de la simulation](https://github.com/jsboige/CoursIA/issues/21129#issuecomment-6221005151) publie le tableau suivant. L’écart global est négatif, tout comme celui des trois sous-périodes. La [règle fixée avant la simulation](https://github.com/jsboige/CoursIA/issues/21129) conduit au verdict **`NO BEATS`**. La grille de paramètres et l’essai à frais doublés n’ont pas été lancés.

| Différence de Sharpe | Écart | IC 95 % | p corrigée | 2018-2020 | 2021-2023 | 2024 → 2026-09 |
|---|---|---|---|---|---|---|
| `base` − BTC | −0,529 | [−1,059 à −0,003] | 0,976 | −1,028 | −0,359 | −0,504 |

La soustraction directe des deux Sharpe affichés donne **0,106 − 0,742 = −0,636**, alors que le relevé indique −0,529. Un arrondi au millième ne suffit pas à expliquer cet écart. Il faudrait reprendre les deux séries journalières alignées et le calcul statistique pour en déterminer l’origine. Le signe reste le même dans les deux lectures.

La décorrélation mécanique visée par #19821 ne suffit pas sans rendement : le candidat n'entre pas dans la matrice de la ligue comme stratégie suivie. La variante avec filtre de tendance n'a pas été mesurée ; elle exigerait une autre règle pré-inscrite.

Le protocole annualise sur 365 jours à taux sans risque nul. Il rééchantillonne des blocs circulaires de 21 jours avec 10 000 tirages et la graine 18921. La correction de Holm ne change rien pour une seule comparaison. Les statistiques propres au moteur QC, Sharpe de 0,016 et PSR de 0,18 %, relèvent d’un autre calcul.

## Fichiers et compteurs

Dans [main.py](main.py), `on_data` enregistre avant décision la valeur du compte et la clôture de la paire dans les séries `e0` à `e4` et `b0` à `b4` du graphique `shadow`. En fin de simulation, comparez le nombre d’entrées, les sorties par RSI, les sorties par durée et le nombre de jours investis. Une position encore ouverte à la fin de la fenêtre n’entre pas dans la moyenne des durées terminées.

## Exécution

Après la [configuration de LEAN](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la simulation du programme. Il ouvre un compte de 10 000 USDT sur le flux `Market.BINANCE`.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Crypto-ShortTermReversion"
```

Le code utilise `start=2018-01-01` et **`end=2024-12-31` par défaut**. Pour viser la mesure publiée, précisez `end=2026-09-25`. Les paramètres de référence sont `rsi_period=2`, `entry=10`, `exit=60`, `time_stop=10`, `size=0.95` et `fee_mult=1`. Donner zéro à `time_stop` désactive la garde de durée. Comparer les temps d’exposition dans ce cas fournit une expérience distincte.

## Références

Le projet Cloud `37939451` identifie la simulation `47c2387175a5cebbcd1a2280ce66c9ba`, révision `a008bb4dcd` de [main.py](main.py), empreinte SHA-256 commençant par `7d22b22c5f0eb66f`. La correction de l’énumération du lissage de `WILDER` à `WILDERS` dans `main.py` après `6a8ad18111` laisse la règle inchangée. Les traces restent hors dépôt dans `QC-traces/21129-crypto-shortterm-reversion/`.

See #21129 · Part of #19821

Le [registre des comparaisons hebdomadaires](../../ML-Training-Pipeline/shadow/league_members.json) référence la série sous `crypto-short-reversion`. Sa présence permet d’étudier les corrélations avec [une stratégie de tendance](../EMA-Cross-Crypto/README.md) sans préjuger de leur force. [Retour aux projets](../README.md).
