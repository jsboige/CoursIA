# TrendFilteredMeanReversion — pourquoi 59 gains sur 84 ne suffisent-ils pas ?

[↑ Projets QuantConnect](../README.md) · [Programme LEAN](main.py) · [Carnet de recherche](research.ipynb) · [Pistes d’exploration](OPTIMIZATION_BACKLOG.md)

Une opération gagnante rapporte en moyenne 1,16 %. Une opération perdante coûte 1,52 %. Sur les 84 positions closes, 59 ont gagné. En pondérant les deux moyennes par ces fréquences, on trouve environ **+0,36 % par opération**. Alors pourquoi la croissance annuelle reste-t-elle sous les 3 % quand SPY approche les 13 % ?

Le calcul a laissé de côté presque tout le calendrier. Pendant près de neuf jours sur dix, la stratégie attend en liquidités. Pour juger de la qualité du signal, il faut étudier à la fois les jours choisis et ceux qui séparent deux achats.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). [Suivez une position jusqu’au cinquième jour](#objectif--acheter-un-repli-dans-une-hausse), puis [comparez les deux portefeuilles](#résultats--compter-aussi-les-jours-sans-position). Dans le carnet, [remplacez le signal par des dates tirées au sort](#fichiers--trois-contre-épreuves-dans-le-carnet) pour distinguer fréquence de réussite et rendement moyen.

## Objectif — acheter un repli dans une hausse

La règle combine deux horizons. Pour que la tendance de fond autorise un achat, SPY doit coter au-dessus de sa moyenne mobile simple sur 200 séances. Pour que le recul récent paraisse assez prononcé, l’indice de force relative sur deux périodes, ou RSI(2), doit descendre sous 10. Quand les deux conditions sont réunies, [le programme](main.py) vise 100 % du portefeuille sur SPY.

Prenons un cours de 101, une moyenne longue de 100 et un RSI à 9. L’achat est permis. Si le cours dépasse sa moyenne sur cinq séances ou si le RSI dépasse 70, le programme demande la vente. À défaut, il sort lorsque le compteur a avancé de cinq observations de SPY depuis l’entrée.

Garder le cours sous la moyenne courte et le RSI à 9 permet de tester le cas limite. Une entrée au premier appel conduit à une vente au sixième. La fonction s’arrête après cette instruction. Un nouvel achat peut intervenir au septième appel si la position est soldée et si les conditions persistent.

## Résultats — compter aussi les jours sans position

La version 1.0 du [`main.py`](main.py) est mesurée par QC Cloud sur sa fenêtre codée. Les simulations du 12 novembre 2026 la comparent à SPY détenu en continu, avec les mêmes données journalières et le même modèle de courtage, frais inclus. Les chiffres historiques antérieurs, Sharpe −0,016, CAGR 3,4 % et « 2015-2026 », ne citaient ni projet ni date ; ce tableau mesuré les remplace, tandis que l'historique des versions reste non remesuré.

| Métrique | TrendFilteredMeanReversion | Témoin SPY |
|----------|----------------------------|------------|
| Sharpe QC | **-0** (arrondi QC au millième, négatif et inférieur à 0,0005 en valeur absolue) | 0,535 |
| CAGR | 2,99 % | 12,99 % |
| Pire baisse | 11,4 % | 33,5 % |
| PSR | 0,006 % | 3,08 % |
| Beta | 0,112 | 0,994 |
| Opérations closes | 84 (8,4 par an) | — |
| Taux de réussite | 70,2 % (59 sur 84) | — |
| Gain moyen / perte moyenne | 1,16 % / -1,52 % | — |
| Durée moyenne d’une opération | 4,4 jours | — |
| Période | 2015-01-01 → 2024-12-31 | 2015-01-01 → 2024-12-31 |

Le signal est donc fréquemment gagnant, 70,2 % sur la mesure QC, mais trop rare pour égaler la détention de SPY sur cette fenêtre. Les durées cumulées représentent environ 10 % des jours calendaires, soit environ 90 % du temps en liquidités. Un faible temps de présence réduit l’exposition aux baisses comme aux hausses. La stratégie affiche ainsi un recul maximal de 11,4 % et une volatilité annualisée de 4,9 %. Le résultat dépend aussi de la rémunération du capital disponible entre deux opérations. Le journal des essais utilisait des T-bills à 2-5 % annualisés comme repère de coût d’opportunité, face à des liquidités non rémunérées ; le carnet ci-dessous mesure une autre convention.

## Fichiers — trois contre-épreuves dans le carnet

Dans [`research.ipynb`](research.ipynb), les données du 2 janvier 2015 au 30 décembre 2025 couvrent 2 765 séances. Le premier essai est investi 9,2 % du temps. Le carnet fait varier le seuil, la durée de calcul du RSI, le nombre de fonds et la présence du filtre de tendance. Poursuivre au-delà du premier bilan pour lire les trois expériences de contrôle.

**1. Appliquer le même taux aux deux portefeuilles.** La première comparaison retirait 3 % à la croissance de la stratégie et rien à celle de SPY. Les colonnes de la contre-épreuve H-A rétablissent la même convention pour tous. Le rendement des bons du Trésor retenu sur la période vaut en moyenne 1,96 % par an.

| Portefeuille | Croissance annualisée | Pire baisse | Croissance moins 3 %, divisée par la volatilité | Croissance divisée par la volatilité | Sharpe des rendements journaliers en excès des bons du Trésor |
|---|---:|---:|---:|---:|---:|
| RSI, liquidités à 0 % | 2,7 % | −15,5 % | −0,054 | 0,477 | 0,152 |
| RSI, liquidités rémunérées | 4,5 % | −12,4 % | 0,267 | 0,798 | 0,463 |
| SPY détenu | 13,5 % | −33,7 % | 0,591 | 0,759 | 0,693 |

**2. Tirer les dates d’entrée au sort.** H-B observe 82 opérations d’une durée moyenne de 3,1 jours. Pour chaque tirage, les dates témoins appartiennent elles aussi à une période où le cours dépasse sa moyenne longue, avec les mêmes durées de détention. Sur 2 000 tirages, quelle proportion fait au moins aussi bien que le signal ?

| Critère | Signal | Médiane des tirages | p |
|---|---:|---:|---:|
| Fréquence de réussite | 73,2 % | 59,8 % | 0,009 |
| Rendement moyen par opération | 0,373 % | 0,162 % | 0,083 |

Le signal gagne plus souvent que les entrées aléatoires dans cette expérience. Pour le gain moyen, l’écart reste incertain au seuil de 5 %. Les deux conclusions peuvent coexister dès que les pertes et les gains ont des amplitudes différentes.

**3. Contrôler le retour à la moyenne.** Dans H-C, une marche aléatoire synthétique conservant la dérive de SPY produit déjà 60,3 % de gains. À mesure que l’on renforce la tendance des variations à s’inverser, le Sharpe monte de −0,033 en moyenne sans retour à la moyenne à 0,564 pour un coefficient de −0,20. Cet essai teste la sensibilité du moteur à une propriété connue des cours simulés.

Ce plafond est un contre-exemple pédagogique, pas la preuve que tout retour à la moyenne échoue : des marchés baissiers, une forte volatilité, un filtrage discrétionnaire d'actions ou d'autres classes d'actifs changent l'expérience. Sur SPY en 2015–2024, la fréquence et la rémunération du cash restent le problème principal.

## Exécution

Avec [LEAN et les données de SPY](../../GETTING-STARTED.md), lancer depuis la racine du dépôt.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/TrendFilteredMeanReversion"
```

Le code fixe la période 2015–2024, un capital de 100 000 et 200 séances d’initialisation. Rapprocher les traces `ENTRY` et `EXIT` du journal des ordres. La simulation de référence du projet `39308942` porte l’identifiant `05c344893b49fb8f28b303efb85f14cb`. Le témoin du projet `39308949` porte l’identifiant `e52d55fd4812e0542585f11a3c9ecca4`.

<details>
<summary>Retrouver les anciens essais et leurs limites</summary>

| Version | Signal | Sharpe | Transactions/an | Taux de réussite | Max DD |
|---------|--------|--------|-----------------|------------------|--------|
| v1.0 | RSI(2) < 10 | -0.016 | ~9 | 73% | 11.4% |
| v2.0 | RSI(2) < 20 | -0.002 | ~31 | 71% | 16.2% |
| v3.0 | RSI(3) < 15 | -0.050 | ~12 | 72% | 10.3% |
| v4.0 | SPY, QQQ et IWM | -0.129 | ~27 | 65% | 18.5% |

Ces chiffres annoncés pour 2015–2026, dont la croissance de 3,4 % de la première version, n’ont pas d’identifiant de simulation. Le [journal des essais](OPTIMIZATION_BACKLOG.md) laissait encore ouverte l’extension à plusieurs fonds. Pour cette variante, le tableau et le commentaire du programme donnent des baisses différentes, 18,5 % et 14,4 %. Dans le carnet, la répartition sur trois fonds donne encore une autre mesure, −15,7 % de recul et un Sharpe de −0,284. Ajouter des fonds corrélés ne multiplie pas d’autant les occasions indépendantes.

</details>

## Références

Pour voir comment une même séance peut justifier à la fois la sortie et la conservation d’un titre, poursuivre avec [MeanReversion](../MeanReversion/README.md). La [version anglaise](README.en.md) conserve la présentation antérieure.
