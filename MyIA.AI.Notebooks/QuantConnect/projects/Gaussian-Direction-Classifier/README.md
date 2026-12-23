# Gaussian-Direction-Classifier — Le prix d’un changement de favori

À la clôture, le quatrième titre du classement passe devant le troisième. Leurs chances de hausse sont presque égales. Faut-il vendre un tiers du portefeuille pour lui faire une place ? Dans le [carnet](research.ipynb), ce seul échange coûte près de sept points de base au portefeuille. Sur toute la période de test, la facture suffit à inverser le classement de la stratégie et de son témoin.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Partez de la [règle de sélection](#objectif--passer-dune-probabilité-à-une-position) pour calculer deux poids à la main. Revenez ensuite aux [mesures](#mesures--deux-questions-deux-témoins) en gardant un œil sur ce que l’on aurait acheté sans modèle.

## Objectif — Passer d’une probabilité à une position

L’exemple 15 de *Hands-On AI Trading* inspire une expérience sur des actions américaines, huit grandes valeurs technologiques : AAPL, MSFT, GOOGL, AMZN, NVDA, META, TSLA et NFLX. Pour chaque titre, on mesure les rendements sur 2, 5, 10 et 21 séances. On regroupe les observations selon que le cours monte ou non le lendemain. Dans chaque groupe, une moyenne et un écart-type décrivent chaque rendement. Le classifieur bayésien naïf combine ces densités gaussiennes avec la fréquence des hausses. L’hypothèse d’indépendance conditionnelle mérite ici attention, puisque le mouvement des deux dernières séances entre dans les quatre calculs.

Dans [le programme LEAN](main.py), chaque titre a son modèle, réestimé toutes les 21 séances sur environ un an. Une demi-heure après l’ouverture, une fois la moyenne mobile disponible, SPY doit se situer **au-dessus de sa moyenne à 200 séances**. Sinon le programme liquide les positions. Il retient au plus trois probabilités strictement supérieures à 0,60 et répartit le capital au prorata de leur excès sur 0,50. Si seuls deux titres passent avec 0,65 et 0,80, les excès de 0,15 et 0,30 donnent un tiers et deux tiers du capital. Un seul titre admissible reçoit toute la mise.

## Mesures — Deux questions, deux témoins

**Que rapporte le classement seul ?** Le carnet regroupe les observations des huit titres pour ajuster `GaussianNB` de scikit-learn. Sur les données `yfinance` de 2014 à 2024, cinq blocs de test se succèdent, chacun précédé de tout l’historique d’apprentissage disponible. À chaque clôture, les trois premiers reçoivent le même poids, sans filtre sur SPY. Le rendement du lendemain est comparé à celui des huit titres équipondérés.

| Du 24 novembre 2015 au 30 décembre 2024, hors échantillon | Sharpe | Statistique t de l’écart journalier au témoin |
|---|---:|---:|
| Huit titres équipondérés | 1,24 | — |
| Trois premiers, sans frais | 1,30 | 1,91 |
| Trois premiers, après frais | 0,90 | −0,99 |

À dix points de base sur le montant échangé, remplacer un titre coûte deux fois un tiers de ce tarif. Les frais absorbent en moyenne 5,42 points de base par séance sur les 2 289 séances du test. La sélection nette finit derrière le témoin sur quatre plis sur cinq (z entre plis de −1,29), avec un t de Newey-West de −0,99 sur l’écart journalier, c’est-à-dire une statistique t corrigée de l’autocorrélation à l’aide de cinq retards. Même avant frais, le test apparié, avec une statistique t de 1,91, ne permet pas de conclure à un avantage au seuil bilatéral de 5 %. Les quatre graines, 0, 7, 42 et 99, redonnent exactement les mêmes scores avec ce modèle déterministe. Le verdict enregistré est **`NO BEATS`**. Le carnet établit ainsi une absence d’avantage de cette famille de variables, et non une validation du modèle.

**Que rapporte la stratégie complète face à SPY ?** La simulation Cloud du 6 novembre 2026 compare le programme avec filtre de marché à la détention de SPY, du 1er janvier 2015 au 1er janvier 2026, sur un compte sur marge d’un million de dollars. Le rendement composé et le Sharpe sont plus élevés, au prix d’un recul plus profond depuis le dernier sommet.

| Mesure | Stratégie | Témoin SPY détenu |
|--------|-----------|-------------------|
| Sharpe (QC, avec taux sans risque) | 0,715 | 0,537 |
| PSR (QC) | 8,0 % | 2,5 % |
| CAGR | 21,4 % | 13,4 % |
| Recul maximal | 40,2 % | 33,6 % |
| Bêta (QC) | 0,533 | 0,995 |
| Ordres | 5 098 | 1 |

<details>
<summary>Retrouver les simulations et dater les chiffres du code</summary>

Le projet `39006161`, hébergé dans l’espace `ESGF_School` (une organisation QuantConnect), porte la simulation `7f1a0d2d2e7aaee75e26a695d47eb966`. Le témoin `39006369` reprend capital, dates et réglages. La version antérieure, à savoir le code d’avant la [pull request #23301](https://github.com/jsboige/CoursIA/pull/23301), dans `39006302` et le rejeu dans le projet d’origine `29398513` (espace personnel) donnent les mêmes mesures ce jour-là.

Les commentaires sur les versions 1.0 et 2.0 se rapportent à mars 2026. Pour la seconde, la mesure du 28 mars, retrouvée le 15 juin par la [pull request #3073](https://github.com/jsboige/CoursIA/pull/3073), donnait 4 999 ordres, un Sharpe de 0,761, un rendement annualisé de 23,1 % et un recul de 25,6 %. Le nombre d’ordres a changé à code identique. Pour expliquer cet écart, il faudrait aussi pouvoir comparer les versions du moteur et des données.

</details>

## Fichiers

Suivez `_train_model` puis `_daily_predict` dans [main.py](main.py) pour retrouver le calcul gaussien manuel, écrit sans dépendre de `scikit-learn` pour rester portable sur QuantConnect Cloud ; les résultats mesurés et l’historique des versions sont consignés dans le texte de documentation placé en tête de la classe. Dans [research.ipynb](research.ipynb), `simulate_portfolio` permet d’isoler les frais en gardant la sélection fixe. Le [générateur](_generate_research.py) réécrit `research.ipynb` dans le dossier courant. Exécutez-le dans un dossier de travail distinct pour préserver les sorties.

## Exécution

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Gaussian-Direction-Classifier"
```

Sur QuantConnect Cloud, copiez `main.py` dans un projet Python, compilez, puis lancez le backtest. La fenêtre (du 1er janvier 2015 au 1er janvier 2026), le capital d’un million de dollars et le courtage, Interactive Brokers avec un compte sur marge, y sont codés dans `initialize`.

Pour le test de classement, exécutez le carnet dans l’ordre avec un accès aux cours. Contrôlez la matrice de 21 968 observations sur 2 746 dates avant de comparer les rendements par pli.

[Retrouver les projets](../README.md) · [Passer des actions aux secteurs](../Sector-ML-Classification/README.md)
