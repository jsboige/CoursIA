# Première stratégie horaire — Les moyennes viennent-elles de se croiser ?

[↑ Cours de trading quantitatif](../../README.md) · [Ouvrir le programme](main.py)

À la première heure où votre programme est prêt, la moyenne rapide vaut 101 et la lente 100. Le portefeuille est vide. Le programme demande un achat. Pourriez-vous en déduire que les deux courbes viennent de se croiser ?

Une moyenne mobile exponentielle (EMA) accorde davantage de poids aux prix récents. Celle calculée sur 12 périodes réagit plus vite que celle à 26 périodes. L’écart entre les deux décrit leur position relative. Pour dater un croisement, il faut encore connaître leur position précédente. Cette distinction permet de comprendre le tout premier ordre de la simulation.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir la règle**, jouez les quatre observations du tableau à la main.
- **Pour lire le code**, retrouvez les conditions qui empêchent une décision, puis celles qui provoquent un ordre.
- **Pour comparer deux idées**, ajoutez la mémoire de l’heure précédente dans une copie et étudiez les entrées qui changent.

## Parcours principal — Découverte

| Étape dans [main.py](main.py) | Ce qu'on y apprend | Observation à consigner |
|---|---|---|
| `Initialize` | Suivre la paire BTCUSDT à l’heure et choisir le même actif comme référence. | Première et dernière dates demandées. |
| `SetWarmUp` | Alimenter les deux moyennes avant de prendre une position. | Première heure où les deux indicateurs sont prêts. |
| `OnData` | Relier la comparaison des moyennes à la position déjà détenue. | Valeurs des EMA, présence du cours et état du portefeuille. |
| `OnOrderEvent` | Reconnaître un ordre entièrement exécuté. | Sens, quantité et prix réellement obtenus. |

Supposons que les indicateurs soient prêts, que les cours soient présents et que chaque demande soit exécutée avant la ligne suivante. Les valeurs sont fictives.

| Heure | EMA 12 | EMA 26 | Position au début | Demande du programme |
|---|---:|---:|---|---|
| 1 | 101 | 100 | Vide | Viser 100 % du portefeuille sur l’actif |
| 2 | 101 | 100 | Investi | Conserver la position |
| 3 | 100 | 100 | Investi | Conserver la position |
| 4 | 99 | 100 | Investi | Liquider la position |

L’égalité ne déclenche aucune action. Pour la première ligne, imaginez que la moyenne rapide valait déjà 101 avant la fin du préchauffage. La règle d’entrée reste satisfaite. Une stratégie qui attend un nouveau franchissement aurait laissé le portefeuille vide.

## Approfondissements — Donner une mémoire à la règle

Notez l’écart `rapide − lente`. Un franchissement haussier peut se définir par un écart précédent inférieur ou égal à zéro suivi d’un écart strictement positif. Voici les décisions d’entrée pour un portefeuille vide et des indicateurs prêts.

```python
for avant, maintenant in [(1, 1), (-1, 1), (0, 1), (1, 0)]:
    au_dessus = maintenant > 0
    franchissement = avant <= 0 and maintenant > 0
    print(avant, maintenant, au_dessus, franchissement)
```

Le premier couple distingue les règles. Dans le programme fourni, `OnData` lit uniquement les valeurs actuelles. Si vous ajoutez une mémoire, décidez quand enregistrer le premier écart valide. Attendre deux observations après le préchauffage peut décaler la première entrée par rapport à une variante qui conserve la dernière observation du préchauffage.

## Installation — Retrouver la première décision

L’exemple précédent utilise uniquement Python. Pour simuler la stratégie, ouvrez un projet Python LEAN dans l’environnement du cours et copiez [main.py](main.py). Vérifiez la disponibilité des données horaires de BTCUSDT, y compris les 26 observations de préchauffage. La période demandée va du 1er janvier 2023 au 31 décembre 2024. Le code fixe le capital initial à 10 000 avec `SetCash(10000)`. Vérifiez la devise du compte séparément de la devise de cotation.

Lancez un test historique. Comparez le premier message de `OnData` au message de `OnOrderEvent` portant le statut `Filled`. Le premier décrit une allocation demandée. Le second permet de vérifier le prix et la quantité exécutés. Le dossier ne contient aucun résultat de simulation préenregistré.

## Pour aller plus loin — Recherche

Conservez les mêmes cours, frais et dates pour comparer la règle actuelle à celle du franchissement. Comptez les opérations puis mesurez le recul maximal du portefeuille depuis un sommet. Si la seule différence survient à la première entrée, que se passe-t-il quand vous déplacez la date de départ ? Réservez ensuite une période distincte pour tester d’autres longueurs de moyenne.

## Ressources — Tous niveaux

- Le [cours sur les indicateurs techniques](../../../Python/QC-Py-11-Technical-Indicators-Python.ipynb) détaille la mise en route et la lecture des moyennes.
- Le [gabarit intermédiaire](../intermediate/README.md) sépare la production du signal, la taille de la position et l’exécution. On peut alors modifier une décision sans réécrire les autres.
