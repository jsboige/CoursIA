# CLIPS — Logique floue et systèmes à règles

Série dédiée au moteur de règles **CLIPS** et à la **logique floue** appliquée aux systèmes à règles.

## Comment lire ce README

- **Vous découvrez** : lisez [CLIPS-01](CLIPS-01-Regles-Exactes-Versus-Appartenance-Floue-Python.ipynb) puis [CLIPS-02](CLIPS-02-Facteurs-De-Certitude-Python.ipynb). Le premier oppose la règle exacte à seuil net à l'appartenance floue ; le second reprend le même moteur pour propager et cumuler des facteurs de certitude.
- **Vous exécutez** : lancez chaque carnet depuis ce dossier, afin que les chemins relatifs vers [`fuzzy.clp`](fuzzy.clp) et [`certitude-winex.clp`](certitude-winex.clp) soient résolus.
- **Vous creusez** : les exercices et les points mesurés à approfondir sont rassemblés dans la section « Approfondissements » ci-dessous.

### Une règle peut hésiter pour deux raisons

Un capteur indique une température de 29,9 °C. Votre règle parle d’une température « élevée ». Si vous avez choisi 30 °C comme seuil, un dixième de degré suffit à changer la décision. Dans [le premier carnet](CLIPS-01-Regles-Exactes-Versus-Appartenance-Floue-Python.ipynb), vous remplacez la coupure par une fonction d’appartenance. Même si la mesure était parfaite, il resterait à décider dans quelle mesure cette température appartient à la catégorie choisie.

Supposez maintenant que la sonde donne parfois une mesure douteuse. La catégorie peut être définie avec précision, mais vous hésitez à tenir le fait pour acquis. [Le second carnet](CLIPS-02-Facteurs-De-Certitude-Python.ipynb) suit la force accordée à une observation, sa transmission par une règle et la combinaison de plusieurs indices en faveur de la même conclusion. Le rapprochement des deux expériences apprend à séparer ce qui tient au sens d’un mot de ce qui tient à la confiance dans une information.

## Parcours principal

| Carnet | Sujet | Ce qu'on y apprend |
|---|---|---|
| [CLIPS-01](CLIPS-01-Regles-Exactes-Versus-Appartenance-Floue-Python.ipynb) | Règles exactes vs appartenance floue (moteur CLIPS + FuzzyCLIPS) | Règle exacte à seuil (90) contre ensemble flou triangulaire (50–90–100) : degré d'appartenance de 0,625 au niveau 75, divergence aux bornes (au niveau 105 la règle exacte est active et le degré retombe à 0), centroïde à 80 contre seuil à 90, et distinction entre appartenance floue, règle exacte, probabilité et facteur de certitude ; l'avertissement `ENVRNMNT8` est signalé sans être masqué. |
| [CLIPS-02](CLIPS-02-Facteurs-De-Certitude-Python.ipynb) | Facteurs de certitude : propagation et cumul le long des règles (mécanisme de WINEX, confronté à Shortliffe et Buchanan, 1984) | Mécanisme de certitude de WINEX sur une plante synthétique : conjonction par minimum, force de règle par produit et cumul `x + y (1 − x)` ; diagnostic « excès d'eau » 79,2 contre « manque de lumière » 76,0, recalcul à la main, bornes de la combinaison (100 absorbant, 0 neutre, ordre indifférent), piège silencieux de la duplication des faits (60 + 60 reste à 60), agrégation par le maximum (84 contre 60), écart avec les probabilités, ordre de propagation (54 au lieu de 71,28) et limites du modèle de WINEX. |

**Bibliothèques** : [clipspy](https://pypi.org/project/clipspy/) 1.0.6 (BSD-3) · [FuzzyCLIPS](https://github.com/dmeoli/FuzzyCLIPS) @ `94e9493` (MIT, vendue dans [`fuzzy.clp`](fuzzy.clp)) · méta-règles de certitude de l'exemple WINEX de CLIPS 6.4.2 (domaine public, extrait verbatim dans [`certitude-winex.clp`](certitude-winex.clp)).

### Lire la mémoire de travail avant le score final

Dans l’exemple de diagnostic, deux contributions positives de 48 et 60 se combinent en ajoutant à 48 la fraction 0,60 de ce qui reste jusqu’à 100. On obtient 79,2. Pour deux causes distinctes, la somme des certitudes atteint 155,2. Diviser ces scores par cent et les interpréter comme une distribution de probabilités sur les causes conduirait à une incohérence.

Rejouez alors deux expériences du carnet. Avec deux indices identiques à 60, autoriser les faits dupliqués conduit à 84, les dédupliquer laisse 60. L’observation a-t-elle eu lieu deux fois ou a-t-on saisi deux fois la même observation ? La réponse appartient au modèle des données.

Enfin, une règle en aval peut se déclencher avant la fin de l’agrégation. Le carnet obtient 54 en une passe et 71,28 en séparant les étapes. Comparez les faits disponibles au moment de chaque déclenchement. L’ordre de calcul est devenu une hypothèse du diagnostic.

## Approfondissements

**Exercices.**

1. **Une rampe, puis un nombre** ([CLIPS-01](CLIPS-01-Regles-Exactes-Versus-Appartenance-Floue-Python.ipynb)) — définir un ensemble flou « très haut » par un triangle de base 100–140 et de sommet 120, calculer le degré d'appartenance du niveau 130, puis la centroïde de cet ensemble.
2. **Combien d'indices ?** ([CLIPS-02](CLIPS-02-Facteurs-De-Certitude-Python.ipynb)) — sans lancer le moteur, trouver le plus petit nombre d'indices indépendants à 60 qui porte la certitude au-dessus de 99, vérifier avec `combine_moteur`, et reprendre la question avec des indices à 90.
3. **Une agrégation par la moyenne** ([CLIPS-02](CLIPS-02-Facteurs-De-Certitude-Python.ipynb)) — écrire une règle `MAIN::combine-moyenne` qui remplace deux certitudes par leur moyenne, la confronter aux six ordres d'arrivée de `[80, 40, 20]`, puis dire laquelle de la commutativité ou de l'associativité manque à la moyenne deux à deux.
4. **Une cinquième règle** ([CLIPS-02](CLIPS-02-Facteurs-De-Certitude-Python.ipynb)) — ajouter la règle R5 (arrosage quotidien, observation certaine à 70, conclusion « excès d'eau » de force 50), calculer la nouvelle certitude à la main, la mesurer avec le moteur et comparer avec l'agrégation par le maximum.

**Points mesurés à creuser.**

- **Duplication des faits** : sans `(set-fact-duplication TRUE)`, deux indices identiques à 60 ne se cumulent pas et la certitude reste à 60 au lieu de 84, sans aucun avertissement.
- **Agrégation par le maximum** : remplacer `combine-certainties` par une règle de maximum fait diverger les conclusions (84 contre 60 pour deux indices à 60) ; c'est une hypothèse de modélisation, pas une vérité.
- **Certitude et probabilité** : sur la table jointe de Shortliffe et Buchanan, deux indices qui confirment chacun l'hypothèse la réfutent ensemble ; la fonction de cumul annonce 26,5 sur 100 là où la loi jointe donne −1.
- **Ordre de propagation** : une règle aval présente dès le départ propage la certitude du moment (54,0) au lieu de la certitude finale (71,28).
- **Limites de WINEX** : pas de mesure de doute, seulement une échelle de croyance entre 0 et 100 ; l'échelle ne représente pas un indice défavorable.
