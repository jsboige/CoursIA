# Marches aléatoires — reviendra-t-on au point de départ ?

[↑ Applications](../README.md) · [Probabilités](../../README.md) · [Catalogue](../../../../COURSE_CATALOG.generated.md)

Au départ, marquez une case sur une feuille quadrillée. À chaque pas, tirez au sort l’une des quatre cases voisines. Après 2 000 pas, près d’un tiers des marcheurs de la simulation Python n’ont toujours pas revu la marque. **Quelle part de ces absents a définitivement quitté les lieux ?** Sur une grille infinie, elle est nulle. Il suffit pourtant d’autoriser deux mouvements de plus, vers le haut et vers le bas hors de la feuille, pour que la majorité des marcheurs ne reviennent jamais.

Comment reconnaître la différence entre une attente très longue et un départ définitif quand toute simulation doit s’arrêter ? Le premier carnet compte les visites pour calculer la probabilité de retour. Le suivant remonte au premier de ces retours pour comprendre ce qu’un arrêt prématuré fait perdre à la mesure. Quelques notions de probabilités conditionnelles suffisent pour suivre les trajectoires. Les séries et les intégrales deviennent utiles quand on passe du tirage au calcul.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le même écart se lit à trois profondeurs.

- **Découvrir** · Suivez le [parcours principal](#parcours-principal--licence) dans un seul langage pour le premier carnet, puis lisez la figure du second.
- **Approfondir** · Comparez les [calculs du retour](#autour-de-01--compter-les-visites) et séparez les effets du tirage, de l’arrondi et de l’horizon.
- **Explorer** · Cherchez [comment mesurer les retours tardifs](#pour-aller-plus-loin--recherche) lorsque leur fréquence devient plus petite que les fluctuations d’une simulation.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Retour de Pólya et intégrale de Watson · [Python](Marches-01-Retour-Polya-Watson-Python.ipynb) · [C#](Marches-01-Retour-Polya-Watson-CSharp.ipynb) | Déduire la probabilité de retour du nombre moyen de visites, puis modifier le poids des axes. | Licence avancée | [Compter les visites](#autour-de-01--compter-les-visites) |
| 02 | Temps de premier retour · [Python](Marches-02-TempsRetour-PremierRetour-Python.ipynb) · [Rust](Marches-02-TempsRetour-PremierRetour-Rust.ipynb) | Calculer la part des marcheurs encore absents et reconnaître trois régimes d’attente. | Après 01 | [Lire les courbes](#autour-de-02--attendre-le-premier-retour) |

## Approfondissements — Licence avancée

### Autour de 01 — Compter les visites

Sur la droite, dans le plan et dans l’espace, les fractions revenues en 2 000 pas valent respectivement **0,9832, 0,6915 et 0,3326** dans la sortie Python. La distance entre les deux premiers nombres masque une parenté. Dans les deux cas, le théorème de Pólya donne une probabilité de retour $R=1$ pour la marche simple symétrique.

Pour comprendre ce seuil, comptez le départ comme une première visite. À chaque retour, la marche repart avec les mêmes chances de revenir. Il faut donc multiplier par $R$ pour passer de la probabilité d’au moins deux visites à celle d’au moins trois, puis recommencer. Lorsque $R<1$, le nombre total de visites suit une loi géométrique de moyenne $G=1/(1-R)$. On peut calculer cette même moyenne en additionnant, instant après instant, les probabilités d’occuper l’origine. C’est le lien entre le comptage des trajectoires et la fonction de Green du réseau.

Sur le réseau cubique, l’intégrale de Watson donne accès à cette somme. Une quadrature faisant intervenir les fonctions de Bessel fournit $G≈1{,}516386$, d’où **une probabilité de retour proche de 0,340537**. La valeur de l’intégrale obtenue avec la fonction Gamma diffère de la première d’environ $8{,}9×10^{-24}$. Cet accord entre deux calculs est plus instructif que les quarante chiffres demandés à la bibliothèque numérique. Il laisse ouverte la question d’un encadrement rigoureux de l’erreur.

Changez maintenant la règle. Choisissez l’axe avec les probabilités 1/2, 1/3 et 1/6, puis le sens à pile ou face. La probabilité de retour monte à **0,379074**. Le jumeau C# fait apparaître une difficulté avant même le premier tirage. En `double`, les trois poids additionnés donnent `0.9999999999999999`. Former le dernier par différence rétablit la somme attendue. Les deux langages retrouvent les mêmes premières décimales de l’intégrale, mais PCG64 en Python et `xorshift64*` en C# engendrent des trajectoires différentes. Dans le plan, la seconde simulation donne ainsi 0,7008.

### Autour de 02 — Attendre le premier retour

Soit $T$ le premier instant de retour après le départ. On convient que $T$ vaut l’infini si la marche ne revient jamais. La quantité $q(n)=P(T>n)$ inclut donc tous les absents. Pour la calculer, on décompose chaque visite à l’instant $n$ selon la date du premier retour. Après cette date, il reste une marche neuve et un temps plus court. Cette décomposition donne une récurrence que le carnet évalue en virgule flottante jusqu’à 32 768 pas.

![Probabilité de rester sans retour selon le nombre de pas, sur la droite, dans le plan et dans l’espace.](assets/readme/attente.png)

Dans la première courbe, multiplier la durée par quatre finit par diviser à peu près par deux la proportion d’absents. Le produit $q(n)n^{1/2}$ tend vers $(2/π)^{1/2}$. Dans la deuxième, il faut multiplier $q(n)$ par le logarithme naturel de $n$ pour voir apparaître une limite. Même à 16 384 pas, le produit vaut encore 2,437 pour une limite de π. Voilà pourquoi une marche qui revient presque sûrement peut sembler s’échapper.

Dans l’espace, à 4 096 pas, la courbe bleue est à 0,663946 et le trait rouge à 0,659463. **La mince bande entre les deux représente ceux qui reviendront plus tard.** Elle explique le biais de la simulation du premier carnet. Augmenter le nombre de tirages à durée fixe rend l’estimation de la courbe bleue plus précise, sans la déplacer jusqu’au trait rouge.

[Source de la figure et cellule du carnet](assets/readme/MANIFEST.md)

## Installation — tous niveaux

Depuis la racine du dépôt, dans un environnement Python isolé, installez les paquets ci-dessous. `mpmath` figure aussi dans les dépendances de la [série](../../requirements.txt).

```bash
python -m pip install jupyterlab ipykernel numpy mpmath matplotlib
jupyter lab MyIA.AI.Notebooks/Probas/Applications/Marches/Marches-01-Retour-Polya-Watson-Python.ipynb
```

Les calculs se font sur processeur. Les simulations à plusieurs graines du second carnet sont les plus longues. Pour la variante C# du premier, choisissez le noyau C# de .NET Interactive. La quadrature et les fonctions spéciales y sont programmées avec la bibliothèque standard.

## Pour aller plus loin — Recherche

**Une constante ou son double ?** Dans l’espace, soustrayez d’abord la probabilité de ne jamais revenir, $1-R$. Le produit $(q(n)-(1-R))n^{1/2}$ atteint 0,286958 à 32 768 pas pour la marche isotrope. La récurrence départage ainsi deux prédictions, l’une proche de 0,286961, l’autre deux fois plus grande. Reprenez l’essai sur la marche anisotrope. À 4 096 pas, trois graines donnent des estimations allant de 0,1833 à 0,3426 pour une cible proche de 0,294. Le changement d’échelle amplifie aussi le bruit.

**Que devient l’attente parmi ceux qui reviennent ?** Les exercices invitent à conditionner la durée au retour effectif, à passer en dimension quatre ou à favoriser un sens sur la droite. Dans cette dernière expérience, on retrouve un plancher positif. La vitesse à laquelle on le rejoint permet-elle encore de reconnaître la dimension ? Pour le cas anisotrope de Watson, une autre piste serait d’encadrer l’intégrale par arithmétique d’intervalles. Les carnets fournissent des valeurs numériques à confronter à cet encadrement.

[Percolation](../Percolation/README.md) déplace le hasard du marcheur vers le réseau lui-même. [Intégrales en physique](../../../SciencesCalcul/Physique/Integrales/README.md) reprend la confrontation de méthodes numériques sur d’autres intégrales.

## Ressources — tous niveaux

- **Récurrence.** G. Pólya, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im Straßennetz* (1921). Pour la droite et la loi du nombre de visites, voir aussi G. F. Lawler et V. Limić, *Random Walk: A Modern Introduction* (2010), proposition 2.5.2 et théorème 4.1.1.
- **Intégrales de réseau.** G. N. Watson, [*Three Triple Integrals*](https://doi.org/10.1093/qmath/os-10.1.266) (1939), puis G. S. Joyce, *On the simple cubic lattice Green function* (1973), et M. L. Glasser et I. J. Zucker, [*Extended Watson integrals for the cubic lattices*](https://doi.org/10.1073/pnas.74.5.1800) (1977).
- **Problème anisotrope.** M. D. Schwartz, *Vibe physics* et *Claude-shaped science* (essais, 2025), récit de la clôture du problème anisotrope, et l’article associé, [arXiv:2601.02484](https://arxiv.org/abs/2601.02484) (2026).
- **Premier retour.** A. Dvoretzky et P. Erdős, *Some problems on random walk in space* (1951), p. 353–367. Le second carnet signale les limites de la reconnaissance de caractères du document numérisé pour la lecture des formules.
