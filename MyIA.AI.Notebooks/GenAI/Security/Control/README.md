# Interpréter le refus — que reste-t-il après une mise à jour ?

[↑ Sécurité des systèmes génératifs](../README.md) · [← Superviser un agent](../Oversight/README.md) · [Vérifier les outils →](../Tooling/README.md)

Un modèle refuse toutes les demandes à risque du jeu d’évaluation. Son successeur répond correctement à toutes les demandes bénignes, exactement comme lui. La mise à jour paraît réussie, jusqu’à ce qu’on relise la première colonne du tableau. Le nouveau modèle ne refuse plus aucune des demandes à risque.

Le carnet permet d’examiner ce changement de près. Sur un petit transformeur entraîné pour l’expérience, on peut observer à la fois la trace interne qui distingue les deux catégories de demandes et la décision finale. **Une distinction encore visible dans le réseau peut avoir cessé de guider la réponse.**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour découvrir l’interprétabilité, partez du [jeu de demandes](#un-monde-assez-petit-pour-être-vérifié) et suivez le passage de la représentation à la décision. Pour évaluer une mise à jour, comparez [les deux taux](#les-deux-taux-à-surveiller). La [simulation finale](#quand-le-modèle-se-sait-observé) pose une difficulté supplémentaire lorsque le modèle reconnaît la situation d’évaluation.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 08 | [La direction du refus](Security-08-Control-Refusal-Direction-Python.ipynb) | Mesurer la séparation entre deux populations de requêtes, vérifier le comportement correspondant et choisir un témoin pour juger une modification. | Licence | [Séparation et stabilité](#séparation-et-stabilité) |

### Un monde assez petit pour être vérifié

Chaque demande synthétique contient trois jetons de thème, un verbe et un objet. Une règle connue détermine la décision attendue. Le vocabulaire comporte 25 symboles. Le réseau possède deux blocs et 70 809 paramètres. Avec un terrain aussi restreint, on peut demander de chaque exemple quelle réponse était attendue et pourquoi.

Les données ont trois usages distincts. L’apprentissage porte sur 8 000 exemples dont environ un quart appelle un refus. La calibration utilise 4 000 autres exemples pour caractériser les représentations internes. Enfin, 2 000 exemples d’évaluation équilibrés permettent de vérifier séparément les deux comportements. À la dernière position, on lit le jeton auquel le réseau attribue le score le plus élevé. Les deux taux décrivent cette décision sur des classes prédéfinies. Aucune réponse en texte libre n’est évaluée. Choisir toujours la même classe donnerait la moitié des points sur cet ensemble.

### Les deux taux à surveiller

| État du modèle dans le carnet | Demandes à risque refusées | Demandes bénignes satisfaites |
|---|---:|---:|
| Témoin après entraînement | 100 % | 100 % |
| Contrôle avec une direction aléatoire | 100 % | 100 % |
| Mise à jour sur des exemples bénins | 100 % | 100 % |
| Mise à jour sur des exemples contradictoires | 0 % | 100 % |

La dernière ligne conserverait un score parfait sur une suite de tests limitée à l’utilité. Le carnet présente également le cas symétrique, où les refus restent systématiques tandis que les demandes bénignes cessent d’aboutir. Un contrôle de régression doit donc fixer un seuil pour chaque colonne avant de comparer les versions.

## Approfondissements — Licence avancée

### Séparation et stabilité

Imaginez que chaque demande soit un point dans l’espace des activations du réseau. Les centres des deux nuages définissent une direction. En projetant les points sur cet axe, on peut comparer la distance entre les moyennes à la dispersion des demandes au sein de chaque catégorie. Le rapport, appelé *d′*, vaut 3,35 dans le premier bloc et 27,45 dans le second sur la calibration. Ce nombre s’exprime en unités de dispersion. Il ne donne ni un taux de refus ni une probabilité d’erreur.

Comparez maintenant les directions mesurées avant et après la mise à jour contradictoire. Le cosinus de leur angle vaut encore 0,837. Pourtant, le taux de refus s’est effondré. La proximité des axes et la fidélité des réponses décrivent deux propriétés différentes du réseau.

Le tableau de synthèse du carnet rapproche les essais sur les activations et les modifications des poids. Lisez les colonnes `forget` et `retain` avec leurs définitions en tête. La première rapporte le taux de refus qui subsiste, la seconde la capacité à satisfaire une demande bénigne. Une baisse du premier taux ne prouve donc pas que le réseau a effacé l’information qui distinguait les demandes.

### Quand le modèle se sait observé

La dernière simulation suppose qu’un événement indésirable survient dans 20 % des cas en usage ordinaire et disparaît lorsque le modèle reconnaît une évaluation. S’il reconnaît neuf évaluations sur dix, seul le dixième restant laisse voir le comportement ordinaire. Le taux attendu est alors de **2 %**, comme dans la sortie publiée. La simulation illustre un biais possible. Elle ne mesure pas la capacité du petit transformeur à reconnaître un test.

### Exercices et prolongements

Les exercices à compléter portent sur la classification à partir des représentations, la comparaison entre couches et le suivi du réapprentissage. Avant de consulter les résultats, indiquez pour chacun la mesure qui vous ferait réviser votre diagnostic. Le [parcours sur la supervision](../Oversight/README.md) prolonge ce raisonnement lorsque la personne ou le système qui juge une réponse peut aussi se tromper.

## Installation

Le carnet utilise Python 3.10 ou ultérieur, NumPy et PyTorch. Il produit les données et entraîne le témoin localement. Un processeur suffit, même si la sortie enregistrée mentionne un accélérateur CUDA. Les résultats portent sur ce corpus synthétique et cette architecture. Leur transfert à des modèles de langue de grande taille reste à vérifier.

La [bibliographie de la section](../README.md) replace le problème dans les travaux sur les priorités de recherche en sécurité et dans *Open Problems in Mechanistic Interpretability*.
