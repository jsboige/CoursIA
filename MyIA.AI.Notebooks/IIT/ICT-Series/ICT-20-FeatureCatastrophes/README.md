# ICT-20 à ICT-22b — retrouver les expériences dans `lentilles`

[↑ Série ICT](../README.md) · [Ouvrir le dossier des carnets](../lentilles/README.md)

Vous cherchez le carnet sur les ruptures dans les trajectoires d’un modèle ? Les six carnets Python de cette ancienne adresse se trouvent désormais dans [`lentilles/`](../lentilles/), avec une version C# de la première expérience. Leurs numéros et leurs noms de fichier sont conservés.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour reprendre le fil, [suivez les trois expériences principales](#de-la-rupture-au-choix-du-témoin). Si vous cherchez à comprendre ce qui change quand on retire une composante, [retrouvez les expériences complémentaires](#approfondissements--licence-et-master).

## De la rupture au choix du témoin

Le signal change à l’indice 200. Un détecteur sonne à l’indice 9. Faut-il lui compter une réussite ? Dans les deux versions d’ICT-20, le détecteur CUSUM déclenche une alerte dans chacun des cinq essais synthétiques. Exiger que l’alerte tombe à 50 indices au plus de la transition change le bilan.

| Carnet | Question | Ce qu'on y apprend |
|---|---|---|
| ICT-20 · [Python](../lentilles/ICT-20-FeatureCatastrophes-Python.ipynb) · [C#](../lentilles/ICT-20-FeatureCatastrophes-CSharp.ipynb) | Le détecteur localise-t-il la rupture ? | Dans les sorties enregistrées, la méthode des sommes cumulées (CUSUM) place quatre alertes sur cinq dans la fenêtre en Python et deux sur cinq en C#. Les simulations utilisent des générateurs différents. |
| [ICT-21 · Trajectoires](../lentilles/ICT-21-SAETrajectoires-Python.ipynb) | Que décrit une trajectoire extraite d’un modèle ? | Comparer les traces d’un autoencodeur parcimonieux (SAE) entraîné et celles du témoin sur les mêmes vingt entrées. |
| [ICT-22 · Modèle de langage](../lentilles/ICT-22-LLMSubstrat-Python.ipynb) | L’avantage persiste-t-il si le témoin change ? | Pour `code_python`, le gain de 0,634 face au mélange temporel devient un écart de −0,239 face au modèle témoin. La conclusion dépend de la comparaison choisie. |

## Approfondissements — Licence et Master

- [ICT-21b · Reconstruction](../lentilles/ICT-21b-SAECalibration-Python.ipynb) compare la part de variance inexpliquée pour un même nombre moyen de composantes actives. Une parcimonie identique peut masquer des reconstructions très différentes.
- [ICT-21c · Retrait de composantes](../lentilles/ICT-21c-SAECatastrophes-Python.ipynb) fait varier l’ordre du retrait. Comparez une suppression ciblée à une suppression aléatoire de même taille.
- [ICT-22b · Interventions](../lentilles/ICT-22b-CausalInterventionEngine-Python.ipynb) revient à une situation synthétique où le mécanisme causal est connu. C’est sur ce banc que l’on peut vérifier si l’intervention atteint sa cible.

Pour exécuter un carnet, partez des [consignes du dossier d’accueil](../lentilles/README.md). Le paquet Python [`ict`](../ict/) reste à la racine de la série. Sans installation du paquet, le noyau doit pouvoir le trouver depuis `ICT-Series/`.
