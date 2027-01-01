# Échelles — des grandeurs physiques aux lois d'échelle

[↑ Physique](../README.md) · [↑ Sciences et calcul](../../README.md)

Cette sous-série apprend à comparer des grandeurs physiques sur plusieurs ordres de grandeur sans confondre mesure, position symbolique, unité et modèle. Chaque carnet annonce ses hypothèses, recalcule ce qui peut l'être et confronte au moins un résultat à un contrôle indépendant ou à un témoin qui sait échouer.

## Comment lire ce README — Découverte

- **Vous découvrez** : commencez par Échelles-01, le point d'entrée de la sous-série. Il s'exécute avec la bibliothèque standard et un tracé optionnel. Échelles-02 enchaîne sur les durées, Échelles-03 sur les masses et les énergies, Échelles-04 sur les unités naturelles, Échelles-05 sur les nombres sans dimension.
- **Vous approfondissez** : les carnets 06 à 10 suivent les prérequis indiqués dans le tableau ci-dessous. Chaque ligne nomme ce qu'il faut avoir lu avant.
- **Vous cherchez les liens avec les autres branches** : la section « Approfondissements » indique où retrouver les mêmes grandeurs ou les mêmes méthodes ailleurs dans Physique.

## Arc proposé — dix carnets

Les dix étapes ci-dessous forment le parcours de la sous-série. Les carnets disponibles et leurs vérifications sont présentés après le tableau ; le parcours est complet.

| Carnet | Ce qu'on y apprend | Prérequis |
|---|---|---|
| **Échelles-01** | **L'échelle des longueurs, de Planck à l'univers observable.** Recalculer des longueurs, séparer tailles mesurées et positions symboliques, puis confronter les résultats à des sources. | Python, intégration numérique et logarithmes ; les constantes et références sont fournies dans le carnet. |
| **Échelles-02** ([#31875](https://github.com/jsboige/CoursIA/issues/31875)) | **Échelles de temps en physique.** Comparer des durées atomiques, nucléaires, géologiques et cosmologiques en gardant explicites les phénomènes et les modèles associés. | Échelles-01 ; notation scientifique, logarithmes et lecture de valeurs sourcées. |
| **Échelles-03** ([#31876](https://github.com/jsboige/CoursIA/issues/31876)) | **Masses et énergies, du proton aux objets astrophysiques.** Mettre en regard masse au repos, énergie de masse et plages de masse sans mélanger leurs unités. | Échelles-01 ; notation scientifique, conversions d'unités et règle de trois. |
| **Échelles-04** ([#31877](https://github.com/jsboige/CoursIA/issues/31877)) | **Unités naturelles et constantes fondamentales.** Convertir une même relation entre unités SI et systèmes où certaines constantes valent 1, en contrôlant les dimensions. | Échelles-03 ; unités SI, produits de puissances et distinction entre valeur numérique et grandeur. |
| **Échelles-05** ([#32397](https://github.com/jsboige/CoursIA/issues/32397)) | **Nombres sans dimension.** Construire et interpréter des rapports tels que Mach, Reynolds ou la constante de structure fine, sans leur attribuer une unité. | Échelles-04 ; rapports de grandeurs, algèbre élémentaire et logarithmes. |
| **Échelles-06** | **Analyse dimensionnelle.** Retrouver des formes possibles par les dimensions et tester ce que la méthode ne détermine pas. | Échelles-05 ; manipulation de puissances et résolution de systèmes linéaires simples. |
| **Échelles-07** | **Lois d'échelle et exposants.** Comparer des régimes par des tracés log-log, mesurer un exposant et distinguer une loi ajustée d'une loi démontrée. | Échelles-06 ; régression élémentaire, logarithmes et lecture de données. |
| **Échelles-08** | **Température et échelles thermiques.** Relier kelvin, énergie thermique et échelles caractéristiques en précisant l'équilibre et le modèle utilisés. | Échelles-03 et Échelles-04 ; conversions d'énergie et constantes fournies. |
| **Échelles-09** | **Échelles cosmologiques : âge, horizons et paramètres.** Étudier la sensibilité de durées et de distances cosmologiques aux paramètres, en distinguant horizon et taille d'objet. | Échelles-01, Échelles-02 et Échelles-08 ; intégration numérique et lecture de paramètres sourcés. |
| **Échelles-10** | **Flot de renormalisation et changement d'échelle.** Explorer sur un modèle jouet l'évolution d'un couplage sans dimension et la notion de point fixe. | Échelles-04 à Échelles-06 ; fonctions, dérivées et lecture d'une évolution différentielle simple. |

## Carnets disponibles

[Échelles-01 — L'échelle des longueurs, de Planck à l'univers observable](Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Python.ipynb) · [jumeau C#](Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-CSharp.ipynb) · [jumeau Rust](Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Rust.ipynb) est la première entrée du parcours. Elle comporte trois exercices non résolus ; ses sorties committées correspondent à une exécution réelle.

[Échelles-02 — Les échelles de temps en physique](Echelles-02-Echelles-Temps-Physique-Python.ipynb) · [jumeau Rust](Echelles-02-Echelles-Temps-Physique-Rust.ipynb) · [jumeau C#](Echelles-02-Echelles-Temps-Physique-CSharp.ipynb) passe des durées atomiques et nucléaires aux échelles géologiques et cosmologiques. Il distingue trois natures de durée — une mesure, un temps caractéristique, une sortie de modèle — et comporte trois exercices non résolus ; ses sorties committées correspondent à une exécution réelle.

Le jumeau [Échelles-02 en C#](Echelles-02-Echelles-Temps-Physique-CSharp.ipynb) suit le même parcours sous le kernel `.net-csharp` (.NET Interactive), avec la seule bibliothèque standard .NET : treize cellules de code sur quatorze rendent les mêmes sorties que la version Python — la seule ligne qui diffère est la bannière du runtime (`.NET 10.0.16` au lieu de Python 3.13) — et les trois exercices sont les mêmes.

[Échelles-03 — Les masses et les énergies](Echelles-03-Masses-Energies-Proton-Astrophysiques-Python.ipynb) · [jumeau Rust](Echelles-03-Masses-Energies-Proton-Astrophysiques-Rust.ipynb) · [jumeau C#](Echelles-03-Masses-Energies-Proton-Astrophysiques-CSharp.ipynb) passe de l'électron aux masses stellaires. Il distingue trois natures de masse — une mesure, une masse de modèle, une masse effective —, confronte chaque reconstitution au chiffre publié et se termine par un témoin négatif : une fonction qui refuse de confronter une masse à une énergie, ou une masse mesurée à une masse de modèle. Il comporte trois exercices non résolus ; ses sorties committées correspondent à une exécution réelle.

Le jumeau [Échelles-03 en C#](Echelles-03-Masses-Energies-Proton-Astrophysiques-CSharp.ipynb) suit le même parcours sous le kernel `.net-csharp` (.NET Interactive), avec la seule bibliothèque standard .NET : treize cellules de code sur quatorze rendent les mêmes sorties que la version Python — la seule ligne qui diffère est la bannière du runtime (`.NET 10.0.16` au lieu de Python 3.13) — et les trois exercices sont les mêmes.

[Échelles-04 — Unités naturelles et constantes fondamentales](Echelles-04-Unites-Naturelles-Constantes-Fondamentales-Python.ipynb) · [jumeau Rust](Echelles-04-Unites-Naturelles-Constantes-Fondamentales-Rust.ipynb) · [jumeau C#](Echelles-04-Unites-Naturelles-Constantes-Fondamentales-CSharp.ipynb) construit le système « ħ = c = 1 » à partir d'une unité d'énergie et en contrôle les dimensions avant et après chaque conversion. Il oppose deux points de méthode : le système naturel fait disparaître la dimension, il ne l'annule pas — le carnet le montre par un témoin négatif, une équation `E = m c` que le vérificateur dimensionnel refuse à voix haute. Il comporte trois exercices non résolus ; ses sorties committées correspondent à une exécution réelle.

Le jumeau [Échelles-04 en C#](Echelles-04-Unites-Naturelles-Constantes-Fondamentales-CSharp.ipynb) suit le même parcours sous le kernel `.net-csharp` (.NET Interactive), avec la seule bibliothèque standard .NET : les quinze cellules de code rendent les mêmes sorties que la version Python, et les trois exercices sont les mêmes.

[Échelles-05 — Nombres sans dimension](Echelles-05-Nombres-Sans-Dimension-Python.ipynb) · [jumeau Rust](Echelles-05-Nombres-Sans-Dimension-Rust.ipynb) · [jumeau C#](Echelles-05-Nombres-Sans-Dimension-CSharp.ipynb) prend le rapport de deux effets de même nature — nombre de Mach, nombre de Reynolds, constante de structure fine — et le contrôle par deux voies : l'algèbre des dimensions, qui doit refuser un rapport mal construit, et le changement d'unités, qui doit signaler une grandeur dimensionnée. Il distingue trois natures de nombre sans dimension — une constante publiée, un nombre qui dépend des conditions, un nombre qui dépend d'un choix — et dit ce que prouve, et ne prouve pas, l'accord de deux calculs. Il comporte trois exercices non résolus ; ses sorties committées correspondent à une exécution réelle.

Le jumeau [Échelles-05 en C#](Echelles-05-Nombres-Sans-Dimension-CSharp.ipynb) suit le même parcours sous le kernel `.net-csharp` (.NET Interactive), avec la seule bibliothèque standard .NET : les douze cellules de code rendent les mêmes sorties que la version Python, et les trois exercices sont les mêmes.

[Échelles-06 — Analyse dimensionnelle](Echelles-06-Analyse-Dimensionnelle-Python.ipynb) · [jumeau Rust](Echelles-06-Analyse-Dimensionnelle-Rust.ipynb) · [jumeau C#](Echelles-06-Analyse-Dimensionnelle-CSharp.ipynb) construit une matrice d'exposants pour retrouver une échelle de temps et des groupes sans dimension. Un changement d'unités et deux lois jouets de traînée distinguent l'homogénéité d'une prédiction physique : les dimensions ne fixent ni le facteur numérique ni la fonction du nombre de Reynolds. Le carnet comporte six exercices non résolus ; ses sorties correspondent à une exécution réelle.

Le jumeau [Échelles-06 en C#](Echelles-06-Analyse-Dimensionnelle-CSharp.ipynb) suit le même parcours sous le kernel `.net-csharp` (.NET Interactive), avec la seule bibliothèque standard .NET : les quinze cellules de code rendent les mêmes sorties que la version Python ; les exposants d'une dimension y sont des rationnels exacts (`readonly record struct Fraction` sur `System.Numerics.BigInteger`), et les six exercices sont les mêmes.

[Échelles-07 — Lois d'échelle et exposants](Echelles-07-Lois-Echelle-Exposants-Python.ipynb) compare une puissance globale à deux ajustements de régime sur des données synthétiques réservées. Les résidus et un contrôle par différences finies distinguent l'exposant ajusté de la pente locale de la loi jouet. Le carnet comporte trois exercices non résolus ; il utilise NumPy et Matplotlib.

[Échelles-08 — Température et échelles thermiques](Echelles-08-Temperature-Echelles-Thermiques-Python.ipynb) · [jumeau Rust](Echelles-08-Temperature-Echelles-Thermiques-Rust.ipynb) relie le kelvin à l'énergie par la constante de Boltzmann. Il distingue trois natures de température — une mesure, une sortie de modèle, une échelle d'énergie —, recalcule des constantes et des densités publiées du rayonnement, puis oppose à l'échelle d'énergie de l'atome d'hydrogène un modèle d'ionisation à l'équilibre : la mi-ionisation y tombe quarante fois plus bas. Le carnet comporte trois exercices non résolus ; ses sorties committées correspondent à une exécution réelle. Il utilise NumPy et Matplotlib.

[Échelles-09 — Âge et horizon cosmologiques](Echelles-09-Horizons-Cosmologiques-Python.ipynb) · [jumeau Rust](Echelles-09-Horizons-Cosmologiques-Rust.ipynb) · [jumeau C#](Echelles-09-Horizons-Cosmologiques-CSharp.ipynb) calcule l'âge et l'horizon des particules dans un modèle plat matière–constante cosmologique sans rayonnement. Le cas matière seule fournit des valeurs analytiques ; un contre-témoin distingue l'horizon de la distance parcourue en temps d'âge dans un espace statique. Le carnet comporte trois exercices non résolus et utilise la bibliothèque standard.

[Échelles-10 — Flot de renormalisation et changement d'échelle](Echelles-10-Flot-Renormalisation-Python.ipynb) · [jumeau C#](Echelles-10-Flot-Renormalisation-CSharp.ipynb) ferme le parcours. Il pose la fonction bêta d'un **modèle jouet** à un seul couplage, lit ses points fixes et leur attractivité, intègre le flot par Runge-Kutta et le confronte à la forme fermée obtenue par séparation des variables. Le carnet comporte trois contrôles indépendants — accord numérique et analytique, limite dans l'infrarouge, instant du pole — et deux contre-témoins : l'instrument de comparaison refuse une valeur fausse, et il détecte un modèle faux dont la fonction bêta a été opposée. Il comporte trois exercices non résolus et utilise la bibliothèque standard.

## Approfondissements

Les grandeurs de cette sous-série se retrouvent ailleurs dans Physique. [Numérique](../Numerique/README.md) travaille les ordres de grandeur d'un solveur ; [Intégrales](../Integrales/README.md) pratique la comparaison de plusieurs voies de calcul avant d'interpréter un nombre. Le carnet Échelles-01 signale ses propres limites : une position sur un axe n'est pas une mesure, et un accord numérique n'établit que lui-même.

## Sources et exécution

Le carnet 01 cite le *Review of Particle Physics 2020* du Particle Data Group (tableau 1.1, p. 137, pour les constantes et le rayon de Bohr ; tableau 2.1, p. 138–139 ; p. 461 et p. 1826) ainsi que la résolution B3 de l'Union astronomique internationale (2015, p. 8). Les copies des publications sont archivées hors du dépôt selon la règle de bibliographie.

Le carnet 02 cite le même *Review of Particle Physics 2020* (tableau 1.1, p. 137, pour les constantes ; tableau 2.1, p. 138–139, pour les longueurs et les âges cosmologiques ; p. 34, pour la masse et la demi-vie du muon). Aucune publication géologique n'est archivée pour cette série : les durées géologiques y sont des hypothèses de travail, annoncées comme telles.

Le carnet 03 cite le même *Review of Particle Physics 2020* (tableau 1.1, p. 137, pour les masses et les constantes ; tableau 2.1, p. 138, pour les masses stellaires et les rayons de Schwarzschild ; note 9, p. 139, pour `GM` ; p. 34, pour la masse du muon). La masse de l'univers qui figure sur l'axe du carnet est une hypothèse de travail, annoncée comme telle : l'exercice 3 demande de la remplacer par une valeur sourcée.

Le carnet 04 cite le même *Review of Particle Physics 2020* (tableau 1.1, p. 137, pour les constantes, la constante de structure fine, les trois rayons de l'électron, l'énergie de Rydberg et la section efficace de Thomson ; tableau 2.1, p. 138, pour les grandeurs de Planck ; p. 34, pour la masse du muon de l'exercice 3).

Le carnet 05 cite le même *Review of Particle Physics 2020* (tableau 1.1, p. 137, pour les constantes, la constante de structure fine et sa note sur `Q²`, l'énergie de Rydberg, les deux longueurs de l'électron de l'exercice 3 et la pression d'une atmosphère). Aucune publication de mécanique des fluides n'est archivée : les grandeurs de l'air et de l'eau y sont des hypothèses de travail, annoncées comme telles.

Le carnet 08 cite le même *Review of Particle Physics 2020* (tableau 1.1, p. 137, pour les constantes, l'énergie de Rydberg et la constante de Wien ; tableau 2.1, p. 138, pour le Soleil nominal, le fond diffus cosmologique et la densité de baryons ; note 30, p. 139, pour les densités du rayonnement). Le facteur de Boltzmann, la loi de Planck et le modèle d'ionisation à l'équilibre n'y sont pas lus dans une publication archivée : ce sont des hypothèses de modèle, annoncées comme telles.

Le carnet 10 ne cite **aucune** publication archivée : la fonction bêta qu'il étudie est postulée par le carnet lui-même, comme hypothèse de modèle annoncée. Le carnet dit explicitement qu'il ne s'agit pas de la chromodynamique quantique et qu'il ne prétend rien établir sur une théorie réelle.

Noyau : `python3`. Pour le carnet 01, Python 3.10 ou plus récent ; les calculs utilisent la bibliothèque standard, et `numpy` et `matplotlib` servent au tracé de l'axe. Les carnets 02 à 06 utilisent uniquement la bibliothèque standard ; le carnet 06 emploie notamment `fractions` et `math`. Les carnets 07 et 08 nécessitent Python 3.10 ou plus récent, `numpy` et `matplotlib`. Les carnets 09 et 10 utilisent uniquement la bibliothèque standard ; le carnet 10 emploie notamment `math`. Le jumeau Rust du carnet 08 s'exécute sous le noyau `rust` (evcxr) : les calculs n'emploient que la bibliothèque standard Rust, et les figures sont tracées par `plotters` 0.3.7.
