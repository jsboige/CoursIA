---
pagetitle: "Mathématiques — résidus, intégrales et l'algèbre linéaire d'Axler"
---

[↑ Sciences et calcul](../README.md)

Ce dossier ouvre l'entrée **Mathématiques** du hub *Sciences et calcul* : la première chose qu'il installe n'est ni un outil, ni une technique de récurrence, mais une **notion** — le **résidu fractionnaire**, c'est-à-dire le résidu que l'on attache à un *point de branche*, une singularité qui n'est pas un pôle.

Le carnet qui suit s'en sert pour une question très concrète : calculer $\int_{-\infty}^{\infty}\dfrac{dx}{(x^2+a^2)^m}$ par une méthode qui ne fait appel ni à la récurrence de Wallis, ni à la trigonométrie. La réponse tient dans une dérivée d'ordre fractionnaire, évaluée numériquement, dont le point de départ est un point du contour — et non un calcul que l'on peut refaire à la main de mémoire.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue entrée dans le sujet, approfondissements et recherche.

- **Vous découvrez** : le carnet [Résidu fractionnaire](Mathematiques-01-Residu-Fractionnaire-Python.ipynb) se lit de bout en bout. Il part du théorème des résidus classique, construit la dérivée de Riemann–Liouville dont l'outil a besoin, énonce le théorème 3.2, et l'applique à l'intégrale de l'exemple 1 de l'article.
- **Vous creusez** : chaque section du carnet sépare ce qui est **mesuré** dans une cellule, ce qui est **cité** d'une source, et ce qui reste **ouvert**. Le carnet ne sépare jamais ces trois catégories.
- **Vous cherchez la recherche** : la section « Pour aller plus loin » dit ce que le carnet a établi, ce qu'il a seulement cité, et ce qu'il laisse ouvert.

## Parcours principal — Licence avancée et Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Résidu fractionnaire — le théorème 3.2 et le calcul de $\int \frac{dz}{(z^2+a^2)^m}$](Mathematiques-01-Residu-Fractionnaire-Python.ipynb) | Le théorème des résidus classique, puis la notion qui le généralise : le pseudo-résidu d'un point de branche, où la dérivée est d'ordre fractionnaire et où la borne inférieure n'est plus une constante d'intégration indifférente. L'outil numérique est construit et **contrôlé par une voie qui ne partage pas son code** — l'inversion de la transformée de Laplace. L'application est l'exemple 1 de l'article : la forme fermée est reconstituée à partir d'un lemme de l'article, puis comparée à la quadrature ; la route numérique, elle, converge vers l'intégrale quand le contour grandit, avec un ordre mesuré. Deux contre-témoins disent où la méthode s'arrête : la divergence logarithmique à $m=\tfrac12$, et la dépendance de la valeur à la forme du contour — que le cas classique, lui, ne connaît pas. | Licence avancée : intégration complexe, fonctions gamma, dérivation fractionnaire. Outil : `mpmath`. | La Reconstruction de la forme fermée par le lemme 4.1, et la comparaison classique / fractionnaire. |

## Sous-série LINEAR — l'algèbre linéaire d'Axler en marches Lean

Hébergée ici depuis le délestage de `SymbolicAI/Lean`
([#29533](https://github.com/jsboige/CoursIA/issues/29533)), la sous-série
[LINEAR](AlgebreLineaire/README.md) transpose *Linear Algebra Done Right*
(Sheldon Axler, 4e éd.) en **marches `.lean`** et en carnets natifs Lean 4 exécutés
dans WSL : le lac [`linear_lean`](AlgebreLineaire/linear_lean/README.md) porte les
énoncés — les marches encore ouvertes y sont documentées comme sorry-cibles et
comptées par la baseline CI du lac — et les carnets les lisent dans l'ordre.

| # | Notebook | Ce qu'on y apprend | Public |
|---|---|---|---|
| 01 | [Espaces vectoriels et dimension finie](AlgebreLineaire/LINEAR-01-Espaces-Vectoriels-Lean.ipynb) | Sommes directes, bases, dimension finie, critères de bonne taille, Grassmann (Axler ch. 1-2) | Licence / Master |
| 02 | [Applications linéaires](AlgebreLineaire/LINEAR-02-Applications-Lineaires-Lean.ipynb) | Noyau, image, théorème du rang, isomorphismes (Axler ch. 3) | Licence / Master |

Le capstone qui referme l'ascension, `Lean-11c-Escalier-Algebre-Lineaire`,
reste dans la série [SymbolicAI/Lean](../../SymbolicAI/Lean/README.md).

## La méthode — le contrat du carnet

Le carnet suit le contrat en cinq points, hérité du hub :

- **Modèle** — il énonce ce qu'il calcule et à quelles hypothèses : contour fermé simple, singularités isolées, coupures rectilignes.
- **Calcul** — il implémente l'algorithme, et il écrit pourquoi ses choix numériques sont ceux-là : le choix de l'ordre entier de la dérivée, et la substitution qui regularise l'intégrale.
- **Contrôle indépendant** — la dérivée de Riemann–Liouville est contrôlée par l'inversion de la transformée de Laplace ; la forme fermée, par la quadrature ; la formule fermée elle-même, par le lemme de l'article.
- **Contre-témoin** — deux cas où le contrôle doit échouer : la borne du domaine, et le contour de rayon différent.
- **Statut** — chaque énoncé est marqué **mesuré**, **cité** ou **ouvert**.

Une règle s'y ajoute, et elle est propre à ce dossier : **le résultat d'un autre n'est pas redit comme un acquis**. Le théorème 3.2 est *affirmé* par ses auteurs ; le carnet vérifie la chaîne de calcul qu'il décrit et documente ses limites, sans trancher la validité du théorème lui-même.

## Les exercices du carnet

- La dérivée entière par la formule de Riemann–Liouville, et l'indépendance de la borne inférieure.
- Le résidu usuel d'un pôle d'ordre $n$, et sa coïncidence avec le pseudo-résidu de la formule (3.1).
- La forme fermée de l'exemple 1, sur une grille de couples $(a,m)$.
- Le contrôle complet de cette forme fermée, avec refus hors domaine.

Les cellules d'exercice s'exécutent sans erreur tant qu'elles ne sont pas complétées ; elles affichent alors « a completer » au lieu d'échouer.

## Installation — pratique, tous niveaux

Le carnet tourne sur le noyau `python3`, sans GPU. Le calcul repose sur `mpmath`, en précision arbitraire, et sur la bibliothèque standard.

```bash
python -m pip install jupyterlab ipykernel mpmath
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-01-Residu-Fractionnaire-Python.ipynb
```

Le carnet est livré **avec ses sorties**, obtenues par exécution de bout en bout. Aucun tirage aléatoire n'y entre.

## Pour aller plus loin — Recherche

**Établi dans le carnet.** La dérivée de Riemann–Liouville, dans ses deux régimes : l'ordre entier, indépendant de la borne, et l'ordre fractionnaire, qui en dépend. Sa concordance avec l'inversion de Laplace. Le pseudo-résidu de la formule (3.1), et sa réduction au résidu classique lorsque l'ordre est entier. La valeur de l'intégrale de l'exemple 1 par la route numérique, et sa convergence vers la quadrature. La reconstitution de la forme fermée à partir du lemme 4.1 de l'article.

**Cité, non établi.** L'énoncé du théorème 3.2 lui-même, et sa validité pour un ordre $\nu$ complexe. Le lemme 4.2 de l'article. L'exemple 2 de l'article, qui calcule une intégrale à clé par un point de branche d'ordre non entier.

**Ouvert.** Le carnet ne dit rien du comportement de la dérivée fractionnaire pour une fonction à plusieurs points de branche, ni de la stabilité numérique du pseudo-résidu quand l'ordre $\nu$ devient grand — la dérivée entière que la formule prend alors pour dérivée fractionnaire devient coûteuse, et rien ici ne mesure ce coût.

## Ressources

- I. Zaytsev & C. Fernandez, « A fractional residue theorem and its applications in calculating real integrals », *Bull. London Math. Soc.* (2026), e70351, doi 10.1112/blms.70351 — article archivé dans le gisement partagé : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Analysis\`.
- Séminaire de présentation de l'auteur (50 min), <https://www.youtube.com/watch?v=2js299Y1CcE> — transcription horodatée archivée dans le même gisement ; le carnet cite les passages par horodatage, sous la forme `[mm:ss]`.
- La bibliothèque `mpmath`, et son inversion numérique de la transformée de Laplace, qui fournit le contrôle indépendant du carnet.

## Liens avec les autres séries

- **SymPy** porte le calcul exact en.symbolique ; ce dossier ne l'enseigne pas, il part du résultat analytique et le vérifie numériquement.
- **Physique / Intégrales** porte la même discipline appliquée à des intégrales de Feynman : plusieurs voies de calcul, et un contrôle qui doit savoir échouer.

[↑ Sciences et calcul](../README.md) · [Carnets du dépôt](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
