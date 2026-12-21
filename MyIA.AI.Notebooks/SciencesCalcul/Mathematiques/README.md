---
pagetitle: "Mathématiques — le résidu fractionnaire, la série de Ramanujan pour 1/π et l'algèbre linéaire d'Axler"
---

[↑ Sciences et calcul](../README.md)

# Mathématiques — du calcul d’un exemple à la preuve

Deux chemins sont possibles. Pour apprendre à manipuler des objets mathématiques, partez de la divisibilité, des espaces vectoriels ou d’une figure. Pour suivre l’élaboration d’un résultat avancé, ouvrez les deux études d’analyse présentées ensuite. Elles confrontent une formule, une dérivation et une vérification numérique. Les sous-séries proposent des progressions plus longues, avec des étapes de calcul en Python et des développements formels en Lean.

Ce dossier ouvre l'entrée **Mathématiques** du hub *Sciences et calcul* : la première chose qu'il installe n'est ni un outil, ni une technique de récurrence, mais une **notion** — le **résidu fractionnaire**, c'est-à-dire le résidu que l'on attache à un *point de branche*, une singularité qui n'est pas un pôle.

Le premier carnet s'en sert pour une question très concrète : calculer $\int_{-\infty}^{\infty}\dfrac{dx}{(x^2+a^2)^m}$ par une méthode qui ne fait appel ni à la récurrence de Wallis, ni à la trigonométrie. La réponse tient dans une dérivée d'ordre fractionnaire, évaluée numériquement, dont le point de départ est un point du contour — et non un calcul que l'on peut refaire à la main de mémoire.

Le second carnet change de registre : il prend une formule publiée par Ramanujan en 1914 pour $1/\pi$ et mesure ce qu'elle promet. Huit chiffres par terme, vérifiés point par point ; la provenance du $9801$ retrouvée par la théorie des modules elliptiques, sans recopier la preuve de l'article ; et un contre-témoin qui dit où la formule s'arrête — en `float64`, elle n'ajoute plus rien après deux termes. Là encore, chaque énoncé est marqué **mesuré**, **cité** ou **ouvert**, et le carnet documente une erreur de sa propre rédaction que le calcul a démentie.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue entrée dans le sujet, approfondissements et recherche.

- **Vous découvrez** : le carnet [Résidu fractionnaire](Mathematiques-01-Residu-Fractionnaire-Python.ipynb) se lit de bout en bout. Il part du théorème des résidus classique, construit la dérivée de Riemann–Liouville dont l'outil a besoin, énonce le théorème 3.2, et l'applique à l'intégrale de l'exemple 1 de l'article. Le carnet [série de Ramanujan](Mathematiques-02-Ramanujan-Series-Pi-Python.ipynb) · [jumeau C#](Mathematiques-02-Ramanujan-Series-Pi-CSharp.ipynb) se lit ensuite, sans dépendre du premier : il part de la formule, la mesure, puis remonte à la constante $9801$.
- **Vous creusez** : chaque section d'un carnet sépare ce qui est **mesuré** dans une cellule, ce qui est **cité** d'une source, et ce qui reste **ouvert**. Les carnets ne séparent jamais ces trois catégories.
- **Vous cherchez la recherche** : la section « Pour aller plus loin » dit ce que chaque carnet a établi, ce qu'il a seulement cité, et ce qu'il laisse ouvert.

Les dossiers de géométrie, d’algèbre linéaire et de théorie de Galois ont rejoint ce parcours pour rendre accessibles les objets étudiés indépendamment du choix d’un assistant de preuve. Les branches sont à des stades différents. On dispose d’une entrée suivie vers la correspondance de Galois, d’applications avancées en algèbre linéaire et de problèmes d’analyse autonomes. La [carte des théories](../README.md) indique les marches intermédiaires qui restent à construire. On peut donc choisir un sujet dès maintenant sans supposer qu’une progression linéaire relie tous les dossiers.

### Construire les objets dont les théorèmes parlent

| Question | Première construction | Ce qu’on y apprend |
|---|---|---|
| Comment prouver qu’une division est possible ? | [Algorithme d’Euclide](Nombres/NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb) | Passer des restes successifs au PGCD et à un certificat arithmétique. La suite sur [l’approximation diophantienne](Nombres/NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python.ipynb) étudie ce que signifie approcher un réel par des rationnels. |
| Quelles coordonnées choisir ? | [Espaces vectoriels](AlgebreLineaire/LINEAR-01-Espaces-Vectoriels-Lean.ipynb), puis [applications linéaires](AlgebreLineaire/LINEAR-02-Applications-Lineaires-Lean.ipynb) | Construire une base, décrire noyau et image, puis distinguer ce qui change avec les coordonnées de ce qui appartient à l’application. |
| Quand une figure devient-elle une démonstration ? | [De la figure aux équations](Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) | Traduire les contraintes, [retrouver une preuve](Geometry/Geometry-02-From-Equation-To-Proof-Python.ipynb) et contrôler les cas dégénérés au [passage au formalisme](Geometry/Geometry-05-Pont-Formel-Python.ipynb). |
| Que reste-t-il fixe lorsque l’on permute les racines ? | [Polynômes et automorphismes](Galois/GALOIS-01-Polynomes-Racines-Automorphismes-Python.ipynb) | Distinguer une permutation arbitraire d’une symétrie qui préserve les relations algébriques, puis relier les [corps intermédiaires](Galois/GALOIS-02-Correspondance-Galois-Extensions-Intermediaires-Python.ipynb) aux sous-groupes. |

Ces parcours se croisent. Une extension de corps est aussi un espace vectoriel. La notion de dimension apprise en [algèbre linéaire](AlgebreLineaire/README.md) fournit le degré qui réapparaît dans [la correspondance de Galois](Galois/README.md). De même, une équation de [géométrie](Geometry/README.md) n’a de sens qu’avec les conditions qui ont permis de choisir le repère et d’effectuer les divisions.

## Parcours principal — Licence avancée et Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Résidu fractionnaire — le théorème 3.2 et le calcul de $\int \frac{dz}{(z^2+a^2)^m}$](Mathematiques-01-Residu-Fractionnaire-Python.ipynb) | Le théorème des résidus classique, puis la notion qui le généralise : le pseudo-résidu d'un point de branche, où la dérivée est d'ordre fractionnaire et où la borne inférieure n'est plus une constante d'intégration indifférente. L'outil numérique est construit et **contrôlé par une voie qui ne partage pas son code** — l'inversion de la transformée de Laplace. L'application est l'exemple 1 de l'article : la forme fermée est reconstituée à partir d'un lemme de l'article, puis comparée à la quadrature ; la route numérique, elle, converge vers l'intégrale quand le contour grandit, avec un ordre mesuré. Deux contre-témoins disent où la méthode s'arrête : la divergence logarithmique à $m=\tfrac12$, et la dépendance de la valeur à la forme du contour — que le cas classique, lui, ne connaît pas. | Licence avancée : intégration complexe, fonctions gamma, dérivation fractionnaire. Outil : `mpmath`. | La Reconstruction de la forme fermée par le lemme 4.1, et la comparaison classique / fractionnaire. |
| 02 | [La série de Ramanujan pour $1/\pi$ — d'où vient le $9801$](Mathematiques-02-Ramanujan-Series-Pi-Python.ipynb) | La formule de 1914 : $1/\pi = \frac{2\sqrt2}{9801}\sum_n (26390n+1103)\frac{(4n)!}{(n!)^4 396^{4n}}$. Le carnet **mesure** ce qu'elle promet — huit chiffres par terme, point par point — puis la démonte : en `float64`, l'erreur ne décroît plus après deux termes, parce que l'arithmétique plafonne avant la formule. Il retrouve ensuite la provenance du $9801$ sans recopier la preuve : le module singulier $k_{58}$ tel que $K'/K=\sqrt{58}$ donne $4kk'^2/(1+k^2)^2 = 1/9801$ à cinquante-trois chiffres significatifs, et l'invariant $g_{58}$ vérifie $g^{12}+g^{-12} = 19602 = 2\times9801$. Trois contre-témoins de méthode : la convention `ellipk(m)` qui attend $m=k^2$, la relation de Legendre qui ne tombe juste qu'avec la bonne convention, et la série de Leibniz, dont l'erreur en $1/N$ demanderait $1{,}5\times10^{16}$ termes pour la précision que Ramanujan atteint en deux. | Licence / Master : intégrales elliptiques, séries hypergéométriques, précision arbitraire. Outil : `mpmath`. | L'architecture de la preuve en six étapes (citée, non reproduite), et la correction d'une erreur de rédaction par la mesure. |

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

## Approfondissements — de la formule au programme de recherche

Dans l’étude de Ramanujan, ajouter un terme et regarder combien de chiffres de π se stabilisent donne une première prise sur la convergence. Cela n’explique encore ni l’identité ni les constantes de la formule. L’itinéraire sur [les formes modulaires et les opérateurs de Hecke](Langlands/01-formes-modulaires-sl2z-hecke.ipynb) introduit des objets qui permettent d’aborder ce genre de question structurelle. Les études de [Langlands](Langlands/README.md) se lisent avec les prérequis indiqués par thème.

Le parcours [Riemann](Riemann200/README.md) permet une autre remontée. Depuis [la fonction zêta](Riemann200/01-zeta-1859.ipynb), on peut revenir vers les séries et les intégrales qui la définissent, ou avancer vers les liens entre ses zéros et la répartition des nombres premiers. Pour consolider le vocabulaire arithmétique, revenez aux [nombres](Nombres/README.md). Un calcul sur un domaine fini enseigne à tester un énoncé. Pour en faire une preuve générale, il faut pouvoir justifier le passage à toutes les valeurs concernées.

La question « comment employer l’assistant de preuve ? » relève du [cours Lean](../../SymbolicAI/Lean/README.md). Ici, les bibliothèques et les carnets formels accompagnent une question mathématique. Consultez le statut de chaque énoncé. Une signature consultable peut encore comporter une obligation de preuve ouverte.

## La méthode — le contrat du carnet

Le carnet suit le contrat en cinq points, hérité du hub :

- **Modèle** — il énonce ce qu'il calcule et à quelles hypothèses : contour fermé simple, singularités isolées, coupures rectilignes.
- **Calcul** — il implémente l'algorithme, et il écrit pourquoi ses choix numériques sont ceux-là : le choix de l'ordre entier de la dérivée, et la substitution qui regularise l'intégrale.
- **Contrôle indépendant** — la dérivée de Riemann–Liouville est contrôlée par l'inversion de la transformée de Laplace ; la forme fermée, par la quadrature ; la formule fermée elle-même, par le lemme de l'article.
- **Contre-témoin** — deux cas où le contrôle doit échouer : la borne du domaine, et le contour de rayon différent.
- **Statut** — chaque énoncé est marqué **mesuré**, **cité** ou **ouvert**.

Une règle s'y ajoute, et elle est propre à ce dossier : **le résultat d'un autre n'est pas redit comme un acquis**. Le théorème 3.2 est *affirmé* par ses auteurs ; le carnet vérifie la chaîne de calcul qu'il décrit et documente ses limites, sans trancher la validité du théorème lui-même.

## Les exercices des carnets

Carnet 01 — résidu fractionnaire :

- La dérivée entière par la formule de Riemann–Liouville, et l'indépendance de la borne inférieure.
- Le résidu usuel d'un pôle d'ordre $n$, et sa coïncidence avec le pseudo-résidu de la formule (3.1).
- La forme fermée de l'exemple 1, sur une grille de couples $(a,m)$.
- Le contrôle complet de cette forme fermée, avec refus hors domaine.

Carnet 02 — série de Ramanujan :

- Le rapport $t_{n+1}/t_n$ des termes consécutifs, et sa limite $1/9801^2$.
- L'invariant $g(k) = (k'^2/(2k))^{1/12}$ sur trois modules, puis le piège de convention de `ellipk`.
- La reproduction du piège sur $k = 0{,}5$, où `ellipk(0.5)` ne vaut pas `ellipk(0.25)`.

Les cellules d'exercice s'exécutent sans erreur tant qu'elles ne sont pas complétées ; elles affichent alors « a completer » au lieu d'échouer.

## Installation — pratique, tous niveaux

Les carnets tournent sur le noyau `python3`, sans GPU. Le calcul repose sur `mpmath`, en précision arbitraire, et sur la bibliothèque standard.

```bash
python -m pip install jupyterlab ipykernel mpmath
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-01-Residu-Fractionnaire-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-02-Ramanujan-Series-Pi-Python.ipynb
```

Les carnets sont livrés **avec leurs sorties**, obtenues par exécution de bout en bout. Aucun tirage aléatoire n'y entre.

## Pour aller plus loin — Recherche

**Carnet 01, établi.** La dérivée de Riemann–Liouville, dans ses deux régimes : l'ordre entier, indépendant de la borne, et l'ordre fractionnaire, qui en dépend. Sa concordance avec l'inversion de Laplace. Le pseudo-résidu de la formule (3.1), et sa réduction au résidu classique lorsque l'ordre est entier. La valeur de l'intégrale de l'exemple 1 par la route numérique, et sa convergence vers la quadrature. La reconstitution de la forme fermée à partir du lemme 4.1 de l'article.

**Carnet 01, cité.** L'énoncé du théorème 3.2 lui-même, et sa validité pour un ordre $\nu$ complexe. Le lemme 4.2 de l'article. L'exemple 2 de l'article, qui calcule une intégrale à clé par un point de branche d'ordre non entier.

**Carnet 01, ouvert.** Le carnet ne dit rien du comportement de la dérivée fractionnaire pour une fonction à plusieurs points de branche, ni de la stabilité numérique du pseudo-résidu quand l'ordre $\nu$ devient grand — la dérivée entière que la formule prend alors pour dérivée fractionnaire devient coûteuse, et rien ici ne mesure ce coût.

**Carnet 02, établi.** La vitesse de la série, mesurée point par point : 8,04 chiffres par terme, avant que la précision de travail ne plafonne. Le contre-témoin `float64`, où l'erreur tombe à zéro dès le troisième terme. Le module singulier $k_{58}$ retrouvé par bissection, et $x_{58} = 1/9801$ à cinquante-trois chiffres significatifs. Le plancher de cet écart, mesuré : il vient de l'évaluation de $K'$ près de $m = 1$ — l'arrondi de $1 - k^2$, amplifié par $dK'/dm \approx 1/(2k^2)$ — et non de l'arrondi final de la précision de travail. L'identité $g_{58}^{12} + g_{58}^{-12} = 19602$, et $g_{58}^{12}$ comme petite racine de $u^2 - 19602u + 1 = 0$. La relation de Legendre, le lemme 2.15 et les trois coïncidences arithmétiques, toutes mesurées. La comparaison avec Leibniz, dont l'erreur en $1/N$ demanderait $1{,}5\times10^{16}$ termes pour la précision que Ramanujan atteint en deux.

**Carnet 02, cité.** L'énoncé de la formule et son attribution à Ramanujan (1914). La définition des valeurs singulières $k_N$, et l'identité $x_{58} = 1/9801$ comme théorème. L'architecture de la preuve : séries hypergéométriques, sommes de réseau de Zucker–Robertson, formule du nombre de classes de Dirichlet. La forme close de $k_{58}$ et l'expression de $g_{58}$ comme produit infini.

**Carnet 02, ouvert.** Pourquoi $\sqrt{58}$ intervient, et pourquoi $x_{58}$ s'écrit ainsi — le carnet constate, il ne démontre pas. Le comportement de la série à une précision de travail plus grande, que la mesure actuelle ne sépare pas de la limite de `mpmath`.

## Ressources

- I. Zaytsev & C. Fernandez, « A fractional residue theorem and its applications in calculating real integrals », *Bull. London Math. Soc.* (2026), e70351, doi 10.1112/blms.70351 — article archivé dans le gisement partagé : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Analysis\`.
- Séminaire de présentation de l'auteur (50 min), <https://www.youtube.com/watch?v=2js299Y1CcE> — transcription horodatée archivée dans le même gisement ; le carnet cite les passages par horodatage, sous la forme `[mm:ss]`.
- La bibliothèque `mpmath`, et son inversion numérique de la transformée de Laplace, qui fournit le contrôle indépendant du carnet.
- T. P. Ern & D. W. Wangsa, « A Proof of Ramanujan's Classic $\pi$ Formula », arXiv:2411.15803v4 (2026), CC BY 4.0 — article archivé dans le gisement partagé : `G:\Mon Drive\MyIA\IA\Bibliographie IA\NumberTheory\2024 - Ern & Wangsa - A Proof of Ramanujan's Classic pi Formula (arXiv 2411.15803v4, preprint).pdf`. C'est la source de tout ce que le carnet 02 marque **cité**.
- S. Ramanujan, « Modular equations and approximations to $\pi$ », *Quart. J. Math.* 45 (1914), p. 350–372 — **cité à travers l'article d'Ern & Wangsa, non lu directement** ; la copie de 1914 n'est pas dans le gisement.
- La bibliothèque `mpmath`, dont la convention `ellipk(m)` (paramètre $m = k^2$) est elle-même un objet d'étude du carnet 02.

## Liens avec les autres séries

- **SymPy** porte le calcul exact en.symbolique ; ce dossier ne l'enseigne pas, il part du résultat analytique et le vérifie numériquement.
- **Physique / Intégrales** porte la même discipline appliquée à des intégrales de Feynman : plusieurs voies de calcul, et un contrôle qui doit savoir échouer.

[↑ Sciences et calcul](../README.md) · [Carnets du dépôt](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md)
