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

Le capstone qui referme l'ascension, `Lean-11c-Escalier-Algebre-Lineaire-Lean`,
reste dans la série [SymbolicAI/Lean](../../SymbolicAI/Lean/README.md).

## Sous-série GEODIFF — la géométrie différentielle lue dans l'amont Lean

Ouverte par le Pli 3 de l'EPIC Origami [#18205](https://github.com/jsboige/CoursIA/issues/18205)
(issue [#35947](https://github.com/jsboige/CoursIA/issues/35947)), la sous-série
[GEODIFF](GeometrieDifferentielle/README.md) lit deux pièces de la géométrie différentielle dans un
**amont Lean** — [`qinz1yang/differential-geometry`](https://github.com/qinz1yang/differential-geometry),
épinglé sur le tag `v0.1.3`, licence Apache-2.0 — et les **mesure** avant de les commenter : la
mathématique d'abord, le calcul à la main ensuite, un contre-témoin qui doit échouer quand on retire
une hypothèse, puis l'énoncé formel lu mot à mot et confronté à son manuel. L'amont reste une
**dépendance** : le lac `differential_lean` ne bouge pas et **aucune source amont n'est recopiée**.

| # | Notebook | Ce qu'on y apprend | Public |
|---|---|---|---|
| 01 | [Cohomologie de de Rham — une forme fermée qui n'est pas exacte](GeometrieDifferentielle/GEODIFF-01-Cohomologie-DeRham-Lean-Python.ipynb) | La forme d'angle sur le plan privé de l'origine : fermée, exacte sur le plan fendu, **pas** exacte sur le plan épointé — l'intégrale le long d'un lacet vaut $2\pi$ fois le nombre de tours, mesuré par deux routes indépendantes. Puis l'énoncé amont lu mot à mot : `isClosed`, `isExact`, `exact_closed`, le lemme de Poincaré local, le lemme global sous l'hypothèse de connexité simple, et le complexe de de Rham avec son image réciproque | Licence avancée / Master : intégration, formes différentielles, topologie algébrique. Outil : Python standard |
| 02 | [Lemme de Morse — la forme quadratique lue au point critique](GeometrieDifferentielle/GEODIFF-02-Lemme-De-Morse-Lean-Python.ipynb) | La hauteur sur un tore debout : quatre points critiques non dégénérés, d'indices $2$, $1$, $0$, $1$ ; le polynôme de Morse et la relation $n_0 - n_1 + n_2 = 0$. Puis une carte **écrite** sur la sphère où la hauteur est exactement $1 - r^2/2$. Puis l'énoncé amont lu mot à mot : `exists_quadratic_chart_of_isLocalMin`, `exists_quadratic_chart_of_isLocalMax`, `morse_lemma`, et l'indice par la signature négative de la hessienne | Licence avancée / Master : matrices symétriques, valeurs propres, coordonnées locales. Outil : Python standard |

Le [témoin Lean](GeometrieDifferentielle/README.md#le-témoin-lean) dit ce qui a été compilé (deux
builds bornés, les modules amont élaborés, huit `#print axioms` sans `sorryAx`) et ce qui ne l'a
**pas** été : la fermeture d'imports de la conjecture de Poincaré n'est jamais construite.

## La carte des théories — ce que contient le dossier, mesuré

Le parcours principal ci-dessus, la sous-série LINEAR et la sous-série GEODIFF ne sont qu'une part du dossier. `Mathematiques` est la destination des sous-séries mathématiques délestées de [SymbolicAI/Lean](../../SymbolicAI/Lean/README.md) (EPIC [#30001](https://github.com/jsboige/CoursIA/issues/30001), délestage [#29533](https://github.com/jsboige/CoursIA/issues/29533)) : **huit sous-séries ont leur ligne dans le tableau ci-dessous**, une par sous-dossier. Cinq y sont descendues de `SymbolicAI/Lean` par le délestage #29533 ; `Nombres` y est née pour occuper un palier vide ([#31296](https://github.com/jsboige/CoursIA/issues/31296)) ; `Analyse` y est ouverte pour les parents Python de la série Analyse, écrits directement à destination ; `GeometrieDifferentielle` y est ouverte par le Pli 3 de l'EPIC Origami ([#35947](https://github.com/jsboige/CoursIA/issues/35947)). Les escaliers par palier — P0 à P3, prérequis, carnets existants placés, paliers vides — sont dans la [carte des théories du hub](../README.md#carte-des-théories) ; cette section donne le compte par répertoire et l'état mesuré de chacun.

**Le tableau ci-dessous est incomplet, et la mesure le dit.** L'organe de recensement trouve sur le disque **onze** répertoires de sous-série : à côté des huit lignes ci-dessous, `Serre100`, `Grothendieck` et `Noeuds` en sont trois autres, descendus sans que leur ligne ait été ajoutée ici. L'ouverture de `GeometrieDifferentielle` n'inscrit ici que sa propre ligne et laisse à la lane qui a descendu ces trois-là le soin d'inscrire les leurs — l'écart est signalé, pas comblé.

### Une théorie par répertoire

| Répertoire | Classe (EPIC #30001) | Titre du README de la sous-série | Carnets |
|---|---|---|---:|
| [AlgebreLineaire](AlgebreLineaire/README.md) | théorie | Sous-série LINEAR — l'algèbre linéaire d'Axler en marches Lean | 3 |
| [Analyse](Analyse/README.md) | théorie | Analyse — le théorème des résidus et les intégrales de contour | 51 |
| [Galois](Galois/README.md) | théorie | GALOIS — le problème inverse de Galois, M₂₃ refermé | 5 |
| [GeometrieDifferentielle](GeometrieDifferentielle/README.md) | théorie | GEODIFF — géométrie différentielle : de Rham et Morse, lus dans l'amont Lean | 2 |
| [Geometry](Geometry/README.md) | théorie | Série Geometry — la preuve automatique en géométrie, de la figure à la preuve | 17 |
| [Nombres](Nombres/README.md) | théorie | Nombres — la branche élémentaire de la théorie des nombres | 4 |
| [Langlands](Langlands/README.md) | série hommage — parcours transversal | Langlands — formes modulaires et ponts | 13 |
| [Riemann200](Riemann200/README.md) | série hommage — parcours transversal | Riemann 200 — Distillations | 34 |

La colonne « Carnets » est le compte mesuré le 2026-12-30 par l'organe ci-dessous ; elle remplace des comptes plus anciens, pris avant la descente de `Analyse`, `Grothendieck`, `Noeuds` et `Serre100`. La colonne « Classe » suit l'EPIC : son chantier 4 nomme Serre100, Riemann200 et Langlands comme séries hommages, destinées à devenir des parcours transverses ; les autres répertoires portent une théorie. La colonne « Titre » recopie la première ligne du README de chaque sous-série. Chaque fichier `.ipynb` directement dans le répertoire compte pour un, jumeaux d'une même leçon compris (Python, C#, Lean, Rust).

### Mesure d'équilibre des sous-séries

Mesure du 2026-12-30 (UTC), reproduite à l'identique le 2026-12-31 (UTC), produite par l'organe de recensement [`check_subseries_descent.py`](../../../scripts/notebook_tools/check_subseries_descent.py) (lecture seule) : **250 carnets** — 3 à la racine et **247 dans les onze sous-séries** que l'organe trouve sur le disque. Sur ces onze effectifs, la moyenne vaut **22,45**, l'écart-type de population **22,18** et l'étendue **74** (Serre100 : 76 carnets ; GeometrieDifferentielle : 2). La racine est hors de cette distribution.

**Cette mesure remplace celle du 2026-12-22** (55 carnets, six sous-séries, moyenne 8,67), qui datait de l'état du dossier avant la descente de `Analyse`, `Grothendieck`, `Noeuds` et `Serre100`. Ses chiffres ne valent plus rien ; ceux de la section suivante sont datés et reproductibles.

Le déséquilibre que l'EPIC #30001 veut corriger n'est donc pas fermé. Serre100 pèse à elle seule 76 des 250 carnets du dossier — environ trois carnets sur dix, plus que les sept plus petites sous-séries réunies — et deux issues ouvertes lui sont encore consacrées — [#29835](https://github.com/jsboige/CoursIA/issues/29835) (« Serre100 : partitions et identités de Rogers–Ramanujan formalisées ») et [#29827](https://github.com/jsboige/CoursIA/issues/29827) (« Serre100 : de la borne de Deligne à la formalisation Ramanujan–Petersson »). À l'autre bout, `GeometrieDifferentielle` entre avec 2 carnets et `AlgebreLineaire` en compte 3 : l'étendue de 74 carnets est la mesure de cet écart.

### État mesuré de chaque répertoire

Table rendue par l'organe (`--markdown`, sortie verbatim) sur ce README publié, à la même révision. Une sous-série est dite finie quand aucune dimension ne lui manque : **0 sur 11**. Colonnes :

- `Marche` : nombre de liens de ce README vers la sous-série ;
- `Descente` : nombre de carnets de la racine qui lient la sous-série ;
- `Remontee` : le dernier carnet de la sous-série revient-il vers le README ou un carnet de la racine ;
- `Capstone` : un carnet de la série, hors de la sous-série et dont le nom contient `Capstone`, en cite-t-il un — sinon le carnet extérieur qui en cite le plus (« max 1/20 ») ;
- `Accretions en racine` : `n/a`, aucun de ces répertoires ne porte la numérotation d'un carnet de racine ;
- `Ledger` : lignes du registre de renommage dont la cible est sous la sous-série ;
- `Traductions` : mémoires de traduction qui citent encore un ancien nom de fichier ;
- `Manques` : dimensions non tenues.

L'organe est **consultatif** : il ne lit que les cellules markdown des carnets.

**MyIA.AI.Notebooks/SciencesCalcul/Mathematiques** — 0/11 sous-series finies

| Sous-serie | Carnets | README | Marche | Descente | Remontee | Capstone | Accretions en racine | Ledger | Traductions | Manques |
|---|---|---|---|---|---|---|---|---|---|---|
| AlgebreLineaire | 3 | oui | 5 | 0 | non | non | n/a | 2 | 0 | descente, remontee, capstone |
| Analyse | 51 | oui | 1 | 0 | non | non (max 1/51) | n/a | 50 | 0 | descente, remontee, capstone |
| Galois | 5 | oui | 1 | 0 | non | non (max 1/5) | n/a | 5 | 0 | descente, remontee, capstone |
| GeometrieDifferentielle | 2 | oui | 5 | 0 | non | non | n/a | 0 | 0 | descente, remontee, capstone |
| Geometry | 17 | oui | 1 | 0 | non | non | n/a | 14 | 0 | descente, remontee, capstone |
| Grothendieck | 25 | oui | 0 | 0 | non | non (max 1/25) | n/a | 21 | 0 | marche, descente, remontee, capstone |
| Langlands | 13 | oui | 1 | 0 | non | non (max 1/13) | n/a | 16 | 1 | descente, remontee, capstone, traductions |
| Noeuds | 17 | oui | 0 | 0 | non | non | n/a | 14 | 0 | marche, descente, remontee, capstone |
| Nombres | 4 | oui | 1 | 0 | non | non | n/a | 0 | 0 | descente, remontee, capstone |
| Riemann200 | 34 | oui | 1 | 0 | non | non (max 2/34) | n/a | 18 | 0 | descente, remontee, capstone |
| Serre100 | 76 | oui | 0 | 0 | non | non (max 3/76) | n/a | 38 | 2 | marche, descente, remontee, capstone, traductions |

Ce qui reste mesuré après cette carte : aucun carnet de la racine ne descend vers une sous-série (`Descente` = 0), aucun dernier carnet ne remonte vers la racine (`Remontee` = non), et aucun carnet nommé `Capstone` n'en cite une (`Capstone` = non). Ces trois manques se lèvent dans les carnets, pas dans ce README. `Marche` vaut 5 pour `GeometrieDifferentielle` — les cinq liens de ce README vers la sous-série — et 0 pour `Grothendieck`, `Noeuds` et `Serre100`, qui ont bien un répertoire et un README mais aucune ligne dans le tableau « Une théorie par répertoire ».

### Reproduire la mesure

Depuis la racine du clone, à la révision citée ci-dessus :

```bash
python scripts/notebook_tools/check_subseries_descent.py --root MyIA.AI.Notebooks/SciencesCalcul/Mathematiques --markdown
python scripts/notebook_tools/check_subseries_descent.py --root MyIA.AI.Notebooks/SciencesCalcul/Mathematiques --json |
python -c 'import json, statistics as st, sys
d = json.load(sys.stdin)
assert not d["illisibles"]
r = d["roots"][0]
x = [s["carnets"] for s in r["sous_series"]]
print(sum(x) + r["racine_carnets"], "carnets dont", r["racine_carnets"], "a la racine")
print("moyenne", st.mean(x), "ecart-type", st.pstdev(x), "etendue", max(x) - min(x))'
```

## Approfondissements — de la formule au programme de recherche

Dans l’étude de Ramanujan, ajouter un terme et regarder combien de chiffres de π se stabilisent donne une première prise sur la convergence. Cela n’explique encore ni l’identité ni les constantes de la formule. L’itinéraire sur [les formes modulaires et les opérateurs de Hecke](Langlands/LANGLANDS-01-formes-modulaires-sl2z-hecke-Python.ipynb) introduit des objets qui permettent d’aborder ce genre de question structurelle. Les études de [Langlands](Langlands/README.md) se lisent avec les prérequis indiqués par thème.

Le parcours [Riemann](Riemann200/README.md) permet une autre remontée. Depuis [la fonction zêta](Riemann200/01-zeta-1859.ipynb), on peut revenir vers les séries et les intégrales qui la définissent, ou avancer vers les liens entre ses zéros et la répartition des nombres premiers. Pour consolider le vocabulaire arithmétique, revenez aux [nombres](Nombres/README.md). Un calcul sur un domaine fini enseigne à tester un énoncé. Pour en faire une preuve générale, il faut pouvoir justifier le passage à toutes les valeurs concernées.

La question « comment employer l’assistant de preuve ? » relève du [cours Lean](../../SymbolicAI/Lean/README.md). Ici, les bibliothèques et les carnets formels accompagnent une question mathématique. Consultez le statut de chaque énoncé. Une signature consultable peut encore comporter une obligation de preuve ouverte.

## Méthode — le contrat du carnet

Le carnet suit le contrat en cinq points, hérité du hub ([Méthode — le contrat des cinq points](../README.md#méthode--le-contrat-des-cinq-points)) :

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

Les carnets tournent sur le noyau `python3`, sans GPU. La commande ci-dessous installe les paquets des carnets Python du dossier et de ses sous-séries : `mpmath` pour la précision arbitraire, NumPy, Matplotlib, SymPy et `pypdf`.

```bash
python -m pip install jupyterlab ipykernel mpmath numpy matplotlib sympy pypdf
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-01-Residu-Fractionnaire-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Mathematiques-02-Ramanujan-Series-Pi-Python.ipynb
```

Les carnets sont livrés **avec leurs sorties**, obtenues par exécution de bout en bout. Aucun tirage aléatoire n'y entre.

## Pour aller plus loin — Recherche

**Carnet 01, établi.** La dérivée de Riemann–Liouville, dans ses deux régimes : l'ordre entier, indépendant de la borne, et l'ordre fractionnaire, qui en dépend. Sa concordance avec l'inversion de Laplace. Le pseudo-résidu de la formule (3.1), et sa réduction au résidu classique lorsque l'ordre est entier. La valeur de l'intégrale de l'exemple 1 par la route numérique, et sa convergence vers la quadrature. La reconstitution de la forme fermée à partir du lemme 4.1 de l'article.

**Carnet 01, cité.** L'énoncé du théorème 3.2 lui-même, et sa validité pour un ordre $\nu$ complexe. Le lemme 4.2 de l'article. L'exemple 2 de l'article, qui calcule une intégrale à clé par un point de branche d'ordre non entier.

**Carnet 01, ouvert.** Le carnet ne dit rien du comportement de la dérivée fractionnaire pour une fonction à plusieurs points de branche, ni de la stabilité numérique du pseudo-résidu quand l'ordre $\nu$ devient grand — la dérivée entière que la formule prend alors pour dérivée fractionnaire devient coûteuse, et rien ici ne mesure ce coût.

**Carnet 02, établi.** La vitesse de la série, mesurée point par point : 8,04 chiffres par terme, avant que la précision de travail ne plafonne. Le contre-témoin `float64`, où l'erreur tombe à zéro dès le troisième terme. Le module singulier $k_{58}$ retrouvé par bissection, et $x_{58} = 1/9801$ à cinquante-trois chiffres significatifs. Le plancher de cet écart, mesuré : il vient de l'évaluation de $K'$ près de $m = 1$ — l'arrondi de $1 - k^2$, amplifié par $dK'/dm \approx 1/(2k^2)$ — et non de l'arrondi final de la précision de travail. L'identité $g_{58}^{12} + g_{58}^{-12} = 19602$, et $g_{58}^{12}$ comme grande racine de $u^2 - 19602u + 1 = 0$. La relation de Legendre, le lemme 2.15 et les trois coïncidences arithmétiques, toutes mesurées. La comparaison avec Leibniz, dont l'erreur en $1/N$ demanderait $1{,}5\times10^{16}$ termes pour la précision que Ramanujan atteint en deux.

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
