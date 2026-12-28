# Intégrales — du triangle de Feynman aux périodes d’une courbe elliptique

[↑ Physique](../README.md)

À angle droit, deux formules donnent exactement le même résultat. À 60°, l’une se trompe d’un tiers. Si vous deviez choisir un seul angle pour vérifier votre calcul, lequel prendriez-vous ?

Cette question accompagne le calcul des intégrales qui apparaissent dans les corrections radiatives en physique des particules. On commence par un triangle à une boucle. La valeur obtenue à 60° servira de repère dans un diagramme à deux boucles, le *sunrise*. Entre deux visites à ce diagramme, une intégrale en apparence plus simple, la bulle, oblige à préciser ce qu’on veut calculer quand le résultat diverge.

Des intégrales multiples et des changements de variables suffisent pour entrer dans la série. Le premier carnet construit la représentation de Feynman sans supposer de cours préalable de théorie quantique des champs. Python permet de régler la précision du calcul. Les carnets numérotés de 01 à 04 ont chacun un jumeau C# qui n’utilise que la bibliothèque de base .NET. Selon les étapes, il calcule avec des entiers `BigInteger` à échelle fixe ou en double précision : l’occasion de repérer où le choix de l’arithmétique devient décisif.

L’enjeu est autant la méthode que le résultat. Les carnets pratiquent trois règles. Un outil se valide contre une valeur connue avant de servir : c’est la « vérité plantée ». Une constante ne se cherche que dans un ensemble déclaré à l’avance, et un échec s’écrit « pas de forme fermée identifiée ». Un contrôle doit prouver qu’il sait échouer.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le tableau suit les intégrales. Les approfondissements détaillent les contrôles.

- **Vous découvrez** le sujet en suivant le [parcours principal](#parcours-principal--licence-avancée-et-master). Gardez sous la main le résultat du triangle équilatéral.
- **Vous creusez un palier** en ouvrant les [approfondissements](#approfondissements--master). Chaque expérience y rencontre un cas où son contrôle pourrait laisser passer une erreur.
- **Vous cherchez la recherche en cours** dans [Pour aller plus loin](#pour-aller-plus-loin--recherche), de la reconnaissance d’une constante à la démonstration d’une identité.

## Parcours principal — Licence avancée et Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Triangle scalaire · [Python](Integrales-01-Triangle-Scalaire-Python.ipynb) · [C#](Integrales-01-Triangle-Scalaire-CSharp.ipynb) · [Rust](Integrales-01-Triangle-Scalaire-Rust.ipynb) | Transformer le domaine d’intégration, puis intégrer une variable à la main pour contrôler la quadrature. | Licence avancée | [Le choix des angles](#autour-de-01--choisir-un-angle) |
| 02 | Sunrise à masses égales · [Python](Integrales-02-Sunrise-Masses-Egales-Python.ipynb) · [C#](Integrales-02-Sunrise-Masses-Egales-CSharp.ipynb) · [Rust](Integrales-02-Sunrise-Masses-Egales-Rust.ipynb) | Reconnaître le triangle à moment nul et s’en servir pour retrouver un facteur deux. | Master, après 01 | [Le domaine hyperbolique](#autour-de-02--retrouver-la-moitié-manquante) |
| 03 | Bulle à deux propagateurs · [Python](Integrales-03-Bulle-Premiere-Divergence-Python.ipynb) · [C#](Integrales-03-Bulle-Premiere-Divergence-CSharp.ipynb) · [Rust](Integrales-03-Bulle-Premiere-Divergence-Rust.ipynb) | Isoler une divergence logarithmique et mesurer la dépendance de la partie finie à l’échelle de soustraction. | Master, coordonnées sphériques | [Deux sources d’écart](#autour-de-03--déplacer-la-coupure) |
| 04 | Courbe elliptique du sunrise · [Python](Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb) · [C#](Integrales-04-Sunrise-Courbe-Elliptique-CSharp.ipynb) · [Rust](Integrales-04-Sunrise-Courbe-Elliptique-Rust.ipynb) | Lire la géométrie d’une courbe dans les racines d’un polynôme et retrouver le rapport de ses périodes. | Master, après 02 ; notions sur les intégrales elliptiques | [Le carré du module](#autour-de-04--suivre-les-racines) |

## Approfondissements — Master

Le palier 01b prolonge le carnet 01 par des bornes d’erreur certifiées. Les autres approfondissements suivent des sections des carnets.

| # | Notebook | Ce qu'on y apprend | Public |
|---|---|---|---|
| 01b | [Intégrales-01b — Certifier l'intégrale triangle : arithmétique de boules](Integrales-01b-Triangle-Certification-Boules-Python.ipynb) | Le même $J$, cette fois avec un rayon d'erreur garanti. La formule des racines du carnet 01 est fausse dès le troisième chiffre en double précision près de $u = 0$, sans aucun avertissement ; une récriture exacte supprime l'annulation. La quadrature certifiée de FLINT/Arb, complétée par une borne de queue démontrée, est ensuite confrontée à la formule des trois angles de Davydychev et Delbourgo, hors de la famille isocèle comprise. Des formules fausses sont réfutées, jusqu'à un décalage de $10^{-40}$, et le carnet montre un test « contient zéro » qui ne peut pas échouer. | Master : le carnet 01. Outil : python-flint. |

### Exercices des carnets

Chaque carnet Python porte une section « Exercices » de trois énoncés, à compléter.

- **Intégrales-01** : l'inégalité de Cauchy–Schwarz et les cinématiques réalisables, les deux limites dégénérées de la famille isocèle, le protocole complet d'identification sur la constante 2.
- **Intégrales-01b** : certifier une cinématique nouvelle, mesurer ce qui limite le rayon (coupure ou précision de travail), réfuter une formule juste en un seul point.
- **Intégrales-02** : les exposants paramétriques en dimension 4, la monotonie de $I(s)$, le facteur 2 de la voie hyperbolique.
- **Intégrales-03** : la dépendance en $p^2$, la bulle en dimension 3, la forme radiale retrouvée par différences finies.
- **Intégrales-04** : la formule interne sur d'autres paramètres, la réduction à $K$ pour $s = 36$, les racines pour $s = 10^8$.

Les cellules d'exercice s'exécutent sans erreur tant qu'elles ne sont pas complétées.

### Autour de 01 — Choisir un angle

Dans cette représentation, les paramètres de Feynman sont positifs ou nuls et leur somme vaut un. Fixer $x_2$ et $x_3$ détermine donc $x_1$. La figure montre le dénominateur $\Delta$ en échelle logarithmique. Aux sommets, il s’annule. C’est là que son inverse, la fonction à intégrer, demande le plus de soin.

![Cartes du logarithme décimal de Δ sur le simplexe pour les paramètres (1, 2, 2,5) et (1, 1, 3,9).](assets/readme/triangle.png)

Sur le triangle de gauche, la quadrature directe, le passage à un rectangle et l’intégration analytique d’une variable donnent toutes trois `1.3427652838373602509494` en Python. Elles partagent la même expression de $\Delta$. Une faute dans cette expression pourrait donc survivre aux trois calculs.

Le carnet ajoute alors des contrôles d’une autre nature. La famille isocèle en fournit un. On vérifie que `clsin(2, π/2)` rend la constante de Catalan $G$. On peut alors tester sur six angles la relation suivante.

$$J(1,1,2-2\cos\psi)=2\,\mathrm{Cl}_2(\psi)/\sin\psi$$

À 90°, le membre de droite vaut $2G$ ; à 60°, il vaut $\frac{4}{\sqrt 3}\mathrm{Cl}_2(\pi/3)$. Remplacer le signe moins par un plus à gauche laisse ce test intact puisque le cosinus s’annule. À 60°, la même erreur change le dernier argument de 1 en 3. L’écart relatif atteint alors 33,33 %. Le carnet C# reprend ce test avec des entiers `BigInteger` à échelle fixe de 112 décimales. L’exercice sur les limites de la famille isocèle permet de poursuivre l’enquête aux angles extrêmes.

La section 7 du carnet fixe la portée du mot « certifié ». La précision arbitraire n’est pas une arithmétique à bornes d’erreur garanties : c’est le pas que franchit le palier 01b. La forme fermée est identifiée numériquement ; sa dérivation analytique n’est pas donnée.

### Autour de 02 — Retrouver la moitié manquante

En dimension deux, sur le simplexe, le sunrise à masses égales ajoute au dénominateur du triangle équilatéral un terme $s x_1 x_2 x_3$. Ce diagramme compte deux boucles, et son polynôme $\mathcal{U}$ a la même expression que le $\Delta$ du triangle. À $s=0$, ce terme s’efface. On connaît donc déjà la réponse, $I(0)=J(1,1,1)\simeq 2{,}343907238689459$. La voie hyperbolique permet de voir ce qui manque quand on ne parcourt que les valeurs positives de la coordonnée hyperbolique. À $s=16$, elle livre alors environ 0,720 pour une intégrale de 1,440. La symétrie du domaine restitue l’autre moitié. La voie hyperbolique ramène alors le calcul à une seule intégrale ; la nature elliptique de l’objet s’établit au carnet 04, et sa valeur fermée n’est pas établie.

De retour à $s=0$, les deux premières voies coïncident aux chiffres affichés en Python. Les écarts absolus des voies de Cheng–Wu et hyperbolique à la première valent respectivement $1{,}37\times10^{-20}$ et $8{,}94\times10^{-16}$. La quadrature de Gauss–Legendre en double précision du jumeau C# donne ses propres écarts. Comparez-les avant de reprendre en exercice le calcul du jacobien.

Peut-on maintenant reconnaître $I(s)$ ? Le coefficient qui devrait multiplier une intégrale elliptique simple varie avec $s$. Le produit $s^{1/3}I(s)$ ne se stabilise pas non plus sur la plage explorée. Ces essais laissent la forme fermée indéterminée. Le carnet 04 reprendra la question à partir du dénominateur.

### Autour de 03 — Déplacer la coupure

En dimension quatre, la bulle croît comme $\pi^2\ln\Lambda^2$ quand le rayon de coupure $\Lambda$ augmente ; le coefficient $\pi^2$ est mesuré avec un écart relatif de l’ordre de $7\times10^{-14}$. Le carnet vérifie aussi la mesure de la sphère avant de s’en servir. Avant de soustraire cette divergence, il faut comprendre pourquoi les calculs diffèrent.

**L’écart de quadrature.** Après intégration angulaire, la fonction radiale présente un coin en $k=p$. Si la quadrature l’enjambe, une erreur d’environ `0.0002077` persiste dans les deux variables angulaires testées. Découper en $k=p$ expose une division par zéro dans la variable d’origine. Avec la substitution $t=\tan(\psi/2)$ et le découpage, la sortie affiche enfin un écart nul.

**L’effet de la coupure.** Compléter le carré déplace l’origine des moments. Imposer ensuite la même limite au rayon revient à intégrer sur une boule décalée. L’écart entre les deux prescriptions passe d’environ 3,3 % à $\Lambda=2$ à 0,10 % à $\Lambda=8$. Le carnet vérifie que le terme dominant de la différence vaut $\pi^2p^2/(3\Lambda^2)$.

Pour $p^2=1$, soustraire $\pi^2\ln(\Lambda^2/\mu^2)$ laisse à la limite $B_R(\mu^2)=\pi^2(1+\ln\mu^2)$. À $\mu^2=1$ et $\Lambda=10^{12}$, l’écart relatif à la limite est encore mesurable, environ $3{,}33\times10^{-25}$. La constante finie vaut aussi $\pi^2$. Elle est rattachée à une intégrale calculable à la main, $\int_0^1\ln\frac{1}{x(1-x)}\,dx=2$, et ne contient ni la constante d’Euler ni $\ln 4\pi$, qui appartiennent à un autre schéma de régularisation. En C#, le calcul à échelle fixe de la forme fermée permet de le voir. Le jumeau compare ses quadratures en double à un seuil absolu déclaré : un test en double ne mesure pas un écart de l’ordre de $10^{-29}$, et le seuil de cette taille porte sur l’ancre analytique exacte. L’exercice qui réintroduit $p^2$ permet de suivre le rôle de chaque échelle.

### Autour de 04 — Suivre les racines

Dans le sunrise, l’intégration intérieure se fait en fonctions élémentaires. Sous la racine qui subsiste, un polynôme de degré quatre définit la courbe elliptique, $y^2=b(\chi)\,c(\chi)$, dont les quatre racines sont explicites. On peut en mesurer deux périodes par quadrature et calculer leur rapport d’une seconde manière, à l’aide de l’intégrale elliptique complète $K$.

À $s=9$, les racines donnent **le carré du module** $k^2\simeq 0{,}00806504495005$. Le candidat essayé en 02 donnait 0,5. Ce module n’était qu’une hypothèse sans dérivation : les deux familles ne dégénèrent pas pour les mêmes valeurs de $s$. Avec le paramètre de la quartique, le rapport des périodes vaut environ 2,415577. L’écart relatif entre les deux voies vaut $6{,}61\times10^{-18}$ en Python et $1{,}10\times10^{-15}$ en C# à $s=9$ ; sur les trois points $s=9$, $16$ et $25$, il vaut au plus $4{,}3\times10^{-15}$ en C#. Le jumeau prévient que ses références `mpmath` sont distinctes de ses résultats en double : leur comparaison n’est pas une égalité à tous les chiffres affichés par le carnet Python.

Quand $s$ tend vers 0, deux racines partent à l’infini et l’intégrale rejoint la valeur d’ancrage du carnet 01 : le triangle réapparaît. À l’autre extrémité, deux racines se rapprochent et $k^2$ se comporte comme $16/s^3$. À $s=10^4$, l’écart absolu du rapport calculé en double à la référence atteint déjà $2{,}76\times10^{-4}$. Pour examiner cette perte de précision, reprenez l’exercice sur les racines à $s=10^8$.

## Installation — tous niveaux

Depuis la racine du dépôt, dans un environnement Python dédié, lancez le premier carnet sur le noyau `python3`. Le calcul se fait sur processeur. `mpmath` règle la précision, NumPy et Matplotlib servent à la carte du triangle et pandas aux tableaux de la bulle, dont la mise en forme demande Jinja2. Le palier 01b utilise `python-flint`, l’interface Python de FLINT et Arb.

```bash
python -m pip install jupyterlab ipykernel mpmath numpy matplotlib pandas jinja2 python-flint
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb
```

Pour les jumeaux C#, installez le SDK .NET et enregistrez une fois le noyau `.net-csharp` dans l’environnement Jupyter. Les carnets emploient la bibliothèque de base de .NET. Les quatre carnets ont aussi un jumeau Rust, à ouvrir avec le noyau `rust`.

```bash
dotnet tool install --global Microsoft.dotnet-interactive
dotnet interactive jupyter install
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales/Integrales-01-Triangle-Scalaire-CSharp.ipynb
```

Chaque jumeau C# termine par une attestation de parité. Celles des carnets 01, 03 et 04 relèvent les écarts mesurés aux références du carnet Python, section par section ; celle du carnet 02 décrit le portage et déclare ses références.

Les carnets sont déterministes : aucun tirage aléatoire. L’environnement commun aux sous-séries est décrit dans la section « Installation » de [Physique](../README.md).

## Pour aller plus loin — Recherche

**De l’accord à la preuve.** La forme fermée du triangle isocèle est vérifiée numériquement, avec des bornes au palier 01b. Sa dérivation analytique reste ouverte dans les carnets : le carnet 01 consigne une tentative par substitution trigonométrique, qui réussit à 60° et échoue ailleurs. Ces bornes valent pour le triangle seul. Les accords des autres carnets restent des accords sans bornes d’erreur : certifier le sunrise et la bulle reste un prolongement.

**Des périodes à l’intégrale.** Le rapport des périodes décrit la courbe sous-jacente. Exprimer le sunrise entier en dilogarithmes elliptiques est une étape supplémentaire, traitée dans les références ci-dessous. Le passage au régime de type temps et l’étude de ses seuils prolongeraient le calcul.

**L’étage suivant.** Le classement dont ces intégrales sont tirées va des polylogarithmes aux courbes elliptiques, puis aux surfaces K3 et aux variétés de Calabi–Yau. Ces deux derniers étages demandent des graphes à trois boucles ; la série s’arrête à l’étage elliptique.

**Changer d’objet en gardant la méthode.** [Marches-01](../../../Probas/Applications/Marches/Marches-01-Retour-Polya-Watson-Python.ipynb) retrouve une fonction de Green sur un réseau discret. [Numérique](../Numerique/README.md) examine la fiabilité d’une référence quand un choc se forme. [Jauge-01](../Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) relie les symétries aux quantités conservées.

## Ressources — tous niveaux

- G. 't Hooft, M. Veltman, *Scalar one-loop integrals*, Nucl. Phys. B **153**, 365 (1979).
- G. Passarino, M. Veltman, *One-loop corrections for $e^+e^-$ annihilation into $\mu^+\mu^-$ in the Weinberg model*, Nucl. Phys. B **160**, 151 (1979).
- L. Lewin, *Polylogarithms and Associated Functions*, North-Holland (1981) : la fonction de Clausen.
- A. I. Davydychev, R. Delbourgo, *A geometrical angle on Feynman integrals*, J. Math. Phys. **39** (1998) 4299, [arXiv:hep-th/9709216](https://arxiv.org/abs/hep-th/9709216) : la formule des trois angles confrontée au palier 01b.
- F. Johansson, *Numerical integration in arbitrary-precision ball arithmetic*, [arXiv:1802.07942](https://arxiv.org/abs/1802.07942) : la quadrature certifiée employée au palier 01b.
- L. Adams, C. Bogner, S. Weinzierl, *The two-loop sunrise graph with arbitrary masses*, [arXiv:1302.7004](https://arxiv.org/abs/1302.7004), et *The two-loop sunrise graph in two space-time dimensions with arbitrary masses in terms of elliptic dilogarithms*, [arXiv:1405.5640](https://arxiv.org/abs/1405.5640).
- M. D. Schwartz, *Claude-shaped science* (2026) : l'essai qui rapporte la famille d'intégrales dont ces objets sont tirés ; article associé [arXiv:2601.02484](https://arxiv.org/abs/2601.02484).
- [BootLoops](https://github.com/BootLoops-ai) (MIT / CC-BY-4.0) : l'outillage d'intégrales certifiées d'où viennent les trois règles de méthode. Les carnets re-dérivent leurs calculs et n'en importent aucun code.
- [Provenance de la figure du triangle](assets/readme/MANIFEST.md).

[↑ Physique](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
