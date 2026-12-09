# Marches — du retour de Pólya au « problème final » de Watson

[↑ Applications](../README.md)

La question de Pólya (1921) — « la marche revient-elle jamais ? » — suivie jusqu'au « **problème final de Watson** » : la probabilité de retour **exacte** d'une marche 3D à trois taux de saut inégaux, posée en 1939 et fermée en 2026 par un harnais d'agents de calcul (projet BootLoops, rapporté par M. Schwartz, essai *Claude-shaped science*). Cette sous-série en est la veine V1 de la distillation [issue #20428](https://github.com/jsboige/CoursIA/issues/20428).

Le fil est porté aujourd'hui par un carnet et son jumeau C#. La version Python calcule à 40 chiffres et mesure elle-même la précision de ses résultats ; la version C# reprend le même plan en `double`, sans aucun paquet hors la BCL .NET, et dit à chaque étape quels chiffres elle reproduit et lesquels elle cite.

Les carnets suivent une même règle : une constante n'est annoncée qu'après avoir été obtenue par une route numérique, puis retrouvée par une route qui peut échouer. Les valeurs de la littérature servent de cible, chaque mesure est rapportée avec son écart, et le carnet distingue ses valeurs vérifiées de valeurs certifiées. La sous-série s'adresse à des étudiants de licence avancée qui connaissent les probabilités et les intégrales.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : lisez [Marches-01 en Python](Marches-01-Retour-Polya-Watson-Python.ipynb). C'est le départ qui demande le moins de prérequis parmi les carnets d'[Applications](../README.md).
- **Vous codez en C#** : la [version C#](Marches-01-Retour-Polya-Watson-CSharp.ipynb) suit le même plan, section par section.
- **Vous creusez** : « Approfondissements » présente les deux protocoles que le carnet pratique et ses exercices ; « Pour aller plus loin » dit ce qu'il laisse ouvert, et « Plan de la sous-série » quel carnet vient ensuite.

## Parcours principal — Licence avancée et Master

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Marches-01 — Le retour, de Pólya au « problème final » de Watson](Marches-01-Retour-Polya-Watson-Python.ipynb) · [version C#](Marches-01-Retour-Polya-Watson-CSharp.ipynb) | Le théorème de Pólya, lu sur une série génératrice : elle diverge en dimension 1 et 2, elle sature en dimension 3. La simulation le montre à horizon fini : la fraction des marches revenues en 2000 pas vaut `0.9832`, `0.6915` puis `0.3326` en dimension 1, 2 et 3. En dimension 3, la probabilité de retour de la marche isotrope se ramène à l'intégrale de Watson. Le calcul numérique et la forme fermée en fonctions $\Gamma$ coïncident sur `22.755` chiffres, pour une probabilité de retour d'environ 0,3405. Le carnet traite ensuite la marche anisotrope de taux de saut 1/2, 1/3 et 1/6 : sa probabilité de retour, calculée à haute précision, vaut environ 0,3791. Une simulation indépendante la retrouve par en dessous, avec un biais d'horizon mesuré plutôt qu'ignoré. Une version C# en `double`, sans aucun paquet hors la BCL .NET, reprend le même fil : elle nomme à chaque étape les chiffres qu'elle reproduit et ceux qu'elle cite. | Licence avancée : probabilités, intégrales. Outils : numpy, mpmath. | Exercices : dimension 4, limite d'un taux de saut nul, reconnaissance de constante. |

## Approfondissements — Master

### Les deux protocoles du carnet

Marches-01 pratique deux protocoles du harnais BootLoops, sur un cas où ils mordent.

- **Calculer d'abord, comparer ensuite** (*planted-truth*). Toute constante est obtenue par une route numérique avant d'être confrontée à sa forme fermée, jamais l'inverse. Le carnet travaille à 40 chiffres pour que la comparaison ait un sens. En dimension 3, l'intégrale de Watson calculée numériquement et sa forme fermée en fonctions $\Gamma$ coïncident sur `22.755` chiffres, avec un écart de `8.8953e-24`.
- **Faire rejouer le résultat par une route qui peut échouer** (*acceptance-gate*). La probabilité de retour anisotrope est retrouvée par simulation sur quatre graines. Les quatre écarts sont négatifs, avec des z-scores de `-4.00` à `-0.39` : un horizon fini oublie les retours tardifs. Le carnet mesure ce déficit, vérifie qu'il décroît comme l'inverse de la racine de l'horizon, puis construit un estimateur à deux horizons dont l'erreur relative va de `0.40 %` à `2.03 %`.

### Le jumeau C#

La version C# refait le même fil en `double`, qui porte une quinzaine de chiffres là où `mpmath` en porte quarante. La quadrature, la série de Bessel et la fonction `Gamma` sont écrites à la main sur la BCL .NET. Chaque valeur de la version Python est confrontée à une assertion exécutable, dont la tolérance vaut une unité du dernier chiffre imprimé : la probabilité de retour isotrope y vaut `0.340537329551000`. Les 22 chiffres de coïncidence de la forme fermée ne sont pas recalculés : ils sont cités. Les trajectoires diffèrent entre les deux versions, car NumPy tire avec PCG64 et le C# avec un `xorshift64*` semé ; les lois, les tailles, les horizons et les graines déclarées sont conservés. En dimension 2, la fraction de retour vaut `0.7008` côté C# contre `0.6915` côté Python, soit environ trois écarts-types.

### Exercices des carnets

- **Marches-01** : la probabilité de retour en dimension 4 et son biais d'horizon, la limite où un taux de saut tend vers zéro et où la récurrence de la dimension 2 réapparaît, la reconnaissance d'une constante dans un anneau déclaré à l'avance — $\pi$, $\sqrt{2}$, $\sqrt{3}$ et les fonctions $\Gamma(k/24)$ — avec le droit de refuser.

Les cellules d'exercice s'exécutent sans erreur tant qu'elles ne sont pas complétées.

## Installation — pratique, tous niveaux

Le carnet Python tourne sur le noyau `python3`, sans GPU. Le carnet C# demande le noyau C# de .NET Interactive.

```bash
python -m pip install jupyterlab ipykernel numpy mpmath
jupyter lab MyIA.AI.Notebooks/Probas/Applications/Marches/Marches-01-Retour-Polya-Watson-Python.ipynb
```

Le fichier [`requirements.txt`](../../requirements.txt) de la série ne couvre pas `mpmath` : la ligne ci-dessus l'ajoute. Les tirages sont semés, et le carnet imprime ses graines.

## Pour aller plus loin — Recherche

**Ce que « fermer » un problème veut dire.** Marches-01 rapporte que la question anisotrope de Watson, posée en 1939, a été close en 2026 par une certification numérique : une arithmétique par boules encadre l'intégrale à précision arbitraire, sans forme fermée simple. Le carnet ne refait pas cette certification. Il calcule à haute précision, et dit que ses valeurs sont vérifiées numériquement, pas certifiées.

**Ce que le carnet laisse ouvert.** La simulation à horizon fini reste sous la probabilité de retour, d'un déficit qui décroît comme l'inverse de la racine de l'horizon. Le carnet le mesure et en tire un estimateur ; il n'en donne pas la loi. Le temps de premier retour n'est pas étudié.

**Des marches aux intégrales de réseau.** L'intégrale de Watson donne le nombre moyen de visites à l'origine. C'est la valeur à l'origine de la fonction de Green du réseau cubique simple, l'objet que nomme le titre de la référence de 1973. La série [Physique — Intégrales](../../../SciencesCalcul/Physique/Integrales/README.md) applique les mêmes règles de méthode à des intégrales de Feynman.

**Une question voisine, par l'autre bout.** [Percolation](../Percolation/README.md) demande ce que le hasard fait sur un réseau $\mathbb{Z}^d$ à la limite $d = 2/3$, du côté de la connectivité — le seuil $p_c$ — plutôt que du retour.

## Plan de la sous-série

**2 décembre 2026.** La sous-série compte un chapitre, décliné en deux langues. Le carnet suivant est annoncé, et non commencé : **Marches-02 — le temps de retour** ([issue #29897](https://github.com/jsboige/CoursIA/issues/29897)). Il reprend ce que le carnet 01 constate sans l'expliquer : la queue du temps de premier retour, son exposant selon la dimension, et le nombre de visites à l'origine d'une marche transitoire. L'issue note deux autres directions : la certification du cas anisotrope par arithmétique par boules, et les autres réseaux de l'article de 1939. Le sujet définitif est un choix du mainteneur.

## Ressources — tous niveaux

- G. Pólya, « Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im Straßennetz », *Mathematische Annalen* **84**, 149–160 (1921) : le théorème de récurrence.
- G. N. Watson, « Three Triple Integrals », *Quarterly Journal of Mathematics* **10**(1), 266–276 (1939), doi:10.1093/qmath/os-10.1.266 : l'intégrale isotrope, exprimée en intégrales elliptiques complètes. L'article n'est pas en accès ouvert.
- G. S. Joyce, « On the simple cubic lattice Green function », *Phil. Trans. R. Soc. Lond. A* **273**, 583–610 (1973) : la fonction de Green du réseau cubique simple, dont le carnet recalcule la valeur à l'origine, environ 1,5164.
- M. L. Glasser et I. J. Zucker, « Extended Watson integrals for the cubic lattices », *Proceedings of the National Academy of Sciences* **74**(5), 1800–1801 (1977), doi:10.1073/pnas.74.5.1800.
- M. D. Schwartz, *Vibe physics* et *Claude-shaped science* (essais, 2025) : le récit de la clôture du problème anisotrope ; l'article associé, [arXiv:2601.02484](https://arxiv.org/abs/2601.02484) (2026).

[↑ Applications](../README.md) · [Série Probas](../../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
