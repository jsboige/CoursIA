# Analyse — le théorème des résidus et les intégrales de contour

Sous-série de [SciencesCalcul/Mathematiques](../README.md), ouverte par la décision coordinateur du 23/12 sur l'EPIC [#30001](https://github.com/jsboige/CoursIA/issues/30001) : les parents Python de la série Analyse s'écrivent **directement à destination**, sans attendre le déplacement des carnets Lean de `SymbolicAI/Lean/Analyse`. Le premier carnet est ANALYSE-19, « Intégrales complexes et résidus » ; le suivant, ANALYSE-20, « Séries et intégrales elliptiques », est prévu dans la même sous-série.

Pas de capstone au niveau de la sous-série : chaque carnet est autonome et se termine par ses blocs À retenir / Vérifiez votre compréhension / Pour aller plus loin.

## Objectifs

À la fin du premier palier, un lecteur sait :

1. énoncer le théorème des résidus et calculer le résidu d'un pôle simple, d'un pôle d'ordre $m$, et le résidu à l'infini ;
2. écrire la somme discrète du trapèze périodique sur le cercle unité et l'évaluer exactement, $T_N(a) = \frac{1}{1-a^N}$, pour en déduire le taux d'erreur $|a|^N$ ;
3. expliquer le saut entre $1$ et $0$ quand le pôle traverse le contour, et pourquoi $a=1$ (pôle sur le contour) est rejeté ;
4. ramener une intégrale réelle $\int_0^{2\pi}$ ou $\int_{-\infty}^{\infty}$ à une intégrale de contour, puis l'évaluer par résidus ;
5. compter les zéros d'une fonction dans un contour par la variation de l'argument (principe de l'argument, nombre d'enroulement).

## Carnets

| # | Carnet | Contenu | Durée |
|---|---|---|---|
| 19 | [Intégrales complexes et résidus](ANALYSE-19-Integrales-Complexes-Residus-Python.ipynb) | Le théorème des résidus et son calcul symbolique avec SymPy ; le témoin du cercle unité où le trapèze périodique à 64 points donne 2,108 (pôle 0,99) et −1,122 (pôle 1,01) au lieu de 1 et 0, la formule exacte $\frac{1}{1-a^N}$ et l'erreur sous $2\times10^{-9}$ à 2 048 points ; $a=1$ rejeté ; les intégrales réelles par résidus ($\int_0^{2\pi}\frac{d\theta}{5+4\cos\theta}=\frac{2\pi}{3}$, $\int_{-\infty}^{\infty}\frac{dx}{1+x^2}=\pi$) ; le principe de l'argument mesuré sur $z^3-1$ ; 3 exercices. Prérequis : nombres complexes, séries de Laurent. Outil : Python 3, `sympy`, `mpmath`. | 60 min |

## Suite de la sous-série

ANALYSE-20 prévu : « Séries et intégrales elliptiques ». Le carnet [Résidu fractionnaire](../Mathematiques-01-Residu-Fractionnaire-Python.ipynb) du dossier parent généralise le résidu au point de branche et applique le théorème classique à $\int \frac{dz}{(z^2+a^2)^m}$ ; il se lit avant ou après ANALYSE-19.
