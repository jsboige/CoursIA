# Apprentissage symbolique — Des fonctions continues aux portes logiques

[↑ Apprentissage symbolique](../README.md) · [Lot archivé le 4 juillet 2026](2026-07-04-Neurosymbolic-EML-precurseur-SL12/README.md) · [Cours actuel · SL-12](../SL-12-DifferentiableLogicGateNetworks-Python.ipynb)

Une porte NAND répond 1 aux entrées 00, 01 et 10, puis 0 à l’entrée 11. Imaginons qu’un neurone donne toutes les bonnes réponses une fois ses sorties converties en bits. Peut-on le brancher tel quel sur un autre neurone et compter sur le même résultat ?

Cette archive conserve deux étapes d’une enquête sur les réseaux de neurones que l’on aimerait pouvoir lire comme des circuits. La première expérience permet de distinguer **la précision d’une fonction et la justesse d’un bit**. La seconde montre ce qu’il reste à établir quand on assemble les unités.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- Pour suivre le cours, ouvrez [SL-12](../SL-12-DifferentiableLogicGateNetworks-Python.ipynb). Ses cellules 1 et 19 expliquent le passage à un choix explicite entre portes logiques.
- Pour retrouver les résultats de la veille, partez du [registre](#registre-de-disposition). Pour comprendre le verdict du premier carnet, essayez [le test des quatre coins](#le-test-des-quatre-coins) avec une feuille de papier.

## Parcours principal — Découverte

| Étape | Lecture | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Les expériences EML](2026-07-04-Neurosymbolic-EML-precurseur-SL12/README.md) | Distinguer une erreur moyenne, une tolérance sur toute une grille et une exactitude sur huit entrées. | Premières notions de logique | [Du bit au circuit](#du-bit-au-circuit) |
| 2 | [Les portes différentiables de SL-12](../SL-12-DifferentiableLogicGateNetworks-Python.ipynb) | Retrouver la table de vérité de la porte choisie par une unité après son apprentissage. | Bases des réseaux de neurones | [La suite de la question](#pour-aller-plus-loin--recherche) |

## Registre de disposition

| Fichier | Verdict | Superseded by | Verdict recorded in |
|---|---|---|---|
| [EML-NAND-Explore.ipynb](2026-07-04-Neurosymbolic-EML-precurseur-SL12/EML-NAND-Explore.ipynb) | **INCONCLUSIF** · archive du 4 juillet 2026. La tolérance de 0,01 échoue sur la grille. | [SL-12](../SL-12-DifferentiableLogicGateNetworks-Python.ipynb), cellules 1 et 19 | Cellules 7 et 8 du carnet, [veille #4653](https://github.com/jsboige/CoursIA/issues/4653) et [lot daté](2026-07-04-Neurosymbolic-EML-precurseur-SL12/README.md) |
| [EML-NAND-Compose.ipynb](2026-07-04-Neurosymbolic-EML-precurseur-SL12/EML-NAND-Compose.ipynb) | **PARTIELLEMENT CONFIRMÉ** selon le carnet · archive du 4 juillet 2026. La variante B dépasse une fois quatre réponses justes sur huit. | [SL-12](../SL-12-DifferentiableLogicGateNetworks-Python.ipynb) reprend la question de l’interprétation. Les essais de composition s’arrêtent ici. | Cellules 6, 8, 10 et 12 du carnet et [relecture des résultats](https://github.com/jsboige/CoursIA/pull/20611) |

## Approfondissements — Licence et master

### Le test des quatre coins

Dans Explore, la cible `1 − x·y` prolonge la table de NAND à tout le carré unité. Sur une grille de 11 × 11 points, le meilleur des trente ajustements essayés donne une erreur quadratique moyenne de 0,010016. L’erreur absolue maximale atteint 0,253346. Les quatre coins appartiennent à cette grille. Comme le maximum reste inférieur à un demi, **un seuil à 0,5 suffit à retrouver les quatre bits de NAND**. C’est une déduction à partir de la sortie conservée. Le carnet, lui, demande une erreur inférieure à 0,01 partout.

Un autre réglage des paramètres pourrait-il satisfaire ce critère ? La cellule 3 additionne une fonction de `x` et une fonction de `y`. Pour toute somme de cette forme, additionnez les valeurs aux coins 00 et 11. Vous obtenez exactement la même somme qu’aux coins 01 et 10. Chaque terme a servi une fois de chaque côté.

Pour NAND, ces deux sommes valent 1 et 2. Combler cet écart d’une unité avec quatre corrections impose qu’au moins l’une d’elles atteigne 0,25 en valeur absolue. La forme même de l’unité explique donc pourquoi la tolérance reste hors de portée, quel que soit le point de départ de l’optimisation.

### Du bit au circuit

Lorsqu’une sortie continue alimente l’unité suivante, celle-ci peut recevoir une valeur entre deux coins. La garantie obtenue en appliquant un seuil à une porte isolée ne se transmet plus automatiquement. Compose étudie plusieurs assemblages sur la parité de trois bits, qui vaut 1 quand le nombre de bits à 1 est impair.

Le témoin A trouve deux réponses sur huit. La variante C en trouve quatre à chacun des dix essais. B en trouve cinq une fois et quatre les neuf autres fois. Trois de ses pertes valent `NaN`. Le verdict consigné retient le meilleur essai de B. Pour juger de sa reproductibilité, il faut aussi regarder [les autres essais](2026-07-04-Neurosymbolic-EML-precurseur-SL12/README.md) et les pertes indéfinies.

## Règle d'usage

Les sorties archivées se lisent sans installation. La série active ne dépend d’aucun import depuis ce lot. Une reprise des expériences demande une issue dédiée et la conservation des sorties d’origine. Pour exécuter le cours actuel, suivez les prérequis de [SL-12](../SL-12-DifferentiableLogicGateNetworks-Python.ipynb).

## Pour aller plus loin — Recherche

Une table à quatre lignes admet deux choix de sortie par ligne, soit seize portes possibles. SL-12 apprend à choisir parmi elles et évalue le circuit sur des images de chiffres manuscrits. On peut alors examiner séparément la fonction de chaque porte et les erreurs du classifieur entier. Quelle information sur le circuit perdrait-on si l’on ne conservait que son score sur les images ?

## Références

La [veille](https://github.com/jsboige/CoursIA/issues/4653) s’est achevée le 2 juillet 2026. [L’archivage](https://github.com/jsboige/CoursIA/pull/5304) préserve les carnets et leurs sorties. Le chemin `SymbolicAI/Neurosymbolic-EML/` que citent encore SL-12 et le carnet Explore est l’emplacement d’avant l’archivage ; la [série a ensuite été déplacée](https://github.com/jsboige/CoursIA/pull/32518) vers ApprentissageSymbolique.

SL-12 s’appuie sur la bibliothèque `difflogic` de Felix Petersen. L’étude de référence est celle de Petersen et al. sur les réseaux de portes logiques différentiables (NeurIPS 2022).

[Convention des archives](../../../../docs/reference/_archive-convention.md) · [Harmonisation des registres](https://github.com/jsboige/CoursIA/issues/13749) · [Réseaux de portes logiques différentiables](https://arxiv.org/abs/2210.08277)
