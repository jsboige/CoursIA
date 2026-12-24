# Examens de trading algorithmique — justifier une décision de marché

[↑ QuantConnect](../README.md) · [Prendre en main la plateforme](../GETTING-STARTED.md) · [Retrouver les carnets Python](../Python/README.md)

Une stratégie donne de bons résultats sur le passé. En simulation au fil des séances, elle déçoit. Avant de modifier le signal, que vérifieriez-vous ? La liste des titres disponibles à la date du test, le prix auquel l’ordre pouvait passer et les frais retenus peuvent chacun changer le diagnostic.

Les deux rattrapages du cours *Introduction au trading algorithmique* (5BD ALT1) permettent de travailler ce raisonnement à deux échelles. La section théorique demande de reconnaître une notion et ses limites. La section pratique demande de retrouver **où se prend la décision dans LEAN**, depuis l’initialisation de l’algorithme jusqu’au suivi des ordres. Les deux sections sont des questionnaires à choix multiple.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Choisissez un [énoncé](#travailler-sur-un-énoncé), répondez sans le corrigé et notez pour chaque hésitation la condition qui vous manque. Retrouvez ensuite [le carnet associé](#remonter-de-la-question-au-carnet). Les [corrigés](#vérifier-son-raisonnement) sont séparés des sujets pour permettre une première lecture sans indication de réponse.

## Travailler sur un énoncé

| Source LaTeX | Format | Ce qu’on y apprend |
|---|---|---|
| [Rattrapage 2024](rattrapage-2024.tex) | 10 questions de théorie et 10 de pratique | Passer du rôle d’un test historique à l’analyse d’un écart avec la simulation en temps réel. Justifier un choix d’univers ou de gestion du risque. |
| [Rattrapage 2025](rattrapage-2025.tex) | 20 questions de théorie et 20 de pratique | Suivre un ordre, identifier un biais de sélection et distinguer les rôles de la prévision, de la construction du portefeuille et de l’exécution. |

Le sujet de 2025 a conservé la mention « La bonne réponse est surlignée en vert » dans les instructions. Seul le corrigé contient les surlignages. Pour une séance courte, prenez dans chaque année une question sur le risque. Écrivez d’abord une phrase qui décrit le risque, puis une seconde qui nomme la donnée ou l’événement permettant de le mesurer.

## Approfondissements — Licence et Master

### Remonter de la question au carnet

| Si vous hésitez sur… | Lecture | Point à examiner |
|---|---|---|
| La date de départ, le préchauffage ou la réception de données | [02 · Cycle de vie de l’algorithme](../Python/QC-Py-02-Platform-Fundamentals-Python.ipynb) | Situer `Initialize`, `SetStartDate` et `OnData` dans le temps. Repérer le premier instant où l’indicateur dispose d’assez de cours. |
| La composition de l’univers | [05 · Sélection des titres](../Python/QC-Py-05-Universe-Selection-Python.ipynb) | Comparer une liste fixe à un filtre réévalué en cours de test. |
| La diversification, les paires et l’arbitrage | [08 · Stratégies multi-actifs](../Python/QC-Py-08-Multi-Asset-Strategies-Python.ipynb) | Distinguer une corrélation observée d’une règle qui engage effectivement des positions. |
| Le prix demandé, le prix obtenu et le glissement | [09 · Types d’ordres](../Python/QC-Py-09-Order-Types-Python.ipynb) | Suivre les événements entre la soumission d’un ordre au marché ou à cours limité et son exécution éventuelle. |
| La taille des positions et le rééquilibrage | [10 · Risque et portefeuille](../Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb) | Relier la distance au seuil de sortie à la perte que l’on accepte de supporter. |
| L’analyse technique ou la fréquence du signal | [11 · Indicateurs techniques](../Python/QC-Py-11-Technical-Indicators-Python.ipynb) | Relever la fenêtre et la résolution utilisées pour les prix et les volumes. Une fréquence d’observation ne suffit pas à définir le rythme des transactions. |
| Le ratio de Sharpe, l’alpha ou la perte maximale | [12 · Analyse des résultats](../Python/QC-Py-12-Backtesting-Analysis-Python.ipynb) | Préciser la référence de comparaison et retrouver le sommet à partir duquel une perte est mesurée. |
| Le biais de survie, l’utilisation d’informations futures ou les essais répétés | [12b · Validité du test](../Python/QC-Py-12b-Backtest-Validity-Python.ipynb) | Reconstruire l’information disponible à la date d’une décision, puis demander combien de variantes ont été essayées. |

L’analyse technique au sens large, sur les prix et les volumes, n’a pas de carnet dédié dans la série. Le carnet 11 la couvre par ses indicateurs.

Faites le lien entre les deux dernières lectures. Dans le carnet 12b, une simulation sur sept ans obtient par hasard un ratio de Sharpe d’au moins 0,2 dans environ trois cas sur dix. Pour interpréter une valeur observée, la durée de l’échantillon et le nombre d’essais comptent autant que la connaissance de la formule. Revenez alors à votre justification et précisez dans quelles conditions elle tiendrait.

### Vérifier son raisonnement

Le [corrigé 2024](rattrapage-2024-corrige.tex) repère les choix retenus avec `(CORRECT)`. Le [corrigé 2025](rattrapage-2025-corrige.tex) utilise la commande LaTeX `\hl{…}`. Pour chaque erreur, expliquez ce qui rendait votre choix plausible. Cherchez ensuite un cas où une seule hypothèse change, par exemple un marché fermé ou une position déjà détenue. Cet exercice prolonge le questionnaire sans nécessiter de compte de trading.

### Lire les sources ou les mettre en page

Les quatre sources utilisent `enumitem` et `geometry`. Les deux documents de 2025 demandent également `xcolor` et `soul`. La commande suivante compile le sujet 2025 depuis ce répertoire.

```bash
pdflatex -no-shell-escape -halt-on-error rattrapage-2025.tex
```

Certaines lignes techniques longues peuvent déborder de la zone imprimable. Dans le corrigé 2024, vérifiez notamment la ligne 126 de la source si la fin d’une proposition est coupée à la page 5 du PDF. La source conserve la phrase entière.

La publication de ces anciennes épreuves a été autorisée le 28 septembre 2026 parce qu’elles ne seront plus réutilisées en examen. Seules les sources LaTeX ont été importées. Les documents de traitement de texte (`.docx`), PDF et fichiers de compilation (`aux/log/fls/fdb_latexmk`) sont restés dans le fonds d’origine (`G:\Mon Drive\MyIA\IA\Rattrapages\Trading\`). À l’import, le titre de l’énoncé 2025 qui le désignait comme corrigé a été rectifié et la marque d’ordre des octets UTF-8 retirée. Le corps a été conservé.

Ces deux sujets sont propres au cours de trading algorithmique : un QCM de théorie et un QCM de pratique sur LEAN. Ils restent dans cette série. La [banque transversale de QCM](../../cross-series/qcm/README.md), organisée par chapitres d’IA (issue #18223), est distincte : c’est elle que vous cherchez pour les questionnaires des autres disciplines.
