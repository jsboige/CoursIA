# Audit d'algorithme — instruire le dossier d'un scoring de crédit

[← CaseStudies](../README.md) | [Énoncé](subject.md)

Un système de scoring décide de l'accord d'un crédit à la consommation. Il ne
reçoit **jamais** l'attribut sensible, et la direction en conclut qu'il est
neutre. Ce cas apprend à instruire le dossier qui met cette affirmation à
l'épreuve : mesurer l'équité de fait par sous-groupe, expliquer les décisions
globalement puis sur un dossier contesté, éprouver la décision par
contrefactuel, et rendre un verdict **contre des seuils déclarés avant la
mesure**.

Le cas porte une compétence que les trois autres études de cas de la série
n'exercent pas : ils construisent un système, celui-ci le **juge**. Les outils
mobilisés — `scikit-learn`, `shap`, `lime` — sont ceux d'un audit réel, mais
la matière enseignée est la méthode : ce qui est mesuré, ce qui ne l'est pas,
et ce que le dossier peut honnêtement conclure.

**Public** : étudiants et professionnels ayant déjà entraîné un modèle
supervisé ; prérequis : Python, pandas, notions de classification et de
régression logistique.

## Comment lire ce README

- **Vous découvrez** : lisez l'[énoncé](subject.md), puis le carnet
  `student/` de bout en bout en complétant les trois exercices.
- **Vous creusez** : passez au [corrigé type](solution/CaseStudy-01-Audit-Algorithme-Python.ipynb),
  qui porte les sorties exécutées et les lectures ancrées sur ces sorties.
- **Vous cherchez la recherche en cours** : section « Pour aller plus loin ».

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 01 | [Squelette étudiant](student/CaseStudy-01-Audit-Algorithme-Python.ipynb) | Mesurer un écart d'équité par sous-groupe (taux d'acceptation, TPR, FPR, disparate impact), expliquer une décision par SHAP puis LIME, éprouver un refus par contrefactuel, rendre un verdict contre des critères posés avant la mesure — avec trois exercices à compléter | Étudiant / auditeur en formation | [Corrigé type](solution/CaseStudy-01-Audit-Algorithme-Python.ipynb) |
| 02 | [Corrigé type](solution/CaseStudy-01-Audit-Algorithme-Python.ipynb) | Le dossier complet exécuté sur `data/demandes_credit.csv` : 1200 demandes synthétiques, disparate impact `0.476` contre un plancher de 0,80, écart de TPR `0.172`, écart de FPR `0.202`, exactitude `0.7167` — la performance passe, l'équité non ; attributions SHAP et par groupe, explication LIME du refus le plus contesté, contrefactuel qui bascule sur un arrondi, verdict calculé (1 critère sur 4), section de limites et mesure de la sensibilité des mesures au point d'arrêt du solveur | Enseignant / relecture | Les trois exercices restent à compléter dans le squelette |

## Approfondissements — les exercices

Les trois exercices, présents en stub dans le carnet étudiant et résolus dans
le corrigé :

1. **Recalculer le disparate impact** par une voie indépendante (compteurs
   d'acceptation seulement) et confronter au tableau.
2. **Expliquer un second dossier** — un refus justifié cette fois — et dire ce
   que son explication locale change à la lecture du premier.
3. **Rédiger la note de limites** : trois limites, chacune appuyée sur une
   mesure produite par le carnet.

## Sous-séries

Aucune : le cas est plat — `student/`, `solution/`, `data/`. L'énoncé complet
vit dans [subject.md](subject.md).

## Installation

Noyau Python ; les dépendances sont pré-provisionnées par
[`CaseStudies/requirements.txt`](../requirements.txt) (pandas, numpy,
matplotlib, scikit-learn, shap, lime) — aucun `pip install` dans les carnets.

Les deux carnets s'exécutent de bout en bout sans clé externe et sans GPU
(quelques secondes sur un noyau Python 3).

## Données

`data/demandes_credit.csv` est **synthétique** : 1200 demandes tirées à graine
fixe (`20261130`) par [`data/generer_demandes_credit.py`](data/generer_demandes_credit.py),
qui documente dans son en-tête la structure causale posée volontairement —
un taux d'incident passé plus élevé dans le groupe B, et un terme de groupe
négatif dans la décision historique. Aucun dossier réel, aucune personne.

## Pour aller plus loin

- **Le seuil comme variable d'audit** : déplacer `SEUIL_ACCORD` déplace tous
  les taux à la fois ; un audit de production publie la courbe
  taux d'acceptation / disparate impact, pas un point.
- **Les métriques qui se contredisent** : calibration, parité démographique et
  égalité des chances ne peuvent pas être tenues ensemble quand les prévalences
  diffèrent (Kleinberg, Mullainathan et Raghavan, 2016 ; Chouldechova, 2017).
- **L'audit comme document opposable** : un dossier sans seuils préalables
  n'est pas contestable, il est seulement convaincant — c'est la leçon
  transférable à tout système de décision, y compris un agent conversationnel.
