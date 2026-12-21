# ICT-08 — Champs de valence et animats (dossier du palier 08)

[← Série ICT](../README.md) | [↑ Notebooks](../../../README.md) | [Strate 3 — la marche de la série](../README.md#strate-3--trajectoires-intégrées-régime-dépendance)

> **Tête du palier 08** : le capstone [ICT-Dissociation-SaillancePregnance](../ICT-Dissociation-SaillancePregnance-Python.ipynb), posé à la racine de la série. Ce dossier regroupe la famille des carnets `ICT-08a` à `ICT-08e` que le capstone **consomme** — le dossier n'en est pas la tête ; la tête est le capstone, ci-dessus.

## Ouverture — ce que cette sous-série enseigne

Dans la scène actantielle de Thom, les rôles — proie, prédateur, suivant, obstacle — sont des **correspondances nommées**. Cette sous-série les fait **devenir des grandeurs** : d'abord mesurées sur des trajectoires, puis apprises, puis incarnées dans un corps qui se déplace et choisit, puis bridées par l'inhibition, et enfin mises en prix par l'information.

Cinq carnets, cinq paliers :

1. le champ de valence **programmé** (ICT-08a) ;
2. la valence **apprise** sur banc désincarné (ICT-08b) ;
3. la valence **incarnée** (ICT-08c) ;
4. le versant négatif, l'**action inhibée** (ICT-08d) ;
5. la **mise en prix de l'observation** avant d'agir (ICT-08e).

Le fil est une question unique, posée par le carnet d'entrée du dossier (ICT-08a) : *un modèle interne vaut-il son coût ?* — et la réponse est **régime-dépendante** à chaque marche.

**À qui elle s'adresse.** Un lecteur qui programme en Python et qui n'a pas de préalable en IIT ni en théorie des systèmes actantiels. Les prérequis exacts sont en [Installation](#installation) ; la place de la sous-série dans la marche de la série (strate 3) est donnée par le [README de la série ICT](../README.md).

## Comment lire ce README

- **Vous découvrez la valence** : suivez le parcours principal (ICT-08a), puis les paliers lettrés dans l'ordre — chaque marche ajoute une grandeur et son verdict.
- **Vous creusez un palier** : la table des [Approfondissements](#approfondissements) dit ce que chaque lettre ajoute et ce qu'elle mesure.
- **Vous cherchez le contexte scientifique** : la matrice des dissociations et la strate 3 du README de la série.

### Une cible qui attire l’agent est-elle une cible qu’il sait rejoindre ?

Un *animat* est ici un agent simulé qui reçoit des indications sur son milieu et choisit un déplacement. Dans [le premier modèle](ICT-08a-ValenceFieldsAndAnimats-Python.ipynb), fixez la position de la cible et faites varier sa vitesse, puis la régularité de sa trajectoire. Intercepter la cible à l’endroit où elle devrait se trouver aide lorsque sa direction se maintient. Sur le régime balistique rapide, la proportion de captures passe de 0,018 à 0,072. Sur le régime erratique, les valeurs sont respectivement 0,350 et 0,332. L’utilité de l’anticipation dépend du mouvement à prédire.

[Le conditionnement](ICT-08b-LearnedValence-Python.ipynb) déplace l’expérience vers l’origine du signal. Une indication d’abord indifférente peut acquérir de la valeur parce qu’elle accompagne régulièrement une conséquence. Pour mesurer le transfert, présentez l’indication seule et comparez la réaction à celle du témoin non conditionné. Répétez ensuite la présentation sans association pour observer l’extinction.

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [ICT-08a-ValenceFieldsAndAnimats-Python](ICT-08a-ValenceFieldsAndAnimats-Python.ipynb) | Le champ de valence comme **gradient mesuré** : premier *toy model actantiel spatial*, où source attractive et obstacles repulsifs font du rôle une grandeur lisible sur la trajectoire seule (capture, évasion, irréversibilité, switching). Deux animats sur le même champ — le réactif, qui suit le gradient instantané, et l'anticipateur `p̂`, qui vise le point d'interception. Le verdict est rendu **par régime, jamais agrégé** : l'anticipation gagne en balistique rapide (capture 0.072 contre 0.018 pour le réactif) et **perd** en erratique (0.332 contre 0.350) ; face aux baselines adverses du Cran A, l'anticipation 2D ne bat la persistance qu'en balistique (EQM 2.44 contre 14.95). Le contrôle d'ablation tranche : la marche aléatoire capture 0.000, elle ne porte aucune signature de rôle | Découverte | [08b](ICT-08b-LearnedValence-Python.ipynb) · [jumeau C#](ICT-08b-LearnedValence-CSharp.ipynb), [08c](ICT-08c-PregnanceAnimat-Python.ipynb), [08d](ICT-08d-InhibitedActionAnimat-Python.ipynb), [08e](ICT-08e-Value-of-Information-Animat-Python.ipynb) · [jumeau C#](ICT-08e-Value-of-Information-Animat-CSharp.ipynb) |

**Ce que vous saurez faire à l'issue de cette sous-série :**

1. **Lire un rôle** dans une trajectoire sans l'y avoir écrit (quatre grandeurs + contrôle d'ablation) ;
2. **Distinguer** une valence apprise d'une prédiction, et montrer que cette distinction est réfutable dans les deux sens ;
3. **Confronter** deux grandeurs qui *tiennent* — la prégnance $\pi$ et la représentation $\hat p$ — à une grandeur qui **s'effondre**, l'opérateur de workspace $W$ sous inhibition ;
4. **Décider** d'observer avant d'agir, à partir d'une valeur de l'information calculée par les organes du dépôt et non recalculée ici.

## Approfondissements

| Palier | Notebook | Ce qu'il ajoute |
|---|---|---|
| 08b | [ICT-08b-LearnedValence-Python](ICT-08b-LearnedValence-Python.ipynb) | La valence **acquise** plutôt que programmée : une règle de Rescorla-Wagner, $\Delta \pi_i = \mathrm{lr}\,(v_\text{source} - \pi_i)$, qui fait l'acquisition **et** l'extinction par la même erreur de prédiction. Trois verdicts sur banc désincarné (#7740) — le **transfert** (un neutre co-occurrent devient attractif, gain 0.9948, le contrôle non conditionné restant à 0.000), la **distinctesse** d'une prédiction (valence 0.995 pour une erreur de prédiction inchangée 0.0000, et le contrôle négatif couplé fait basculer le verdict à 0 : le banc peut échouer), la **réversibilité** (acquis 0.995, éteint 0.000) |
| 08c | [ICT-08c-PregnanceAnimat-Python](ICT-08c-PregnanceAnimat-Python.ipynb) | L'incarnation (**jambe C1**) : un animat qui se déplace, a faim, choisit. La porte scientifique est une **matrice de dissociation** — sur cinq graines, le ratio erreur $\hat p$ / persistance vaut 0.197 ± 0.042 en balistique contre 0.82 ± 0.12 en erratique (dégradation *relative*, pas effondrement), pendant que le conditionnement tient partout (transfert incarné 0.5125, engagement : chute d'entropie d'action 0.820, réversibilité : chute d'approche 0.692). $\hat q$ n'est pas un scalaire : le MSE explose là où l'énergie libre adaptative l'amortit (1.92 contre 2.71) et l'information prédictive chute |
| 08d | [ICT-08d-InhibitedActionAnimat-Python](ICT-08d-InhibitedActionAnimat-Python.ipynb) | Le versant négatif, l'échelle de Laborit (**jambe C2**) : c'est l'**inhibition de l'action**, et non le choc, qui pathologise l'animat. Quatre verdicts falsifiables sur un anneau à 9 états — **détection** de la contrôlabilité (erreur maximale 0.028 pour un seuil de 0.1), **rigidification** (entropie d'action de 1.097 à 0.268), **perte d'efficacité** (fraction-cible de 1.000 à 0.294) et **pont $I(R)$** (sous inhibition, l'action ne module plus la dette d'irréversibilité subie : effet 0.000, quand il vaut 3.000 à contrôle partiel ; la dette subie, elle, vaut 3.000 sous inhibition et 4.500 à contrôle total). Verdicts robustes sur les cinq graines 0, 1, 7, 42, 99 |
| 08e | [ICT-08e-Value-of-Information-Animat-Python](ICT-08e-Value-of-Information-Animat-Python.ipynb) | La mise en prix de l'observation (**greffe 3**) : ICT **pose** le problème, les organes natifs calculent. `ict.voi` et le comparateur cross-engine Infer.NET × PyMC rendent EVPI 390 000, EVSI 253 000 et EVSI net 193 000 pour un coût d'observation de 60 000 ; le contrôle break-even fait basculer la décision au coût 253 000, une observation non informative vaut 0, et le cas parapluie canonique restitue l'EVPI de référence 3.500 — l'animat sensoriel y vit à 10.7 % de l'information parfaite. Les deux moteurs s'accordent sur le même contrat JSON |

## Sous-séries

Cette sous-série n'en contient pas. Elle est elle-même une **sous-série** de la [série ICT](../README.md), dont le README porte la vue d'ensemble de l'arc et l'escalier entre les strates.

### Séparer ce qui compte, ce qui se voit et ce qui peut se faire

Dans [le modèle de prégnance](ICT-08c-PregnanceAnimat-Python.ipynb), suivez la préférence de l’agent lorsque la cible change de régime. En régime erratique, l’erreur de prédiction augmente mais reste inférieure à celle obtenue en prolongeant le dernier état observé. Le transfert, l’engagement et la réversibilité de la valence restent observables. Dans [l’expérience d’inhibition](ICT-08d-InhibitedActionAnimat-Python.ipynb), empêchez l’action tout en conservant le signal. Le coût mesuré sur l’anneau simulé renseigne sur cette boucle de contrôle.

Avec [l’observation payante](ICT-08e-Value-of-Information-Animat-Python.ipynb), il reste enfin à décider s’il vaut la peine d’acquérir l’information. Comme en [théorie de la décision](../../../Probas/DecisionTheory/README.md), comparez les gains des actions choisies avec et sans observation, puis retranchez son prix. L’analyse peut ainsi porter séparément sur l’apprentissage d’une préférence, la capacité de la suivre et la valeur d’un renseignement supplémentaire.

## Installation

- **Python 3.9+** et le cœur léger (`numpy`, `scipy`, `matplotlib`) : aucun des cinq carnets n'importe PyPhi, et aucun GPU n'est requis (numpy CPU pur).
- **Le package `ict/`** porte les calculs : `ict.valence` (ICT-08a), `ict.learned_valence` (ICT-08b), `ict.pregnance_animat` (ICT-08c), `ict.inhibited_action` (ICT-08d), `ict.voi` (ICT-08e). Il s'installe en mode editable depuis la racine du clone : `pip install -e MyIA.AI.Notebooks/IIT/ICT-Series`. Sans installation, les carnets s'exécutent aussi depuis ce dossier, où les imports résolvent.
- **Le comparateur cross-engine** d'ICT-08e (Infer.NET × PyMC sur le même contrat JSON) vit dans [`Probas/DecisionTheory/voi/`](../../../Probas/DecisionTheory/voi/) ; il n'est pas nécessaire pour la lecture du carnet, qui consomme l'interface close-form `ict.voi`.

## Pour aller plus loin

- **La série ICT** — la strate 3 en entier, et la marche complète : [README de la série](../README.md).
- **La matrice des dissociations** — la factorisation 4 objets $(s, q, \pi, W)$ qui nomme les grandeurs que cette sous-série manipule : [`docs/ict/dissociations-matrix.md`](../../../../docs/ict/dissociations-matrix.md).
- **Les organes de la décision** (pour ICT-08e) — [DecInfer-05](../../../Probas/DecisionTheory/DecInfer/DecInfer-05-Value-Information-CSharp.ipynb), [DecPyMC-05](../../../Probas/DecisionTheory/DecPyMC/DecPyMC-05-Value-Information-Python.ipynb) et [Actuariat-05](../../../Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb) : la mécanique de l'inférence bayésienne et de la valorisation.
- **La dette d'irréversibilité** $I(R)$ (pour ICT-08d) — [ICT-18 — Flèche du temps et réversibilisation](../ICT-18-ArrowOfTimeReversibilization-Python.ipynb).
- **La suite de la marche** — [ICT-09 — Morphodynamique stratégique d'Axelrod](../ICT-09-AxelrodStrategicMorphodynamics-Python.ipynb) : la prégnance devient tournoi.
- **Le cadrage de la série** — [ICT-0 — Cadrage](../ICT-0-Framing.md).

## Ressources

- [Série ICT — README](../README.md) : l'arc complet, les strates, les sous-séries.
- [ICT-0 — Cadrage de la série](../ICT-0-Framing.md) : le point d'entrée de la série.
- [Epic #4588 — ICT](https://github.com/jsboige/CoursIA/issues/4588) : la provenance de la sous-série.
- Modules consommés : [`ict/valence.py`](../ict/valence.py), [`ict/learned_valence.py`](../ict/learned_valence.py), [`ict/pregnance_animat.py`](../ict/pregnance_animat.py), [`ict/inhibited_action.py`](../ict/inhibited_action.py), [`ict/voi.py`](../ict/voi.py) — la lecture du code est possible pour chaque mesure.
- Le retour vers la [série ICT](../README.md) se fait depuis le dernier carnet (ICT-08e).
