# Causalité — À qui proposer un mentor ?

[↑ Probabilités](../README.md) · [Données du défi ACIC](data/acic2016/README.md)

Une école propose un mentorat. Parmi les élèves qui en bénéficient, 71 % réussissent. Parmi les autres, 32 % réussissent. Le conseil de l’école aimerait ouvrir le programme à tous. De combien le taux de réussite de l’école augmenterait-il ?

Avant de sortir votre calculatrice, regardez qui a déjà un mentor. Dans l’école fictive du [premier carnet](Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb), les élèves les plus aptes ont davantage de chances d’obtenir une place. Ils ont aussi davantage de chances de réussir. Et si l’école ouvre de nouvelles places demain, ceux qui ont déjà un mentor en auront toujours un.

Ces deux remarques vont changer la réponse. La première oblige à reconstruire une comparaison équitable. La seconde oblige à dire **entre quelles politiques et pour quelle population** on veut mesurer un effet. Vous retrouverez ces questions en passant d’un élève à un groupe, d’une décision ponctuelle à une succession de choix et d’un monde simulé, dont on connaît les règles, à des observations où la réponse à une autre décision restera inconnue.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir le raisonnement causal**, commencez par [les trois calculs du conseil](#les-trois-calculs-du-conseil). On peut lire le dessin et retrouver les différences de taux sur papier. Le dernier calcul se refait dans le carnet avec NumPy.
- **Pour préparer une étude**, écrivez ce que vous voulez comparer. Suivez les étapes 01 à 05 avec un graphe de vos hypothèses. Vous aurez besoin des probabilités conditionnelles et des bases de la régression.
- **Pour examiner une étude existante**, cherchez [le groupe de comparaison](#qui-peut-tenir-lieu-de-témoin), la date de départ et les personnes dont on perd la trace. Les étapes 06 à 09 montrent comment chacun de ces choix peut déplacer le résultat.
- **Pour comparer des modèles**, ouvrez [le corrigé du simulateur](#que-mesure-le-classement-des-modèles) après avoir choisi votre mesure d’erreur. Les deux détours sur les représentations et les effets conditionnels supposent une première pratique des réseaux de neurones.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [L’échelle de la causalité](Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb) | Observer un groupe, intervenir sur la population et retrouver un même élève dans une autre situation. | Découverte | [C# et Infer.NET](Causalite-00-Echelle-de-Pearl-Intro-CSharp.ipynb) |
| 01 | [Le calcul des interventions](Causalite-01-Calcul-Do-Python.ipynb) | Lire dans un graphe quelles observations peuvent renseigner sur une intervention. | Licence | [C#](Causalite-01-Calcul-Do-CSharp.ipynb) |
| 02 | [De la question à l’estimation avec DoWhy](Causalite-02-DoWhy-Estimand-Intervention-Python.ipynb) | Spécifier un effet, l’identifier, l’estimer puis chercher ce qui pourrait invalider le résultat. | Licence et master | [Un placebo rassurant](#deux-graphes-et-un-placebo) |
| 03 | [Le contrefactuel individuel](Causalite-03-DoWhy-Contrefactuel-Individuel-Python.ipynb) | Reconstruire ce qui explique une observation avant de modifier le traitement. | Master | [Le cas d’Alice](#retrouver-alice) |
| 04 | [Découvrir la structure](Causalite-04-DoWhy-Decouverte-Structure-Python.ipynb) | Repérer des graphes compatibles avec les mêmes indépendances statistiques. | Master | [04b](Causalite-04b-Apprentissage-Representation-Causale-Python.ipynb) |
| 05 | [Sensibilité à une cause commune cachée](Causalite-05-DoWhy-Sensibilite-Confondeur-Python.ipynb) | Mesurer quelle force d’association suffirait à remettre une conclusion en question. | Master | [Les variables manquantes](#si-le-dessin-lui-même-est-incertain) |
| 06 | [Quasi-expériences](Causalite-06-Quasi-Experimentales-Python.ipynb) | Chercher un témoin dans une trajectoire, une combinaison de groupes ou le voisinage d’un seuil. | Master | [C#](Causalite-06-Quasi-Experimentales-CSharp.ipynb) |
| 07 | [Variables instrumentales](Causalite-07-DoWhy-Instrument-Faible-Python.ipynb) | Séparer la force d’un instrument des conditions qui autorisent son emploi. | Master | [Une variation venue d’ailleurs](#qui-peut-tenir-lieu-de-témoin) |
| 08 | [Équité causale](Causalite-08-Equite-Causale-Python.ipynb) | Décomposer un écart entre groupes et préciser par quels chemins il se forme. | Master | [L’identité qui résiste à une erreur](#une-décomposition-toujours-juste) |
| 09 | [Émuler un essai cible](Causalite-09-Hernan-Emulation-Essai-Cible-Python.ipynb) | Définir les stratégies, le suivi et le sort des observations manquantes dès le départ. | Master | [Deux visites](#quand-la-décision-se-répète) |
| 10 | [Sciences sociales et sujets simulés](Causalite-10-Science-Sociale-Automatisee-Python.ipynb) | Faire varier une offre et examiner ce qui gouverne les réponses d’un vendeur simulé. | Master | [10b](Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb) |

## Approfondissements — De la licence à la recherche

### Les trois calculs du conseil

Dans le 00, chaque flèche décrit une dépendance introduite par le programme qui engendre les données.

```mermaid
flowchart LR
    Z["Aptitude Z"] --> X["Mentorat X"]
    Z --> M["Effort M"]
    Z --> Y["Réussite Y"]
    X --> M
    M --> Y
```

**Que voit-on aujourd’hui ?** Dans la simulation Python, les taux de réussite valent 70,78 % avec mentor et 32,21 % sans mentor. La différence atteint **38,57 points**. Pour obtenir ces taux, on a trié les élèves sur la valeur de `X`. Remontez la flèche qui entre dans `X`. Ce tri a aussi modifié la répartition des aptitudes.

**Que se passerait-il si tout le monde avait un mentor, comparé à une école où personne n’en aurait ?** Attribuer une place à tous revient à fixer `X` à 1. On écrit `do(X=1)`. La flèche de `Z` vers `X` disparaît. L’aptitude continue de jouer sur l’effort et la réussite.

Pour approcher cette comparaison avec les observations, le carnet répartit les élèves en dix groupes d’aptitude. Dans chaque groupe, il estime un taux avec mentor et un taux sans mentor. Il fait ensuite les deux moyennes en donnant à chaque groupe le même poids dans les deux calculs, sa part dans l’école. On obtient 60,63 % contre 40,39 %, soit **20,24 points**. Il faut que les deux situations soient représentées dans chaque groupe. À l’intérieur d’une tranche, les aptitudes peuvent encore différer.

**Que gagnerait-on à généraliser le programme actuel ?** Cette fois, la référence est l’école d’aujourd’hui, où certains élèves ont déjà un mentor. Le simulateur nous donne un privilège rare. On peut reprendre chaque ligne avec la même aptitude, la même part imprévisible d’effort et le même tirage de réussite. Ajoutez ce calcul après la génération de `X` et `Y` dans le 00 Python.

```python
def reussite(mentorat):
    effort = 0.7 * mentorat + 0.2 * Z + eps_M
    logit = 1.5 * effort + 0.8 * Z - 0.5
    return (U_Y < 1 / (1 + np.exp(-logit))).astype(int)

assert np.array_equal(reussite(X), Y)
print(Y.mean(), reussite(1).mean(), reussite(0).mean())
print((reussite(1) - Y).mean())
```

Avec la graine 42 du carnet, on passe de 49,204 % aujourd’hui à 60,053 % si tous ont un mentor. Le gain vaut **10,849 points** pour l’ensemble de l’école. Retrouvez-le en multipliant la proportion d’élèves sans mentor par leur gain moyen. Que suppose ce calcul sur le temps qu’un mentor pourra consacrer à chaque élève une fois le programme élargi ?

Le même code permet de contrôler le deuxième calcul. Si personne n’a de mentor, le taux vaut 40,947 %. L’écart entre les deux interventions est donc de 19,106 points sur ces mêmes tirages. Les 20,24 points obtenus par ajustement étaient une estimation. Refaites-la avec cinq, puis vingt tranches. À quel moment les groupes deviennent-ils trop petits pour que la comparaison reste fiable ?

Le [00 C#](Causalite-00-Echelle-de-Pearl-Intro-CSharp.ipynb) propose un autre contrôle. L’estimation ajustée par simulation donne 19,99 points. Le passage de messages dans Infer.NET donne 20,54 points. Comparez les quantités visées, les tirages et les approximations de chaque méthode avant de fixer une tolérance.

### Retrouver Alice

Alice a réussi sans mentor. Aurait-elle réussi avec un mentor ? Dans le 00, on sait quelque chose de son tirage `U_Y`. Il était inférieur à sa probabilité de réussite sans mentor. L’intervention ajoute 0,7 à l’effort et donc 1,05 au score `logit`. La probabilité augmente. Le même tirage passe encore sous le nouveau seuil.

Voilà pourquoi toutes les lignes sélectionnées dans la cellule consacrée à Alice donnent une réussite sous intervention. Tirer de nouveau `U_Y` ferait perdre l’information que sa réussite nous avait apportée. La certitude de la réponse tient aux équations de ce monde fictif.

Dans le [03](Causalite-03-DoWhy-Contrefactuel-Individuel-Python.ipynb), l’effet varie avec le profil et l’intensité du traitement. En comparant la situation observée au retrait du traitement, on trouve des écarts de +3,35 et −1,61 pour deux étudiants. Pour le premier, l’écart estimé tombe à +0,12 quand on remplace le mécanisme polynomial par un modèle linéaire. Sur quelle observation pourriez-vous éprouver la forme de ce mécanisme, alors que le même étudiant ne peut vivre les deux histoires ?

### Deux graphes et un placebo

Le [01](Causalite-01-Calcul-Do-Python.ipynb) donne un nom à l’opération réalisée sur l’aptitude. L’**ajustement par la porte arrière** bloque les chemins qui remontent une flèche entrant dans le traitement. Dans l’école, ajuster aussi sur l’effort couperait le chemin même par lequel on cherche à mesurer l’effet du mentorat. Dans un autre graphe, un médiateur observé peut au contraire permettre une identification par la **porte avant**. Cherchez dans ce second exemple ce qui se passerait si un effet direct contournait le médiateur.

Identifier un effet, c’est trouver comment l’exprimer à partir de la loi des observations sous les hypothèses que l’on accepte. Estimer cet effet, c’est calculer une valeur à partir d’un échantillon. Dans le [01 C#](Causalite-01-Calcul-Do-CSharp.ipynb), retrouvez cette frontière entre le test de séparation dans le graphe et la résolution du système linéaire. Dans la suite du carnet, deux modèles reproduisent les mêmes statistiques d’observation à l’erreur de simulation près. Fixer `X` à 1 donne pourtant une moyenne de `Y` proche de 0,8 dans l’un et de zéro dans l’autre.

Le [02](Causalite-02-DoWhy-Estimand-Intervention-Python.ipynb) fait travailler DoWhy sur une rééducation simulée. La gravité initiale intervient dans l’accès au protocole et dans la récupération. Le simulateur donne une référence de 2,390 points. Cachez la colonne du milieu avant de lire celle de droite.

| Graphe fourni au logiciel | Effet estimé | Effet après remplacement du traitement par un placebo |
|---|---:|---:|
| A, avec l’ajustement requis | 2,382 | +0,005 |
| C, qui néglige la confusion | 3,274 | −0,002 |

Le placebo donne presque zéro dans les deux cas. Un test de réfutation ne renseigne que sur les erreurs auxquelles il est sensible. Pour défendre le choix de A, il faut retourner à la façon dont les personnes accèdent au protocole.

### Si le dessin lui-même est incertain

Dans le [04](Causalite-04-DoWhy-Decouverte-Structure-Python.ipynb), l’algorithme PC retrouve les voisinages du graphe simulé. Il reste deux arêtes sans orientation, `C–X` et `X–M`. Dessinez les trois prolongements proposés dans le carnet. L’un demande d’ajuster sur `C`, l’autre sur `M`, le dernier ne demande aucun ajustement. Les effets estimés valent respectivement 0,812, 0,219 et 1,046. La référence du générateur vaut 0,8.

De nouvelles observations peuvent aider à détecter une dépendance ténue. Elles laissent entières les ambiguïtés que les indépendances seules ne permettent pas de lever. LiNGAM mobilise des hypothèses supplémentaires, notamment sur la distribution des bruits. Refaites l’expérience avec des bruits gaussiens. Qu’est-ce qui, dans les sorties, vous avertit que les orientations sont devenues fragiles ?

Dans le [04b, apprentissage des représentations causales](Causalite-04b-Apprentissage-Representation-Causale-Python.ipynb), le doute gagne les sommets eux-mêmes. Tournez les axes de la représentation apprise. La qualité de reconstruction reste constante alors que le recouvrement avec les facteurs du simulateur varie de 0,6724 à 0,8848. Pour retrouver les axes, on peut chercher des relations rares entre facteurs, des composantes indépendantes ou une régularité temporelle. Comparez chaque critère à des axes tirés au hasard dans le même sous-espace. Dans le monde multimodal, la parcimonie franchit les seuils sur une seule des trois graines. Quels résultats auriez-vous publiés en ne gardant que celle-là ?

Le [05](Causalite-05-DoWhy-Sensibilite-Confondeur-Python.ipynb) cache une cause commune `U`. Avec les variables accessibles, on estime 1,159. En révélant `U`, on obtient 0,532 pour un effet simulé de 0,5. Dans une étude où cette seconde lecture est impossible, on peut demander quelle association entre cause cachée, traitement et réponse suffirait à expliquer le résultat. Suivez la conversion en risque relatif avant de lire l’*E-value* de 2,98. Dans l’exercice d’appariement, le paramètre Γ porte sur les chances relatives de recevoir le traitement au sein d’une paire. Les deux nombres se lisent sur des échelles différentes.

### Qui peut tenir lieu de témoin

Supposons que certaines écoles aient étendu leur programme avant les autres. Même si vous ignorez le niveau de chaque élève, vous disposez peut-être de résultats antérieurs à la réforme. Le [06](Causalite-06-Quasi-Experimentales-Python.ipynb) donne un petit panel simulé où essayer ce raisonnement.

| Groupe | Avant | Après | Variation |
|---|---:|---:|---:|
| Traité | 14,133 | 21,298 | +7,165 |
| Témoin | 12,208 | 16,175 | +3,967 |

La différence des différences vaut 3,198. La progression du groupe témoin sert à reconstruire celle qu’aurait connue le groupe traité en l’absence de réforme. C’est l’hypothèse des **tendances parallèles**. Dans la seconde simulation, le groupe traité progressait déjà plus vite. Le même calcul donne 6,398 alors que le programme ajoute toujours trois points.

Placez une fausse réforme avant la vraie. Vous trouverez −0,129 sur le premier panel et +1,871 sur le second. Le second chiffre donne une raison de douter. Le premier laisse ouverte la question de ce qui se serait passé après la réforme.

- Le **contrôle synthétique** compose un témoin à partir de plusieurs trajectoires. Dans le [06 C#](Causalite-06-Quasi-Experimentales-CSharp.ipynb), examinez la perte et les poids en fin d’optimisation. Comparez ensuite les trajectoires avant de lire l’effet.
- La **régression sur discontinuité** compare les observations juste de part et d’autre d’un seuil d’accès. Élargissez la fenêtre. Que gagne-t-on en précision et que risque-t-on de comparer ?
- Une **variable instrumentale** fait varier l’accès au traitement. Pour servir d’instrument, elle doit aussi être indépendante des causes non observées pertinentes et agir sur la réponse uniquement par le traitement. Dans le [07](Causalite-07-DoWhy-Instrument-Faible-Python.ipynb), la statistique F de première étape passe de 2 333,75 à 6,71 quand on affaiblit l’instrument. L’écart-type des estimations passe de 0,041 à 20,876. Rétablissez un instrument fort puis ajoutez un effet direct sur la réponse. Quelle condition vient de céder alors même que la première étape reste convaincante ?

### Une décomposition toujours juste

Le [08](Causalite-08-Equite-Causale-Python.ipynb) part d’un écart observé de 0,8438 entre deux groupes. Le générateur attribue 0,5 à l’effet total. Le reste tient à la composition des groupes. Pour isoler le chemin direct, il faut imaginer ce que deviendrait le résultat si une caractéristique changeait tandis que le médiateur gardait la valeur qu’il aurait eue dans la situation de référence.

Avec le sens de comparaison choisi dans le carnet, on soustrait l’effet indirect à l’effet direct. On retrouve `0,3 − (−0,2) = 0,5`. Puis la cellule de contrôle remplace par des zéros le résultat contrefactuel `Y1_W0`, commun aux deux termes. Les deux termes deviennent −0,0001 et −0,5001. Leur différence vaut encore 0,5. La même erreur figure dans les deux termes et s’annule. Quel contrôle séparé imagineriez-vous pour la rendre visible ?

Dans les données de crédit, le rapport des taux d’accord affiché vaut 0,897. Essayez d’écrire une phrase qui décrit cette observation, puis une seconde qui proposerait un mécanisme pour l’expliquer. Quelles informations supplémentaires vous engagez-vous à défendre dans la seconde ?

### Quand la décision se répète

Au [09](Causalite-09-Hernan-Emulation-Essai-Cible-Python.ipynb), la douleur mesurée à la seconde visite dépend du premier traitement et influence le suivant. L’ignorer laisse une cause commune du nouveau traitement et du résultat. La fixer dans une régression peut effacer une partie de l’effet du premier traitement.

Commencez par écrire le protocole de l’essai que l’on aimerait conduire. Qui entre dans l’étude ? À quelle date ? Quelles stratégies compare-t-on et jusqu’à quand suit-on les participants ? Dans la simulation, traiter à chaque visite ou ne jamais traiter donne un contraste de +0,6766. En se limitant aux personnes suivies jusqu’au bout qui ont effectivement reçu le traitement aux deux visites ou à aucune, on obtient +3,3194. On a ainsi exclu à la fois les personnes perdues de vue et celles qui ont changé de traitement.

La **g-formule** simule les trajectoires sous chacune des stratégies. La **pondération inverse** tient compte de la probabilité de suivre la stratégie observée et de rester dans l’étude compte tenu de son histoire. Sur la réplique présentée, les estimations valent +0,7872 et +1,2090. Pour les départager, allez au tableau des répétitions. Le biais et l’erreur quadratique y résument les répliques. La colonne de couverture indique seulement si l’intervalle calculé sur une réplique contient la référence. Comment mesureriez-vous une fréquence de couverture ?

### Que mesure le classement des modèles

Le [10](Causalite-10-Science-Sociale-Automatisee-Python.ipynb) demande à un modèle de langage s’il vendrait une tasse. Deux versions quantifiées du même modèle répondent à chaque offre. Les réponses enregistrées respectent toutes le format `ACCEPT` ou `DECLINE`. La version GPTQ accepte tout. Le parseur a donc parfaitement réussi sa tâche. Que peut-on encore apprendre sur la sensibilité de ce vendeur au prix ? Avec la version AWQ, comparez les graines puis changez le libellé à offre constante. Vous étudiez le comportement d’un simulateur. Pour extrapoler à des vendeurs humains, il faudrait des observations sur ces vendeurs.

Le [10b, effets conditionnels avec TARNet et CFRNet](Causalite-10b-ML-CATE-CFRNet-TARNet-Python.ipynb), inverse le rôle du simulateur. Il fournit cette fois le corrigé qui manque dans une étude ordinaire. Le modèle apprend sur le résultat du traitement effectivement reçu. Au moment de le juger, on peut consulter les espérances sous les deux traitements pour chaque profil.

L’erreur sur l’effet moyen (ATE) autorise les surestimations à compenser les sous-estimations. La PEHE prend ici la racine de la moyenne des erreurs au carré sur les effets conditionnels. Pour les deux mesures, une petite valeur est préférable.

| Données semi-synthétiques | Méthode | PEHE médiane | Erreur médiane sur l’effet moyen |
|---|---|---:|---:|
| IHDP | TARNet | 0,281 | 0,116 |
| IHDP | T-Learner | 0,801 | 0,046 |
| ACIC, scénario 1 | TARNet | 1,519 | 0,291 |
| ACIC, scénario 1 | T-Learner | 1,039 | 0,399 |

Pour chaque jeu de données, classez les méthodes selon une colonne puis selon l’autre. Comparez ensuite les classements entre les jeux de données. Les effets de référence ont des dispersions différentes. Quel modèle choisiriez-vous pour chiffrer le gain moyen de l’école ? Et pour chercher les profils qui gagneraient le plus ? Sur IHDP, retirez aussi le *dropout* et la pénalité L2 de TARNet, à durée d’apprentissage fixée à 500 époques. La PEHE médiane passe de 0,281 à 1,484 tandis que l’erreur d’apprentissage diminue.

La [notice du défi ACIC](data/acic2016/README.md) propose un témoin que l’on peut calculer sans réseau de neurones. Annoncez le véritable effet moyen à tout le monde. Vous avez raison en moyenne par construction. Dans le premier scénario, sur l’ensemble des lignes, votre PEHE vaut pourtant 3,98. Avant toute comparaison avec le tableau du carnet, recalculez cette constante et son erreur sur les mêmes lignes de test.

## Installation et prérequis

Les valeurs citées proviennent des sorties enregistrées, sauf le calcul supplémentaire du conseil, à refaire dans le 00. Les cellules d’exercice marquées `TODO` ou `pass` sont à compléter. Pour conserver un point de comparaison, travaillez sur une copie et gardez le dossier de la série comme répertoire courant.

Pour le mentorat en Python, un environnement isolé avec Jupyter, NumPy, Matplotlib et NetworkX suffit.

```bash
python -m pip install jupyter numpy matplotlib networkx
jupyter notebook Causalite-00-Echelle-de-Pearl-Intro-Python.ipynb
```

- **Noyaux.** Les carnets Python indiquent `python3`, sauf les étapes 04, 05, 06 et 07, qui indiquent `coursia-ml-training`. Le détour 04b indique `python3`. Pour les versions C# des étapes 00, 01 et 06, choisissez `.net-csharp` dans .NET Interactive.
- **Bibliothèques.** Consultez les [dépendances de Probabilités](../requirements.txt). DoWhy intervient dès le 01 Python, `causal-learn` dans le 04, PyTorch dans les deux détours. Vérifiez aussi `statsmodels` pour le 06 et `requests` pour le 10.
- **Fichiers.** Conservez les modules locaux à côté des carnets, notamment [les mécanismes du 03](dowhy_organs.py), [la découverte du graphe](dowhy_discovery_organs.py), [les représentations](causal_representation_organs.py), [la sensibilité](dowhy_sensitivity_organs.py), [les panels simulés](causal_organs.py), [les instruments](dowhy_iv_organs.py) et [l’équité](fairness_organs.py). Le 10b lit [IHDP](data/ihdp/ihdp_npci_1.csv) et les [fichiers ACIC](data/acic2016/README.md) fournis dans le dépôt.
- **Génération.** Les sorties du 10 se lisent hors ligne. Une nouvelle campagne suppose de disposer des modèles et de configurer leurs serveurs de génération dans le carnet.

## Pour aller plus loin — Recherche

### Une autre école peut-elle reprendre le résultat

Dans le 01, une expérience randomisée donne 1,029 sur les participants pour un effet de 0,800 dans la population visée. Le tirage au sort répartit le traitement entre les participants. Il laisse intacte la façon dont ces derniers sont entrés dans l’étude. La pondération par l’inverse de la probabilité de sélection donne 0,808 en Python et 0,797 en C#.

Revenez au conseil de l’école. Imaginez que seuls les élèves les plus aptes aient participé à une expérience pilote. Que pouvez-vous transporter vers les élèves moins bien représentés ? Que feriez-vous si une tranche d’aptitude entière manquait ? Comparez la pondération à un transport par strates, puis précisez quelle nouvelle collecte d’observations réduirait l’incertitude la plus importante pour la décision.

<details>
<summary>Choisir une expérience de recherche et un résultat à rapporter</summary>

| Point de départ | Modification | Résultat à rapporter |
|---|---|---|
| 01 et 02 | Introduire la motivation comme seconde cause commune, puis la retirer du graphe. | Chemins rouverts, effet estimé, écart à la référence et résultat du placebo. |
| 03 et 04 | Changer de graine puis d’effectif en conservant les équations. | Variabilité des effets par sous-groupe et orientations qui demeurent indécidables. |
| 04b et 05 | Déplacer un seuil de décision ou affaiblir l’effet simulé. | Résultats par graine, hypothèse mise à l’épreuve et première valeur qui renverse le verdict. |
| 06 et 07 | Rendre l’accès au traitement probable de part et d’autre du seuil, avec un saut de probabilité à la frontière. | Sauts du résultat et du recours au traitement, leur rapport et la population concernée. |
| 08 et 09 | Introduire une interaction dans la réponse, puis une visite supplémentaire dans le suivi. | Décomposition qui reste vérifiable et stratégie dont on mesure désormais l’effet. |
| 10 et 10b | Perturber le texte des réponses sur une copie, puis faire varier la pénalité de CFRNet dans l’autre expérience. | Sensibilité au décodage dans le premier cas et à la régularisation dans le second, à données constantes. |

</details>

## Ressources — Tous niveaux

Pour suivre une intervention dans d’autres langages, comparez [les graphes de facteurs avec Infer.NET](../Infer/Infer-05-Causal-Inference.ipynb), [l’opérateur `pm.do` dans PyMC](../PyMC/PyMC-05-Causal-Inference.ipynb) et [le baromètre de Tweety](../../SymbolicAI/Tweety/Tweety-11-Causal-Python.ipynb). Repérez à chaque fois quelle dépendance disparaît et ce qui reste aléatoire. Le carnet sur [l’émergence causale](../../IIT/ICT-Series/ICT-04-CausalEmergence-Python.ipynb) ouvre une autre question. À quelle échelle faut-il décrire un système pour que ses transitions deviennent plus informatives ?
