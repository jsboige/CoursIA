---
pagetitle: "Droit — des règles écrites aux calculs contrôlés"
---

[↑ Sciences et calcul](../README.md) · [Parcours de notebooks](../../README.md) · [Modèles en physique](../Physique/README.md) · [Modèles en biologie](../Biologie/README.md)

# Droit — des règles écrites aux calculs contrôlés

Cette série étudie la traduction de règles écrites en hypothèses explicites, puis leur contrôle par le calcul. Là où la physique et la biologie contrôlent un modèle du monde, le droit contrôle ici un modèle d'une norme : la question porte sur la lecture retenue du texte. Son premier pilote propose des carnets jumeaux en Python, C# et Rust, consacrés aux successions de CDD sur un calendrier fictif. Les résultats décrivent les conséquences du modèle choisi et ne constituent pas des avis juridiques.

## Que change une exception dans un calendrier de contrats ?

Sur un poste fictif, un premier contrat à durée déterminée (CDD) couvre six jours d'ouverture. Le même salarié doit assurer un nouveau remplacement dès le jour suivant. Dans le carnet, le programme accepte cet enchaînement. On change une seule hypothèse de lecture du code du travail, on lui soumet les mêmes dates, et il le refuse.

Les deux réponses sont reproductibles. Pour les départager, il faut revenir au texte et retrouver l'endroit où une interprétation a pris la forme d'une condition dans le programme. C'est l'objet de cette étude. Vous y apprendrez à **rendre visible un choix d'interprétation**, à en mesurer les conséquences et à vérifier que le calcul applique bien les règles que vous lui avez données.

L'expérience porte sur des calendriers fictifs. Chaque verdict vaut dans le modèle choisi. La qualification juridique d'une situation réelle demande d'autres sources et un examen professionnel.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Si vous partez du droit, lisez les deux conditions ci-dessous puis prédisez le sort du calendrier C. Si vous partez de la programmation, cherchez [ce qu'il faut mémoriser](#ce-que-la-date-de-fin-ne-dit-pas). Pour comparer les langages, partez du même calendrier et des mêmes hypothèses.

## Méthode et cadrage du pilote

Le parcours distingue cinq étapes :

1. **Modèle** : expliciter les hypothèses et les interprétations concurrentes.
2. **Calcul** : construire les enchaînements et rechercher un témoin maximal.
3. **Contrôle indépendant** : confronter les résultats à des verdicts manuels et à une énumération sans mémoïsation.
4. **Contre-témoin** : soumettre une variante volontairement fautive au même contrôle.
5. **Statut** : distinguer les résultats mesurés, les sources citées et les questions d'interprétation ouvertes.

La série applique le [contrat des cinq points du hub](../README.md#méthode--le-contrat-des-cinq-points). Ici le calcul part de zéro à partir des hypothèses déclarées, le contrôle indépendant est un verdict manuel ou une énumération sans mémoïsation, et les calendriers sont fictifs : la donnée simulée vient d'abord.

Ce pilote correspond à la phase 0 de la [recette #29888](https://github.com/jsboige/CoursIA/issues/29888), présentée à la maîtrise d'ouvrage pour examen. Une phase A vers des propriétés formellement démontrées est envisagée selon le cadrage de cette recette ; elle ne constitue pas un résultat déjà livré. Les sorties enregistrées sont consultables sans ré-exécution, et la comparaison des langages ne remplace pas le contrôle indépendant.

### Statut et gouvernance

- La spécification définitive dépend des réponses de la maîtrise d'ouvrage au canevas de cadrage de #29888 : le pilote est présenté pour examen, non comme une série achevée.
- Un carnet livré est exécuté de bout en bout avec ses sorties réelles committées ; les totaux de la série relèvent du catalogue généré, pas de ce README.
- Les verdicts restent relatifs aux hypothèses du modèle : la série enseigne leur formalisation et leur contrôle, sans fournir de conseil juridique.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Successions de CDD et recherche bornée en [Python](Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb), [C#](Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb) ou [Rust](Droit-01-Successions-CDD-Recherche-Bornee-Rust.ipynb) | Passer d'une exception à deux calculs possibles, construire une chaîne maximale de contrats et éprouver le résultat par énumération. | Licence, conditions et boucles dans le langage choisi | [Contrôles](#quatre-calendriers-à-juger-à-la-main) · [Exercices](#trois-expériences-à-compléter) · [Contournements fiscaux](#niches-et-contournements-fiscaux) |

### Deux questions entre deux contrats

On suit un seul poste et un seul salarié. Chaque contrat a un début, une durée totale renouvellements compris et un motif choisi dans une liste réduite inspirée de l'article L. 1242-2. Les jours d'ouverture de l'entreprise sont numérotés à partir de zéro. Un contrat de six jours qui commence au jour 0 occupe donc les jours 0 à 5. **Sa fin désigne le premier jour libre**, le jour 6.

1. **Peut-on enchaîner sans interruption ?** Pour représenter la poursuite de la relation de travail, le carnet traduit les articles L. 1243-11 et L. 1244-1 par une première condition. Si l'écart est nul, seuls les motifs « remplacement » et « saisonnier » du contrat suivant passent ce contrôle.
2. **Combien de jours faut-il laisser libres ?** Pour étudier la carence associée à L. 1244-3, le carnet choisit comme paramètre le tiers de la durée du contrat précédent, arrondi à l'entier supérieur. Cette formule d'exercice donne deux jours après un contrat de six jours. Elle reste à confronter aux dispositions applicables.

La frontière de carence désigne l'écart minimal requis entre deux contrats pour une paire de motifs et une lecture donnée. La différence entre les lectures tient à la seconde question. Dans `exemption`, le modèle dispense aussi de carence les deux motifs retenus pour l'enchaînement immédiat. Dans `toujours`, la carence s'applique à tous les motifs.

| Après six jours de contrat, quel est le motif du suivant ? | Écart minimal dans `exemption` | Écart minimal dans `toujours` |
|---|---:|---:|
| Remplacement | 0 jour | 2 jours |
| Emploi saisonnier | 0 jour | 2 jours |
| Accroissement d'activité | 2 jours | 2 jours |

### Ce que devient le calendrier entier

Sur 24 jours d'ouverture, les durées possibles sont 2, 3, 6 et 9 jours. En tenant compte des dates de début et des motifs, le programme construit 240 contrats possibles. Une fois les chevauchements écartés, **18 360 paires restent à examiner** dans chaque lecture. Les deux conditions précédentes déterminent lesquelles peuvent se suivre.

La programmation dynamique cherche ensuite le plus grand nombre de contrats que l'on peut enchaîner. Elle conserve une chaîne qui atteint ce maximum, appelée *témoin*. Les sorties Python et C# permettent de la rejouer paire par paire.

| Lecture | Maximum de CDD | Jours couverts par le témoin | Débuts des premiers contrats de deux jours |
|---|---:|---:|---|
| `exemption` | 12 | 24 sur 24 | 0, 2, 4, 6… |
| `toujours` | 8 | 16 sur 24 | 0, 3, 6, 9… |

La recherche maximise le **nombre de contrats**. La couverture se lit ensuite sur le témoin obtenu : 24 jours couverts sur 24 si l'exemption est retenue, contre 16 si la carence est toujours exigée, soit respectivement des taux de couverture de 100 % et deux tiers. Le fait qu'un enchaînement accepté par les deux conditions puisse couvrir tous les jours invite à rouvrir l'article L. 1242-1. Quel sens donner à « pourvoir durablement » un emploi ? Le programme ne fixe aucun seuil pour cette qualification.

## Approfondissements — Licence avancée

### Quatre calendriers à juger à la main

Les versions suivent la même démarche en cinq temps. On pose le modèle, on calcule, on contrôle par une autre méthode, on met le contrôle à l'épreuve avec une variante fautive, puis on distingue ce qui est mesuré, cité ou encore ouvert.

Dans chaque ligne ci-dessous, le premier contrat occupe les jours 0 à 5. Masquez les deux dernières colonnes et déduisez le verdict de l'écart et du motif du contrat suivant.

| Calendrier | Du premier motif au second | Début du second | `exemption` | `toujours` |
|---|---|---:|---|---|
| A | Remplacement puis remplacement | 8 | Accepté | Accepté |
| B | Remplacement puis accroissement | 7 | Refusé | Refusé |
| C | Remplacement puis remplacement | 6 | Accepté | Refusé |
| D | Accroissement puis accroissement | 8 | Accepté | Accepté |

Le calendrier C isole l'effet de l'exception. Le D vérifie un détail de traduction décisif pour le programmeur. Un écart **égal** au délai suffit.

### Ce que la date de fin ne dit pas

Deux contrats finissent le même jour. L'un a duré deux jours, l'autre six. La formule du carnet leur associe respectivement un et deux jours de carence. Réutiliser aveuglément le calcul effectué pour le premier risquerait donc d'accorder au second un enchaînement interdit.

Pour contrôler la recherche, le carnet ramène l'horizon à douze jours et énumère les chaînes sans réutiliser les résultats intermédiaires. Cette méthode confirme les maxima de la programmation dynamique, six contrats sous `exemption` et quatre sous `toujours`.

La variante volontairement fautive mémorise seulement le jour de fin, retient la carence minimale et autorise les enchaînements immédiats sans vérifier le motif. Elle annonce six contrats dans les deux cas. Un essai limité à `exemption` aurait laissé passer l'erreur. L'accord entre deux traductions du même programme, en Python et en C#, aurait pu la laisser passer lui aussi.

### Trois expériences à compléter

- **Modifier le délai.** Essayez une règle de branche fictive de deux jours fixes, en lien avec L. 1244-4. Après le cas de six jours, testez une durée pour laquelle le nouveau délai diffère de l'ancien.
- **Prédire le calendrier E.** Un contrat saisonnier de trois jours est suivi sans interruption d'un remplacement de six jours. Écrivez les deux verdicts attendus avant de les comparer au calcul.
- **Additionner les écarts.** Complétez `ecart_cumule` et `borne_carence_cumulee`, les calculs de l'écart cumulé et de la somme des carences. Dans la lecture `toujours`, l'écart cumulé est au moins égal à cette somme ; pourquoi faut-il exclure le dernier contrat de cette seconde somme ?

### Niches et contournements fiscaux

Le carnet Droit-02, en [Python](Droit-02-Contournements-Fiscaux-Regle-Trou-Plafond-Python.ipynb) ou en [Rust](Droit-02-Contournements-Fiscaux-Regle-Trou-Plafond-Rust.ipynb) · [C#](Droit-02-Contournements-Fiscaux-Regle-Trou-Plafond-CSharp.ipynb), applique la même démarche en cinq temps à un régime d'épargne **fictif**, écrit pour le carnet et inspiré de la méthode du [travail sur les règles fiscales](../../GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb). On lit la règle article par article, on traduit chaque opération autorisée en code, puis une recherche bornée énumère les séquences licites. Elle trouve un plan que la lettre autorise sans que personne l'ait décrit. Un invariant, argumenté opération par opération et testé depuis les positions visitées, montre qu'aucune séquence ne fait mieux : c'est le plafond. On rédige alors la correction, on mesure l'effet induit qu'elle crée sur les cas légitimes, et un contre-témoin montre ce qu'une correction à moitié rédigée laisse passer.

Le jumeau [Droit-02 en C#](Droit-02-Contournements-Fiscaux-Regle-Trou-Plafond-CSharp.ipynb) suit la même démarche sous le kernel `.net-csharp` (.NET Interactive), avec la seule bibliothèque standard .NET : l'état et la règle y sont deux `record` (`Etat`, `Regle`), les opérations licites et la recherche bornée sont écrites dans les cellules, et neuf cellules de code sur dix rendent les mêmes sorties que la version Python — la dixième est le message de l'exercice 1 non complété, qui nomme la fonction C# `PlafondAtteignable`. Les trois exercices sont les mêmes, énoncés et indices dans la syntaxe C#.

Les trois versions n'emploient que la bibliothèque standard de leur langage et proposent trois exercices. Aucune règle du carnet n'existe dans un code réel. La qualification d'une opération réelle demande le texte en vigueur, la doctrine et un examen professionnel.

### Compter la prescription extinctive

Le carnet [Droit-05](Droit-05-Prescription-Extinctive-Compter-Des-Delais-Python.ipynb) · [jumeau Rust](Droit-05-Prescription-Extinctive-Compter-Des-Delais-Rust.ipynb) · [jumeau C#](Droit-05-Prescription-Extinctive-Compter-Des-Delais-CSharp.ipynb), en Python (bibliothèque standard uniquement), applique la même démarche à un délai plutôt qu'à un calendrier de contrats : le délai de cinq ans de l'article 2224, son point de départ à la connaissance des faits, la computation en jours pleins jusqu'au dernier jour utile (articles 2228 et 2229, Cass. 1re civile, 12 décembre 2018, n° 17-25.697), les interruptions des articles 2240 à 2244 qui le repartent de zéro, les suspensions qui le gèlent, et le plafond de vingt ans de l'article 2232, qui court depuis la naissance du droit et ne se repousse pas. Un calcul événementiel est confronté à une simulation jour par jour ; un variant qui oublie les suspensions donne des échéances trop tôt et sert de contre-témoin. Trois expériences à compléter. Tous les faits sont fictifs et les articles sont cités par leur numéro ; le carnet calcule des dates, pas des droits.

Le jumeau [Droit-05 en C#](Droit-05-Prescription-Extinctive-Compter-Des-Delais-CSharp.ipynb) suit le même plan sous le kernel `.net-csharp` (.NET Interactive), avec la seule bibliothèque standard .NET : `Parametres`, `Interruption` et `Suspension` y sont des `record`, les dates viennent de `DateOnly`, le calcul événementiel et la simulation jour par jour sont écrits dans les cellules, et les neuf cellules de code rendent les mêmes sorties que la version Python. Les trois expériences sont les mêmes, avec leurs indices dans la syntaxe C#.

### Un dossier qui se contredit — Maintien de la vérité

Le carnet [Droit-03](Droit-03-Maintien-Verite-ATMS-Python.ipynb) · [jumeau C#](Droit-03-Maintien-Verite-ATMS-CSharp.ipynb) · [jumeau Rust](Droit-03-Maintien-Verite-ATMS-Rust.ipynb), en Python (bibliothèque standard uniquement), applique la même démarche à un dossier plutôt qu'à un calendrier : un bordereau de livraison contesté, des pièces supposées une à une, et des conclusions qui ne sont ni vraies ni fausses mais **étiquetées** par les ensembles de pièces sous lesquels elles restent dérivables. Le carnet appelle l'organe natif du dépôt pour cette mécanique — un maintien de la vérité par environnements, dans la série SymbolicAI/ArgumentAnalysis — et lui pose un dossier fictif : une contradiction entre deux pièces, deux façons de la résoudre, et une situation où le modèle ne peut pas trancher. Trois expériences à compléter. Le jumeau C#, lui, ne charge aucun paquet : son moteur est une réimplémentation de l'organe, écrite à la main dans le carnet, et sa dernière cellule rejoue les cas de test du module Python avec les réponses attendues en clair. Le carnet ne pondère pas les pièces, n'ordonne pas la procédure et ne tient aucun rôle du contradictoire : ces trois limites sont énoncées dans le carnet lui-même. La source primaire est l'article de J. de Kleer (1986), « An Assumption-Based TMS », archivé dans le gisement partagé et lu avant la rédaction.

## Installation — Pratique

Toutes les sorties sont lisibles sur place. Les calculs se font hors ligne avec la seule bibliothèque standard du langage choisi ; en Python elle comprend notamment `dataclasses`. Depuis la racine du dépôt, préparez JupyterLab pour la version Python.

```bash
python -m venv .venv-droit
source .venv-droit/bin/activate
python -m pip install jupyterlab ipykernel
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb
```

Sous PowerShell, utilisez `.\.venv-droit\Scripts\Activate.ps1` pour l'activation. Dans JupyterLab, sélectionnez `python3`.

Pour la version C#, suivez la [préparation du SDK .NET et de .NET Interactive](../../../docs/reference/kernels-runtime.md), puis enregistrez les noyaux dans l'environnement Jupyter. Sélectionnez `.net-csharp` et exécutez les cellules dans l'ordre.

```bash
dotnet interactive jupyter install
jupyter kernelspec list
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb
```

Pour la version Rust, installez et enregistrez le noyau evcxr selon la [préparation des noyaux](../../../docs/reference/kernels-runtime.md), puis sélectionnez `rust` dans Jupyter et exécutez les cellules dans l'ordre.

## Pour aller plus loin — Recherche

Le troisième exercice propose une propriété générale. Vérifier l'inégalité sur les calendriers disponibles donne des exemples. La démontrer pour toute chaîne admise par les deux conditions demanderait de préciser les hypothèses, puis de raisonner sur les contrats successifs. Le [travail sur les règles fiscales](../../GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb) permet de suivre le passage d'une recherche bornée à une preuve formelle.

D'autres limites exigent de revenir aux sources. La durée totale englobe les renouvellements sans contrôler leur nombre maximal au titre de L. 1243-13. Les changements de salarié, les accords de branche effectivement applicables et la jurisprudence sur la requalification restent en dehors du modèle.

### Lire un dossier sous un indice nouveau — Révision pénale

Le carnet Droit-04, en [Python](Droit-04-Reouverture-Revision-Probatoire-Python.ipynb) ou en [Rust](Droit-04-Reouverture-Revision-Probatoire-Rust.ipynb) · [C#](Droit-04-Reouverture-Revision-Probatoire-CSharp.ipynb), applique le même contrat des cinq points à un autre terrain : la révision d'une condamnation définitive, ouverte par l'article 622 du code de procédure pénale lorsqu'un fait nouveau ou un élément inconnu de la juridiction au jour du procès fait naître un doute sur la culpabilité. On y suit une affaire fictive, chiffrée en cotes et en facteurs de vraisemblance : un indice peut exclure, fragiliser une pièce existante ou ne rien changer. Les contrôles sont un recalcul en arithmétique exacte, un dénombrement et deux énumérations exhaustives ; le contre-témoin est l'erreur du procureur, reproduite puis corrigée. Une recherche en fichier montre l'effet de sélection d'une concordance. Les chiffres d'activité cités viennent du Rapport annuel 2025 de la Cour de cassation.

Le jumeau [Droit-04 en C#](Droit-04-Reouverture-Revision-Probatoire-CSharp.ipynb) exécute le même modèle sous le kernel `.net-csharp` (.NET Interactive) avec la seule bibliothèque standard .NET : les cotes exactes y passent par une structure `Rational` écrite dans le carnet sur `BigInteger`, les onze cellules de code rendent les mêmes sorties que la version Python, et les trois exercices reprennent les mêmes consignes.

## Sources et licences

Les carnets citent les articles par numéro. Ils indiquent une consultation le 3 décembre 2026 du [miroir de la base LEGI](https://github.com/lexifina/france-law), qui annonce un droit consolidé au 17 novembre 2026. Pour la construction datée du 28 octobre, le fichier `REPRODUCE.md` de cette source signale que les vérifications internes n'ont pas été relancées. Les données LEGI relèvent de la Licence Ouverte 2.0 d'Etalab et les outils du miroir de la licence MIT.

Pour vérifier une version à une date donnée, consultez le [Code du travail sur Légifrance](https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000006072050/) ou les données diffusées par la DILA sur [data.gouv.fr](https://www.data.gouv.fr/) et l'API Légifrance via [PISTE](https://piste.gouv.fr/). Les calculs ne téléchargent ni textes de loi ni décisions de justice. Pour ce pilote, aucun texte juridique, décision ou jeu de données juridique n'est recopié dans le dépôt : les articles sont cités par numéro et consultés à la source. La qualification des sources ouvertes de la recette, notamment LEGI, KALI, ACCO, Judilibre et les six dépôts de jurisprudence Lexifina, est documentée dans l'[issue #29888](https://github.com/jsboige/CoursIA/issues/29888).

[Commandes communes](../../../docs/reference/common-commands.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
