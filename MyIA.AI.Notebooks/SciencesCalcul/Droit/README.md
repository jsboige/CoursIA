---
pagetitle: "Droit — des règles écrites aux calculs contrôlés"
---

[↑ Sciences et calcul](../README.md) · [Parcours de notebooks](../../README.md) · [Modèles en physique](../Physique/README.md) · [Modèles en biologie](../Biologie/README.md)

# Droit — que change une exception dans un calendrier de contrats ?

Sur un poste fictif, un premier contrat à durée déterminée (CDD) couvre six jours d'ouverture. Le même salarié doit assurer un nouveau remplacement dès le jour suivant. Dans le carnet, le programme accepte cet enchaînement. On change une seule hypothèse de lecture du code du travail, on lui soumet les mêmes dates, et il le refuse.

Les deux réponses sont reproductibles. Pour les départager, il faut revenir au texte et retrouver l'endroit où une interprétation a pris la forme d'une condition dans le programme. C'est l'objet de cette étude. Vous y apprendrez à **rendre visible un choix d'interprétation**, à en mesurer les conséquences et à vérifier que le calcul applique bien les règles que vous lui avez données.

L'expérience porte sur des calendriers fictifs. Chaque verdict vaut dans le modèle choisi. La qualification juridique d'une situation réelle demande d'autres sources et un examen professionnel.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Si vous partez du droit, lisez les deux conditions ci-dessous puis prédisez le sort du calendrier C. Si vous partez de la programmation, cherchez [ce qu'il faut mémoriser](#ce-que-la-date-de-fin-ne-dit-pas). Pour comparer les deux langages, partez du même calendrier et des mêmes hypothèses.

### Traduire une règle en question calculable

Sur une ligne du temps, colorez les six jours couverts par le premier contrat. Placez la borne de fin sur le **premier jour libre**. Deux contrats dont la fin du premier coïncide avec le début du second n’ont alors aucun jour commun et aucun jour libre entre eux. Cette convention évite de transformer une ambiguïté de programmation en désaccord sur la règle.

Lisez séparément ce qui autorise la succession et ce qui dispense de délai. Dans le cas paramétré du remplacement après un premier contrat de six jours, l’une des lectures du modèle donne zéro jour de carence, l’autre en donne deux. Le programme peut donc calculer correctement deux réponses opposées. La comparaison devient intéressante lorsqu’on peut désigner, dans le raisonnement, l’hypothèse qui les sépare.

L’expérience se poursuit dans les deux langages avec les mêmes conventions. Pour contrôler le passage du texte au programme, fournissez d’abord au groupe qui utilise [C#](Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb) les dates et le motif retenus par le groupe qui utilise [Python](Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb), sans lui donner le verdict. Demandez à chacun de produire les deux décisions intermédiaires.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Successions de CDD et recherche bornée en [Python](Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb) ou en [C#](Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb) | Passer d'une exception à deux calculs possibles, construire une chaîne maximale de contrats et éprouver le résultat par énumération. | Licence, conditions et boucles dans l'un des deux langages | [Contrôles](#quatre-calendriers-à-juger-à-la-main) · [Exercices](#trois-expériences-à-compléter) |

### Deux questions entre deux contrats

On suit un seul poste et un seul salarié. Chaque contrat a un début, une durée totale renouvellements compris et un motif choisi dans une liste réduite inspirée de l'article L. 1242-2. Les jours d'ouverture sont numérotés à partir de zéro. Un contrat de six jours qui commence au jour 0 occupe donc les jours 0 à 5. **Sa fin désigne le premier jour libre**, le jour 6.

1. **Peut-on enchaîner sans interruption ?** Pour représenter la poursuite de la relation de travail, le carnet traduit les articles L. 1243-11 et L. 1244-1 par une première condition. Si l'écart est nul, seuls les motifs « remplacement » et « saisonnier » du contrat suivant passent ce contrôle.
2. **Combien de jours faut-il laisser libres ?** Pour étudier la carence associée à L. 1244-3, le carnet choisit comme paramètre le tiers de la durée du contrat précédent, arrondi à l'entier supérieur. Cette formule d'exercice donne deux jours après un contrat de six jours. Elle reste à confronter aux dispositions applicables.

La différence entre les lectures tient à la seconde question. Dans `exemption`, le modèle dispense aussi de carence les deux motifs retenus pour l'enchaînement immédiat. Dans `toujours`, la carence s'applique à tous les motifs.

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

La recherche maximise le **nombre de contrats**. La couverture se lit ensuite sur le témoin obtenu. Le fait qu'un enchaînement accepté par les deux conditions puisse couvrir tous les jours invite à rouvrir l'article L. 1242-1. Quel sens donner à « pourvoir durablement » un emploi ? Le programme ne fixe aucun seuil pour cette qualification.

## Approfondissements — Licence avancée

### Quatre calendriers à juger à la main

Les deux versions suivent la même démarche en cinq temps. On pose le modèle, on calcule, on contrôle par une autre méthode, on met le contrôle à l'épreuve avec une variante fautive, puis on distingue ce qui est mesuré, cité ou encore ouvert.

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
- **Additionner les écarts.** Complétez le calcul de l'écart cumulé et celui de la somme des carences. Dans la lecture `toujours`, pourquoi faut-il exclure le dernier contrat de cette seconde somme ?

### Quand peut-on dire qu’une chaîne est maximale ?

Un calendrier accepté montre qu’il est possible de loger un certain nombre de contrats dans l’horizon fixé. Pour aller plus loin, essayez d’en placer un supplémentaire en déplaçant aussi les précédents. Échouer à prolonger le calendrier courant n’exclut pas un meilleur arrangement. D’où la comparaison avec une énumération indépendante sur un domaine borné.

En rapprochant ce travail des [cas pratiques d’ordonnancement](../../Search/Part3-Cas-pratiques/README.md), distinguez la durée autorisée, la règle de transition et l’objectif de recherche. Le résultat maximal porte sur les hypothèses, les motifs et l’horizon du carnet. Il ne tranche pas l’interprétation du droit applicable à une situation individuelle.

## Installation — Pratique

Toutes les sorties sont lisibles sur place. Les calculs se font hors ligne avec la bibliothèque standard du langage choisi. Depuis la racine du dépôt, préparez JupyterLab pour la version Python.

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

## Pour aller plus loin — Recherche

Le troisième exercice propose une propriété générale. Vérifier l'inégalité sur les calendriers disponibles donne des exemples. La démontrer pour toute chaîne admise par les deux conditions demanderait de préciser les hypothèses, puis de raisonner sur les contrats successifs. Le [travail sur les règles fiscales](../../GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb) permet de suivre le passage d'une recherche bornée à une preuve formelle.

D'autres limites exigent de revenir aux sources. La durée totale englobe les renouvellements sans contrôler leur nombre maximal au titre de L. 1243-13. Les changements de salarié, les accords de branche effectivement applicables et la jurisprudence sur la requalification restent en dehors du modèle.

## Sources et licences

Les carnets citent les articles par numéro. Ils indiquent une consultation le 3 décembre 2026 du [miroir de la base LEGI](https://github.com/lexifina/france-law), qui annonce un droit consolidé au 17 novembre 2026. Pour la construction datée du 28 octobre, le fichier `REPRODUCE.md` de cette source signale que les vérifications internes n'ont pas été relancées. Les données LEGI relèvent de la Licence Ouverte 2.0 et les outils du miroir de la licence MIT.

Pour vérifier une version à une date donnée, consultez le [Code du travail sur Légifrance](https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000006072050/) ou les données diffusées par la DILA sur [data.gouv.fr](https://www.data.gouv.fr/) et l'API Légifrance via [PISTE](https://piste.gouv.fr/). Les calculs ne téléchargent ni textes de loi ni décisions de justice.

[Commandes communes](../../../docs/reference/common-commands.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
