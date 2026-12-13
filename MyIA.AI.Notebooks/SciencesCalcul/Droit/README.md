---
pagetitle: "Droit — des règles écrites aux calculs contrôlés"
---

[↑ Parcours de notebooks](../../README.md)

Que fait la mécanisation à une règle écrite ? Le droit énonce des conditions et des exceptions dans une langue naturelle ; le calcul, lui, exige des objets discrets, des gardes booléennes et des paramètres explicites. Cette série prend des textes réglementaires, les traduit en **hypothèses de modélisation déclarées** — jamais en énoncés juridiques —, puis mesure ce que la machine trouve : frontières de conformité, chaînes maximales, témoins. Là où [Physique](../Physique/README.md) et [Bio & Médecine](../Biologie/README.md) contrôlent un modèle du monde, le droit contrôle un modèle d'une **norme** : la question n'est pas « le phénomène est-il bien cela ? » mais « la lecture retenue du texte est-elle celle-là ? ».

La série naît d'une recette avec maîtrise d'ouvrage (issue [#29888](https://github.com/jsboige/CoursIA/issues/29888)) : ce pilote en est la **phase 0**, livrée pour être examinée. Aucune donnée juridique n'est importée dans le dépôt : les articles sont cités par numéro, leur texte consulté à la source (voir « Sources et licences »).

## Méthode — le contrat des cinq points

Chaque carnet suit le même contrat que les autres séries du hub :

1. **Modèle** — il énonce les hypothèses de traduction du texte, y compris les points où plusieurs lectures sont possibles et ce que chacune change.
2. **Calcul** — il implémente l'algorithme à partir de zéro, pour qu'on voie ce qu'il fait.
3. **Contrôle indépendant** — il compare le résultat à une voie qui ne partage pas son code : verdicts établis à la main, seconde énumération sans mémoïsation.
4. **Contre-témoin** — il construit une variante volontairement défaillante et montre qu'elle est réfutée.
5. **Statut** — il sépare par écrit ce qui est **mesuré** dans le carnet, ce qui est **cité** d'une source, et ce qui reste **ouvert** — au premier chef, les choix d'interprétation et les seuils que le texte ne fixe pas.

Une règle propre à cette série : **le carnet ne rend aucun verdict juridique**. Il rend des verdicts de conformité *relatifs à ses hypothèses*, rend visibles les choix d'interprétation, et s'arrête là où le jugement professionnel commence.

## Le pilote — successions de CDD

[Droit-01 — Successions de CDD, recherche bornée](Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb) · [jumeau C#](Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb) prend le terrain le plus net de la recette : l'enchaînement de contrats à durée déterminée sur un poste, régi par les articles L. 1242-2, L. 1243-11, L. 1244-1 et L. 1244-3 du code du travail. Le délai de carence s'y compte « en jours d'ouverture de l'entreprise » — un objet discret et borné, donc calculable en entier.

Le carnet mesure : la **frontière de carence** (l'écart minimal requis entre deux contrats, pour chaque couple de motifs et chaque lecture de l'exemption L. 1244-1), et la **plus longue chaîne de CDD conformes** dans un horizon de 24 jours d'ouverture, avec témoin et taux de couverture. Deux lectures du texte sont formalisées — l'une exempte les cas L. 1244-1 de la carence, l'autre l'exige toujours — et l'écart entre elles est mesuré, pas tranché. Le contrôle indépendant confronte la programmation dynamique à une force brute sans mémoïsation et à des verdicts établis à la main ; le contre-témoin, une variante amnésique de la DP, est réfuté par la force brute. Trois exercices accompagnent le carnet (carence de branche L. 1244-4, verdict d'un calendrier, propriété des écarts cumulés — le pont vers les preuves de la phase A).

La suite dépend de la recette : si la maîtrise d'ouvrage retient le terrain, la phase A suivra le geste de [GameTheory-23 — Loopholes fiscaux](../../GameTheory/GameTheory-23-Loopholes-Fiscaux-Lean-Python.ipynb) — articles écrits en règles exécutables, recherche bornée, puis propriétés prouvées dans un assistant de preuve.

## Sources et licences

| Source | Contenu consulté | Licence | Fraîcheur retenue |
|---|---|---|---|
| [lexifina/france-law](https://github.com/lexifina/france-law) | droit consolidé de LEGI — articles du code du travail cités dans le pilote | données DILA (LEGI) sous Licence Ouverte 2.0 (Etalab) ; outils du dépôt sous MIT | construction du 2026-10-28, contenu consolidé annoncé au 2026-11-17, vérifications internes non relancées pour cette construction (dit par `REPRODUCE.md` du dépôt) |

La qualification complète des sources ouvertes de la recette (LEGI, KALI, ACCO, Judilibre, les six dépôts de jurisprudence Lexifina, croisement avec data.gouv.fr) vit sur l'issue [#29888](https://github.com/jsboige/CoursIA/issues/29888). **Aucun texte juridique, décision ou donnée n'est recopié dans le dépôt** ; la voie officielle d'accès est la DILA (data.gouv.fr, API PISTE).

## Choisir un parcours

- **Python** : suivre le modèle, l'énumération des paires et la programmation dynamique avec la seule bibliothèque standard.
- **C#** : relire le même problème dans un second langage. Pour comparer les deux carnets, partir du même calendrier fictif et vérifier d'abord les frontières de carence, puis la couverture du poste dans la chaîne témoin. Les deux sorties enregistrées donnent 24 jours couverts si l'exemption est retenue, contre 16 si la carence est toujours exigée. Cet écart compare deux hypothèses du modèle, pas deux décisions juridiques.

La comparaison des langages ne remplace pas le contrôle indépendant : dans chaque carnet, revenir à la section « Contrôle indépendant » pour confronter la programmation dynamique à l'énumération sans mémoïsation, puis lire le contre-témoin pour voir ce que le contrôle détecte.

## Installation — pratique, tous niveaux

### Python (`python3`)

Le calcul utilise uniquement la bibliothèque standard (`dataclasses` incluse), sans GPU ni réseau après installation de l'environnement. Les sorties sont visibles sans ré-exécution.

```bash
python -m venv .venv-droit
source .venv-droit/bin/activate
python -m pip install jupyterlab ipykernel
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb
```

Sous Windows PowerShell, activer l'environnement avec `.\.venv-droit\Scripts\Activate.ps1` à la place de `source`. Dans JupyterLab, sélectionner le noyau `python3` fourni par l'environnement.

### C# (`.net-csharp`)

Avec Jupyter installé comme ci-dessus, préparer le SDK .NET et .NET Interactive en suivant la [procédure du dépôt](../../../docs/reference/kernels-runtime.md). Après l'installation de l'outil, enregistrer ses noyaux et vérifier que `.net-csharp` figure dans la liste :

```bash
dotnet interactive jupyter install
jupyter kernelspec list
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Droit/Droit-01-Successions-CDD-Recherche-Bornee-CSharp.ipynb
```

Sélectionner le noyau `.net-csharp` dans JupyterLab, puis exécuter les cellules dans l'ordre. Voir aussi les [commandes communes](../../../docs/reference/common-commands.md).

## Statut et gouvernance

- Un carnet ne se déclare livré qu'exécuté de bout en bout, avec ses sorties réelles committées.
- Les totaux de la série et du dépôt appartiennent à la régénération automatique du catalogue ; ce README ne les recopie pas.
- La spécification définitive de la série attend les réponses de la maîtrise d'ouvrage au canevas de cadrage de [#29888](https://github.com/jsboige/CoursIA/issues/29888) ; ce pilote est livré pour examen, pas comme une série achevée.
- Les conseils juridiques ne relèvent pas de cette série : elle enseigne la formalisation et le contrôle des règles, et le carnet le dit dès sa première cellule.

[Retour aux notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
