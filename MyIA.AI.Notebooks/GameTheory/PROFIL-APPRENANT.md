---
pagetitle: "Profil d'apprenant - Theorie des Jeux"
---

# Profil d'apprenant — série GameTheory

Ce fichier est le **profil d'apprenant pré-enregistré** de la série, au sens de l'EPIC [#31402](https://github.com/jsboige/CoursIA/issues/31402) (fille 2). Il est écrit **avant** la relecture des carnets et **ne bouge plus** après la lecture d'un carnet : c'est la règle qui rend la relecture honnête. Un relecteur qui ajuste son apprenant à ce qu'il lit laisse tout passer.

Version 2 — écrite le 2026-12-21, avant toute relecture de la série par cette lane. La version 1 (même date) est corrigée sur les points factuels relevés par la revue du 21/12 : **aucun plafond, aucune mesure et aucune déclaration pédagogique ne change** — seules des formulations qui n'étaient pas exactes sont reprises. Mesures : `main` au commit `80167384e2`, 295 carnets, via `scripts/notebook_tools/measure_apprenant_profile.py`.

## Ce que ce fichier est, et ce qu'il n'est pas

| | |
|---|---|
| **C'est** | la déclaration des connaissances que l'apprenant a en entrant dans la série, et des ressources de concentration qu'il peut consentir. Écrit avant la lecture, versionné, falsifiable par un organe. |
| **Ce n'est pas** | une mesure de la compréhension réelle. Il ne dit pas ce que l'apprenant *retiendra* : il dit ce sur quoi on peut compter en entrant, et ce qu'on a le droit de lui demander d'un coup. |
| **Ce n'est pas non plus** | une note, ni un classement de carnets. Un carnet qui dépasse un plafond n'est pas « mauvais » : il est plus long que la séance que l'apprenant a consenti, et c'est à la relecture de décider comment le découper. |

## Le format (pour les autres séries)

Un profil par série, un fichier par série : `MyIA.AI.Notebooks/<Serie>/PROFIL-APPRENANT.md`. Six blocs, dans cet ordre :

1. **A — Le socle d'entrée** : ce que l'apprenant sait déjà, ce qu'il ne sait pas, et d'où vient l'affirmation (le README de la série, les prérequis déclarés par les carnets eux-mêmes).
2. **B — Le socle par étape** : ce que chaque étape exige en entrée, et les étapes qui ne le disent pas.
3. **C — Les ressources de concentration** : durée de séance cible, longueur maximale d'une séance, longueur maximale d'une suite de cellules de code sans interprétation, nombre de notions neuves par étape.
4. **D — Les plafonds** : un bloc `cle = valeur`, lisible par l'organe (voir « Mesurer »).
5. **E — La règle de non-modification** : ce qui se passe quand le profil doit changer.
6. **F — Les limites** : ce que le profil ne couvre pas.

Adopter ce format pour une autre série ne demande **aucune modification du format** : on remplit les mêmes six blocs et on déclare les mêmes clés de plafond.

---

## A — Le socle d'entrée

### A.1 À qui s'adresse ce profil

L'apprenant visé est l'étudiant du parcours de théorie des jeux de l'ECE, au trimestre prochain : il arrive en série sans avoir jamais vu de théorie des jeux. Le README de la série le dit déjà — « Aucun prérequis en théorie des jeux : les concepts sont introduits depuis les matrices de gains ».

### A.2 Ce que l'apprenant sait en entrant

Ce n'est pas une liste *rendue* : c'est la liste **exigée par la série elle-même**, lue dans les blocs « Prérequis » que les carnets déclarent dans leur première cellule. Un prérequis déclaré par un carnet est une promesse faite à l'apprenant ; s'il n'est pas là, le carnet ment.

| Savoir | Où la série l'exige | Statut |
|---|---|---|
| Algèbre linéaire : matrices, produit matriciel, systèmes linéaires, élimination de Gauss | étapes 02 (forme normale), 04 (Nash) | acquis |
| Notions de probabilités : règle de Bayes, distribution conditionnelle | étape 11 (jeux bayésiens) | acquis |
| Programmation Python : structures de contrôle, `numpy`, `matplotlib` | étape 01 (setup), toute la série | acquis |
| Arbres et graphes | étape 07 (forme extensive) | acquis |
| Récursivité | étape 09 (induction arrière) | acquis |
| Programmation linéaire (facultatif) | étapes 05 et 16 | utile, non exigé |

### A.3 Ce que l'apprenant ne sait pas en entrant

Toute la théorie des jeux : gain ordinal, best response, stratégie dominante et mixte, minimax, équilibre en sous-jeux, jeux bayésiens, CFR, coalition et transfert d'utilité, mécanisme de révélation. Ces notions sont **introduites par la série** ; le relecteur doit donc vérifier, carnet par carnet, qu'elles sont introduites avant leur première utilisation.

Hors périmètre de ce profil : Lean 4, C#, Rust et l'environnement OpenSpiel (étapes 13 et 17). Le parcours de l'apprenant est le **côté Python** ; les jumeaux sont des ports, pas des lectures parallèles.

### A.4 Le socle par étape (déclaré par les carnets)

Lecture des blocs « Prérequis » de la première cellule des carnets Python du parcours principal (le carnet source est nommé quand une étape en compte plusieurs) :

| Étape | Socle exigé en entrée (verbatim du carnet) |
|---|---|
| 01 Setup | point d'entrée — aucun prérequis déclaré |
| 02 Forme normale | `GameTheory-02-NormalForm-Python` : « Notebook 1 (Setup) complete » ; « Notions de base en algebre lineaire (matrices) » — `GameTheory-02-NormalForm-Part2-Python` : « Tranche 1 (forme normale, Nash pur, principe d'indifférence) » ; « Algèbre linéaire (système linéaire, élimination de Gauss) » |
| 03 Topologie 2×2 | « Notebooks 1-2 : Fondations et jeux en forme normale » ; « Notion de gain ordinal et de matrice de gains » |
| 04 Nash | « Notebooks 1-3 : Fondations, jeux en forme normale, topologie des jeux 2x2 » ; « Notion de best response et de stratégie dominante » |
| 05 Zero-sum / minimax | « Notebooks 1-4 : Fondations, jeux en forme normale, topologie, equilibres de Nash » ; « Notion de stratégie mixte et d'equilibre en stratégies mixtes » |
| 06 Évolution et confiance | « Notebooks 1-5 : Fondations, equilibres de Nash, jeux a somme nulle » ; « Notion de stratégie dominante et de dilemme du prisonnier » |
| 07 Forme extensive | « Notebooks 1-6 » ; « Notions de base sur les arbres et graphes » |
| 08 Jeux combinatoires | « Notebooks 1-7 » ; « Notions de base en combinatoire » |
| 09 Induction arrière | « Notebooks 7-8 : Jeux sous forme extensive et jeux combinatoires » ; « Notions d'equilibre de Nash et de best response » |
| 10 Induction avant / SPE | « Notebooks 7-9 » ; « Notion de sous-jeu et d'equilibre parfait en sous-jeux (SPE) » |
| 11 Jeux bayésiens | « Notebooks 1-10 » ; « Notions de base en probabilités (règle de Bayes, distribution conditionnelle) » |
| 12 Jeux de réputation | « Notebooks 1-11 » ; « Notebook 11 en particulier : types, croyances, equilibre bayesien de Nash » |
| 13 Information imparfaite / CFR | « Notebooks 1-11 (notamment 7-ExtensiveForm) » |
| 14 Jeux différentiels | « Notebooks 1-12, notions de calcul differentiel » |
| 15 Jeux coopératifs | « Notebooks 1-13 » ; « Notebook 14 : Jeux differentiels » ; « Notion de coalition, transfert d'utilite, et maximisation collective » |
| 16 Design de mécanismes | « Notebooks 1-13, notamment 11-BayesianGames » ; « Bases de la programmation lineaire et de l'optimisation » |
| 17 Apprentissage multi-agents | « Notebooks 1-14, notions de base en RL » |
| 22–23 Escaliers | renvoient à d'autres séries (`Dynamics-01`, `Metajeux-04/05`, `Lean-25`) |

### A.5 Le parcours principal, en mesures

Chaque ligne est une étape du parcours principal (`GameTheory-NN`), tous noyaux confondus.

| Étape | Carnets | Python | Cellules de code | Suite code max | Socle déclaré | Navigation |
|---|---|---|---|---|---|---|
| 01 | 1 | 1 | 25 | 1 | 0 (entrée) | 0 |
| 02 | 6 | 2 | 88 | 1 | 6 | 0 |
| 03 | 2 | 1 | 40 | 1 | 2 | 0 |
| 04 | 2 | 1 | 40 | 2 | 2 | 0 |
| 05 | 2 | 1 | 32 | 2 | 2 | 0 |
| 06 | 2 | 1 | 45 | 2 | **1** | 0 |
| 07 | 2 | 1 | 26 | 1 | **1** | 0 |
| 08 | 3 | 1 | 36 | 1 | 3 | 0 |
| 09 | 2 | 1 | 32 | 1 | 2 | 0 |
| 10 | 3 | 1 | 42 | 1 | **2** | 0 |
| 11 | 3 | 1 | 51 | 1 | 3 | 0 |
| 12 | 3 | 1 | 34 | 3 | 3 | 0 |
| 13 | 3 | 1 | 65 | 2 | 3 | 0 |
| 14 | 3 | 1 | 51 | 4 | **2** | 0 |
| 15 | 2 | 1 | 46 | 4 | **1** | 1 |
| 16 | 2 | 1 | 25 | 2 | **1** | 0 |
| 17 | 2 | 1 | 25 | 3 | **1** | 0 |

Les valeurs en gras marquent une étape dont **un jumeau ne déclare pas son socle** : c'est le défaut décrit en A.6.

### A.6 Deux trous mesurés

**Les étapes du parcours principal qui ne disent pas leur socle.** Sur la famille `GameTheory`, 15 étapes ne déclarent aucun prérequis : l'étape 01 (point d'entrée, normal) et **14 approfondissements** — `06l`, `11c`, `11e`, `11f`, `13e`, `13f`, `13g`, `15b`, `15g`, `16d`, `17d`, `17e`, `17g`, `18c`. L'apprenant qui entre par là n'a pas de socle déclaré : on ne sait pas ce qu'il a sous la main.

Deux corrections possibles, à trancher par la relecture : déclarer le socle manquant dans la première cellule du carnet, ou signaler l'étape comme « hors parcours, à lire après l'étape N ». Ce profil n'arbitre pas : il **nomme** le trou.

**Les jumeaux ne répètent pas le socle.** Les sept carnets **C#** de `GameTheory-06`, `07`, `10`, `14`, `15`, `16`, `17` ne déclarent **aucun prérequis**, là où leur jumeau Python le fait ; six sur sept ne déclarent pas non plus de durée — `GameTheory-14-DifferentialGames-CSharp` déclare 60 minutes. Un apprenant qui choisit le portage C# entre sans socle ; l'apprenant qui suit le parcours Python l'a. Le profil atteste un apprenant unique : **le parcours Python fait foi**, et un jumeau qui ne reprend pas le socle n'est pas un parcours équivalent.

---

## B — Les ressources de concentration

### B.1 Durée de séance

| | Valeur | Origine |
|---|---|---|
| Séance cible | 45 à 60 min | profil (choix pédagogique) |
| Séance maximale consentie | 120 min | plafond déclaré, Partie D |
| Durées déclarées par les carnets | 15 à 120 min, mode 60 min (23 carnets), 45 min (21), 35 min (16) | mesure |
| Carnets déclarant plus de 60 min | 40 sur 122 qui déclarent une durée | mesure |
| Carnets déclarant 90 min ou plus | 15 | mesure |
| Carnets ne déclarant aucune durée | 173 sur 295 | mesure |
| Plus longue durée déclarée | 120 min — `GameTheory-02d-Epistemique-Connaissance-Commune` (3 carnets), `GameTheory-02e-IESDS-Rationalisation-Rust`, `GameTheory-03d-Deux-Especes-de-Fleches` (3 carnets) | mesure |

La déclaration de durée est une **estimation d'auteur** ; le profil fixe la ressource, pas l'estimation. Les 40 carnets au-delà de 60 min sont les candidats naturels d'un découpage (une séance de 120 min n'est pas une séance).

### B.2 Longueur d'une séance (cellules de code)

Un carnet est une séance. Le plus long de la série est `GameTheory-18c-Humour-Banc-Python`. Le plafond retenu est celui déclaré sous `cellules_code_par_carnet` : au-delà, la séance n'est plus une séance, et le carnet doit être scindé ou allégé. La mesure elle-même (le nombre de cellules de code du carnet le plus long) est produite par l'organe, pas figée ici.

### B.3 Longueur d'une suite de cellules sans interprétation

C'est la mesure la plus directement liée à la concentration : combien de cellules de code l'apprenant enchaîne-t-il avant qu'une interprétation lui dise ce qu'il vient de voir. La série tient **4** au maximum (`GameTheory-14-DifferentialGames-CSharp`, `GameTheory-15-CooperativeGames-Python`). Le plafond retenu est **5** : au-delà, l'apprenant lit du code sans retour.

### B.4 Notions neuves par étape

Plafond retenu : **3 notions neuves par étape**. C'est le seul plafond du profil qui **n'est pas mesurable automatiquement** — l'organe ne sait pas compter les notions (c'est le travail de la grille de questions, fille 3). Il est donc déclaré, pas vérifié : c'est le plafond que la relecture porte à l'œil.

---

## C — Les mesures de la série (le support du profil)

Mesures brutes, 295 carnets :

| Mesure | Valeur |
|---|---|
| Carnets | 295 |
| Étapes (famille + numéro) | 122, dont 78 pour la famille `GameTheory` |
| Sous-séries (familles) | `GameTheory`, `ChoixSocial`, `Coalitions`, `Dynamics`, `Metajeux` |
| Carnet le plus long | `GameTheory-18c-Humour-Banc-Python` (mesure : voir §B.2) |
| Plus longue suite de code sans interprétation | 4 (`GameTheory-14-DifferentialGames-CSharp`, `GameTheory-15-CooperativeGames-Python`) |
| Plus longue durée déclarée | 120 min |
| Déclarant un prérequis | 179 / 295 |
| Déclarant une durée | 122 / 295 |
| Déclarant des objectifs | 125 / 295 |
| Portant une navigation | 38 / 295 |

La couverture des déclarations est elle-même un résultat : **182 des 295 carnets (62 %) ne déclarent pas à la fois leur socle et leur durée**, **116 (39 %) ne déclarent aucun prérequis**, et **101 (34 %) ne déclarent ni prérequis, ni durée, ni objectifs**. C'est le principal obstacle à une relecture « comme un apprenant », et il se corrige en déclarant (ou en remplaçant) le socle manquant, pas en relisant plus longtemps.

---

## D — Les plafonds (bloc machine)

```
serie = GameTheory
version = 2
date = 2026-12-21
statut = fige
cellules_code_par_carnet = 40
plus_longue_serie_code = 5
duree_seance_max = 120
notions_neuves_par_etape = 3
```

`cellules_code_par_carnet`, `plus_longue_serie_code` et `duree_seance_max` sont **vérifiées** par l'organe ; `notions_neuves_par_etape` est déclarée et vérifiée à l'œil (B.4).

### Mesurer

```bash
python scripts/notebook_tools/measure_apprenant_profile.py \
    --series MyIA.AI.Notebooks/GameTheory \
    --profile MyIA.AI.Notebooks/GameTheory/PROFIL-APPRENANT.md
```

Sortie non nulle si un plafond mesurable est dépassé, avec le carnet fautif et les valeurs. `--json` rend la même chose en JSON. Le profil est ainsi **falsifiable** : il n'est pas un vœu, il est comparable à des chiffres re-mesurés sur la série.

---

## E — La règle de non-modification

1. Le profil est écrit **avant** la lecture d'un carnet. Une relecture qui suit ne le modifie pas.
2. Si la relecture montre qu'un plafond est faux (trop bas, trop haut), le plafond ne se corrige pas sur le carnet : il se corrige **dans une version datée du profil**, motivée, avec la mesure qui le justifie.
3. Toute nouvelle version doit porter : la date, l'auteur, la raison, et la mesure avant/après. Un profil sans journal de versions n'est pas versionné.
4. Un profil ne se réécrit jamais pour **sauver un verdict** : si le carnet dépasse le plafond, c'est au carnet de répondre (découpage, allègement, ou justification écrite d'une exception).
5. Le profil ne se modifie pas **après** la lecture d'un carnet de la série : au-delà, il n'est plus pré-enregistré et ne vaut plus comme référence d'un tiers.

### Journal des versions

| Version | Date | Auteur | Motif | Mesure |
|---|---|---|---|---|
| 1 | 2026-12-21 | `myia-po-2023:CoursIA` | version initiale, écrite avant toute relecture de la série | `main` @ `80167384e2` — 295 carnets, 122 étapes |
| 2 | 2026-12-21 | `myia-po-2023:CoursIA` | corrections factuelles pointées par la revue du 21/12 : citation de l'étape 02 (§A.4, carnet source nommé), durée du jumeau C# de l'étape 14 (§A.6), chiffres de couverture remplacés par les valeurs mesurées (§C) | mesures **inchangées** — 295 carnets, 179/122/125/38 ; `max_duree_declaree` 120 ; dépassements `[]` |

---

## F — Ce que ce profil ne couvre pas

- **Les sous-séries** (`SocialChoice`, `Dynamics`, `Metajeux`, `Coalitions`) : elles sont dans le dossier de la série et donc dans les mesures, mais leur parcours propre (et leur socle) n'est pas décrit ici. Une seconde série pilote les vérifiera (fille 5 de l'EPIC).
- **La compréhension réelle** : le profil ne la mesure pas et ne prétend pas la mesurer.
- **La qualité d'une sortie de cellule** : ce que le carnet produit, sa lisibilité, son rendu — c'est l'objet de la relecture (fille 4) et des organes CI (fille 1).
- **La grille de questions** : fille 3 de l'EPIC, portée par #32488. Ce profil en est l'**entrée**, pas la grille.
- **Le format des ports (C#, Rust, Lean)** : le profil déclare un apprenant unique, côté Python ; la parité des jumeaux est un chantier distinct (A.6).

## Voir aussi

- [#31402 — EPIC « Carnets : relecture pédagogique comme un apprenant »](https://github.com/jsboige/CoursIA/issues/31402)
- [#33405 — fille 2 : profil d'apprenant pré-enregistré](https://github.com/jsboige/CoursIA/issues/33405)
- [#32488 — fille 3 : grille de questions pédagogiques](https://github.com/jsboige/CoursIA/issues/32488)
- [#31426 — fille 1 : inventaire des organes de carnets](https://github.com/jsboige/CoursIA/issues/31426)
- [README de la série](README.md)
