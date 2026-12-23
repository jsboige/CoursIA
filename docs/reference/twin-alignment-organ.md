> REFERENCE — vivante — dernière révision 2026-12-22

# Organe d'alignement de structure des carnets jumeaux

**Organe :** `scripts/notebook_tools/check_twin_alignment.py`
**Tests :** `scripts/notebook_tools/tests/test_check_twin_alignment.py`
**CI :** `.github/workflows/twin-alignment-advisory.yml` (advisory, jamais bloquant)
**EPIC :** #29531 (fille 1) — « écrire un organe d'alignement de structure par paire »

## Ce que l'organe mesure, et ce qu'il ne mesure pas

`check_twin_parity.py` (#8057) mesure la **fraîcheur** d'une paire : le contenu
pédagogique d'un côté a changé depuis le dernier audit de l'autre. C'est un
témoin de fraîcheur, pas d'alignement.

L'organe ici répond à l'autre question : **ces deux carnets enseignent-ils la
même chose, dans le même ordre ?** Il compare, côté à côte :

| Mesure | Ce qu'elle attrape |
|---|---|
| `section_absente` | une section présente d'un seul côté |
| `exercice_absent` | un exercice présent d'un seul côté |
| `exercice_renumerote` | le même exercice, numéro différent d'un côté |
| `interpretation_ecart` | un nombre d'interprétations différent (une interprétation n'a pas de titre propre : elle ne se compare que par son nombre) |
| `ordre_divergent` | les mêmes sections, dans un autre ordre |
| `declaration_perimee` | une déclaration du registre qui cite un nombre de cellules qui n'est plus celui du carnet |

**L'organe consomme deux organes natifs, il n'en réimplémente aucun** (règle
organ-first) : le compte d'exercices vient de `count_exercises`, et le motif
d'ancrage d'interprétation vient de `check_interp_positioning` (ancré sur la
première ligne **non vide** de la cellule). Le positionnement d'une
interprétation reste la compétence de l'autre organe.

## L'appariement, et pourquoi il n'est pas une égalité stricte

Un jumeau n'est pas une traduction littérale : le même contenu s'appelle
« Représentation du plateau » d'un côté et « Plateau » de l'autre. Deux titres
sont appariés si **l'un contient les jetons de l'autre**, ou si leur recouvrement
de Jaccard atteint 0,5. L'appariement est un **glouton par score décroissant**
(maximum weight matching approché) : un appariement titre par titre ferait
dépendre le résultat de l'ordre des sections — un titre générique (« Plateau »)
consommait alors le candidat d'un titre précis, et la paire paraissait divergente
à tort.

Trois normalisations précèdent la comparaison, chacune justifiée par une
mesure sur le corpus réel :

- **les numéros de section** sont effacés (les deux côtés n'ont pas le même
  nombre de sections) ;
- **les mentions de durée** sont retirées (« Introduction (~3 min) » et
  « Introduction » désignent la même section) ;
- **les ancres d'interprétation** ne sont pas des sections : les compter en
  créait un écart fantôme d'une unité par interprétation, sur chaque côté.

La clé d'un exercice est son **libellé** (« Apprendre mother/2 (la mère) »),
jamais son index de cellule : les deux jumeaux n'ont pas la même longueur, un
index ne désigne rien de comparable. Le **numéro** d'un exercice est mesuré à
part, c'est lui qui porte la renumérotation.

## Un écart n'est un finding que s'il n'est pas déclaré

Le registre (`twin_pairs.d/`, `rust_conformance.d/`) porte un champ
`known_differences` qui documente les divergences assumées. Deux formes sont
reconnues :

- une **clause d'asymétrie de famille** (« Asymétrie de couverture : Python (54
  cellules) couvre … ; C# (31 cellules) couvre … ») déclare toute divergence de
  structure de la paire ;
- une **déclaration nominative** qui cite le titre de la section ou le libellé de
  l'exercice déclare **ce** écart précis.

Un écart déclaré n'est pas un finding, mais il est **compté** : le registre sert
aussi à mesurer la couverture des déclarations.

## Usage

```bash
# Census complet du registre (28 s mesurés le 2026-12-01 sur 569 familles)
python scripts/notebook_tools/check_twin_alignment.py --census

# Une famille
python scripts/notebook_tools/check_twin_alignment.py --pair "App-01 NQueens"

# Les familles touchées par une PR
python scripts/notebook_tools/check_twin_alignment.py --diff origin/main...HEAD

# Sortie machine
python scripts/notebook_tools/check_twin_alignment.py --census --json
```

Codes de sortie : **0** (le relevé est terminé — l'outil est advisory, le
payload est le verdict, pas la couleur du job, modèle du census de densité
#10479) · **2** (incident : registre ou carnet illisible — jamais un vert muet).

## L'état mesuré du corpus (2026-12-01, `origin/main` 60911e5e)

| Mesure | Valeur |
|---|---|
| familles au registre | 569 |
| familles portant une divergence **non déclarée** | **340** |
| écarts non déclarés | 9 485 |
| écarts déclarés par le registre | 3 592 |
| `section_absente` | 7 984 |
| `exercice_absent` | 1 311 |
| `interpretation_ecart` | 155 |
| `exercice_renumerote` | 27 |
| `declaration_perimee` | 5 |
| `ordre_divergent` | 3 |

Ce relevé est **l'état de départ** de l'EPIC, pas un objectif manqué : le
critère de sortie « 0 paire actionnable » (#29531) suppose un réalignement
famille par famille (fille 3). L'organe sert à **mesurer** ce qui reste, et à
rendre visible une divergence au moment où elle apparaît.

Deux exemples qui donnent la mesure de la précision :

- `App-01-NQueens` (Python/Rust) : 38 sections de part et d'autre, 37
  appariées, **2 écarts non déclarés** — les deux jumeaux résolvent la brisure
  de symétrie différemment (CP-SAT côté Python, backtracking côté Rust) ;
- `ANALYSE-08-Ramsey-VdW-Python` : **1 écart** — le carnet Python porte une section
  « références provenance » que le jumeau Rust ne porte pas.

Et un cas où la divergence est massive et réelle : `App-12 Connect Four` — le
jumeau C# porte 15 sections et **0 interprétation**, là où le jumeau Python en
porte 38 et 17. Ce n'est pas un artefact de mesure : les deux carnets
n'enseignent pas la même chose.

## Le câblage CI

Le workflow `twin-alignment-advisory.yml` est **advisory** : il sort toujours 0.
Le payload est un **label**, jamais la couleur du job :

| Label | Sens |
|---|---|
| `twin-alignment-divergence-non-declaree` | mesuré : une famille touchée porte une divergence non déclarée |
| `twin-alignment-non-mesure` | **non mesuré** : l'organe n'a pas pu lire le corpus — la conformité n'est ni affirmée ni niée (#8819) |

Le census complet du registre est nocturne (cron `41 04 * * *`) : c'est lui qui
mesure les carnets. Sur `pull_request`, le workflow ne se déclenche que si l'organe,
son workflow ou le registre `rust_conformance.d/**` changent ; il ne mesure alors que
les familles **touchées** par la PR (`--diff base...head`).

Les carnets et `twin_pairs.d/**` ne le déclenchent plus depuis la tranche 61 de
#25510 : l'avis est non bloquant et le census de la nuit couvre tout le registre.
Conséquence à connaître : sur une PR de carnet, les deux labels ci-dessus ne sont ni
posés ni retirés avant la fusion. La divergence se lit au census du matin, ou à la
main par `python scripts/notebook_tools/check_twin_alignment.py --diff origin/main...HEAD`.

## Limites assumées

- **L'appariement est lexical**, pas sémantique : deux sections qui enseignent la
  même chose sous des mots très différents ne sont pas appariées, et restent
  comptées comme un écart. C'est le sens de l'organe (mesurer la divergence de
  *structure*), mais il faut le savoir avant de lire un compte comme un verdict
  pédagogique.
- **Une divergence déclarée n'est pas vérifiée** : l'organe constate que le
  registre la déclare, il ne juge pas si la déclaration est encore juste.
  `declaration_perimee` couvre le cas le plus mécanique de ce problème (un
  nombre de cellules citées qui a changé).
- **Le corpus bouge** : les comptes ci-dessus sont datés et reproductibles par
  la commande donnée plus haut ; ils ne sont pas un invariant.
