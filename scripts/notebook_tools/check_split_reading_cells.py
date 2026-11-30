#!/usr/bin/env python3
"""Recensement des cellules de lecture scindees « Lecture » puis « Lecture chiffree ».

Demande user (nit #16554, 2026-09-17, parapluie #16762) : quand un notebook
porte deja une cellule « Lecture », la tranche de densite suivante ajoute une
seconde cellule d'interpretation -- « Lecture chiffree » -- au lieu de
fusionner. Resultat : deux cellules d'interpretation consecutives avec
recouvrement PARTIEL de contenu, l'une derriere l'autre. Ce n'est pas un
doublon franc (les deux cellules disent des choses differentes ET se
repetent en partie) : un detecteur de duplication verbatim ne le voit pas,
et pedagogiquement le lecteur ne sait plus laquelle fait foi.

Ce script fait le RECENSEMENT structurel + la mesure de recouvrement :

  1. Signal structurel : paires de cellules markdown CONSECUTIVES dont les
     titres sont des en-tetes d'interpretation (Lecture / Lecture chiffree /
     Interpretation / Analyse). Sous-classes :
       - ``named_split``   : « Lecture ... » puis « Lecture chiffree ... » --
                             le defaut nomme par le user ;
       - ``generic_pair``  : autre couple d'en-tetes d'interpretation consecutifs.
  2. Mesure de recouvrement entre les deux cellules : Jaccard sur les mots
     pleins + containment des mots rares intra-notebook (df <= 4, meme
     mecanique que detect_repeated_prose.py signal B, reutilise par import).

Variante secondaire ``separated_by_code`` : meme couple d'en-tetes separe par
UNE cellule de code (la lecture chiffree interprete la sortie) -- signale
separement, le defaut user est la paire consecutive.

Le seuil de recouvrement N'EST PAS un verdict de fusion : la fusion est une
decision pedagogique par notebook (acceptance #16762). Le recensement dit
ou regarder ; il ne dit pas quoi couper.

Mode DIFF (#17464) : ``detect_added_readings`` signale les cellules markdown
INSEREES dans une PR qui violent la regle user « une sortie = une lecture » :

  - ``SECOND_READING``      : cellule markdown ajoutee sous une sortie de code
                              qui porte **plus de lectures en tete qu'en base**
                              (les bases de la campagne #13410 ajoutaient des
                              paragraphes *sans en-tete* derives de la lecture --
                              invisibles au detecteur consecutive). Le constat
                              est un **compte par sortie**, pas un jugement par
                              cellule : voir la decision #17044 ci-dessous ;
  - ``READING_BEFORE_CODE`` : cellule markdown ajoutee directement devant une
                              cellule de code AVEC sortie ET sans code execute
                              au-dessus d'elle (la lecture doit suivre la
                              sortie, pas la preceder ; sous un code execute,
                              le compte par sortie prend le relais -- #17044,
                              decision c.5877090210) ;
  - ``EXERCISE_READING``    : cellule markdown ajoutee juste apres une cellule
                              d'exercice (stub sans sortie) -- l'etudiant ne
                              verra pas la lecture tant qu'il n'a pas complete.

Le mode diff prend deux notebooks en argument (``--base``) et signale chaque
cellule ajoutee (par multiset de sources) dont la **nouvelle** position viole
la regle. La difference des en-tetes vides vient de la campagne #17021
(26 lectures inserees sur App-01-NQueens-Python, 16 sur App-14b-ConnectFour) qui
passait sous l'organe consecutive d'origine -- le veto user dit pourtant la
meme regle.

Decision #17044 (ai-01, c.5836401913) : le cliquet **compte**, il ne diffe pas
les sources. Un ``SECOND_READING`` n'existe que si le nombre de lectures
rattachees a une MEME sortie de code augmente entre la base et la tete ; la
sortie est identifiee par la source de sa cellule de code. Une cellule markdown
dont la source est neuve n'est pas, a elle seule, un ajout. Trois
discriminants topologiques accumules avant cette decision (revision au meme
slot, id de base encore present, « premiere lecture legitime ») sont retires :
chacun ne couvrait qu'une variante du meme geste, et le dernier *avalait une
addition reelle* -- une lecture posee a un slot ou la base portait deja de la
markdown etait classee en revision meme quand le compte montait (#17062, 6
sites). Un 4e discriminant « fusion par absorption » (recouvrement de mots) a
ete ecarte : il ajoutait un seuil de plus a un empilement qui avait deja rate
deux fois cette classe.

Carve-out #17777 (decision ai-01 2026-09-25, « option a ») : deux formes
canoniques du depot n'ont jamais ete des lectures, et le mode diff les
signalait :

  - l'**enonce d'exercice** ``## Exercice N`` place a cote de son stub
    (enonce visible, stub separe, compte par ``count_exercises``) -- il tombait
    dans ``READING_BEFORE_CODE`` quand il precede son stub, dans
    ``EXERCISE_READING`` quand il suit le stub precedent. Replier ces enonces
    en commentaires ``#`` degraderait la lecture pour satisfaire l'organe :
    c'est l'option ecartee. Le carve-out ne s'applique PAS a une interpretation
    deguisee sous un titre d'exercice (en-tete d'interpretation dissimule, ou
    citation d'une sortie) -- elle reste signalee ;
  - l'**en-tete de section** (``## 2. Tests statistiques``, ``## Conclusion``,
    meme suivi de plusieurs paragraphes) n'est pas une « lecture deja
    presente » : la premiere lecture posee derriere un code qui n'en avait pas
    est le geste prescrit, pas un doublonnage. Le discriminant est le titre,
    pas la longueur du corps. ``is_reading_or_prose`` le porte -- c'est le
    predicat que le releve par sortie (#17044) consomme aussi. Le principe
    s'etend a ``READING_BEFORE_CODE`` (``is_section_intro``) : un en-tete de
    section devant une cellule de code AVEC sortie introduit ce code, il ne
    commente pas une sortie -- mesure #18050 : 3 FPs ``### 8.x R0N`` devant
    leur ``#check``. L'exemption ne couvre PAS l'en-tete devant un stub
    d'exercice (garde-fou d'origine, test
    ``test_carveout_ne_couvre_pas_un_titre_de_section``).

Carve-out #18602 -- conversion code->md en place : quand
une cellule de code EXECUTE (avec ``execution_count`` ou ``outputs``) est
convertie en cellule markdown (fence ````python``, meme id, meme position
index), elle n'est PAS une lecture ajoutee : la lecture md qui suit reste
legitime et son rattachement a la sortie precedente (compte par sortie) ne
bouge pas. La garde discrimine par id commun positionnel entre la tete et
la base : un id neuf (cellule ajoutee reellement) n'est pas couvert, ce qui
preserve la sensibilite du cliquet aux ajouts reels. Deuxieme pass couvert
dans la liste ``attached`` : exclure les cellules dont l'id existait deja en
base (le main loop les a traitees comme reecritures, pas comme ajouts).
Repro : self-test 7 (negatif 4 dans ``self_test()`` ci-dessous), qui pinne
la topologie du FP #18602 (PR #18440, Lean-10 c.60-c.65).

Mode CLIQUET (#17044) : ``--base-ref <ref> [--head HEAD]`` compare chaque carnet
modifie entre la base et la tete et rend le verdict du cliquet -- rouge
seulement si la PR **augmente** ce que l'organe voit sur un carnet qu'elle
touche :

  - ``regressed`` = au moins un CONSTAT nomme. Le constat est lui-meme
    l'augmentation : pour ``SECOND_READING``, le nombre de lectures rattachees a
    une MEME sortie de code monte entre la base et la tete (decision #17044,
    c.5836401913) ; pour les deux autres buckets, la place de la cellule ajoutee.
    Le compte des paires consecutives n'est plus un verdict -- une hausse qui ne
    vient d'aucune sortie (encarts, transitions) n'est pas une violation. Les
    findings deja sur ``main`` sont donc *grandfathered* : c'est un cliquet, pas
    un plancher absolu.
  - les renames sont resolus via ``--name-status -M`` (un carnet renomme est lu
    a son ANCIEN chemin dans la base -- sans quoi le renommage passerait pour un
    ajout et tous ses findings pour des augmentations) ;
  - une base irresoluble est une ERREUR (rc=1), jamais un cliquet vide : lire un
    carnet absent de la base comme « ajoute » ferait rougir la PR entiere sur un
    probleme de fetch.

``--self-test`` joue sept controles, hors git et hors reseau : trois positifs
(lecture empilee nommee ; lecture ajoutee SANS en-tete, invisible au detecteur
consecutive ; fusion blanche **plus** une lecture ajoutee sur une AUTRE sortie)
et quatre negatifs (deux lectures fusionnees en une ; modification de code sans
lecture ajoutee ; encart sans code execute au-dessus ; carve-out #18602
code->md : la lecture legitime qui suit la conversion n'est pas ajoutee -- voir
bloc dedie ci-dessus).

Codes de retour : 0 = aucun finding ; 1 = cible introuvable, fichier designe
illisible, ou base irresoluble ; 2 = findings (avec --fail-on-findings). En mode
dossier, un carnet illisible est **rapporte sur stderr et saute** : il
n'interrompt pas le recensement et ne fait pas rougir le scan (cf #17044).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import unicodedata
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _markdown_headings import (  # noqa: E402
    HTML_ANCHOR_ONLY_RE,
    HORIZONTAL_RULE_RE,
    first_title_line,
)
from check_credited_examples import is_credited_example_header  # noqa: E402
from detect_repeated_prose import content_words, markdown_cells  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]
MAX_DF = 4  # un mot "rare" apparait dans <= 4 cellules du notebook

TITLE_STRIP_RE = re.compile(r"^[#*\-\s`>]+|[#*\s`>:]+$")
# Pas de `\b` apres la racine : ces racines sont des PREFIXES, pas des mots
# entiers. Avec `\b`, `interpre` suivi de `t` (« Interpretation ») n'a pas de
# frontiere de mot, le match echoue, et la forme de titre d'interpretation
# DOMINANTE du corpus etait invisible a l'organe (#17134 : 133 paires
# `generic_pair` dans 78 carnets, plus 3 `separated_by_code`). Le match reste
# ancre en `^` : « une analyse de X » n'est toujours pas un en-tete de lecture.
INTERPRETATION_RE = re.compile(
    r"^(lecture|interpre|interpret|analyse)", re.IGNORECASE
)
NAMED_SECOND_RE = re.compile(r"^lecture\s+chiffr", re.IGNORECASE)
NAMED_FIRST_RE = re.compile(r"^lecture\b", re.IGNORECASE)

# Heuristique cellule d'exercice : un stub TODO sans sortie ni execution_count.
EXERCISE_TOKENS = ("TODO", "A completer", "à compléter", "Exercice")

# Carve-out #17777 (decision ai-01 2026-09-25) : l'enonce d'exercice
# (`## Exercice N`) place a cote de son stub est la **forme canonique du
# depot** -- enonce visible, stub separe, compte par `count_exercises`.
# L'organe ne doit donc pas le compter comme une lecture : sans ce carve-out
# il tombe dans READING_BEFORE_CODE (l'enonce precede son propre stub) ou dans
# EXERCISE_READING (il suit le stub precedent quand les paires enonce|stub
# s'enchainent). Replier les enonces en commentaires `#` degraderait la
# lecture pour satisfaire l'organe -- l'option ecartee par la decision.
#
# Deux garde-fous distinguent l'enonce d'une **interpretation deguisee sous un
# titre d'exercice** : un en-tete d'interpretation dissimule dans le corps, et
# la citation d'une sortie -- le vocabulaire de l'interpretation, pas celui de
# l'enonce.
# Extension aux jumeaux derives `_en` (#20777) : les carnets traduits portent
# la meme forme canonique enonce|stub, mais le titre s'ecrit « Exercise ».
# Sans le `[cs]`, le re-rendu EN d'un carnet FR dont les enonces vivent deja
# entre les stubs (forme canonique, grandfathered) rougissait EXERCISE_READING
# sur chaque enonce -- mesure sur 01-2-GPT-5-Image-Generation_en (cellules 31
# et 33, miroir exact des cellules 31/33 du FR source sur main).
# La forme GRAS (`**Exercice 1** -- ...`) est celle de 111 carnets du depot
# (mesure au 30/10/2026) : sans elle, l'enonce echappait au carve-out
# #17777 et passait pour « un paragraphe non titre » qui commente une sortie
# -- donc pour une lecture. Mesure : PR #23439 (Z3-16c-Meal-Planner), ou
# l'enonce en gras depose entre le code et son stub gonflait le compte de la
# sortie precedente, et la PREMIERE lecture ajoutee sous ce code etait signalee
# SECOND_READING a tort.
EXERCISE_STATEMENT_TITLE_RE = re.compile(
    r"^(?:#{1,6}\s*|\*+|_+)\s*exerci[cs]e\b", re.IGNORECASE)
# #26602 : une ANCRE HTML seule (`<a id="exercice-2"></a>`) precede parfois le
# titre de l'enonce ou de l'en-tete de section. Une ancre ne porte AUCUN
# contenu : elle sert la navigation. Or le carve-out #17777 testait la
# PREMIERE ligne non vide -- donc l'ancre, et non le titre -- et l'enonce
# legitime etait alors compte comme une lecture de la sortie voisine, ce qui
# faisait rougir le `Split-reading ratchet` sur un enonce valide.
# Mesure (14/11) : PR #26245 (`GameTheory-16i`, jumeau Python) -- 3 findings,
# tous de cette forme ; PR #26238 (`GameTheory-09b`, jumeau Python) -- 1
# finding de cette forme (la lecture voisine, enchainee sur l'enonce non
# reconnu comme tel).
# Le principe du carve-out (« le discriminant est le TITRE ») vaut quelle que
# soit la position de l'ancre : on saute donc les lignes d'ancre seules
# avant de tester le titre.
#
# La DEFINITION vit desormais dans `_markdown_headings.py`, partagee avec
# `check_credited_examples.py` : les deux organes lisaient l'ancre et le
# separateur de section differemment, et l'angle mort qui en resultait
# rendait invisibles des exemples guides credites (#29112). L'import est
# ci-dessus ; le nom reste resolvable ici pour les appelants externes.
# Les DEUX titres canoniques de la spec « finition de serie » (#19297,
# 2026-10-05) sont structurels au meme titre que « conclusion » ou « synthese »
# : ce sont des blocs de CLOTURE de carnet (recapitulatif, questions de
# comprehension), pas des lectures d'une sortie. La liste fermee ci-dessus
# datait de la convention d'avant la spec (titres voisins « Points cles a
# retenir », « Conclusion ») et ne portait pas les titres canoniques :
# tout carnet dont le chemin se termine par un stub d'exercice ajoutait alors
# « ## A retenir » juste apres ce stub, et le cliquet (mode DIFF, bucket
# EXERCISE_READING) le classait « lecture deguisee en prose titre » — un
# Faux positif mesure : PR #25720 (Search-09d, `## A retenir` ajoute apres le
# stub de l'exercice 3) -> rouge du `PR gate` alors que la spec IMPOSE ce
# placement (le carnet se termine par les trois blocs, dans cet ordre, et les
# exercices sont du corps). Le carve-out #17777 pose deja le principe --
# « le discriminant est le TITRE, pas la longueur du corps » -- : un titre de
# section reste structurel, quelle que soit la taille de son corps.
SECTION_TITLE_AFTER_EXERCISE_RE = re.compile(
    r"^(conclusion|ressources?|plan|references?|bibliographie|synthese|pour aller plus loin"
    r"|a retenir|verifiez votre comprehension)\b",
    re.IGNORECASE,
)
# Titres de TRANSITION de fin de carnet -- deuxieme famille structurelle.
#
# La liste fermee ci-dessus couvre les sections de FIN (conclusion, ressources,
# plan, references, synthese, pour aller plus loin). Elle ne couvre pas les
# sections de NAVIGATION que le corpus utilise massivement : « Navigation »,
# « Liens », « Prochaines etapes » (+ « Next steps » pour les jumeaux `_en`).
# Ces cellules sont des TRANSITIONS -- un lien vers le carnet suivant, une
# liste de liens -- : elles ne commentent AUCUNE sortie. Les placer apres un
# exercice n'empeche l'etudiant de rien voir ; au contraire, la navigation de
# fin de carnet doit rester visible meme si l'exercice n'est pas fait.
#
# L'exemption reste fondee sur le TITRE (meme principe que la liste fermee
# ci-dessus) mais avec un ANCRAGE COMPLET : le titre doit etre le mot-cle
# lui-meme, eventuellement precede d'une numerotation de section. Une PHRASE
# qui commence par le mot-cle n'est passtructurelle : « Navigation dans un
# graphe RDF » reste signale comme lecture.
#
# Mesure (corpus `main`, 2026-11-03) : 17 cellules portent un titre exact de
# cette famille (10 « Navigation », 7 « Liens »), toutes des sections de liens ;
# la premiere occurrence « Prochaines etapes » apres un exercice est mesuree
# sur la PR #24303 (`Tweety-07b-Ranking-Probabilistic-Python.ipynb`, cellule
# 23), ou la cellule de cloture du carnet (transition vers le carnet suivant +
# liens de navigation) est ajoutee juste apres le stub du dernier exercice.
#
# Hors perimetre DELIBERE : les titres de RECAP (« Resume », « A retenir »,
# « Recapitulatif », « Bilan ») ne sont PAS ajoutes -- un recapitulatif peut
# etre un contenu que l'etudiant doit lire APRES l'exercice ; leur nombre
# (mesure : 29 « Resume », 19 « A retenir », 7 « Recapitulatif », 5 « Bilan »
# sur le corpus) est laisse a l'arbitrage du coordinateur.
CLOSING_NAV_TITLE_RE = re.compile(
    r"^(?:\d+(?:\.\d+)*\.?\s+)?"
    r"(?:prochaines etapes|next steps|navigation|liens|links)"
    r"(?:\s+et\s+suite)?$",
    re.IGNORECASE,
)
# Carve-out #24164 : une **prose de transition vers l'etape suivante** n'est pas
# une lecture de la sortie qui la precede. Classes mesurees sur 10
# signalements (PR #23840, `App-03-NurseScheduling-Python.ipynb`) -- decomposition
# rejouee sur le head (revue Hermes #24309), l'issue melangeait gras et
# non-gras dans son compte 8/2 :
#   (a) une cellule de **separateur horizontal** (`***`) posee devant un titre
#       de section -- `***` puis `## 2. Formulation du probleme` : 3 des 10.
#       La cellule ne commence pas par `#`, donc `is_reading_or_prose` la
#       voyait comme de la prose et elle gonflait le compte de la sortie
#       precedente ;
#   (b) un **libelle d'etape en gras** (`**Etape 2 : contrainte de couverture
#       (C1)**`) : 4 des 10 signalements. `EXERCISE_STATEMENT_TITLE_RE` couvre
#       deja le gras `**Exercice N**` (#23439) ; il manquait la forme `Etape`.
#   (c) prose de transition NON GRASSEE sans titre (`Definissons...`,
#       `Construisons...`) : 3 des 10, hors carve-out (limite assumee
#       documentee dans la docstring de `is_step_transition`).
# Les garde-fous sont ceux des autres carve-outs : une lecture TITREE reste une
# lecture, un titre d'interpretation dissimule dans le corps et une citation de
# sortie (`OUTPUT_CITATION_RE`) disqualifient le carve-out.
# Le separateur de section n'est plus redefini ici : la definition vient du
# module partage `_markdown_headings.py` (importe en haut de fichier, ligne
# 160). Deux definitions du meme concept divergeaient — la locale n'acceptait
# pas la forme espacee (`* * *`) que la lecture de titre accepte deja depuis
# #23397. Unification mesuree SANS EFFET sur le corpus : 2 257 carnets,
# 48 546 cellules markdown, 0 ligne dont le classement change et 0 verdict de
# `is_exercise_statement` inverse (#29112).
STEP_BOLD_LABEL_RE = re.compile(r"^\*\*[^*]+\*\*\s*$")
STEP_LABEL_WORD_RE = re.compile(r"\b(?:etape|étape|step|partie)\b", re.IGNORECASE)
# Miroir anglais des deux garde-fous du carve-out (#20777) : le titre s'est
# ouvert a « Exercise » pour les jumeaux `_en`, les gardes suivent -- ouvrir
# le titre sans ouvrir les gardes rouvrirait le trou que la decision #17777
# avait ferme (« une interpretation deguisee sous un titre d'exercice reste
# signalee »). Ces deux regex ne servent QUE dans is_exercise_statement et
# is_section_intro ; le detecteur principal INTERPRETATION_RE est intact.
HIDDEN_INTERPRETATION_HEADING_RE = re.compile(
    r"^#{1,6}\s*(lecture|reading|interpre|interpret|analys[ei])", re.IGNORECASE
)
OUTPUT_CITATION_RE = re.compile(
    r"\b(?:l[ae]s?|une?|cette?)\s+(?:sorties?|outputs?|prints?|affichages?)\b"
    r"|\bl\s*['’]\s*(?:sortie|output|affichage)\b"
    r"|\bcomme\s+le\s+montre\s+(?:la|le|l['’])"
    r"|\b(?:on\s+observe|on\s+voit|on\s+lit)\b"
    r"|\b(?:the|an?|these|those)\s+(?:outputs?|prints?|displays?)\b"
    r"|\bas\s+(?:shown|demonstrated)\s+by\s+the\b"
    r"|\bwe\s+(?:observe|see|read)\b",
    re.IGNORECASE,
)

# Carve-out meta-notes (#18606, decision ai-01 30/09 c.5916807033, « voie 2 ») :
# une cellule markdown AJOUTEE portant un tag de la liste fermee ci-dessous
# declare une meta-note -- un renvoi methodologique (audit, verdict SOTA,
# source des donnees), pas une lecture d'interpretation. Quatre gardes :
#   1. liste fermee : tout autre tag reste sans effet ;
#   2. cellules AJOUTEES seulement -- le check vit apres les exemptions de
#      revision, une cellule reecrite ou deplacee ne se blanchit pas par tag ;
#   3. chaque exemption est RENDUE dans le resume du check-run (notebook,
#      id de cellule, tag) -- elle sort du compte bloquant, pas du regard ;
#   4. contre-exemples portes par la suite de tests (lecture « Source » non
#      taggee, tag sur reecriture, tag hors liste).
META_NOTICE_TAGS = ("audit-notice", "sota-notice", "source-notice")


def meta_notice_tag(cell: dict) -> str | None:
    """Tag de meta-note porte par la cellule, ou None (liste fermee #18606)."""
    tags = cell.get("metadata", {}).get("tags") or []
    for t in tags:
        if t in META_NOTICE_TAGS:
            return t
    return None


def deaccent(s: str) -> str:
    return "".join(
        c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c)
    )


def cell_source(c: dict) -> str:
    s = c.get("source", "")
    return "".join(s) if isinstance(s, list) else s


def cell_output_text(cell: dict) -> str:
    """Concatene le texte de toutes les sorties d'une cellule de code."""
    parts = []
    for o in cell.get("outputs") or []:
        if isinstance(o, dict):
            t = o.get("text")
            if isinstance(t, list):
                parts.append("".join(t))
            elif isinstance(t, str):
                parts.append(t)
            data = o.get("data")
            if isinstance(data, dict) and "text/plain" in data:
                d = data["text/plain"]
                parts.append("".join(d) if isinstance(d, list) else str(d))
    return "\n".join(parts)


def cell_title(src: str) -> str:
    """Premiere ligne qui PORTE un titre, nettoyee des marques markdown.

    Ce n'est deliberement pas « premiere ligne non vide » : une ligne de
    separation (`***`, `---`) est non vide et ne porte aucun titre. S'y arreter
    rendait un titre VIDE -- donc la cellule entiere invisible au detecteur,
    meme quand son en-tete etait bien une lecture (#17134, seconde borne de la
    meme famille que le `\\b` de INTERPRETATION_RE). Le cas se rencontre a chaque
    repli de conclusion qui ouvre la cellule sur un separateur.
    """
    for line in src.splitlines():
        line = line.strip()
        if not line:
            continue
        if HTML_ANCHOR_ONLY_RE.match(line):
            # #26602 : une ancre HTML seule ne porte aucun titre ; le titre
            # est la ligne suivante. Sans ce saut, une lecture precedee de son
            # ancre n'etait plus reconnue comme lecture (et une enonce
            # precedee de son ancre ne l'etait plus comme enonce).
            continue
        title = TITLE_STRIP_RE.sub("", line).strip()
        if title:
            return title
    return ""


def title_line_index(lines: list[str]) -> int | None:
    """Index de la premiere ligne de **titre** d'une cellule markdown.

    « Premiere ligne non vide » n'est pas toujours la ligne de titre : une
    ANCRE HTML seule (`<a id="exercice-2"></a>`) precede parfois le titre
    (#26602). Une ancre ne porte aucun contenu -- elle sert la navigation --
    donc elle est sautee ; la ligne suivante est alors le titre, et c'est
    elle que les carve-outs doivent tester.

    Les lignes vides sont sautees comme partout ailleurs ; les separateurs
    (`***`, `---`) restent du ressort de `cell_title`, qui les sait ignorer.
    """
    for i, line in enumerate(lines):
        s = line.strip()
        if not s:
            continue
        if HTML_ANCHOR_ONLY_RE.match(s):
            continue
        return i
    return None


def is_interpretation_title(title: str) -> bool:
    return bool(INTERPRETATION_RE.match(deaccent(title).lower()))


def is_named_second(title: str) -> bool:
    return bool(NAMED_SECOND_RE.match(deaccent(title).lower()))


def is_reading_cell(cell: dict) -> bool:
    """Une cellule markdown est une 'lecture' au sens de la regle user si elle
    porte un en-tete d'interpretation (Lecture / Lecture chiffree /
    Interpretation / Analyse). Les '### Conclusion', '### Mise en place',
    '### Resultats' ne sont PAS des lectures : ce sont des transitions /
    organisation, pas des commentaires de sortie.

    Cette definition sert de discriminant dans le mode DIFF : on signale
    une 'lecture ajoutee' quand la cellule de code en base avait DEJA une
    lecture (de ce type la) derriere elle -- pas une simple transition.
    """
    if cell.get("cell_type") != "markdown":
        return False
    return is_interpretation_title(cell_title(cell_source(cell)))


def looks_like_reading_after_exercise(cell: dict) -> bool:
    """Heuristique plus large qu'``is_reading_cell`` : une cellule md qui
    suit un exercice peut etre une 'lecture pour la sortie attendue' meme
    si elle n'a pas d'en-tete 'Lecture / Analyse'. Le spec #17464 (bucket
    3) dit « apres une cellule d'exercice (stub TODO / sans sortie) » sans
    exiger un en-tete : un paragraphe descriptif sur la sortie attendue
    apres un stub compte autant qu'un '### Lecture' formel.

    On accepte une md SI :
      - elle porte un en-tete d'interpretation (Lecture / Analyse / etc.)
        ; OU
      - elle est constituee d'un (ou plusieurs) paragraphe(s) de prose
        substantielle (> 80 caracteres au total hors titre eventuel) sans
        etre une simple section structurelle.

    On REJETTE les md purement structurels (## Conclusion, ## Exercice
    N, ## References), qui n'ont qu'un en-tete suivi d'un corps court
    ou vide -- ce sont des transitions, pas des lectures. La meme
    exemption vaut pour les titres de TRANSITION de fin de carnet
    (``## Navigation``, ``## Liens``, ``## Prochaines etapes``) : ce sont
    des liens, pas une lecture d'une sortie (cf ``CLOSING_NAV_TITLE_RE``).

    Garde-fou #17777 (meme discriminant qu'``is_reading_or_prose`` : le titre,
    pas la longueur du corps) : un titre de section (``## Conclusion``,
    ``## Ressources``, ``## Plan``) place APRES un exercice reste structurel,
    meme long -- le releve par sortie l'exempte deja par le titre, le bucket
    positionnel doit faire de meme, sinon une conclusion de fin de carnet
    (pattern du gabarit canon, ex. carnet 06 corps 866 chars) tombe en faux
    positif. Une cellule dont le premier titre n'est PAS un titre de section
    garde l'heuristique historique (> 80 chars) : c'est une vraie lecture
    deguisee en prose titre.
    """
    if cell.get("cell_type") != "markdown":
        return False
    if is_reading_cell(cell):
        return True
    src = cell_source(cell).strip()
    if not src:
        return False
    # #26602 : la ligne de titre peut etre precedee d'une ancre HTML seule.
    lines = src.splitlines()
    k = title_line_index(lines)
    if k is None:
        return False
    first_line = lines[k].lstrip()
    if first_line.startswith("#"):
        # Titre de section (## Conclusion / ## Ressources / ## Plan ...) :
        # structurel par le titre, jamais une lecture -- la longueur du corps
        # est hors discriminant (meme principe que ``is_reading_or_prose``).
        title = deaccent(cell_title(src)).lower()
        if (SECTION_TITLE_AFTER_EXERCISE_RE.match(title)
                or CLOSING_NAV_TITLE_RE.match(title)):
            return False
        body = "\n".join(lines[k + 1:]).strip()
        return len(body) > 80
    # Pas de titre markdown : c'est un paragraphe libre. S'il est > 80 chars,
    # c'est vraisemblablement une lecture descriptive (pas juste un
    # en-tete de section).
    return len(src) > 80


# Separateur de section horizontal : `***`, `---`, `___` (forme espacee
# comprise, `* * *`). Une cellule markdown peut OUVRIR sur un tel separateur
# avant son titre -- c'est le cas des titres d'exercice poses juste apres la
# section precedante. (#23397)
# La definition du separateur et la lecture du titre sont desormais celles de
# `_markdown_headings.py`, partagees avec `check_credited_examples.py`
# (#29112) : deux definitions divergentes d'un meme concept etaient la cause
# de l'angle mort sur les exemples guides credites.


def _first_title_line(src: str) -> str:
    """Premiere ligne qui porte un TITRE dans `src`, en ignorant les lignes
    vides et les separateurs de section qui le precedent en tete de cellule.

    Un en-tete `### Exercice ...` qui n'est PAS en premiere ligne (parce
    qu'un separateur `***`/`---`/`___` ou une ligne vide ouvre la cellule)
    doit tout de meme compter comme un titre : c'est lui qui ferme la section,
    pas le separateur. Sans ce geste, la remontee de `_section_header` passait
    au-dessus du titre d'exercice et rattachait son stub a l'en-tete credite
    deux cellules plus haut, blanchissant un vrai exercice. (#23397)

    Implementation : `first_title_line` de `_markdown_headings.py` -- la
    definition partagee (cf. le commentaire de rappel plus haut).
    """
    return first_title_line(src)


def _governing_header(cells: list[dict], idx: int) -> dict | None:
    """En-tete markdown qui commande la cellule `idx` (None s'il n'y en a pas).

    Remontee en arriere : les cellules markdown SANS titre sont ignorees
    (c'est de la prose, pas un en-tete) ; le premier TITRE markdown trouve
    commande la cellule. Une cellule de CODE interrompt la remontee : le lien
    de section est rompu, et l'on ne rattache pas la cellule a un titre qui
    precede une autre section de code.
    """
    for j in range(idx - 1, -1, -1):
        cell = cells[j]
        if cell.get("cell_type") == "code":
            return None
        if cell.get("cell_type") != "markdown":
            continue
        src = cell_source(cell).strip()
        if not src:
            continue
        if src.split("\n", 1)[0].lstrip().startswith("#"):
            return cell
    return None


def _section_header(cells: list[dict], idx: int) -> dict | None:
    """En-tete markdown de la SECTION qui contient la cellule `idx`.

    Regle de SECTION : une cellule de CODE n'interrompt PAS la remontee --
    le premier TITRE markdown trouve commande toute la section, combien
    que soient les cellules de code entre le titre et la cellule. Elle
    cohabite avec `_governing_header` (regle de LIEN, une cellule de code
    rompt le lien), qui reste la regle du lien generique -- y compris son
    miroir dans `count_exercises.py`.

    Un TITRE compte meme quand il n'est pas en premiere ligne de sa cellule
    (`_first_title_line` ignore les lignes vides et les separateurs `***` /
    `---` / `___` qui l'ouvrent) : un titre d'exercice pose apres un
    separateur ferme la section, sinon son stub serait rattache a l'en-tete
    credite de la section precedante et blanchi. (#23397)
    """
    for j in range(idx - 1, -1, -1):
        cell = cells[j]
        if cell.get("cell_type") != "markdown":
            continue
        src = cell_source(cell).strip()
        if not src:
            continue
        if _first_title_line(src).startswith("#"):
            return cell
    return None


def is_credited_example_code(cells: list[dict], idx: int) -> bool:
    """Vrai si la cellule de code `idx` est le code d'un EXEMPLE GUIDE CREDITE.

    La digestion des travaux etudiants (#15042) convertit l'exercice d'un
    etudiant en **exemple guide credite** : le titre de section porte
    `### Exemple ... (credite #PR)` et le code de l'etudiant est conserve
    VERBATIM -- en-tete d'origine `# Exercice N - ...` compris. Le jeton
    « Exercice » est donc present PAR CONSTRUCTION dans un exemple, et
    `is_exercise_cell` le classait « exercice » : la lecture posee apres
    l'exemple etait alors signalee EXERCISE_READING (faux positif mesure sur
    #23378, PR #23368).

    Le role d'une cellule de code se lit dans l'en-tete qui la commande :
    sous `### Exemple ... (credite #PR)` le code est un exemple resolu ;
    sous `### Exercice N` il reste un stub. L'ATTRIBUTION est exigee : un
    simple `### Exemple` sans credit ne dit rien du role du code.

    Regle de SECTION (#23397) : la commande se lit par `_section_header` --
    le premier TITRE markdown au-dessus de la cellule, les cellules de code
    intermediaires n'interrompant PAS la remontee. Un exemple credite qui
    porte plusieurs cellules de code est blanchi sur TOUTES, dans la limite
    de sa section : un NOUVEAU titre markdown (exemple : l'exercice qui suit
    l'exemple) ferme la section, et le code sous ce titre redevient
    classifiable « exercice » -- l'elargissement ne blanchit donc jamais un
    exercice pose apres un code quelconque, qui ne partage pas l'en-tete
    credite.

    Mesure du 2026-11-06 au head (1 751 carnets, 22 575 cellules de
    code, 168 en-tetes credites, 16 sections multi-code) : la regle de
    section blanchit 187 cellules contre 168 sous la regle de lien --
    strictement superset, 19 cellules gagnees, aucune perdue ; 14 de ces
    19 sont suivies d'une lecture (le cas ou le faux positif EXERCISE_READING
    se produisait). Le role du code se lit par SECTION, pas par lien : c'est
    ce que la mesure porte.
    """
    header = _section_header(cells, idx)
    return header is not None and is_credited_example_header(header)


def is_exercise_cell(
    cell: dict,
    cells: list[dict] | None = None,
    idx: int | None = None,
) -> bool:
    """Une cellule de code est 'exercise' si elle porte un marqueur d'exercice
    OU un stub TODO dans sa source. On accepte aussi une sortie litterale
    `Exercice a completer` : la convention des carnets CoursIA est d'afficher
    ce message quand l'etudiant n'a pas complete (cf C.1) -- la cellule reste
    pedagogiquement un exercice, meme si elle a ete executee une fois.

    Cette definition suit le contrat C.1 (`pas d'erreur volontaire dans un
    exercice`) : un exercice abouti a execution_count != None et une sortie
    utile, donc il ne ressemble plus a un stub -- l'heuristique reste
    applicable tant que la cellule declare sa nature d'exercice.

    Carve-out #23378 : une cellule placee sous un en-tete d'EXEMPLE GUIDE
    CREDITE n'est pas un exercice, meme si sa source porte le jeton
    « Exercice » (l'en-tete etudiant est conserve verbatim par la
    digestion). Le carve-out porte sur le JETON seul : une sortie litterale
    « Exercice a completer » reste, elle, le signal d'un travail NON acheve
    -- sous un exemple ou ailleurs.
    """
    if cell.get("cell_type") != "code":
        return False
    # Signal le plus FORT d'abord : une sortie litterale « Exercice a completer »
    # dit un travail NON acheve, et cela prime sur le jeton de l'en-tete
    # etudiant conserve verbatim. Le carve-out #23378 porte sur le JETON seul.
    out_text = cell_output_text(cell).strip().lower()
    out_text_deac = deaccent(out_text)
    if (
        "exercice a completer" in out_text_deac
        or "exercice a terminer" in out_text_deac
        or "a completer" in out_text_deac
    ):
        return True
    src = cell_source(cell)
    if any(tok in src for tok in EXERCISE_TOKENS):
        if cells is not None and idx is not None and is_credited_example_code(cells, idx):
            return False
        return True
    return False


def is_reading_or_prose(cell: dict) -> bool:
    """Vrai si la cellule md **commente une sortie** : une lecture titree
    (Lecture / Interpretation / Analyse) ou un paragraphe non titre.

    Le complement est ce que la decision #17777 nomme « un en-tete de
    section » : une cellule dont le titre est un titre d'organisation
    (``## 2. Tests statistiques``, ``## Conclusion``, ``## References``) --
    elle structure le parcours, elle ne commente rien. Le discriminant est le
    **titre**, pas la longueur du corps : ``## 3. Bootstrap et IC95`` suivi de
    trois paragraphes reste un titre de section.

    Le mode diff s'en sert pour savoir si un code avait **deja** une lecture
    derriere lui : sinon, l'ajout d'une lecture est le geste PRESCRIT par le
    mandat, pas un doublonnage.
    """
    if cell.get("cell_type") != "markdown":
        return False
    if is_reading_cell(cell):
        return True
    # #26602 : la ligne de TITRE peut etre precedee d'une ancre HTML seule ;
    # c'est elle qu'on teste, pas la premiere ligne non vide.
    lines = cell_source(cell).splitlines()
    k = title_line_index(lines)
    if k is None:
        return False
    return not lines[k].lstrip().startswith("#")


def is_exercise_statement(cell: dict, cells: list[dict], idx: int) -> bool:
    """Vrai si ``cells[idx]`` est un **enonce d'exercice** au sens de la forme
    canonique du depot : un titre `## Exercice N` adjacent a son stub.

    Quatre conditions, toutes necessaires (#17777, decision ai-01
    2026-09-25 « option a, le carve-out d'organe ») :

      1. la premiere ligne de TITRE est un en-tete `Exercice ...` -- les
         ancres HTML seules qui la precedent sont sautees (#26602) ;
      2. la cellule precedente **ou** suivante est un stub d'exercice
         (``is_exercise_cell``) -- l'enonce vit a cote de son stub ;
      3. aucun en-tete d'interpretation n'est dissimule dans le corps
         (un `### Lecture :` sous le titre d'exercice) ;
      4. le corps ne cite pas de sortie (``OUTPUT_CITATION_RE``) : citer une
         sortie est le geste de l'interpretation, pas celui de l'enonce.

    Les conditions 3 et 4 sont les garde-fous du controle negatif de la
    decision : « une interpretation deguisee sous un titre d'exercice » reste
    signalee.
    """
    if cell.get("cell_type") != "markdown":
        return False
    lines = cell_source(cell).splitlines()
    # #26602 : le TITRE peut etre precede d'une ancre HTML seule ; c'est lui
    # qu'on teste, pas la premiere ligne non vide.
    k = title_line_index(lines)
    if k is None:
        return False
    if not EXERCISE_STATEMENT_TITLE_RE.match(lines[k].strip()):
        return False
    prev_cell = cells[idx - 1] if idx > 0 else None
    next_cell = cells[idx + 1] if idx + 1 < len(cells) else None
    neighbours = ((prev_cell, idx - 1), (next_cell, idx + 1))
    if not any(
        c is not None and is_exercise_cell(c, cells, c_idx) for c, c_idx in neighbours
    ):
        return False
    body = lines[k + 1:]
    has_hidden_heading = any(
        HIDDEN_INTERPRETATION_HEADING_RE.match(line.strip())
        for line in body if line.strip()
    )
    cites_output = bool(
        OUTPUT_CITATION_RE.search(deaccent("\n".join(body)).lower())
    )
    return not (has_hidden_heading or cites_output)


def is_step_transition(cell: dict) -> bool:
    """Vrai si ``cell`` est une **prose de transition** vers l'etape suivante.

    Carve-out #24164. Une transition annonce le code qui SUIT ; elle ne
    commente pas la sortie qui la precede, et ne doit donc pas gonfler le
    compte de lectures de cette sortie. Deux formes admises :

      (a) un **separateur horizontal** (``***``) seul, ou suivi d'un titre de
          section ``#`` -- la forme ``*** \\n\\n ## 2. ...`` mesuree ;
      (b) un **libelle d'etape entierement en gras** portant le mot
          ``Etape``/``Step``/``Partie`` (``**Etape 2 : contrainte (C1)**``).

    Quatre garde-fous, les memes que ``is_exercise_statement`` :
    une lecture TITREE reste une lecture (``is_reading_cell``) ; un titre
    d'interpretation dissimule dans le corps disqualifie ; une citation de
    sortie disqualifie ; et pour (a) un separateur suivi de PROSE (et non d'un
    titre) reste du texte, donc une lecture.

    LIMITE ASSUMEE : les transitions en prose NON GRASSEE sans titre
    (``Construisons maintenant le modele CP-SAT...``) ne sont pas couvertes.
    Leur blanchiment demanderait de decider qu'une prose sans titre qui precede
    du code n'est jamais une lecture -- changement semantique que #24164 laisse
    a l'arbitrage du proprietaire de l'organe (option 3). Mesure (rejouee sur
    le head, revue Hermes #24309) : 4 des 10 signalements de #23840 tombent
    sous (b), 3 sous (a), 3 restent hors carve-out (prose non grassee sans
    titre) -- la decomposition 8/2 heritait du classement mixte de l'issue.
    """
    if cell.get("cell_type") != "markdown":
        return False
    if is_reading_cell(cell):
        return False
    lines = [line.strip() for line in cell_source(cell).splitlines()]
    first_k = next((k for k, line in enumerate(lines) if line), None)
    if first_k is None:
        return False
    first = lines[first_k]
    rest = [line for line in lines[first_k + 1:] if line]
    is_rule = bool(HORIZONTAL_RULE_RE.match(first))
    is_step_label = bool(STEP_BOLD_LABEL_RE.match(first)) and bool(
        STEP_LABEL_WORD_RE.search(deaccent(first))
    )
    if not (is_rule or is_step_label):
        return False
    if is_rule and rest and not rest[0].startswith("#"):
        # separateur suivi de prose : decoration de texte, pas de titre
        return False
    if any(HIDDEN_INTERPRETATION_HEADING_RE.match(line) for line in rest):
        return False
    if OUTPUT_CITATION_RE.search(deaccent("\n".join(rest)).lower()):
        return False
    return True


def is_section_intro(cell: dict) -> bool:
    """Vrai si ``cell`` est un **en-tete de section** au sens du carve-out
    #17777 : un titre d'organisation (``## 2. Tests statistiques``,
    ``### 8.2 R02 -- ...``) qui introduit le code qui suit, pas une lecture.

    Extension du carve-out a ``READING_BEFORE_CODE`` : la decision #17777
    pose le principe (« le discriminant est le titre, pas la longueur du
    corps ») et l'appliquait a l'enonce d'exercice et au budget par sortie ;
    le bucket positionnel restait le seul a condamner un en-tete de section
    devant son code ( mesure #18050 : 3 FPs ``### 8.x R0N`` devant leur
    ``#check`` ). Ne sont PAS exemptees : la lecture titre
    (``is_reading_cell``), la prose non titree (``is_reading_or_prose``),
    l'en-tete qui cache une interpretation dans son corps, ou qui cite une
    sortie -- memes garde-fous que ``is_exercise_statement``.
    """
    if cell.get("cell_type") != "markdown":
        return False
    if is_reading_or_prose(cell):
        return False
    lines = cell_source(cell).splitlines()
    # #26602 : comme `is_exercise_statement`, la ligne de titre est la
    # premiere ligne non vide NON ANCRE.
    k = title_line_index(lines)
    if k is None:
        return False
    body = lines[k + 1:]
    has_hidden_heading = any(
        HIDDEN_INTERPRETATION_HEADING_RE.match(line.strip())
        for line in body if line.strip()
    )
    cites_output = bool(
        OUTPUT_CITATION_RE.search(deaccent("\n".join(body)).lower())
    )
    return not (has_hidden_heading or cites_output)


def overlap_metrics(nb: dict, i: int, j: int) -> dict:
    """Jaccard mots pleins + containment mots rares entre cellules i et j."""
    words = {ci: content_words(t) for ci, t in markdown_cells(nb)}
    df: Counter[str] = Counter()
    for ws in words.values():
        df.update(ws)
    wi, wj = words.get(i, set()), words.get(j, set())
    union = wi | wj
    jaccard = round(len(wi & wj) / len(union), 3) if union else 0.0
    rare_i = {w for w in wi if df[w] <= MAX_DF}
    rare_shared = rare_i & wj
    containment = round(len(rare_shared) / len(rare_i), 3) if rare_i else 0.0
    return {
        "jaccard": jaccard,
        "rare_containment": containment,
        "shared_rare_words": len(rare_shared),
        "shared_rare_sample": sorted(rare_shared)[:8],
    }


def detect(nb: dict) -> list[dict]:
    cells = nb.get("cells", [])
    titles = {
        i: cell_title(cell_source(c))
        for i, c in enumerate(cells)
    }
    findings: list[dict] = []
    for i in range(len(cells) - 1):
        a, b = cells[i], cells[i + 1]
        if a.get("cell_type") != "markdown" or b.get("cell_type") != "markdown":
            continue
        ta, tb = titles[i], titles[i + 1]
        if not (is_interpretation_title(ta) and is_interpretation_title(tb)):
            continue
        kind = (
            "named_split"
            if NAMED_FIRST_RE.match(deaccent(ta).lower()) and is_named_second(tb)
            else "generic_pair"
        )
        findings.append({
            "type": kind,
            "cells": [i, i + 1],
            "titles": [ta[:70], tb[:70]],
            **overlap_metrics(nb, i, i + 1),
        })
    # Variante secondaire : meme couple separe par UNE cellule de code.
    for i in range(len(cells) - 2):
        a, mid, b = cells[i], cells[i + 1], cells[i + 2]
        if mid.get("cell_type") != "code":
            continue
        if a.get("cell_type") != "markdown" or b.get("cell_type") != "markdown":
            continue
        ta, tb = titles[i], titles[i + 2]
        if not (is_interpretation_title(ta) and is_named_second(tb)):
            continue
        # Ne pas doubler un named_split deja compte (cas impossible ici :
        # la cellule du milieu est du code), garder pour la lisibilite.
        findings.append({
            "type": "separated_by_code",
            "cells": [i, i + 2],
            "titles": [ta[:70], tb[:70]],
            **overlap_metrics(nb, i, i + 2),
        })
    return findings


# --- #17464 : mode DIFF -- cellule ajoutee qui viole la regle ----------------


def _classify_context(cells: list[dict], idx: int) -> tuple[str, str]:
    """Renvoie (prev_role, next_role) pour la cellule idx.

    prev_role / next_role sont parmi : "md", "code_with_output", "exercise", "BOUNDARY".
    "code_with_output" = cellule de code executee (a une sortie ou un exec_count).
    """
    def role(c, c_idx):
        if c is None:
            return "BOUNDARY"
        if c.get("cell_type") == "markdown":
            return "md"
        if is_exercise_cell(c, cells, c_idx):
            return "exercise"
        return "code_with_output"

    prev = cells[idx - 1] if idx > 0 else None
    nxt = cells[idx + 1] if idx + 1 < len(cells) else None
    return role(prev, idx - 1), role(nxt, idx + 1)


_PURE_FENCE_RE = re.compile(r"```[^\n]*\n.*?```\Z", re.DOTALL)


def _is_pure_fence(cell: dict) -> bool:
    """Vrai si la cellule markdown est reduite a UN bloc fence, sans prose.

    C'est le gabarit exact d'une conversion code->markdown (pseudo-code fige,
    #18602) : ouverture ```` ``` ````, corps, fermeture -- rien avant, rien
    apres. Ce n'est ni une lecture ni de la prose : la cellule represente le
    code qu'elle etait. La lecture qui la suit commentait SA sortie (disparue
    avec la conversion), pas celle du code au-dessus -- la remontee s'arrete
    donc sur elle comme sur un exercice. Une cellule faite uniquement de
    fences (une ou plusieurs conversions) l'est aussi : chaque fence fige un
    code dont la sortie a disparu. Seule la cellule qui MELANGE prose et
    fence n'est pas une pure fence : ses lectures restent rattachees au code
    au-dessus.
    """
    if cell.get("cell_type") != "markdown":
        return False
    src = cell_source(cell).strip()
    if not src.startswith("```"):
        return False
    return bool(_PURE_FENCE_RE.match(src))


def _output_key_above(cells: list[dict], idx: int) -> str | None:
    """Source de la cellule de code dont ``cells[idx]`` commente la sortie.

    La sortie est identifiee par la **source de sa cellule de code** (#17044,
    decision ai-01 c.5836401913). La remontee s'arrete a la premiere cellule de
    code : c'est elle, et elle seule, que la lecture commente. ``None`` s'il n'y
    a rien a lire -- aucun code au-dessus, code d'exercice, code jamais
    execute, ou pure fence de conversion (#18602) -- la lecture sous la fence
    commentait la sortie du code converti, pas celle du code au-dessus.
    """
    for j in range(idx - 1, -1, -1):
        c = cells[j]
        if c.get("cell_type") != "code":
            if _is_pure_fence(c):
                return None
            continue
        if is_exercise_cell(c, cells, j):
            return None
        if c.get("execution_count") is not None or (c.get("outputs") or []):
            return cell_source(c)
        return None
    return None


def readings_by_output(nb: dict) -> Counter[str]:
    """Nombre de lectures rattachees a chaque sortie de code du carnet.

    C'est ce compte, et lui seul, que le mode diff compare entre la base et la
    tete (#17044, decision c.5836401913) : une cellule markdown dont la source
    est neuve n'est pas, a elle seule, un ajout -- une fusion, une revision ou
    un deplacement laissent ce compte inchange. Une pure fence de conversion
    code->markdown (#18602) n'est pas une lecture : elle ne gonfle le compte
    d'aucune sortie.
    """
    cells = nb.get("cells", [])
    counts: Counter[str] = Counter()
    for i, c in enumerate(cells):
        if not is_reading_or_prose(c) or _is_pure_fence(c):
            continue
        # Meme carve-out que la boucle principale (ligne ~832) : un enonce
        # d'exercice n'est PAS une lecture. Sans lui, un enonce place entre une
        # sortie et son stub etait compte comme une lecture de cette sortie --
        # et la premiere lecture ajoutee sous cette sortie etait signalee
        # SECOND_READING (faux positif mesure sur #23439).
        if is_exercise_statement(c, cells, i):
            continue
        # Carve-out #24164 : une prose de transition (`***` devant un titre,
        # libelle d'etape en gras) annonce le code qui suit, elle ne commente
        # pas la sortie qui precede -- elle ne compte pas comme lecture.
        if is_step_transition(c):
            continue
        key = _output_key_above(cells, i)
        if key is not None:
            counts[key] += 1
    return counts


def increased_outputs(base_nb: dict | None, head_nb: dict) -> dict[str, int]:
    """Sorties dont le nombre de lectures AUGMENTE de la base a la tete.

    Une sortie absente de la base est ignoree : elle n'a pas de compte
    anterieur auquel comparer, et la premiere lecture posee sous un code neuf
    est le geste que le mandat PRESCRIT, pas un doublonnage. C'est ce qui
    distingue « ajouter une lecture » de « rendre une sortie a sa lecture ».
    """
    if base_nb is None:
        return {}
    base_readings = readings_by_output(base_nb)
    head_readings = readings_by_output(head_nb)
    return {
        key: head_readings[key] - n
        for key, n in base_readings.items()
        if head_readings.get(key, 0) > n
    }


def _finding(kind: str, cells: list[dict], idx: int) -> dict:
    """Constat nomme pour la cellule ``idx``, avec son contexte immediat."""
    prev_role, next_role = _classify_context(cells, idx)
    prev = cells[idx - 1] if idx > 0 else None
    nxt = cells[idx + 1] if idx + 1 < len(cells) else None
    prev_src = cell_source(prev)[-60:] if prev is not None else ""
    nxt_src = cell_source(nxt)[:60] if nxt is not None else ""
    return {
        "type": kind,
        "cells": [idx],
        "src_first_120": cell_source(cells[idx])[:120].replace("\n", " | "),
        "prev_role": prev_role,
        "next_role": next_role,
        "prev_src_last_60": prev_src.replace("\n", " | "),
        "next_src_first_60": nxt_src.replace("\n", " | "),
    }


def _attached_sources(nb: dict, key: str) -> set[str]:
    """Sources des cellules qu'une base rattache a la sortie ``key``.

    Sert a distinguer, dans le releve final, la cellule que la tete a fait
    ENTRER sur cette sortie (sa source n'y etait pas rattachee en base) du
    doublon byte-identique et de la revision deplacee.
    """
    cells = nb.get("cells", [])
    return {
        cell_source(c) for i, c in enumerate(cells)
        if _output_key_above(cells, i) == key
    }


def detect_added_readings(head_nb: dict, base_nb: dict | None,
                          exempted_out: list[dict] | None = None) -> list[dict]:
    """Mode DIFF (#17464) : signale les cellules markdown **ajoutees** dans une PR
    dont la position viole la regle user « une sortie = une lecture ».

    Carve-out meta-notes (#18606) : une cellule AJOUTEE portant un tag de
    ``META_NOTICE_TAGS`` (liste fermee) n'est pas signalée et ne consomme pas
    le budget de lecture de sa sortie ; chaque exemption est apposee dans
    ``exempted_out`` (si fourni) pour etre rendue dans le resume du check-run
    (garde 3 de la decision). Une cellule reecrite ou deplacee ne passe jamais
    par ce carve-out (garde 2).

    Algorithme :
      1. Si ``base_nb`` est None, retourne une liste vide.
      2. Diff par multiset de sources (entre par sources, pas par id -- la
         campagne a produit des cellules sans id et des ids dupliques).
      3. Une cellule qui REVISE en place celle qui occupait le meme slot n'est
         pas un ajout : le mandat prescrit cette revision (« si on rajoute une
         lecture, on modifie le paragraphe existant »). Trois signaux l'exemptent
         -- id conserve (meme decale), source identique au meme index, ou deux
         cellules markdown au meme index.
      4. Pour chaque cellule ajoutee qui est markdown, classifier via le
         **contexte HEAD** :
           - ``EXERCISE_READING``    prev_role == "exercise"
           - ``READING_BEFORE_CODE`` next_role == "code_with_output" ET
                                     prev_role != "code_with_output"
           - ``SECOND_READING``      la sortie que la cellule commente porte
                                     **plus de lectures en tete qu'en base**

    Le discriminant de ``SECOND_READING`` est un **compte par sortie**, pas un
    jugement par cellule (#17044, decision ai-01 c.5836401913) : on releve, pour
    chaque sortie (identifiee par la source de sa cellule de code), le nombre de
    lectures qui la suivent, en base et en tete. Le constat n'existe que si ce
    compte MONTE. Une fusion de deux lectures en une, un deplacement, une
    revision laissent le compte inchange ; une sortie absente de la base est
    ignoree (sa premiere lecture est le geste prescrit). Les deux filtres
    topologiques que ce compte remplace -- « premiere lecture legitime apres un
    code », « encart sans code execute au-dessus » -- sont subsumes : aucune de
    ces formes ne fait monter le compte, alors que chacun d'eux laissait passer
    une addition REELLE posee a cote d'une revision.

    Le compte prime sur la place : une lecture ajoutee sous une sortie qui en
    portait deja est un ``SECOND_READING`` **meme si** sa position la fait
    ressembler a une lecture introductive. Sans cette primaute le constat
    retombait sur la revision en place qui l'accompagne, c'est-a-dire sur le
    geste que le mandat prescrit.

    Les deux autres buckets restent **positionnels** : la place d'une cellule
    ajoutee y est jugee comme avant, exemptions de revision comprises.

    Sortie : liste de dicts ``{type, cells, src_first_120, prev_role,
    next_role, prev_src_last_60, next_src_first_60}``, triee par position.
    """
    if base_nb is None:
        return []
    base_cells = base_nb.get("cells", [])
    head_cells = head_nb.get("cells", [])
    base_srcs = [cell_source(c) for c in base_cells]
    head_srcs = [cell_source(c) for c in head_cells]

    base_counter: Counter[str] = Counter(base_srcs)
    head_counter: Counter[str] = Counter(head_srcs)
    # Les ids de la base, consommes un a un : une cellule dont l'id vit encore a
    # ete revisee, meme si une fusion a decale son index (#17044).
    base_id_pool: Counter[str] = Counter(
        c.get("id") for c in base_cells if c.get("id")
    )

    # #17044 -- budget de lectures ajoutees, par sortie. C'est ce dictionnaire,
    # et lui seul, qui autorise un SECOND_READING ; chaque unite est consommee
    # une fois, par une cellule nommee dans le constat.
    excess = increased_outputs(base_nb, head_nb)

    findings: list[dict] = []
    # Cellules ajoutees qui se disputent le budget d'une meme sortie : le
    # verdict se tranche apres la boucle, quand toutes sont connues.
    pending: dict[str, list[int]] = {}
    reported: set[int] = set()
    # Exemptions meta-notes #18606 (garde 3) : collectees pour le resume.
    exempted: list[dict] = []
    exempted_idx: set[int] = set()

    for idx, src in enumerate(head_srcs):
        if head_counter[src] <= base_counter[src]:
            base_counter[src] += 1
            continue
        cell = head_cells[idx]
        if cell.get("cell_type") != "markdown":
            base_counter[src] += 1
            continue

        # Revision en place, pas insertion (cf. etape 3 du docstring) :
        #   (a) l'id de la cellule vit encore en base -- meme a un autre index,
        #       ce qu'une fusion provoque systematiquement ;
        #   (b)/(c) le meme index portait DEJA du markdown en base : la tete a
        #       revise ce slot. Le signal ne depend pas de la classification
        #       lecture/exercice, sinon un simple echappement de `$` dans une
        #       cellule sans id suffisait a la faire passer pour un ajout
        #       (OR-tools-Stiegler, #17747) et le cliquet rougissait le geste
        #       que le mandat prescrit.
        # (b) (source identique au meme index) est un cas particulier de (c)
        # des lors que la cellule de tete est markdown, ce que le test ci-dessus
        # a deja etabli.
        is_rewrite = False
        head_id = cell.get("id")
        if head_id and base_id_pool.get(head_id, 0) > 0:
            base_id_pool[head_id] -= 1
            is_rewrite = True
        if (not is_rewrite and idx < len(base_cells)
                and base_cells[idx].get("cell_type") == "markdown"):
            is_rewrite = True
        if is_rewrite:
            base_counter[src] += 1
            continue

        # Carve-out #17777 (decision ai-01 2026-09-25) : un enonce d'exercice
        # adjacent a son stub n'est pas une lecture. Sans ce filtre il tombe
        # dans READING_BEFORE_CODE (l'enonce precede son propre stub) ou dans
        # EXERCISE_READING (il suit le stub precedent quand les paires
        # enonce|stub s'enchainent) -- mesure sur #17777 : 11 findings sur 3
        # carnets, tous des enonces.
        if is_exercise_statement(cell, head_cells, idx):
            base_counter[src] += 1
            continue

        # Carve-out #24164 : meme filtre qu'a `readings_by_output`. Sans lui, le
        # compte de la boucle principale (qui emet les findings) et celui du
        # ratchet par sortie divergeraient sur la MEME cellule -- la boucle
        # marquerait une transition comme lecture quand le compte la saute.
        if is_step_transition(cell):
            base_counter[src] += 1
            continue

        # Carve-out meta-notes #18606 (garde 2) : le tag ne blanchit qu'une
        # cellule AJOUTEE -- on est ici apres les exemptions de revision et
        # l'enonce d'exercice, donc une reecriture ou un deplacement est deja
        # reparti plus haut. L'exemption est collectee (garde 3) ; son unite
        # est retiree du budget de sa sortie apres la boucle.
        notice_tag = meta_notice_tag(cell)
        if notice_tag is not None:
            exempted.append({
                "cell_index": idx,
                "cell_id": cell.get("id"),
                "tag": notice_tag,
                "src_first_120": src[:120],
            })
            exempted_idx.add(idx)
            base_counter[src] += 1
            continue

        prev_role, next_role = _classify_context(head_cells, idx)
        key = _output_key_above(head_cells, idx)
        # Carve-out #18602 (etendu) : si en base, la cellule a l'index courant
        # etait un **code** execute (conversion code->md en tete, par
        # exemple un pseudo-code squelettique transforme en bloc markdown),
        # et que la cellule de tete au meme index porte un id qui **etait**
        # deja celui de la cellule de base (meme identite, juste le type
        # change), la cellule de tete n'est PAS une lecture nouvelle. Sa
        # presence dans le releve tient a la conversion, pas a une lecture
        # ajoutee. La classer en SECOND_READING produit un faux positif.
        # On garde la garde stricte : il faut que l'id de la cellule de tete
        # etait celui d'une cellule code en base -- les cellules sans id ou
        # avec un id neuf (lecture ajoutee avant du code existant par
        # exemple) ne sont pas couvertes.
        head_id_now = cell.get("id")
        if (idx < len(base_cells)
                and base_cells[idx].get("cell_type") == "code"
                and (base_cells[idx].get("execution_count") is not None
                     or base_cells[idx].get("outputs"))
                and head_id_now
                and base_cells[idx].get("id") == head_id_now):
            base_counter[src] += 1
            continue
        # Le COMPTE prime sur la topologie (#17044, decision c.5836401913). Une
        # cellule rattachee a une sortie qui porte plus de lectures qu'en base
        # EST une seconde lecture, quoi qu'en dise sa place : posee devant la
        # cellule de code SUIVANTE, la topologie seule la lirait comme une
        # lecture introductive, alors qu'elle commente la sortie du dessus.
        if key is not None and excess.get(key, 0) > 0:
            pending.setdefault(key, []).append(idx)
            base_counter[src] += 1
            continue
        bucket = _bucket_for(prev_role, next_role)
        if (bucket in ("READING_BEFORE_CODE", "EXERCISE_READING_CANDIDATE")
                and next_role == "code_with_output"
                and is_section_intro(cell)):
            # Carve-out #17777 etendu : un en-tete de section devant son code
            # est une introduction, pas une lecture placee avant sa sortie --
            # y compris quand il suit le stub d'exercice qui clot la section
            # precedente (mesure #18410 : `## 2. Primitive 2` et `### 3.3`
            # apres les stubs des exercices 1 et 4 d'ANALYSE-04).
            # Restent signales : la lecture titre, la prose non titree,
            # l'en-tete qui cite une sortie, et tout en-tete devant un STUB
            # d'exercice (garde-fou #17777,
            # test_carveout_ne_couvre_pas_un_titre_de_section).
            base_counter[src] += 1
            continue
        if bucket == "SECOND_READING":
            # Topologie de seconde lecture, mais aucune sortie en deficit :
            # il n'y a rien a signaler (premiere lecture legitime sous un code
            # neuf, encart sans code a sortie au-dessus, revision en place).
            base_counter[src] += 1
            continue
        # Filtre final : EXERCISE_READING_CANDIDATE -> EXERCISE_READING si
        # la cellule ressemble a une lecture (titre d'interpretation OU
        # prose > 80 chars apres la premiere ligne). On REJETTE les
        # en-tetes purement structurels (## Conclusion, ## Exercice N,
        # ## References entre exercices).
        if bucket == "EXERCISE_READING_CANDIDATE":
            bucket = "EXERCISE_READING" if looks_like_reading_after_exercise(cell) else None
        if bucket is None:
            base_counter[src] += 1
            continue
        findings.append(_finding(bucket, head_cells, idx))
        reported.add(idx)
        base_counter[src] += 1

    # Coherence du budget #18606 : une meta-note exemptee ne compte pas comme
    # lecture -- on retire son unite du deficit de SA sortie, sinon le sweep
    # signalerait une AUTRE cellule rattachee a la meme sortie a la place de
    # l'exemptee (deplacement du blame, pas une exemption).
    for exc in exempted:
        exc_key = _output_key_above(head_cells, exc["cell_index"])
        if exc_key is not None and excess.get(exc_key, 0) > 0:
            excess[exc_key] -= 1

    # Le releve est par SORTIE, pas par cellule : plusieurs cellules peuvent se
    # disputer un meme budget, et celle qui a fait monter le compte n'est pas
    # toujours celle que les exemptions de revision ont laissee passer. Trois
    # rangs, dans cet ordre :
    #   1. les ajouts francs -- la source n'existait nulle part en base ;
    #   2. les cellules dont la source n'etait PAS rattachee a cette sortie en
    #      base : c'est le deplacement qui les y a fait entrer, et c'est lui qui
    #      a mis la sortie en deficit. C'est le geste a nommer ;
    #   3. les autres (doublon byte-identique, revision deplacee), dans l'ordre
    #      du document.
    # Le cliquet ne rend jamais rouge sans constat nomme.
    for key, remaining in excess.items():
        if remaining <= 0:
            continue
        held = _attached_sources(base_nb, key)
        pend = pending.get(key, [])
        attached = [
            i for i, c in enumerate(head_cells)
            if i not in reported and i not in pend and i not in exempted_idx
            and _output_key_above(head_cells, i) == key
        ]
        # Carve-out #18602 : si une lecture de tete est attribuee a cette sortie
        # alors que la cellule **courante** (idx) en tete est un markdown dont
        # la cellule de base au meme idx etait un **code execute** ET que ces
        # deux cellules portent le **meme id** (conversion code->md en place
        # -- pseudo-code squelettique transforme en fence), c'est un
        # rattachement factice : la cellule n'est PAS une lecture ajoutee,
        # c'est la trace de la conversion. Le ratchet l'a deja eliminee dans
        # la boucle principale via le carve-out d'id, mais le second pass la
        # retrouve par ``_output_key_above``. On l'elimine ici avec la meme
        # garde stricte (id commun).
        # Meme logique pour les cellules dont l'id existait en base : le main
        # loop les a traitees comme reecritures (``is_rewrite=True``), pas
        # comme additions -- le second pass ne doit pas les ressortir.
        if base_nb is not None:
            base_cells = base_nb.get("cells", [])
            base_ids = {b.get("id") for b in base_cells if b.get("id")}
            attached = [
                i for i in attached
                if not (i < len(base_cells)
                        and head_cells[i].get("id")
                        and base_cells[i].get("id") == head_cells[i].get("id")
                        and base_cells[i].get("cell_type") == "code"
                        and (base_cells[i].get("execution_count") is not None
                             or base_cells[i].get("outputs")))
                and not (head_cells[i].get("id") in base_ids)
            ]
        moved = [i for i in attached if cell_source(head_cells[i]) not in held]
        rest = [i for i in attached if cell_source(head_cells[i]) in held]
        for idx in (pend + moved + rest)[:remaining]:
            findings.append(_finding("SECOND_READING", head_cells, idx))
            reported.add(idx)

    findings.sort(key=lambda f: f["cells"][0])
    if exempted_out is not None:
        exempted_out.extend(exempted)
    return findings


def _bucket_for(prev_role: str, next_role: str) -> str | None:
    """Map (prev, next) vers un bucket preliminaire, ou None si rien a signaler.

    Pour ``SECOND_READING`` apres code, l'organe applique un discriminant
    base (voir ``detect_added_readings``) pour distinguer premiere lecture
    legitime d'un doublonnage. Cette fonction ne tranche que la topologie
    immediate. Le filtre final (is_reading_cell) affine : on ne signale
    ``EXERCISE_READING`` que si la cellule est reellement une LECTURE
    (en-tete d'interpretation), pas un simple en-tete structurel (Conclusion,
    Exercice N, References).
    """
    if prev_role == "exercise":
        return "EXERCISE_READING_CANDIDATE"
    if next_role in ("code_with_output", "exercise"):
        # Une lecture ajoutee sous un code execute est rattachee par
        # ``_output_key_above`` a la sortie du dessus : elle releve du compte
        # par sortie (SECOND_READING si le compte monte, rien sinon) -- la
        # dire en meme temps « avant son resultat » serait l'incoherence
        # mesuree sur #17044 (c.5877090210). READING_BEFORE_CODE ne survit
        # que sans code execute directement au-dessus (prev_role md ou
        # BOUNDARY) : la lecture y precede alors le resultat qu'elle est
        # censee commenter, et la place canonique est APRES, pas avant.
        if prev_role == "code_with_output":
            return "SECOND_READING"
        return "READING_BEFORE_CODE"
    if prev_role in ("md", "code_with_output"):
        return "SECOND_READING"
    return None


def iter_notebooks(root: Path) -> list[Path]:
    skip_parts = {".lake", "_output", ".ipynb_checkpoints", "node_modules", "_peters"}
    return sorted(
        p for p in root.rglob("*.ipynb")
        if not (skip_parts & set(p.parts))
    )


def _read_nb(path: Path) -> dict:
    """Lecture tolerante : un carnet corrompu leve JSONDecodeError, handled
    par l'appelant (cf #17044)."""
    return json.loads(path.read_text(encoding="utf-8"))


# --- #17044 : mode CLIQUET -- delta base vs PR -------------------------------

SKIP_PARTS = {".lake", "_output", ".ipynb_checkpoints", "node_modules", "_peters"}


def _git(args: list[str], cwd: str | Path | None = None) -> str | None:
    """Sortie stdout d'une commande git, ou None si elle echoue."""
    try:
        out = subprocess.run(
            ["git", *args], cwd=cwd, capture_output=True,
            encoding="utf-8", errors="replace", check=False,
        )
    except OSError:
        return None
    return out.stdout if out.returncode == 0 else None


def resolve_base(base: str, head: str = "HEAD",
                 cwd: str | Path | None = None) -> str | None:
    """merge-base(base, head), ou None si la base est irresoluble.

    Le point de comparaison est ``head``, pas le HEAD du depot : la lane passe
    toujours ``HEAD``, mais rejouer une PR non encore mergee (controle
    positif) exige de comparer a SA tete, pas a la branche courante.
    """
    out = _git(["merge-base", base, head], cwd=cwd)
    if out and out.strip():
        return out.strip()
    # merge-base echoue aussi quand l'historique est superficiel ; on accepte
    # alors la ref elle-meme, mais seulement si elle existe vraiment.
    verify = _git(["rev-parse", "--verify", f"{base}^{{commit}}"], cwd=cwd)
    return verify.strip() if verify and verify.strip() else None


def changed_notebook_pairs(base: str, head: str = "HEAD",
                           cwd: str | Path | None = None) -> list[tuple[str | None, str]]:
    """(chemin en base, chemin en tete) pour chaque carnet touche.

    ``--name-status -M`` : un rename sort en ``R<score>  ancien  nouveau``, et
    c'est l'ANCIEN chemin qui porte le contenu de base. Le lire au nouveau
    chemin rendrait ``None``, et le carnet renomme serait vu comme ajoute --
    tous ses findings deviendraient des augmentations (#17044).
    """
    out = _git(["diff", "--name-status", "-M", base, head, "--", "*.ipynb"], cwd=cwd)
    if out is None:
        return []
    pairs: list[tuple[str | None, str]] = []
    for line in out.splitlines():
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        status = parts[0].strip()
        if status.startswith("D"):
            continue  # carnet supprime : rien a comparer
        if status.startswith("R") or status.startswith("C"):
            if len(parts) < 3:
                continue
            base_path, head_path = parts[1], parts[2]
        else:
            base_path, head_path = parts[1], parts[1]
        head_posix = head_path.strip().replace("\\", "/")
        base_posix = base_path.strip().replace("\\", "/")
        if SKIP_PARTS & set(Path(head_posix).parts):
            continue
        pairs.append((base_posix, head_posix))
    return sorted(pairs, key=lambda p: p[1])


def read_notebook_at(ref: str, path: str,
                     cwd: str | Path | None = None) -> dict | None:
    """Carnet JSON a une ref git (None = absent ou illisible)."""
    raw = _git(["show", f"{ref}:{path}"], cwd=cwd)
    if raw is None:
        return None
    try:
        return json.loads(raw)
    except ValueError:
        return None


def ratchet_rows(base_ref: str, head: str = "HEAD",
                 cwd: str | Path | None = None) -> list[dict] | None:
    """Lignes du cliquet : une par carnet touche. None = base irresoluble."""
    base = resolve_base(base_ref, head, cwd=cwd)
    if base is None:
        return None
    rows: list[dict] = []
    for base_path, head_path in changed_notebook_pairs(base, head, cwd=cwd):
        if "/_archive/" in f"/{head_path}":
            # Convention `_archive/` (docs/reference/_archive-convention.md) :
            # chaque carnet archive porte une banniere tombstone en tete de
            # fichier -- markdown avant code par construction. La regle
            # pedagogique ne s'applique plus a un carnet sorti du parcours.
            continue
        head_nb = read_notebook_at(head, head_path, cwd=cwd)
        if head_nb is None:
            continue  # illisible en tete : le recensement ne peut rien dire
        base_nb = read_notebook_at(base, base_path, cwd=cwd) if base_path else None
        base_total = len(detect(base_nb)) if base_nb is not None else 0
        head_total = len(detect(head_nb))
        exempted: list[dict] = []
        added = detect_added_readings(head_nb, base_nb, exempted_out=exempted)
        rows.append({
            "notebook": head_path,
            "base_total": base_total,
            "head_total": head_total,
            "delta": head_total - base_total,
            "added": added,
            # Garde 3 de la decision #18606 : le carve-out reste VISIBLE --
            # chaque cellule exemptionnee par tag est listee (notebook, id de
            # cellule, tag) ; elle sort du compte bloquant, pas du regard.
            "exempted": exempted,
            # Le verdict EST le constat (#17044, decision c.5836401913) : le
            # cliquet compte les lectures par sortie, il ne diffe plus les
            # sources. Les deux totaux restent rendus, mais pour l'information
            # -- une hausse de paires qui ne vient d'aucune sortie (encarts,
            # transitions) n'est pas une violation. Corollaire : jamais de rouge
            # sans constat nomme, ce que la consommation du budget garantit.
            "regressed": bool(added),
        })
    return rows


def _nb(cells: list[tuple[str, str, str | None]]) -> dict:
    """Carnet minimal pour les controles : (cell_type, source, id).

    Les cellules de code portent une sortie et un execution_count : c'est la
    condition d'une lecture (« rien a lire » sinon, cf ``_output_key_above``),
    donc l'omettre rendrait les controles positifs vacues.
    """
    out = []
    for t, s, i in cells:
        c: dict = {"cell_type": t, "source": s}
        if i:
            c["id"] = i
        if t == "code":
            c["execution_count"] = 1
            c["outputs"] = [{"output_type": "stream", "text": "1\n"}]
        out.append(c)
    return {"cells": out}


def self_test() -> int:
    """Controles positifs et negatifs du cliquet, sans git ni reseau."""
    code = ("code", "print(1)", "c0")
    lecture = ("markdown", "### Lecture\nLe total vaut 1.", "m1")
    lecture_chiffree = ("markdown", "### Lecture chiffree\nLe total vaut 1, mesure.", "m2")
    base = _nb([code, lecture])

    checks: list[tuple[str, bool, str]] = []

    # Positif 1 -- une lecture NOMMEE empilee derriere une lecture existante.
    head = _nb([code, lecture, lecture_chiffree])
    added = detect_added_readings(head, base)
    checks.append((
        "positif 1 lecture nommee empilee",
        any(f["type"] == "SECOND_READING" for f in added)
        and len(detect(head)) > len(detect(base)),
        f"added={[f['type'] for f in added]} "
        f"compte {len(detect(base))} -> {len(detect(head))}",
    ))

    # Positif 2 -- lecture ajoutee SANS en-tete apres un code qui en portait
    # deja une : le compte consecutive ne bouge pas, le mode diff mord.
    base2 = _nb([code, lecture])
    head2 = _nb([
        code,
        lecture,
        ("markdown", "Le total vaut 1, et c'est bien le total attendu ici.", "m3"),
    ])
    added2 = detect_added_readings(head2, base2)
    checks.append((
        "positif 2 lecture sans en-tete (invisible au consecutive)",
        bool(added2) and len(detect(head2)) == len(detect(base2)),
        f"added={[f['type'] for f in added2]} "
        f"compte {len(detect(base2))} -> {len(detect(head2))}",
    ))

    # Negatif 1 -- deux lectures FUSIONNEES en une (le remede prescrit).
    merged = ("markdown", "### Lecture\nLe total vaut 1, mesure et verifie.", "m1")
    head3 = _nb([code, merged])
    base3 = _nb([code, lecture, lecture_chiffree])
    added3 = detect_added_readings(head3, base3)
    checks.append((
        "negatif 1 lectures fusionnees",
        not added3 and len(detect(head3)) <= len(detect(base3)),
        f"added={[f['type'] for f in added3]} "
        f"compte {len(detect(base3))} -> {len(detect(head3))}",
    ))

    # Negatif 2 -- modification de code, aucune lecture ajoutee.
    head4 = _nb([("code", "print(2)", "c0"), lecture])
    added4 = detect_added_readings(head4, base)
    checks.append((
        "negatif 2 code modifie sans lecture ajoutee",
        not added4 and len(detect(head4)) == len(detect(base)),
        f"added={[f['type'] for f in added4]} "
        f"compte {len(detect(base))} -> {len(detect(head4))}",
    ))

    # Negatif 3 -- encart de prose sans code a sortie au-dessus (preamble,
    # bandeau de statut) : il n'y a rien a lire, ce n'est pas une seconde
    # lecture (mesure : #17484, bandeau « statut epistemique »).
    titre = ("markdown", "# Titre du carnet\n\nPublic : Decouverte.", "m0")
    head5 = _nb([titre, ("markdown", "> **Statut epistemique** -- sans verdict a ce jour.", "m1")])
    added5 = detect_added_readings(head5, _nb([titre]))
    checks.append((
        "negatif 3 encart sans code au-dessus",
        not added5,
        f"added={[f['type'] for f in added5]}",
    ))

    # Positif 3 -- critere 3 de la decision #17044 : une fusion reste VERTE,
    # mais une lecture ajoutee sur une AUTRE sortie reste ROUGE. Le cliquet
    # compte par sortie : il ne blanchit pas la PR entiere des qu'une de ses
    # sorties a ete fusionnee, et il ne rougit pas la fusion elle-meme.
    # `suite` est inchange entre les deux cotes : sans elle, la lecture
    # fusionnee deviendrait adjacente a la cellule de code suivante et serait
    # signalee READING_BEFORE_CODE -- un autre constat, qui masquerait celui
    # qu'on veut eprouver.
    a1 = ("markdown", "### Lecture\nA1.", "a1")
    a2 = ("markdown", "### Lecture chiffree\nA2.", "a2")
    fused = ("markdown", "### Lecture\nA1 et A2 fusionnes.", "a1")
    suite = ("markdown", "## 4. Suite du parcours", "h1")
    b1 = ("markdown", "### Lecture\nB1.", "b1")
    b2 = ("markdown", "### Lecture chiffree\nB2 ajoutee.", "b2")
    code2 = ("code", "print(2)", "c1")
    base6 = _nb([code, a1, a2, suite, code2, b1])
    head6 = _nb([code, fused, suite, code2, b1, b2])
    added6 = detect_added_readings(head6, base6)
    checks.append((
        "positif 3 fusion verte + lecture ajoutee sur une autre sortie rouge",
        [f["type"] for f in added6] == ["SECOND_READING"]
        and added6[0]["cells"] == [5],
        f"added={[(f['type'], f['cells']) for f in added6]} "
        f"compte par sortie {dict(readings_by_output(base6))} -> "
        f"{dict(readings_by_output(head6))}",
    ))

    # Negatif 4 -- carve-out #18602 : conversion code->md en place NE signale
    # PAS la lecture legitime qui suit. Topologie mesuree sur Lean-10-LeanDojo
    # c.60-c.65 (PR #18440) : un code execute (sortie) devient une fence
    # markdown a meme id / meme position ; la lecture md qui suit reste
    # legitime et n'est pas ajoutee. La garde discrimine par id commun
    # positionnel (cf. decision c.935-L1 ★★).
    code_md_conv = (
        "code",
        "print(pattern_llm_pseudo)",
        "3bd10c11",
    )
    fence = (
        "markdown",
        "```python\nprint(pattern_llm_pseudo)\n```",
        "3bd10c11",
    )
    base7 = _nb([
        code_md_conv,
        lecture,
    ])
    head7 = _nb([
        fence,
        lecture,
    ])
    added7 = detect_added_readings(head7, base7)
    checks.append((
        "negatif 4 carve-out #18602 code->md ne signale pas la lecture suivante",
        not added7,
        f"added={[f['type'] for f in added7]}",
    ))

    ok = True
    for label, passed, detail in checks:
        print(f"  {'PASS' if passed else 'ECHEC'}  {label} -- {detail}")
        ok = ok and passed
    print(f"self-test cliquet : {'PASS' if ok else 'ECHEC'} "
          f"({sum(1 for _, p, _ in checks if p)}/{len(checks)})")
    return 0 if ok else 1


def scan_root(root: Path, as_json: bool, fail_on_findings: bool = False,
              base_root: Path | None = None) -> int:
    """Mode dossier. Si ``base_root`` est fourni, applique le mode diff : pour
    chaque carnet du head, cherche son pendant dans base (par chemin relatif).
    Un carnet present dans head mais absent dans base est scanne en mode
    standalone (toutes ses lectures sont des ajouts). Un carnet present dans
    base mais absent dans head est ignore : on ne signale pas des retraits.
    """
    total = 0
    per_kind: Counter[str] = Counter()
    unreadable: list[str] = []
    rows = []

    targets = list(iter_notebooks(root))
    base_by_rel: dict[str, Path] = {}
    if base_root is not None:
        for p in iter_notebooks(base_root):
            try:
                rel = p.relative_to(base_root)
            except ValueError:
                continue
            base_by_rel[str(rel).replace("\\", "/")] = p

    for head_path in targets:
        try:
            rel = head_path.relative_to(root)
        except ValueError:
            rel = Path(head_path.name)
        rel_str = str(rel).replace("\\", "/")
        try:
            head_nb = _read_nb(head_path)
        except (OSError, json.JSONDecodeError) as e:
            # #17044 : un carnet illisible ne doit PAS annuler le recensement.
            print(f"ERREUR lecture {head_path}: {e}", file=sys.stderr)
            unreadable.append(str(head_path.relative_to(root)))
            continue

        base_nb = None
        if base_root is not None:
            base_path = base_by_rel.get(rel_str)
            if base_path is not None:
                try:
                    base_nb = _read_nb(base_path)
                except (OSError, json.JSONDecodeError) as e:
                    print(f"ERREUR lecture base {base_path}: {e}", file=sys.stderr)
                    # base illisible : degrade en mode standalone (pas de diff)

        if base_root is not None:
            findings = detect_added_readings(head_nb, base_nb)
        else:
            findings = detect(head_nb)

        if not findings:
            continue
        total += len(findings)
        for f in findings:
            per_kind[f["type"]] += 1
            rows.append({"file": rel_str, **f})

    if unreadable:
        print(
            f"\nATTENTION : {len(unreadable)} carnet(s) illisible(s), NON recenses "
            f"-- le total ci-dessous est partiel :",
            file=sys.stderr,
        )
        for u in unreadable:
            print(f"  - {u}", file=sys.stderr)
    if as_json:
        print(json.dumps(rows, ensure_ascii=False, indent=1))
    else:
        for r in rows:
            extra = ""
            if "prev_role" in r:
                extra = (
                    f" prev={r['prev_role']:8s} next={r['next_role']:8s}"
                    f" src[:120]={r.get('src_first_120','')[:90]}"
                )
            print(
                f"{r['type']:22s} {r['file']}  cellules {r['cells']}{extra}"
            )
        suffix = f" -- {len(unreadable)} illisible(s)" if unreadable else ""
        print(f"\nTotal : {total} ({dict(per_kind)}){suffix}")
    return 2 if (fail_on_findings and total) else 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("path", nargs="?", default=str(REPO_ROOT / "MyIA.AI.Notebooks"),
                    help="notebook ou dossier a scanner (head, en mode diff)")
    ap.add_argument("--json", action="store_true", dest="as_json")
    ap.add_argument("--fail-on-findings", action="store_true")
    ap.add_argument(
        "--base",
        default=None,
        help=(
            "Chemin du notebook ou dossier de BASE pour le mode diff "
            "(#17464). Avec --base, l'organe signale les cellules markdown "
            "INSEREES dans head qui violent la regle 'une sortie = une "
            "lecture' ; sans --base, comportement historique (recensement "
            "consecutive d'en-tetes)."
        ),
    )
    ap.add_argument(
        "--base-ref",
        default=None,
        help=(
            "Ref git de BASE pour le mode CLIQUET (#17044) : l'organe resout "
            "le merge-base, lit chaque carnet modifie a sa version de base, et "
            "rougit seulement si la tete AUGMENTE ce qu'il voit (lecture "
            "ajoutee, ou compte de paires superieur). Les findings deja sur la "
            "base sont grandfathered."
        ),
    )
    ap.add_argument("--head", default="HEAD",
                    help="Ref git examinee en mode cliquet (defaut: HEAD)")
    ap.add_argument(
        "--self-test",
        action="store_true",
        help="Controles positif et negatif du cliquet, sans git ni reseau",
    )
    args = ap.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.base_ref:
        rows = ratchet_rows(args.base_ref, args.head)
        if rows is None:
            print(f"base irresoluble : {args.base_ref}", file=sys.stderr)
            return 1
        bad = [r for r in rows if r["regressed"]]
        if args.as_json:
            print(json.dumps({
                "base_ref": args.base_ref, "head": args.head,
                "changed": len(rows), "regressed": len(bad), "rows": rows,
            }, ensure_ascii=False, indent=1))
        else:
            print(f"base {args.base_ref} | {len(rows)} carnet(s) modifie(s) | "
                  f"{len(bad)} en regression")
            for r in rows:
                tag = "REGRESSED" if r["regressed"] else "OK"
                delta = f"+{r['delta']}" if r["delta"] >= 0 else str(r["delta"])
                print(f"  {tag:9s} {r['notebook']}  "
                      f"paires {r['base_total']} -> {r['head_total']} ({delta})")
                for f in r["added"]:
                    print(f"      {f['type']:22s} cellules {f['cells']} "
                          f"src[:120]={f.get('src_first_120', '')[:80]}")
                for e in r.get("exempted", []):
                    # Garde 3 (#18606) : l'exemption est rendue dans le resume.
                    print(f"      {'EXEMPT-' + e['tag']:22s} cellule "
                          f"{e['cell_index']} id={e.get('cell_id')} "
                          f"src[:120]={e.get('src_first_120', '')[:60]}")
            if bad:
                print("\nCliquet : la PR augmente les lectures scindees sur au "
                      "moins un carnet qu'elle touche. Fusionner la lecture "
                      "ajoutee dans la lecture existante (le mandat user : "
                      "« si on rajoute une lecture, on modifie le paragraphe "
                      "de lecture existant, on n'en rajoute pas un deuxieme »).")
        return 2 if (args.fail_on_findings and bad) else 0

    target = Path(args.path)
    if not target.exists():
        print(f"introuvable : {target}", file=sys.stderr)
        return 1
    base_path = Path(args.base) if args.base else None
    if base_path is not None and not base_path.exists():
        print(f"introuvable : {base_path}", file=sys.stderr)
        return 1

    if target.is_file():
        try:
            head_nb = _read_nb(target)
        except (OSError, json.JSONDecodeError) as e:
            print(f"ERREUR lecture {target}: {e}", file=sys.stderr)
            return 1
        if base_path is not None:
            if base_path.is_file():
                try:
                    base_nb = _read_nb(base_path)
                except (OSError, json.JSONDecodeError) as e:
                    print(f"ERREUR lecture {base_path}: {e}", file=sys.stderr)
                    return 1
            else:
                # base is a folder but target is a file -- mismatch
                print(
                    f"mode diff fichier-a-dossier non supporte : --base={base_path}",
                    file=sys.stderr,
                )
                return 1
            findings = detect_added_readings(head_nb, base_nb)
        else:
            findings = detect(head_nb)
        if args.as_json:
            print(json.dumps(findings, ensure_ascii=False, indent=1))
        elif findings:
            for f in findings:
                if "prev_role" in f:
                    print(
                        f"{f['type']:22s} cellules {f['cells']} "
                        f"prev={f['prev_role']:8s} next={f['next_role']:8s} "
                        f"src[:120]={f.get('src_first_120','')[:90]}"
                    )
                else:
                    print(
                        f"{f['type']} cellules {f['cells']} J={f['jaccard']} "
                        f"C={f['rare_containment']} «{f['titles'][0]}» + «{f['titles'][1]}»"
                    )
        else:
            print("clean")
        return 2 if (args.fail_on_findings and findings) else 0
    rc = scan_root(target, args.as_json, args.fail_on_findings, base_path)
    return rc


if __name__ == "__main__":
    sys.exit(main())
