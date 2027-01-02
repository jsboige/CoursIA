#!/usr/bin/env python3
"""Tirage aleatoire pondere d'une poignee de grains dans le pool d'issues ouvertes.

Pourquoi cet organe existe
--------------------------
`gh issue list` plafonne a 30 resultats par defaut, tries par recence. Avec un
pool de 140 issues dont 89 creees dans les 7 derniers jours, un worker qui
scanne le pool ne voit **rien de plus vieux que ~6 jours** -- il repioche
mecaniquement dans ce que le coordinateur vient de creer, ce qui referme la
boucle de monoculture que `.claude/rules/variation-protocol.md` cherche a
ouvrir. Le picker defait la troncature courante par construction (`--limit
2000`, une seule requete, plafond surveille) et rend la selection *aleatoire ponderee* au lieu de
*recente-d'abord*.

Il **ne decide pas** du grain. Il rend une poignee qui se consomme comme une
file sequentielle : claim, PR atomique, puis candidat suivant sans attendre la
review ou le merge du precedent. Il decide en revanche de ce qui est
**admissible** -- voir ci-dessous.

Classer ne suffisait pas : le garde d'admission (mandat user 2026-08-28)
------------------------------------------------------------------------
Mesure du 2026-08-29. Le tirage place deja **62 % de sa masse au-dela de 7
jours** et sous-pondere les issues du jour a **0.39x** : son classement n'est
pas le defaut. Pourtant, sur les 112 issues travaillees en 48 h, **70 avaient
moins de 24 h** (63 %), la ou le tirage n'en voulait que 3.9 %. L'ecart de
**16x** ne s'explique pas par le bruit : le travail n'arrivait pas par le
tirage. Il arrivait par le **steering** du coordinateur et par l'auto-pick --
deux chemins qu'aucune ponderation ne touche. Un poids se fait battre par la
population et par le steer ; seul un **refus** s'applique quel que soit le
chemin de selection.

D'ou deux causes d'inadmissibilite, verifiables par `--admissible <issue>` et
appliquees aussi au tirage :

- **dwell** -- une issue de moins de `--dwell-hours` (24 h) n'est pas encore
  consommable. C'est la reponse directe a "les issues auraient du attendre au
  lieu d'etre immediatement prises en charge" : un audit qui ouvre quinze
  issues le matin ne doit pas mobiliser la flotte l'apres-midi. Les etiquettes
  d'urgence (`urgent`, `security`, `regression`, `hotfix`...) court-circuitent
  le delai -- le garde vise l'emballement, pas les correctifs.
- **zone sans remede** -- un grain d'EXPANSION dans une zone qui a recu >= 3
  notebooks neufs sur la fenetre **et dont le vivier ouvert ne contient aucun
  grain de consolidation** est refuse. C'est "il ne faut pas se taper le
  produit cartesien MGS x PythonNet x Mealpy" rendu mecanique.

Le second veto porte sur `con == 0`, **pas** sur la parite stricte
`con >= exp`, bien que le mandat dise "autant ... que" : la parite se mesure
sur le vivier OUVERT, et *consommer* un grain de consolidation le ferme -- donc
le retire du vivier et degrade le ratio. Un veto sur la parite punirait la zone
precisement quand elle vient de faire ce qu'on lui demandait. La parite reste
**mesuree et affichee** (verdict `DESEQUILIBRE` / `SANS REMEDE`) parce qu'elle
vise la **redaction des EPICs** : c'est au coordinateur d'y repondre en ouvrant
des grains de consolidation, pas au worker d'y buter.

Regime : voie normale, pas filet de secours (mandat user 2026-08-20)
--------------------------------------------------------------------
Ce tirage est le **premier geste de chaque cycle**, pas le recours d'une lane
en panne de grain. Un steering nomme par le coordinateur reste possible -- il
devient l'**exception**, et doit lui-meme etre equilibre entre familles et
genres. La raison est mecanique : tant que la selection par defaut restait
"ce que je vois", elle restait "ce qui est recent", et les sujets conduits a
leur terme etaient toujours ceux du moment.

Trois urnes, parce que le pool n'est pas homogene
-------------------------------------------------
- **grains**    : issues unitaires, directement executables.
- **umbrella**  : EPIC / conteneurs. Le tirage rend l'EPIC ; l'agent pioche ou
                  cree un sous-grain dedans. C'est la que vit le DEEP/CONTENU
                  ancien -- une urne unique ne le montrerait jamais.
- **delivered** : issues portant `candidate-delivered` (livrees par une PR
                  mergee mais jamais fermees). Urne RESERVEE au coordinateur
                  et a l'adjoint (#15069, mandat user 2026-09-07) : elle
                  prescrit une fermeture, et fermer remonte au coordinateur.
                  C'est ce qui fait *refluer* le compte sans batch-close
                  aveugle -- pour les lanes habilitees uniquement. Une lane
                  worker qui rencontre une candidate-delivered poste [INFO]
                  avec sa preuve et rend la main, sans fermer.
                  Le marqueur est **relevable** : un commentaire posterieur
                  dont une ligne commence par `[NOT-DELIVERED]` (ou
                  `[INFO] candidate-delivered-revoked`) retracte les
                  marqueurs anterieurs, et une livraison jugee partielle
                  remet l'issue sur le tapis des lanes worker -- sans quoi
                  le marqueur etait permanent et l'issue ecartee a vie.
                  Les deux sondes de commentaire (voie ponderee et tapis)
                  partagent cet etat ordonne ; le LABEL `candidate-delivered`
                  ne se retracte pas, lui : il est retire par le sweep, pas
                  revoque par un commentaire.
                  Depuis #20351, une ligne `[RELEASED] ... acceptance deja
                  couverte` compte elle aussi comme livraison : sans elle, un
                  item clot par cette forme gardait une derniere visite
                  ancienne et remontait en tete du tapis indefiniment. Un
                  `[RELEASED]` sans motif de couverture reste l'autre cas --
                  une lane qui rend la main sur une barriere reelle -- et
                  l'item reste servi.

Rendre la main ne clot pas l'item
----------------------------------
Les en-tetes de cloture du tapis ne se valent pas. `[DELIVERED]` et
`[FROZEN]` disent que l'item est clos ou gele : il ne doit plus etre servi.
`[RELEASED]` dit qu'une lane a RENDU LA MAIN -- le plus souvent sur une
BARRIERE reelle (GPU-only, vision-only), et l'item redevient alors
servable par la flotte : « un candidat ne se saute que pour une barriere
reelle [...] et l'issue sautee reste en tete pour le tirage suivant ». Le
filer hors du tapis sur un `[RELEASED]` nu revenait a perdre le grain au
lieu de le servir (31 items du pool ouvert mesures le 2026-10-21, issue
#21721). Un `[RELEASED]` qui dit que l'acceptance est deja couverte est
lui une livraison : c'est la sonde PLEINE, qui lit tous les commentaires,
qui tranche ce cas (#21720) -- le filtre bon marche ne l'invente pas.

Reprendre ses PRs AVANT de piocher (mandats user 2026-08-22 et 2026-08-24)
--------------------------------------------------------------------------
Le picker **assigne la file de reparation** (sortie 0, backlog complet) tant
que la lane porte une PR a reprendre, ouverte depuis plus de 24 h. La reparation
n'appartient qu'a sa lane : le coordinateur ne peut ni rebaser, ni corriger,
ni repondre a sa place -- une lane qui pioche du neuf en laissant sa PR
derriere elle fabrique un residu que personne d'autre ne peut resorber.

Ce chemin a longtemps rendu **"REFUS DE TIRAGE" + sortie 2, aucun candidat**.
Le fond etait juste -- la liste, les causes, les gestes -- mais la forme
disait *l'outil n'a rien pour toi*, et une lane pouvait s'arreter en croyant
la sortie sanctionnee. Une lane a forte cadence accumule les PRs plus vite,
declenche `count`/`nits` plus tot, et recevait donc ce refus a **chaque**
cycle : le boost causait le drain (incident lanes 2, 2026-08-30). Le travail
rendu ici EST la premiere file de la session ; une fois drainee, la lane
reprend sa file productive. Aucune sortie de cet outil n'autorise une lane a
ne rien produire tant que du rouge lui appartient ou que
`gh issue list` renvoie > 0.

Quatre causes, dont la derniere est arrivee en dernier et couvre le plus :

1. **check requis en echec** -- lu sur le champ GraphQL `isRequired`, ce que la
   protection de branche exige vraiment, et non "au moins un check rouge", qui
   rougissait 52 PRs sur 55 le 2026-08-22 en comptant les advisories ;
   variante #15769 : un requis **non conclu** (CANCELLED/STALE/SKIPPED/NEUTRAL)
   rend la cause distincte « check requis non conclu » -- le geste est la
   reprise coordinateur, jamais une reparation de lane ;
2. **conflit avec main** ;
3. **CHANGES_REQUESTED non leve** -- mais seulement si l'organe B.0 n'a pas
   deja evalue la PR et ne l'a pas declaree claire. GitHub conserve la
   derniere review PAR AUTEUR : un CR dont la reserve a ete levee par une
   review TIERCE ulterieure reste affiche a jamais, et le compter ferait
   reparer une PR que le merge-gate accepte (#18829) ;
4. **point de review non leve** (mandat 2026-08-24 : "ne plus produire tant
   qu'il leur reste des points a traiter dans leurs vieilles PRs, ca doit leur
   etre propose en premier lieu"). Les trois premieres causes sont
   structurellement aveugles aux trois surfaces ou vit la substance des reviews
   sur ce depot : nits du user en issue comments (aucune entree dans
   `reviews[]`), reserves d'Hermes en prefixe de body sous `state: COMMENTED`,
   threads inline dans `reviewThreads`. Une PR peut etre verte, sans conflit,
   sans CHANGES_REQUESTED -- et rester non mergeable. Cette cause est donc
   **placee en tete** de la liste : c'est la seule qu'un `update-branch` ne
   reparera jamais.

La 4e cause n'est pas redetectee ici : elle **delegue** a
`check_unaddressed_nits.analyse`, l'organe du merge-gate B.0. Un jeu de motifs
ecrit une seconde fois sous-compterait en silence, et surtout : si les deux
gardes divergeaient, une lane pourrait etre autorisee a produire du neuf sur
une PR que le merge-gate refusera. Voir `red_backlog` et
`unaddressed_review_points`.

Plafond de WIP par lane (Q41, mandat user 2026-09-22)
-----------------------------------------------------
Le garde rouge ne compte que les PRs BLOQUEES : une PR VERTE en attente de
dossier ou de merge ne l'arme pas (volontaire, #12108 -- pieger la lane sur
l'attente du coordinateur serait pire). Mais le temps de passage est
WIP / debit (loi de Little) : c'est l'encours lui-meme qu'il faut plafonner.
Mesure du jour : 323 PRs ouvertes, dont 91 pour la seule lane
myia-po-2026:CoursIA. Au-dela de `WIP_CAP_DEFAULT` PRs ouvertes attribuees
par tag de lane (brouillons compris -- convertir en draft n'echappe pas au
plafond), la lane ne recoit pas de grain neuf : elle recoit sa file, la plus
ancienne d'abord, memes convention de sortie et code de retour que le garde
rouge. Les deux gardes se composent : quand les deux declenchent, les deux
motifs sont rendus, aucun ne masque l'autre. `--wip-cap N` ajuste le plafond
(0 le desactive) ; `--ignore-wip` exige `--wip-reason` ecrite -- une
justification PROPRE au plafond : reutiliser `--admit-reason` leverait du
meme geste le garde d'admission (claims, DWELL), qu'on n'a pas demande.

Depuis la decision user du 2026-10-12, le plafond est DESACTIVE par defaut
(`WIP_CAP_DEFAULT = 0`) : aucun mecanisme ne doit freiner la productivite des
agents, c'est au debit de merge de suivre. `--wip-cap N` le reactive en opt-in.

Ardoise de lane : la mesure qui rend un faux "rien livre" impossible (L721)
--------------------------------------------------------------------------
Mesure du 2026-09-12 : une lane a envoye une escalation URGENT claimant
"x22 cycles, rien livre par ma lane, pool tari structurellement" alors
qu'elle avait cree 8 PRs DEEP de genre CONTENU dans les 48 h precedentes,
la plus recente 10 h avant l'alerte (337 issues ouvertes a cet instant).
La lecon L721 (proactive-coordination.md) dit deja d'interroger le TAG de
lane, jamais `--author` ; ce qui manquait n'etait pas une regle de plus
mais la mesure rendue au moment ou la decision se prend. Le picker affiche
donc l'ardoise de la lane appelante (PRs mergees 24 h / 7 j, par tier et
par classe CONTENU/META) sur les deux chemins, reparation comme tirage.
Elle est INFORMATIONNELLE : aucun gate, aucun changement du tirage.

Usage
-----
    python scripts/pick_idle_grain.py --lane myia-po-2026:CoursIA
    python scripts/pick_idle_grain.py --lane myia-po-2023:CoursIA-2 --prev-genre guard,docs
    python scripts/pick_idle_grain.py --lane <l> --reroll 1        # nouveau tirage
    python scripts/pick_idle_grain.py --lane <l> --no-check-claims # sans verif claims
    python scripts/pick_idle_grain.py --lane <l> --json            # sortie machine
    python scripts/pick_idle_grain.py --lane <l> --ignore-red      # rouge non reparable
                                                                   # par cette lane, ECRIT sur la PR
    python scripts/pick_idle_grain.py --lane <l> --ignore-wip --wip-reason '<motif>'
                                                                   # plafond de WIP passe outre,
                                                                   # justification ECRITE exigee (Q41)

Le tirage est **deterministe par (lane, heure UTC, reroll)** : deux lanes
tirent des candidats differents a la meme minute, et une meme lane qui relance
dans l'heure retrouve sa file (idempotent, pas de thrash). `--reroll N` sert a
renouveler la poignee apres l'avoir consommee, jamais a justifier un arret.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import copy
import datetime as dt
import hashlib
import json
import math
import os
import pathlib
import random
import re
import subprocess
import sys
import threading
import time
import tempfile
import unicodedata
from typing import Any, Callable

try:
    import gh_identity
except ImportError:  # charge via importlib dans les tests (hors scripts/)
    # #13737 tranche 2 : gh_identity est reloge dans scripts/ci/.
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import gh_identity

# #24461 -- grammaire de l'etat de livraison, source UNIQUE partagee avec le
# poseur de label (`scripts/candidate_delivered.py`). Module SANS dependance :
# il n'importe que `released_covers` (present dans le checkout reduit du cron)
# et, pour le dossier de cloture, `check_closure_dossier` (absent de ce
# checkout, et c'est pourquoi le labeler lit les marqueurs avec
# `dossier=False` -- le balayage local et le balayage CI doivent se
# comporter pareil). L'import est ici, AVANT les alias de grammaire qui le
# referencent.
try:
    import delivery_grammar
except ImportError:  # charge via importlib dans les tests (hors scripts/)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    # #13737 tranche 4 : `delivery_grammar` est reloge dans scripts/coordination/.
    sys.path.insert(0, os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "coordination"))
    import delivery_grammar  # type: ignore[no-redef]

# Geste 5 #18203 : journal des tirages, module separe par construction
# (scripts/coordination/tirage_journal.py, merge #19945). Import best-effort :
# un environnement sans le module tire SANS journal plutot que de refuser --
# le journal est une couche d'observabilite, jamais un gate.
try:
    import tirage_journal
except ImportError:
    try:
        sys.path.insert(0, os.path.join(
            os.path.dirname(os.path.abspath(__file__)), "coordination"))
        import tirage_journal
    except ImportError:
        tirage_journal = None  # type: ignore[assignment]

# Geste 6 #24373 : le parcage des EPICs Origami dont le pli suivant n'est pas
# deplie. Import best-effort, comme `tirage_journal` : un environnement sans
# le module fait tourner le tapis SANS parcage (fail-OPEN), jamais l'inverse.
try:
    import origami_parking
except ImportError:
    try:
        sys.path.insert(0, os.path.join(
            os.path.dirname(os.path.abspath(__file__)), "coordination"))
        import origami_parking
    except ImportError:
        origami_parking = None  # type: ignore[assignment]

# Les campagnes GELES par un veto USER (#17040). La definition PARTAGEE vit
# dans `scripts/coordination/frozen_campaigns.py` : elle est deja lue par
# `merge_ready` (skip de perimetre) et par le gate d'entree
# `check_adjoint_prevalidation.py`. Le tapis, lui, ne lisait que des
# marqueurs `[FROZEN]` poses dans un corps ou un fil -- donc une campagne
# definie comme gelee pouvait etre servie tant que personne n'avait pose le
# marqueur a la main (constate le 11/11 : #11601, dont la densification a
# ete servie sous un parapluie gele, et refusee ensuite au merge).
# Import best-effort, comme `origami_parking` : sans module, le tapis
# tourne sans cette lecture (fail-OPEN), jamais l'inverse.
try:
    import frozen_campaigns
except ImportError:
    try:
        sys.path.insert(0, os.path.join(
            os.path.dirname(os.path.abspath(__file__)), "coordination"))
        import frozen_campaigns
    except ImportError:
        frozen_campaigns = None  # type: ignore[assignment]

# #26893 : la declaration d'exemption « Hors flotte » (#17713), partagee avec
# le tapis rapide. Import best-effort, comme frozen_campaigns : sans module,
# le tirage lourd tourne sans cette lecture (fail-OPEN), jamais l'inverse.
try:
    import tapis_hors_flotte
except ImportError:
    try:
        sys.path.insert(0, os.path.join(
            os.path.dirname(os.path.abspath(__file__)), "coordination"))
        import tapis_hors_flotte
    except ImportError:
        tapis_hors_flotte = None  # type: ignore[assignment]

# #23500 (remède 2) -- l'analyse de la jambe « worktrees nommes » est
# extraite dans `scripts/coordination/named_worktrees.py` : le cliquet de
# taille exige que le gros du bloc sorte du script de 16 000 lignes.
# Import best-effort, comme `tapis_hors_flotte` : sans module, la jambe ne
# conclut rien (fail-OPEN sur la leg, jamais l'inverse).
# La forme `from coordination import ...` est celle que la fermeture d'import
# STATIQUE de la garde de fraicheur voit (`test_main_freshness_organes.py`) :
# un module du tirage hors liste y serait un trou silencieux.
try:
    from coordination import named_worktrees
except ImportError:
    try:
        sys.path.insert(0, os.path.join(
            os.path.dirname(os.path.abspath(__file__)), "coordination"))
        import named_worktrees
    except ImportError:
        named_worktrees = None  # type: ignore[assignment]

REPO = "jsboige/CoursIA"

# c.1115 voie 1 (msg-20260912T165428-k6rbfc, ai-01 spec) : klass `delivered`
# si label `candidate-delivered` OU marqueur `[INFO] candidate-delivered` en
# commentaire. Le sweep quotidien retracte le label sur activite de commentaire
# (le marqueur lui-meme en fait partie), donc certaines LIVRE-urn restent
# invisibles au seul filtre labels. Trois formes employees par les lanes
# (mesure #17263 c.754, cf. .claude/rules/audit-reassessment.md) :
#   - `[INFO] candidate-delivered`        (canonique, fermante `]`)
#   - `[INFO candidate-delivered]`        (espace au lieu de `]`)
#   - `[INFO] lane <machine:workspace> -- <sujet> -- candidate-delivered <suite>`
#                                       (annonce, le mot n'est pas immediatement
#                                       apres `[INFO` mais sur la meme ligne)
# Forme etroite : la 3e alternative exige `candidate-delivered`
# complete sur la MEME ligne qu'un `[INFO]` en tete, pour
# eviter qu'une mention discursive du mecanisme (n'importe ou dans un
# commentaire) fausse l'exclusion. La 1re et 2e formes restent matchees par la
# regex d'origine (espace apres `[INFO`). La 3e forme (annonce) exige la
# mention explicite d'un discriminant de klasse (`lane <m:w>`, `signal`,
# `livré(e)`, ou `verification first-hand`) SUR LA MEME LIGNE que
# `[INFO]` et avant `candidate-delivered` -- sinon une mention discursive du
# mecanisme (cf. test anti-FP `test_marker_no_match_discursive_mention`)
# serait classee a tort comme marqueur de livraison.
#
# Ancrage en debut de ligne (`^\s*` + MULTILINE) : evite les mentions
# incidentes du type "sans [INFO] candidate-delivered" ou "[INFO] absent
# dans ce fil", ou la sous-chaîne `[INFO] candidate-delivered` est presente
# mais n'est pas l'en-tête du commentaire.
# #21949 : l'ancre tolere un prefixe de TITRE markdown (`#{1,6}` + espaces
# optionnels). Un commentaire structure en sections ecrit couramment
# `## [INFO] candidate-delivered -- lane ...` ; `#` n'est pas `\s`, la ligne
# n'etait donc reconnue par aucune alternative et le grain mort repassait en
# tete du tapis (mesure du 22/10 : #20445, marqueur en DERNIER commentaire,
# servi comme grain neuf). La tolerance reste BORNEE a 1-6 dieses suivis
# d'espaces : une prose qui cite le marqueur au milieu d'une phrase ne
# commence par aucun titre, elle reste hors du filet (cf. temoin negatif
# `test_marker_no_match_discursive_mention`).
# #20008 : la fermeture est un LOOKAHEAD `(?![-_\w])`, jamais un `\b`. Un `\b`
# pose apres `delivered` ne separe PAS `candidate-delivered` de
# `candidate-delivered-partial` : le tiret est un non-mot, donc il FORME une
# frontiere de mot (mesure du 10/10 : la variante `\b` rend True sur
# `-partial`, le lookahead rend False). Ce seul fermeur corrige les deux
# asymetries de grammaire mesurees sur la version precedente :
#   - le marqueur PARTIEL (`[INFO] candidate-delivered-partial`) cessait d'etre
#     lu comme une livraison PLEINE (FP : le candidat sortait de l'urne `grain`) ;
#   - la forme espacee a contenu interne (`[INFO candidate-delivered <contenu>]`)
#     n'etait reconnue par AUCUNE alternative (FN), la 2e exigeant le `]`
#     immediatement apres le mot.
# #19907 predicat 4 : la cloture explicite voie 3 (c.15069, cmt 6055717533) --
# `[DELIVERED] lane <machine:workspace> -- PR #N` posee par une lane sur une
# tete du tapis. La sonde pleine balaie TOUS les commentaires, ou une mention
# incidente de `[DELIVERED]` existe en prose -- l'alternative exige donc la
# forme canonique (`\s+lane\b`), et l'ancrage debut de ligne tient les
# citations `> [DELIVERED] lane` hors du match. Le prefixe de titre markdown
# `(?:#{1,6}\s*)?` lui est applique par symetrie avec les formes [INFO]
# (#21950 : une cloture sous titre `### [DELIVERED] lane ...` se lirait
# sinon comme de la prose). Le filtre recent #19768
# couvre deja `[DELIVERED]` nu sur le DERNIER commentaire ; cette alternative
# attrape les clotures NON dernieres (suivies d'un [NOT-DELIVERED] rearmant,
# d'un ack coordinateur, etc.), que le filtre recent ne voit pas par
# construction. Relevable par `_DELIVERED_MARKER_REVOKED_RE` comme les autres
# formes : un [NOT-DELIVERED] posterieur remet l'issue sur le tapis.
# #24461 -- la grammaire des marqueurs vit dans `scripts/coordination/delivery_grammar.py`,
# module SANS dependance, importe ici ET par le poseur de label
# (`scripts/candidate_delivered.py`) : une seule definition, deux organes,
# aucune derive possible. Les trois noms ci-dessous restent ceux que les
# tests et les appelants existants lisent -- ce sont des ALIAS, pas des
# copies. Les commentaires qui suivent decrivent la grammaire ; ils sont
# restes ici, et leur source est desormais le module.
_DELIVERED_MARKER_RE = delivery_grammar.DELIVERED_MARKER_RE

# Retractation du marqueur (mesure du 12/10 : sur 80 issues marquees livrees,
# 20 l'etaient partiellement). Le marqueur etait PERMANENT par accident
# d'implementation : des le premier hit, un `any(...)` rendait True a vie, et
# une verification ulterieure concluant « livraison partielle » ne pouvait
# plus remettre l'issue sur le tapis -- elle restait ecartee de toutes les
# lanes worker indefiniment. Deux formes, l'une et l'autre en TETE de ligne
# (`^\s*` + MULTILINE comme la grammaire de livraison) : une mention en prose
# (« ...et non [NOT-DELIVERED] dans ce fil ») ne retracte rien.
# La forme `[INFO] candidate-delivered-revoked` ne se relit PAS comme une
# livraison : le lookahead `(?![-_\w])` de #20008 ferme `candidate-delivered`
# devant `-revoked`. Le regex de livraison n'est donc pas elargi, et le sens
# est porte par l'ORDRE : une retractation defait les marqueurs posterieurs
# a elle, un marqueur repose apres elle rearme (cf `_delivered_state`).
# #24461 -- alias vers la grammaire unique (`scripts/coordination/delivery_grammar.py`) ;
# les commentaires qui suivent decrivent cette grammaire, dont la source est
# desormais ce module.
_DELIVERED_MARKER_REVOKED_RE = delivery_grammar.DELIVERED_MARKER_REVOKED_RE

# Le marqueur de CONTENEUR : une issue (ou une umbrella) dont le dernier
# commentaire dit « le CONTENEUR est livre ». C'est la seule forme qui
# signifie « plus rien a faire DEDANS » ; `[DELIVERED] lane X -- PR #N` dit
# « la lane X a livre SON grain », ce qui sur une umbrella ne ferme que le
# sous-grain livre.
#
# Les trois formes `[INFO] candidate-delivered` sont reprises telles quelles
# de `_DELIVERED_MARKER_RE` (memes regex, meme lookahead anti-`-revoked` /
# `-partial`) ; la forme `[DELIVERED] lane` en est VOLONTAIREMENT absente :
# sur une umbrella, elle est une livraison de sous-grain, pas une fermeture.
# #24461 -- alias vers la grammaire unique (`scripts/coordination/delivery_grammar.py`) ;
# les commentaires qui suivent decrivent cette grammaire, dont la source est
# desormais ce module.
_CONTAINER_DELIVERY_MARKER_RE = delivery_grammar.CONTAINER_DELIVERY_MARKER_RE

# --- Dossier de cloture : un signal de livraison TERMINAL --------------------
#
# Le dossier `[CLOSURE PREFLIGHT]` est l'ORGANE canonique de cloture du depot
# (`scripts/check_closure_dossier.py`) : c'est lui qui dit « cette issue est
# resolue, elle n'a plus de grain a servir ». Le tapis, lui, ne connaissait que
# la grammaire des marqueurs (`[INFO] candidate-delivered`, `[DELIVERED] lane`),
# et ces marqueurs sont PERISSABLES : pour une issue `consolidation`, #22500
# les fait expirer au-dela de 48 h.
#
# Mesure du 2026-11-02 (#19253, label `consolidation`) : le marqueur du
# 30/10 16:49Z a expire le 01/11 16:49Z, et le tapis a resservi l'issue
# TROIS fois dans la journee alors que son dossier de cloture CLOSE datait du
# 02/11 08:29Z. Le dossier etait la ; le tapis ne le voyait pas.
#
# Le dossier est donc reconnu comme un signal TERMINAL : il n'expire pas, et
# la regle des 48 h ne peut pas le neutraliser.
#
# L'ANNONCE de cloture (`Fermeture sur dossier `[CLOSURE PREFLIGHT]`
# (verdict CLOSE, ...)`) est la meme decision, ecrite en prose par l'adjoint
# juste apres le dossier : elle est reconnue aussi, sinon le DERNIER
# commentaire du fil redevenirait le seul point lu et le dossier serait
# invisible.
_CLOSURE_ANNOUNCEMENT_RE = delivery_grammar.CLOSURE_ANNOUNCEMENT_RE


def _closure_dossier_verdict(body: str) -> str | None:
    """Verdict d'un dossier `[CLOSURE PREFLIGHT]`, ou ``None``.

    REUTILISE L'ORGANE canonique (`scripts/check_closure_dossier.py`), jamais
    une copie de sa grammaire : le dossier a ses propres champs obligatoires,
    ses regles de forme, et un gate (`check_closure_dossier.py rc=0`) qui le
    valide. Un dossier qui ne parse PAS (champ manquant, ligne malformee,
    marqueur fermant absent) n'est PAS un signal : il est ignore (fail-OPEN),
    plutot que devine.

    Import tardif : l'organe n'est charge que si un corps contient la
    marqueur d'ouverture -- le tapis ne paie pas l'import pour un pool
    entierement depourvu de dossier.
    """
    if not body or "[CLOSURE PREFLIGHT]" not in body:
        return None
    try:
        from check_closure_dossier import parse_dossier
    except Exception:  # noqa: BLE001 - organe absent -> pas de signal
        return None
    try:
        dossier, errors = parse_dossier(body, 0, "", "")
    except Exception:  # noqa: BLE001 - parseur en faute -> pas de signal
        return None
    if dossier is None or errors:
        return None
    return (dossier.fields.get("verdict") or "").strip().upper()


def _closure_announced_close(body: str) -> bool:
    """L'annonce de cloture (`Fermeture sur dossier ... verdict CLOSE`)."""
    return bool(_CLOSURE_ANNOUNCEMENT_RE.search(body or ""))


# --- REOUVERTURE : la decision de cloture peut etre REPRISE ------------------
#
# Un dossier `[CLOSURE PREFLIGHT]` de verdict CLOSE est TERMINAL : il n'a pas
# d'age, donc la regle des 48 h (#22500) ne peut pas l'expirer. C'est le
# comportement voulu, mesure sur #19253 (#24172, #24173).
#
# Mais une decision de cloture prise sur une issue que le USER rouvre ensuite
# n'est plus la decision finale : le user dit « ce n'est pas regle ». Or le
# tapis ne lit que le FIL (des commentaires) : il voit le dossier, il ne voit
# pas l'ETAT de l'issue (fermee, puis rouverte). Une issue rouverte apres son
# dossier CLOSE, sans `[NOT-DELIVERED]`, resterait donc ecartee du tapis POUR
# TOUJOURS -- le dossier etait la, la reouverture aussi, et le tapis ne
# regardait que le fil (#24250).
#
# Le predicat est « une REOUVERTURE posterieure a la decision de cloture », et
# NON « une annonce de fermeture presente ET issue ouverte » : ce second
# predicat ressortirait toute issue livree et non closee -- c'est-a-dire la
# majorite du pool ecarte par le filtre de livraison -- et le filtre
# s'effondrerait.
#
# Cout : UNE lecture REST du TIMELINE de l'issue, et UNIQUEMENT pour les
# candidats qui portent une decision de cloture (rares). Le bucket REST est
# distinct du bucket GraphQL (#17038). Un marqueur ordinaire ne declenche
# rien : il expire a 48 h de toute facon.
_REOPEN_CACHE: dict[int, list[str]] = {}

_ISO_Z_RE = re.compile(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z$")


def _parse_iso(value):
    """Horodatage ISO lu en UTC ; `None` s'il est illisible.

    Meme convention que `_visit_age_hours` : le suffixe `Z` devient un offset
    explicite, et un horodatage naif est relu en UTC.
    """
    if not isinstance(value, str) or not value.strip():
        return None
    text = value.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        when = dt.datetime.fromisoformat(text)
    except ValueError:
        return None
    if when.tzinfo is None:
        return when.replace(tzinfo=dt.timezone.utc)
    return when


def _iso_after(later, earlier) -> bool:
    """`later` est-il posterieur a `earlier` ? (illisible -> faux)"""
    a = _parse_iso(later)
    b = _parse_iso(earlier)
    if a is None or b is None:
        return False
    return a > b


def _reopen_events(issue_number: int) -> list[str]:
    """Horodatages des evenements `reopened` de l'issue.

    Lecture REST du TIMELINE (`repos/.../issues/N/timeline`) : c'est le seul
    endroit ou l'etat de l'issue -- fermee, puis rouverte -- est visible ; le
    fil (commentaires) ne le porte pas.

    Liste VIDE si la lecture echoue : fail-OPEN, la decision de cloture garde
    alors sa terminalite. Le resultat est memorise par issue : la lecture
    n'est faite qu'une fois par passe, meme quand les trois surfaces la
    consultent.

    Seules les chaines strictement ISO (`...Z`) sont retenues : une sortie de
    `gh` inattendue ne doit pas pouvoir fabriquer une reouverture.
    """
    cached = _REOPEN_CACHE.get(issue_number)
    if cached is not None:
        return cached
    events: list[str] = []
    try:
        out = subprocess.run(
            ["gh", "api", "--paginate",
             "repos/%s/issues/%d/timeline?per_page=100" % (REPO, issue_number),
             "--jq", '.[] | select(.event == "reopened") | .created_at'],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=_clamp_timeout(20),
        ).stdout
        events = [line.strip() for line in out.splitlines()
                  if _ISO_Z_RE.match(line.strip())]
    except Exception:  # noqa: BLE001 - lecture best-effort : fail-OPEN
        events = []
    _REOPEN_CACHE[issue_number] = events
    return events


def _closure_stamp(comments) -> str | None:
    """Horodatage de la DERNIERE decision de cloture portee par le fil.

    Une decision de cloture = un dossier `[CLOSURE PREFLIGHT]` de verdict
    CLOSE, ou son annonce en prose (`Fermeture sur dossier ... verdict
    CLOSE`) : les deux sont la meme decision, ecrite par l'adjoint.
    """
    if not isinstance(comments, list):
        return None
    stamp = None
    for c in comments:
        if not isinstance(c, dict):
            continue
        body = c.get("body") or ""
        if not isinstance(body, str):
            continue
        if (_closure_dossier_verdict(body) == "CLOSE"
                or _closure_announced_close(body)):
            stamp = c.get("createdAt")
    return stamp


def _last_event_stamp(comments) -> str | None:
    """Horodatage du DERNIER evenement de livraison du fil.

    Mêmes grammaires que le reducteur d'evenement : une retractation, un
    dossier de cloture, un marqueur de livraison, un marqueur RECENT. Sert a
    savoir si une reouverture est le dernier evenement du fil -- auquel cas
    elle l'emporte sur les marqueurs qui la precedent.
    """
    if not isinstance(comments, list):
        return None
    stamp = None
    for c in comments:
        if not isinstance(c, dict):
            continue
        body = c.get("body") or ""
        if not isinstance(body, str):
            continue
        created = c.get("createdAt")
        if (_DELIVERED_MARKER_REVOKED_RE.search(body)
                or _closure_dossier_verdict(body) == "CLOSE"
                or _DELIVERED_MARKER_RE.search(body)
                or _released_covers_acceptance(body)
                or _RECENT_DELIVERY_MARKER_RE.search(body)):
            stamp = created
    return stamp


def _delivery_voided_by_reopen(issue_number: int, comments) -> bool:
    """La decision de cloture de cette issue a-t-elle ete REPRISE ?

    Vrai si le fil porte une decision de cloture ET qu'une REOUVERTURE lui est
    posterieure -- et qu'aucune decision plus recente ne la rearme.

    Les trois surfaces qui ecartent un candidat (sonde RECENTE, sonde PLEINE,
    reducteur d'evenement) appellent CE predicat : elles ne peuvent pas
    diverger sur un fil qui change entre deux lectures.
    """
    stamp = _closure_stamp(comments)
    if not stamp:
        return False
    reopen = None
    for ts in _reopen_events(issue_number):
        if _iso_after(ts, stamp):
            reopen = ts if reopen is None or _iso_after(ts, reopen) else reopen
    if reopen is None:
        return False
    last_event = _last_event_stamp(comments)
    return last_event is None or _iso_after(reopen, last_event)


def _precharge_reopen_events(numbers: list[int]) -> list[int]:
    """#24823 tranche 2 -- rechauffe `_REOPEN_CACHE` en PHASE RESEAU.

    Dans la boucle de tirage, `_delivery_voided_by_reopen` n'atteint la
    lecture REST du TIMELINE que pour les candidats dont le fil porte une
    decision de cloture (dossier `[CLOSURE PREFLIGHT]` verdict CLOSE ou
    annonce en prose) -- la classe rare documentee sur `_REOPEN_CACHE`.
    Ce helper deplace ces lectures de la boucle vers la phase reseau : la
    MEME fonction `_reopen_events` peuple le cache avant le calcul, la
    boucle lit un cache chaud et rend le meme verdict (fail-OPEN inclus :
    une lecture ratee en precharge memorise une liste vide, exactement
    comme une lecture ratee en boucle).

    Les commentaires sont lus dans l'INSTANTANE de la passe (prime par
    `_belt_snapshot_prime`) : ce helper n'emmet AUCUN appel pour un numero
    sans instantane frais -- la boucle garde alors son comportement
    historique pour ce numero.

    Rend la liste des numeros chauffes (decideurs de cloture seulement) :
    le bandeau de la phase reseau la publie.
    """
    warmed: list[int] = []
    for number in numbers:
        comments = _snapshot_comments(number)
        if comments is None:
            continue
        if _closure_stamp(comments) is None:
            continue
        _reopen_events(number)
        warmed.append(number)
    return warmed


# #20351 : le predicat « [RELEASED] + acceptance deja couverte » vit desormais
# dans `released_covers`, module SANS dependance -- le balayage CI
# `candidate-delivered-advisory` ne met dans son sparse-checkout que quatre
# fichiers et ne peut pas importer le present module (#23762, panne du 29/10
# au 01/11 : ModuleNotFoundError). Reexporte ici pour la sonde pleine du
# tapis (`_delivered_state`) et pour `scripts/tests/test_pick_released_signal.py`,
# qui continuent d'importer ces noms depuis pick_idle_grain.
# #13737 tranche 4 : `released_covers` est reloge dans scripts/coordination/
# (comme `delivery_grammar` ci-dessus). Insertion explicite : le reexport
# ci-dessous est au niveau du module et ne doit dependre d'aucune branche
# `except` prise plus haut.
_SCRIPTS_COORD_DIR = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "coordination")
if _SCRIPTS_COORD_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_COORD_DIR)

from released_covers import (  # noqa: E402
    _CLAUSE_BOUNDARY_RE,
    _COVERAGE_MOTIF_RE,
    _COVERAGE_NEGATED_RE,
    _LANE_SCOPED_RE,
    _RELEASED_HEADER_RE,
    _SCOPE_NOUN_RE,
    _clause_window,
    _released_covers_acceptance,
    _strip_accents,
)


def _issue_comment_bodies_rest(issue_number: int) -> list[str] | None:
    """Corps des commentaires lus par REST (`gh api` : bucket de quota distinct).

    #17038 -- `gh issue view`, `gh pr list` et `gh issue list` partagent le
    bucket GraphQL du compte. Quand il tombe (403 secondary rate-limit), la
    sonde marqueur et la recherche PR mouraient ENSEMBLE : le filet devenait
    aveugle exactement au moment ou il servait. Mesure du 2026-10-10
    (comptage par ce transport meme) : 12 marqueurs `[INFO]
    candidate-delivered` sur 4 issues deja livrees (#16372 : 5, #14549 : 1,
    #16031 : 2, #17464 : 4) servies en tete de tapis sous l'urne ``grain``.

    ``--repo REPO`` est epingle : le repli ne depend ni du cwd ni du remote
    ``origin`` (meme reserve que la cible des deux transports de
    ``check_lane_claim``). Retourne None si la lecture echoue -- l'appelant
    garde le fail-OPEN.

    ``--jq '.[].body'`` : une ligne par corps de commentaire. Le motif
    d'ancrage est applique ligne a ligne, ce qui est equivalent au
    ``MULTILINE`` applique au corps entier (``^\\s*`` dans les deux cas), et
    strictement plus etroit qu'une recherche sur le flux concatene.
    """
    try:
        out = subprocess.run(
            ["gh", "api", "--paginate", "--jq", ".[].body",
             f"repos/{REPO}/issues/{issue_number}/comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=_clamp_timeout(20),
        ).stdout
    except Exception:  # noqa: BLE001 - diagnostic best-effort
        return None
    return out.splitlines()


def _delivered_state(comment_bodies: list[str]) -> bool:
    """Etat du signal de livraison apres parcours CHRONOLOGIQUE des corps.

    Un `any(...)` rendait le marqueur permanent : une retractation posterieure
    ne pouvait plus remettre une issue partiellement livree sur le tapis
    (mesure du 12/10 : 20 des 80 issues marquees livrees etaient partielles).
    Ici le marqueur est un ETAT, et chaque corps est un evenement -- un
    marqueur de livraison rearme, une forme de retractation desarme ; c'est
    l'etat apres le DERNIER evenement qui est rendu. Un corps portant les
    deux est contradictoire et la retractation l'emporte (c'est le geste
    delibere, et c'est elle que ce correctif doit rendre effective).

    Trois formes arment l'etat, deux le desarment : `[INFO] candidate-delivered`
    (canonique), `[RELEASED] ... acceptance deja couverte` (#20351, meme
    sens pour le tapis), et -- en face -- `[NOT-DELIVERED]` et
    `[INFO] candidate-delivered-revoked`. Un `[RELEASED]` SANS motif de
    couverture n'arme rien : c'est une lane qui rend la main sur une barriere
    reelle, et l'item doit rester servi.

    L'ordre des corps est celui du transport, et il est chronologique :
    `gh issue view --comments --json comments` rend les commentaires du plus
    ancien au plus recent (`createdAt` croissant), et
    `_issue_comment_bodies_rest` conserve cet ordre (la decoupe ligne a ligne
    ne reordonne rien). Aucun tri n'est donc fait ici -- en ajouter un ferait
    dependre le sens d'un champ que le transport REST ne porte pas.
    """
    # #24461 -- la machine d'etat elle-meme vit dans
    # `scripts/coordination/delivery_grammar.py`, lue par le poseur de label
    # (`scripts/candidate_delivered.py`) comme par le tapis. Deux organes,
    # une grammaire : c'est la condition pour que le LABEL arme par
    # l'attestation et l'ECART lu par le tapis disent la MEME chose.
    #
    # Les quatre formes d'arming sont celles du module : le marqueur
    # `[INFO] candidate-delivered` et ses variantes, la cloture explicite
    # `[DELIVERED] lane`, le dossier `[CLOSURE PREFLIGHT]` de verdict CLOSE
    # (terminal : il n'EXPIRE PAS -- la terminalite est portee par
    # `_delivery_event_from_comments`, qui rend `stamp=None`), et
    # `[RELEASED] ... acceptance deja couverte` (#20351).
    return delivery_grammar.delivered_state(comment_bodies)


def _has_delivered_marker(issue_number: int) -> bool | None:
    """Retourne True si l'issue porte un marqueur [INFO] candidate-delivered.

    Cout : 1 requete HTTP par appel (invariant recent_delivery l.958 preserve --
    appelee seulement sur les candidats TIRES, jamais sur le pool). Retourne
    None si la lecture echoue (timeout, rate-limit) ; l'appelant traite None
    comme "pas de signal" et continue, exactement comme une absence.

    Deux transports (#17038) : `gh issue view` (GraphQL) puis, SEULEMENT s'il
    echoue, `gh api repos/.../issues/N/comments` (REST, quota distinct). La
    voie nominale reste donc a exactement une requete, et l'invariant de
    comptage des tests tient ; le repli n'existe que pour les pannes du
    bucket partage.

    Le marqueur est RELEVABLE (cf `_delivered_state`, `_DELIVERED_MARKER_REVOKED_RE`) :
    les deux transports rendent leurs corps dans l'ordre chronologique, et le
    verdict est l'etat apres le dernier evenement, pas un `any(...)`.

    #22630 : les commentaires sont d'abord lus dans l'instantane local
    (`_snapshot_comments`) -- memes corps, meme verdict, aucune requete. Absent
    de l'instantane, la voie reseau ci-dessous reprend, inchangee.
    """
    snapshot_comments = _snapshot_comments(issue_number)
    if snapshot_comments is not None:
        return _delivered_state([(c.get("body") or "") if isinstance(c, dict)
                                 else "" for c in snapshot_comments])
    try:
        out = subprocess.run(
            ["gh", "issue", "view", str(issue_number),
             "--repo", REPO, "--comments", "--json", "comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=_clamp_timeout(20),
        ).stdout
        payload = json.loads(out)
    except Exception:  # noqa: BLE001 - diagnostic best-effort
        bodies = _issue_comment_bodies_rest(issue_number)
        if bodies is None:
            return None
        return _delivered_state(bodies)
    # Tolérance : la charge utile peut être [] (issue introuvable, ou mock de
    # test ancien), {comments: [...]} (gh standard), voire {data: ...}. Le
    # contrat utile est "iterable de dict avec .body" ; tout le reste = pas
    # de signal.
    if not isinstance(payload, dict):
        return False
    comments = payload.get("comments") or []
    if not isinstance(comments, list):
        return False
    return _delivered_state([(c.get("body") or "") if isinstance(c, dict)
                             else "" for c in comments])


# Saturation par zone d atterrissage (#13420) : l axe partition-proof que
# le compteur par issue ne peut pas porter. Voir scripts/coordination/series_saturation.py
# pour le diagnostic complet (EPIC decoupe en 9 filles = 9 veines invisibles).
from series_saturation import (  # noqa: E402
    BELT_WINDOW_DAYS,
    CONSOLIDATION,
    DEFAULT_WINDOW_DAYS,
    DELIVERY_DELIVERED,
    DELIVERY_EMPTY_CORPUS,
    DELIVERY_NONE_IN_WINDOW,
    DELIVERY_UNAVAILABLE,
    enrich_parent_families,
    EXPANSION,
    MERGED_FIELDS_NO_FILES,
    NEUTRAL,
    SERIES_SCALE_DEFAULT,
    cited_issues,
    delivery_factor,
    fetch_merged,
    fetch_merged_window,
    fetch_series_visits,
    last_delivery_per_issue,
    measure_delivery,
    zone_balance,
    zone_umbrellas,
    zone_verdict,
    is_runaway,
    parent_issue,
    polarity,
    resolve_family,
)

# Lecteur PARTAGE du tag `Grain:` (#9485). C'est la SEULE ancre qui rattache
# une PR a une lane : mesure du 2026-08-22 sur les 55 PRs ouvertes -- 50 sont
# poussees sous le compte `jsboige`, l'auteur GitHub ne porte donc aucune
# information de lane. Reutiliser l'extracteur plutot qu'en ecrire un
# troisieme : deux lecteurs divergents avaient deja rendu 38 % d'une journee
# de merges invisibles au cap G-VAR-2.
from grain_tag import parse_grain_tag  # noqa: E402
from gh_payload_cache import PayloadCache, cache_key  # noqa: E402

# Normalisation CANONIQUE du genre (#10020). Reutilisee, jamais
# reimplementee : `notebook-genai-python` et `research-notebook-python`
# se replient tous deux sur `notebook-python` (du CONTENU), et les lire
# bruts les compterait META -- une lane qui vient de livrer un notebook
# serait accusee de secheresse. Mesure du 2026-08-31 : la canonicalisation
# resout 8 des 11 genres hors-enumeration du corpus, dont 2 CONTENU.
from variation_light_cap import canonicalize_genre  # noqa: E402

# Fold CANONIQUE des jambes de check par nom (#16889, residuel nomme de #16782).
# Le rollup GraphQL rend les jambes d'un meme nom dans un ordre non
# chronologique (mesure #16765 sur #16232 : FAILURE/CANCELLED/SUCCESS d'un
# meme head) -- le fold chronologique est le travail du lecteur, et ce
# lecteur est le helper de check_run_state, jamais une cle locale : drop_
# superseded derivait deja sa propre cle depuis #11916 et couvrait un seul
# des deux sens (rouge perime sous vert recent), laissant le vert perime
# et le PENDING perime d'un rerun dans la liste lue comme jambes courantes.
from check_run_state import fold_latest  # noqa: E402

# #29389 : un job en matrice porte un nom de check-run suffixe
# (`Scripts Tests (CPU) (1)`). La propagation « workflow rouge sur main »
# -> « check rouge » compare le nom DECLARE du job au nom OBSERVE : sans
# resolution, une jambe ne serait jamais designee. Resolution importee,
# jamais recopiee.
from matrix_legs import base_leg_name  # noqa: E402

try:
    # #26364 (T7) : la COUCHE DE DECISION du backlog rouge est un module
    # voisin, `scripts/ci/picker_red_backlog.py` -- des fonctions PURES, sans
    # reseau ni horloge ni disque ni journal, epinglees par des tests sur
    # fixtures enregistrees (modele `scripts/ci/pr_gate_main.py`, meme
    # tranche). L'organe garde les EFFETS (le reseau, l'horloge, le fil des
    # PRs) et le point d'entree ; le module garde la DECISION (les causes,
    # le classement, les declencheurs, le rendu).
    import picker_red_backlog
except ImportError:  # pragma: no cover - meme repli que gh_identity
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import picker_red_backlog

try:
    # #26364 (T7) : la COUCHE DE DECISION de la boucle de service du tapis
    # est un module voisin, `scripts/ci/picker_belt_replacements.py` -- des
    # fonctions PURES, sans reseau ni horloge ni disque ni journal, epinglees
    # par des tests sur fixtures enregistrees (modele
    # `scripts/ci/picker_red_backlog.py`, meme tranche). L'organe garde les
    # EFFETS (les sondes, l'horloge, l'instantane, le journal) et le point
    # d'entree ; le module garde la DECISION (ce qu'un candidat devient, et
    # pourquoi, sous la forme exacte des entrees de rapport).
    import picker_belt_replacements
except ImportError:  # pragma: no cover - meme repli que picker_red_backlog
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import picker_belt_replacements

# Source de verite des organes bornes au diff (#19645) : un check qui ne lit
# QUE les lignes ajoutees par la PR (ou compare base-vs-head par delta_argv)
# ne peut pas heriter d'un rouge de main -- l'imputation a la base disait a
# la lane « pas le votre », c'est-a-dire de ne rien faire, alors que la cause
# est dans le diff de la PR. La declaration de la borne est portee par le
# registre de la voie rapide (Guard.argv contient `--diff {base_ref}...HEAD`,
# Guard.delta_argv porte la comparaison base/head, ou Guard.diff_bounded est
# declare explicitement quand l'argv absorbe a perdu l'information de
# bornage -- suite c.1503, nav-chain/navlinks) -- pas une liste de noms
# recopiee dans le picker. C'est cette indirection qui maintient la liste a
# jour quand la voie rapide absorbe un nouveau garde.
def _diff_bounded_check_names() -> set[str]:
    """Noms de checks declares bornes au diff dans le registre de la voie rapide.

    Quatre sources couvrent les formes d'un garde borne au diff :
    - ``argv`` contient un drapeau ``--diff {base_ref}...HEAD`` (le garde ne
      lit que les lignes AJOUTEES par la PR -- cas fondateur ``prose-counts-guard``) ;
    - ``delta_argv`` porte une comparaison explicite base/head (le verdict
      est delta, jamais un verdict de base) ;
    - ``swap_paths`` non vide (le fast-lane runner bascule un sous-arbre a
      la base pour la phase 2 -- la sortie n'a de sens qu'en delta) ;
    - ``Guard.diff_bounded`` declare au registre (source EXPLICITE, #19645
      suite c.1503) : couvre les gardes dont l'argv absorbe a PERDU
      l'information de bornage -- ``check-nav-chain``/``check-navlinks``
      scopaient au diff dans leur workflow d'origine, l'argv absorbe dit
      seulement ``--check``, et une 4e heuristique d'argv ne detecterait
      rien puisque le drapeau n'y est plus.

    Echec d'import (CI minimale sans la voie rapide) : on rend un set vide
    fail-closed, comme avant #19645 -- l'imputation reste la voie par defaut.
    """
    try:
        import importlib
        reg = importlib.import_module("ci.fast_lane_registry")
    except Exception:
        return set()
    tranches: list[list] = []
    for attr in dir(reg):
        if attr.startswith("TRANCHE") or attr == "PILOT":
            val = getattr(reg, attr, None)
            if isinstance(val, list) and val and hasattr(val[0], "name"):
                tranches.append(val)
    names: set[str] = set()
    for tranche in tranches:
        for guard in tranche:
            argv = list(getattr(guard, "argv", []) or [])
            argv_join = " ".join(str(a) for a in argv)
            has_diff_flag = "--diff" in argv_join and "base_ref" in argv_join
            has_delta = bool(getattr(guard, "delta_argv", None))
            has_swap = bool(getattr(guard, "swap_paths", None))
            # 4e source (#19645 suite c.1503) : declaration EXPLICITE au
            # registre, pour les gardes dont l'argv absorbe a perdu le
            # drapeau de bornage (nav-chain/navlinks disent `--check` alors
            # que leur verdict est un delta NEW vs baseline).
            has_declared = bool(getattr(guard, "diff_bounded", False))
            if has_diff_flag or has_delta or has_swap or has_declared:
                names.add(guard.name)
    return names

# Enumeration CLOSE de variation-protocol.md, partitionnee CONTENU / META.
CONTENU = {
    "lean", "qc", "training", "genai",
    "notebook-python", "notebook-dotnet", "notebook-lean", "notebook-rust",
    "slides", "research-code",
}
META = {"guard", "tooling", "ledger", "docs", "readme", "test", "refactor"}

# Inference de genre : (regex sur titre+labels, genre). Premiere qui matche.
# Volontairement grossier -- le genre infere est une *aide au tri*, pas un
# verdict : l'agent pose le vrai tag Grain: lui-meme.
GENRE_RULES: list[tuple[str, str]] = [
    # AVANT la regle `lean` generique : un notebook a kernel Lean est du
    # travail de NOTEBOOK (materiel pedagogique), pas du travail de lake.
    # L'ordre compte -- la regle generique ci-dessous matcherait "notebook
    # Lean" en premier et le genre notebook-lean serait inatteignable.
    # `[.]ipynb` == `\.ipynb` sans backslash a transporter.
    (r"(?=.*(?:notebook|[.]ipynb|companion))(?=.*lean)", "notebook-lean"),
    # Idem pour un carnet a noyau Rust (Q46) : avant la regle `.ipynb|notebook`
    # generique, qui l'infererait `notebook-python`.
    (r"(?=.*(?:notebook|[.]ipynb|companion))(?=.*\brust\b)", "notebook-rust"),
    (r"\.lean\b|\blean[-_ ]|\blake\b|sorry|mathlib|grothendieck|knot|hashlife|tao\b", "lean"),
    (r"quantconnect|\bqc[-_ (]|backtest|quantbook|lean-cli|sharpe", "qc"),
    (r"training|post[- ]?training|\bppo\b|fine[- ]?tun|checkpoint|walk[- ]?forward", "training"),
    (r"genai|comfyui|diffusion|audiobook|\btts\b|whisper|acestep|voice|image gener", "genai"),
    (r"\.ipynb|notebook", "notebook-python"),
    (r"slidev|\bslides?\b|deck\b", "slides"),
    (r"c#|csharp|\.net|dotnet|roslyn|aspire|nuget|semantickernel", "notebook-dotnet"),
    (r"z3|solveur|solver|automat|opensp|tweety|pymc|infer\.net|prover", "research-code"),
    (r"workflow|\bci\b|gate\b|guard|gitleaks|check-|advisory", "guard"),
    (r"script|tooling|organe|cli\b|papermill|render_envs", "tooling"),
    (r"readme", "readme"),
    (r"\bdocs?\b|documentation|resync doc|cadrage", "docs"),
    (r"\btests?\b|pytest|vitest", "test"),
    (r"ledger|registre|inventaire|catalog", "ledger"),
    (r"refactor|consolidation|migration", "refactor"),
]

# Attribution PR -> issue, pour l'AFFLUENCE (combien de PRs de la flotte ont
# visite cette issue). Ce n'est PAS la meme grandeur que la "veine" du cap
# (`variation_light_cap.extract_vein_key`, #11343), et la difference est
# deliberee -- ne pas "unifier" les deux sans relire ceci :
#
#   * Le cap demande "a quelle ombrelle UNIQUE cette PR appartient-elle ?",
#     pour compter des tranches par lane. Il lui faut UNE cle, donc le premier
#     `#N` du corps, et une sur-attribution y serait une fausse accusation.
#   * L'affluence demande "combien d'attention cette issue a-t-elle recue ?".
#     Il lui faut du RAPPEL : rater une citation fait lire une ombrelle chaude
#     comme froide, donc la sur-pondere -- l'inverse exact du but.
#
# Mesure du 2026-08-23 sur 10 issues (verite = `gh pr list --search "N
# in:title,body"` restreint a la fenetre) : le premier-`#N` rappelle 59 %, le
# schema d'attribution 76 %. Cas d'ecole : #12591 s'intitule `fix(notebooks,#11947)`
# et porte `See #11947`, mais son premier `#N` de corps est #11949 (la tranche
# soeur) -- la veine y est juste pour le cap, et fausse pour l'affluence.
#
# `cited_issues` vit dans series_saturation.py (source unique depuis #13435 :
# declaration de travail vs renvoi de contexte -- un `voir #N` en prose
# n'amortit plus l'issue citee dans le compteur de visites).


NOW = dt.datetime.now(dt.timezone.utc)


def infer_genre(title: str, labels: list[str]) -> str:
    hay = (title + " " + " ".join(labels)).lower()
    for pattern, genre in GENRE_RULES:
        if re.search(pattern, hay):
            return genre
    return "docs"


def genre_signal_present(title: str, labels: list[str]) -> bool:
    """Le titre porte-t-il un signal de genre, ou `infer_genre` s'est-il
    replie sur son defaut ?

    `infer_genre` rend `docs` -- un genre **META** -- quand AUCUNE regle ne
    matche. Ce repli est une **absence de signal**, pas un verdict META, et
    il est indiscernable d'un `docs` reellement annonce par le titre. La
    restriction de secheresse lisait les deux de la meme facon et les
    retirait tous deux du tirage, ce qui donnait une probabilite
    **exactement nulle** a des Epics de contenu.

    Mesure du 2026-09-12, 322 issues ouvertes : 72 des 115 umbrellas
    classees META le sont par ce repli -- dont #15475 (ICT Toolkit),
    #15481 (S-Lens), #15397 (Thom), #13992 (Matrix Profile), #13924-26
    (ADK / BigQuery), #14467 (reward hacking), #4588 (IIT -> ICT). Aucune
    n'est de la documentation.
    """
    hay = (title + " " + " ".join(labels)).lower()
    return any(re.search(pattern, hay) for pattern, _ in GENRE_RULES)


def drought_admits(item: dict) -> bool:
    """La restriction de secheresse admet-elle cet item ?

    Trois cas d'admission, dont **un seul** etait implemente :

    1. le genre est de la classe CONTENU -- le cas d'origine ;
    2. l'item est une **umbrella** : tirer une Epic veut dire *creer un
       sous-grain dedans* (R5 de proactive-coordination : « piocher ou creer
       un sous-grain dedans, jamais claimer l'EPIC entier »). Le genre de
       l'Epic ne decrit donc **jamais** le livrable ; filtrer les umbrellas
       dessus filtre sur une grandeur qui ne predit pas ce qui sera livre.
       L'obligation de contenu reste entiere, elle porte sur le sous-grain
       -- et la banniere la nomme ;
    3. le genre vient du **repli** de `infer_genre` (aucune regle matchee) :
       une absence de signal ne vaut pas un verdict META.

    Direction d'echec : admettre a tort coute **un** grain META, et la
    secheresse persiste alors d'elle-meme au merge suivant (le compte
    s'incremente) -- c'est auto-correcteur. Exclure a tort coute une
    invisibilite **permanente**. D'ou l'admission en cas de doute, a
    l'inverse du fail-CLOSED qui gouverne le COMPTAGE de la secheresse
    (`substance_drought`), ou le doute doit au contraire compter
    NON-CONTENU : les deux directions sont coherentes, car compter large et
    tirer large vont dans le meme sens -- plus de contenu exige, plus de
    candidats pour le fournir.

    Les genres META reellement annonces (`guard`, `tooling`, `docs`,
    `readme`, `test`, `ledger`, `refactor`) matchent tous une regle de
    `GENRE_RULES` : la sequence guard -> tooling -> docs -> test que ce
    garde existe pour briser reste donc exclue. Les dents sont conservees
    la ou elles mordent, retirees la ou elles se trompaient.
    """
    if item["genre"] in CONTENU:
        return True
    if item.get("klass") == "umbrella":
        return True
    return not item.get("genre_confident", True)


def authoritative_genre(body: str) -> str | None:
    """#13972 : extraire le genre que l'auteur de l'issue a DEClare dans le body.

    Un tag `Grain: TIER/GENRE -- lane ...` dans le body est **autoritatif** :
    c'est le genre que l'auteur a lui-meme pose, et il prime sur
    `infer_genre(title, labels)` qui n'infere que du titre (et donc peut
    declarer `notebook-python` un titre mentionnant `notebook_tools/`).

    Renvoie le genre CANONIQUE (via `canonicalize_genre`), ou None si le
    body n'a pas de tag `Grain:` lisible. Le retour None signifie «
    l'auteur n'a rien declare, inferer du titre est acceptable ».
    """
    tag = parse_grain_tag(body)
    if not tag or not tag.get("genre"):
        return None
    return canonicalize_genre(tag["genre"])


def age_days(created: str) -> int:
    created_dt = dt.datetime.fromisoformat(created.replace("Z", "+00:00"))
    return max(0, (NOW - created_dt).days)


# Plafond de recuperation du pool. Ce n'est PAS un reglage de confort : quand
# il sature, `gh issue list` rend les N plus RECENTES (mesure du 2026-08-30 :
# les 12 premieres rendues etaient les 12 dernieres creees), donc la
# troncature ampute exactement la traine -- la population que la ponderation
# age + delaissement existe pour atteindre. Un plafond atteint inverse
# l'instrument au lieu de le borner, et le fait sans rien dire.
#
# Mesure du 2026-08-30 : 213 ouvertes, et ce que l'ancien plafond de 300
# aurait fait tomber en premier etait #1028 (mandat audiobook), #1203, #1206,
# #1210, #1453, #1454 -- six EPICs de mai, tous vivants.
POOL_FETCH_LIMIT = 2000
POOL_CACHE_TTL_SECONDS = 10 * 60
VISITS_CACHE_TTL_SECONDS = 15 * 60
SERIES_CACHE_TTL_SECONDS = 60 * 60


def _newest_remote_issue_update() -> float | None:
    """Sonde de fraicheur : date de modification la plus recente du pool distant.

    Une requete, une trentaine d'enregistrements -- contre le payload complet
    (jusqu'a 2000 issues avec leur body) : c'est ce qui rend la sonde moins
    chere que ce qu'elle protege. La population visee est celle du pool
    (`gh issue list` rend les issues, PAS les PR) : les entrees `pull_request`
    sont donc filtrees, sinon chaque commentaire de PR forcerait un refresh du
    pool et la cache ne servirait plus a rien.

    Renvoie None quand la mesure echoue (reseau, `gh` absent, page de PR) :
    l'appelant retombe alors sur un hit NON verifie, qu'il doit annoncer. Une
    sonde muette ne doit jamais se lire comme une sonde rassurante.
    """
    command = [
        "gh", "api",
        f"repos/{REPO}/issues?state=open&sort=updated&direction=desc&per_page=30",
        # `updated_at` en SNAKE_CASE : `gh api` rend le REST v3 tel quel, alors que
        # `gh issue list --json` rend du camelCase (`updatedAt`). Demander
        # `updatedAt` ici rend une chaine vide (champ absent), donc une sonde
        # muette a chaque appel -- la verification ne fonctionne plus sans que
        # rien ne plante. Attrape par la passe end-to-end, pas par les fakes.
        "--jq", "[.[] | select(.pull_request == null)][0].updated_at",
    ]
    try:
        out = subprocess.run(
            command, capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=15,
        ).stdout.strip()
    except (subprocess.CalledProcessError, OSError, subprocess.TimeoutExpired):
        return None
    if not out or out == "null":
        return None
    try:
        return dt.datetime.fromisoformat(out.replace("Z", "+00:00")).timestamp()
    except ValueError:
        return None


def _cached_payload(
    name: str,
    identity: list[str],
    fetch: Any,
    *,
    cache: PayloadCache | None,
    cache_mode: str,
    ttl_seconds: float,
    cache_status: dict[str, dict[str, Any]] | None,
    probe: Callable[[], float | None] | None = None,
) -> Any:
    """Fetch raw JSON, optionally recording an observable cache decision."""
    if cache is None:
        return fetch()
    result = cache.get_or_fetch(
        cache_key(REPO, name, identity),
        ttl_seconds,
        fetch,
        mode=cache_mode,
        probe=probe,
    )
    if cache_status is not None:
        cache_status[name] = result.as_dict()
    return result.payload


def cache_notice_lines(
    cache_status: dict[str, dict[str, Any]],
    *,
    show_all: bool = False,
) -> list[str]:
    """Lignes a imprimer sur l'etat de la cache -- jamais vides s'il reste un doute.

    Trois regimes, et c'est le deuxieme qui manquait (#17096) :

    - ``stale`` : payload ancien servi APRES echec du refresh -- deja annonce ;
    - ``hit`` **non verifie** : entree TTL-valide que l'on n'a PAS confrontee au
      distant. La servir en silence laissait circuler des candidats possiblement
      deja pris comme s'ils avaient ete verifies : annonce des qu'il en existe,
      meme sans ``--cache-status``. Le silence EST le defaut ;
    - tout le reste : seulement sous ``--cache-status`` (bavard sur demande).

    Le fait rendu est verifiable : l'age du cache, l'ecart mesure par la sonde,
    et l'aveu explicite quand aucune sonde n'a parle.
    """
    if not cache_status:
        return []
    stale_entries = {
        name: entry
        for name, entry in cache_status.items()
        if entry.get("status") == "stale"
    }
    unverified_entries = {
        name: entry
        for name, entry in cache_status.items()
        if entry.get("status") == "hit" and not entry.get("verified")
    }
    if not (show_all or stale_entries or unverified_entries):
        return []
    states = ", ".join(
        f"{name}={entry.get('status')}"
        + (
            f" age={entry['age_seconds']:.0f}s"
            if isinstance(entry.get("age_seconds"), (int, float))
            else ""
        )
        + (f" ({entry.get('error')})" if entry.get("error") else "")
        for name, entry in sorted(cache_status.items())
    )
    lines = [
        f"Cache payloads : {states or 'aucune mesure partageable lue'} "
        "| age = ecart a la lecture du cache, PAS a la modification distante"
    ]
    if stale_entries:
        lines.append(
            "!! STALE explicite : payload ancien utilise seulement apres "
            "echec du refresh ; ce n'est pas une mesure fraiche."
        )
    if unverified_entries:
        details = ", ".join(
            f"{name} (servi apres "
            f"{(entry.get('age_seconds') or 0):.0f} s de cache"
            + (
                ", sonde distante muette"
                if entry.get("probe_delta_seconds") is None
                else f", sonde a {entry['probe_delta_seconds']:+.0f} s"
            )
            + ")"
            for name, entry in sorted(unverified_entries.items())
        )
        lines.append(
            f"!! CACHE HIT NON RE-VERIFIE : {details} -- ces payloads n'ont PAS "
            "ete confrontes au distant ; un candidat affiche libre peut y avoir "
            "ete pris entre-temps. Relancer avec --cache refresh pour lever le doute."
        )
    return lines


# --- Transport (#17038) ----------------------------------------------------
# Deux transports derriere `gh`, aux QUOTAS DISTINCTS : `gh issue list`,
# `gh pr list` et les `--search` passent par GraphQL ; `gh api repos/...` par
# REST. Mesure du 2026-09-20 (issue #17038) : 245 PRs balayees en REST pagine
# pendant que le GraphQL du compte partage rendait 403. Un pool lu par un seul
# transport meurt avec lui, et le zero qui en sort se lit comme un etat du
# pool -- « picker muet », donc « veille ».
POOL_REST_PAGE = 100
# Plafond de pagination REST du listing de PRs (le GraphQL en demande 300).
POOL_REST_MAX_PAGES = 4
# Plafond de pagination REST du listing d'ISSUES. #18113 : la garde
# `[POOL TRONQUE]` de `fetch_pool` teste `len(raw)` contre POOL_FETCH_LIMIT
# (2000), or la voie REST rend au plus pages x 100 elements BRUTS (issues ET
# PRs), ensuite filtres des PRs -- le compte filtre ne peut JAMAIS atteindre
# le seuil. Le signal de troncature sur cette voie est le plafond de pages
# atteint, pas la taille du rendu.
POOL_ISSUES_REST_MAX_PAGES = 10
# rc distinct de « pool vide mesure » (0) et des arrets deliberes (1) : un
# appelant doit pouvoir fail-closed sur « je n'ai pas pu lire ».
RC_POOL_UNMEASURED = 3
# Le `fallback` de l.1136 designe l'ELARGISSEMENT DU FILTRE quand la passe
# etroite ne rend rien -- un fallback de SELECTION. Ce qui suit est un
# fallback de TRANSPORT. Confondre les deux fait croire l'organe couvert.


class TransportUnavailable(Exception):
    """Les DEUX transports ont echoue : le tirage n'est pas mesure."""

    def __init__(self, graphql: str, rest: str):
        self.graphql = graphql
        self.rest = rest
        super().__init__(f"GraphQL={graphql} REST={rest}")


def _rest_pages(path: str, *, max_pages: int,
                timeout: int = 120) -> tuple[list[dict], bool]:
    """Liste paginee par REST -- l'autre quota, celui qui survit au 403 GraphQL.

    Rend ``(items, hit_cap)`` : ``hit_cap`` dit que la boucle s'est arretee
    sur son plafond de pages (derniere page PLEINE), pas sur epuisement du
    flux. C'est le signal de troncature que les gardes de `fetch_pool` ne
    peuvent pas calculer seules : les flux REST sont plafonnes SOUS le seuil
    et (pour `/issues`) filtres des PRs avant comptage (#18113).
    """
    items: list[dict] = []
    for page in range(1, max_pages + 1):
        sep = "&" if "?" in path else "?"
        out = subprocess.run(
            ["gh", "api", f"{path}{sep}per_page={POOL_REST_PAGE}&page={page}"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            # #23090 : une page REST de plus coute un `gh api` ; sans ce clamp,
            # la boucle payait le defaut (120 s) par page -- 600 s pour cinq
            # pages sous un budget de 120 s.
            timeout=_clamp_timeout(timeout),
        ).stdout
        chunk = json.loads(out)
        if not isinstance(chunk, list) or not chunk:
            return items, False
        items.extend(chunk)
        if len(chunk) < POOL_REST_PAGE:
            return items, False
    return items, True


def _issue_rest_to_gh_shape(it: dict) -> dict:
    """Item REST `/issues` -> forme rendue par `gh issue list --json`.

    REST rend du snake_case (`created_at`) la ou `gh` rend du camelCase
    (`createdAt`) : `fetch_pool` lit la forme `gh`, donc la normalisation se
    fait ICI et pas dans le builder du pool -- un seul point de traduction.
    """
    return {"number": it["number"], "title": it.get("title") or "",
            "labels": it.get("labels") or [], "body": it.get("body") or "",
            "createdAt": it.get("created_at") or "",
            "updatedAt": it.get("updated_at") or ""}


def _pr_rest_to_gh_shape(it: dict) -> dict:
    """Item REST `/pulls` -> forme rendue par `gh pr list --json`."""
    return {"number": it["number"], "title": it.get("title") or "",
            "body": it.get("body") or "", "createdAt": it.get("created_at") or "",
            **({"updatedAt": it["updated_at"]} if it.get("updated_at") else {}),
            "isDraft": bool(it.get("draft")),
            "author": {"login": (it.get("user") or {}).get("login") or ""},
            "headRefName": (it.get("head") or {}).get("ref") or ""}


def fetch_pool(
    *,
    cache: PayloadCache | None = None,
    cache_mode: str = "off",
    cache_status: dict[str, dict[str, Any]] | None = None,
    probe: Callable[[], float | None] | None = _newest_remote_issue_update,
) -> tuple[list[dict], str | None]:
    """Une seule requete, limite haute -- c'est ce qui defait la troncature.

    Le plafond est haut ET surveille : aucun plafond ne se choisit une fois
    pour toutes, et celui-ci se fait franchir en silence par construction.

    Rend ``(pool, read_error)`` (#17038). ``read_error`` a ``None`` des qu'UNE
    voie a servi ; sinon il NOMME les deux transports tombes. Un pool vide
    avec ``read_error`` n'est pas un pool vide -- cf `draw_verdict`.
    """
    command = [
        "gh", "issue", "list", "--repo", REPO, "--state", "open",
        "--limit", str(POOL_FETCH_LIMIT),
        "--json", "number,title,labels,body,createdAt,updatedAt",
    ]

    def fetch_raw() -> list[dict]:
        try:
            out = subprocess.run(
                command,
                capture_output=True, text=True, encoding="utf-8", check=True,
                # #23090 : la lecture du pool est la part dominante du run
                # (258-648 s mesurees, #22500) ; elle lisait son defaut de
                # 120 s sans consulter le mur.
                timeout=_clamp_timeout(120),
            ).stdout
            return json.loads(out)
        except Exception as exc:  # noqa: BLE001 - on TENTE l'autre transport
            graphql_err = f"{type(exc).__name__}"
        try:
            # REST /issues rend AUSSI les PRs : `pull_request` les distingue.
            raw_items, hit_cap = _rest_pages(
                f"repos/{REPO}/issues?state=open&sort=created&direction=desc",
                max_pages=POOL_ISSUES_REST_MAX_PAGES)
            raw = [_issue_rest_to_gh_shape(it)
                   for it in raw_items if "pull_request" not in it]
        except Exception as exc:  # noqa: BLE001 - les deux sont tombes
            raise TransportUnavailable(graphql_err, f"{type(exc).__name__}") from exc
        print(
            f"[TRANSPORT] GraphQL indisponible ({graphql_err}) -- bascule REST, "
            f"quota distinct. {len(raw)} issues lues. Le listing REST n'a pas "
            "d'equivalent serveur pour `merged:>=` ni `N in:title,body` : les "
            "filtres qui en dependent se degradent, et le disent plus bas.",
            file=sys.stderr,
        )
        # #18113 : le garde `len(raw) >= POOL_FETCH_LIMIT` est AVEUGLE ici --
        # le flux brut est plafonne sous le seuil ET filtre des PRs. Le signal
        # est le plafond de pages atteint, et ce message tient lieu de garde
        # sur la voie REST, sinon la bascule de #17038 reintroduit la
        # troncature muette par l'autre porte (cf #17474 pour les PRs).
        if hit_cap:
            print(
                f"[POOL TRONQUE] la voie REST s'est arretee sur son plafond de "
                f"{POOL_ISSUES_REST_MAX_PAGES} pages pleines x {POOL_REST_PAGE} "
                f"= {POOL_ISSUES_REST_MAX_PAGES * POOL_REST_PAGE} elements "
                "bruts (issues + PRs) : le pool est probablement plus grand. "
                "Le compte filtre ne peut jamais atteindre POOL_FETCH_LIMIT, "
                "donc la garde principale ne peut pas tirer sur cette voie. "
                "Le listing va du plus recent au plus ancien : la traine est "
                "absente de ce tirage, biaise vers le recent. Relever "
                "POOL_ISSUES_REST_MAX_PAGES avant de s'en servir pour "
                "conclure quoi que ce soit sur la couverture.",
                file=sys.stderr,
            )
        return raw

    # #22630 : le pool est une enumeration COUTEUSE (mesure 2026-10-26 :
    # `gh issue list --limit 2000` a 9,9 s) et le picker tourne par cycles de
    # 30 min. Un TTL court dans l'instantane sert le rejeu immediat (mesure,
    # deux passes rapprochees, relance apres incident) sans jamais servir une
    # liste d'une autre ere : POOL_SNAPSHOT_TTL_S = 90.
    cached_raw = None
    if _pass_snapshot_enabled():
        entry = _repair_cache().get("pool")
        if _fresh_entry(entry, POOL_SNAPSHOT_TTL_S):
            issues = (entry or {}).get("issues")
            if isinstance(issues, list):
                cached_raw = copy.deepcopy(issues)
    if cached_raw is not None:
        raw = cached_raw
        read_error = None
    else:
        try:
            raw = _cached_payload(
                "pool",
                command,
                fetch_raw,
                cache=cache,
                cache_mode=cache_mode,
                ttl_seconds=POOL_CACHE_TTL_SECONDS,
                cache_status=cache_status,
                probe=probe,
            )
            read_error = None
        except TransportUnavailable as exc:
            return [], (f"GraphQL indisponible ({exc.graphql}), REST egalement "
                        f"indisponible ({exc.rest})")
        if _pass_snapshot_enabled():
            _repair_cache()["pool"] = {"fetched_at": time.time(),
                                       "issues": copy.deepcopy(raw)}
            # Persistance IMMEDIATE : `fetch_pool` tourne apres le flush de
            # `red_backlog`, et les sorties `--json`/`--belt` rendent la main
            # sans repasser par la fin de `main`. Sans cet appel, l'entree
            # `pool` d'une passe n'atteint jamais le disque.
            _flush_repair_snapshot()
    if len(raw) >= POOL_FETCH_LIMIT:
        # Signature de la troncature : on a recu exactement ce qu'on a demande.
        # Le tirage reste possible et se poursuit -- bloquer la lane serait pire
        # que la biaiser (R4 : jamais sanctionner l'idle). Mais il est desormais
        # biaise VERS LE RECENT, et le dire est la seule chose qui empeche de
        # lire son resultat comme une couverture du pool.
        print(
            f"[POOL TRONQUE] {len(raw)} issues rendues pour un plafond de "
            f"{POOL_FETCH_LIMIT} : le pool est probablement plus grand. "
            "gh rend les plus RECENTES, donc la traine -- vieux EPICs, sujets "
            "delaisses -- est absente de ce tirage. Le resultat ci-dessous est "
            "biaise vers le recent : relever POOL_FETCH_LIMIT avant de s'en "
            "servir pour conclure quoi que ce soit sur la couverture.",
            file=sys.stderr,
        )
    pool = []
    for it in raw:
        labels = [lb["name"] for lb in it.get("labels", [])]
        title = it["title"]
        is_umbrella = is_umbrella_classification(title, labels)
        body = it.get("body") or ""
        # #24516 -- le corps est aussi la source qui fait foi pour le GEL
        # (regle A) : on le met en cache ici, pour que le filtre de gel le
        # lise sans requete (le pool le paie deja).
        _POOL_BODIES[it["number"]] = body
        # #13972 : le genre que l'AUTEUR de l'issue a declare dans le body
        # (`Grain: TIER/GENRE -- lane ...`) prime sur l'inference du titre.
        # Mesure du 2026-09-01 (lane ai-01) : `infer_genre` declarait
        # `notebook-python` pour des issues `[consolidation] notebook_tools/`
        # dont le body dit noir sur blanc `Grain: MED/docs` -- le META etait
        # servi sous restriction CONTENU.
        declared_genre = authoritative_genre(body)
        pool.append({
            "number": it["number"],
            "title": title,
            "labels": labels,
            "created_at": it["createdAt"],
            "age": age_days(it["createdAt"]),
            "idle": age_days(it["updatedAt"]),
            # Placeholder pour le geste 3 #18203 : sera ecrase juste apres le
            # `last_delivery_per_issue` (en jours depuis la derniere PR
            # mergée qui cite l'issue, ou `age` si aucune livraison dans la
            # fenetre). Le `idle` ci-dessus reste utilise par les filtres
            # `--min-idle-days` / `--max-idle-days` : un garde se justifie,
            # l'autre non, et le facteur de poids ne doit pas les entrainer.
            "idle_since_delivery": age_days(it["updatedAt"]),
            "updated_at": it["updatedAt"],
            "genre": declared_genre if declared_genre else infer_genre(title, labels),
            # Le genre est-il **soutenu** (declare par l'auteur, ou une regle
            # de titre a matche), ou est-ce le repli `docs` de `infer_genre` ?
            # Cf `genre_signal_present` : le repli ne vaut pas un verdict META.
            "genre_confident": bool(declared_genre) or genre_signal_present(title, labels),
            "body": body,
            "parent": parent_issue(body),
            "polarity": polarity(title, body),
            "klass": (
                "delivered" if "candidate-delivered" in labels
                else "umbrella" if is_umbrella
                else "grain"
            ),
        })
    return pool, read_error


# Fenetre d'affluence : la MEME que celle du cap de veine (`vein_cap`, par
# lane et par jour). Le cap est aveugle a la flotte -- il ne voit qu'une lane a
# la fois -- alors que la concentration observee vient surtout de plusieurs
# lanes restant CHACUNE sous son cap. Mesure du 2026-08-23 sur 308 PRs mergees
# en 3 jours : #11601 a recu 22 PRs reparties sur 8 cellules (lane x jour), et
# 6 de ces 8 cellules etaient DANS les clous. Aucun garde ne pouvait le voir.
VISITS_WINDOW_DAYS = 1

# Champs demandes pour compter les visites : `cited_issues` ne lit que le corps
# et le titre, le tri ne lit que `mergedAt`. `files` n'est PAS demande ici --
# c'est le champ le plus cher, et le compteur de visites n'en fait rien (#19209,
# ou le jeu de champs est mesure : 111 s pour le corpus de 90 j sans `files`).
VISITS_FIELDS = "number,title,body,mergedAt"
# Echelle de l'amortissement. Diviseur = 1 + log2(1 + vus / VISITS_SCALE) :
# 0 vu -> intact, 4 vus -> poids /2, 10 vus -> /2.6, 22 vus -> /3.1. Doux a 1
# vu (/1.3 : une PR du jour sur un sujet est du travail normal, pas une veine),
# mordant en tete de distribution -- qui est exactement la ou le desequilibre
# se trouve.
VISITS_SCALE = 4.0

# --- Affluence LONGUE (#16625, mandat user 2026-09-18) ---------------------
# Le compteur ci-dessus est anti-collision INTRA-JOURNEE : il retombe a zero
# des que la flotte ralentit 12 h (nuit, week-end, arret de credits) et rend
# son poids plein au sujet frequente -- le contre-exemple explicite de
# #16625. La grandeur manquante (diagnostic ai-01 2026-09-18) est le compte
# CUMULE de PRs mergees citant l'issue sur une fenetre LONGUE : les deux
# mesurent des choses differentes et coexistent.
# Dimensionnement mesure le 2026-09-18 sur le pool ouvert (2921 PRs mergees
# / 30 j, 3518 citations d'issues) : mediane du pool = 1, q75 = 0, 29 % a
# zero -- tete : #13410 = 83, #11601 = 73, puis 37, 27, 27. A l'echelle 16 :
# mediane -> /1.09 (intouchable), 16 vus -> /2.0, 83 vus -> /3.6. La tete
# seule est mordue ; le fond du pool ne sait pas que le facteur existe.
LONG_VISITS_WINDOW_DAYS = 30
LONG_VISITS_SCALE = 16.0
# Seuil du signal PARKING rendu dans la sortie : a 12 PRs mergees / 30 j (une
# tous les 2,5 j), un sujet n'est plus un grain delaisse que le tirage doit
# remonter mais une veine deja ouverte. La mesure #16625 montre que la
# monoculture ne venait PAS du tirage (P(#13410) ~ 0 sur 3000 rejeux du
# moteur pondere) mais de provisions et d'auto-alimentation de sweeps AUTOUR
# du picker : le signal doit donc etre VISIBLE la ou le choix se fait, pour
# la lane qui lit le tirage et le coordinateur qui provisionne.
PARKING_SIGNAL_THRESHOLD = 12


def fetch_visits(
    days: int = VISITS_WINDOW_DAYS,
    *,
    cache_name: str = "visits",
    cache: PayloadCache | None = None,
    cache_mode: str = "off",
    cache_status: dict[str, dict[str, Any]] | None = None,
) -> tuple[dict[int, int], str | None]:
    """Combien de PRs mergees par LA FLOTTE citent chaque issue sur la fenetre.

    Rend ``(compteur, erreur)``. En cas d'echec, le compteur est vide **et**
    l'erreur est non nulle : l'appelant doit dire que l'affluence n'a pas ete
    mesuree plutot que de laisser un zero d'absence de mesure se lire comme un
    zero d'affluence.

    Le filtre de date est **serveur** (`--search "merged:>=..."`), et ce n'est
    pas un detail de style. ``gh pr list --state merged --limit N`` trie par
    date de **creation** decroissante : couper a N puis filtrer sur ``mergedAt``
    cote client laisse tomber toute PR creee avant la coupe mais mergee dans la
    fenetre. Mesure du 2026-08-23 sur la meme fenetre de 24 h : 101 PRs pechees
    ainsi contre 181 reelles -- **44 % de la population absente**, et 3 des
    "ratages d'attribution" que je poursuivais n'etaient que des PRs jamais
    pechees. Cle de tri != cle de filtre est un faux silencieux.
    """
    cutoff = NOW - dt.timedelta(days=days)
    identity = [
        "gh", "pr", "list", "--repo", REPO, "--state", "merged",
        "--limit", "400", "--window-days", str(days),
        "--json", "number,title,body,mergedAt",
    ]

    def fetch_raw() -> list[dict]:
        # Tranches de dates, comme `series_saturation.fetch_merged` (#19209) :
        # l'unique `--search` plafonne, et la troncature emporte les livraisons
        # les plus ANCIENNES -- donc les visites qu'une fenetre de 30 j existe
        # pour compter. Une tranche indecoupable LEVE : jamais un compteur
        # partiel presente comme complet.
        return fetch_merged_window(
            since=cutoff.date().isoformat(),
            fields=VISITS_FIELDS,
            today=NOW.date(),
        )

    try:
        prs = _cached_payload(
            cache_name,
            identity,
            fetch_raw,
            cache=cache,
            cache_mode=cache_mode,
            ttl_seconds=VISITS_CACHE_TTL_SECONDS,
            cache_status=cache_status,
        )
    except (subprocess.CalledProcessError, json.JSONDecodeError,
            subprocess.TimeoutExpired, OSError, RuntimeError) as exc:
        # `RuntimeError` : une tranche indecoupable refuse de rendre un corpus
        # partiel. On rend un compteur VIDE + l'erreur -- l'appelant doit dire
        # que l'affluence n'a pas ete mesuree, jamais laisser un zero de mesure
        # se lire comme un zero d'affluence (#19209).
        return {}, f"{type(exc).__name__}: {exc}"

    cache_entry = (cache_status or {}).get(cache_name) or {}
    cache_err = None
    if cache_entry.get("status") == "stale":
        cache_err = "cache stale apres echec du refresh: " + str(
            cache_entry.get("error") or "erreur inconnue"
        )

    if cache_entry.get("status") in {"hit", "stale"}:
        prs = [
            pr for pr in prs
            if pr.get("mergedAt")
            and dt.datetime.fromisoformat(
                pr["mergedAt"].replace("Z", "+00:00")
            ) >= cutoff
        ]
    counts: dict[int, int] = {}
    for pr in prs:
        for key in cited_issues(pr):
            counts[key] = counts.get(key, 0) + 1
    return counts, cache_err



# --- Admission : le tirage CLASSE, ce garde ADMET -------------------------
# Mesure du 2026-08-29 qui fonde ce garde. Le tirage place deja 62 % de sa
# masse au-dela de 7 jours et sous-pondere les issues du jour a 0.39x -- son
# classement n'est PAS le defaut. Mais sur 112 issues travaillees en 48 h,
# 70 avaient moins de 24 h (63 %), la ou le tirage n'en voulait que 3.9 % :
# un ecart de 16x, que le bruit d'echantillonnage n'explique pas. Le travail
# n'arrive donc pas par le tirage -- il arrive par le steering et l'auto-pick,
# deux chemins qu'aucune ponderation ne touche.
#
# D'ou la forme : un GARDE, pas un poids. Un poids se fait battre par la
# population et par le steer ; un refus s'applique quel que soit le chemin de
# selection. C'est ce que "revois completement l'organe de pick" demandait --
# pas de mieux classer, mais de cesser d'etre un simple conseil de classement.
DWELL_HOURS_DEFAULT = 24.0
URN_NAMES = {"grain", "umbrella", "delivered"}

# #15069 (mandat user 2026-09-07) : l'urne `delivered` prescrit une
# FERMETURE d'issue, et fermer comme merger remontent au coordinateur ;
# la verification pre-fermeture se delegue a l'adjoint, jamais aux
# workers. Avant ce garde, la fermeture etait tiree au sort par le
# picker : 21 des 120 fermetures mesurees (2026-08-28..09-07) venaient
# de lanes CoursIA-2 (MiniMax) servies par cette urne -- non par
# indiscipline, mais par conformite a une regle contradictoire.
# Le porte sur la LANE, pas sur le modele : le picker ne connait pas le
# moteur qui l'appelle. Liste explicite et courte, par conception.
# `myia-ai-01:CoursIA-2` n'y figure plus depuis le 2026-09-30 : ce nom
# designait le second dashboard du coordinateur ; il porte desormais une
# lane WORKER (clone `D:/CoursIA-2`, MiniMax), qui ne ferme rien.
DELIVERED_URN_LANES = frozenset({
    "myia-ai-01:CoursIA",       # coordinateur
    "myia-po-2025:CoursIA-2",   # adjoint (preflight #13605, #13883)
    # Secretariat (Q167 b, mandat user 2026-09-07 valide le 2026-11-05,
    # issue #24884) : le secretaire ferme les issues livrees. Il ne leve
    # PAS le gel d'une EPIC -- voir `FROZEN_UNFROZEN_LANES` plus bas, qui
    # reste un sous-ensemble de cette liste.
    "myia-po-2028:CoursIA-3",
})


def delivered_urn_allowed(lane: str | None) -> bool:
    """La lane peut-elle se voir servir l'urne `delivered` ? (#15069)"""
    return lane in DELIVERED_URN_LANES


def apply_delivered_urn_gate(lane, urns_arg, urns_default, selected_urns):
    """#15069 : l'urne `delivered` prescrit une fermeture -- une lane
    worker ne la recoit jamais.

    Retourne (urns_effectives, avis_ou_none). Leve ``ValueError`` quand
    une lane worker demande l'urne EXPLICITEMENT : la demande explicite
    porte l'intention de fermer, c'est un refus ; la simple presence via
    le defaut est retiree avec un avis (le defaut ne doit pas faire
    echouer chaque worker a chaque tirage).
    """
    if "delivered" not in selected_urns or delivered_urn_allowed(lane):
        return selected_urns, None
    if urns_arg != urns_default:
        raise ValueError(
            "urne 'delivered' reservee aux lanes habilitees ("
            + ", ".join(sorted(DELIVERED_URN_LANES))
            + ") -- mandat user 2026-09-07 (#15069) : fermer et merger "
            "remontent au coordinateur. Une lane worker qui rencontre "
            "une candidate-delivered poste [INFO] candidate-delivered "
            "avec sa preuve et rend la main."
        )
    urns = set(selected_urns)
    urns.discard("delivered")
    return urns, ("(urne 'delivered' retiree du tirage : reservee au "
                  "coordinateur/adjoint -- #15069 ; une lane worker poste "
                  "[INFO] candidate-delivered avec preuve et rend la main)")


# --- Signal de livraison : ne jamais servir un grain deja livre ------------
#
# Mesure du 2026-09-12 (escalade de la lane myia-po-2023:CoursIA-2,
# `msg-20260912T174921-p9mfe0`) : 18 grains dont le travail etait DEJA livre
# ont ete servis a une seule lane en 2 cycles. La lane a du les refuter au
# lieu de produire, et restait a `R1 NOT HELD` pour la 9e fois. Le picker
# savait classer le LABEL `candidate-delivered` (klass `delivered`, urne
# reservee #15069) mais etait AVEUGLE au COMMENTAIRE `[INFO]
# candidate-delivered` -- le marqueur que le protocole demande pourtant
# nommement a une lane worker de poster en rendant la main.
#
# Les deux surfaces ne se recouvrent PAS. Mesure sur le pool ouvert du
# 2026-09-12 (339 issues) : 59 portent le label, 60 portent le marqueur en
# commentaire, 54 ne portent QUE le commentaire. Le corpus reellement expose
# est donc majoritairement celui que le label ne voit pas.
#
# Deux couts, deux chemins : le label est deja dans le payload du pool (une
# seule requete `gh issue list --json labels` pour tout le pool, zero appel
# supplementaire) ; le commentaire coute une requete par issue, et n'est donc
# sonde que sur les candidats TIRES -- jamais un balayage du pool. La meme
# borne que `recent_delivery`.
DELIVERED_LABEL = "candidate-delivered"
# Cause nommee de l'exclusion par LABEL (#24461). Elle commence par
# "LIVRAISON :" pour etre rendue par `print_delivered_signal_report`, qui
# distingue le filtre recent (hors budget) du signal de livraison.
_DELIVERED_LABEL_CAUSE = (
    "LIVRAISON : label `candidate-delivered` pose -- issue reservee au "
    "coordinateur/adjoint (urne `delivered`, #15069) ; exclusion lue dans le "
    "payload du pool, sans sonde par issue (#24461).")
DELIVERED_COMMENT_MARKER = "[INFO] candidate-delivered"
# Plafond dur de sondes par tirage : la boucle de remplacement d'une urne peut
# en theorie la parcourir entiere, et une urne de 167 grains ne doit pas
# produire 167 requetes.
DELIVERED_SIGNAL_MAX_PROBES = 16
# Sentinelle rendue par une sonde qui n'a PAS ete tentee (plafond atteint).
# Distincte de ``None`` : les deux sont fail-OPEN, mais l'une est un echec de
# lecture et l'autre une economie voulue -- les confondre ferait afficher
# << lecture en echec >> sur des candidats jamais interroges.
DELIVERED_SIGNAL_UNPROBED = object()

# #19768 : marqueur de livraison recent -- ce qui distingue la CLOTURE
# explicite (livree, claim libere, gel coordinateur) du marqueur
# historique `[INFO] candidate-delivered`. La sonde pleine (`has_delivered_
# signal`) lit TOUS les commentaires pour trouver ce marqueur ; ce
# marqueur recent est volontairement plus etroit (un seul en-tete du
# DERNIER commentaire) pour servir de **filtre bon marche AVANT la sonde
# pleine** : il ecarte le candidat sans consommer une des
# `DELIVERED_SIGNAL_MAX_PROBES` unites de budget. La doctrine : un
# travail clot recemment ne doit pas etre servi a une lane en cycle
# suivant, peu importe que la sonde pleine soit epuisee.
#
# Formes reconnues (ancrage debut de ligne, comme `_DELIVERED_MARKER_RE`,
# pour eviter les mentions incidentes) :
#   - `[DELIVERED]` : cloture explicite du travail
#   - `[FROZEN]`    : gel coordinateur (decision explicite)
#   - `[INFO] candidate-delivered` : la forme par laquelle une lane WORKER
#     rend la main au coordinateur (#15069/#19295). Mesure fondatrice du
#     2026-10-17 : #10643 servie 3 fois en 3 cycles (2 fois par cette lane,
#     1 fois par po-2024) alors que chaque service posait ce marqueur en
#     DERNIER commentaire -- la fenetre de sonde de tete (bulk 8 issues +
#     extension 36) ne l'atteignait jamais (des dizaines d'issues jamais
#     servies la precedent au tri), donc son stamp de visite n'etait pas
#     pose, et la sonde pleine (budgete, 16) non plus. Reconnue ici par la
#     MEME grammaire que la sonde pleine (`_DELIVERED_MARKER_RE`), pas une
#     regex nouvelle : ce filtre ne fait qu'avancer la meme decision.
# Les majuscules sont preservees -- c'est un en-tete, pas une
# mention de prose. Pas de `\b` apres `]` : `]` n'est pas un caractere
# de mot, donc `\b` n'a pas de frontiere a valider entre `]` et un
# espace, et la regex ne matcherait jamais `[DELIVERED] lane X`.
# On accepte un separateur blanc, deux-points, ou fin de ligne.
#
# #21721 : `[RELEASED]` N'EST PAS une forme de cloture pour ce filtre. Le
# marqueur a deux sens dans la flotte, et le protocole du tapis les
# distingue explicitement :
#   - `[DELIVERED]` / `[FROZEN]` : l'item est clos ou gele -> il ne doit
#     plus etre servi ;
#   - `[RELEASED]` : la lane REND LA MAIN. Sur une BARRIERE reelle
#     (GPU-only, vision-only), l'item redevient serviable par la flotte --
#     « un candidat ne se saute que pour une barriere reelle [...] et
#     l'issue sautee reste en tete pour le tirage suivant ». L'ecarter
#     definitivement du tapis, c'est donc perdre le grain, pas le servir.
#
# Mesure fondatrice (2026-10-21, `myia-po-2028:CoursIA-2`, issue #21721) :
# sur le pool ouvert, 31 items portent un en-tete `[RELEASED]` en DERNIER
# commentaire, et **0** d'entre eux portent un motif de couverture
# d'acceptance -- l'exclusion etait donc injuste pour les 31. Aucun n'a ete
# rejoue par la flotte depuis leur `[RELEASED]`.
#
# Le cas « `[RELEASED] ... acceptance deja couverte » (une livraison) n'est
# PAS traite ici : il appartient a la SONDE PLEINE, qui lit tous les
# commentaires et sait distinguer une main rendue sur une barriere d'une
# main rendue parce que le travail est deja fait (#21720). Ce filtre ne fait
# qu'avancer la meme decision qu'elle -- il n'en invente aucune. Consequence
# de composition : les deux PRs sont independantes et se completent dans
# l'ordre de merge que donne le coordinateur.
_RECENT_DELIVERY_MARKER_RE = re.compile(
    r"^\s*(?:#{1,6}\s*)?\[(?:DELIVERED|FROZEN)\](?=\s|:|$)",
    re.MULTILINE,
)

# --- GEL (#24516) -- la grammaire tranchee par le coordinateur le 2026-11-03 ---
#
# Un gel est une **decision**, pas une propriete de position. Deux sources,
# dans cet ordre d'autorite :
#
#   * **(A) le BODY fait foi** : le gel vit dans le corps de l'issue, sur une
#     ligne canonique `[FROZEN] <motif court> -- <autorite>`. Le degel
#     consiste a **RETIRER cette ligne** : c'est un geste du coordinateur,
#     visible, et il ne laisse aucun etat cache derriere lui. Aucun
#     commentaire ne leve un gel de body.
#   * **(B) le FIL est le filet** des gels deja poses en commentaire : un
#     en-tete `[FROZEN]` dans N'IMPORTE QUEL commentaire du fil -- et non
#     seulement le dernier -- gele l'item. C'est une passerelle : ces gels
#     migrent vers le body.
#
# Un `[RELEASED]` ne leve **aucun** gel : c'est un acquiescement de lane
# (« je confirme la barriere »), pas la levee d'une decision du coordinateur.
# C'est exactement le defaut mesure sur #19309 (43 commentaires, 37
# `[RELEASED]` pour un seul gel) : le filtre lisait l'acquiescement comme
# une reouverture.
_FROZEN_HEADER_RE = re.compile(
    r"^\s*(?:#{1,6}\s*)?\[FROZEN\](?=\s|:|$)",
    re.MULTILINE,
)

#: Trace de degel. Sur un gel de BODY elle ne fait **pas** foi (seul le
#: retrait de la ligne du body leve ce gel). Sur un gel pose en COMMENTAIRE
#: elle est la seule sortie : sans elle, le filet serait un gel eternel.
_UNFROZEN_HEADER_RE = re.compile(
    r"^\s*(?:#{1,6}\s*)?\[UNFROZEN\](?=\s|:|$)",
    re.MULTILINE,
)

#: Lanes habilitees a **fermer** un gel pose en COMMENTAIRE (regle B).
#:
#: Meme modele que `DELIVERED_URN_LANES` : le login GitHub est **partage**
#: (`jsboige`), donc l'autorite ne peut pas se lire dans l'AUTEUR du
#: commentaire -- elle se lit dans la LANE DECLAREE dans le marqueur. Un
#: tiers qui ecrit `[UNFROZEN]` sous le login partage ne leve rien.
#:
#: Coordinateur, 2026-11-04 (dispatch c2764, point 2).
#:
#: L'autorite de **lever un gel** est un **sous-ensemble** de l'autorite de
#: **fermer une issue livree** (`DELIVERED_URN_LANES`) : on peut fermer ce
#: que l'on peut aussi bloquer, pas l'inverse. Le secretaire
#: (`myia-po-2028:CoursIA-3`, Q167 b) ferme ; le gel d'une EPIC reste au
#: coordinateur (#24884, point 3).
FROZEN_UNFROZEN_LANES = frozenset({
    "myia-ai-01:CoursIA",       # coordinateur
    "myia-po-2025:CoursIA-2",   # adjoint titulaire
})

#: La lane declaree dans un marqueur : `lane <machine>:<workspace>`.
_LANE_IN_MARKER_RE = re.compile(
    r"\blane\s+([A-Za-z0-9_.-]+:[A-Za-z0-9_.-]+)",
    re.IGNORECASE,
)


def _declared_lane(text: str) -> str | None:
    """La lane declaree dans un marqueur (``lane <machine>:<workspace>``)."""
    match = _LANE_IN_MARKER_RE.search(text)
    return match.group(1) if match else None


def unfrozen_allowed(lane: str | None) -> bool:
    """Cette lane a-t-elle le droit de fermer un gel de commentaire ?"""
    return lane in FROZEN_UNFROZEN_LANES


#: Code **documente** un marqueur, il ne le **pose** pas. Un corps qui
#: explique la grammaire en recopiant la ligne canonique dans une fence
#: gelerait l'issue qui le decrit -- c'est le meme defaut que le corps qui
#: *parle* du gel en prose, et la regle A l'evite deja ("la ligne canonique
#: commence la ligne"). La fence est le deuxieme chemin par lequel la
#: ligne canonique peut se trouver en tete de ligne.
#:
#: Le tri des fences avant test des marqueurs est un invariant deja present
#: dans le foyer : le garde jumelle `pr-negation-autoclose.yml`
#: (roo-extensions, #3626) stripe fences et code-spans avant de tester ses
#: marqueurs, pour exactement cette raison. Mesure : revue Hermes du
#: 2026-11-03 sur #24523 (angle mort de documentation signale, non
#: bloquant).
_strip_code = delivery_grammar.strip_code

# #21436 (suite de #22057) -- le mur de temps du tapis n'etait verifie
# qu'ENTRE deux sondes : une sonde DEMARREE juste avant l'echeance consommait encore tout
# son timeout (`check_claims` : 60 s pour un numero, 70 s en batch ;
# `has_recent_delivery_marker` : 30 s), donc le budget n'etait pas une borne
# superieure mais une esperance. Mesure du 24/10 sur ce siege
# (`--belt-time-budget 90`, 78 s restants a l'entree de la boucle) : le run
# rendait la main au-dela de 200 s, et quatre runs consecutifs ont expire en
# 124 sans jamais servir de grain. L'echeance est publiee ici, et les deux
# sondes lentes la lisent pour CLAMPER leur propre timeout : une sonde ne
# peut plus depasser le mur de plus d'un timeout -- PAR APPEL, pas par phase.
# Le plancher de 0,5 s de `_clamp_timeout` fait payer 0,5 s a chaque appel
# emis APRES l'echeance (repli unitaire de `check_claims` hors fenetre,
# boucle de selection), donc la borne par phase est « n_appels restants
# x 0,5 s », pas « n_sondes x 0 » (#23340 point 3).
_BELT_DEADLINE: list[float | None] = [None]
# `--red-budget` starts at command entry and caps every later phase. The belt
# deadline remains the phase-local clock; both share `_BELT_DEADLINE` so all
# existing timeout consumers observe the tighter of the two.
_COMMAND_DEADLINE: list[float | None] = [None]

# #25449 -- plafond PROPRE de la phase d'amont (chargement du pool).
#
# Le mur de temps du `--belt` est le budget de la BOUCLE de sondage : c'est
# ce que l'aide de `--belt-time-budget` annonce depuis #21436. Il s'arme
# donc a l'ENTREE de la boucle, et les phases d'amont ne le consomment
# plus. Elles gardent leur PROPRE plafond -- sans lui, un pool lent
# rendrait le run non borne, et l'entree de boucle ne pourrait plus
# distinguer « le pool a ete lent » de « le budget de boucle est deja
# consomme ».
#
# Mesures (#25449) : chargement du pool + amorce = 258-648 s sur ai-01
# (#22500), 175,8 s sur ce siege. 900 s couvre le pire releve avec une
# marge, et reste sous la cadence du cron de lane (30 min).
BELT_POOL_CEILING_S = 900.0

# #25449 -- etat de la boucle, pour que l'echec rapide puisse NOMMER la
# phase qui a consume le budget : budget de boucle (arme a son entree),
# phase en cours, et duree mesuree des phases pre-tapis horodatees.
_BELT_LOOP_BUDGET: list[float | None] = [None]
_BELT_PHASE_LABEL: list[str] = ["preparation du tapis (export, reparation, pool)"]
_BELT_PHASE_SPAN_START: list[float | None] = [None]
_BELT_PHASE_SPAN_TOTAL: list[float] = [0.0]
# #25449 correctif 4 -- duree MESUREE du chargement du pool. Sans elle, le
# reliquat du budget (apres reparation) etait nomme « chargement du pool »,
# alors qu'il couvre aussi l'export du tableau et l'ardoise de lane : le
# diagnostic pouvait envoyer une lane optimiser le pool alors que le temps
# etait parti ailleurs (relit par Hermes sur la tete `659641f`).
_BELT_POOL_SPAN: list[float | None] = [None]


def _clamp_timeout(default: float) -> float:
    """Timeout effectif d'une sonde reseau : le plus petit des deux.

    Sans echeance publiee (``_BELT_DEADLINE[0] is None``), rend ``default``
    tel quel : les appels hors tapis gardent leur comportement d'avant. Avec
    une echeance, rend le RESTE a courir, borne par ``default`` et par un
    plancher de 0,5 s -- un timeout nul n'annulerait pas la requete, il la
    rendrait juste impossible a distinguer d'une panne reseau.
    """
    deadline = _BELT_DEADLINE[0]
    if deadline is None:
        return default
    return max(0.5, min(float(default), deadline - time.monotonic()))


def _import_nits_organ():
    """L'organe B.0 (`check_unaddressed_nits`), ou None s'il est illisible.

    Import tardif volontaire, comme dans `_nits_blocking_entries` : le picker
    reste utilisable meme si l'organe a disparu. Ici l'echec n'est pas une
    panne a signaler, c'est « pas de budget a preter » -- le comportement
    d'avant la #21436.
    """
    try:
        sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
        import check_unaddressed_nits as nits  # noqa: PLC0415 - import tardif volontaire

        return nits
    except Exception:  # noqa: BLE001 - organe absent : rien a preter
        return None


def _publish_phase_deadline(seconds: float | None) -> tuple:
    """Publie une echeance pour une phase PRE-tapis, et prete son reste aux nits.

    #21436 -- le mur du tapis ne couvrait que la boucle de tirage. La phase de
    reparation qui la precede (`red_backlog` : evaluation B.0 des PRs ouvertes
    de la lane) a ete mesuree a **172,7 s a elle seule** sur ce siege le 24/10
    (792 PRs de record de lane, 3 triggers) : plus que le budget du tapis
    entier. Tout run rendait donc la main au-dela de 260 s avant meme que la
    boucle ne demarre, et quatre runs consecutifs ont expire en 124 sans servir
    un grain.

    Deux leviers, tous deux balises par la meme echeance :

    - `_BELT_DEADLINE`, lu par `_clamp_timeout` : les sondes de la phase
      (dont `fetch_pr_states`, appele par `unattributed_blocked_prs`) clampe
      leur timeout au reste a courir, au lieu de leur defaut de 90 s ;
    - `NITS_PASS_BUDGET_S` de l'organe : son budget de passe est de 300 s par
      defaut, arme paresseusement au premier `gh_json`. Le preter borne la
      passe a la phase au lieu de la laisser courir au-dela. `_NITS_PASS_DEADLINE`
      est remis a None pour que la passe DEMARRE ici (il est idempotent a
      l'armement, donc sans cette remise a zero il heriterait d'une deadline
      armee par un appelant precedent).

    L'organe rend alors les PRs non atteintes ABSENTES (`budget_exhausted`,
    semantique #18829 : absente = non evaluee, jamais « evaluee claire »), que
    `_nits_blocking_entries` propage en None -- donc aucun 0 autoritaire n'est
    fabrique, et la file de reparation dit « non mesuree » au lieu de mentir.

    ``seconds`` None ou <= 0 : aucun bornage (comportement d'avant). Rend un
    jeton a passer a `_restore_phase_deadline`.
    """
    previous_belt = _BELT_DEADLINE[0]
    nits = _import_nits_organ()
    previous_nits = None
    if nits is not None:
        previous_nits = (getattr(nits, "NITS_PASS_BUDGET_S", None),
                         getattr(nits, "_NITS_PASS_DEADLINE", None))
    if not seconds or float(seconds) <= 0:
        return (previous_belt, nits, previous_nits)
    # #25449 -- la phase est HORODATEE : quand le plafond d'amont est
    # depasse, l'echec rapide doit pouvoir nommer la phase qui a consomme le
    # budget, et pas seulement dire « le plafond est passe ». La duree
    # mesuree sert aussi a attribuer le depassement (reparation vs pool).
    _BELT_PHASE_SPAN_START[0] = time.monotonic()
    _BELT_PHASE_LABEL[0] = "reparation (file red_backlog)"
    candidate = time.monotonic() + float(seconds)
    # #23090 : une phase ne peut que RETRECIR le mur du run, jamais l'etendre.
    # Sans ce `min`, chaque phase armee pendant un `--belt` repousserait
    # l'echeance du run -- `red_backlog` a `--red-budget 300` rendrait 300 s
    # de sursis a un run dont le budget est deja largement entame.
    existing = _BELT_DEADLINE[0]
    _BELT_DEADLINE[0] = candidate if existing is None else min(existing, candidate)
    if previous_nits is not None and previous_nits[0] is not None:
        nits_budget = float(seconds)
        if _BELT_DEADLINE[0] is not None:
            remaining = max(0.5, _BELT_DEADLINE[0] - time.monotonic())
            nits_budget = min(nits_budget, remaining)
        nits.NITS_PASS_BUDGET_S = nits_budget
        nits._NITS_PASS_DEADLINE = None  # la passe commence ici (cf. docstring)
    return (previous_belt, nits, previous_nits)


def _arm_belt_run_clock(seconds: float | None) -> float | None:
    """Arme le plafond de la PHASE D'AMONT et memorise le budget de boucle.

    #23090 -- l'echeance etait publiee dans la branche `--belt`, donc APRES
    `fetch_pool` (chargement du pool : 258-648 s mesures sur ai-01, #22500),
    apres l'ardoise de lane et apres la file de reparation. Une lane qui passe
    `--belt-time-budget 900` croyait borner son run ; elle bornait ses deux
    derniers tiers. Mesure sur ce siege (po-2025, clone superficiel) : un run
    de cycle rend la main apres **plus de 40 min**, ou pas du tout.

    Armer tot ne suffit pas seul : les phases d'amont publient leur propre
    echeance via `_publish_phase_deadline`, qui ne peut desormais que
    RETRECIR la fenetre (cf. le `min` qu'elle pose) -- sinon une phase armee
    a `--red-budget 300` repousserait le mur du run a chaque appel.

    #25449 -- ce mur n'est PAS le mur de la BOUCLE. L'aide de
    `--belt-time-budget` annonce un budget « en SECONDES pour la BOUCLE de
    sondage », mais il etait mesure depuis le DEBUT DU RUN : le chargement du
    pool (258-648 s) le consumait entierement, et la boucle entrait avec 0 s.
    Elle ecartait alors TOUS ses candidats comme si un filtre l'avait
    decide (run B de #25449 : budget 600 s, boucle entree a 511 s
    restantes, meme issue).

    Desormais cette fonction arme le PLAFOND PROPRE de la phase d'amont (le
    chargement du pool, `BELT_POOL_CEILING_S`) et MEMORISE le budget de
    boucle, qui sera arme a l'ENTREE de la boucle (cf. `_belt_loop_entry`).
    Le run reste borne et fail-CLOSED, et le depassement du plafond est
    detecte et NOMME, au lieu d'etre improvise par une boucle a vide.
    """
    t0 = time.monotonic()
    # #25449 -- le budget de boucle est MEMORISE ici, il n'est pas consomme :
    # il s'arme a l'entree de la boucle, comme l'annonce l'aide de l'option.
    _BELT_LOOP_BUDGET[0] = float(seconds) if seconds and float(seconds) > 0 else None
    # Sans budget : None explicite, comme la branche `--belt` d'avant. Ecrire
    # None plutot que « ne pas toucher » evite qu'une echeance laissee par un
    # appel precedent dans le meme process borne un run qui n'en a pas demande.
    # (`0 desactive le mur` : boucle ET plafond d'amont.)
    pool_deadline = (t0 + _belt_pool_ceiling()
                     if _BELT_LOOP_BUDGET[0] is not None else None)
    command_deadline = _COMMAND_DEADLINE[0]
    if pool_deadline is None:
        _BELT_DEADLINE[0] = command_deadline
    elif command_deadline is None:
        _BELT_DEADLINE[0] = pool_deadline
    else:
        _BELT_DEADLINE[0] = min(pool_deadline, command_deadline)
    _BELT_PHASE_LABEL[0] = "preparation du tapis (export, reparation, pool)"
    # #25449 correctif 3 (relit par Hermes) -- la duree horodatee de la
    # reparation est un etat DU RUN : elle ne doit pas survivre au run.
    # Dans un meme process (les tests, ou un runner qui enchaine plusieurs
    # `main`), le cumul du run precedent etait retranche du run suivant, et
    # l'attribution « mesuree, pas devinee » pouvait designer une phase qui
    # n'avait pas tourne.
    _BELT_PHASE_SPAN_TOTAL[0] = 0.0
    _BELT_PHASE_SPAN_START[0] = None
    _BELT_POOL_SPAN[0] = None
    return t0


def _disarm_belt_run_clock() -> None:
    """Retire l'echeance du tapis sans perdre celle de la commande (#28114)."""
    _BELT_DEADLINE[0] = _COMMAND_DEADLINE[0]
    # #25449 correctif 3 -- la duree horodatee de la reparation est un etat
    # du run : elle disparait avec lui, comme l'echeance.
    _BELT_PHASE_SPAN_TOTAL[0] = 0.0
    _BELT_PHASE_SPAN_START[0] = None
    _BELT_POOL_SPAN[0] = None


def _restore_phase_deadline(token: tuple) -> None:
    """Rend l'etat d'avant `_publish_phase_deadline` (echeance + budget nits)."""
    previous_belt, nits, previous_nits = token
    _BELT_DEADLINE[0] = previous_belt
    # #25449 -- la phase horodatee se clot : sa duree est cumulee, et la
    # phase d'amont qui suit la reparation est le CHARGEMENT DU POOL. C'est
    # elle que l'echec rapide nomme quand c'est elle qui a consume le
    # budget.
    start = _BELT_PHASE_SPAN_START[0]
    if start is not None:
        _BELT_PHASE_SPAN_TOTAL[0] += max(0.0, time.monotonic() - start)
        _BELT_PHASE_SPAN_START[0] = None
    _BELT_PHASE_LABEL[0] = "chargement du pool"
    if nits is not None and previous_nits is not None and previous_nits[0] is not None:
        nits.NITS_PASS_BUDGET_S = previous_nits[0]
        nits._NITS_PASS_DEADLINE = None  # passe suivante : budget rendu, deadline rearmee


def _belt_pool_ceiling() -> float:
    """Plafond PROPRE de la phase d'amont (chargement du pool).

    Lu a chaque appel : une constante module (`BELT_POOL_CEILING_S`) ou
    l'environnement (`PICK_BELT_POOL_CEILING_S`), pour qu'un siege lent
    elargisse le plafond sans patch. Une valeur invalide ou <= 0 : la
    constante.
    """
    raw = os.environ.get("PICK_BELT_POOL_CEILING_S")
    if raw:
        try:
            value = float(raw)
        except ValueError:
            value = 0.0
        if value > 0:
            return value
    return float(BELT_POOL_CEILING_S)


def _belt_pool_overrun(t0: float | None, now: float) -> dict | None:
    """Le plafond de la phase d'amont est-il depasse ? Preuve, ou None.

    #25449 -- le depassement doit etre NOME : la phase qui a consume le
    budget, les secondes mesurees, le plafond. Sans preuve, le run entrait
    dans la boucle avec un budget vide et ecartait 70 candidats comme si un
    filtre l'avait decide -- un echec muet, que rien ne distinguait d'un
    tirage normal.

    L'attribution est MESUREE : la duree horodatee de la reparation est
    retranchee du total, et la phase nommee est celle qui a le plus
    consomme. Hors phase d'amont (le depassement est alors survenu pendant
    une phase du tapis), c'est le nom de la phase en cours qui est dit.
    """
    # #25449 correctif 2 (relit par Hermes sur la tete `659641f`) -- le
    # plafond d'AMONT ne survit pas a l'absence de budget : `0` desactive le
    # mur (boucle ET plafond d'amont), comme l'annonce l'aide de l'option et
    # le corps de la PR. Avant, `_arm_belt_run_clock(0)` laissait un `t0`
    # non nul : le garde de depassement restait arme a plafond plein, et un
    # run volontairement non borne s'arretait en 3 apres le chargement du pool
    # (regression mesuree contre la base : rc 0 -> rc 3).
    if t0 is None or _BELT_LOOP_BUDGET[0] is None:
        return None
    ceiling = _belt_pool_ceiling()
    elapsed = max(0.0, float(now) - float(t0))
    if elapsed <= ceiling:
        return None
    repair = _BELT_PHASE_SPAN_TOTAL[0]
    reste = max(0.0, elapsed - repair)
    label = _BELT_PHASE_LABEL[0]
    if label in ("preparation du tapis (export, reparation, pool)",
                 "chargement du pool", "reparation (file red_backlog)"):
        # Phase d'amont : l'attribution est mesuree, pas devinee.
        # #25449 correctif 4 -- le chargement du POOL est mesure lui aussi :
        # le reliquat du budget couvre l'export du tableau, l'ardoise de lane
        # ET le pool. On compare les deux consommateurs mesures (reparation
        # d'un cote, pool de l'autre) au lieu de nommer le pool par defaut.
        pool_span = _BELT_POOL_SPAN[0]
        if repair > reste:
            phase, phase_s = "reparation (file red_backlog)", repair
        elif pool_span is None:
            # Pool non mesure (appel direct a la fonction) : on garde le nom
            # par defaut, et le message porte les secondes mesurees.
            phase, phase_s = "chargement du pool", reste
        elif pool_span >= reste - pool_span:
            phase, phase_s = "chargement du pool", pool_span
        else:
            phase, phase_s = ("preparation du tapis (export, ardoise)",
                              reste - pool_span)
    else:
        # Phase du tapis en cours : c'est elle qui est nommee.
        phase, phase_s = label, elapsed
    return {
        "phase": phase,
        "phase_s": phase_s,
        "elapsed_s": elapsed,
        "ceiling_s": ceiling,
        "repair_s": repair,
        "message": (
            f"plafond de la phase d'amont depasse : {elapsed:.0f}s consommees "
            f"> plafond {ceiling:.0f}s -- phase qui a consume le budget : "
            f"'{phase}' ({phase_s:.0f}s ; reparation {repair:.0f}s). Le run "
            f"s'arrete ici (fail-CLOSED) : la boucle n'est pas entree, ses "
            f"candidats n'ont pas ete ecartes par un filtre, ils n'ont pas "
            f"ete servis."),
    }


def _belt_loop_entry(args, t0: float | None, now: float) -> tuple:
    """Entree de boucle : arme le budget de BOUCLE, detecte le depassement.

    Rend ``(budget, depassement)`` :
    - ``budget`` : le budget de la boucle, arme a SON entree (None si le
      mur est desactive) ;
    - ``depassement`` : None, ou la preuve du depassement du plafond
      d'amont (cf. `_belt_pool_overrun`).

    #25449 -- avant, le budget de boucle etait mesure depuis le debut du
    RUN : le chargement du pool le consumait entierement et la boucle
    entrait avec 0 s. Elle n'etait donc plus bornee par son mur, et le
    fail-CLOSED ecartait tous ses candidats comme si un filtre l'avait
    decide. Le budget s'arme desormais ICI, comme l'aide de
    `--belt-time-budget` l'annonce (« en SECONDES pour la BOUCLE de
    sondage »).
    """
    raw = getattr(args, "belt_time_budget", None)
    budget = float(raw) if raw and float(raw) > 0 else None
    return budget, _belt_pool_overrun(t0, now)


def _belt_emit_overrun(args, overrun: dict) -> None:
    """Publie l'echec rapide du plafond d'amont (message nomme + JSON).

    En mode `--json`, le document porte l'erreur : les consommateurs
    lisent `picks` / `claims` / `withheld`, ils doivent donc y trouver des
    structures, pas une absence de document. Le message nomme reste sur
    stderr, pour qu'il soit lisible meme quand stdout est du JSON.
    """
    message = overrun.get("message", "")
    if getattr(args, "json", False):
        print(message, file=sys.stderr)
        print(json.dumps({
            "mode": "belt",
            "lane": getattr(args, "lane", None),
            "picks": [],
            "claims": {},
            "withheld": [],
            "error": overrun,
        }, ensure_ascii=False, indent=2))
    else:
        print(message)


# --- #22630 : cache de la file de reparation ---------------------------------
#
# Active uniquement par main() : les appels directs historiques (tests et
# autres consommateurs) continuent d'interroger GitHub exactement comme avant.
# Le namespace `repair` est distinct des claims : leur liste complete porte les
# fichiers modifies, tandis que celle-ci porte createdAt/author/isDraft.
_PASS_SNAPSHOT: dict | None = None
#: Arbitrage coordinateur du 2026-10-26 (PR #22684) : cache de CYCLE CRON.
#: Les charges couteuses PAR ELEMENT (etats de PR, verdicts B.0/nits,
#: payloads claims + commentaires) vivent au-dela de la cadence du cron
#: (>= 1800 s) -- ce qui les invalide d'abord est le changement d'`updatedAt`
#: (fingerprint deja implemente et teste : « updatedAt change -> refetch »),
#: le TTL n'est plus que le plafond d'age. Un verdict vieux de 20-30 min ne
#: fait pas de tort au tapis : le claim se reverifie a la source avant toute
#: edition, et le merge relit B.0 a la tete exacte.
PR_STATE_SNAPSHOT_TTL_S = 1800
COMMENT_SNAPSHOT_TTL_S = 1800
#: Index (listes avec `updatedAt`) et enumerations : TTL COURT, car c'est
#: EUX qui detectent qu'un element a bouge -- allonger leur TTL retarderait
#: la detection de mouvement et servirait des fingerprints perimes. Le
#: picker tourne en cycle de 30 min, un TTL court (90-600 s) couvre le
#: rejeu immediat sans jamais servir une liste d'une autre ere. Une issue
#: ouverte entre deux passes doit reapparaitre a la passe suivante.
OPEN_PRS_SNAPSHOT_TTL_S = 600
#: Etat des check-runs (annotations de runs rouges, sonde de main) : HORS du
#: cache long (arbitrage du 2026-10-26) -- un check ne bouge pas l'updatedAt
#: de la PR, son etat ne serait donc jamais invalide par fingerprint. Le
#: tapis ne s'en sert pas pour choisir un grain ; le gate de merge relit a
#: la source. TTL court, aligne sur la cadence des index.
CHECKS_SNAPSHOT_TTL_S = 600
#: Enumeration du pool et des PRs ouvertes : le picker tourne en cycle de
#: 30 min, un TTL court (90-120 s) couvre le rejeu immediat sans jamais servir
#: une liste d'une autre ere. Choisi court EXPRES : une issue ouverte entre
#: deux passes doit reapparaitre a la passe suivante.
POOL_SNAPSHOT_TTL_S = 90
CLAIMS_OPEN_PRS_SNAPSHOT_TTL_S = 120
#: Budgets du cache de transport B.0. Mesure du 2026-10-26 : sans borne, 14
#: PRs ecrivaient **29,6 Mo** (6 Mo pour une seule) et la passe REGRESSAIT
#: (360 s / 242 appels). Un payload au-dela de 64 ko n'est donc pas memoise,
#: et le namespace est plafonne a 4 Mo.
B0_PAYLOAD_MAX_BYTES = 65536
B0_ENTRY_MAX_BYTES = 1048576
B0_SNAPSHOT_MAX_BYTES = 4194304
#: Largeur du fan-out de la passe nits (#21882). Mesure du 2026-10-31 : la
#: passe coute ~7 appels `gh` SERIES par PR (~0,75 s chacun, le demarrage de
#: process Windows domine) -- 62 s pour 6 PRs, 211 s pour les 41 PRs d'une
#: lane chargee. Le mur de temps du tapis (#21436) clampe alors la boucle et
#: les candidats servis au-dela ne sont plus verifies. Le cout est LINEAIRE en
#: nombre de PRs de la lane et les PRs sont independantes entre elles : un
#: pool de threads borne les ramene sous le mur. 6 par defaut : assez pour
#: diviser le cout par ~5-6, pas assez pour jouer avec le rate limit `gh`
#: (l'organe garde par ailleurs son budget de passe `NITS_PASS_BUDGET_S`).
#: Pilotable comme lui : `NITS_PASS_WORKERS=1` force le chemin serie.
NITS_PASS_WORKERS = max(1, int(os.environ.get("NITS_PASS_WORKERS", "6")))

# #22983 -- le decoupage parallele de la phase claims (#21882) est RETIRE :
# il parallelisait des SOUS-PROCESSUS `check_lane_claim.py`. Le tapis
# n'en lance plus (le LECTEUR est importe et alimente par l'instantane).
# `BELT_CLAIMS_WORKERS` et `BELT_CLAIMS_SLICE_MIN` sont supprimes avec.
# Le cache des PRs ouvertes reste -- produit par la PHASE RESEAU du tapis.
_BELT_OPEN_PRS_CACHE: str | None = None


def _gh_snapshot_module():
    """Le module d'instantane, tel que les tests peuvent le remplacer (#22630).

    ``from coordination import gh_snapshot`` resout d'abord l'ATTRIBUT du
    package parent, que ``monkeypatch.setitem(sys.modules, ...)`` ne
    restaure pas : selon l'ordre des fichiers de test d'un worker, ce nom
    peut designer le module reel importe plus tot, et l'instantane injecte
    par un test est ignore -- l'ecriture part alors hors du dossier isole
    (mesure : `KeyError: 'main_probe'` dans `test_gh_snapshot_22630.py`,
    dependant de l'ordre d'execution). ``sys.modules`` est le seam que les
    tests installent ; on le lit donc EN PREMIER, l'import historique reste
    le repli de production.
    """
    module = sys.modules.get("coordination.gh_snapshot")
    if module is not None:
        return module
    from coordination import gh_snapshot
    return gh_snapshot


def _activate_pass_snapshot(repo: str) -> None:
    """Charge le cache de reparation pour UNE invocation de main (#22630).

    Aucune requete n'est faite ici : une entree absente ou perimee sera relue
    par son transport historique, puis persistee apres `red_backlog`.
    """
    global _PASS_SNAPSHOT
    _PASS_SNAPSHOT = None
    if "PYTEST_CURRENT_TEST" in os.environ:
        # Comme pour le payload cache historique : un test de main() ne lit ni
        # n'ecrit l'etat partage de la machine sans le demander explicitement.
        return
    try:
        gh_snapshot = _gh_snapshot_module()
        _PASS_SNAPSHOT = gh_snapshot.load_snapshot(repo)
    except Exception as exc:  # noqa: BLE001 - repli sur le transport historique
        print(f"[22630] instantane de reparation illisible "
              f"({type(exc).__name__}) -- transport historique conserve",
              file=sys.stderr)


def _pass_snapshot_enabled() -> bool:
    return isinstance(globals().get("_PASS_SNAPSHOT"), dict)


def _repair_cache() -> dict:
    if not _pass_snapshot_enabled():
        return {}
    return _PASS_SNAPSHOT.setdefault("repair", {})


def _fresh_entry(entry, ttl_seconds: float) -> bool:
    stamp = entry.get("fetched_at") if isinstance(entry, dict) else None
    return (isinstance(stamp, (int, float)) and not isinstance(stamp, bool)
            and 0 <= time.time() - stamp <= ttl_seconds)


def _open_pr_fingerprint(n: int) -> str | None:
    entry = (_repair_cache().get("open_prs") or {})
    prs = entry.get("prs") if isinstance(entry, dict) else None
    if not isinstance(prs, list):
        return None
    for pr in prs:
        if isinstance(pr, dict) and pr.get("number") == n:
            stamp = pr.get("updatedAt")
            return stamp if isinstance(stamp, str) and stamp else None
    return None


def _repair_cached_result(namespace: str, n: int, fingerprint: str | None):
    if fingerprint is None:
        return None
    entry = (_repair_cache().get(namespace) or {}).get(str(n))
    if not _fresh_entry(entry, PR_STATE_SNAPSHOT_TTL_S):
        return None
    if entry.get("updatedAt") != fingerprint or "value" not in entry:
        return None
    return copy.deepcopy(entry["value"])


def _repair_read_annotation(run_id: int) -> list | None:
    entry = (_repair_cache().get("annotations") or {}).get(str(run_id))
    if not _pass_snapshot_enabled() or not _fresh_entry(
            entry, CHECKS_SNAPSHOT_TTL_S):
        return None
    value = entry.get("value")
    return copy.deepcopy(value) if isinstance(value, list) else None


def _repair_store_annotation(run_id: int, annotations: list) -> None:
    if _pass_snapshot_enabled():
        _repair_cache().setdefault("annotations", {})[str(run_id)] = {
            "fetched_at": time.time(), "value": copy.deepcopy(annotations)}


def _repair_cached_main_probe():
    entry = _repair_cache().get("main_probe")
    if not _pass_snapshot_enabled() or not _fresh_entry(
            entry, CHECKS_SNAPSHOT_TTL_S) or "value" not in entry:
        return None
    value = copy.deepcopy(entry["value"])
    if isinstance(value, dict):
        for key in ("red_keys", "names", "undecided_keys"):
            if key in value and isinstance(value[key], list):
                value[key] = set(value[key])
    return value


def _repair_store_result(namespace: str, n: int, fingerprint: str,
                         value) -> None:
    if not _pass_snapshot_enabled() or not fingerprint:
        return
    entries = _repair_cache().setdefault(namespace, {})
    entry = {"updatedAt": fingerprint, "fetched_at": time.time(),
             "value": copy.deepcopy(value)}
    previous = entries.get(str(n))
    if (_fresh_entry(previous, PR_STATE_SNAPSHOT_TTL_S)
            and previous.get("fetched_at", 0) > entry["fetched_at"]):
        return
    entries[str(n)] = entry


def _open_prs_from_snapshot() -> list[dict] | None:
    entry = _repair_cache().get("open_prs")
    if not _fresh_entry(entry, OPEN_PRS_SNAPSHOT_TTL_S):
        return None
    prs = entry.get("prs")
    if not isinstance(prs, list):
        return None
    return copy.deepcopy(prs)


#: Etat du patch `gh_json` sous fan-out parallel (#21882). L'attribut de
#: module est PARTAGE par tous les threads : l'ancien enter/exit qui
#: patchait/restaurait directement faisait router les appels de l'organe
#: (thread B) par le cache de la PR du thread A -- payloads d'une autre PR,
#: invalidation par un fingerprint etranger. On installe donc UNE fonction
#: de dispatch, comptee en references : chaque thread retrouve son cache
#: par la pile TLS, et le `gh_json` d'origine n'est restaure qu'au retour
#: a profondeur zero (semantique exacte du chemin serie, y compris pour un
#: test qui patcherait `gh_json` lui-meme avant nous).
_B0_TLS = threading.local()
_B0_INSTALL = {"depth": 0, "original": None}
_B0_INSTALL_LOCK = threading.Lock()


def _b0_thread_dispatch(args):
    stack = getattr(_B0_TLS, "stack", None)
    if stack:
        return stack[-1]._cached_call(args)
    original = _B0_INSTALL["original"]
    if original is not None:
        # Thread sans pile active (hors passe nits) pendant qu'une passe
        # tourne ailleurs : passer par le vrai `gh_json`, pas par le notre.
        return original(args)
    raise RuntimeError(
        "dispatch gh_json appele hors install -- pile TLS vide et original absent")


class _B0TransportCache:
    """Sert le transport de l'organe B.0 depuis l'instantane (#22630).

    L'organe `check_unaddressed_nits` lit GitHub par un funnel unique,
    `gh_json(args)` : `pr view`, `commits/<sha>`, `git/trees`,
    `pulls/N/reviews`, `issues/N/timeline` et `reviewThreads`. Mesure du
    2026-10-26 : 51 appels pour 6 PRs, tous rejoues a chaque passe des qu'une
    PR bouge.

    Ici on memoise les **payloads bruts** par `(PR, updatedAt)`, avec la MEME
    invalidation que les etats de PR : une PR qui n'a pas bouge ne se relit
    pas ; des qu'elle bouge, le fingerprint change et tout est relu.

    Ce qui n'est JAMAIS persiste : une levee, une panne, ou un budget epuise.
    Le `with` restaure `gh_json` dans tous les cas ; `store()` n'ecrit que si
    au moins un appel a reellement abouti. La passe suivante reessaie donc
    exactement comme avant.

    Thread-safe (#21882) : le patch de `gh_json` est un dispatch compté en
    references (cf `_B0_INSTALL`), et chaque thread empile SON cache en TLS.
    En entree imbriquee, le cache interieur appelle le `gh_json` d'ORIGINE
    sur ses misses (pas le cache englobant) : pas de detournement de payloads
    d'autrui, pas de recursion.
    """

    def __init__(self, module, n: int, fingerprint: str | None):
        self.module = module
        self.n = n
        self.fingerprint = fingerprint
        self.misses = 0
        self.payloads: dict = {}
        self._original = None

    def __enter__(self):
        if not (_pass_snapshot_enabled() and self.fingerprint):
            return self
        cached = _repair_cached_result("b0", self.n, self.fingerprint)
        self.payloads = cached if isinstance(cached, dict) else {}
        self._original = getattr(self.module, "gh_json", None)
        if self._original is not None:
            with _B0_INSTALL_LOCK:
                if _B0_INSTALL["depth"] == 0:
                    _B0_INSTALL["original"] = self._original
                    self.module.gh_json = _b0_thread_dispatch
                else:
                    # Deja installe : `module.gh_json` est NOTRE dispatch --
                    # l'appeler sur miss ferait une recursion. Brancher sur
                    # le vrai original, capture au premier install.
                    self._original = _B0_INSTALL["original"]
                _B0_INSTALL["depth"] += 1
            stack = getattr(_B0_TLS, "stack", None)
            if stack is None:
                stack = []
                _B0_TLS.stack = stack
            stack.append(self)
        return self

    def __exit__(self, *exc_info) -> bool:
        if self._original is not None:
            stack = getattr(_B0_TLS, "stack", None)
            if stack and stack[-1] is self:
                stack.pop()
            with _B0_INSTALL_LOCK:
                _B0_INSTALL["depth"] -= 1
                if _B0_INSTALL["depth"] <= 0:
                    self.module.gh_json = _B0_INSTALL["original"]
                    _B0_INSTALL["original"] = None
                    _B0_INSTALL["depth"] = 0
        return False

    def _cached_call(self, args):
        key = json.dumps(list(args), ensure_ascii=False)
        if key in self.payloads:
            return copy.deepcopy(self.payloads[key])
        value = self._original(args)   # peut lever : rien n'est stocke alors
        self.misses += 1
        # Un `pr view --json ...,comments,reviews,commits` ou un
        # `commits/<sha>` depasse largement 64 ko : le memoïser ferait grossir
        # l'instantane plus qu'il ne fait gagner. On le relit, on ne le stocke
        # pas -- et les petits appels repetes (timeline, reviews) restent, eux,
        # servis par le cache.
        if len(json.dumps(value, ensure_ascii=False)) <= B0_PAYLOAD_MAX_BYTES:
            self.payloads[key] = copy.deepcopy(value)
        return value

    def store(self) -> None:
        if not (self.fingerprint and self.misses and self.payloads):
            return
        size = sum(len(json.dumps(v, ensure_ascii=False))
                   for v in self.payloads.values())
        if size > B0_ENTRY_MAX_BYTES:
            return
        _repair_store_result("b0", self.n, self.fingerprint, self.payloads)


def _merge_repair_namespaces(current: dict, proposed: dict) -> dict:
    """Conserve, par PR et par liste, l'ecriture la plus recente."""
    merged = dict(current or {})
    for namespace in ("states", "nits", "annotations", "b0"):
        entries = dict(merged.get(namespace) or {})
        for key, entry in (proposed.get(namespace) or {}).items():
            previous = entries.get(key)
            new_stamp = entry.get("fetched_at", 0)
            old_stamp = (previous or {}).get("fetched_at", 0)
            if not isinstance(previous, dict) or new_stamp >= old_stamp:
                entries[key] = entry
        merged[namespace] = entries
    for namespace in ("open_prs", "claims_open_prs", "main_probe", "pool"):
        entry = proposed.get(namespace)
        if not isinstance(entry, dict):
            continue
        previous = merged.get(namespace)
        if (not isinstance(previous, dict)
                or entry.get("fetched_at", 0)
                >= previous.get("fetched_at", 0)):
            merged[namespace] = entry
    return merged


def _prune_b0(repair: dict) -> dict:
    """Plafonne le namespace `b0` en gardant les entrees les plus recentes."""
    entries = repair.get("b0")
    if not isinstance(entries, dict) or not entries:
        return repair
    sized = []
    for key, entry in entries.items():
        try:
            sized.append((len(json.dumps(entry, ensure_ascii=False)), key, entry))
        except (TypeError, ValueError):
            continue
    sized.sort(key=lambda item: (item[2].get("fetched_at", 0), -item[0]),
               reverse=True)
    kept: dict = {}
    total = 0
    for size, key, entry in sized:
        if total + size > B0_SNAPSHOT_MAX_BYTES:
            break
        kept[key] = entry
        total += size
    if len(kept) != len(entries):
        print(f"[22630] cache B.0 plafonne : {len(entries)} -> {len(kept)} "
              f"entrees ({total / 1e6:.1f} Mo)", file=sys.stderr)
    repair["b0"] = kept
    return repair


def _flush_repair_snapshot() -> None:
    """Persiste la reparation sans ecraser les autres namespaces."""
    if not _pass_snapshot_enabled():
        return
    try:
        gh_snapshot = _gh_snapshot_module()
        with gh_snapshot.snapshot_lock(REPO):
            disk = gh_snapshot.load_snapshot(REPO)
            repair = _merge_repair_namespaces(
                disk.get("repair") or {}, _repair_cache())
            repair = _prune_b0(repair)
            disk["repair"] = repair
            gh_snapshot.save_snapshot(REPO, disk)
            _PASS_SNAPSHOT.clear()
            _PASS_SNAPSHOT.update(disk)
    except Exception as exc:  # noqa: BLE001 - un cache ne bloque jamais le tirage
        print(f"[22630] persistance de la reparation indisponible "
              f"({type(exc).__name__}) -- transport historique conserve",
              file=sys.stderr)


def _snapshot_comments_fraiches(snapshot, issue_number: int) -> list[dict] | None:
    """Commentaires d'une issue dans UN instantane, s'ils sont FRAIS.

    Controle **par issue** -- `meta.comment_stamps` du snapshot contre
    `COMMENT_SNAPSHOT_TTL_S`, via `_fresh_entry` -- applique de facon
    IDENTIQUE a toutes les sources. C'est le seul controle d'age du module :
    deux sources qui le declineraient chacune a leur maniere finiraient par
    diverger sur ce qu'elles servent.

    #22684 (review ai-01 2026-10-27) -- la source 1 (`_BELT_SNAPSHOT`) en
    etait dispensee, au motif qu'elle est « fraiche par construction ». Ce
    motif est faux : `refresh()` ne lit que les candidats de la FENETRE
    (70 positions), et l'instantane qu'il rend porte aussi les entrees deja
    presentes sur le disque, ecrites par une passe anterieure (ou par une
    autre lane) et pouvant dater de plusieurs jours. Un remplacement tire
    au-dela de la fenetre lisait donc un fil perime -- un `[CLAIMED]` ou un
    `[DELIVERED]` recent invisible, donc un grain deja pris ou deja livre
    resservi comme libre.

    Rend None si l'entree est absente, non textuelle, ou perimee -- jamais
    une liste vide, qui vaudrait « aucun commentaire ».
    """
    if not isinstance(snapshot, dict):
        return None
    entry = (snapshot.get("comments") or {}).get(str(issue_number))
    stamp = ((snapshot.get("meta") or {}).get("comment_stamps")
             or {}).get(str(issue_number))
    if isinstance(entry, list) and _fresh_entry({"fetched_at": stamp},
                                                COMMENT_SNAPSHOT_TTL_S):
        return entry
    return None


def _snapshot_comments(issue_number: int) -> list[dict] | None:
    """Commentaires d'une issue lus dans l'instantane local (#22630).

    La boucle du tapis appelle `refresh()` **une fois** pour les candidats
    tires (`_belt_snapshot_prime`). Chaque sonde lit ensuite le meme
    instantane : **aucune** requete GitHub par candidat.

    Deux sources, dans cet ordre :

    1. `_BELT_SNAPSHOT` -- l'instantane de la passe courante, rafraichi pour
       les candidats de la fenetre.
    2. `_PASS_SNAPSHOT` -- le meme instantane, relu du disque au demarrage de
       `main()`, qui porte aussi les issues rafraichies par une passe
       precedente (ou par une autre lane de la machine).

    Les deux sont filtrees par le MEME controle de fraicheur par issue
    (`_snapshot_comments_fraiches`) : appartenir a la passe courante ne dit
    rien de l'age d'une entree, puisque l'instantane de la passe herite du
    disque. Une entree trop vieille n'est pas servie, la sonde retombe sur
    son transport historique, inchange.

    Rend None quand l'issue n'est dans aucune des deux sources fraiches --
    jamais une liste vide, qui vaudrait « aucun commentaire ».
    """
    for snapshot in (globals().get("_BELT_SNAPSHOT"),
                     globals().get("_PASS_SNAPSHOT")):
        entry = _snapshot_comments_fraiches(snapshot, issue_number)
        if entry is not None:
            return entry
    return None


#: Instantane partage par la passe du tapis. Repose a None en debut de passe,
#: pour qu'un appel isole (test, usage hors tapis) ne lise jamais un cache
#: d'une passe precedente.
_BELT_SNAPSHOT: dict | None = None

#: Numeros dont les commentaires ont ete lus par la phase reseau de la
#: passe courante (#22983). La boucle du tapis ne rafraichit alors PLUS :
#: la lecture est faite une seule fois, avant le calcul des stamps, et la
#: boucle est une fonction pure de l'instantane.
_BELT_PRIMED_WINDOW: set[int] = set()

#: Numeros dont l'ACTIVITE de PR a deja ete prechargee (#24823 tranche 3).
#: Le prefetch d'activite est une lecture par PR citee : repete dans la
#: boucle, il redevient un appel `gh pr view` par candidat -- un appel de
#: boucle que le critere 1 de #24823 interdit. Le registre rend le
#: prefetch idempotent : la phase reseau le fait pour tout le pool, la
#: boucle n'a plus rien a demander.
_BELT_PR_PREFETCHED: set[int] = set()

#: References de PR dont les ETATS ont deja ete demandes au lecteur
#: (#24823 tranche 4). Une reference que le lot GraphQL n'a pas pu lire
#: reste absente du cache du LECTEUR : la laisser ici ferait re-demander
#: cette reference dans la boucle de tirage (un `gh api graphql` par
#: reference). Le registre rend la demande idempotent.
_BELT_PR_REFS_REQUESTED: set[int] = set()

#: References de PR dont les FICHIERS ont deja ete demandes au lecteur
#: (#24823 tranche 4). Meme doctrine que pour les etats : une PR que le
#: lot GraphQL n'a pas rendue ne doit pas etre relue dans la boucle.
_BELT_PR_FILES_REQUESTED: set[int] = set()


def _delivery_motif(issue_number: int) -> str | None:
    """Le MOTIF d'ecartement d'une issue livree, nomme (decision #24461, point 4).

    Lecture par l'instantane local (`_snapshot_comments`) : **ZERO requete**.
    En l'absence d'instantane (hors tapis), la fonction rend `None` et
    l'appelant garde sa cause generique -- fail-OPEN, jamais un motif
    fabrique.
    """
    comments = _snapshot_comments(issue_number)
    if comments is None:
        return None
    bodies = [c.get("body") or "" for c in comments if isinstance(c, dict)]
    return delivery_grammar.delivery_motif(bodies)


def _belt_snapshot_prime(repo: str, numbers: list[int],
                         seed: dict | None = None) -> None:
    """Rafraichit UNE FOIS l'instantane pour les candidats tires (#22630, #22983).

    ``seed`` (re-prime du delta, #22983) : instantane memoire du priming
    PRECEDENT. Sans lui, ce deuxieme appel rechargerait le DISQUE -- et
    perdrait les lectures fraiches que le premier appel n'a pu ecrire qu'en
    memoire (repli `SnapshotLockTimeout`, verrou tenu par une autre lane).
    `ensure_comments` etant incremental, seeder ne relit pas les numeros
    deja frais : seul le delta paie une lecture.

    #22983 -- ce priming est la **phase reseau** du tirage. Apres lui, le
    tirage lui-meme ne doit plus emettre aucun appel GitHub : chaque sonde
    (marqueur de livraison, verification de claim) lit l'instantane.

    La lecture est un **balayage incremental** (`scripts/coordination/
    gh_snapshot.ensure_comments`) : un seul appel balaie les commentaires
    modifies depuis la derniere lecture, et les issues non couvertes sont
    lues une par une. La voie historique (`gh_snapshot.refresh`, deux
    appels par issue : metadonnees + commentaires) faisait 140 a 348
    appels pour la fenetre du tapis -- mesure du 2026-10-27 sur ce siege :
    294 s de tapis, dont 221 s dans la seule boucle de service, parce que
    les candidats hors fenetre de priming (70) retombaient sur le reseau a
    chaque sonde.

    #22983 volet 4 -- depuis l'arbitrage option 2, la phase reseau est HORS
    verrou ; sous verrou restent seulement la relecture, la fusion par
    numero (la plus recente gagne) et l'ecriture atomique.
    """
    global _BELT_SNAPSHOT
    _BELT_SNAPSHOT = None
    if "PYTEST_CURRENT_TEST" in os.environ:
        # Meme garde que `_activate_pass_snapshot` : sous pytest, le priming
        # ne lit ni n'ecrit l'etat partage de la machine (`%LOCALAPPDATA%`)
        # et n'emet aucun `gh api` (doctrine d'inertie #19913 de la boucle
        # du tapis -- un test qui veut l'instantane l'injecte directement,
        # cf. test_gh_snapshot_22630.py).
        return
    try:
        gh_snapshot = _gh_snapshot_module()
        # #22983 volet 4 (arbitrage coordinateur, option 2, c.6719405401) :
        # la phase RESEAU est HORS verrou. L'ancienne forme tenait
        # `refresh.lock` pendant tout `ensure_comments` (détention mesurée
        # ~7 min sur ce siège, écriture de 50 Mo comprise) : les autres
        # lanes de la machine épuisaient leurs 120 s d'attente et
        # retombaient sur le disque périmé -- fail-CLOSED muet (mesure du
        # 08/11 : deux tirages bloqués pendant le priming du coordinateur).
        # #22983 -- re-prime : partir du SEED memoire du priming precedent
        # quand il existe, pas du disque. Le cas pathologique : le premier
        # appel a subi un lock-timeout -> ses lectures fraiches ne vivent
        # qu'en memoire (_BELT_SNAPSHOT) ; recharger le disque ici les
        # perdrait, et STRICT retrouverait un refus fail-CLOSED que la
        # re-prime etait censee clore.
        snapshot = (seed if seed is not None
                    else gh_snapshot.load_snapshot(repo))
        snapshot, _calls, _stats = gh_snapshot.ensure_comments(
            repo, numbers, snapshot)
        try:
            with gh_snapshot.snapshot_lock(repo):
                # Relecture sous verrou : une autre lane a pu ecrire pendant
                # notre phase reseau. La fusion PAR NUMERO (la plus recente
                # gagne) garantit qu'aucune de ses entrees fraiches n'est
                # perdue par notre ecriture -- et que les notres survivent a
                # la sienne.
                disk = gh_snapshot.load_snapshot(repo)
                # #22983 (review e468eec) -- re-prime seeedee : la fusion doit
                # porter sur l'UNION du delta et des numeros frais du seed.
                # `merge_snapshots` ne prend de `fresh` que les numeros de
                # `numbers` : fusionner sur le seul delta laisserait le disque
                # relu ecraser les lectures du premier appel -- precisement le
                # bord que le seed devait fermer, dans le sous-cas « premier
                # appel en lock-timeout, re-prime qui OBTIENT le verrou » (le
                # plus probable : le verrou de l'autre lane se libere en
                # quelques secondes).
                if seed is not None:
                    seed_stamps = ((seed.get("meta") or {})
                                   .get("comment_stamps") or {})
                    seed_nums = set()
                    for k in seed_stamps:
                        try:
                            seed_nums.add(int(k))
                        except (TypeError, ValueError):
                            continue
                    merge_nums: list[int] = sorted(set(numbers) | seed_nums)
                else:
                    merge_nums = numbers
                merged = gh_snapshot.merge_snapshots(disk, snapshot, merge_nums)
                gh_snapshot.save_snapshot(repo, merged)
        except gh_snapshot.SnapshotLockTimeout as exc:
            # #22983 volet 3 : ce repli se NOMME. Avec la phase reseau hors
            # verrou, il ne perd plus les lectures fraiches : l'instantane en
            # memoire (nos lectures) sert CE tirage ; seules les entrees non
            # ecrites attendront le prochain priming pour atteindre le disque.
            print(
                f"[22983] priming ecarte : {exc} -- ecriture reportee, le "
                "tirage continue sur ses lectures fraiches en memoire (le "
                "disque garde les entrees de la lane qui tient le verrou)",
                file=sys.stderr)
            merged = snapshot
        _BELT_SNAPSHOT = merged
    except Exception as exc:  # noqa: BLE001 - l'instantane est un confort, pas un gate
        print(f"[22630] instantane indisponible ({type(exc).__name__}) -- "
              f"les sondes gardent leur transport historique", file=sys.stderr)


def _belt_reprime_claims_delta(belt_check_nums: list[int]) -> None:
    """#22983 -- re-prime les numeros que les TRIS du pool ont fait entrer
    en fenetre de claims APRES le priming initial.

    Mesure du 08/11 (ce siege, pool de 414) : entre le priming
    (`_belt_snapshot_prime` sur ``belt_pool[:70]`` pre-tri) et la lecture
    de la fenetre de claims (``belt_pool[:70]`` post-tri), le pool est
    re-trie EN PLACE deux fois -- ``settle_belt_head`` (stamps de claims
    frais) puis ``apply_belt_weights`` (poids du bandit, qui changent
    l'ordre de service par conception). La fenetre finale divergeait de la
    fenetre primee sur **56 des 70 numeros** : STRICT refusait alors des
    numeros que le priming n'avait jamais rafraichis (fail-CLOSED total,
    0 grain servi), sans aucun echec de lecture -- les stamps des 70
    numeros reels restaient a 68-96 min sur le disque pendant que la
    fenetre primee, elle, etait fraiche.

    Le re-prime ne paie que le DELTA : ``ensure_comments`` est incremental,
    les numeros communs aux deux fenetres sont deja frais et ne declenchent
    aucune lecture. Quand la fenetre de claims est couverte (pool a une
    seule tete, tris sans effet), le delta est vide et la passe « UNE seule
    fois » du priming initial est preservee (contrat du temoin
    ``test_belt_main_injects_the_real_snapshot_prime``).

    Le re-prime SEED le priming avec l'instantane memoire du premier appel :
    si celui-ci a subi un lock-timeout, ses lectures fraiches ne vivent
    qu'en memoire, et un rechargement disque les perdrait -- STRICT
    retrouverait un refus que la re-prime etait censee clore.
    """
    global _BELT_PRIMED_WINDOW
    delta = [n for n in belt_check_nums if n not in _BELT_PRIMED_WINDOW]
    if not delta:
        return
    print(f"[22983] re-prime claims delta: {len(delta)} numero(s) entre(s) "
          "en fenetre par les tris post-priming", file=sys.stderr, flush=True)
    # Capture AVANT l'appel : `_belt_snapshot_prime` remet `_BELT_SNAPSHOT`
    # a None en tete, le seed doit partir de l'etat memoire du priming.
    seed = _BELT_SNAPSHOT if isinstance(_BELT_SNAPSHOT, dict) else None
    _belt_snapshot_prime(REPO, delta, seed=seed)
    _BELT_PRIMED_WINDOW |= set(delta)


def _gh_pr_activity(pr_number: int) -> dict | None:
    """Activite d'une PR (commits + commentaires), en UN appel `gh`.

    Renvoie None si le transport echoue ou si la charge utile n'est pas du
    JSON : le LECTEUR garde alors son verdict d'avant (« activite non
    mesuree »), fail-CLOSED (#22408). La forme rendue est celle de `gh pr
    view --json commits,comments`, identique des deux cotes.
    """
    try:
        proc = subprocess.run(
            ["gh", "pr", "view", str(pr_number), "--json", "commits,comments"],
            capture_output=True, text=True, shell=False, encoding="utf-8",
            errors="replace", timeout=60)
    except Exception:  # noqa: BLE001 - le lecteur garde son chemin
        return None
    if proc.returncode != 0:
        return None
    try:
        payload = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    return payload if isinstance(payload, dict) else None


def _prs_referencing_any(numbers: list[int], cache_path: str | None,
                          clc) -> list[int]:
    """PRs ouvertes dont le corps reference une des issues donnees.

    #24823 tranche 5 -- SUPER-ENSEMBLE de l'activite a precharger. La
    source est l'UNION du cache des PRs ouvertes et de la liste deja en
    memoire dans le LECTEUR : les deux peuvent differer (le cache est un
    instantane, la memoire peut venir d'une enumeration plus recente) et
    le LECTEUR, lui, interroge sa MEMOIRE.
    """
    par_num: dict[int, dict] = {}
    for pr in (clc.open_prs_from_cache(cache_path) or []):
        num = pr.get("number")
        if num:
            par_num[int(num)] = pr
    for pr in (getattr(clc, "_OPEN_PRS_MEMO", None) or []):
        num = pr.get("number")
        if num:
            par_num.setdefault(int(num), pr)
    refs = {int(n) for n in numbers}
    out: list[int] = []
    for num, pr in par_num.items():
        try:
            cites = clc._referenced_issue_numbers(pr.get("body") or "")
        except Exception:  # noqa: BLE001 - une PR illisible est ignoree
            continue
        if any(int(c) in refs for c in cites):
            out.append(num)
    return sorted(out)


def _belt_pr_prefetches(numbers: list[int], lane: str | None,
                        cache_path: str | None) -> tuple[int, int]:
    """PHASE RESEAU : ce que la lecture des claims ne devra PAS demander.

    #22983 -- deux prefetch, un seul instantane :

    1. **les etats** des PRs citees par les marqueurs `[DELIVERED]` : une
       requete GraphQL pour toute la fenetre, versee dans le cache de
       processus du LECTEUR (`_PR_STATE_CACHE`) -- jamais dans une map
       `pr_states` injectee, qui serait fail-OPEN pour les PRs absentes ;
    2. **l'activite** des PRs que la lecture des claims va demander : la
       question « la lane titulaire travaille-t-elle encore ce grain ? »
       etait posee par `gh pr view`, donc UNE FOIS PAR ISSUE que la PR
       reference (25 appels mesures le 2026-11-05 sur la fenetre de
       claims de 300 numeros).

    Les PRs concernees sont PREDITES (claims perimes des autres lanes) ;
    la prediction et les prefetch sont dans le LECTEUR.
    """
    if not numbers or "PYTEST_CURRENT_TEST" in os.environ:
        return (0, 0)
    try:
        clc = _claim_reader_module()
        gh_snapshot = _gh_snapshot_module()
        snapshot = (globals().get("_BELT_SNAPSHOT")
                    or gh_snapshot.load_snapshot(REPO))
        if not snapshot:
            return (0, 0)
        clc.set_snapshot(snapshot)
        refs = clc._collect_delivered_pr_refs([str(n) for n in numbers])
        # #24823 tranche 3 -- les refs DEJA prechargees ne sont pas
        # re-queries : `_prefetch_pr_states` emet une requete GraphQL par
        # lot de 50 aliases, et la boucle de tirage ne doit plus en emettre
        # (mesure du 29/12 : 15 `gh api graphql` dans la boucle, tous
        # issus de ce prefetch refait sur la tranche d'extension).
        refs_a_chercher = [r for r in refs
                           if r not in clc._PR_STATE_CACHE
                           and r not in _BELT_PR_REFS_REQUESTED]
        _BELT_PR_REFS_REQUESTED.update(refs_a_chercher)
        etats = clc._prefetch_pr_states(refs_a_chercher) if refs_a_chercher else {}
        for ref, state in etats.items():
            clc._PR_STATE_CACHE.setdefault(ref, (state, None))
        # #24823 tranche 4 -- les ETATS que le lot GraphQL n'a pas pu lire
        # sont lus UNITAIREMENT, ICI, en phase reseau. Laisses tels quels,
        # ils seraient relus par la lecture des claims -- donc DANS LA
        # BOUCLE (un `gh pr view` par reference, mesure du 29/12). Le
        # registre `_BELT_PR_REFS_REQUESTED` borne cette lecture a UNE
        # fois par reference et par passe.
        for ref in refs_a_chercher:
            if ref not in clc._PR_STATE_CACHE:
                try:
                    clc._fetch_pr_state(ref)
                except Exception:  # noqa: BLE001 - le repli du lecteur reste
                    pass           # valable ; l'etat restera inconnu.
        # #24823 tranche 4 -- les FICHIERS des PRs citees : le SCOPE d'un
        # marqueur `[DELIVERED]` se resout a partir des fichiers de sa PR
        # (`_scope_pr_files`). Sans precharge, chaque issue citee faisait
        # un `gh pr view` unitaire (18 mesures du 29/12) et un lot GraphQL
        # par issue (8 mesures) -- DANS LA BOUCLE, pour la tranche
        # d'extension. La precharge porte sur le POOL entier : elle est
        # faite ici, en phase reseau, et la boucle ne lit plus que le
        # cache du LECTEUR.
        ouverts = [r for r in refs
                   if (clc._PR_STATE_CACHE.get(r, (None, None))[0] == "OPEN")]
        fichiers_a_chercher = [r for r in ouverts
                               if r not in clc._PR_FILES_CACHE
                               and r not in _BELT_PR_FILES_REQUESTED]
        _BELT_PR_FILES_REQUESTED.update(fichiers_a_chercher)
        if fichiers_a_chercher:
            try:
                fichiers = clc._prefetch_pr_files(fichiers_a_chercher)
            except Exception:  # noqa: BLE001 - le repli unitaire reste
                fichiers = {}  # valable.
            for ref, files in (fichiers or {}).items():
                clc._PR_FILES_CACHE.setdefault(ref, files)
            # Les PRs que le lot n'a pas rendues : lecture unitaire ICI,
            # pour que la boucle ne les relise pas.
            for ref in fichiers_a_chercher:
                if ref not in clc._PR_FILES_CACHE:
                    try:
                        clc._fetch_pr_files(ref)
                    except Exception:  # noqa: BLE001 - repli du lecteur
                        pass           # valable.
        # #24823 tranche 5 -- l'ACTIVITE, en SUPER-ENSEMBLE.
        #
        # Le LECTEUR demande l'activite des PRs ouvertes d'une lane qui
        # detient un claim PERIME sur une issue du pool. La PREDICTION
        # (`claim_activity_pr_numbers`) ne garantit pas qu'elle couvre le
        # MEME ensemble : mesure du 29/12, deux PRs demandees par le
        # lecteur n'etaient pas dans la prediction (PR #35493, lane
        # po-2027 ; PR #35340, lane po-2024) -- l'une des deux est
        # tombee DANS LA BOUCLE (un `gh pr view`).
        #
        # On prefetch donc le SUPER-ENSEMBLE PROUVABLE : toute PR ouverte
        # dont le corps reference une issue du pool. Le LECTEUR ne peut
        # demander que des PRs de cette forme -- `_lane_open_prs_referencing`
        # indexe les references du CORPS de la PR -- donc ce prefetch
        # couvre tout ce que la boucle peut demander. Cout amont borne :
        # 25 PRs par lot GraphQL (138 PRs releve le 29/12 -> 6 lots),
        # contre 1 lot pour la prediction (11 PRs).
        activites = 0
        prs_super = _prs_referencing_any(numbers, cache_path, clc)
        if prs_super:
            activites = clc.prefetch_pr_activity(prs_super)
            # Les PRs que le lot n'a pas remplies : lecture unitaire ICI,
            # en phase reseau. On ne RELIT PAS une PR deja en cache --
            # `prefetch_pr_activity` rend 0 quand il n'y a RIEN a charger
            # (le cas normal de la tranche d'extension : le lot amont a
            # deja rempli le cache), et une relecture unitaire y ferait
            # un `gh pr view` par PR -- DANS LA BOUCLE (64 mesures du
            # 29/12, tranche 5 : c'etaient 64 PRs DEJA en cache).
            for pr in prs_super:
                if pr in clc._PR_ACTIVITY_CACHE:
                    continue
                charge = _gh_pr_activity(pr)
                if charge is not None:
                    clc._PR_ACTIVITY_CACHE.setdefault(pr, charge)
                    activites += 1
        _BELT_PR_PREFETCHED.update(numbers)
        return (len(etats), activites)
    except Exception as exc:  # noqa: BLE001 - le repli unitaire reste valable
        print(f"[22983] etats ou activite de PR non precharges "
              f"({type(exc).__name__}) -- le lecteur les lira un par un",
              file=sys.stderr)
        return (0, 0)


def belt_snapshot_prime_inert(repo: str, numbers: list[int]) -> None:
    """Defaut INERTE du rafraichissement d'instantane du tapis (#22630).

    Meme doctrine que ``delivered_probe_inert`` / ``merged_pr_probe_inert``
    (#19913) : un appel direct de ``belt_pick_with_replacements`` n'emet
    AUCUNE requete, pas meme celle du rafraichissement partage -- qui ferait
    un `gh api` par issue candidate. ``main`` injecte explicitement le vrai
    ``_belt_snapshot_prime`` ; un test qui veut l'instantane injecte son
    propre rafraichisseur (ou pose ``_BELT_SNAPSHOT`` et injecte un no-op).

    L'instantane de la passe precedente est repose a None, comme le fait le
    vrai rafraichisseur : un appel isole ne lit jamais un cache d'une autre
    passe.
    """
    global _BELT_SNAPSHOT
    _BELT_SNAPSHOT = None


def has_recent_delivery_marker(issue_number: int) -> bool | None:
    """L'historique porte-t-il encore un marqueur de cloture ?

    Le fil se reduit chronologiquement : un commentaire neutre ou un
    `[RELEASED]` de barriere ne desarme pas une livraison ; seule une
    retractation explicite le fait.

    TRI-ETAT (cf. `has_delivered_signal`) :
    - ``True``  : l'item est **GEL** (regle A : le BODY porte la ligne
      `[FROZEN] ...` ; regle B : un en-tete `[FROZEN]` dans le FIL), ou le
      fil porte encore un marqueur de livraison
      ``[INFO] candidate-delivered`` (grammaire `_DELIVERED_MARKER_RE`).
      Le candidat doit etre ecarte SANS
      appeler la sonde pleine -- c'est le filtre bon marche de #19768 ;
    - ``False`` : aucun marqueur de cloture vivant dans le fil.
      L'appelant peut proceder a la sonde pleine. C'est le cas d'un
      en-tete `[RELEASED]` : une main rendue sur une barriere reelle
      laisse l'item SERVABLE (#21721), et une main rendue parce que le
      travail est deja fait est tranchee par la sonde pleine ;
    - ``None``  : la lecture a echoue (reseau, 403, payload illisible).
      Fail-OPEN : l'appelant procede a la sonde pleine en le disant.

    Le corps de l'issue n'est pas un parametre : il est lu dans le cache
    du pool (`_POOL_BODIES`), que la lecture du pool remplit deja. C'est
    la source qui fait foi pour le gel (regle A) ; a defaut, il est lu
    dans la meme requete que les commentaires.

    Cout : **1 requete** `gh issue view --json body,comments`, identique a
    `has_delivered_signal`, mais **HORS budget** (`DELIVERED_SIGNAL_MAX_PROBES`
    reste intact). Pourquoi separer : la sonde pleine peut etre
    epuisee par un pool charge, et le marqueur recent etant
    beaucoup plus discriminant (un seul commentaire, pas tous), il
    ecarte les clotures les plus frequentes SANS toucher au budget.
    Les 4 candidats mesures le 2026-10-07 par `myia-po-2026:CoursIA`
    (#7742, #16643, #16372, #14549) etaient tous des clotures
    recentes servies par le tapis -- cette fonction les aurait
    ecartes avant l'epuisement du budget de la sonde pleine.
    """
    verdict = _recent_marker_verdict(issue_number)
    return verdict


def _last_state_comment(comments: list[dict]) -> dict:
    """Le dernier commentaire PORTEUR D'ETAT -- un `[RELEASED]` de queue est saute.

    Un `[RELEASED]` n'est ni une cloture ni une reouverture (#21721) : le
    laisser occuper la place du dernier commentaire MASQUE le `[DELIVERED]`
    qu'il suit. Le saut ne porte pas sur l'en-tete seul -- un corps qui porte
    plus bas un marqueur d'etat EST un evenement.
    """
    for comment in reversed(comments):
        if not isinstance(comment, dict):
            continue
        body = comment.get("body")
        if isinstance(body, str) and _RELEASED_HEADER_RE.search(body):
            plain = _strip_code(body)
            if not (_RECENT_DELIVERY_MARKER_RE.search(plain)
                    or _DELIVERED_MARKER_RE.search(plain)
                    or _closure_dossier_verdict(body) == "CLOSE"
                    or _closure_announced_close(body)):
                continue
        return comment
    return {}


def _recent_marker_verdict(issue_number: int) -> bool | None:
    """Le detail de `has_recent_delivery_marker` (meme verdict, meme cout).

    Separer les deux permet de garder `has_recent_delivery_marker` comme le
    **seam** stable : c'est elle que les tests et les autres organes
    patchent. Le detail lit le corps de l'issue dans le cache du pool
    (`_POOL_BODIES`) -- le pool le porte deja, donc **aucune requete de
    plus** -- et le filet des commentaires dans la requete qu'il fait de
    toute facon.
    """
    veto = frozen_umbrella_veto(issue_number)
    if veto is not None:
        # Un parapluie gele par un veto USER est ecarte SANS lecture du
        # fil : le gel ne depend d'aucun marqueur pose a la main.
        return True
    comments, fetched_body = _issue_comments(issue_number)
    if comments is None:
        return None
    body_of_issue = _issue_body(issue_number)
    if body_of_issue is None:
        body_of_issue = fetched_body

    if _issue_is_frozen(body_of_issue, comments) is not None:
        return True

    bodies = [(c.get("body") or "") if isinstance(c, dict) else ""
              for c in comments]
    if not delivery_grammar.recent_delivery_state(bodies):
        return False
    if any(_closure_dossier_verdict(_strip_code(body)) == "CLOSE"
           or _closure_announced_close(_strip_code(body)) for body in bodies):
        if _delivery_voided_by_reopen(issue_number, comments):
            return False
    return True


def _issue_is_frozen(issue_body: str | None,
                     comments: list[dict] | None) -> str | None:
    """L'item est-il GEL ? Renvoie la SOURCE du gel, ou None.

    - ``"body"``    -- regle A : le corps de l'issue porte la ligne
      `[FROZEN] <motif court> -- <autorite>`. C'est la forme qui fait foi :
      le degel consiste a retirer la ligne, et rien d'autre (ni un
      `[RELEASED]`, ni un `[UNFROZEN]`) ne leve un gel de body.
    - ``"comment"`` -- regle B : un en-tete `[FROZEN]` dans le FIL, quelle
      que soit sa position (c'est le filet des gels deja poses en
      commentaire, en attendant leur migration vers le body). Un `[UNFROZEN]`
      posterieur ferme ce gel : c'est sa seule sortie, sinon le filet
      serait un gel eternel.

    Le gel est evalue **avant** la reouverture du user (#24250) : un gel est
    une decision explicite du coordinateur, et une reouverture du user ne
    la leve pas. La sortie reste simple : retirer la ligne du body.

    Le corps est lu **en ligne**, jamais dans la prose : un corps qui
    *parle* d'un gel (`Un [FROZEN] du coordinateur...`) n'en porte pas.
    """
    if isinstance(issue_body, str) and _FROZEN_HEADER_RE.search(_strip_code(issue_body)):
        return "body"
    if not comments:
        return None
    frozen = False
    for comment in comments:
        if not isinstance(comment, dict):
            continue
        text = comment.get("body") or ""
        if not isinstance(text, str) or not text:
            continue
        # Le code **documente** un marqueur, il ne le pose pas : une fence
        # qui recopie la ligne canonique ne gele rien (mesure : revue
        # Hermes du 2026-11-03 sur #24523).
        text = _strip_code(text)
        if _UNFROZEN_HEADER_RE.search(text):
            # Un degel posterieur efface le gel anterieur : le fil se lit
            # dans l'ordre, et le dernier etat gagne.
            #
            # **Mais seul un degel d'une lane habilitee le fait** (dispatch
            # c2764, 2026-11-04) : le login GitHub est partage, donc
            # l'autorite se lit dans la lane DECLAREE dans le marqueur. Un
            # `[UNFROZEN]` sans lane declaree, ou d'une lane tierce, ne
            # leve rien -- fail-closed.
            if unfrozen_allowed(_declared_lane(text)):
                frozen = False
            continue
        if _FROZEN_HEADER_RE.search(text):
            frozen = True
    return "comment" if frozen else None


#: Corps des issues du pool, indexes par numero. Rempli par la lecture du
#: pool (`fetch_pool`), qui porte deja le body de chaque issue : c'est ce
#: qui permet au filtre de gel de lire la regle A (le gel vit dans le body)
#: **sans requete** -- la regle du compteur de requetes par candidat.
#: Remplace le parametre `issue_body` : `has_recent_delivery_marker` reste
#: le seam stable (une seule positional), patche par les tests et les
#: autres organes.
_POOL_BODIES: dict[int, str] = {}


def _issue_body(issue_number: int) -> str | None:
    """Le corps de l'issue, d'apres le cache du pool (None si absent)."""
    return _POOL_BODIES.get(issue_number)


def _issue_comments(issue_number: int) -> tuple[list[dict] | None, str | None]:
    """TOUS les commentaires d'une issue ET son corps, en 1 requete.

    TRI-ETAT :
    - ``(None, None)`` : la lecture a echoue (reseau, 403, payload
      illisible) -- fail-OPEN, l'appelant le dit ;
    - ``([], "")``     : l'issue n'a aucun commentaire exploitable (aucun
      commentaire, payload inattendu) ;
    - ``(liste, corps)`` : les commentaires (ordre chronologique de l'API
      `gh issue view --json body,comments`) et le corps de l'issue.

    Pourquoi tout le fil et pas seulement la queue : un gel pose en
    commentaire peut etre enterre par n'importe quel commentaire
    posterieur (#24516, mesure sur #19309 : 37 `[RELEASED]` pour un seul
    `[FROZEN]`). La requete ramene deja le fil entier -- la lecture n'en
    gardait que la queue -- donc le balayer **ne coute aucune requete de
    plus**.

    Pourquoi le corps : le gel vit dans le **body** (regle A de la
    grammaire du coordinateur, 2026-11-03). Il est demande DANS LA MEME
    requete, donc le compte de requetes par candidat ne bouge pas.

    #22630 -- l'instantane local rend les memes commentaires, sans requete :
    la lecture passe par `_snapshot_comments` quand l'instantane de la passe
    est disponible, et retombe sur la requete historique sinon. L'instantane
    ne porte pas le corps : le corps vient alors de l'appelant (le pool le
    porte deja).
    """
    snapshot_comments = _snapshot_comments(issue_number)
    if snapshot_comments is not None:
        return snapshot_comments, None
    try:
        out = subprocess.run(
            ["gh", "issue", "view", str(issue_number), "--repo", REPO,
             "--json", "body,comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=_clamp_timeout(30),
        ).stdout
    except Exception:  # noqa: BLE001 - lecture best-effort, l'echec est DIT
        return None, None
    try:
        payload = json.loads(out)
    except Exception:  # noqa: BLE001 - payload illisible = pas de signal
        return None, None
    if not isinstance(payload, dict):
        return [], ""
    comments = payload.get("comments") or []
    if not isinstance(comments, list):
        comments = []
    body = payload.get("body") or ""
    if not isinstance(body, str):
        body = ""
    return comments, body


def frozen_umbrella_veto(issue_number: int) -> str | None:
    """L'item est-il un parapluie GEL par un veto user ?

    Rend le numero du veto (``"17040"``) si l'issue est une cle de
    `FROZEN_UMBRELLAS`, ``None`` sinon.

    La definition est PARTAGEE (`scripts/coordination/frozen_campaigns.py`) :
    c'est elle que lisent deja `merge_ready` et le gate d'entree. Le tapis
    la lisait pas : un parapluie defini comme gele n'etait vu gel que si
    un marqueur `[FROZEN]` avait ete pose a la main dans son corps ou son
    fil -- et la main posee oublie, la densification repartait sous un
    parapluie gele (mesure du 11/11 : #11601, parapluie gele par le veto
    #17040, dont la densification a ete servie puis refusee au merge).

    Un veto USER ne se leve pas par un `[UNFROZEN]` de lane : il se leve
    quand la definition change. C'est pourquoi cette lecture passe AVANT
    la lecture des marqueurs, et qu'elle ne demande aucun acces reseau.
    """
    if frozen_campaigns is None:
        return None
    try:
        return frozen_campaigns.FROZEN_UMBRELLAS.get(str(issue_number))
    except Exception:  # noqa: BLE001 - une definition illisible gele personne
        return None


def has_frozen_marker(issue_number: int) -> str | None:
    """L'item est-il GEL ? Renvoie la SOURCE du gel, ou l'absence de gel.

    TRI-ETAT :
    - ``"body"``    -- regle A : le corps porte la ligne `[FROZEN] ...` ;
    - ``"comment"`` -- regle B : un en-tete `[FROZEN]` dans le fil ;
    - ``"veto #N"`` -- le parapluie est gele par un veto USER (la
      definition partagee `FROZEN_UMBRELLAS`) ;
    - ``False``     -- l'item n'est pas gel ;
    - ``None``      -- la LECTURE a echoue (fail-OPEN).

    **Ce que cette fonction ne fait PAS** : lire les marqueurs de
    LIVRAISON. Ni ceux de l'item, ni -- pour une umbrella -- ceux de ses
    enfants. C'est la separation demandee sur #19309 : le gel est un veto
    de la classe, la livraison est un fait propre a l'item. Un parapluie
    n'herite pas de la livraison de ses enfants.

    Pourquoi une fonction distincte de `has_recent_delivery_marker` : celle-ci
    confond les deux notions (elle rend `True` pour un item gel comme pour un
    item livre), et elle n'etait cablee que sur l'urne `grain`. Le gel d'une
    umbrella n'etait donc jamais consulte -- #19309, gelee par le body et par
    le fil, servie 7 fois par jour comme tete du tapis.

    Cout : la MEME lecture que `has_recent_delivery_marker` (une requete,
    ou ZERO quand l'instantane de la passe sert le fil), et le corps vient
    du cache du pool (`_POOL_BODIES`), que le pool paie deja. La lecture
    du veto USER, elle, ne coute **rien** : elle precede la lecture du
    fil, et n'atteint jamais le reseau.
    """
    veto = frozen_umbrella_veto(issue_number)
    if veto is not None:
        return f"veto #{veto}"
    comments, fetched_body = _issue_comments(issue_number)
    if comments is None:
        # Lecture en echec : fail-OPEN. L'appelant distingue « pas gele »
        # de « non mesure » par ce tri-etat.
        return None
    body_of_issue = _issue_body(issue_number)
    if body_of_issue is None:
        body_of_issue = fetched_body
    return _issue_is_frozen(body_of_issue, comments) or False


def gel_cause_text(gel: str | None) -> str | None:
    """Le fragment de cause que le GEL ajoute a un refus (#19309).

    - ``"body"`` / ``"comment"`` : l'item est gele, la cause le dit ;
    - ``False``                  : rien a ajouter ;
    - ``None``                   : la lecture a echoue -- fail-OPEN, mais
      DIT (un gel non mesure n'est pas un item libre de gel).

    Utilise par le mode `--admissible`, qui rendait `ADMISSIBLE` sur un item
    gele : le gel est un veto transversal, l'urne de la question doit donc
    le voir aussi.
    """
    if gel is False:
        return None
    if gel is None:
        return ("GEL NON MESURE : la lecture du gel a echoue -- fail-OPEN "
                "assume, l'item n'est pas ecarte pour autant")
    if isinstance(gel, str) and gel.startswith("veto #"):
        return (f"GEL ({gel}) : le parapluie est gele par un VETO USER. Le "
                f"gel se leve quand la definition partagee "
                f"(`scripts/coordination/frozen_campaigns.py::FROZEN_UMBRELLAS`) "
                f"change -- ni un `[UNFROZEN]` de lane, ni un `[RELEASED]`, "
                f"ni un marqueur pose a la main dans le corps ne le leve.")
    return (f"GEL ({gel}) : l'item est gele. Regle A = ligne `[FROZEN] ...` "
            f"dans le corps ; regle B = en-tete `[FROZEN]` dans le fil. Le "
            f"degel consiste a retirer la ligne du corps, ou a poster "
            f"`[UNFROZEN]` depuis une lane habilitee. Un `[RELEASED]` ne "
            f"leve pas un gel.")


def _last_comment_body(issue_number: int) -> str | None:
    """Le corps du DERNIER commentaire PORTEUR D'ETAT, en 1 requete.

    TRI-ETAT :
    - ``None``  : la lecture a echoue (reseau, 403, payload illisible) --
      fail-OPEN, l'appelant le dit ;
    - ``""``    : il n'y a pas de dernier commentaire exploitable (aucun
      commentaire, payload inattendu, corps non textuel) ;
    - le corps  : celui du dernier commentaire porteur d'etat (ordre
      chronologique de l'API `gh issue view --json comments`).

    Facteurise pour que le filtre « marqueur recent » et le filtre
    « marqueur de CONTENEUR » lisent le meme octet : deux lectures du meme
    fil ne peuvent pas diverger sur un fil qui change entre les deux.

    #24590 -- l'octet partage est celui de `_last_state_comment`, pas celui
    de `comments[-1]` : un `[RELEASED]` de queue sans marqueur d'etat est
    saute par les DEUX filtres. Sans ca, la sonde conteneur restait exposee
    a la meme cecite que la sonde de livraison : un `[RELEASED]` posterieur
    masquait le `[INFO] candidate-delivered` qu'il suit, et l'umbrella
    redevenait servable alors que le conteneur etait clos.

    #22630 -- l'instantane local rend les memes commentaires, sans requete :
    la lecture passe par `_snapshot_comments` quand l'instantane de la passe
    est disponible, et retombe sur la requete historique sinon.
    """
    comments, _body = _issue_comments(issue_number)
    if comments is None:
        return None
    if not comments:
        return ""
    body = _last_state_comment(comments).get("body") or ""
    if not isinstance(body, str):
        return ""
    return body


def has_recent_container_delivery_marker(issue_number: int) -> bool | None:
    """Le fil atteste-t-il encore que le CONTENEUR est livre ?

    TRI-ETAT :
    - ``True``  : le fil porte encore le marqueur de conteneur
      `[INFO] candidate-delivered` (les trois formes de
      `_CONTAINER_DELIVERY_MARKER_RE`) ;
    - ``False`` : aucun marqueur de conteneur vivant (ou une retraction
      `[NOT-DELIVERED]` / `[INFO] candidate-delivered-revoked` ;
    - ``None``  : lecture en echec -- fail-OPEN, l'appelant le dit.

    Pourquoi une sonde a part, distincte de `has_recent_delivery_marker` :
    sur une **umbrella**, les deux marqueurs ne disent PAS la meme chose.

    - `[DELIVERED] lane X -- PR #N` = « la lane X a livre SON grain » : sur
      une umbrella, cela ne ferme que le sous-grain livre ; l'umbrella reste
      a servir ;
    - `[INFO] candidate-delivered` = « le CONTENEUR est livre, plus rien a
      faire dedans » : c'est une declaration de conteneur, et elle doit
      ecarter l'umbrella du tirage des lanes workers.

    Mesure du 2026-10-26 (#17528) : le meme EPIC a ete servi quatre fois
    en cinq jours (21/10, 22/10, 25/10 x2) et quatre lanes y ont repose le
    meme marqueur -- le tapis le resservait malgre le marqueur, parce que le
    filtre de livraison ne s'applique qu'a l'urne `grain` (cf la boucle de
    service, `belt_pick_with_replacements`).

    Cout : **1 requete** `gh issue view --json comments`, comme le filtre
    recent -- et HORS budget de sonde.
    """
    comments, _ = _issue_comments(issue_number)
    if comments is None:
        return None
    return delivery_grammar.container_delivery_state([
        (c.get("body") or "") if isinstance(c, dict) else "" for c in comments
    ])


# #22500 point 1 -- l'HEURE du dernier evenement de cloture.
#
# Le filtre recent (`has_recent_delivery_marker`) et la sonde pleine
# (`has_delivered_signal`) lisent tous deux le fil d'une issue, mais AUCUN
# des deux ne rend l'HEURE de l'evenement qui les a fait conclure : sans
# elle, un marqueur de cloture ecarte une issue POUR TOUJOURS.
#
# Mesure du 2026-10-26 sur les 48 issues ouvertes label `consolidation` :
# 15 consolidations bornees ecartees par un marqueur de MOINS de 48 h (ces
# la-la, l'exclusion est normale) et 10 ecartees par un marqueur de PLUS de
# 48 h -- dont #20381 (Dynamics, la consolidation que le user cite depuis le
# 23/10), ecartee depuis cinq jours sans qu'aucune lane la revisite.
#
# Pourquoi une consolidation est un cas a part : c'est un chantier
# MULTI-tranches. Une lane qui en livre UNE tranche poste `[DELIVERED]`
# (continue.md P1, « rendre la main »), le tapis lit ce marqueur comme une
# livraison COMPLETE, et l'issue reste ouverte ET invisible. Le marqueur
# n'ecarte donc l'issue que pendant `CONSOLIDATION_LAG_H` heures ; apres,
# elle redevient DUE (classe 0) et la lane reconfronte ses criteres.
def delivery_event(issue_number: int) -> tuple[bool, bool, str | None] | None:
    """L'etat de livraison d'une issue, AVEC l'heure de l'evenement.

    Rend `(recent, state, stamp)` en **UNE** lecture :

    - ``recent`` : le DERNIER commentaire porte un marqueur de cloture --
      meme grammaire que `has_recent_delivery_marker` (le filtre recent) ;
    - ``state``  : l'etat de livraison du FIL apres le dernier evenement --
      meme grammaire que `_delivered_state` (la sonde pleine) ;
    - ``stamp``  : l'horodatage serveur du dernier evenement de cloture
      (``None`` si le fil n'en porte aucun, ou si le dernier evenement est
      une RETRACTATION).

    TRI-ETAT sur le retour ENTIER : ``None`` = la lecture a echoue (reseau,
    403, payload illisible) -- fail-OPEN, l'appelant le dit et ne neutralise
    rien.

    Les grammaires sont reprisees telles quelles (aucune regex nouvelle) :
    cette fonction ne decide pas de la livraison, elle en donne l'HEURE,
    que la regle des 48 h consomme.
    """
    # #22983 -- l'instantane local rend les memes commentaires, sans
    # requete : la lecture passe par `_snapshot_comments` quand l'instantane
    # de la passe est disponible, et retombe sur la requete historique
    # sinon. Le REDUCTEUR est le meme dans les deux cas (`_delivery_event_from_comments`),
    # donc les deux voies ne peuvent pas diverger.
    snapshot_comments = _snapshot_comments(issue_number)
    if snapshot_comments is not None:
        return _delivery_event_from_comments(snapshot_comments, issue_number)
    try:
        out = subprocess.run(
            ["gh", "issue", "view", str(issue_number), "--repo", REPO,
             "--json", "comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=_clamp_timeout(30),
        ).stdout
        payload = json.loads(out)
    except Exception:  # noqa: BLE001 - payload illisible = pas de signal
        return None
    if not isinstance(payload, dict):
        return (False, False, None)
    comments = payload.get("comments") or []
    return _delivery_event_from_comments(comments, issue_number)


def _delivery_event_from_comments(
        comments: list | None,
        issue_number: int | None = None) -> tuple[bool, bool, str | None]:
    """Reducteur de l'evenement de livraison, depuis la liste de commentaires.

    Factorise pour que l'instantane et la lecture historique rendent le
    **meme** verdict : une seule implementation des trois grammaires.

    `issue_number` active la regle de la REOUVERTURE (#24250) : sans lui, le
    reducteur est une fonction pure des commentaires (les tests l'appellent
    ainsi). Avec lui, une decision de cloture reprise par une reouverture du
    user VOIDE le signal de livraison : l'issue redevient servable.
    """
    if not isinstance(comments, list) or not comments:
        return (False, False, None)
    if (issue_number is not None
            and _delivery_voided_by_reopen(issue_number, comments)):
        # La decision de cloture a ete reprise : le signal de livraison est
        # VOID. Ni RECENT, ni etat, ni heure -- l'issue redevient servable.
        return (False, False, None)
    state = False
    stamp = None
    closed = False
    for c in comments:
        if not isinstance(c, dict):
            continue
        body = c.get("body") or ""
        if not isinstance(body, str):
            continue
        body_plain = _strip_code(body)
        created = c.get("createdAt")
        if _DELIVERED_MARKER_REVOKED_RE.search(body_plain):
            state, stamp = False, None
            closed = False
        elif _closure_dossier_verdict(body_plain) == "CLOSE":
            # Dossier de cloture CLOSE : signal TERMINAL. `stamp` reste
            # `None` -> `_visit_age_hours(None)` rend `None` -> la regle des
            # 48 h (#22500) ne peut pas l'expirer, et la consolidation
            # cloturee reste ecartee du tapis au-dela de 48 h. C'est
            # exactement le trou mesure sur #19253 (marqueur du 30/10
            # expire, dossier CLOSE du 02/11 invisible).
            state, stamp = True, None
            closed = True
        elif _closure_dossier_verdict(body) == "KEEP":
            # Dossier `[CLOSURE PREFLIGHT]` VIVANT (verdict KEEP) : la
            # cloture est EN COURS, l'issue n'est pas un grain de
            # production (decision #24461 (c), point 2). Expirable comme un
            # marqueur de livraison (48 h, #22500).
            state, stamp = True, created
        elif (delivery_grammar.delivery_marker_is_epic_wide(body)
              or _released_covers_acceptance(body)):
            # #24461 (c) point 3 : une livraison de TRANCHE (`paths:` sur la
            # ligne du marqueur) ne livre pas l'issue -- elle ne l'arme ni ne
            # la desarme.
            state, stamp = True, created
        elif (_RECENT_DELIVERY_MARKER_RE.search(body)
              and not delivery_grammar.is_tranche_marker(body)):
            # `[FROZEN]` et consorts : le filtre recent les voit, la sonde
            # pleine non. L'HEURE compte quand meme pour la regle des 48 h.
            # Une livraison de TRANCHE n'est pas un evenement de cloture :
            # elle ne pose ni l'etat ni l'heure (decision #24461 (c)).
            stamp = created
    recent = delivery_grammar.recent_delivery_state([
        (c.get("body") or "") if isinstance(c, dict) else "" for c in comments
    ])
    if closed and state:
        # La terminalite PRIME sur l'heure : un dossier CLOSE n'expire pas,
        # meme si un marqueur plus recent a reecrit `stamp`.
        stamp = None
    return (recent, state, stamp)


def _delivered_state_with_reopen(comments, issue_number: int) -> bool:
    """Etat de livraison d'un fil de commentaires, reouverture comprise.

    Meme chronologie que `_delivered_state` (le marqueur est un ETAT, chaque
    corps est un evenement), PLUS la regle de la REOUVERTURE (#24250) : une
    decision de cloture reprise par une reouverture du user VOIDE le signal
    de livraison -- l'issue redevient servable.

    Le repli REST (bucket GraphQL tombe) ne donne que des CORPS, sans
    horodatage : il passe par `_delivered_state` seul, la reouverture n'y est
    pas lue, et le signal est conserve (comportement anterieur).
    """
    state = _delivered_state([(c.get("body") or "") if isinstance(c, dict)
                              else "" for c in comments])
    if not state:
        return False
    if _delivery_voided_by_reopen(issue_number, comments):
        return False
    return True


def has_delivered_signal(issue_number: int,
                         lane: str | None = None) -> bool | None:
    """Le marqueur `[INFO] candidate-delivered` est-il dans les commentaires ?

    TRI-ETAT, et c'est tout l'objet de la fonction : un echec de lecture n'est
    pas une absence de signal. ``True`` = marqueur present, ``False`` = aucun
    marqueur, ``None`` = la lecture a echoue (reseau, 403, payload illisible)
    et l'appelant doit tirer quand meme EN LE DISANT.

    ``lane`` n'entre pas dans le verdict (le signal vaut pour toutes les
    lanes) : il est accepte pour que la sonde et son appelant partagent une
    signature unique, et pour les sondes de test qui veulent la lire.

    Deux transports (#17038) : la lecture nominale est GraphQL
    (`gh issue view --json comments`) ; son echec bascule sur REST
    (`_issue_comment_bodies_rest`), qui ne partage pas le bucket tombe. Le
    tri-etat est preserve -- ``None`` seulement si les DEUX transports
    echouent.

    Le marqueur est RELEVABLE, au meme titre que `_has_delivered_marker` : les
    deux sondes de commentaire partagent `_delivered_state`, donc une ligne
    `[NOT-DELIVERED]` / `[INFO] candidate-delivered-revoked` posterieure
    remet l'issue sur le tapis, et un marqueur repose apres elle rearme. Le
    chemin LABEL, lui, ne se retracte pas (`delivered_signal_reason` : un
    label est retire par le sweep, pas revoque par un commentaire).
    """
    # #22630 -- l'instantane local rend les memes commentaires, sans requete.
    snapshot_comments = _snapshot_comments(issue_number)
    if snapshot_comments is not None:
        return _delivered_state_with_reopen(snapshot_comments, issue_number)
    try:
        out = subprocess.run(
            ["gh", "issue", "view", str(issue_number), "--repo", REPO,
             "--json", "comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=30,
        ).stdout
        comments = (json.loads(out) or {}).get("comments") or []
    except Exception:  # noqa: BLE001 - sonde best-effort ; l'echec est DIT
        # #17038 -- DEUXIEME transport. `gh issue view` partage le bucket
        # GraphQL avec `gh pr list` et `gh issue list` : quand il tombe, cette
        # sonde s'aveuglait exactement quand le marqueur est le dernier signal
        # disponible, et le tapis resservait des candidats deja livres. Meme
        # repli que `_has_delivered_marker`, par le meme helper : une seule
        # implementation du repli, un seul point a corriger. Reste TRI-ETAT --
        # `None` si la lecture REST echoue aussi, jamais une exclusion
        # fabriquee. Le repli ne donne que des CORPS : la reouverture
        # (#24250) n'y est pas lue, le signal est conserve.
        bodies = _issue_comment_bodies_rest(issue_number)
        if bodies is None:
            return None
        return _delivered_state(bodies)
    # Grammaire `_DELIVERED_MARKER_RE`, pas la sous-chaine nue (#19390,
    # controle negatif) : une mention discursive -- « sans [INFO]
    # candidate-delivered », « [INFO] absent dans ce fil » -- porte la
    # sous-chaine sans etre un en-tete de marqueur, et retirerait le
    # candidat sur un faux positif. La voie ponderee et le tapis
    # partagent cette seule grammaire -- et depuis la retractation, le meme
    # parcours ordonne que `_has_delivered_marker`.
    return _delivered_state_with_reopen(comments, issue_number)


def delivered_probe_inert(issue_number: int, lane: str | None = None) -> bool:
    """Sonde inerte : aucun signal, aucun appel reseau.

    Defaut de ``draw_unclaimed`` : un test unitaire qui appelle la fonction
    directement ne doit pas emettre une requete `gh` par candidat tire. Qui
    veut le vrai signal l'injecte (ou passe par ``main``).
    """
    return False


# --- Troisieme surface de livraison : PR MERGEE citant l'issue (#19907) ------
#
# Mesure du 2026-10-08 (cycles c.1450..c.1453, picker-delivered
# gap confirme 9x) : 24-28 cycles successifs sans grain actionnable. Le label
# `candidate-delivered` est pose par un workflow quotidien 05:49Z et le
# marqueur `[INFO] candidate-delivered` est poste par les lanes worker quand
# elles refutent un candidat. Mais l'urne `grain` reapparait regulierement des
# LIVREURS dont le label a ete retracte par le sweep post-merge, et dont
# aucune lane n'a encore refute (donc pas de marqueur). Cas fondateur : #16031
# (perf life_compose, PR #17347 MERGED 09/22, label retracte 09/24 par
# l'advisory post-merge, tapis narrow-cache l'a servi 28 cycles de suite).
#
# Le sweep post-merge ne s'arrete pas a 7 jours : il retracte le label sur
# TOUTE activite de commentaire post-merge, sans limite de temps (#15744). Et
# l'urne `delivered` (#15069) ne s'applique qu'aux LIVREURS portes par un
# label ou un marqueur -- les LIVREURS anciens dont le label a ete retracte
# retombent dans `grain` sans aucun signal. La PR mergee est la SEULE
# surface de verification qui survit au sweep.
#
# Cout : 1 requete `gh pr list --state merged --search "N in:title,body"`
# par candidat tire, partagee avec les autres sondes du meme plafond
# (`DELIVERED_SIGNAL_MAX_PROBES`). Borne de 90 jours : au-dela, un merge
# de cette envergure a deja ete documente ailleurs (release notes, ledger,
# ou ferme par `git log --grep=#N`). 90 = compromis entre couverture des
# livraisons recentes et exclusion des PRs historiques (avant #19907, la
# mesure c.1450 a releve 4 LIVREURS dans les 90 derniers jours, 0 au-dela
# sur le meme echantillon).
MERGED_PR_WINDOW_DAYS = 90


def merged_pr_probe_inert(issue_number: int, lane: str | None = None):
    """Sonde inerte : aucun signal, aucun appel reseau.

    Meme doctrine que ``delivered_probe_inert`` : un test unitaire ne doit
    pas emettre de requete par candidat tire. La signature retourne
    ``None`` (TRI-ETAT, voie fail-OPEN : pas de signal mesurable) plutot
    que ``False`` parce qu'un verdict True/False signifierait « il y a un
    signal, il vaut X » -- ce qu'un test inerte ne peut pas affirmer sans
    avoir sonde. Le retour ``None`` laisse la voie du tapis intacte.
    """
    return None


# Un `#N` dans un corps de PR n'est pas toujours une citation de `#N`. La
# surface « PR MERGEE » lit le corps entier, donc un bilan qui ENUMERE des
# numeros d'issues retenait le candidat comme livre. Mesure #24418 sur le
# pool du 2026-11-03 : 4 candidats `withheld` par cette surface, dont 1
# (#18763) n'apparaissait que dans des listes -- PR #19232, deux lignes de
# la forme « …, #18671, #18763, #18770) » et « #18423 #18430 #18434 … ».
# Le cout n'est pas proportionnel au taux : une issue jamais livree reste
# invisible a chaque tirage tant que la PR de bilan est dans la fenetre.
#
# Deux formes sont distinguees, dans cet ordre :
#   - CITATION : une forme de liaison precede l'ancre -- `type(scope,#N)`
#     (`Add(ci,#21978)`, `fix(genai,#21097)`) ou un mot-cle (`Closes`,
#     `Fixes`, `Resolves`, `See`, `Part of`, `Refs`, `Suite de`) ;
#   - ENUMERATION : sinon, quand la ligne porte au moins
#     `_ENUMERATION_MIN_ANCHORS` ancres `#digits`. C'est la signature d'une
#     liste, pas d'une revendication de livraison.
# Une seule citation suffit a retenir la PR : les trois autres candidats
# mesures (#21978, #21221, #21097) sont restes `withheld` a l'identique.
_ANCHOR_LINKING_PREFIX_RE = re.compile(
    r"(?:"
    r"\w+\([^)\n]*,\s*"
    r"|"
    r"(?:clos(?:es?|ed)|fix(?:es|ed)?|r[eé]sout|resolv(?:es|ed)?"
    r"|see|voir|part\s+of|refs?|suite\s+de)\s*:?\s*"
    r")\s*$",
    re.IGNORECASE)
_ENUMERATION_MIN_ANCHORS = 4
_ANY_ANCHOR_RE = re.compile(r"#\d+\b")


def anchor_is_citation(text: str, issue_number: int) -> bool:
    """Au moins une occurrence de `#N` est-elle une citation, pas une liste ?

    Rend ``False`` quand TOUTES les occurrences sont des enumerations de
    prose : c'est le cas mesure en #24418, ou une PR de bilan cite des
    dizaines de numeros d'issues sans en livrer aucune. Rend ``True`` des
    qu'une occurrence porte une forme de liaison, ou se trouve sur une ligne
    qui ne ressemble pas a une liste (< 4 ancres).

    La voie par defaut est ``True`` -- une ligne courte qui cite `#N` sans
    mot-cle reste une citation. Le filtre ne retire que la forme dont la
    signature est sans ambiguite (liste), pour ne pas transformer une
    livraison reelle en candidat re-servi.
    """
    anchor = re.compile(rf"#{issue_number}\b")
    for line in text.split("\n"):
        if not anchor.search(line):
            continue
        if len(_ANY_ANCHOR_RE.findall(line)) < _ENUMERATION_MIN_ANCHORS:
            # Ligne courte : une citation, quelle que soit la forme.
            return True
        # Ligne de liste : seule une occurrence explicitement liee compte.
        for match in anchor.finditer(line):
            prefix = line[max(0, match.start() - 60):match.start()]
            if _ANCHOR_LINKING_PREFIX_RE.search(prefix):
                return True
    return False


def _newest_merged_citation(prs, issue_number: int,
                            now: dt.datetime) -> str | bool:
    """Post-filtre commun aux deux voies de ``merged_pr_signal`` (#24823).

    La MEME ancre ``#N\\b`` (#17760, #24418 : la citation est exigeante sur
    la forme) et la MEME fenetre de 90 jours pour la voie serveur (payload
    plafonne a 20 resultats par le ``--search``) et pour l'index local
    precharge : la boucle de decision est ecrite une fois, aucune
    divergence de semantique n'est possible entre les deux voies.

    L'absence de cle ``state`` est toleree (l'index local est telecharge
    par ``--state merged`` sans demander le champ) ; un ``state`` explicite
    autre que ``MERGED`` est ecarte, comme le faisait la voie serveur.
    """
    window = dt.timedelta(days=MERGED_PR_WINDOW_DAYS)
    newest = None
    for pr in prs:
        if pr.get("state") not in (None, "MERGED"):
            continue
        # #24418 : `anchor.search` retenait une enumeration de prose comme
        # une livraison. La citation est desormais exigeante sur la forme.
        if not anchor_is_citation((pr.get("title") or "") + "\n" +
                                 (pr.get("body") or ""), issue_number):
            continue
        merged_at = pr.get("mergedAt")
        if not merged_at:
            continue
        try:
            # GitHub renvoie des timestamps ISO-8601 en Z ; fromisoformat
            # les accepte depuis Python 3.11 (la toolchain workers est 3.11+
            # par regle F, et 3.13 sur po-2026 ML-Training-Pipeline).
            merged_dt = dt.datetime.fromisoformat(merged_at.replace("Z", "+00:00"))
        except ValueError:
            continue
        if (now - merged_dt) <= window and (newest is None or merged_dt > newest[0]):
            newest = (merged_dt, merged_at)
    if newest is None:
        return False
    return newest[1]


def merged_pr_signal(issue_number: int, lane: str | None = None,
                     index: list | None = None):
    """Une PR MERGEE citant `#N` est-elle dans la fenetre de 90 jours ?

    TRI-ETAT, meme doctrine que ``has_delivered_signal`` et
    ``open_cover_signal`` :
    - ``str`` : au moins une PR MERGED cite `#N`, `mergedAt` est dans les
      90 derniers jours (jour UTC), et la valeur rendue est ce `mergedAt`
      ISO-8601 le plus recent. La DATE est rendue, pas un simple `True`,
      parce que la surface « PR MERGEE » n'est pas terminale : un
      `[NOT-DELIVERED]` poste APRES cette fusion la revoque (#22987), et
      cette comparaison a besoin de l'instant de fusion ;
    - ``False`` : aucune PR MERGED ne cite `#N`, OU toutes les PRs
      MERGEes qui la citent datent de plus de 90 jours ;
    - ``None`` : la requete a echoue (reseau, 403, payload illisible) --
      l'appelant doit tirer quand meme EN LE DISANT.

    Deux voies (#24823), meme verdict :
    - ``index=None`` (defaut) : recherche serveur PAR NUMERO, voie
      historique. Le `--search "N in:title,body"` est un filtre serveur
      (GitHub ne peut pas tenir la borne de 90 jours cote serveur) ; le
      post-filtre temporel se fait ici, sur le payload limite a 20
      resultats. Meme doctrine d'ancre `#N\\b` que
      ``open_cover_signal`` (post-filtre, #17760) pour eviter les
      collisions de sous-chaine (ex. #11703 vs #1170391).
    - ``index=[...]`` : index local des PRs mergees precharge en phase
      reseau (``merged_prs_index``) -- la reponse est LOCALE et
      concluante (``str`` | ``False``), jamais ``None`` : le corpus est
      la. L'index couvre TOUTE la fenetre sans la limite de 20 du
      ``--search`` serveur : la voie locale est au moins aussi complete.
    """
    now = dt.datetime.now(dt.timezone.utc)
    if index is not None:
        return _newest_merged_citation(index, issue_number, now)
    try:
        out = subprocess.run(
            ["gh", "pr", "list", "--repo", REPO, "--state", "merged",
             "--limit", "20", "--search", f"{issue_number} in:title,body",
             "--json", "number,state,mergedAt,title,body"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=30,
        ).stdout
        prs = json.loads(out)
    except Exception:  # noqa: BLE001 - sonde best-effort ; l'echec est DIT
        return None
    if not isinstance(prs, list):
        return None
    return _newest_merged_citation(prs, issue_number, now)


def merged_prs_index(cache: PayloadCache | None = None,
                     cache_mode: str = "off",
                     cache_status: dict[str, dict[str, Any]] | None = None,
                     ) -> list[dict] | None:
    """Precharge l'index local des PRs MERGEEs sur la fenetre de la sonde.

    #24823 : la sonde par candidat « une PR MERGEE cite-t-elle #N ? » etait
    une recherche serveur PAR NUMERO dans la boucle de tirage -- 41 appels
    `gh pr list --search` mesures sur un tirage de 50 grains. La question se
    repond desormais localement : ce helper precharge le corpus des PRs
    mergees de la fenetre, et ``merged_pr_signal(..., index=...)`` y lit la
    reponse pour CHAQUE numero sans un seul appel reseau.

    La voie du prechargement est ``fetch_merged`` (meme corpus que la mesure
    de livraison du tapis, au-dessus du site d'appel : filtre serveur
    `merged:>=` -- le tri de `gh pr list` etant par CREATION, un filtre
    client laisserait tomber les PRs creees avant la coupe, faux silencieux
    mesure #19209 -- cache PAR TRANCHE #19236). Partager cette voie veut
    dire qu'a chaud l'index ne coute AUCUN appel de plus : la tranche vive
    vient du cache que ``delivery_prs`` vient deja de payer.

    Rend ``None`` quand la passe groupee echoue : l'appelant garde alors
    la sonde reseau par numero (voie historique) et le dit -- un index
    absent ne se lit JAMAIS comme « aucune PR mergee ».
    """
    try:
        prs, fetch_err = fetch_merged(
            MERGED_PR_WINDOW_DAYS,
            now=NOW,
            fields=MERGED_FIELDS_NO_FILES,
            cache=cache,
            cache_mode=cache_mode,
            cache_status=cache_status,
            cache_ttl_seconds=SERIES_CACHE_TTL_SECONDS,
        )
        # Un echec de fetch rend un corpus vide AVEC erreur (`fetch_merged`
        # attrape deja les exceptions). L'index indisponible se declenche
        # sur l'ERREUR, jamais sur un corpus vide (qui est une reponse
        # legitime du serveur -- le depot peut n'avoir rien merge).
        if fetch_err or not isinstance(prs, list):
            return None
        return prs
    except Exception:  # noqa: BLE001 - prechargement best-effort, echec DIT
        return None
    return prs if isinstance(prs, list) else None


def revocation_probe_inert(issue_number: int, lane: str | None = None,
                           merged_at: str | None = None) -> bool:
    """Sonde inerte de revocation : aucune revocation, aucun appel reseau."""
    return False


def revoked_after_merge_signal(issue_number: int, lane: str | None = None,
                               merged_at: str | None = None) -> bool | None:
    """Un `[NOT-DELIVERED]` posterieur a la fusion annule-t-il le signal ? (#22987)

    La surface « PR MERGEE <90j » etait la seule des trois a ne pas se
    retracter. Le label est retire par un sweep, le marqueur de commentaire se
    desarme par `_delivered_state` -- mais une PR fusionnee withholdait le
    candidat **pour toujours**, meme quand le coordinateur avait ecrit apres
    coup que le critere n'etait pas atteint. Cas fondateur : #15002, trois
    `[NOT-DELIVERED]` (dernier 2026-10-25T12:44:47Z, « WER 0,521 contre 0,097
    de reference, verdict NO BEATS ») sous un signal « PR MERGEE » plus ancien.
    Le grain ne revenait jamais sur le tapis, contrairement a ce que la
    revocation annoncait.

    TRI-ETAT, meme doctrine que les autres sondes :
    - ``True`` : une forme de retractation (`_DELIVERED_MARKER_REVOKED_RE`,
      la grammaire en tete de ligne -- une mention en prose ne retracte
      rien) est posterieure a `merged_at` ;
    - ``False`` : aucune retractation posterieure (les anterieures ne
      revoquent rien : c'est le controle negatif de l'issue) ;
    - ``None`` : instant de fusion inconnu, ou lecture impossible. On ne
      fabrique jamais une revocation sur une page blanche.

    C'est un **fail-CLOSED** assume, a l'inverse du fail-OPEN des sondes de
    claim : ici l'echec de lecture n'ouvre pas le grain, il conserve le
    signal existant. L'asymetrie est deliberee -- une PR fusionnee est un
    fait observe, et servir un grain deja livre brule le cycle d'une lane.
    """
    if not isinstance(merged_at, str):
        return None
    try:
        merged_dt = dt.datetime.fromisoformat(merged_at.replace("Z", "+00:00"))
    except ValueError:
        return None
    comments = _snapshot_comments(issue_number)
    if comments is None:
        try:
            out = subprocess.run(
                ["gh", "issue", "view", str(issue_number), "--repo", REPO,
                 "--json", "comments"],
                capture_output=True, text=True, encoding="utf-8", check=True,
                timeout=30,
            ).stdout
            comments = (json.loads(out) or {}).get("comments") or []
        except Exception:  # noqa: BLE001 - sonde best-effort ; l'echec est DIT
            return None
    if not isinstance(comments, list):
        return None
    # Le repli passe par `gh issue view --json comments`, qui rend bien
    # `createdAt` (mesure du 2026-11-04 : `gh issue view 24482 --json
    # comments` -- les cles du commentaire sont `author`, `body`,
    # `createdAt`, `id`, ...). Une revision (Hermes, 2026-11-03) decrivait
    # ici un transport qui n'en rendait pas -- c'etait la PHRASE qui etait
    # erronee, pas le code, et le test « sans horodatage » prouve que
    # l'absence de `createdAt` DISABLE la revocation. Un commentaire sans
    # `createdAt` ne revoque donc rien : le
    # desaccord est assume et documente plutot que comble par une supposition.
    newest_revocation = None
    for comment in comments:
        if not isinstance(comment, dict):
            continue
        body = comment.get("body") or ""
        created = comment.get("createdAt")
        if not isinstance(body, str) or not isinstance(created, str):
            continue
        if not _DELIVERED_MARKER_REVOKED_RE.search(body):
            continue
        try:
            created_dt = dt.datetime.fromisoformat(created.replace("Z", "+00:00"))
        except ValueError:
            continue
        if created_dt > merged_dt and (newest_revocation is None
                                       or created_dt > newest_revocation):
            newest_revocation = created_dt
    return newest_revocation is not None


def delivered_signal_reason(
    item: dict,
    lane: str | None = None,
    probe=None,
    failures: list[int] | None = None,
    merged_pr_probe=None,
    revocation_probe=None,
    skip_marker: bool = False,
    skip_merged_pr: bool = False,
) -> str | None:
    """Pourquoi ecarter ce candidat de l'urne `grain`, ou ``None``.

    Portee : l'urne `grain` SEULE. Deux urnes ne l'appellent jamais --

    - `delivered` (#15069) : elle sert precisement a remettre ces issues aux
      lanes habilitees, pour fermeture ;
    - `umbrella` : le canal label ne marque JAMAIS un EPIC, par decision
      mesuree et ecrite (`.github/workflows/candidate-delivered-advisory.yml`
      L21-24 : « EPICs are excluded ... the checkbox heuristic suggested in
      #10466 was measured firsthand and is UNRELIABLE »). Un commentaire
      « [INFO] candidate-delivered *partiel* » sur un EPIC (#12208 : « L'EPIC
      reste vivante comme parapluie de tracking ») n'est pas un verdict de
      fermeture : une lane n'y claime jamais l'EPIC entier, elle y pioche ou
      y cree un sous-grain (proactive-coordination R5). Ecarter une umbrella
      retirerait une source de grains de CONTENU, l'inverse du but.

    Le label est teste EN PREMIER parce qu'il ne coute rien ; la sonde de
    commentaire n'est atteinte que s'il est absent ; la sonde PR-mergee
    (#19907) n'est atteinte qu'en dernier, parce qu'elle est la plus
    couteuse (meme `gh pr list` que ``open_cover_signal`` mais avec un
    post-filtre temporel). Ce n'est pas une micro-optimisation : c'est ce
    qui fait que 59 des 113 issues signalees du pool du 2026-09-12 sont
    ecartees sans un seul appel reseau.
    """
    if probe is None:
        probe = delivered_probe_inert
    if merged_pr_probe is None:
        merged_pr_probe = merged_pr_probe_inert
    if revocation_probe is None:
        revocation_probe = revocation_probe_inert
    labels = {str(label).casefold() for label in item.get("labels") or []}
    if DELIVERED_LABEL in labels:
        return (
            "SIGNAL LIVRAISON (label `" + DELIVERED_LABEL + "`) : le travail de "
            "cette issue est deja livre. Elle reste servie par l'urne "
            "`delivered` aux lanes habilitees (#15069), jamais comme grain de "
            "production."
        )
    # #22500 point 1 -- `skip_marker` neutralise la surface « commentaire »
    # SANS neutraliser les deux autres : une consolidation dont le marqueur
    # de cloture a plus de 48 h reste ecartee par son LABEL ou par une PR
    # MERGEE recente (une consolidation accumule les PRs : ces deux surfaces
    # disent « un tranche est livree », pas « la consolidation est finie »).
    # `skip_merged_pr` neutralise la surface « PR MERGEE » a son tour, pour
    # la seule classe `consolidation` et seulement quand la derniere
    # livraison par PR est DEJA CONNUE et depasse CONSOLIDATION_LAG_H : une
    # PR fusionnee de plus de 48 h ne dit plus qu'une tranche vient d'etre
    # livree, et la sonde n'a plus rien a mesurer. Le label reste intact,
    # et la voie du tapis ne leve ce court-circuit qu'avec un horodatage
    # connu -- sans lui, la sonde garde son comportement anterieur.
    if not skip_marker:
        verdict = probe(item["number"], lane)
        if verdict == DELIVERED_SIGNAL_UNPROBED:
            return None
        if verdict is None:
            # Fail-OPEN, et rapporte. Traduire cet echec en silence
            # reviendrait a lire << pas de signal >> dans une page blanche --
            # exactement le defaut que ce filtre corrige, deplace d'un cran.
            if failures is not None:
                failures.append(item["number"])
            return None
        if verdict:
            return (
                "SIGNAL LIVRAISON (commentaire `" + DELIVERED_COMMENT_MARKER +
                "` / `[DELIVERED] lane`) : une lane a deja rendu la main sur "
                "cette issue en la refutant, ou l'a cloturee explicitement "
                "(voie 3, #15069/#19907). La re-servir comme grain de "
                "production fait bruler un cycle a la lane qui la recoit."
            )
    # Troisieme surface : PR MERGEE <90j citant `#N` (#19907). Couvre les
    # LIVREURS dont le label a ete retracte par le sweep post-merge et dont
    # aucune lane n'a encore refute (donc pas de marqueur). Cas fondateur
    # c.1450 : #16031 (perf life_compose), label retracte 09/24, servi 28
    # cycles de suite par le tapis narrow-cache. La sonde est partagee
    # avec `open_cover_reason` via le meme `_counted_probe` parent (meme
    # plafond `DELIVERED_SIGNAL_MAX_PROBES`).
    # Court-circuit #22500 : consolidation deja datee de plus de 48 h --
    # ni requete `gh`, ni consommation du budget de sonde, ni repli
    # UNPROBED qui renverrait le candidat sur le tapis sans le servir.
    if skip_merged_pr:
        return None
    merged = merged_pr_probe(item["number"], lane)
    if merged == DELIVERED_SIGNAL_UNPROBED:
        return None
    if merged is None:
        if failures is not None:
            failures.append(item["number"])
        return None
    if merged:
        # #22987 -- la surface « PR MERGEE » n'est pas terminale. Un
        # `[NOT-DELIVERED]` poste apres la fusion la revoque, exactement
        # comme il revoque deja un marqueur de commentaire dans
        # `_delivered_state`. `merged` porte l'instant de fusion quand la
        # sonde nominale repond ; une sonde injectee qui rend `True` (tests
        # existants) n'en porte pas, et la revocation n'est alors pas
        # evaluee -- comportement anterieur preserve.
        revoked = (revocation_probe(item["number"], lane, merged)
                   if isinstance(merged, str) else False)
        if revoked is True:
            return None
        return (
            "SIGNAL LIVRAISON (PR MERGEE <" + str(MERGED_PR_WINDOW_DAYS) +
            "j) : une PR MERGEE recente cite cette issue, la livraison est "
            "faite par cette PR. Le sweep post-merge a retracte le label "
            "`candidate-delivered` (#15744) et aucune lane n'a encore "
            "refute (donc pas de marqueur en commentaire), mais la "
            "livraison est reelle. Cf #19907, cas fondateur c.1450 #16031."
        )
    return None


# --- Gate GPU : le picker consulte le ledger de reservation avant de tirer ----
#
# Le protocole (`docs/coordination/gpu-reservation.md`, section « Liaison
# picker <-> file #1454 ») prescribe depuis c.257 un signal PRE-LAUNCH :
# avant de tirer un grain `training`/`genai` marque GPU-bound, le picker
# appelle `scripts/coordination/ledger/debt_ledger.py check_pending --entity
# <m>#gpu<n>` et passe au suivant si le device est tenu. Le protocole
# l'annoncait ; le CODE ne le faisait pas -- mesure 2026-10-27 (#22747) :
# `git grep -n check_pending scripts/` ne renvoie que le ledger, ses tests
# et la documentation ; zero appelant du cote du picker.
#
# DOCTRINE -- fail-CLOSED, a l'inverse du fail-OPEN des sondes de claim.
# Une observation de device tenu est un fait de CONTENTION MATERIELLE : deux
# lanes qui lancent sur le meme device se marchent dessus (#22456 : le
# premier essai de po-2024 n'a pas ete vu par la regie). Un gate illisible
# ne rend donc jamais « libre » : il rend « illisible », et le grain est
# ecarte avec un motif NOMME -- jamais silencieusement absent.

#: Genres declares GPU-bound. Le protocole laissait l'heuristique « a
#: definir » ; elle est fixee ICI et reprise dans le document. Le genre
#: retenu par `fetch_pool` est celui de l'auteur (tag `Grain:`) quand il
#: existe, sinon l'inference titre+labels -- qui reste « une aide au tri,
#: pas un verdict » (commentaire de `GENRE_RULES`). C'est pourquoi le
#: motif d'un ecart est toujours nomme et toujours porte sur un verdict
#: ECRIT : un grain ecarte n'est jamais un grain absent.
GPU_BOUND_GENRES = frozenset({"training", "genai"})

#: Forme d'entite du ledger : `<machine>#gpu<n>` (meme forme que
#: `_parse_entity_string`, cote ledger).
GPU_ENTITY_RE = re.compile(r"([A-Za-z0-9_.-]+)#gpu(\d+)")

#: Ligne DEDIEE a la cible : `GPU: <machine>#gpu<n>` (debut de ligne,
#: decoration markdown toleree). Le corps d'un grain cite frequemment une
#: entite en CONTEXTE -- « po-2024 avait lance sur `myia-po-2024#gpu0` [...]
#: ce grain tourne sur `myia-ai-01#gpu2` ». Prendre la PREMIERE occurrence du
#: corps designe alors un device qui n'est pas la cible : s'il est libre, le
#: grain passe alors que sa vraie cible est tenue, et le passage est muet
#: (revue ai-01 du 2026-10-27, #22939 point 2). La ligne dediee est la seule
#: forme qui distingue une DECLARATION d'une mention en prose.
GPU_DECLARATION_RE = re.compile(
    r"^[ \t]*[>*+#-]*[ \t]*\**GPU\**[ \t]*:[ \t]*(.+)$",
    re.IGNORECASE | re.MULTILINE,
)

#: Verdicts du gate qui autorisent le tirage (table du document).
GPU_SERVE_VERDICTS = frozenset({"OK_TO_RUN", "RELEASED"})

#: Marqueur nomme par verdict non servable. Les deux premiers sont ceux
#: ecrits par le document (l.140-141) ; les suivants sont nommes ici pour
#: qu'aucun cas ne soit muet.
GPU_VERDICT_MARKER = {
    "NO_OBS": "[SKIP gpu-reservation missing]",
    "HOLD": "[DEFER gpu-reservation hold]",
    "STALE": "[DEFER gpu-reservation stale]",
    "UNPOSTED": "[DEFER gpu-reservation unposted]",
    "GATE_UNREAD": "[DEFER gpu-reservation gate-unreadable]",
    # `UNREADABLE` est le verdict que le transport git rend ROUTINIER sur
    # un siege sans remote `gpu-ledger` (#22755) : le gate refuse de repondre
    # autour d'une source qu'il n'a pas pu lire. Sans marqueur nomme, ce
    # verdict tombeait dans le repli `unknown-verdict` -- un motif qui
    # pretend qu'on ne sait pas, alors que le ledger nomme tres bien son
    # propre verdict et son remede.
    "UNREADABLE": "[DEFER gpu-reservation unreadable]",
    "TARGET_AMBIGUOUS": "[DEFER gpu-reservation target-ambiguous]",
    # Defensif : la resolution rend `TARGET_UNRESOLVED` SANS appeler le gate
    # (cf `gpu_gate_target`), ce marqueur ne sert donc qu'a une sonde qui
    # l'aurait rendu de son propre chef.
    "TARGET_UNRESOLVED": "[DEFER gpu-reservation target-unresolved]",
}

#: Marqueur du grain SERVI faute de cible declaree. Il ne doit pas se
#: confondre avec le marqueur d'ecart ci-dessus : le premier dit « servi,
#: sans reservation a verifier », le second « ecarte ». Un motif qui dit
#: l'inverse de ce qui s'est passe est pire qu'aucun motif.
#: Remede des lectures "gate illisible" (timeout, exception, sortie non-JSON).
#: Il est ecrit pour rester vrai AVANT et APRES #22755 : le cache local est
#: l'autorite tant que le transport git n'est pas en vigueur, et cesse de
#: l'etre quand il l'est. Un remede qui n'affirmerait qu'un des deux etats
#: serait faux dans l'autre -- et le cache n'est plus consultable sur un
#: siege qui n'a pas de remote.
GPU_GATE_READ_REMEDY = (
    "Remede : verifier d'abord que le remote `gpu-ledger` est configure sur "
    "ce siege (`git remote get-url gpu-ledger`) -- apres #22755 c'est la "
    "source primaire et le cache local n'est plus une autorite ; avant, "
    "rafraichir le cache local (debt_ledger.py reduce)."
)

#: Remede propre au verdict `UNREADABLE` : la source primaire n'a pas pu
#: etre lue, et la seule action utile est le geste de siege.
GPU_VERDICT_REMEDY = {
    "UNREADABLE": (
        "Remede : configurer le remote `gpu-ledger` du siege "
        "(`git remote add gpu-ledger <url>`) puis rejouer le tirage -- le "
        "cache local n'est pas une source de remplacement de la branche "
        "`ops/gpu-ledger`."
    ),
}

GPU_UNRESOLVED_NOTE = (
    "[INFO gpu-reservation target-unresolved] aucune cible GPU declaree "
    "pour ce grain : la porte n'a aucun device a proteger et le grain est "
    "SERVI. Poser une ligne `GPU: <machine>#gpu<n>` dans le corps de "
    "l'issue (ou tirer avec `--gpu-entity`) pour que la reservation soit "
    "verifiee avant lancement."
)

#: Etats de resolution de la cible.
GPU_TARGET_RESOLVED = "RESOLVED"
GPU_TARGET_AMBIGUOUS = "AMBIGUOUS"
GPU_TARGET_NONE = "NONE"


def gpu_gate_probe_inert(item, args):
    """Sonde INERTE : le gate n'est pas consulte.

    Meme doctrine que `delivered_probe_inert` : un test unitaire ne doit
    emettre aucune requete par candidat tire. Le retour `None` signifie
    « aucune mesure » -- ce n'est PAS un verdict, et le grain reste
    servable.

    ATTENTION a la distinction que ces deux retours portent : `None` = la
    SONDE n'a pas tourne (inert, test) ; `("GATE_UNREAD", ...)` = la SONDE a
    tourne et n'a pas pu lire (reel, production). Le second ecarte le grain
    (fail-CLOSED), le premier ne le fait pas.
    """
    return None


def gpu_body_entities(body: str) -> list[str]:
    """Entites `<machine>#gpu<n>` citees dans le corps, dans l'ordre, dedup.

    C'est une lecture de PROSE : elle ne distingue pas une cible d'une
    mention de contexte. La resolution (`gpu_gate_target`) s'en sert
    seulement quand le corps n'a pas de ligne dediee, et refuse des qu'il y
    en a plusieurs.
    """
    out: list[str] = []
    for m in GPU_ENTITY_RE.finditer(body or ""):
        entity = f"{m.group(1)}#gpu{m.group(2)}"
        if entity not in out:
            out.append(entity)
    return out


def gpu_declared_entities(body: str) -> list[str]:
    """Entites declarees sur une ligne dediee `GPU: <machine>#gpu<n>`.

    Une declaration est une INTENTION, pas une citation : c'est la seule
    forme qui permette de trancher entre « la cible » et « le device dont on
    parle ». Plusieurs lignes dediees nommant des entites distinctes ne
    tranchent plus rien -- l'appelant doit alors refuser, pas choisir
    (cf `gpu_gate_target`).
    """
    out: list[str] = []
    for line in GPU_DECLARATION_RE.finditer(body or ""):
        for m in GPU_ENTITY_RE.finditer(line.group(1)):
            entity = f"{m.group(1)}#gpu{m.group(2)}"
            if entity not in out:
                out.append(entity)
    return out


def gpu_option_entities(args) -> list[str]:
    """Entites offertes par `--gpu-entity` (option repetable), dedup."""
    out: list[str] = []
    for raw in (getattr(args, "gpu_entity", None) or []):
        entity = str(raw).strip()
        if entity and entity not in out:
            out.append(entity)
    return out


def gpu_target_entities(item, args) -> list[str]:
    """(compat) toutes les entites resolues, corps puis option.

    Vue PLATE, sans verdict : elle ne dit rien de l'ambiguite. Le gate passe
    par `gpu_gate_target`, qui la porte.
    """
    entities = gpu_body_entities((item or {}).get("body") or "")
    for entity in gpu_option_entities(args):
        if entity not in entities:
            entities.append(entity)
    return entities


def gpu_gate_target(item, args):
    """Rend `(kind, entity, candidates)` : la cible que le gate protege.

    Ordre de resolution, du plus sur au plus faible :

    1. la **ligne dediee** `GPU: <machine>#gpu<n>` du corps -- l'auteur a
       declare sa cible ;
    2. **une** entite citee dans le corps en prose -- non ambigue par le
       nombre, donc utilisable ;
    3. l'option `--gpu-entity` du tirage -- la cible que la lane offre ;
    4. rien.

    `AMBIGUOUS` des que 2 entites DISTINCTES apparaissent dans une meme
    source (ligne dediee ou prose). Ce n'est pas une prudence gratuite :
    choisir la premiere est exactement le passage muet que la revue a
    releve, et un refus nomme est reversible la ou un passage ne l'est pas.

    `NONE` n'est PAS un refus : absence de cible n'est pas un device tenu.
    Le grain est servi, et le fait est NOMME (`GPU_UNRESOLVED_NOTE`).
    """
    body = (item or {}).get("body") or ""
    declared = gpu_declared_entities(body)
    if declared:
        if len(declared) > 1:
            return (GPU_TARGET_AMBIGUOUS, None, declared)
        return (GPU_TARGET_RESOLVED, declared[0], declared)
    prose = gpu_body_entities(body)
    if prose:
        if len(prose) > 1:
            return (GPU_TARGET_AMBIGUOUS, None, prose)
        return (GPU_TARGET_RESOLVED, prose[0], prose)
    option = gpu_option_entities(args)
    if option:
        return (GPU_TARGET_RESOLVED, option[0], option)
    return (GPU_TARGET_NONE, None, [])


def gpu_gate_probe(item, args):
    """Consulte le gate GPU et rend `(verdict, raison)`.

    Jamais `None` : une lecture impossible rend `("GATE_UNREAD", motif)`, et
    le grain est alors ecarte (fail-CLOSED) plutot que servi par defaut.

    Le verdict est lu dans le JSON, JAMAIS dans le code de sortie : le code
    est ambigu (`NO_OBS` sort 0 et doit pourtant ecarter ; `STALE` et une
    erreur d'usage sortent tous deux 2). La source du verdict est le
    ledger `gpu-reservation` (commande `check_pending`).
    """
    kind, entity, candidates = gpu_gate_target(item, args)
    if kind == GPU_TARGET_AMBIGUOUS:
        return ("TARGET_AMBIGUOUS",
                "plusieurs cibles GPU distinctes et aucune ne fait foi : "
                + ", ".join(candidates) + ". Ecrire une ligne dediee "
                "`GPU: <machine>#gpu<n>` dans le corps pour designer la cible")
    if kind == GPU_TARGET_NONE:
        return ("TARGET_UNRESOLVED",
                "aucune cible GPU resolue pour ce grain : ni ligne dediee "
                "`GPU: <machine>#gpu<n>` ni entite unique dans le corps, ni "
                "`--gpu-entity` au tirage")
    ledger = pathlib.Path(__file__).resolve().parent / "coordination" / "ledger" / "debt_ledger.py"
    cmd = [sys.executable, str(ledger), "check_pending",
           "--ledger", "gpu-reservation", "--entity", entity, "--json"]
    lane = getattr(args, "lane", None)
    if lane:
        cmd += ["--my-lane", str(lane)]
    try:
        proc = _run_bounded(cmd, timeout=_clamp_timeout(30),
                             env=_utf8_child_env())
    except subprocess.TimeoutExpired:
        return ("GATE_UNREAD",
                f"{entity} : le gate (check_pending) n'a pas repondu dans le "
                "delai. " + GPU_GATE_READ_REMEDY)
    except Exception as exc:  # noqa: BLE001 - diagnostic best-effort
        return ("GATE_UNREAD",
                f"{entity} : gate illisible ({type(exc).__name__}). Remede : "
                "verifier que scripts/coordination/ledger/debt_ledger.py est "
                "executable. " + GPU_GATE_READ_REMEDY)
    try:
        payload = json.loads(proc.stdout or "")
    except Exception:  # noqa: BLE001 - sortie non-JSON = gate illisible
        payload = None
    if not isinstance(payload, dict) or not payload.get("verdict"):
        return ("GATE_UNREAD",
                f"{entity} : reponse illisible du gate (rc={proc.returncode}). "
                + GPU_GATE_READ_REMEDY)
    verdict = str(payload["verdict"])
    reason = str(payload.get("reason") or "").strip()
    return (verdict, f"{entity} : {verdict} -- {reason}".rstrip(" -"))


def gpu_gate_reason(item, args, probe=None, notes=None) -> str | None:
    """Rend la cause (texte) si le candidat ne doit PAS etre servi.

    `None` = le grain est servable. Le texte porte le marqueur nomme du
    verdict, l'entite, la source du verdict et la raison brute -- jamais de
    silence : un grain ecarte est un grain DIT.

    Deux cas sont decides SANS consulter le gate, parce que la question
    qu'il pose n'a pas de sujet :

    * cible **ambigue** (2 entites distinctes, ou plusieurs lignes dediees
      qui se contredisent) -- refus NOMME, fail-CLOSED : on ne choisit pas
      a la place de l'auteur ;
    * cible **absente** -- le grain est SERVI, et le fait est depose dans
      `notes` (marqueur `GPU_UNRESOLVED_NOTE`). L'absence de cible n'est pas
      un device tenu : ecarter tout le genre `training`/`genai` faute d'une
      entite nommee aurait retire 41 grains du tapis sans proteger un seul
      device (mesure du 2026-10-27, revue #22939 point 1).
    """
    if (item or {}).get("genre") not in GPU_BOUND_GENRES:
        return None
    kind, _entity, candidates = gpu_gate_target(item, args)
    if kind == GPU_TARGET_AMBIGUOUS:
        return (f"{GPU_VERDICT_MARKER['TARGET_AMBIGUOUS']} plusieurs cibles "
                f"GPU distinctes : {', '.join(candidates)} -- aucune ne fait "
                "foi, et prendre la premiere ferait verifier un device qui "
                "n'est pas celui du grain. Ecrire une ligne dediee "
                "`GPU: <machine>#gpu<n>` dans le corps (ou n'en citer qu'une) "
                "puis relancer le tirage. Candidat remplace dans la meme urne.")
    if kind == GPU_TARGET_NONE:
        if notes is not None:
            notes.append({"number": (item or {}).get("number"),
                          "cause": GPU_UNRESOLVED_NOTE})
        return None
    reader = probe if probe is not None else gpu_gate_probe_inert
    measured = reader(item, args)
    if measured is None:
        # SONDE non injectee : aucune mesure, aucun verdict.
        return None
    verdict, reason = measured
    if verdict in GPU_SERVE_VERDICTS:
        return None
    marker = GPU_VERDICT_MARKER.get(
        verdict, "[DEFER gpu-reservation unknown-verdict]")
    remedy = GPU_VERDICT_REMEDY.get(verdict, "")
    tail = f" {remedy}" if remedy else ""
    return (f"{marker} {reason}. Source du verdict : ledger "
            "gpu-reservation (`check_pending`). Une experience GPU ne part "
            "pas sur un device dont l'etat n'est pas etabli ("
            "docs/coordination/gpu-reservation.md, « Liaison picker <-> file "
            "#1454 »). Candidat remplace dans la meme urne." + tail)


def open_cover_inert(issue_number: int) -> str:
    """Sonde inerte : aucune PR couvrante, aucun appel reseau.

    Defaut de ``draw_unclaimed`` pour la sonde de couverture, meme doctrine
    que ``delivered_probe_inert`` : un appel direct ou un test unitaire ne
    doit pas emettre de requete `gh` par candidat tire.
    """
    return ""


def open_cover_signal(issue_number: int) -> str | None:
    """Une PR OUVERTE couvre-t-elle deja cette issue ?

    TRI-ETAT, meme doctrine que ``has_delivered_signal`` : ``""`` = aucune
    PR ouverte couvrante ; une descriptor-string (``"PR #12519 [draft]
    (+1 autre(s) : #12530)"``) = au moins une PR ouverte cite ``#N`` ;
    ``None`` = la requete a echoue (reseau, 403, payload illisible) et
    l'appelant doit tirer quand meme EN LE DISANT.

    Requete et priorite identiques a ``recent_delivery`` (#12504) : une PR
    OUVERTE dit « quelqu'un y est en ce moment, ton claim sera void » ; une
    PR fermee-sans-fusion n'atteste de rien et est ignoree explicitement.
    Arbitrage #16589 (ai-01, 2026-09-17) : ce signal monte AU MEME RANG que
    candidate-delivered -- le candidat couvert est ECARTE et remplace dans
    son urne, pas seulement annote.
    """
    try:
        out = subprocess.run(
            ["gh", "pr", "list", "--repo", REPO, "--state", "all",
             "--limit", "20", "--search", f"{issue_number} in:title,body",
             "--json", "number,state,isDraft,title,body"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=30,
        ).stdout
        prs = json.loads(out)
    except Exception:  # noqa: BLE001 - sonde best-effort ; l'echec est DIT
        return None
    # Post-filtre `#N\b` (#17760, arbitrage ai-01 2026-09-25) : la recherche
    # GitHub matche un NOMBRE NU en sous-chaine -- 11703 apparie c.1170301
    # ou #1170391 -- et les petits numeros des EPICs se retrouvent faux
    # couverts (10/91 mesures, 11 %). Une PR ouverte ne couvre l'issue QUE
    # si son titre ou son body citent `#N` borne par un mot. GitHub ne peut
    # pas faire ce discriminant cote serveur ; quand le filtre ne trouve
    # pas d'ancre, le candidat est CONSERVE, jamais ecarte.
    anchor = re.compile(rf"#{issue_number}\b")
    opened = [
        pr for pr in prs
        if pr.get("state") == "OPEN"
        and anchor.search((pr.get("title") or "") + "\n" +
                          (pr.get("body") or ""))
    ]
    if not opened:
        return ""
    first = min(opened, key=lambda pr: pr["number"])
    others = [pr["number"] for pr in opened
              if pr["number"] != first["number"]]
    descriptor = f"PR #{first['number']}"
    if first.get("isDraft"):
        descriptor += " [draft]"
    if others:
        descriptor += " (+{} autre(s) : {})".format(
            len(others), ", ".join(f"#{x}" for x in others))
    return descriptor


def open_cover_signal_complete(issue_number: int) -> str | None:
    """Une PR OUVERTE couvre-t-elle cette issue ? (enumeration COMPLETE)

    Meme REGLE que `open_cover_signal` -- l'ancre `#N` bornee par un mot,
    lue sur le titre et le body d'une PR OUVERTE -- mais lue sur
    l'ENUMERATION COMPLETE des PRs ouvertes (#21757, critere 4) au lieu du
    resultat d'une RECHERCHE serveur plafonnee a 20 resultats. La
    recherche reste consultee pour le DESCRIPTEUR (mention `[draft]`, PRs
    suivantes), afin que la phrase produite reste identique a celle
    d'aujourd'hui ; c'est l'enumeration complete qui DECIDE de la
    couverture.

    Repli : si l'enumeration complete est indisponible, on rend la sonde
    d'aujourd'hui -- le fail-OPEN est conserve (le candidat est conserve
    quand rien n'est trouve), et l'issue est signalee par la sonde.

    Le descripteur est construit depuis la meme enumeration complete : cette
    fonction n'emets donc aucune recherche GitHub par candidat. Une enumeration
    incomplete (plafond franchi, delai) n'est PAS une preuve d'absence : dans
    ce cas on utilise la sonde historique, qui reste fail-OPEN et dite.
    """
    try:
        prs = _complete_open_prs()
    except Exception:  # noqa: BLE001 - repli sur la sonde d'aujourd'hui
        return open_cover_signal(issue_number)
    anchor = re.compile(rf"#{issue_number}\b")
    covered = [
        pr for pr in prs
        if anchor.search((pr.get("title") or "") + "\n" + (pr.get("body") or ""))
    ]
    if not covered:
        return ""
    first = min(covered, key=lambda pr: pr["number"])
    others = [pr["number"] for pr in covered
              if pr["number"] != first["number"]]
    out = f"PR #{first['number']}"
    if first.get("isDraft"):
        out += " [draft]"
    if others:
        out += " (+{} autre(s) : {})".format(
            len(others), ", ".join(f"#{x}" for x in others))
    return out


def open_cover_reason(
    item: dict,
    probe=None,
    failures: list[int] | None = None,
) -> str | None:
    """Pourquoi ecarter ce candidat de l'urne `grain` (PR ouverte couvrante).

    Portee : l'urne `grain` SEULE, et seulement APRES le filtre de
    livraison (le label/marqueur reste premier : un travail deja livre
    prime sur un travail en cours). Le garde ne dit pas « ne fais jamais
    ce travail » -- il dit « ton claim serait VOID au moment ou tu le
    poserais » : la lane qui veut malgre tout prendre le grain lit la PR
    couvrante et reclaime en le disant (``recent_delivery`` reste le filet
    fail-OPEN quand la sonde n'a pas pu etre faite).
    """
    if probe is None:
        probe = open_cover_inert
    verdict = probe(item["number"])
    if verdict == DELIVERED_SIGNAL_UNPROBED:
        return None
    if verdict is None:
        # Fail-OPEN, et rapporte -- meme doctrine que delivered_signal_reason.
        if failures is not None:
            failures.append(item["number"])
        return None
    if verdict:
        return (
            f"TRAVAIL EN COURS : {verdict} OUVERTE couvre cette issue -> "
            "claim probablement VOID ; verifier la PR couvrante AVANT d'y "
            "retourner (le diff peut rester incomplet)"
        )
    return None



def _delivered_resolved_short_cause(cause: str) -> str:
    """Motif court une-ligne pour la sortie `ECARTE (delivered-resolved)`.

    #19907 acceptance 2 : la ligne par candidat porte un MOTIF, pas
    seulement un numero. Les causes longues de ``withheld`` sont des
    phrases pedagogiques -- on extrait le discriminateur (label /
    commentaire / PR mergee / marqueur recent) et rien d'autre, pour que
    la ligne tienne sans repli.
    """
    m = re.search(r"SIGNAL LIVRAISON \(([^)]+)\)", cause)
    if m:
        return m.group(1).replace("`", "").strip()
    if cause.startswith("LIVRAISON (recent)"):
        return "marqueur de cloture sur le dernier commentaire"
    return (cause.split(" : ", 1)[0] or "cause illisible")[:60]


def print_delivered_resolved_lines(withheld: list, indent: str = "") -> None:
    """Une ligne `ECARTE (delivered-resolved): #N -- motif` par candidat.

    #19907 acceptance 2 : le rapport agrege (« N candidat(s) ECARTE(S) »)
    reste pour le decompte, mais chaque candidat ecarte pour LIVRAISON a
    droit a SA ligne AVANT les picks servis -- c'est la seule forme qu'un
    consommateur (lane, audit, mesure d'acceptance) peut compter sans
    re-deriver les causes. Les autres familles de retrait (EN COURS,
    BLOQUE, DWELL) ne sont pas des livraisons et ne figurent pas ici.
    """
    for it, cause in withheld:
        if not cause.startswith("LIVRAISON"):
            continue
        print(f"{indent}ECARTE (delivered-resolved): #{it['number']} -- "
              f"{_delivered_resolved_short_cause(cause)}")


def print_frozen_resolved_lines(withheld: list, indent: str = "") -> None:
    """Une ligne `ECARTE (gel): #N -- <source>` par candidat gele (#19309).

    Distincte de `print_delivered_resolved_lines` : le gel n'est pas une
    livraison. Un candidat gele est ecarte par un VETO du coordinateur, et
    la sortie doit le dire -- sinon la lane lit une liste de candidats
    servis et ne voit pas pourquoi celui-ci manque.
    """
    for it, cause in withheld:
        if not cause.startswith("GEL ("):
            continue
        source = cause[len("GEL ("):].split(")")[0]
        print(f"{indent}ECARTE (gel): #{it['number']} -- regle {source} "
              f"(degel : retirer la ligne `[FROZEN]` du corps, ou poster "
              f"`[UNFROZEN]` depuis une lane habilitee)")


def print_delivered_signal_report(
    withheld: list,
    state: dict,
    include_delivered: bool,
) -> None:
    """Rend compte du filtre de livraison : ecartes, non lus, non sondes.

    Extrait de ``main`` pour etre testable sans harnais complet : les trois
    etats (ecarte / lecture en echec / non sonde) ont trois messages
    DIFFERENTS et deux d'entre eux sont des fail-OPEN. Les confondre
    reviendrait a lire un silence comme une couverture -- le defaut exact que
    ce filtre corrige, deplace d'un cran.

    #19768 : la sortie distingue les ecarts par marqueur recent
    (`[DELIVERED]` / `[RELEASED]` / `[FROZEN]` sur le DERNIER
    commentaire, hors budget de sonde) des ecarts par sonde pleine
    (label `candidate-delivered` ou marqueur `[INFO] candidate-delivered`
    historique). Les deux sont des clotures, mais le premier a
    fonctionne SANS epuiser le budget -- c'est ce que l'issue #19768
    attend comme mesure avant/apres dans le body de la PR.
    """
    if include_delivered:
        return
    dropped = [it for it, cause in withheld
               if cause.startswith("LIVRAISON (recent)")]
    if dropped:
        numbers = ", ".join(f"#{it['number']}" for it in dropped)
        print(f"Filtre recent (#19768) : {len(dropped)} candidat(s) "
              f"ECARTE(S) HORS BUDGET : {numbers}.")
        print("   Marqueur de cloture sur le DERNIER commentaire "
              "([DELIVERED] / [RELEASED] / [FROZEN] / [INFO] "
              "candidate-delivered) : le tapis a")
        print("   elimine ces clotures SANS consommer une sonde de la "
              "borne `DELIVERED_SIGNAL_MAX_PROBES`. C'est le filtre bon")
        print("   marche de #19768 -- mesure avant/apres : comparer avec")
        print("   le nombre de candidats non prenables servis avant le "
              "fix (cf. ticket #19768).")
    dropped_full = [it for it, cause in withheld
                    if cause.startswith("LIVRAISON :")]
    if dropped_full:
        numbers = ", ".join(f"#{it['number']}" for it in dropped_full)
        print(f"Signal de livraison : {len(dropped_full)} candidat(s) "
              f"ECARTE(S) de l'urne grain : {numbers}.")
        print("   Label `" + DELIVERED_LABEL + "` ou commentaire `"
              + DELIVERED_COMMENT_MARKER + "` -- le travail est deja livre ;")
        print("   les re-servir comme grain ferait bruler un cycle a la lane "
              "qui")
        print("   les recoit. Urne `delivered` et `--include-delivered` "
              "restent")
        print("   les deux chemins pour les traiter.")
    inprogress = [it for it, cause in withheld
                  if cause.startswith("EN COURS")]
    if inprogress:
        numbers = ", ".join(f"#{it['number']}" for it in inprogress)
        print(f"Signal de couverture : {len(inprogress)} candidat(s) "
              f"ECARTE(S) de l'urne grain : {numbers}.")
        print("   Une PR OUVERTE couvre deja l'issue -- un claim dessus serait")
        print("   probablement VOID (arbitrage #16589 : meme rang que "
              "candidate-delivered).")
    failed = sorted(set(state.get("failures") or []))
    if failed:
        numbers = ", ".join(f"#{num}" for num in failed)
        print(f"!! signal de livraison NON LU sur {numbers} "
              f"({len(failed)} candidat(s)) : la lecture n'a pas pu etre faite")
        print("   (reseau, 403, payload illisible). Le tirage est MAINTENU et")
        print("   ces candidats sont CONSERVES -- une lecture qui n'a pas")
        print("   ABOUTI n'est PAS une absence de signal. Verifier a la main")
        print("   (`gh issue view <N> --comments`) avant de produire dessus.")
    cover_failed = sorted(set(state.get("cover_failures") or []))
    if cover_failed:
        numbers = ", ".join(f"#{num}" for num in cover_failed)
        print(f"!! sonde de couverture NON LUE sur {numbers} "
              f"({len(cover_failed)} candidat(s)) : la recherche de PR "
              "n'a pas abouti")
        print("   (reseau, 403, payload illisible). Le tirage est MAINTENU et")
        print("   ces candidats sont CONSERVES -- une lecture qui n'a pas")
        print("   ABOUTI n'est PAS une absence de PR couvrante. Verifier")
        print("   (`gh pr list --state all --search \"<N> in:title,body\"`) "
              "avant de produire dessus.")
    if state.get("budget_hit"):
        print(f"!! signal de livraison/couverture NON SONDE au-dela de "
              f"{DELIVERED_SIGNAL_MAX_PROBES} sondes : le plafond PARTAGE "
              "(commentaire + PR couvrante) est atteint, la fin de l'urne "
              "n'a pas ete verifiee. Les candidats")
        print("   non sondes sont CONSERVES (fail-open).")
        # #16589 (releve po-2025 du 2026-11-03) : quand un plafond a coupe
        # la sonde, un `withheld` vide N'EST PAS un etat propre -- c'est un
        # etat inconnu. Les ecartes deja listes sont une borne inferieure.
        print("   Les ecartes listes ci-dessus sont une BORNE INFERIEURE : "
              "d'autres livraisons non")
        print("   sondees peuvent rester dans l'urne servie.")
    if (dropped or dropped_full or failed or cover_failed or inprogress
            or state.get("budget_hit")):
        print()


def print_claim_unread_report(unread, lane: str | None = None) -> None:
    """Rend compte des claims NON LUS -- la moitie manquante du fail-OPEN.

    Le tirage sert un candidat dont le claim n'a pas pu etre lu : c'est la
    bonne doctrine (refuser un grain faute d'avoir pu verifier son claim
    fabriquerait un faux BLOQUE). Le SILENCE qui l'accompagnait, lui, ne
    l'etait pas : le candidat partait avec un statut de claim INCONNU, sans
    que le rendu le distingue d'un claim verifie libre (#20265). Le signal de
    livraison donne le patron -- il annonce deja sa lecture ratee
    (``state["failures"]``) ; le claim fait de meme.

    Ne PAS confondre avec un controle ABSENT : ``--no-check-claims`` et un
    tirage sans lane rendent le meme code de repli sans qu'aucune lecture ait
    ete tentee. Ce cas ne se signale pas -- une banniere y serait une fausse
    alerte a chaque tirage sans lane. L'appelant ne passe donc que les
    numeros d'une lecture TENTEE ET ECHOUEE.
    """
    numbers = sorted(set(unread or []))
    if not numbers:
        return
    joined = ", ".join(f"#{num}" for num in numbers)
    print(f"!! claim NON LU sur {joined} ({len(numbers)} candidat(s)) : la "
          "lecture n'a pas pu etre faite")
    print("   (reseau, 403, payload illisible). Le tirage est MAINTENU et ces")
    print("   candidats sont CONSERVES (fail-OPEN assume) -- on ne refuse pas un")
    print("   grain faute d'avoir pu verifier son claim. Le statut est INCONNU,")
    print("   pas libre : verifier avant d'editer")
    hint = ("--lane " + lane if lane else "--lane <machine:workspace>")
    print(f"   (`python scripts/check_lane_claim.py <N> {hint}`).")


def print_gpu_target_unresolved(notes, indent: str = "") -> None:
    """Rend compte des grains GPU-borneS SERVIS sans cible declaree.

    Meme doctrine que `print_claim_unread_report` : ce qui a ete SERVI sans
    mesure doit se lire comme tel, pas se fondre dans un tirage muet. Ici le
    grain n'est PAS ecarte -- c'est voulu (aucun device n'est designe, donc
    il n'y a rien a proteger) -- mais le silence ferait croire que la porte
    a verifie une reservation, ce qui est faux.

    A distinguer d'un ecart : ces numeros ne sont pas dans `withheld`.
    """
    entries = [e for e in (notes or []) if isinstance(e, dict)]
    if not entries:
        return
    numbers = ", ".join(f"#{e.get('number')}" for e in entries[:5])
    extra = "" if len(entries) <= 5 else f", ... (+{len(entries) - 5})"
    print(f"{indent}Gate GPU : {len(entries)} grain(s) GPU-borne(s) "
          f"SERVI(S) sans cible declaree ({numbers}{extra}).")
    print(f"{indent}   Aucun device n'etait designe : il n'y avait rien a "
          "proteger, et rien n'a ete verifie. Poser une ligne")
    print(f"{indent}   `GPU: <machine>#gpu<n>` dans le corps du grain (ou "
          "tirer avec `--gpu-entity`) pour que la reservation soit consultee.")


def print_container_unread_report(unread, lane: str | None = None) -> None:
    """Rend compte des etats de LIVRAISON DU CONTENEUR NON LUS.

    Le pendant exact de `print_claim_unread_report`, pour la sonde qui lit le
    DERNIER commentaire d'une umbrella : une lecture en echec laisse le
    fail-OPEN servir le candidat (on ne refuse pas un grain faute d'avoir pu
    lire un commentaire), mais le conteneur peut porter un marqueur
    `[INFO] candidate-delivered` -- et rien, dans la sortie, ne le distinguait
    d'un conteneur libre.

    Mesure #17528 (2026-10-26) : l'EPIC a ete servi quatre fois en cinq jours
    alors que quatre lanes y avaient repose le meme marqueur ; la lecture du
    dernier commentaire avait echoue (reseau, 403, payload illisible) et le
    fail-OPEN, sans signal, a resservi un conteneur deja livre.

    Ne PAS confondre avec un controle ABSENT : une lecture non tentee
    (budget epuise) ne passe pas par ce chemin -- seule une lecture TENTEE et
    ECHOUEE est signalee.
    """
    numbers = sorted(set(unread or []))
    if not numbers:
        return
    joined = ", ".join(f"#{num}" for num in numbers)
    print(f"!! etat de LIVRAISON DU CONTENEUR NON LU sur {joined} "
          f"({len(numbers)} candidat(s)) : le dernier commentaire n'a pas pu "
          "etre lu")
    print("   (reseau, 403, payload illisible). Le tirage est MAINTENU "
          "(fail-OPEN assume) -- mais le")
    print("   conteneur peut PORTER un marqueur `[INFO] candidate-delivered` : "
          "verifier avant d'editer")
    print("   (le conteneur peut deja etre livre -- mesurer avant de le servir).")


def print_marker_unread_report(unread, lane: str | None = None) -> None:
    """Rend compte des etats de LIVRAISON (marqueur RECENT) NON LUS.

    Troisieme pendant de `print_claim_unread_report` et
    `print_container_unread_report` : la sonde du marqueur RECENT
    (`has_recent_delivery_marker`) rend `None` sur echec de lecture -- et
    ce `None` etait, avant, **indistinguable d'un « pas de marqueur »** dans
    le rapport.

    Mesure #17528 (2026-10-26, session jumelle `coursia-2-25`) : le picker a
    signale `403` sur deux candidats de ce meme run (« claim NON LU sur
    #15604, #21092 : reseau, 403, payload illisible ») -- le quota GraphQL
    etait epuise. L'echec de la SONDE DE MARQUEUR, lui, n'etait nomme nulle
    part : c'est la que se cachait la quatrieme livraison en double.

    La sonde du marqueur RECENT et celle du marqueur de CONTENEUR lisent le
    meme fil : un echec de l'une predit l'echec de l'autre. Les deux sont
    donc rapportees -- separement, parce que leurs verdicts ne se
    confondent pas (marqueur de cloture / declaration de conteneur livre).
    """
    numbers = sorted(set(unread or []))
    if not numbers:
        return
    joined = ", ".join(f"#{num}" for num in numbers)
    print(f"!! marqueur de LIVRAISON NON LU sur {joined} "
          f"({len(numbers)} candidat(s)) : le dernier commentaire n'a pas pu "
          "etre lu")
    print("   (reseau, 403, payload illisible). Le tirage est MAINTENU "
          "(fail-OPEN assume) -- mais le")
    print("   candidat peut PORTER un marqueur de cloture (`[DELIVERED]` / "
          "`[FROZEN]` /")
    print("   `[INFO] candidate-delivered`) : verifier avant d'editer.")


def print_frozen_unread_report(unread, lane: str | None = None) -> None:
    """Rend compte des etats de GEL NON LUS (#24516).

    Quatrieme pendant de `print_claim_unread_report`,
    `print_container_unread_report` et `print_marker_unread_report` : la
    sonde de GEL (`has_frozen_marker`) rend `None` sur echec de lecture --
    et ce `None` est **indistinguable d'un « pas de gel »** pour
    l'operateur qui lit la sortie.

    Le gel est un veto TRANSVERSAL : il ecarte le candidat de TOUTES les
    classes. Un gel non lu laisse donc passer un candidat que le gel aurait
    ecarte -- c'est le fail-OPEN le plus costly du tapis, parce que l'item
    est alors servi par une lane qui ne sait pas qu'il est gele.

    Ce que la sonde lit : le corps de l'issue (regle A) et le fil (regle B).
    L'echec de lecture vient soit du reseau (403, payload illisible), soit
    d'une surface absente du cache local (corps non porte par le pool, fil
    hors de l'instantane de la passe).

    Meme doctrine que les trois autres rapports : le fail-OPEN est assume
    (le tirage est maintenu), mais le **silence** ne l'est pas. Ce rapport
    existe aussi pour une raison de COHERENCE : sur `main`, l'etat de gel
    non lu etait publie dans le JSON (`frozen_signal.unread`) sans jamais
    etre dit en texte -- alors que les cinq lectures voisines ont chacune
    leur rapport `!! ... NON LU`.
    """
    numbers = sorted(set(unread or []))
    if not numbers:
        return
    joined = ", ".join(f"#{num}" for num in numbers)
    print(f"!! etat de GEL NON LU sur {joined} "
          f"({len(numbers)} candidat(s)) : le gel n'a pas pu etre lu")
    print("   (reseau, 403, payload illisible, ou surface absente du cache "
          "local). Le tirage est")
    print("   MAINTENU (fail-OPEN assume) -- mais le candidat peut PORTER un "
          "gel du coordinateur")
    print("   (`[FROZEN]` dans le corps ou dans le fil) : verifier avant "
          "d'editer.")


def print_belt_budget_report(budget_hit: bool) -> None:
    """Rend compte de l'epuisement du budget de sondes de livraison (#19969).

    Le plafond de sondes reste un plafond de COUT : au-dela, la sonde de
    livraison rend UNPROBED. Mais un candidat dont la livraison n'a pas ete
    lue n'est plus SERVI (c2817) : il est ecarte comme « a sonder », car la
    lane y porterait un ordre de claim sur un travail jamais lu (mesure
    c3128 : #23500 et #25375, deja livres). Ce qui n'est PAS assume, c'est le
    **silence** : une mesure qui echoue doit se dire, sinon la lane lit un
    « pas de signal » la ou la sonde n'a simplement pas eu lieu. L'issue
    #19969 demande explicitement que la banniere reste imprimee quand le
    budget tombe -- « la mesure ne doit pas devenir silencieuse en se
    repariant ».

    La banniere est un helper (comme `print_claim_unread_report`) pour que
    ce contrat soit **verifiable sans reseau** : un test appelle la fonction
    avec True et False, et le texte rendu est compare. Un test qui
    appellerait `main()` de bout en bout payerait une minute de reseau
    pour verifier trois lignes de `print`.

    Le texte a change avec c2817 (le candidat au-dela du plafond n'est plus
    servi) ; le comparatif de chaine reste un test de non-regression sur la
    banniere elle-meme.
    """
    if not budget_hit:
        return
    print("   Plafond de sondes de livraison atteint : les candidats")
    print("   au-dela ne sont pas sondes et ne sont donc PAS servis")
    print("   (a sonder) -- cf c2817 et check_unaddressed_nits.")


def draw_verdict(pool_error: str | None) -> str:
    """La phrase du verdict quand la lecture du pool n'a PAS abouti (#17038).

    Un pool vide MESURE et un pool NON MESURE ne se disent pas avec le meme
    vocabulaire : le premier est un etat du pool, le second un etat de
    l'instrument. Les confondre est exactement le defaut -- la lane lit un
    zero comme « rien a faire » et s'arrete sur un pool qu'elle n'a pas vu.
    Rend une chaine vide quand la lecture a abouti (rien a dire).
    """
    if not pool_error:
        return ""
    return (f"TIRAGE NON MESURE : {pool_error}.\n"
            f"   Aucune voie n'a lu le pool -- ce n'est PAS « aucun candidat ».\n"
            f"   Ne pas conclure « pool vide » ni « veille » : re-mesurer\n"
            f"   (`gh api rate_limit`) puis relancer. rc={RC_POOL_UNMEASURED} pour\n"
            f"   que l'appelant fail-closed au lieu de lire un zero.")


def print_empty_draw_notice(withheld: list, picks: list,
                            include_delivered: bool) -> None:
    """Une poignee epuisee route vers le pool global, jamais vers l'idle."""
    if picks:
        return
    print("FILE LOCALE EPUISEE : aucun candidat libre dans cette poignee.")
    if not include_delivered and any(
            cause.startswith(("LIVRAISON", "EN COURS"))
            for _, cause in withheld):
        print("   Une partie a deja ete livree ou est couverte par une PR")
        print("   ouverte ; elle ne doit pas etre reproduite.")
    if any(cause.startswith("GEL (") for _, cause in withheld):
        print("   Un candidat est GEL (veto du coordinateur) : il ne peut pas")
        print("   etre servi tant que le gel n'est pas leve.")
    print("   Claims, livraisons et urnes autorisees restent proteges. Enchainer")
    print("   immediatement sur la deep-queue ou le fallback global de la lane.")
    print("   Une poignee locale epuisee ne termine jamais la session.")
    print()


def _csv_values(groups: list[str] | None) -> list[str]:
    """Flatten repeatable comma-separated CLI values, ignoring empty fields."""
    return [
        value.strip()
        for group in groups or []
        for value in group.split(",")
        if value.strip()
    ]


def filter_candidates(
    items: list[dict],
    *,
    exclude_issues: set[int] | None = None,
    required_labels: set[str] | None = None,
    excluded_labels: set[str] | None = None,
    min_age_days: int | None = None,
    max_age_days: int | None = None,
    min_idle_days: int | None = None,
    max_idle_days: int | None = None,
    urns: set[str] | None = None,
) -> tuple[list[dict], dict[str, Any]]:
    """Apply factual local filters and return an exact exclusion funnel."""
    exclude_issues = exclude_issues or set()
    required_labels = {label.casefold() for label in required_labels or set()}
    excluded_labels = {label.casefold() for label in excluded_labels or set()}
    urns = urns or set(URN_NAMES)
    checks = [
        ("exclude_issue", lambda item, labels: item["number"] in exclude_issues),
        # #26893 : une issue dont le body DECLARE l'exemption « Hors flotte »
        # (#17713) n'est pas un grain de lane -- la raison est nommee dans
        # l'entonnoir, jamais tuee. La prose qui mentionne une session hors
        # flotte ne declare rien (cf. tapis_hors_flotte.py).
        ("hors_flotte", lambda item, labels: tapis_hors_flotte is not None
         and tapis_hors_flotte.hors_flotte_declaration(item.get("body"))
         is not None),
        ("require_label", lambda item, labels: not required_labels.issubset(labels)),
        ("exclude_label", lambda item, labels: bool(excluded_labels & labels)),
        ("min_age_days", lambda item, labels: min_age_days is not None
         and item["age"] < min_age_days),
        ("max_age_days", lambda item, labels: max_age_days is not None
         and item["age"] > max_age_days),
        ("min_idle_days", lambda item, labels: min_idle_days is not None
         and item["idle"] < min_idle_days),
        ("max_idle_days", lambda item, labels: max_idle_days is not None
         and item["idle"] > max_idle_days),
        ("urns", lambda item, labels: item["klass"] not in urns),
    ]
    excluded = {name: 0 for name, _ in checks}
    examples: dict[str, list[int]] = {name: [] for name, _ in checks}
    kept = []
    for item in items:
        labels = {str(label).casefold() for label in item.get("labels", [])}
        for name, rejects in checks:
            if rejects(item, labels):
                excluded[name] += 1
                if len(examples[name]) < 5:
                    examples[name].append(item["number"])
                break
        else:
            kept.append(item)
    excluded = {name: count for name, count in excluded.items() if count}
    examples = {name: values for name, values in examples.items() if values}
    return kept, {
        "initial": len(items),
        "final": len(kept),
        "excluded_total": len(items) - len(kept),
        "excluded": excluded,
        "examples": examples,
        "by_urn": {
            name: sum(1 for item in kept if item["klass"] == name)
            for name in sorted(URN_NAMES)
        },
    }


def filter_candidates_with_continuity(
    items: list[dict],
    *,
    exclude_issues: set[int] | None = None,
    required_labels: set[str] | None = None,
    excluded_labels: set[str] | None = None,
    min_age_days: int | None = None,
    max_age_days: int | None = None,
    min_idle_days: int | None = None,
    max_idle_days: int | None = None,
    urns: set[str] | None = None,
) -> tuple[list[dict], dict[str, Any]]:
    """Filtre une poignee, puis relache les filtres etroits si elle est vide.

    Le repli est borne a une seconde passe. Il conserve les exclusions d'issues
    deja refutees et les urnes autorisees ; claims et signaux de livraison sont
    encore verifies ensuite par ``draw_unclaimed``. Age, inactivite et labels
    orientent un tirage, ils ne peuvent pas devenir un verdict terminal-idle.
    """
    kwargs = {
        "exclude_issues": exclude_issues,
        "required_labels": required_labels,
        "excluded_labels": excluded_labels,
        "min_age_days": min_age_days,
        "max_age_days": max_age_days,
        "min_idle_days": min_idle_days,
        "max_idle_days": max_idle_days,
        "urns": urns,
    }
    kept, funnel = filter_candidates(items, **kwargs)
    relaxable = any((
        required_labels,
        excluded_labels,
        min_age_days is not None,
        max_age_days is not None,
        min_idle_days is not None,
        max_idle_days is not None,
    ))
    if kept or not items or not relaxable:
        funnel["fell_back"] = False
        return kept, funnel

    fallback, fallback_funnel = filter_candidates(
        items,
        exclude_issues=exclude_issues,
        urns=urns,
    )
    if not fallback:
        funnel["fell_back"] = False
        return kept, funnel
    fallback_funnel["fell_back"] = True
    fallback_funnel["fallback_final"] = len(fallback)
    fallback_funnel["first_pass"] = funnel
    return fallback, fallback_funnel


def requested_filter_funnel(funnel: dict[str, Any]) -> dict[str, Any]:
    """Retourne la passe qui porte les filtres effectivement demandes."""
    return funnel.get("first_pass", funnel)


# Une issue portant l'une de ces etiquettes se consomme sans delai : le
# dwell existe pour empecher l'emballement d'audit, pas pour retarder un
# correctif de securite ou une regression qui casse main.
#
# Les synonymes FR sont la par PROSPECTIVE, pas par constat : mesure du
# 2026-08-29, `gh label list` ne rend qu'UNE etiquette de cette famille sur
# le depot (`security`) -- aucune etiquette FR d'urgence n'existe
# aujourd'hui. Le concern (review NanoClaw sur #13466) porte donc sur le
# jour ou quelqu'un en creera une : sur un depot dont les issues sont
# redigees en francais, `urgence` ou `securite` est la forme qu'on ecrira
# spontanement, et le bypass echouerait alors en SILENCE -- une issue
# vraiment urgente retenue 24 h par un garde cense l'exempter. Le cout de
# la prevention est une ligne ; celui de la detection serait un incident.
URGENT_LABELS = {"urgent", "blocker", "security", "regression", "p0",
                 "critical", "hotfix",
                 # variantes FR (accentuees et nues : les etiquettes
                 # GitHub acceptent les deux graphies)
                 "urgence", "bloquant", "securite", "sécurité",
                 "regression-fr", "régression", "critique"}

# Une zone qui a recu ce nombre de notebooks NEUFS sur la fenetre est saturee.
ZONE_SATURATION_MIN = 3


def _hours_old(created: str) -> float:
    born = dt.datetime.fromisoformat(created.replace("Z", "+00:00"))
    return max(0.0, (NOW - born).total_seconds() / 3600.0)


def admissibility(item: dict, balance: dict | None,
                  issue_to_family: dict[int, str] | None,
                  dwell_hours: float = DWELL_HOURS_DEFAULT) -> str | None:
    """None = admissible. Sinon la CAUSE du refus, redigee pour etre citee.

    Deux causes, et une seule est un veto dur sur la parite -- voir plus bas
    pourquoi la parite stricte n'en est pas un.
    """
    labels_lc = {str(x).lower() for x in item.get("labels", [])}
    if not (labels_lc & URGENT_LABELS):
        h = _hours_old(item.get("created_at") or NOW.isoformat())
        if h < dwell_hours:
            return ("DWELL : creee il y a {:.0f} h, seuil {:.0f} h. "
                    "Une issue d'audit ouverte ce matin n'a pas encore ete "
                    "confrontee au reste du pool -- c'est ce delai qui "
                    "distingue depiler d'emballer.".format(h, dwell_hours))

    fam = resolve_family(item, issue_to_family or {},
                         tuple((balance or {}).keys()), balance)
    if fam and item.get("polarity") == EXPANSION:
        z = (balance or {}).get(fam) or {}
        nb = z.get("new_notebooks", 0)
        con = z.get(CONSOLIDATION, 0)
        if nb >= ZONE_SATURATION_MIN and con == 0:
            msg = ("ZONE SANS REMEDE : {} a recu {} notebooks neufs sur la "
                   "fenetre et le vivier ouvert ne contient AUCUN grain de "
                   "consolidation. Ce grain en ajoute un de plus. Ouvrir ou "
                   "prendre un grain de consolidation de cette zone d'abord."
                   .format(fam, nb))
            # Ou le faux positif se cacherait, s'il y en a un : "aucun grain
            # de consolidation" est une lecture du LEXIQUE de polarite, pas
            # une lecture des intentions. Un grain NEUTRAL de la meme zone
            # peut etre une consolidation que le lexique a manquee -- on les
            # nomme pour que le refus soit refutable sur pieces, au lieu
            # d'etre a croire sur parole.
            neutres = (z.get("neutral_issues") or [])[:5]
            if neutres:
                msg += (" A verifier avant d'y croire : {} grain(s) NEUTRAL "
                        "ouvert(s) dans cette zone ({}) -- si l'un d'eux est "
                        "une consolidation que le lexique a manquee, le "
                        "remede existe et ce refus est un faux positif."
                        .format(z.get(NEUTRAL, 0),
                                ", ".join("#" + str(n) for n in neutres)))
            return msg
    return None


# Pourquoi le veto porte sur `con == 0` et non sur la parite stricte
# `con >= exp`, alors que le mandat user dit bien "autant ... que" :
# la parite stricte se mesure sur le vivier OUVERT, et consommer un grain de
# consolidation le FERME -- donc le retire du vivier et degrade le ratio.
# Un veto sur `con >= exp` punirait donc la zone precisement quand elle vient
# de faire ce qu'on lui demandait. Le veto porte sur le cas non ambigu (aucun
# remede n'existe) ; la parite graduelle reste MESUREE et affichee
# (verdict DESEQUILIBRE), parce qu'elle vise la redaction des EPICs -- c'est
# au coordinateur d'y repondre en ouvrant des grains, pas au worker d'y buter.

def normalize_prev_genres(value: str | list[str] | tuple[str, ...] | set[str] | None
                          ) -> set[str]:
    """Genres deja consommes dans la session, depuis scalaire/repetitions/CSV.

    L'ancien contrat etait scalaire. Accepter encore une chaine simple rend la
    migration transparente ; les virgules et ``|`` portent la multiplicite.
    """
    if not value:
        return set()
    groups = [value] if isinstance(value, str) else value
    return {
        genre.strip()
        for group in groups
        for part in str(group).split("|")
        for genre in part.split(",")
        if genre.strip()
    }


def weight(item: dict, prev_genre: str | list[str] | tuple[str, ...] | set[str] | None,
           visits: dict[int, int] | None = None,
           series: dict[str, dict] | None = None,
           issue_to_family: dict[int, str] | None = None,
           delivery: dict[int, float] | None = None,
           long_visits: dict[int, int] | None = None) -> float:
    """Trois facteurs, tous doux, tous explicables en une ligne.

    Trop de ponderation reproduirait une monoculture avec des etapes en plus :
    on se limite a ce que les gates du variation-protocol demandent deja.
    """
    # Anciennete : sert "faire refluer doucement" -- la traine est la ou le
    # compte s'accumule. 6 mois pesent ~4x une issue de la semaine.
    w = 1.0 + math.log2(1.0 + item["age"] / 7.0)
    # Delaissement (#18203 geste 3) : on mesure les jours depuis la DERNIERE
    # LIVRAISON (derniere PR mergée qui cite l'issue, ou `age` si rien), pas
    # depuis le dernier `updatedAt`. Un commentaire de bot, un ping de
    # dispatch ou un claim remettent `updatedAt` à zéro sans livraison, et
    # le facteur de poids en etait trompé (cf. mesure du 28/09/2026 dans
    # #18203 : 11 des 80 issues froides avaient un `updatedAt` < 3 jours).
    # Le champ `idle` reste utilise par les filtres `--min-idle-days` /
    # `--max-idle-days` (fraicheur de surface, garde anti-flood) ; le facteur
    # de poids utilise `idle_since_delivery` (fraicheur de livrable).
    idle_factor = item.get("idle_since_delivery", item["idle"])
    w *= 1.0 + math.log2(1.0 + idle_factor / 14.0)
    # G-VAR-3 au tirage plutot qu'en HOLD a posteriori. Tous les genres deja
    # consommes dans la session restent penalises : guard -> docs -> guard ne
    # doit pas redevenir libre au troisieme tirage (#14704).
    if item["genre"] in normalize_prev_genres(prev_genre):
        w *= 0.25
    # G-VAR-1 : le plancher exige DEEP/MED **et** CONTENU.
    if item["genre"] in CONTENU:
        w *= 2.0
    # Affluence de FLOTTE : combien de PRs mergees citent deja cette issue sur
    # la fenetre, toutes lanes confondues. C'est le facteur qui manquait --
    # l'anciennete et le delaissement remontent le fond du pool, mais rien ne
    # redescendait la tete. Un sujet qui a deja recu dix grains aujourd'hui n'a
    # pas besoin du onzieme ; un sujet a zero visite garde son poids intact.
    seen = (visits or {}).get(item["number"], 0)
    if seen:
        w /= 1.0 + math.log2(1.0 + seen / VISITS_SCALE)
    item["visits"] = seen
    # Affluence longue (#16625) : meme forme douce, fenetre longue. Le compte
    # 24 h ci-dessus garde son role anti-collision intra-journee ; celui-ci
    # porte la MEMOIRE -- une reprise apres 12 h d'arret de flotte ne rend
    # pas son poids plein au sujet deja frequente (acceptance 4 de #16625).
    seen_long = (long_visits or {}).get(item["number"], 0)
    if seen_long:
        w /= 1.0 + math.log2(1.0 + seen_long / LONG_VISITS_SCALE)
    item["visits_long"] = seen_long
    # Saturation de ZONE : le facteur que le compteur par issue ne peut pas
    # porter, parce qu il est defait par le partitionnement. Une fille NEUVE
    # (age 0, idle 0, aucune visite) herite ici du poids de la zone que sa
    # FRATRIE sature -- le cas exact des 9 paires de #12373. La remontee par
    # `parent` est indispensable : sans elle l amortissement ne mord que sur
    # les issues DEJA travaillees, donc jamais sur la prochaine instance.
    fam = resolve_family(item, issue_to_family or {}, tuple(series or ()),
                         series)
    nb_new = 0
    if fam:
        nb_new = ((series or {}).get(fam) or {}).get("new_notebooks", 0)
    if nb_new:
        # La saturation pousse dans les DEUX sens. Une zone qui vient de
        # recevoir cinq notebooks n'a pas besoin du sixieme -- elle a besoin
        # d'etre consolidee. Amortir sans ce miroir ecrasait le remede avec
        # le mal : mesure du 2026-08-28, #12607 (le tracker de consolidation
        # de la zone saturee) tombait a 0.36x comme les paires qu'il devait
        # solder.
        factor = 1.0 + math.log2(1.0 + nb_new / SERIES_SCALE_DEFAULT)
        if item.get("polarity") == CONSOLIDATION:
            w *= factor
        elif item.get("polarity") == EXPANSION:
            w /= factor
        else:
            w /= 1.0 + (factor - 1.0) / 2.0
    item["family"] = fam
    item["family_new_notebooks"] = nb_new
    # Age de derniere livraison reelle (#15491) : UMBRELLAS seulement -- c'est
    # un signal de distribution entre EPICs, pas un bonus par grain. Neutre
    # (1.0) tant que --delivery-boost-max vaut 0 : Phase 1 instrumente, la
    # composition ne bouge pas.
    if delivery and item.get("klass") == "umbrella":
        w *= delivery.get(item["number"], 1.0)
    return w


def draw(items: list[dict], n: int, rng: random.Random,
         prev_genre: str | list[str] | tuple[str, ...] | set[str] | None,
         visits: dict[int, int] | None = None,
         series: dict[str, dict] | None = None,
         issue_to_family: dict[int, str] | None = None,
         delivery: dict[int, float] | None = None,
         long_visits: dict[int, int] | None = None) -> list[dict]:
    """Tirage pondere sans remise (Efraimidis-Spirakis : cle = u^(1/w))."""
    if not items:
        return []
    keyed = []
    for it in items:
        w = weight(it, prev_genre, visits, series, issue_to_family, delivery,
                   long_visits)
        u = rng.random() or 1e-12
        keyed.append((u ** (1.0 / w), w, it))
    keyed.sort(key=lambda t: t[0], reverse=True)
    picked = []
    for _, w, it in keyed[:n]:
        it = dict(it)
        it.pop("body", None)
        it["weight"] = round(w, 2)
        it.setdefault("visits", 0)
        it.setdefault("visits_long", 0)
        # Signal parking (#16625) : le pick porte le statut de veine deja
        # ouverte -- c'est ici que la mesure devient une consigne, visible
        # par la lane au tirage ET par le coordinateur au provisionnement.
        it["parking"] = it.get("visits_long", 0) >= PARKING_SIGNAL_THRESHOLD
        it.setdefault("family", None)
        it.setdefault("family_new_notebooks", 0)
        it.setdefault("polarity", "neutral")
        picked.append(it)
    return picked


# Codes machine du verdict de claim (utilises par le tapis roulant belt).
# Le tapis ne s'appuie QUE sur ces 4 chaines ; tout autre verdict tombe dans
# la categorie par defaut ``UNCHECKED`` et declenche une verification au fil
# de l'eau. La phrase humaine reste jointe pour affichage / log.
CLAIM_CODE_FREE = "FREE"
CLAIM_CODE_FREE_STALE = "FREE_STALE"
CLAIM_CODE_OWNED_BY_ME = "OWNED_BY_ME"
CLAIM_CODE_BLOCKED = "BLOCKED"
# #14300 -- occupation IMPLICITE : aucune autre lane n'a pose de marqueur,
# mais une PR OUVERTE d'une autre lane reference le grain (l'incident
# #14259 : deux lanes sur le meme fichier, organe CLEAR, zero marqueur).
# Consomme par le tirage comme BLOCKED (candidat remplace) -- la lecon du
# 2026-09-14 est que l'emission ne suffit pas, la consommation fait le garde.
CLAIM_CODE_IMPLICIT = "IMPLICIT"
# #22983 -- `UNCHECKED` est SUPPRIME : son seul producteur etait le
# fail-OPEN du transport `subprocess` sur timeout (#21436). Ni le transport
# ni le fail-OPEN par mur de temps ne subsistent.
CLAIM_CODE_ERROR = "ERROR"
# #25873 -- occupation BORNÉE : le belt appelle la sonde SANS --paths, et un
# claim d'une autre lane qui porte des chemins (paths:) n'occupe que LES
# fichiers qu'il nomme, jamais l'issue entière. Ce grain est SERVI (pas retenu
# comme BLOCKED) avec la liste des chemins occupés : la lane y travaille HORS
# de ce périmètre. Ne confond pas avec BLOCKED : le claim borné est le
# mécanisme de partage par périmètre du protocole.
CLAIM_CODE_FREE_OCCUPIED = "FREE_OCCUPIED"
# #23500 (remede 1, copie jumeale livree en roo-extensions PR #4472) -- le
# verdict FREE mesure l'ABSENCE DE CLAIM, pas l'absence d'activite. La phrase
# « libre » se lit « personne ne travaille dessus », alors que le contrat
# (lane-claim-protocol, section « Prémisse d'identité ») ne garantit que «
# personne ne l'a réservé ». Le libellé rend ce que le tirage mesure.
# Seule la phrase humaine change : les codes machine et la surface JSON
# ne bougent pas.
CLAIM_HUMAN_FREE = "aucun claim (activite non mesuree)"
# #22983 -- fail-CLOSED du tapis : l'instantane local ne peut pas servir la
# fenetre de claims. Le tapis ne complete pas a la volee et ne sert aucun
# grain ; il le dit. Meme phrase pour tous les numeros : une panne unique,
# pas N verdicts divergents.
CLAIM_HUMAN_SNAPSHOT_ABSENT = (
    "instantane local indisponible : claim non lu (fail-CLOSED, aucun grain servi)")
# #23500 (remede 2, jambe « worktrees nommes ») -- L1356 demande, avant tout
# claim, d'inspecter les worktrees ORPHELINS nommes pour l'issue : la
# compaction efface le souvenir du travail, pas le disque. Le verdict FREE ne
# derive donc plus du SEUL protocol de claim -- cette jambe est mesuree.
#
# La mesure est LOCALE (`git worktree list --porcelain`), sans appel reseau,
# lue UNE fois par processus, HORS DU REDUCTEUR : depuis #22983, `check_claims`
# ne lance aucun enfant. L'analyse -- et la POLITIQUE de la jambe (elle
# NOMME le grain sans le RETENIR) -- sont dans
# `scripts/coordination/named_worktrees.py`.
CLAIM_HUMAN_WORKTREE_NAMED = (
    "servable -- worktree nomme pour le grain : {refs} (L1356) -- une "
    "session anterieure y travaille peut-etre : verifier avant d'ecrire")

# #23500 (remede 2) -- code machine de la jambe « worktrees nommes ».
# DISTINCT de `CLAIM_CODE_FREE_OCCUPIED` (#25873 : ce sont les CHEMINS occupes
# par un claim borne), qui n'est pas consommable par le tableau : le
# reutiliser RETIENDRAIT le grain sur ce chemin, contre la politique « nomme
# sans retenir ».
CLAIM_CODE_FREE_NAMED = "FREE_NAMED"


def _apply_named_worktree_leg(
        verdicts: dict[int, tuple[str, str]]) -> dict[int, tuple[str, str]]:
    """Nomme les grains dont un worktree porte le numero (#23500, L1356).

    Le code machine change (`FREE_NAMED`, service conserve) et la phrase
    lisible avec : le grain n'est plus presente comme « libre », et le travail
    anterieur reste visible. La MESURE a ete faite HORS du reducteur : ici,
    aucun processus n'est lance -- `check_claims` ne doit plus en lancer
    depuis #22983.
    """
    if named_worktrees is None:
        return verdicts
    return named_worktrees.apply(
        verdicts, (CLAIM_CODE_FREE, CLAIM_CODE_FREE_STALE),
        CLAIM_CODE_FREE_NAMED, CLAIM_HUMAN_WORKTREE_NAMED)


def _summarize_claim(out: str, returncode: int) -> tuple[str, str]:
    """Reduit la sortie de ``check_lane_claim.py`` a un verdict (code, humain).

    Retourne un tuple ``(code, human)`` :
    - ``code`` ∈ {FREE, FREE_STALE, OWNED_BY_ME, BLOCKED, UNCHECKED, ERROR}
      est consommable par machine (le tapis roulant belt l'utilise pour
      decider de servir ou retenir -- le motif de TEST du 6e point
      CHANGES_REQUESTED #18836, post-c.56).
    - ``human`` est la phrase lisible prete a etre affichee.

    La sortie melange une phrase humaine (uniquement quand c'est bloque) puis
    un objet JSON. Prendre la premiere ligne telle quelle affichait ``{`` des
    que le grain etait libre -- soit exactement le cas ou le tirage a besoin
    d'un verdict lisible. On lit donc le JSON, qui porte les deux cas.
    """
    brace = out.find("{")
    if brace != -1:
        # ``raw_decode`` et pas ``loads`` : la sortie porte une phrase humaine
        # APRES l'objet (``CLEAR: no other lane claims #N.``), et ``loads``
        # echoue sur ce suffixe -- c'est ce qui laissait passer un ``{``.
        try:
            data, _ = json.JSONDecoder().raw_decode(out[brace:])
        except json.JSONDecodeError:
            data = None
        if isinstance(data, dict):
            # #25873 -- SCOPED_OCCUPIED: le belt a appelé la sonde SANS --paths
            # et TOUS les claims des autres lanes sont bornés (chemins vivants).
            # Le grain est SERVI avec ces chemins occupés, PAS retenu : `blocking`
            # est non vide ici (ce sont les lanes bornées), donc ce test doit
            # précéder le `blocking` ci-dessous, sinon le grain serait à tort
            # classé BLOCKED.
            occupied = data.get("occupied_paths") or {}
            if occupied:
                refs = "; ".join(
                    f"{ln} : {', '.join(paths)}"
                    for ln, paths in sorted(occupied.items()))
                return (CLAIM_CODE_FREE_OCCUPIED,
                        f"servable -- chemins occupés : {refs} "
                        f"(travailler hors de ce périmètre)")
            blocking = data.get("blocking_lanes") or []
            if blocking:
                return CLAIM_CODE_BLOCKED, "BLOQUE par " + ", ".join(blocking)
            # #22687 constat 2 -- le plafond #22500 rend exit 1 cote producteur
            # mais n'ecrit RIEN dans blocking_lanes (une discipline de visite
            # n'est pas une collision de lane) : sans lire la cle, la sonde
            # solitaire d'une fille plafonnee concluait FREE en ignorant le
            # rouge. La cause est le LITTERAL de l'organe (prefixe
            # ``PLAFOND EPIC (#22500)``), jamais reformulee ici.
            cap_cause = data.get("epic_visit_cap")
            if cap_cause:
                return CLAIM_CODE_BLOCKED, "PLAFOND : " + str(cap_cause)
            # review 5429946072 : le claim de l'APPELANT est teste AVANT
            # l'occupation implicite -- un grain deja marque par la lane qui
            # tire est OWNED_BY_ME, une PR tierce citee en passant ne doit
            # pas le faire sortir de l'urne comme IMPLICIT.
            if data.get("my_active_claim"):
                return CLAIM_CODE_OWNED_BY_ME, "deja claim par cette lane"
            implicit = data.get("implicit_occupation") or []
            if implicit:
                refs = ", ".join(
                    "#{} ({})".format(i.get("number"),
                                      i.get("lane") or "lane illisible")
                    for i in implicit)
                return (CLAIM_CODE_IMPLICIT,
                        f"PR ouverte d'une autre lane : {refs}")
            stale = data.get("stale_claims") or []
            if stale:
                return (CLAIM_CODE_FREE_STALE,
                        f"aucun claim actif (claim perime : "
                        f"{', '.join(map(str, stale))})")
            return CLAIM_CODE_FREE, CLAIM_HUMAN_FREE
    first = out.strip().splitlines()
    if first:
        return CLAIM_CODE_ERROR, first[0][:60]
    return CLAIM_CODE_ERROR, f"exit={returncode}"


def _utf8_child_env() -> dict:
    """Environnement pour un enfant **Python** dont on lit le stdout en UTF-8.

    ``encoding="utf-8"`` cote parent ne dit que comment le parent DECODE ; il
    ne dit rien de ce que l'enfant ENCODE. Un `python` enfant dont stdout est
    un tube choisit ``locale.getpreferredencoding()`` -- cp1252 sur un Windows
    francais. Le parent recoit alors du cp1252 et le decode en UTF-8 : tout
    caractere non-ASCII leve ``UnicodeDecodeError`` et tue le thread lecteur.

    Mesure (Windows FR) : un enfant imprimant un tiret cadratin rend l'octet
    isole 0x97 (cp1252) sans cette variable -- invalide en UTF-8, c'est
    exactement l'octet sur lequel le picker plantait -- et la sequence
    0xE2 0x80 0x94 avec. ``check_lane_claim.py`` rend precisement des verdicts
    en francais accentue ("claim perime", "deja claim par cette lane").

    ``PYTHONIOENCODING`` est la seule variable qui traverse la frontiere de
    process : elle instruit l'ENFANT, la ou le hook pre-commit du depot
    ("refuse NEW text=True without encoding=") ne peut regarder que le parent.
    """
    return {**os.environ, "PYTHONIOENCODING": "utf-8"}


def _summarize_claim_from_batch(json_payload: dict, n: int) -> tuple[str, str]:
    """Remappe un verdict batch (FREE/BLOCKED/IMPLICIT/ERROR) sur les codes
    internes du picker.

    Le mode batch (#19643 / PR #21373 v3) sort un JSON `{results: {N:
    {code, human, exit, ...}}}`. Le code est une des 4 valeurs
    `_summarize_run_check_output` (FREE, BLOCKED, IMPLICIT, ERROR) ;
    on les remappe sur les codes internes `CLAIM_CODE_*` consommés par
    `draw_unclaimed`. La nuance OWNED_BY_ME / FREE_STALE est portee par
    d'autres jambes (comment parser du picker, hors batch) -- le batch
    est une borne superieure du cout, pas une degradation.
    """
    if not isinstance(json_payload, dict):
        return CLAIM_CODE_ERROR, "(batch: payload non-dict)"
    res = json_payload.get("results", {}).get(str(n))
    if not isinstance(res, dict):
        return CLAIM_CODE_ERROR, f"(batch: pas de verdict pour #{n})"
    code = res.get("code", "ERROR")
    human = res.get("human", code) or code
    # #25873 -- SCOPED_OCCUPIED (sortie 0, code FREE) avec chemins occupés :
    # SERVI avec la liste des chemins (travailler hors de ce périmètre), pas
    # retenu. Doit précéder le remap FREE ci-dessous, sinon le grain perdrait
    # la liste d'occupation.
    occupied = res.get("occupied_paths") or {}
    if occupied:
        refs = "; ".join(
            f"{ln} : {', '.join(paths)}"
            for ln, paths in sorted(occupied.items()))
        return (CLAIM_CODE_FREE_OCCUPIED,
                f"servable -- chemins occupés : {refs} "
                f"(travailler hors de ce périmètre)")
    if code == "FREE":
        return CLAIM_CODE_FREE, CLAIM_HUMAN_FREE
    if code == "BLOCKED":
        return CLAIM_CODE_BLOCKED, human
    if code == "IMPLICIT":
        return CLAIM_CODE_IMPLICIT, human
    if code == "ERROR":
        # #23098 -- un `ERROR` qui **nomme** son bloquant n'est pas un
        # verdict muet : l'organe a repondu, et sa reponse dit qu'une
        # autre lane tient le grain. Le fail-open (servable par defaut)
        # ne couvre que la classe reellement muette -- refuseroit un grain
        # faute d'avoir pu le verifier. Ici il a ete verifie, et la
        # reponse est negative : le grain est bloque.
        if res.get("blocker_named"):
            return (CLAIM_CODE_BLOCKED,
                    "bloquant nomme par l'organe : " + human)
        return CLAIM_CODE_ERROR, human
    return CLAIM_CODE_ERROR, f"(batch: code {code} inconnu)"


def _claims_none(cause: str) -> None:
    """#22983 -- nommer sur stderr la cause d'un rendu ``None``, puis None.

    Le refus fail-CLOSED du tapis etait intermittent sans dire pourquoi :
    un ``return None`` muet laisse departager a l'aveugle un lecteur
    absent, un instantane perime (TTL 1800 s) et une exception avalee.
    Le comportement est INCHANGE (None, l'appelant tranche) ; seule la
    cause est publiee, avec le prefixe ``[22983]`` grep-able.
    """
    print(f"[22983] voie en processus indisponible : {cause}",
          file=sys.stderr, flush=True)
    return None


def _claims_in_process(
    numbers: list[int],
    lane: str,
    open_prs_cache: str | None = None,
    *,
    local_only: bool = False,
) -> dict[int, tuple[str, str]] | None:
    """Verdicts de claims calcules EN PROCESSUS, depuis l'instantane (#22630).

    Le LECTEUR est importe dans le processus du tapis et alimente par
    l'instantane local (`scripts/coordination/gh_snapshot.py`) : **meme code
    de reduction** que la CLI (`check_issues_batch`, `_run_check`), meme
    reducteur de verdict (`_summarize_claim_from_batch`,
    `_summarize_claim`), aucune lecture GitHub par candidat.

    #22983 -- le transport `subprocess` est retire : il n'y a plus de repli
    historique. Rend None si la voie n'est pas disponible (module absent,
    instantane illisible, exception) ; l'appelant tranche alors. Chaque
    sortie None NOMME sa cause sur stderr (prefixe ``[22983]``) : un refus
    fail-CLOSED intermittent doit etre diagnosticable, pas devine.

    #22983 (v3) -- en mode STRICT, le refus est **par numero** : les
    numeros que l'instantane sert sont servis, et les autres rendent
    `BLOCKED` avec leur MOTIF (absent / perime / payload absent). Le
    refus reste fail-CLOSED, mais il ne condamne plus les numeros que
    l'instantane prouve.
    """
    if not numbers:
        return {}
    try:
        clc = _claim_reader_module()   # insere `scripts/` dans sys.path
        gh_snapshot = _gh_snapshot_module()
    except Exception as exc:  # noqa: BLE001 - l'appelant tranche (fail-CLOSED)
        return _claims_none(
            f"import lecteur/instantane en echec "
            f"({type(exc).__name__}: {exc})")
    import contextlib
    import io
    # #22983 (v3) -- le refus STRICT est PAR NUMERO (voir la branche
    # STRICT plus bas). Hors STRICT, l'instantane est rafraichi : il sert
    # la fenetre entiere, et aucun refus nominatif n'a de motif a porter.
    _refuses: dict[int, str] = {}
    _servables = list(numbers)
    try:
        if local_only:
            # #22983 -- mode STRICT : l'instantane est lu TEL QUEL. Le
            # rafraichissement est la phase reseau, qui precede le tirage :
            # ici, on ne complete pas a la volee (None => fail-CLOSED).
            # L'instantane de la PASSE est lu d'abord : c'est le plus
            # frais, et c'est celui que la phase reseau vient d'ecrire.
            snapshot = (globals().get("_BELT_SNAPSHOT")
                        or gh_snapshot.load_snapshot(REPO))
            clc.set_snapshot(snapshot)
            # #22983 (v3) -- le refus STRICT est PAR NUMERO, pas par
            # fenetre.
            #
            # La validite de l'instantane est une propriete PAR ISSUE
            # (`serves()` : un stamp frais par issue, ET les commentaires
            # de cette issue) ; l'appliquer a la fenetre entiere faisait
            # qu'UN seul numero perime refusait TOUS les autres. Mesure
            # du 09/11 (run c3010 de cette lane, sur `main` a jour) : 11
            # numeros perimes sur 70, et « 0 retenu(s), 70 witheld » --
            # le tapis servait ZERO grain pour une fenetre dont 59
            # numeros etait lisibles.
            #
            # On interroge donc `serves()` NUMERO PAR NUMERO -- le
            # predicat canonique, avec son propre contrat -- plutot que de
            # reputer sa validite dans le tapis : le contrat de
            # l'instantane reste porte par un seul code. Le refus reste
            # fail-CLOSED, mais il devient PROPRE : un numero dont
            # l'instantane ne prouve rien est refuse avec son MOTIF, et
            # les autres sont servis.
            _ttl = getattr(gh_snapshot, "DEFAULT_TTL_SECONDS", 1800)
            stamps = ((snapshot.get("meta") or {})
                      .get("comment_stamps") or {})
            comments = (snapshot.get("comments") or {})
            _manque, _perime, _autres = [], [], []
            _refuses: dict[int, str] = {}
            _servables = []
            for n in numbers:
                key = str(n)
                if gh_snapshot.serves(snapshot, [int(n)]):
                    _servables.append(n)
                    continue
                stamp = stamps.get(key)
                if not isinstance(stamp, (int, float)):
                    _manque.append(key)
                    cause = "absent de l'instantane (jamais lu)"
                elif (time.time() - stamp) > _ttl:
                    _perime.append(key)
                    cause = (f"perime (stamp plus vieux que le TTL de "
                             f"{int(_ttl)} s)")
                elif key not in comments:
                    _autres.append(key)
                    cause = "commentaires absents de l'instantane"
                else:
                    _autres.append(key)
                    cause = "non servi par l'instantane"
                _refuses[int(key)] = f"instantane STRICT : numero #{key} {cause}"
            # #22983 (v2) -- manquant/perime est un SYMPTOME : quand le
            # fetch de la phase reseau a echoue sur quota REST, c'est la
            # CAUSE, et elle ne se soigne pas comme un TTL (recycler les
            # stamps peres ne repand pas un quota). Les echecs sont deja
            # nommes dans l'instantane (``meta.fetch_failures``) -- on
            # les releve au lieu de les reinventer. Borne a 1 h pour ne
            # pas citer un exhaust ancien comme cause du refus present.
            _fails = ((snapshot.get("meta") or {})
                      .get("fetch_failures") or {})
            _quota = sorted(
                k for k, v in _fails.items()
                if isinstance(v, dict)
                and "rate limit" in str(v.get("error") or "").lower()
                and isinstance(v.get("at"), (int, float))
                and (time.time() - v["at"]) < 3600.0)
            _quota_note = (f" ; echecs quota REST < 1 h : {len(_quota)}"
                           + (f" (ex : {', '.join('#' + k for k in _quota[:3])})"
                              if _quota else ""))
            # `serves` garantit les commentaires ; le LECTEUR a besoin du
            # PAYLOAD. Un payload absent le ferait retomber sur
            # `gh issue view` -- un appel reseau pendant le tirage.
            _absents = [str(n) for n in _servables
                        if clc._snapshot_issue_payload(str(n)) is None]
            for key in _absents:
                _refuses[int(key)] = (
                    f"instantane STRICT : numero #{key} : payload absent de "
                    f"l'instantane")
                _servables.remove(int(key))
            if not _servables:
                # RIEN de servable : la fenetre entiere est refusee, et le
                # contrat fail-CLOSED d'avant est conserve tel quel (None
                # => l'appelant rend le verdict opaque de panne de
                # fenetre). Le refus par numero ne concerne que le MIXTE.
                return _claims_none(
                    f"instantane STRICT ne sert pas les numeros "
                    f"(manquants: {', '.join(_manque) or '-'} ; "
                    f"perimes: {', '.join(_perime) or '-'})"
                    + _quota_note)
            if _refuses:
                for _num in list(_refuses):
                    _refuses[_num] += _quota_note
                _autres_note = (f" ; autres: {', '.join(_autres)}"
                                if _autres else "")
                print(f"[22983] refus STRICT par numero "
                      f"(manquants: {', '.join(_manque) or '-'} ; "
                      f"perimes: {', '.join(_perime) or '-'})"
                      f"{_autres_note}{_quota_note}",
                      file=sys.stderr, flush=True)
        else:
            snapshot = gh_snapshot.refresh(REPO, issue_numbers=list(numbers))
            clc.set_snapshot(snapshot)
            # Hors STRICT : l'instantane vient d'etre rafraichi, il sert
            # la fenetre entiere ; aucun refus nominatif n'a de motif a
            # porter.
            _servables = list(numbers)
        if open_prs_cache:
            # Le LECTEUR lit le cache des PRs ouvertes au moment de son
            # import ; on le pose dans l'environnement ET dans le module
            # deja importe, pour que la voie en processus ne refasse pas
            # l'enumeration des PRs ouvertes.
            os.environ["CHECK_LANE_CLAIM_OPEN_PRS_JSON"] = open_prs_cache
            if getattr(clc, "_OPEN_PRS_CACHE_PATH", None) != open_prs_cache:
                clc._OPEN_PRS_CACHE_PATH = open_prs_cache
        if len(_servables) > 1:
            payload = clc.check_issues_batch(
                [str(n) for n in _servables], lane,
                stale_threshold=48.0, from_json=None, my_paths=None,
                # #25873 -- le belt sert une issue dont les claims d'autres
                # lanes sont TOUS bornes (avec leurs chemins occupés), au lieu
                # de l'ecarter en NOT_SCOPED. C'est la seule voie qui opte
                # pour ce comportement ; la CLI mono-issue reste fail-CLOSED.
                serve_bounded=True,
            )
            verdicts = {n: _summarize_claim_from_batch(payload, n)
                        for n in _servables}
        else:
            # Un seul numero : la CLI mono-issue passe par `_run_check` et
            # rend un JSON de synthese suivi de la phrase-verdict. On
            # reproduit EXACTEMENT cette voie, et on relit la sortie avec
            # le meme reducteur.
            n = _servables[0]
            buf_out = io.StringIO()
            buf_err = io.StringIO()
            with contextlib.redirect_stdout(buf_out), \
                    contextlib.redirect_stderr(buf_err):
                # #22983 -- l'instantane sert le payload quand il le peut ;
                # sinon on retombe sur la lecture reseau (meme contrat que
                # le mode batch de `check_issues_batch`).
                issue_payload = clc._snapshot_issue_payload(str(n))
                if issue_payload is None:
                    issue_payload = clc._gh_issue_comments(str(n))
                rc = clc._run_check(
                    issue_payload, lane, stale_threshold=48.0,
                    my_paths=None, check_open_pr_paths=True,
                    # #25873 -- meme opt-in que la voie batch : servir une
                    # issue dont les claims d'autres lanes sont tous bornes.
                    serve_bounded=True,
                    # #22687 constat 2 -- la voie solitaire du picker cable le
                    # plafond #22500 : la sonde d'une fille plafonnee rend
                    # BLOCKED (le reducteur lit ``epic_visit_cap``), alignee
                    # sur le gate L898 et sur le plafond bulk du tapis. Le
                    # pool est memoise par processus cote LECTEUR : la sonde
                    # paie 1 requete par passe, pas par candidat. Le mode
                    # batch reste cap-free (#22630 possede le tirage).
                    epic_cap=True,
                )
            verdicts = {n: _summarize_claim(buf_out.getvalue(), rc)}
        # Les refus nominatifs s'ajoutent aux verdicts servis : un numero
        # refuse l'est avec son MOTIF, jamais avec le verdict opaque d'une
        # panne de fenetre.
        for _num, _motif in _refuses.items():
            verdicts[int(_num)] = (CLAIM_CODE_BLOCKED, _motif)
        return verdicts
    except Exception as exc:  # noqa: BLE001 - l'appelant tranche (fail-CLOSED)
        return _claims_none(
            f"exception dans la voie en processus "
            f"({type(exc).__name__}: {exc})")
    finally:
        # Toujours retirer l'instantane : une voie historique appelée
        # ensuite ne doit pas heriter du cache installe ici. Un echec de
        # desinstallation est neutre (l'instantane n'est qu'un cache), mais
        # il est nomme, pas passe sous silence.
        try:
            clc.set_snapshot(None)
        except Exception as exc:  # noqa: BLE001 - neutre : le snapshot est un cache
            print(f"[22630] desinstallation du snapshot en echec "
                  f"({type(exc).__name__}) -- ignoree", file=sys.stderr)


def check_claims(numbers: list[int], lane: str, *,
                  strict_snapshot: bool = False) -> dict[int, tuple[str, str]]:
    """Verif claims sur les seuls candidats tires (LECTEUR en processus).

    Retourne ``{n: (code, human)}`` ou ``code`` ∈ {FREE, FREE_STALE,
    OWNED_BY_ME, BLOCKED, ERROR} est consommable par machine, et ``human``
    est la phrase lisible prete a etre affichee.

    #22983 -- **le transport `subprocess` est RETIRE** : le LECTEUR est
    importe dans le processus du tapis et alimente par l'instantane local.
    Deux modes, UNE source de verite :

    - **STRICT** (le tapis) : l'instantane est lu TEL QUEL -- il ne se
      rafraichit pas ici (le rafraichissement est la phase reseau, qui
      precede le tirage). Le tapis ne complete PAS a la volee : un numero
      que l'instantane ne prouve pas rend `BLOCKED`, **avec son motif**
      (absent / perime / payload absent), et les numeros que
      l'instantane sert sont servis normalement. Le refus est donc **par
      numero**, pas par fenetre (#22983 v3 : la validite de l'instantane
      est une propriete par issue ; l'appliquer a la fenetre entiere
      faisait qu'un numero perime refusait tous les autres) ;
    - **hors STRICT** (tirage pondere, board) : l'instantane est lu, ou
      rafraichi quand il ne peut pas servir. Une indisponibilite rend
      `ERROR` -- jamais `FREE`.

    ``--lane`` reste requis par le LECTEUR : sans lui, la reduction rend
    un verdict muet, donc un check qui ne peut pas rougir.
    """
    if not numbers:
        return {}
    if strict_snapshot:
        # Le tapis ne complete pas a la volee : pas de rafraichissement
        # d'instantane ici, et pas d'enumeration des PRs ouvertes. Le
        # cache des PRs ouvertes a ete produit par la phase reseau.
        in_process = _claims_in_process(numbers, lane, _BELT_OPEN_PRS_CACHE,
                                        local_only=True)
        if in_process is not None:
            # #23500 (remede 2) -- la jambe « worktrees nommes » est
            # appliquee AU REDUCTEUR : c'est la que le verdict FREE est
            # rendu, donc c'est la qu'elle doit etre consultee.
            return _apply_named_worktree_leg(in_process)
        # fail-CLOSED : le tapis ne sert aucun grain, et l'appelant le dit.
        return {n: (CLAIM_CODE_BLOCKED, CLAIM_HUMAN_SNAPSHOT_ABSENT)
                for n in numbers}
    # Hors STRICT : l'instantane est la source, comme pour le tapis. Le
    # cache des PRs ouvertes est produit ici (le tapis le produit dans sa
    # phase reseau) puis retire.
    cache_path = _build_open_prs_cache_for_belt(lane)
    try:
        in_process = _claims_in_process(numbers, lane, cache_path)
        if in_process is not None:
            # #23500 (remede 2) -- meme jambe qu'en mode STRICT : elle est
            # consultee au moment du verdict, pas apres.
            return _apply_named_worktree_leg(in_process)
    finally:
        if cache_path is not None:
            try:
                os.unlink(cache_path)
            except OSError:
                pass
    # La voie en processus est indisponible (module absent, instantane
    # illisible, exception) : le transport historique est RETIRE, il n'y a
    # donc plus de repli. Le verdict est muet (`ERROR`), jamais `FREE`.
    return {n: (CLAIM_CODE_ERROR,
                "(check indisponible: la voie en processus a echoue)")
            for n in numbers}


# #21757 -- le format v2 du cache des PRs ouvertes.
#
# Le LECTEUR (`check_lane_claim.py`, corrige par #21749) attend une
# ENVELOPPE qui porte la COMPLETUDE de l'enumeration. Une liste nue -- le
# format herite, produit par l'ancien `gh pr list --limit 200` -- ne porte
# AUCUNE preuve de completude et est traitee comme ABSENTE. Les deux moities
# ne parlaient donc plus la meme langue : le cache ecrit par le tapis
# n'etait plus lu, et chaque candidat refaisait sa propre enumeration.
#
# Le producteur ecrit desormais la meme enveloppe, et il l'ETABLIT :
#
#   - `complete: true` n'est ecrit QUE si l'enumeration est COMPLETE
#     (pagination GraphQL jusqu'a `hasNextPage == false`, refetch REST des
#     listes de fichiers plafonnees -- l'implementation du lecteur) ;
#   - une enumeration INCOMPLETE ecrit `complete: false` + son motif : le
#     lecteur leve alors `OpenPrsIncompleteError` et rend un verdict
#     UNKNOWN -- jamais un « Path is free » qui ne prouve rien ;
#   - un echec de TRANSPORT n'ecrit aucun cache : le lecteur refait sa
#     propre enumeration complete (le repli d'avant) ;
#   - l'ecriture est ATOMIQUE (fichier temporaire + `os.replace`).
# v3 (#26725) -- l'enveloppe suit le LECTEUR : les entrees portent
# `baseRefName` et, pour une PR empilee, une liste `files` reduite a ce
# qu'elle change (au lieu de la diff base-relative de `/pulls/{n}/files`).
# Un cache v2 relu par un lecteur v3 serait rejete -- deux constantes qui
# divergent refont payer l'enumeration a chaque candidat (#19643).
# v4 (#28347) -- les entrees portent la PROVENANCE de la tete
# (`headRepository`) : c'est elle qui distingue la branche du catalogue d'une
# branche homonyme venue d'un fork. Les entrees viennent du lecteur
# (`check_lane_claim._gh_open_prs_complete`), qui les porte deja.
_OPEN_PRS_CACHE_FORMAT = "open-prs-v4"

# Enumeration complete, MEMOISEE : une passe de tirage n'enumerere qu'une
# fois, et la sonde de couverture (#16589) consomme la meme enumeration.
_OPEN_PRS_ENUM_MEMO: list[dict] | None = None

# Le module LECTEUR, importe a la demande (import tardif : le picker est
# aussi importe par des tests qui ne franchissent jamais le reseau).
_CLC_MODULE = None


def _claim_reader_module():
    """Le module LECTEUR (`check_lane_claim.py`), importe a la demande."""
    global _CLC_MODULE
    if _CLC_MODULE is not None:
        return _CLC_MODULE
    scripts_dir = str(pathlib.Path(__file__).resolve().parent)
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import check_lane_claim as clc  # noqa: PLC0415 - import tardif assume
    _CLC_MODULE = clc
    return clc


def is_umbrella_classification(title: str, labels: list[str]) -> bool:
    """Cette issue est-elle une UMBRELLA (conteneur) ou un GRAIN ?

    La classification est celle du **LECTEUR** (`check_lane_claim.py`), pas
    une seconde copie : les deux organes doivent parler la meme langue.
    Une divergence classait une TRANCHE en umbrella dans l'un et en grain
    dans l'autre -- et le filtre de livraison (`[DELIVERED]`) ne s'applique
    qu'au GRAIN, donc une tranche livree restait servable (mesure du
    27/10 sur #21435, revue ai-01 du meme jour).

    Repli : si le module LECTEUR n'est pas importable, on garde la
    classification d'avant (titre `EPIC` sans parent nomme) plutot que de
    faire echouer le tirage.
    """
    try:
        clc = _claim_reader_module()
    except Exception:  # noqa: BLE001 - le repli ci-dessous est plus sur
        return ("EPIC" in labels
                or title.upper().lstrip("[").startswith("EPIC"))
    try:
        return bool(clc._is_umbrella_issue(
            {"title": title, "labels": [{"name": n} for n in labels]}))
    except Exception:  # noqa: BLE001 - repli : le tirage ne doit pas tomber
        return ("EPIC" in labels
                or title.upper().lstrip("[").startswith("EPIC"))


def _complete_open_prs() -> list[dict]:
    """Enumeration COMPLETE des PRs ouvertes (une seule par passe).

    La pagination vit dans le LECTEUR (#21749) : la dupliquer ici la
    ferait deriver des lors que l'un des deux change. On appelle donc
    `_gh_open_prs_complete()` -- l'enumeration BRUTE : ni lecture de cache,
    ni ecriture (le cache du lecteur est le fichier du tapis).
    """
    global _OPEN_PRS_ENUM_MEMO
    if _OPEN_PRS_ENUM_MEMO is not None:
        return _OPEN_PRS_ENUM_MEMO
    # #22630 : la pagination GraphQL des PRs ouvertes coute 2 appels lourds
    # (~7,4 s + 4,7 s mesures le 2026-10-26). TTL court (120 s) : deux passes
    # rapprochees la partagent, une passe ordinaire (30 min) la refait.
    if _pass_snapshot_enabled():
        entry = _repair_cache().get("claims_open_prs")
        if _fresh_entry(entry, CLAIMS_OPEN_PRS_SNAPSHOT_TTL_S):
            prs = (entry or {}).get("prs")
            if isinstance(prs, list):
                _OPEN_PRS_ENUM_MEMO = copy.deepcopy(prs)
                return _OPEN_PRS_ENUM_MEMO
    clc = _claim_reader_module()
    fetch = getattr(clc, "_gh_open_prs_complete", None)
    if fetch is None:
        raise RuntimeError(
            "check_lane_claim._gh_open_prs_complete est absent -- "
            "l'enumeration complete n'est plus celle du lecteur (#21749)"
        )
    prs = fetch()
    if _pass_snapshot_enabled():
        # Meme budget que B.0 : une enumeration de plusieurs centaines de PRs
        # avec leur corps depasserait la taille utile d'un instantane partage.
        encoded = len(json.dumps(prs, ensure_ascii=False))
        if encoded <= B0_SNAPSHOT_MAX_BYTES:
            _repair_cache()["claims_open_prs"] = {
                "fetched_at": time.time(), "prs": copy.deepcopy(prs)}
            _flush_repair_snapshot()
    _OPEN_PRS_ENUM_MEMO = prs
    return prs


def _write_open_prs_cache_v2(prs: list[dict], complete: bool,
                             reason: str = "") -> str | None:
    """Ecrit le cache v2 (enveloppe + completude) et rend son chemin.

    Ecriture ATOMIQUE : le tapis appelle l'organe en parallele, un lecteur
    concurrent ne doit jamais lire un fichier a moitie ecrit.
    """
    payload = {
        "format": _OPEN_PRS_CACHE_FORMAT,
        "complete": bool(complete),
        "count": len(prs),
        "prs": prs,
    }
    if not complete:
        payload["reason"] = (reason or "")[:200]
    try:
        fd, tmp_path = tempfile.mkstemp(prefix="open_prs_", suffix=".json.tmp")
        path = tmp_path[: -len(".tmp")]
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            json.dump(payload, handle, ensure_ascii=False)
        os.replace(tmp_path, path)
        return path
    except OSError:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        return None


def _build_open_prs_cache_for_belt(lane: str) -> str | None:
    """#21757 -- cache v2 des PRs ouvertes, ecrit par le tapis.

    Renvoie le chemin du cache, ou None si aucune enumeration n'a pu etre
    produite (echec de transport : le lecteur refait alors sa propre
    enumeration complete, chemin legacy).
    """
    try:
        clc = _claim_reader_module()
    except Exception as exc:  # noqa: BLE001 - le lecteur est introuvable
        print(f"[OPEN-PRS] lecteur indisponible ({exc}) : pas de cache ecrit, "
              f"chaque candidat reenumerera de son cote.", file=sys.stderr)
        return None
    try:
        prs = _complete_open_prs()
    except Exception as exc:  # noqa: BLE001 - diagnostic nomme plus bas
        if not isinstance(exc, getattr(clc, "OpenPrsIncompleteError", ())):
            # ECHEC DE TRANSPORT : aucun cache. Le lecteur reenumerera de
            # son cote -- complet (le repli d'avant).
            print(f"[OPEN-PRS] enumeration impossible ({type(exc).__name__}: "
                  f"{exc}) : pas de cache ecrit.", file=sys.stderr)
            return None
        reason = " ".join(
            str(getattr(exc, attr, "") or "") for attr in ("reason", "detail")
        ).strip() or f"{type(exc).__name__}: {exc}"
        path = _write_open_prs_cache_v2([], complete=False, reason=reason)
        print(f"[OPEN-PRS] enumeration INCOMPLETE ({reason[:160]}) : cache "
              f"marque incomplet -- les verdicts de claim seront UNKNOWN, "
              f"jamais « libre ».", file=sys.stderr)
        return path
    return _write_open_prs_cache_v2(prs, complete=True)


def draw_unclaimed(by_class, args, rng, visits, series, issue_to_family,
                   delivery=None, delivered_probe=None, delivered_state=None,
                   fallback_by_class=None, continuity_state=None,
                   cover_probe=None, long_visits=None,
                   merged_pr_probe=None, revocation_probe=None,
                   gpu_probe=None, frozen_probe=None):
    """Tire, puis REMPLACE tout candidat qu une autre lane tient deja.

    Trois raisons de remplacer plutot que d annoter :

    1. Un candidat annote << BLOQUE par X >> reste un candidat. La lane le
       lit, juge que son scope differe, et ecrit quand meme -- c est le
       profil exact des quatre collisions mesurees. Le retirer de la liste
       ne se discute pas ; un avertissement, si.
    2. Retirer sans remplacer transformerait le garde en source d idle, ce
       que la regle 4 de coordinator-discipline interdit. On retire ET on
       retire un candidat de plus dans la meme urne.
    3. Une PR OUVERTE couvre le candidat (#16589) : le claim serait VOID
       au moment ou la lane le poserait. Meme rang que le signal de
       livraison, meme remplacement -- la doctrine du signal est celle de
       recent_delivery (#12504), la sanction est celle du delivered.

    Le cout est borne : N appels sur les tires (une poignee), jamais sur le
    pool. C est pourquoi le check pouvait etre par defaut sans etre lent --
    il etait opt-in par prudence de cout, sur une depense qui n existait pas.
    """
    urnes = (("grain", args.grains, args.prev_genre),
             ("umbrella", args.umbrellas, args.prev_genre),
             ("delivered", args.delivered, None))
    picks, claims, conflicts = [], {}, []
    # Portee du filtre de livraison : l'urne `grain` SEULE. L'urne
    # `delivered` est ce qui remet ces issues aux lanes habilitees (#15069)
    # -- la traverser la viderait de son sens. L'urne `umbrella` non plus :
    # le canal label n'y marque jamais un EPIC par decision mesuree
    # (candidate-delivered-advisory.yml : EPICs exclus, heuristique checkbox
    # UNRELIABLE), et un « candidate-delivered partiel » sur un parapluie de
    # tracking n'est pas un verdict de fermeture -- on y pioche ou on y cree
    # un sous-grain (R5), on ne l'ecarte pas. `--include-delivered` reste
    # l'echappatoire nommee.
    include_delivered = bool(getattr(args, "include_delivered", False))
    state = (delivered_state if delivered_state is not None
             else {"failures": [], "budget_hit": False, "recent_filtered": 0})
    failures = state.setdefault("failures", [])
    recent_filtered = state.setdefault("recent_filtered", 0)
    # Les numeros servis sur une lecture de claim EN ECHEC (#20265).
    claim_unread = state.setdefault("claim_unread", [])
    # #19309 -- le GEL est transversal : il s'applique a toutes les classes,
    # la ou les filtres de livraison restent classes (une umbrella n'herite
    # pas de la livraison de ses enfants).
    frozen_unread = state.setdefault("frozen_unread", [])
    user_frozen_probe = frozen_probe or frozen_probe_inert
    # Une lecture de claim n'est SIGNALABLE que si elle a ete TENTEE : le
    # repli `ERROR` couvre aussi le controle jamais demande.
    check_claims_ran = bool(args.check_claims and args.lane)
    budget = [DELIVERED_SIGNAL_MAX_PROBES]

    def _counted_probe(number, lane_name):
        # Decompte la requete REELLE, pas le test de label : le label est
        # court-circuite avant d'arriver ici, et reste donc gratuit meme
        # apres epuisement du plafond.
        if budget[0] <= 0:
            state["budget_hit"] = True
            return DELIVERED_SIGNAL_UNPROBED
        budget[0] -= 1
        return (delivered_probe or delivered_probe_inert)(number, lane_name)

    def _counted_cover_probe(number):
        # Meme plafond, meme fail-OPEN que la sonde de livraison (#16589) :
        # « au meme rang » veut dire AUSSI au meme cout borne -- les deux
        # sondes parent le MEME budget, pas un plafond double. Un candidat
        # qui passe le filtre de livraison consomme donc jusqu'a deux unites
        # (commentaire + PR couvrante).
        if budget[0] <= 0:
            state["budget_hit"] = True
            return DELIVERED_SIGNAL_UNPROBED
        budget[0] -= 1
        return (cover_probe or open_cover_inert)(number)

    def _counted_merged_pr_probe(number, lane_name):
        # Troisieme surface de livraison (#19907) : PR MERGEE <90j citant
        # l'issue. Partage le MEME budget que les deux autres sondes
        # (label/marqueur + PR couvrante) : un candidat peut consommer
        # jusqu'a 3 unites de budget (commentaire + PR couvrante + PR
        # mergée recente). C'est le prix de la couverture des LIVREURS
        # dont le label a ete retracte par le sweep post-merge (#15744)
        # et dont aucune lane n'a refute (donc pas de marqueur en
        # commentaire) -- le cas fondateur c.1450 #16031 servi 28
        # cycles de suite par le tapis narrow-cache faute de cette sonde.
        if budget[0] <= 0:
            state["budget_hit"] = True
            return DELIVERED_SIGNAL_UNPROBED
        budget[0] -= 1
        return (merged_pr_probe or merged_pr_probe_inert)(number, lane_name)

    def _counted_revocation_probe(number, lane_name, merged_at):
        # #22987 -- quatrieme lecture de la famille, MEME budget. Elle n'est
        # atteinte que sur un candidat deja retenu par la surface « PR
        # MERGEE » : le cout se paie sur les positifs, jamais sur le pool.
        if budget[0] <= 0:
            state["budget_hit"] = True
            return DELIVERED_SIGNAL_UNPROBED
        budget[0] -= 1
        return (revocation_probe
                or revocation_probe_inert)(number, lane_name, merged_at)

    for cls, want, prev in urnes:
        primary = list(by_class[cls])
        primary_numbers = {item["number"] for item in primary}
        reserve = [
            item for item in (fallback_by_class or {}).get(cls, [])
            if item["number"] not in primary_numbers
        ]
        # `draw` RETIRE le corps du pick (payload JSON : un corps d'issue par
        # candidat servi le ferait exploser). La porte GPU, elle, a besoin du
        # corps pour resoudre la cible -- et le relire ici ne coute aucune
        # requete. Sans cette table, la porte voyait un corps vide sur TOUTE
        # la voie ponderee : elle repondait `TARGET_UNRESOLVED` pour chaque
        # grain GPU-borne, ce qui ecartait le genre entier (defaut mesure par
        # la revue #22939 point 1, et la raison pour laquelle l'ancien test
        # « device tenu » passait sans jamais lire le corps).
        body_by_number = {
            it["number"]: (it.get("body") or "")
            for it in list(primary) + list(reserve)
        }

        def _gate_view(cand_item, _bodies=body_by_number):
            return {**cand_item,
                    "body": _bodies.get(cand_item["number"], "")}

        got = []
        for pool_index, candidate_pool in enumerate((primary, reserve)):
            pool = list(candidate_pool)
            # Borne dure : au pire on epuise chaque poignee. Pas de while nu.
            for _ in range(len(pool) + 1):
                if len(got) >= want or not pool:
                    break
                if long_visits is None:
                    # Forme historique, signature bornee des fakes de test
                    # (delivered-gate) : le facteur long est inerte quand la
                    # mesure est absente, donc les deux formes sont egales.
                    cand = draw(pool, want - len(got), rng, prev, visits,
                                series, issue_to_family, delivery)
                else:
                    cand = draw(pool, want - len(got), rng, prev, visits,
                                series, issue_to_family, delivery,
                                long_visits=long_visits)
                if not cand:
                    break
                nums = [c["number"] for c in cand]
                verdicts = (check_claims(nums, args.lane)
                            if check_claims_ran else {})
                claims.update(verdicts)
                drawn = {c["number"] for c in cand}
                pool = [it for it in pool
                        if it["number"] not in drawn]
                for c in cand:
                    v_code, v_human = verdicts.get(c["number"],
                                                   (CLAIM_CODE_ERROR, ""))
                    # Le repli `ERROR` sert DEUX cas opposes : une lecture
                    # tentee qui a echoue, et un controle jamais demande
                    # (`--no-check-claims`, tirage sans lane) qui laisse
                    # `verdicts` vide. Seul le premier est un fail-OPEN a
                    # signaler -- l'autre ferait une fausse alerte a chaque
                    # tirage sans lane (#20265).
                    if check_claims_ran and v_code == CLAIM_CODE_ERROR:
                        claim_unread.append(c["number"])
                    if v_code == CLAIM_CODE_BLOCKED:
                        conflicts.append((c, "CLAIM : " + v_human + (
                            ". Une autre lane tient ce grain -- ecrire dessus "
                            "produirait la collision, pas le livrable. Candidat "
                            "remplace dans la meme urne.")))
                        continue
                    if v_code == CLAIM_CODE_IMPLICIT:
                        conflicts.append((c, "IMPLICIT : " + v_human + (
                            ". Une PR ouverte d'une autre lane reference ce "
                            "grain sans marqueur -- le prendre produirait la "
                            "collision du #14259. Candidat remplace dans la "
                            "meme urne (#14300).")))
                        continue
                    # #19309 -- porte de GEL, avant les filtres de classe.
                    # Le gel est une decision explicite du coordinateur : il
                    # vaut pour TOUTES les classes (grain, umbrella,
                    # delivered) et ne se contourne ni par `--include-delivered`
                    # ni par le fait que l'item soit un parapluie. Ce qu'il ne
                    # fait PAS : heriter des marqueurs de livraison des
                    # enfants d'un parapluie -- c'est le role de la sonde
                    # de CONTENEUR, pas du gel.
                    gel = user_frozen_probe(c["number"])
                    if gel is None:
                        frozen_unread.append(c["number"])
                    elif gel:
                        state["frozen_filtered"] = state.get(
                            "frozen_filtered", 0) + 1
                        conflicts.append((c, (
                            f"GEL ({gel}) : l'item est gele. Regle A = ligne "
                            f"`[FROZEN] ...` dans le corps ; regle B = "
                            f"en-tete `[FROZEN]` dans le fil. Le degel "
                            f"consiste a retirer la ligne du corps, ou a poster "
                            f"`[UNFROZEN]` depuis une lane habilitee. Un "
                            f"`[RELEASED]` ne leve pas un gel. Candidat "
                            f"remplace dans la meme urne.")))
                        continue
                    if cls == "grain" and not include_delivered:
                        # #19768 : filtre RECENT d'abord, AVANT la sonde
                        # pleine. Un en-tete `[DELIVERED]`, `[RELEASED]`
                        # ou `[FROZEN]` sur le DERNIER commentaire
                        # ecarte le candidat SANS toucher au budget
                        # `DELIVERED_SIGNAL_MAX_PROBES` -- la sonde
                        # pleine peut etre epuisee par un pool charge,
                        # et le marqueur recent etant beaucoup plus
                        # discriminant (un seul commentaire, pas tous),
                        # il suffit a eliminer les clotures les plus
                        # frequentes. Le 2026-10-07, le tapis a servi
                        # 4 candidats sur 4 non prenables (#7742, #16643,
                        # #16372, #14549) parce que le budget de la sonde
                        # pleine etait deja epuise -- chacun portait
                        # pourtant un marqueur recent identifiable.
                        # Cout : 1 requete, hors budget, fail-OPEN sur
                        # lecture en echec (l'appelant enchaine sur la
                        # sonde pleine dans ce cas).
                        # #24461 (c) point 4 -- le MOTIF d'ecartement est
                        # NOMME : la cause rendue dit POURQUOI l'issue a
                        # ete ecartee, pour que l'urne de l'adjoint
                        # l'instruise sans re-deriver la grammaire. Lecture
                        # par l'instantane local : ZERO requete.
                        motif = _delivery_motif(c["number"])
                        recent = has_recent_delivery_marker(c["number"])
                        if recent is True:
                            state["recent_filtered"] = state.get(
                                "recent_filtered", 0) + 1
                            conflicts.append((c, "LIVRAISON (recent) : " + (
                                motif or
                                "marqueur de cloture sur le dernier "
                                "commentaire ([DELIVERED] / [FROZEN] "
                                "/ [INFO] candidate-delivered), ou GEL "
                                "de l'item (body ou fil)."
                                " Candidat remplace dans "
                                "la meme urne, hors budget de sonde.")))
                            continue
                        # Le label est teste A COUT NUL et vaut meme quand le
                        # plafond de sondes est epuise ; seule la sonde de
                        # commentaire est plafonnee, et son epuisement est
                        # fail-OPEN (le candidat est conserve).
                        reason = delivered_signal_reason(
                            c, args.lane, _counted_probe, failures,
                            _counted_merged_pr_probe, _counted_revocation_probe)
                        if reason is not None:
                            conflicts.append((c, "LIVRAISON : " + reason + (
                                (" -- motif : " + motif) if motif else "") + (
                                " Candidat remplace dans la meme urne.")))
                            continue
                        # #16589 : la sonde de PR couvrante vient APRES le
                        # filtre de livraison (un travail deja livre prime
                        # sur un travail en cours) et seulement sur les
                        # candidats SURVIVANTS -- le label gratuit reste
                        # premier, la sonde la plus chere derniere.
                        cover = open_cover_reason(
                            c, _counted_cover_probe,
                            state.setdefault("cover_failures", []))
                        if cover is not None:
                            conflicts.append((c, "EN COURS : " + cover + (
                                " Candidat remplace dans la meme urne.")))
                            continue
                    # Gate GPU (#22747) : fail-CLOSED sur une cible RESOLUE,
                    # et sur TOUTES les urnes -- une experience GPU ne part
                    # pas sur un device tenu, quel que soit le tiroir qui la
                    # propose. Le verdict est lu dans le JSON du gate et le
                    # motif est NOMME : un grain ecarte est dit, pas absent.
                    # Sans cible declaree, le grain est SERVI et le fait est
                    # depose dans l'etat (`gpu_target_unresolved`) : la
                    # porte protege un device, pas un genre (revue #22939).
                    # `_gate_view` remet le corps que `draw` a retire du pick.
                    gpu_cause = gpu_gate_reason(
                        _gate_view(c), args, gpu_probe,
                        state.setdefault("gpu_target_unresolved", []))
                    if gpu_cause is not None:
                        conflicts.append((c, "GPU : " + gpu_cause))
                        continue
                    got.append(c)
                    if pool_index and continuity_state is not None:
                        continuity_state["used"] = True
            if len(got) >= want:
                break
        picks.extend(got)
    return picks, claims, conflicts


def recent_delivery(picks: list[dict]) -> dict[int, str]:
    """Annote les candidats tires qu'une autre PR couvre deja -- ouverte ou mergee.

    #12174 : le label ``candidate-delivered`` est pose par un workflow
    ``schedule:`` quotidien, dans une flotte qui merge plusieurs PRs par heure
    -- au tirage de 16:47Z, #12014 etait classee ``grain`` alors que #12077
    (mergee 16:19Z) avait deja livre 3 de ses 4 items. Le body d'une issue est
    date de sa redaction et un claim ne dit rien d'une livraison : la
    recherche de PRs est la troisieme surface de grounding, et ce geste doit
    vivre dans l'outil qui propose le grain, pas dans la discipline de qui le
    lit. Une requete par candidat tire, jamais un balayage du pool.

    #12504 (rapporte par myia-po-2023:CoursIA, 2026-08-24) : ne regarder que
    les PRs **mergees** laissait un angle mort plus couteux que celui qu'on
    fermait. Une issue couverte par une PR encore **OUVERTE** ne porte aucune
    trace de livraison -- ni label, ni body a jour, ni fusion a trouver -- et
    ressort donc en tete d'urne comme un grain frais. Le tirage a place #12504
    en tete (p=2.0) alors que #12519 la couvrait depuis des heures ; la lane
    qui l'a prise a pose un claim **void**. Les deux etats se lisent dans la
    **meme** requete (``--state all``), l'invariant "une requete par candidat"
    est donc preserve.

    Priorite du signal : une PR ouverte l'emporte sur une fusion recente. Une
    fusion dit "c'est peut-etre deja fait" ; une PR ouverte dit "quelqu'un y
    est en ce moment, ton claim sera void". Une PR **fermee sans fusion** ne
    dit rien et est ignoree explicitement.

    Arbitrage #16589 (ai-01, 2026-09-17) : le cas PR-OUVERTE-couvrante monte
    au meme rang que ``candidate-delivered`` -- ``draw_unclaimed`` ecarte et
    remplace desormais ce candidat dans l'urne ``grain`` (sonde
    ``open_cover_signal``, meme budget, meme fail-OPEN). Cette fonction reste
    le FILET fail-OPEN : quand la sonde n'a pas pu etre faite (plafond
    atteint, requete en echec), le candidat conserve arrive ici et recoit
    quand meme l'annotation. Pour les PRs MERGEES, l'annotation **n'ecarte
    pas** (parite avec la doctrine ``candidate-delivered`` : signale, ne
    ferme pas) -- une fusion dit "peut-etre deja fait", pas "quelqu'un y
    est". Le verrou cross-lane reste ``check_lane_claim.py``, que le
    tirage interroge desormais par defaut.

    Independance des transports (#17038) : l'echec de la recherche PR ne
    dispense pas de la sonde marqueur. Les deux passent par le bucket
    GraphQL du compte, donc elles tombent ensemble -- et c'est precisement
    quand la recherche est muette que le marqueur est le dernier signal
    disponible. Le candidat conserve dans ce cas est annote et reclasse
    ``delivered`` comme sur la voie nominale.
    """
    notes: dict[int, str] = {}
    for p in picks:
        n = p["number"]
        try:
            out = subprocess.run(
                ["gh", "pr", "list", "--repo", REPO, "--state", "all",
                 "--limit", "20", "--search", f"{n} in:title,body",
                 "--json", "number,state,isDraft,mergedAt"],
                capture_output=True, text=True, encoding="utf-8", check=True,
                timeout=30,
            ).stdout
            prs = json.loads(out)
        except Exception as exc:  # noqa: BLE001 - diagnostic best-effort
            # #17038 -- la recherche PR est un TRANSPORT ; le filet marqueur
            # n'en depend pas. Ce `continue` la sautait : quand `gh pr list`
            # tombait (bucket GraphQL partage avec `gh issue view`), un
            # candidat deja livre repartait en tete de tapis sous l'urne
            # ``grain`` sans que le filet soit consulte -- mesure du
            # 2026-10-10, 4 issues livrees / 12 marqueurs.
            if _has_delivered_marker(n):
                notes[n] = (
                    f"LIVRE-urn VIA MARQUEUR [INFO] candidate-delivered en "
                    f"commentaire (recherche PR indisponible: "
                    f"{type(exc).__name__} -- le filet ne depend pas d'elle). "
                    f"Verifier firsthand `gh api "
                    f"repos/{REPO}/issues/{n}/comments --jq '.[].body'` AVANT "
                    f"de claimer ; ce transport lit la meme source sans le "
                    f"bucket GraphQL qui vient de tomber, alors que "
                    f"`gh issue view` partage ce bucket et est probablement "
                    f"mort lui aussi. Substance deja livree par une autre "
                    f"lane.")
                p["klass"] = "delivered"
            else:
                notes[n] = (f"(recherche PR indisponible: "
                            f"{type(exc).__name__})")
            continue
        if not prs:
            # c.1115 voie 1 : pas de PR
            # couvrante, mais le label `candidate-delivered` peut etre absent
            # alors que le marqueur `[INFO] candidate-delivered` est present
            # en commentaire (sweep 05:37Z retracte sur activite). Cout : 1
            # requete par pick, invariant recent_delivery preserve.
            if _has_delivered_marker(n):
                notes[n] = (
                    f"LIVRE-urn VIA MARQUEUR [INFO] candidate-delivered en "
                    f"commentaire (label GitHub absent/decay -- sweep "
                    f"quotidien retracte sur activite post-merge, documentee "
                    f"dans l'en-tete du workflow advisory). Verifier "
                    f"firsthand `gh issue view {n} --comments` AVANT de "
                    f"claimer ; substance deja livree par une autre lane.")
                p["klass"] = "delivered"
            continue

        # Une PR fermee-sans-fusion n'atteste de rien : on l'ecarte ici plutot
        # que de la laisser peser dans les deux partitions ci-dessous.
        opened = [pr for pr in prs if pr.get("state") == "OPEN"]
        merged = [pr for pr in prs if pr.get("state") == "MERGED"]

        if opened:
            first = min(opened, key=lambda pr: pr["number"])
            others = [pr["number"] for pr in opened if pr["number"] != first["number"]]
            extra = f" (+{len(others)} autre(s) : " + ", ".join(
                f"#{x}" for x in others) + ")" if others else ""
            draft = " [draft]" if first.get("isDraft") else ""
            notes[n] = (f"TRAVAIL EN COURS : PR #{first['number']}{draft} OUVERTE "
                        f"couvre cette issue{extra} "
                        f"-> claim probablement VOID ; lire "
                        f"`gh pr view {first['number']}` AVANT de claimer")
            continue

        if not merged:
            continue
        latest = max(merged, key=lambda pr: pr.get("mergedAt") or "")
        when = latest.get("mergedAt") or ""
        # Fusion plus recente que la derniere activite de l'issue = le corps
        # visible est potentiellement perime par rapport au reel. Une fusion
        # ANTERIEURE a updatedAt est deja digeree par le body (ou les
        # commentaires) : pas d'annotation, sinon le signal noie.
        if when and when > p.get("updated_at", ""):
            extra = f" (+{len(merged) - 1} autres)" if len(merged) > 1 else ""
            notes[n] = (f"LIVRAISON RECENTE : #{latest['number']} mergee {when}{extra} "
                        f"(issue non mise a jour depuis {p.get('updated_at', '?')}) "
                        f"-> confronter le body au reel AVANT de dispatcher")
    return notes


# --- garde "reparer son rouge d'abord" (mandat user 2026-08-22) ------------
#
# Pourquoi ce garde vit DANS le picker et pas dans une consigne
# -------------------------------------------------------------
# Le residu de PRs anciennes ne vient pas d'un debit de merge insuffisant
# (65 PRs mergees le 2026-08-22, 100 la veille) : il vient de ce qu'une lane
# qui se reveille pioche un grain NEUF au lieu de reparer le rouge qu'elle a
# laisse. La reparation d'une PR rouge appartient a sa lane -- le coordinateur
# ne peut ni rebaser ni corriger a sa place -- donc tant que la lane ne
# revient pas dessus, la PR reste ouverte indefiniment pendant que les PRs du
# jour, elles, mergent. Une consigne de plus ne changerait rien : le picker
# est le point de passage de la selection, c'est donc lui qui doit refuser.
#
# Ce qui compte comme "rouge" -- et ce qui n'en est PAS
# -----------------------------------------------------
# Mesure du 2026-08-22 sur les 55 PRs ouvertes : la definition naive
# "au moins un check en echec" rougissait **52 PRs sur 55**, un garde qui
# refuse tout a tout le monde et se fait contourner le jour meme. La cause
# est que la flotte fait tourner des checks ADVISORY (`... advisory`,
# `fast-lane (ombre)`, `Degraded-mode confessions`) dont l'echec n'empeche
# aucun merge. Le discriminant retenu n'est pas un motif de nom -- fragile,
# et il faudrait le maintenir a chaque nouvel advisory -- mais le champ
# GraphQL `isRequired(pullRequestNumber:)`, qui dit ce que la protection de
# branche exige VRAIMENT. Avec lui : 47 PRs bloquees au lieu de 52, les 4
# ecartees ne l'etant QUE sur des advisories. Si la protection change, le
# garde suit sans edition.
#
# Trois causes bloquantes, toutes reparables par la lane :
#   1. un check REQUIS en echec        -> corriger la substance, ou relancer
#   2. `mergeable: CONFLICTING`        -> rebaser
#   3. un CHANGES_REQUESTED non leve   -> repondre / corriger
#
# L'horloge est l'AGE DE LA PR (`createdAt`), pas la date du dernier echec :
# un timestamp de check se remet a zero a chaque push, ce qui rendrait le
# garde evitable par un commit vide. L'age d'ouverture ne se falsifie pas, et
# il vise exactement la population que le user a pointee -- "les vieilles de
# plus de 12 h" qui trainent pendant que les neuves passent.

RED_HOURS_DEFAULT = 24

# ...mais l'age seul laisse passer l'essentiel. Mesure du 2026-08-23 sur les 58
# PRs bloquees de la flotte : **51 sur 58 avaient moins de 24 h**, donc etaient
# INVISIBLES a ce garde. Une lane pouvait porter 8 rouges et tirer un grain neuf
# sans que rien ne rougisse (verifie sur myia-po-2024:CoursIA-2, 8 rouges, garde
# n'en voyant qu'1). Le compte est donc le second declencheur, independant de
# l'age : au-dela de RED_COUNT_DEFAULT rouges simultanes, la lane repare avant
# de produire. Seuil choisi sur la distribution mesuree (8,8,7,6,5,5,5,2,1,1,1) :
# a 3, toutes les lanes lourdes sont prises, les legeres tirent encore.
# Mandat user 2026-08-23 : "s'il y a des dizaines de rouge, les agents ne
# devraient pas produire de nouveaux grains mais etre en train de les traiter".
RED_COUNT_DEFAULT = 3

# #21436 -- budget de la phase PRE-tapis. `red_backlog` evalue l'organe B.0 sur
# chaque PR ouverte de la lane ; mesure du 24/10 sur ce siege : 172,7 s a lui
# seul (792 PRs de record de lane, 3 triggers), soit plus que le budget du
# tapis entier, paye AVANT que la boucle ne demarre. 90 s laisse la phase
# couvrir ses PRs les plus anciennes et rend les autres NON EVALUEES (jamais
# « claires »), au lieu de faire expirer tout run d'un cycle de 30 min.
RED_BUDGET_DEFAULT = 90.0

# Q41 (mandat user 2026-09-22) : plafond de work-in-progress par lane. Le
# garde rouge ne voit que les PRs BLOQUEES -- une PR VERTE en attente de
# dossier ou de merge ne declenche rien (volontaire, #12108 : ne pas pieger
# la lane sur l'attente du coordinateur). Mais le temps de passage est
# WIP / debit (loi de Little) : au-dela d'un certain encours, produire du
# neuf ALLONGE la file au lieu de la faire avancer, et aucun garde rouge ne
# le voit. Mesure du 2026-09-22 : 323 PRs ouvertes, dont 91 pour la seule
# lane myia-po-2026:CoursIA. Au-dela de ce plafond, le picker ne rend pas
# de grain neuf : il rend la file de la lane (reparation/consolidation),
# la plus ancienne d'abord. Les BROUILLONS comptent -- convertir en draft
# ne doit pas echapper au plafond (le garde rouge les ignore a bon droit,
# un brouillon n'a pas de checks a reparer ; le plafond, lui, mesure
# l'ENCOURS, et un brouillon est de l'encours). Comptage par TAG de lane
# (`Grain: ... lane <machine:workspace>`), jamais par auteur (L721 / #9485).
# 0 desactive le garde (meme convention que --dwell-hours 0).
# Decision user 2026-10-12 : aucun mecanisme ne doit freiner la productivite
# des agents. Le plafond est donc DESACTIVE par defaut : une lane chargee de
# PRs vertes en attente de merge continue de produire, et c'est au debit de
# merge de suivre. Le compte WIP reste mesure et rendu (`wip_count`,
# `wip_prs`) ; `--wip-cap N` reactive le garde en opt-in, sur demande.
WIP_CAP_DEFAULT = 0

# CANCELLED / SKIPPED / NEUTRAL sont volontairement absents : un run annule
# par `concurrency` n'est pas un echec, et le confondre avec un rouge est le
# faux positif qui rend un garde de cascade inutilisable.
CHECK_FAILED = {"FAILURE", "TIMED_OUT", "ACTION_REQUIRED", "STARTUP_FAILURE", "ERROR"}

# #15763 : conclusions d'un constituant COUPE ou jamais demarre. Meme
# taxonomie que `CONCLUSION_UNCONCLUDED` de scripts/pr_gate.py (#15693),
# qui separe deja les deux dans SON message : elles ne mesurent RIEN du
# code -- le check a ete COUPE (`timeout-minutes`, `cancel-in-progress`,
# famine de runner) ou n'a jamais demarre. C'est la taxonomie de
# `cut_constituents` : un AGREGATEUR qui les ANDe rend FAILURE, mais rien ne
# dit que le code est faux -- exposer la liste des coupes est ce qui
# distingue la reparation reelle de la pedale de frein.
#
# Nom distinct de `CHECK_UNCONCLUDED` (#15769) malgre deux membres communs
# (CANCELLED/STALE) : l'un classe un REQUIS non conclu en cause « non
# conclue », l'autre classe les CONSTITUANTS d'un agregateur en « coupe » --
# TIMED_OUT/STARTUP_FAILURE sont des echecs pour l'un (ils sont dans
# CHECK_FAILED), des coupures pour l'autre.
#
# `CANCELLED` n'est deliberement PAS dans CHECK_FAILED -- un run coupe par
# `concurrency` n'est pas un echec (69 `cancelled` pour 0 echec reel sur un
# SHA de main le 2026-08-21, cf test_unconcluded_required_is_a_distinct_cause
# et test_unconcluded_advisory_is_still_silent, qui ne rendent pour lui qu'une
# cause « non conclue » -- jamais « echec »). Il est ici
# parce qu'un AGREGATEUR qui le ANDe, lui, rend FAILURE : l'exclusion qui
# protege le cas simple laisse passer le cas agrege.
CHECK_CUT = {"CANCELLED", "TIMED_OUT", "STALE", "STARTUP_FAILURE"}

# Les rouges dont une lane peut vraiment faire quelque chose.
CHECK_REALLY_RED = CHECK_FAILED - CHECK_CUT

# #15769 : conclusions non concluantes d'un check TERMINE. Ni vert (un requis
# dans cet etat empeche le merge) ni un echec de lane (imputer un CANCELLED a
# la lane l'envoie chercher un rouge qui n'existe pas -- regime nominal sous
# file chargee : `--timeout-min 45` du slot rend `cancelled`, jamais
# `failure`). Rendu par `blocking_causes` comme cause DISTINCTE « non conclue »,
# dont le geste (re-agregation par le coordinateur) n'est pas celui d'un echec.
CHECK_UNCONCLUDED = {"CANCELLED", "STALE", "SKIPPED", "NEUTRAL"}

# #13420 : un check "en vol" est celui dont la file peut encore bouger. C'est
# lui qui date la saturation -- pas la PR qui le porte. La chaine vide couvre
# le CheckRun reel, dont `conclusion` est `null` tant qu'il n'a pas conclu.
CHECK_IN_FLIGHT = {"PENDING", "QUEUED", "IN_PROGRESS", "WAITING", "EXPECTED", ""}

# #14537 : les agregateurs portent un nom IDENTIQUE quel que soit l'organe
# enfant qui tombe -- corroborer sur leur nom ne prouve jamais une cause
# commune ("plusieurs PRs echouent cet agregat" != "plusieurs PRs echouent
# pour la meme cause"). Le nom "Always-on guards" embarque en plus un compte
# d'organes qui derive ("-- 13 organes, 1 checkout"), donc meme l'identite
# nominale n'est pas stable. Le match est donc un PREFIXE pour lui, un nom
# exact pour "PR gate".
AGGREGATOR_CHECK_PREFIXES = ("Always-on guards",)
AGGREGATOR_CHECK_NAMES = {"PR gate"}

# Banniere finale de l'agregateur always-on-guards.yml : l'organe en echec
# vit dans l'ANNOTATION du check-run, pas dans son nom.
_ORGAN_BANNER_RE = re.compile(r"Organes bloquants en echec\s*:\s*([a-z_ ]+?)\s*(?:\(|$)")
# #15910 : un agregateur rouge **par DWELL** n'a AUCUN organe en echec -- il n'y
# a rien a reparer, la cause est un minuteur. `pr_gate.py` dit deja le bon
# verdict et le rend dans l'annotation du check-run ; on lit ce texte pour
# distinguer « il n'y avait rien a lire » de « je n'ai pas pu lire ». Sans lui,
# `fetch_check_organs` rend [] dans les deux cas et le rouge retombe sur la lane.
# La FORME du message n'est pas re-decrite ici : elle appartient a son emetteur
# (`scripts/ci/merge_dwell.py`), qui en expose l'inverse (cf
# `_dwell_message_parser`). Une copie locale deriverait en silence.

_PR_STATE_FRAGMENT = """
  p%(n)d: pullRequest(number:%(n)d) {
    number mergeable
    # #22362 : depot d'origine != depot de base (fork, PR etudiante). Lu ici
    # parce que c'est le seul endroit ou les deux transports de
    # `fetch_open_prs` convergent sur une forme commune, et parce que
    # `blocking_causes` a deja paye cette requete quand on en a besoin.
    isCrossRepository
    reviews(last:40) { nodes { state submittedAt author { login } body } }
    commits(last:1) { nodes { commit { statusCheckRollup {
      state   # #12830 : SUCCESS/FAILURE/PENDING/NEUTRAL au niveau rollup, pour le 3e etat file-saturation
      contexts(first:100) { nodes {
      ... on CheckRun      { name databaseId conclusion completedAt startedAt isRequired(pullRequestNumber:%(n)d) }
      ... on StatusContext { context state       createdAt              isRequired(pullRequestNumber:%(n)d) }
    } } } } } }
  }
"""


def print_delivery(sig: dict, boost_max: float) -> None:
    """Section texte du signal d'age de livraison (#15491 Phase 1).

    Rend la fenetre demandee vs effective, la troncature, et par umbrella
    l'etat, la date/l'age, le nombre de livraisons et le facteur theorique
    au plafond de calibration. Une umbrella sans livraison reste TIRABLE :
    l'annotation route vers le coordinateur (#13906), jamais vers un veto.
    """
    if not sig["items"]:
        return
    window = ("fenetre {}/{} j".format(sig["window_days_effective"],
                                       sig["window_days_requested"]))
    if sig["truncated"]:
        window += " (TRONQUEE par la limite de fetch)"
    if sig["corpus_error"]:
        window += f" -- corpus: {sig['corpus_error']}"
    print(f"Livraison umbrella ({window}, corpus {sig['corpus_size']} PRs "
          f"mergees, boost applique x{boost_max:g}) :")
    order = {DELIVERY_NONE_IN_WINDOW: 0, DELIVERY_DELIVERED: 1,
             DELIVERY_UNAVAILABLE: 2, DELIVERY_EMPTY_CORPUS: 3}
    rows = sorted(sig["items"].items(),
                  key=lambda kv: (order.get(kv[1]["state"], 9),
                                  -(kv[1]["age_days"] or 0.0)))
    for num, it in rows[:8]:
        line = "  #{:<6d} [{:>15s}] ".format(num, it["state"])
        if it["state"] == DELIVERY_DELIVERED:
            line += ("derniere {} (age {} j, {} livraison(s))".format(
                (it["last_delivery"] or "")[:10], it["age_days"],
                it["deliveries"]))
        elif it["state"] == DELIVERY_NONE_IN_WINDOW:
            line += "aucune declaration dans la fenetre"
        else:
            line += "mesure indisponible -- NEUTRE, jamais negligence prouvee"
        line += " -- facteur theorique x{:.2f}".format(it["factor_theoretical"])
        if it.get("body_route"):
            line += " -- route: mise a jour body par le coordinateur (#13906)"
        print(line)
    if len(rows) > 8:
        print(f"  (+{len(rows) - 8} autres umbrellas dans le JSON)")
    print()


def _hours_since(iso: str) -> float:
    return (NOW - dt.datetime.fromisoformat(iso.replace("Z", "+00:00"))).total_seconds() / 3600.0


# #17474 : le meme raisonnement que POOL_FETCH_LIMIT, applique aux PRs -- et
# la meme trappe. `gh pr list` rend du plus RECENT au plus ancien (mesure du
# 2026-09-23 sur ce depot : `first=2026-09-23T13:29:52Z` #17565,
# `last=2026-09-13T08:33:00Z` #15942), donc un plafond franchi ampute
# exactement la traine : les PRs bloquees depuis plus de 24 h, que
# `unattributed_blocked_prs` (file de reparation) et le compte WIP de lane
# (Q41) existent pour voir. Le plafond est donc HAUT et SURVEILLE -- un
# plafond atteint se dit au lieu d'inverser l'instrument en silence.
# Cout : nul sous le plafond. `gh` pagine par 100 et s'arrete a l'epuisement
# de la population comme au plafond, donc 158 ouvertes = 2 requetes, ici
# comme avant.
OPEN_PRS_FETCH_LIMIT = POOL_FETCH_LIMIT


def _warn_open_prs_truncated(rendered: int, ceiling: int, remedy: str) -> None:
    """La troncature se DIT : un plafond atteint ne se devine pas autrement.

    Le listing rend du plus RECENT au plus ancien, et `gh` ne leve rien quand
    le plafond mord. Sans ce message, la traine -- PRs bloquees de plus de
    24 h, file de reparation et compte WIP de lane (Q41) -- est absente de la
    mesure en silence, exactement ce que ces appelants existent pour voir. Le
    garde reste utilisable (bloquer la lane serait pire) : on dit, on ne
    bloque pas.
    """
    print(
        f"[PRS TRONQUEES] {rendered} PRs rendues pour un plafond de "
        f"{ceiling} : l'ouvert est probablement plus grand. "
        "gh rend les plus RECENTES, donc la traine -- PRs bloquees de "
        "plus de 24 h, file de reparation et compte WIP de lane -- est "
        f"absente de cette mesure. {remedy} avant de "
        "conclure quoi que ce soit de ce resultat.",
        file=sys.stderr,
    )


def fetch_open_prs() -> list[dict]:
    """Toutes les PRs ouvertes, avec le corps (pour y lire le tag de lane).

    #22630 : sous `main`, une liste de reparation fraiche (< 10 min) est
    reutilisee ; une liste historique sans `updatedAt` est rechargee, car elle
    ne permet pas d'invalider les etats et les verdicts B.0 associes.

    #17038 : meme bascule de transport que `fetch_pool` -- `gh pr list` passe
    par GraphQL, `gh api repos/.../pulls` par REST. Le garde rouge attrape
    deja l'echec (`unavailable`, fail-open et DIT) ; ce qui manquait est la
    seconde voie, pour que l'echec cesse d'etre une fatalite.
    """
    if _pass_snapshot_enabled():
        cached = _open_prs_from_snapshot()
        if cached is not None and all(
                isinstance(pr, dict) and pr.get("updatedAt")
                for pr in cached):
            return cached
    try:
        # #21436 : `_run_bounded` -- sur Windows, `subprocess.run(timeout=)`
        # peut ne pas rendre la main a l'echeance (pipe garde par un
        # descendant). Le `check=True` est reproduit explicitement.
        cp = _run_bounded(
            ["gh", "pr", "list", "--repo", REPO, "--state", "open",
             "--limit", str(OPEN_PRS_FETCH_LIMIT),
             "--json", "number,title,body,createdAt,updatedAt,isDraft,author,headRefName"],
            timeout=120,
        )
        if cp.returncode != 0:
            raise subprocess.CalledProcessError(cp.returncode, cp.args,
                                                cp.stdout, cp.stderr)
        out = cp.stdout
        prs = json.loads(out)
        if len(prs) >= OPEN_PRS_FETCH_LIMIT:
            _warn_open_prs_truncated(len(prs), OPEN_PRS_FETCH_LIMIT,
                                     "Relever OPEN_PRS_FETCH_LIMIT")
        if _pass_snapshot_enabled():
            _repair_cache()["open_prs"] = {
                "fetched_at": time.time(), "prs": copy.deepcopy(prs)}
        return prs
    except Exception:  # noqa: BLE001 - on TENTE l'autre transport
        pass
    raw_pulls, _hit_cap = _rest_pages(
        f"repos/{REPO}/pulls?state=open&sort=created&direction=desc",
        max_pages=POOL_REST_MAX_PAGES)
    raw = [_pr_rest_to_gh_shape(it) for it in raw_pulls]
    print(
        f"[TRANSPORT] `gh pr list` (GraphQL) indisponible -- bascule REST, "
        f"quota distinct. {len(raw)} PRs lues.",
        file=sys.stderr,
    )
    # Le transport REST porte son PROPRE plafond (pages x page) : un plafond
    # atteint s'y dit comme sur la voie GraphQL, sinon la bascule de #17038
    # reintroduit la troncature muette par l'autre porte.
    rest_ceiling = POOL_REST_PAGE * POOL_REST_MAX_PAGES
    if len(raw) >= rest_ceiling:
        _warn_open_prs_truncated(len(raw), rest_ceiling,
                                 "Relever POOL_REST_MAX_PAGES")
    if _pass_snapshot_enabled():
        _repair_cache()["open_prs"] = {
            "fetched_at": time.time(), "prs": copy.deepcopy(raw)}
    return raw


def _run_bounded(cmd, *, timeout, env=None):
    """Lance `gh` borne pour de VRAI : fichiers, pas de pipe.

    Sur Windows, `subprocess.run(capture_output=True, timeout=T)` peut ne
    jamais rendre la main : a l'expiration il tue l'enfant, puis joint les
    threads lecteurs de `_communicate`, et un descendant qui a herite du
    handle garde le pipe ouvert -- `join` attend alors indefiniment.
    Mesure du 24/10 sur ce siege (pile `faulthandler`, `--belt-time-budget
    90`) : `fetch_pr_states` declare `timeout=90` encore bloque a t=140 s,
    et le run ne rendait jamais la main (280 s).

    On redirige donc la sortie vers des FICHIERS temporaires -- `_communicate`
    n'a alors aucun thread lecteur a joindre, et l'echeance est une borne
    reelle. `subprocess.run` reste la surface d'appel : les tests le simulent,
    et le correctif porte sur le transport, pas sur le seam. Les descendants
    survivants sont tues a part (`taskkill /T`), `run` ne tuant que l'enfant
    direct.

    Rend un `CompletedProcess` de meme forme que `subprocess.run` ; propage
    `subprocess.TimeoutExpired`, comme lui.
    """
    out_file = tempfile.TemporaryFile(mode="w+", encoding="utf-8",
                                      errors="replace")
    err_file = tempfile.TemporaryFile(mode="w+", encoding="utf-8",
                                      errors="replace")
    try:
        try:
            proc = subprocess.run(cmd, stdout=out_file, stderr=err_file,
                                  stdin=subprocess.DEVNULL, env=env,
                                  timeout=timeout)
        except subprocess.TimeoutExpired:
            # Pas de nettoyage d'arbre ici : `taskkill /T` exigerait le pid
            # que `run` ne rend pas sur expiration, et un `gh` orphelin
            # s'arrete seul. Ce qui compte est que l'APPELANT ne soit plus
            # retenu -- c'est ce que la redirection fichier garantit.
            raise
        rc = proc.returncode
        out_file.seek(0)
        err_file.seek(0)
        out = out_file.read()
        err = err_file.read()
        # Seam de simulation : un `subprocess.run` simule ne connait pas les
        # descripteurs qu'on lui passe et rend son texte dans `.stdout` au
        # lieu de l'ecrire. Le fichier reste VIDE dans ce cas -- jamais en
        # production, ou `run` n'alimente pas `.stdout` quand `stdout=` est
        # redirige. Sans ce repli, tout faux `gh` du harnais de test rend un
        # corpus vide et le picker retombe sur son transport de secours.
        if not out:
            fallback = getattr(proc, "stdout", None)
            if isinstance(fallback, str):
                out = fallback
        if not err:
            fallback_err = getattr(proc, "stderr", None)
            if isinstance(fallback_err, str):
                err = fallback_err
        return subprocess.CompletedProcess(cmd, rc, out, err)
    finally:
        out_file.close()
        err_file.close()


def fetch_pr_states(numbers: list[int]) -> dict[int, dict]:
    """Etat de merge + checks (avec `isRequired`) + reviews, par lots de 8.

    Une seule requete par lot : le garde n'interroge que les PRs DE LA LANE
    (typiquement 2 a 11), jamais les 55 ouvertes. Sous `main`, chaque etat est
    reutilise seulement si son fingerprint `updatedAt` est encore celui de la
    liste de PRs et si l'entree a moins de 15 min ; absent ou perime = requete
    historique, jamais un etat suppose.
    """
    states: dict[int, dict] = {}
    if _pass_snapshot_enabled():
        pending = []
        for n in numbers:
            fingerprint = _open_pr_fingerprint(n)
            cached = _repair_cached_result("states", n, fingerprint)
            if fingerprint is not None and cached is not None:
                states[n] = cached
            else:
                pending.append(n)
    else:
        pending = list(numbers)
    for i in range(0, len(pending), 8):
        chunk = pending[i:i + 8]
        query = ('query { repository(owner:"jsboige", name:"CoursIA") {'
                 + "".join(_PR_STATE_FRAGMENT % {"n": n} for n in chunk) + "} }")
        try:
            # #21436 : `_run_bounded` et non `subprocess.run` -- sur Windows
            # ce dernier ne rend pas la main a l'echeance quand un descendant
            # garde le pipe (pile mesuree du 24/10).
            raw = _run_bounded(
                ["gh", "api", "graphql", "-f", "query=" + query],
                timeout=90,
            ).stdout
            repo = json.loads(raw)["data"]["repository"]
        except Exception:  # noqa: BLE001 - diagnostic best-effort
            continue
        for value in repo.values():
            if value:
                number = value["number"]
                states[number] = value
                fingerprint = _open_pr_fingerprint(number)
                if fingerprint is not None:
                    _repair_store_result("states", number, fingerprint, value)
    return states


_MAIN_HEAD_FRAGMENT = """
  repository(owner:"jsboige", name:"CoursIA") {
    defaultBranchRef { target { ... on Commit { oid
      statusCheckRollup { contexts(first:100) { nodes {
      ... on CheckRun      { name databaseId conclusion completedAt startedAt }
      ... on StatusContext { context state       createdAt }
    } } } } } }
  }
"""


# #19767 : mapping d'un workflow `push` de `main` vers le nom de check
# qui apparait dans le rollup. Une PR qui impute un rouge a `infra_rerun`
# (rejeu) doit pouvoir etre refutee par la conclusion REELLE du meme
# workflow sur le dernier push de `main` -- pas par le rollup, qui peut
# etre en retard pendant les rafales de merges. Le rollup sert de
# premiere passe ; ce mapping sert de deuxieme passe, via l'API
# workflow-directe (cf. `merge_dwell._main_red_motif`, reutilisee
# ci-dessous dans `_enrich_probe_with_workflow_runs`).
#
# Source de verite du nom de check : le bloc `jobs:` du workflow. Pour
# `scripts-tests.yml`, le job s'appelle `scripts-tests` et son `name:` est
# `Scripts Tests (CPU)` (cf. `.github/workflows/scripts-tests.yml` l.183-184).
# Si le workflow ajoute un nouveau job, ce mapping suit.
_WORKFLOW_YML_TO_CHECK_NAMES: dict[str, frozenset[str]] = {
    "scripts-tests.yml": frozenset({"Scripts Tests (CPU)"}),
}


def _observed_legs(names: set[str], declared: str) -> set[str]:
    """Noms OBSERVES des jambes d'un job declare.

    #29389 : un job porte une `strategy.matrix`, GitHub rend un check-run
    par jambe -- `Scripts Tests (CPU) (1)` et `Scripts Tests (CPU) (2)`. Le
    nom DECLARE (`Scripts Tests (CPU)`) n'apparait donc plus tel quel dans
    le rollup. On rend les noms observes qui lui appartiennent, pour que
    la propagation « workflow rouge sur main » -> « check rouge » continue
    de nommer des checks du rollup reel.
    """
    return {n for n in names if base_leg_name(n) == declared}


def _enrich_probe_with_workflow_runs(probe: dict | None,
                                     repo: str = "jsboige/CoursIA",
                                     ) -> dict | None:
    """Croise le rollup avec l'API workflow-directe (#19767).

    Le rollup de `defaultBranchRef` peut etre en retard sur la verite du
    dernier run `push` (mesure du 2026-10-07 : `Scripts Tests (CPU)` est
    reste ROUGE sur 3 push consecutifs de `main` -- `a32a8528` 14:24:35Z,
    `fadbbc01` 14:32:43Z, `ab6aa5b2` 14:45:14Z, doublon d'index `0019`
    du registre jumeau corrige par #19723 -- sans apparaitre comme rouge
    dans le rollup). Un picker qui s'appuie sur le seul rollup classe
    alors le rouge en `infra_rerun` (= REJEU) et la lane est envoyee
    rejouer un rouge REEL de la base, puis le rouge revient au tour
    suivant parce que la base est toujours rouge.

    La verite est dans la conclusion du dernier run `push` du workflow
    sur `main`. On REUTILISE le lecteur `_main_red_motif` (organe
    canonique du DWELL, defaut #18686 + #18790 + #18796 + #19180 +
    #19069) : il itere sur `MAIN_RED_WORKFLOWS` et lit
    `actions/workflows/{yml}/runs?branch={main}&event=push&status=
    completed&per_page=10`, saute les `cancelled`/`skipped` (mesure
    #19069) et considere `timed_out`/`startup_failure` comme rouges
    (defaut #19180). Si le motif est non-None, le workflow est rouge
    sur `main` ; on ajoute alors a `red_keys` les noms de check qui
    pourraient venir de ce workflow (mapping `_WORKFLOW_YML_TO_CHECK_NAMES`).

    Fail-CLOSED a trois etats (3e critere de #19767, reste du
    [NOT-DELIVERED] du 12/10) : un motif None de `_main_red_motif` dit
    « pas de rouge PROUVE », pas « vert prouve ». L'organe lui-meme
    confond vert et illisible dans sa valeur de retour (sa docstring :
    « une couleur illisible ne vaut pas rouge : None ») -- c'est CORRECT
    pour la derogation DWELL qu'il sert, mais INSUFFISANT pour la classe
    `infra_rerun`, qui exige une PREUVE POSITIVE de vert. On distingue
    donc les deux par un wrapper de `fetch` qui observe, SANS re-ecrire
    la lecture (organe-first : l'interpretation des runs reste integralement
    dans `_main_red_motif`), le transport de chaque appel :

    - exception sur l'endpoint des runs d'un workflow, payload malforme,
      ou fenetre sans AUCUN run portant verdict (`MAIN_VERDICT_CONCLUSIONS`,
      constante de l'organe -- dix runs `cancelled` ne prouvent pas un vert) :
      le vert de ce workflow est NON PROUVABLE -> ses check names mappes
      partent dans `undecided_keys`, et `split_base_corroboration` les
      route en `base_undecided` au lieu de `infra` ;
    - exception sur la lecture de la branche par defaut (avant meme les
      runs) : tous les workflows sont non prouvables ;
    - lecture saine AVEC verdict : le None de l'organe vaut vert CORROBORE,
      le probe reste inchange (le rejeu reste justifie).

    Si `_main_red_motif` retourne None SANS avoir consulte le fetch (organe
    remplace, tests) ou si l'import de `merge_dwell` echoue, on rend le
    probe inchange : on ne declasse que sur observation POSITIVE
    d'illisibilite, jamais sur absence d'observation. C'est le sens de la
    regle : un instrument de plus ne doit jamais elargir la classe
    `infra_rerun` sans preuve.

    L'effet SUR LE PICKER, dit sans euphemisme (reserve du coordinateur du
    2026-12-17 07:32Z) : quand l'organe rend un motif, ce motif est un
    ROUGE PROUVE de `main`, et le picker le propage aux checks qu'il nomme --
    `red_keys`, donc la classe `base` (heritage), **jamais** `infra_rerun`.
    Avant correction, le motif du grain du CHECK-RUN ne se propageait a
    aucun check (il nomme le check, pas le `display_name` du workflow) : la
    jambe rouge partait en `infra_rerun`, c'est-a-dire « vert corrobore »
    sur un `main` rouge -- la lane etait envoyee rejouer un rouge reel, et le
    rouge revenait au tour suivant. Le picker ne *decide* rien ici : il
    TRANSPORTE le verdict de l'organe ; c'est l'organe qui lit la couleur.
    """
    if probe is None:
        return None
    try:
        from ci.merge_dwell import (_main_red_motif, MAIN_RED_WORKFLOWS,
                                    MAIN_VERDICT_CONCLUSIONS,
                                    main_red_declared_check,
                                    _gh_json as _organ_fetch)
    except Exception:  # noqa: BLE001 - cross-check optionnel, jamais bloquant
        return probe
    # Transport observe par workflow : {yml: {"ok": bool, "verdict": bool}}.
    # Un yml absent = non consulte par l'organe (pas de declassement).
    reads: dict[str, dict] = {}
    default_branch_failed = False

    def _tracking_fetch(path: str):
        ymls = [y for y, _ in MAIN_RED_WORKFLOWS
                if "workflows/{}/runs".format(y) in path]
        try:
            payload = _organ_fetch(path)
        except Exception:
            if ymls:
                for y in ymls:
                    reads[y] = {"ok": False, "verdict": False}
            else:
                # Lecture hors runs (branche par defaut) : sans elle, rien
                # n'est lisible.
                nonlocal default_branch_failed
                default_branch_failed = True
            raise
        if ymls:
            verdict = False
            runs = (payload.get("workflow_runs")
                    if isinstance(payload, dict) else None) or []
            for run in runs:
                if isinstance(run, dict) and run.get(
                        "conclusion") in MAIN_VERDICT_CONCLUSIONS:
                    verdict = True
                    break
            for y in ymls:
                reads[y] = {"ok": isinstance(payload, dict)
                            and "workflow_runs" in payload,
                            "verdict": verdict}
        return payload

    try:
        motif = _main_red_motif(repo, fetch=_tracking_fetch)
    except Exception:  # noqa: BLE001
        return probe
    if motif is None:
        names = probe.get("names") or set()
        unreadable = set()
        for yml, _display in MAIN_RED_WORKFLOWS:
            state = reads.get(yml)
            if default_branch_failed or (state is not None
                                         and not (state["ok"]
                                                  and state["verdict"])):
                unreadable.add(yml)
        if not unreadable:
            # Vert lisible (ou organe non consulte) : rien a declasser.
            return probe
        undecided = {obs
                     for y in unreadable
                     for cn in _WORKFLOW_YML_TO_CHECK_NAMES.get(y, frozenset())
                     for obs in _observed_legs(names, cn)}
        if not undecided:
            return probe
        # Le vert de ces checks n'est PAS prouvable : on le DIT au split
        # au lieu de laisser un rollup perime trancher en `infra`.
        return {"sha": probe.get("sha", ""),
                "red_keys": set(probe.get("red_keys") or set()),
                "names": names, "undecided_keys": undecided}
    # Motif non-None : au moins un canary workflow est rouge. On
    # cherche lequel par son display_name, et on propage aux check
    # names du mapping. Si le display_name ne matche aucun canary,
    # on ne peut pas propager (defaut d'inventaire, pas d'extension
    # silencieuse) -- le rollup reste la seule lecture.
    enriched = set(probe.get("red_keys") or set())
    names = probe.get("names") or set()
    for yml, display_name in MAIN_RED_WORKFLOWS:
        # Le motif contient le display_name : on filtre par yml. Si
        # le motif parle d'un autre workflow, on ignore -- on ne
        # sait pas propager.
        if display_name not in motif:
            continue
        for cn in _WORKFLOW_YML_TO_CHECK_NAMES.get(yml, frozenset()):
            enriched.update(_observed_legs(names, cn))
    # Le grain du CHECK-RUN nomme le CHECK qui a echec
    # (`Scripts Tests (CPU) (3)`), pas le display_name du workflow : sans
    # cette seconde source, le motif du grain fin ne se propageait a AUCUN
    # check, et la jambe rouge partait en `infra_rerun` -- c'est-a-dire
    # « vert corrobore » sur un `main` qui etait ROUGE (reserve Hermes du
    # 16/12, confirmee par le coordinateur le 2026-12-17 07:32Z). L'organe
    # rend le nom DECLARE du job ; le picker ne fait que le rapprocher des
    # jambes qu'il observe.
    declared = main_red_declared_check(motif)
    if declared:
        enriched.update(_observed_legs(names, declared))
    return {"sha": probe.get("sha", ""), "red_keys": enriched,
            "names": names}


def fetch_main_head_probe(organ_cache: dict | None = None) -> dict | None:
    """Etat des checks sur la branche par defaut, par son rollup (#17154).

    Le predicat de #13545 est « ce rouge existe-t-il AUSSI sur la base ? », et
    il etait teste par la seule corroboration inter-lanes. Celle-ci prouve une
    cause COMMUNE, pas une cause SUR `main` : une instabilite d'execution (mort
    de runner, kill `xdist-watchdog`) tombe sur plusieurs lanes sans que `main`
    la porte. Mesure firsthand du 2026-09-21 (#17154) : `Scripts Tests (CPU)`
    rouge sur #16612 / #17136 / #17141 / #16971 et **`success` sur `main`**
    (run 35548767997, `push`, sha `bf212573c0`).

    L'instrument est le rollup de `defaultBranchRef` -- et il faut dire ce
    qu'il est, mesure a l'appui : ce n'est PAS l'ensemble des check-runs
    attaches au sha de tete. Meme commit, meme instant : GraphQL rend 11 noms
    dont `Scripts Tests (CPU)`, l'endpoint REST `commits/<sha>/check-runs` en
    rend 10 **disjoints**, et `commits/<sha>/status` rend 0. Le rollup est une
    vue de BRANCHE (dernier etat par nom), ce qui est exactement la question
    posee -- « le meme check est-il rouge sur la branche par defaut ? » -- et
    non la vue du commit, qui appartient aux checks de la PR fusionnee. Les
    deux instruments de branche concordent : rollup vert, run `push` vert.

    #19767 : le rollup peut etre en retard sur la verite du dernier run
    `push` (mesure du 2026-10-07, doublon d'index `0019` corrige par
    #19723). Un rollup qui dit vert quand le run est rouge classerait
    un rouge REEL en `infra_rerun` (= REJEU), envoyant la lane rejouer
    un rouge de la base. La deuxieme passe enrichit `red_keys` par
    `_enrich_probe_with_workflow_runs` (qui REUTILISE
    `merge_dwell._main_red_motif`, organe canonique du DWELL).

    Rend ``{"sha": str, "red_keys": set, "names": set}`` ou ``None`` si la
    mesure n'a PAS pu etre prise (panne reseau, `defaultBranchRef` absent,
    rollup vide). ``None`` ne veut pas dire « main est vert » : c'est « on n'a
    pas mesure », et l'appelant retombe alors sur le comportement d'avant
    #17154 (tout impute a la base), jamais sur la classe « infra » --
    fail-closed.

    ``names`` porte le troisieme etat, decisif : un check ABSENT du rollup de
    `main` n'est pas un check vert. Les agregateurs (`PR gate`, `Lane Claim
    Guard`, `Variation Tag Guard`) ne tournent que sur `pull_request` : les
    confondre avec des verts classerait en infra d'execution exactement les
    checks sur lesquels #13545 a construit sa protection. Mesure du
    2026-09-21 : **10 des 11** cles corrobores de l'ouvert sont dans ce cas.
    """
    if organ_cache is None:
        organ_cache = {}
    cached = _repair_cached_main_probe()
    if cached is not None:
        return cached
    try:
        raw = subprocess.run(
            ["gh", "api", "graphql", "-f", "query=query { " + _MAIN_HEAD_FRAGMENT + " }"],
            capture_output=True, text=True, encoding="utf-8", check=True, timeout=90,
        ).stdout
        repo = json.loads(raw)["data"]["repository"]
    except Exception:  # noqa: BLE001 - une panne de mesure ne decide pas a la place de la mesure
        return None
    target = ((repo.get("defaultBranchRef") or {}).get("target") or {})
    contexts = ((((target.get("statusCheckRollup") or {}).get("contexts") or {})
                 .get("nodes")) or [])
    if not contexts:
        return None
    state = {"commits": {"nodes": [{"commit": {"statusCheckRollup": {
        "contexts": {"nodes": contexts}}}}]}}
    red_keys: set[str] = set()
    for ctx in _failed_contexts(state):
        red_keys.update(failed_check_keys(ctx, organ_cache))
    probe = {"sha": target.get("oid") or "", "red_keys": red_keys,
             "names": {(c.get("name") or c.get("context") or "?") for c in contexts}}
    # #19767 : deuxieme passe, lecture directe du dernier run `push` de
    # `main` par workflow. Si rouge, on ajoute a `red_keys` les check
    # names qui pourraient venir de ce workflow. Fail-CLOSED : un
    # enrichissement impossible ne degrade pas le probe.
    probe = _enrich_probe_with_workflow_runs(probe)
    if _pass_snapshot_enabled() and isinstance(probe, dict):
        serializable = dict(probe)
        for key in ("red_keys", "names", "undecided_keys"):
            if key in serializable:
                serializable[key] = sorted(serializable[key] or set())
        _repair_cache()["main_probe"] = {
            "fetched_at": time.time(), "value": serializable}
    return probe


def drop_superseded(contexts: list[dict]) -> list[dict]:
    """Etat COURANT par nom de check : le fold canonique check_run_state.fold_latest.

    Une seule jambe par nom -- la plus recente (cle started_at puis id,
    #11416 : un rerun cree une entree fraiche). Le discriminant reste
    TEMPOREL, jamais nominal seul, et les deux erreurs symetriques
    historiques tombent du meme coup : dedupliquer par nom seul masquait un
    rouge vivant (#11894), ne pas dedupliquer fabriquait de faux rouges
    (#12054, 9 rouges pour 0 reel) ; la cle temporelle tranche.

    Les deux sens de #16765/#16889 sont couverts :
    - un rouge ANTERIEUR au vert recent du meme nom disparait : la lane n'est
      pas renvoyee reparer un check deja vert (mesure 2026-08-22 sur #11916 :
      `Require genre diversity vs prev:` FAILURE du 20/08 + SUCCESS du 22/08
      sur le meme head) ;
    - un vert ou PENDING ANTERIEUR a un rouge recent du meme nom disparait
      aussi : l'etat courant est le seul lu -- plus de PENDING perime lu
      comme check en vol (fausse file-saturation) ni de vert perime comptant
      pour la maturite.

    Les jambes rendues portent les champs bruts (isRequired, databaseId,
    startedAt) enrichis des champs canoniques minuscules par fold_latest.
    Les consommateurs relisent conclusion/state via .upper() : insensible a
    la casse normalisee.
    """
    return list(fold_latest(contexts).values())


def is_aggregator_check(name: str) -> bool:
    """Ce nom de check couvre-t-il plusieurs organes distincts (#14537) ?"""
    return (name in AGGREGATOR_CHECK_NAMES
            or name.startswith(AGGREGATOR_CHECK_PREFIXES))


def _gate_verdicts():
    """`ci/gate_verdicts`, ou None si l'import est impossible.

    Import tardif et defensif : l'organe est optionnel, son absence rend les
    verdicts d'etat illisibles -- donc le fail-closed de l'appelant.
    """
    try:
        sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "ci"))
        import gate_verdicts  # noqa: PLC0415 - import tardif
        return gate_verdicts
    except Exception:  # noqa: BLE001 - organe optionnel, picker robuste
        return None


def _read_check_annotations(check_run_id: int) -> list | None:
    """Annotations d'un check-run, ou None si illisibles.

    La lecture est dans `ci/gate_verdicts` (cache du picker passe en
    rappel) : un seul endroit lit les annotations (#26564).
    """
    gv = _gate_verdicts()
    if gv is None:
        return None
    return gv.read_annotations(check_run_id, _repair_read_annotation, _repair_store_annotation)


def fetch_check_organs(check_run_id: int) -> list[str]:
    """Organes nommes par la banniere d'annotation de l'agregateur.

    L'agregateur termine par ``::error::Organes bloquants en echec : <organe
    organe...>`` -- c'est la seule surface qui nomme l'organe reellement tombe,
    le nom du check-run ne le porte pas. Best-effort et fail-closed : une
    annotation illisible rend [], et l'appelant exclut alors le check de la
    corroboration au lieu de le laisser corroborer par son nom.
    """
    annotations = _read_check_annotations(check_run_id)
    if annotations is None:
        return []
    organs: list[str] = []
    for ann in annotations or []:
        match = _ORGAN_BANNER_RE.search(ann.get("message") or "")
        if not match:
            continue
        for organ in match.group(1).split():
            if organ not in organs:
                organs.append(organ)
    return organs


# #15764 : clauses du message FAIL du gate agregateur (scripts/pr_gate.py
# `verdict`, #15693/#15905). "failing checks:" porte les VRAIS rouges ; les
# deux clauses "checks that hit their declared timeout-minutes" / "checks
# that never concluded" portent les constituants COUPES, chaque entree
# pouvant trainer son annotation "name (conclusion, duree)". C'est la seule
# preuve causale BORNEE : ce message NOMME, pour CET agregateur, les
# constituants qui l'ont fait echouer -- la coexistence d'un CANCELLED
# quelconque dans le rollup ne prouve rien (review #15764).
_GATE_FAILED_CLAUSE_RE = re.compile(r"failing checks:\s*(?P<names>[^;]+)")
_GATE_CUT_CLAUSE_RE = re.compile(
    r"(?:checks that hit their declared timeout-minutes"
    r"|checks that never concluded)[^:]*:\s*(?P<names>[^;]+)")


def _split_gate_entries(chunk: str) -> list[str]:
    """Noms nus d'une liste d'entrees du message FAIL.

    Separe sur les virgules HORS parentheses (une entree coupee porte son
    annotation "name (cancelled, 29m13s)", qui contient une virgule), puis
    retire l'annotation finale pour ne garder que le nom.
    """
    names: list[str] = []
    for entry in re.split(r",\s*(?![^()]*\))", chunk.strip()):
        name = re.sub(r"\s*\([^()]*\)\s*$", "", entry).strip()
        if name:
            names.append(name)
    return names


def parse_gate_failure(message: str) -> tuple[list[str], list[str]]:
    """(vrais_rouges_nommes, coupes_nommes) depuis un message FAIL du gate.

    Rend ([], []) quand le message n'est pas un FAIL (DWELL, STARVED,
    annotation illisible) : l'absence de preuve est tranchee FAIL-CLOSED par
    l'appelant -- jamais en exemption.
    """
    if not isinstance(message, str) or "FAIL -- " not in message:
        return [], []
    failed: list[str] = []
    cut: list[str] = []
    m = _GATE_FAILED_CLAUSE_RE.search(message)
    if m:
        failed = _split_gate_entries(m.group("names"))
    for m in _GATE_CUT_CLAUSE_RE.finditer(message):
        chunk = m.group("names")
        # La clause timeout embarque sa guidance apres " -- " : les noms
        # s'arretent au premier separateur, sinon la guidance serait prise
        # pour un constituant.
        dash = chunk.find(" -- ")
        if dash != -1:
            chunk = chunk[:dash]
        cut.extend(_split_gate_entries(chunk))
    return failed, [n for n in cut if n]


def fetch_gate_cut_evidence(check_run_id: int) -> tuple[list[str], list[str]]:
    """(vrais rouges, coupes) NOMMES par le message FAIL du gate lui-meme.

    L'annotation ``::error::[pr-gate] FAIL -- ...`` du check-run porte le
    verdict du gate -- la seule surface qui nomme, pour CET agregateur, les
    constituants qui l'ont fait echouer, clause par clause. Best-effort et
    fail-closed comme ``fetch_check_organs`` : annotations illisibles ou
    verdict non-FAIL rendent ([], []), et SANS preuve la lane repare.
    """
    annotations = _read_check_annotations(check_run_id)
    if annotations is None:
        return [], []
    failed: list[str] = []
    cut: list[str] = []
    for ann in annotations or []:
        ann_failed, ann_cut = parse_gate_failure(ann.get("message") or "")
        failed.extend(ann_failed)
        cut.extend(ann_cut)
    return failed, cut


def fetch_check_dwell(check_run_id: int) -> dict | None:
    """Echeance d'un plancher de DWELL, ou None si l'annotation n'en porte pas.

    #15910 : un agregateur rouge par DWELL n'a **aucun organe** tombe -- le
    plancher vaut 120 min et seul l'ecoulement du temps le leve. Sans cette
    lecture, ``fetch_check_organs`` rend ``[]`` et l'appelant confond « rien a
    lire » (le DWELL est la cause) avec « pas pu lire » (fail-closed, rouge
    rendu a la lane) : la lane brulait son cycle a chercher dans son diff une
    cause inexistante, et trois PRs poussees dans la meme fenetre suffisaient a
    declencher P0 par le seul minuteur.

    Le FORMAT du message n'est pas re-decrit ici : il appartient a
    `scripts/ci/merge_dwell.py`, qui l'emet (`evaluate`) et qui en expose
    l'inverse (`parse_pending_message`). Une copie locale deriverait en silence.

    Best-effort comme son voisin : annotation illisible -> ``None``, et
    l'appelant retombe sur le fail-closed (le rouge reste a la lane).
    """
    verdict = fetch_check_unknown_verdict(check_run_id)
    return verdict if (verdict or {}).get("state") == "dwell" else None


def fetch_check_unknown_verdict(check_run_id: int) -> dict | None:
    """Verdict d'etat NON REPARABLE porte par l'annotation, ou None.

    DWELL (#15910, un plancher a ecouler) ou INCONCLUSIVE du gate (#26564,
    quota d'installation epuise : l'etat des checks est INCONNU, pas faux).
    Aucun des deux ne nomme d'organe : ce sont des ETATS, pas des defauts de
    la PR. La lecture est dans `ci/gate_verdicts` ; le format de chaque
    message appartient a son emetteur (`merge_dwell`, `pr_gate`).
    """
    gv = _gate_verdicts()
    if gv is None:
        return None
    return gv.unknown_verdict(check_run_id, _repair_read_annotation, _repair_store_annotation)


def failed_check_keys(ctx: dict, organ_cache: dict) -> list[str]:
    """Cles de CAUSE d'un check rouge, pas de son nom de job (#14537, #14567).

    Check direct (``Scripts Tests (CPU)``) : le nom EST la cause, on le rend
    tel quel -- c'est le cas fondateur #13545 et il reste corroborable par nom.
    Agregateur (``Always-on guards``, ``PR gate``) : la cause est l'ORGANE nomme
    par l'annotation du check-run ; sans organe lisible (pas d'id, annotation
    illisible), la cle est VIDE -- fail-closed, un agregateur ne peut pas
    corroborer sur la seule foi de son nom.
    """
    name = ctx.get("name") or ctx.get("context") or "?"
    if not is_aggregator_check(name):
        return [name]
    run_id = ctx.get("databaseId")
    if run_id is None:
        return []
    if run_id not in organ_cache:
        organ_cache[run_id] = fetch_check_organs(run_id)
    return [f"{name} :: {organ}" for organ in organ_cache[run_id]]


def _failed_contexts(state: dict | None) -> list[dict]:
    """Contexts rouges vivants d'un etat GraphQL (rollup, dedup temporel)."""
    if not state:
        return []
    commits = state.get("commits", {}).get("nodes") or []
    rollup = (commits[0]["commit"].get("statusCheckRollup") if commits else None) or {}
    return [ctx for ctx in drop_superseded(
        (rollup.get("contexts", {}) or {}).get("nodes") or [])
        if (ctx.get("conclusion") or ctx.get("state") or "").upper() in CHECK_FAILED]


def impute_base_reds(states_by_number: dict[int, dict],
                     lane_by_number: dict[int, str | None],
                     organ_cache: dict | None = None,
                     unresolved_out: list[tuple[str, int]] | None = None,
                     names_out: dict[str, set[str]] | None = None,
                     ) -> dict[str, list[int]]:
    """Checks rouges de meme CAUSE chez >=2 LANES distinctes : imputes a la base (#13545, #14537).

    Le predicat que le garde n'avait pas : « ce rouge existe-t-il aussi sur la
    base ? ». Un check qui echoue pour la meme cause sur des lanes sans rapport
    ne peut pas etre un defaut de chacune -- elles partagent la base (mesure
    2026-08-29 : `Scripts Tests (CPU)` rouge sur 11 PRs / 4 lanes pour un seul
    test casse sur main).

    Les deux cles du predicat ont ete refaites (#14537, mesure 2026-09-03) :
    l'unite de corroboration est le TAG DE LANE du grain tag, pas
    ``author.login`` -- c'est l'identite de poussee partagee des cinq lanes
    (52 PRs sur 59 sous ``jsboige``), donc l'ancien predicat ne croisait jamais
    le cas nominal et ne tenait qu'a l'accident du compte de poussee ; et la
    cle de regroupement est la CAUSE -- l'organe nomme par l'annotation pour un
    agregateur, le nom pour un check direct -- pas le nom du job, identique
    quel que soit l'organe enfant tombe.

    Fail-closed aux deux bouts : une PR sans tag de lane lisible reste HORS
    corroboration (elle n'irait grossir aucun seau), et un agregateur sans
    organe lisible non plus -- il est signale dans ``unresolved_out`` pour que
    la sortie dise qu'elle n'a pas pu trancher, et le rouge reste a la lane,
    seul cote qui peut le reparer (#14567).

    Renvoie {cle de cause: [numeros de PRs corroborantes]} (numerotes uniques).
    ``names_out`` recoit {cle de cause: noms de check} -- necessaire depuis
    #17154 pour interroger la PRESENCE de chaque check sur `main`, une cle de
    cause d'agregateur etant « nom :: organe » et non un nom.
    """
    if organ_cache is None:
        organ_cache = {}
    failures: dict[str, dict[str, list[int]]] = {}
    for number, state in states_by_number.items():
        lane = lane_by_number.get(number)
        if not lane:
            continue  # sans tag lisible : hors corroboration (fail-closed)
        for ctx in _failed_contexts(state):
            keys = failed_check_keys(ctx, organ_cache)
            if not keys:
                if unresolved_out is not None:
                    unresolved_out.append(
                        (ctx.get("name") or ctx.get("context") or "?", number))
                continue
            ctx_name = ctx.get("name") or ctx.get("context") or "?"
            for key in keys:
                failures.setdefault(key, {}).setdefault(lane, []).append(number)
                if names_out is not None:
                    names_out.setdefault(key, set()).add(ctx_name)
    return {key: sorted({n for nums in lanes.values() for n in nums})
            for key, lanes in failures.items()
            if len(lanes) >= 2}


def split_base_corroboration(corroborated: dict[str, list[int]],
                             names_by_key: dict[str, set[str]],
                             probe: dict | None,
                             diff_bounded: set[str] | None = None,
                             ) -> tuple[dict[str, list[int]], dict[str, list[int]],
                                        dict[str, list[int]]]:
    """Trie la corroboration inter-lanes selon l'etat du MEME check sur `main` (#17154).

    Trois sorties, parce qu'il y a trois etats mesures -- pas deux :

    - ``base`` : le check est ROUGE sur la tete de `main` -> cause de base,
      comportement d'avant #17154, inchange (regle #13545/#14537 intacte) ;
    - ``infra`` : le check est PRESENT sur `main` et VERT -> la corroboration
      porte sur une instabilite d'execution, pas sur la base ; le geste est le
      rejeu (`infra_rerun_cause`), pas une reparation ni un routage coordinateur ;
    - ``undecided`` : le check est ABSENT du rollup de `main` -- un agregateur
      qui ne tourne que sur `pull_request` n'y figure jamais, et « absent »
      n'est pas « vert ». On ne tranche pas, et on retombe sur le comportement
      d'avant #17154 (impute a la base), en le DISANT : c'est la philosophie
      de #14567, ou l'echec de mesure ne doit jamais passer pour un acquittement.
      Les cles ``undecided`` sont donc AUSSI dans ``base``. #19767 (3e critere) :
      y entre AUSSI le cas « present et vert dans le rollup, mais vert NON
      PROUVABLE par la lecture workflow-directe » -- la sonde le dit par
      ``probe["undecided_keys"]`` (pose par ``_enrich_probe_with_workflow_runs``
      quand le run `push` du workflow est illisible ou sans verdict) : un vert
      non prouvable ne vaut JAMAIS la classe `infra`.

    ``probe`` a ``None`` (mesure non prise) vaut pour la totalite du tri :
    tout part en ``base``. Une sonde indisponible ne doit jamais elargir la
    nouvelle classe -- c'est le sens fail-closed du defaut.

    ``diff_bounded`` (#19645) : noms de checks qui ne lisent QUE les lignes
    ajoutees par la PR (``argv`` contient ``--diff {base_ref}...HEAD``) ou
    comparent explicitement base vs head par ``delta_argv``. Pour ces checks,
    le rouge ne peut PAS heriter de `main` par definition -- la cause est
    forcement dans le diff de la PR. On les place dans ``undecided`` SEUL
    (jamais dans ``base``) : un check declare borne au diff ne beneficie
    PAS du repli ``undecided -> base``, parce que la mesure (le check
    n'est pas sur `main`) n'est pas un « je ne sais pas » mais un « il ne
    peut pas venir de la base ». Si ``diff_bounded`` est ``None`` (defaut),
    aucun filtre n'est applique -- comportement d'avant #19645.
    """
    if not corroborated or probe is None:
        return dict(corroborated), {}, {}
    diff_bounded = diff_bounded or set()
    base: dict[str, list[int]] = {}
    infra: dict[str, list[int]] = {}
    undecided: dict[str, list[int]] = {}
    for key, nums in corroborated.items():
        names = names_by_key.get(key) or set()
        # Cle de base apres retrait du suffixe agregateur « :: organ » : un
        # agregateur `PR gate :: prose-counts-guard` doit beneficier du meme
        # filtre qu'un check direct `prose-counts-guard`. La cle d'origine
        # est `<nom_agregateur> :: <nom_organe>`, l'organe est l'APRES.
        base_key = key.rsplit(" :: ", 1)[-1] if " :: " in key else key
        if base_key in diff_bounded:
            # Borne au diff : JAMAIS `base`. On garde dans `undecided` pour
            # que la sortie le DISE -- la cause est forcement dans la PR.
            undecided[key] = nums
            continue
        if key in probe["red_keys"]:
            base[key] = nums
        elif names and names <= probe["names"]:
            # #19767 (3e critere) : le vert du rollup ne vaut classe
            # `infra` que si la lecture workflow-directe l'a CORROBORE
            # (lisible, avec verdict). Un check dont le vert n'est PAS
            # prouvable -- `undecided_keys`, pose sur la sonde par
            # `_enrich_probe_with_workflow_runs` quand `_main_red_motif`
            # n'a pas pu lire le run -- ne doit JAMAIS partir en rejeu :
            # undecided + base, fail-closed, comme l'absence du rollup.
            if (probe.get("undecided_keys") or set()) & (names | {key}):
                undecided[key] = nums
                base[key] = nums
            else:
                infra[key] = nums
        else:
            undecided[key] = nums
            base[key] = nums  # fail-closed : jamais un acquittement par defaut
    return base, infra, undecided


def infra_rerun_cause(name: str) -> str:
    """Geste pour un rouge vert sur `main` : le REJEU, pas une reparation (#17154).

    L'issue fondatrice : `base_inherited` disait a la lane « pas le votre, pas
    reparable par la lane -- tache COORDINATEUR », donc **aucune action** --
    alors qu'un rejeu a tete constante leve le rouge (verifie le 2026-09-21 sur
    #17144 : apres rejeu, `PR gate` rend `settled: 81 check(s) green`). La lane
    etait dissuadee du SEUL geste qui repare ; le rouge s'installait, la PR
    restait bloquee, et le cycle suivant repartait sur un grain de reparation
    inexistant.

    Le geste est donne SANS id : le picker ne connait pas l'id du *workflow
    run*, et l'id du check-run n'en est pas un -- l'y confondre produirait une
    commande fausse. La lane le resout par `gh run list --branch <branche>`.
    """
    return (f"infra d'execution (vert sur main) : {name} -- rejeu de la jambe a "
            f"tete constante (`gh run list --branch <branche>` puis "
            f"`gh run rerun <run_id> --failed`), sans re-armer DWELL")


def _has_failed_check(state: dict | None) -> bool:
    if not state:
        return False
    commits = state.get("commits", {}).get("nodes") or []
    rollup = (commits[0]["commit"].get("statusCheckRollup") if commits else None) or {}
    contexts = drop_superseded((rollup.get("contexts", {}) or {}).get("nodes") or [])
    return any((c.get("conclusion") or c.get("state") or "").upper() in CHECK_FAILED
               for c in contexts)


def cut_constituents(contexts: list[dict]) -> tuple[list[str], bool]:
    """Constituants COUPES, et « un vrai rouge existe-t-il ailleurs ? ».

    Rend `(noms_coupes, un_vrai_rouge_existe)` en ne regardant QUE les checks
    non-agregateurs : un agregateur rouge ne peut pas etre sa propre preuve.

    C'est le discriminant de #15763. Mesure du 2026-09-12 sur #15657 et #15660,
    lues sur le head exact :

        PR gate             | conclusion=FAILURE   | isRequired=true
        ICT tests/ (55)     | conclusion=CANCELLED | isRequired=false
        Scripts Tests (CPU) | conclusion=CANCELLED | isRequired=false

    `CANCELLED` etant hors de CHECK_FAILED, ces deux constituants ne tombaient
    NI dans `causes` NI dans `advisory` : le picker ne les mis-attribuait meme
    pas, il les rendait INVISIBLES, et la lane recevait `check requis en echec :
    PR gate` tout court -- un agregateur a reparer, sans rien qui dise quoi.
    """
    cut: list[str] = []
    real_red = False
    for ctx in contexts:
        name = ctx.get("name") or ctx.get("context") or "?"
        if is_aggregator_check(name):
            continue
        verdict = (ctx.get("conclusion") or ctx.get("state") or "").upper()
        if verdict in CHECK_REALLY_RED:
            real_red = True
        elif verdict in CHECK_CUT and name not in cut:
            cut.append(name)
    return cut, real_red


def gate_evidence_for(state: dict, cache: dict[int, tuple[list[str], list[str]]],
                      ) -> dict[str, tuple[list[str], list[str]]] | None:
    """Preuve causale bornee pour les agregateurs candidats a l'exemption.

    Ne paie l'appel d'annotations QUE si le rollup presente deja la
    configuration candidate (un constituant coupe, aucun vrai rouge, un
    agregateur requis en FAILURE) -- sinon rend None et ``blocking_causes``
    reste fail-closed. Un agregateur sans ``databaseId`` n'est pas sonde :
    pas de preuve possible, pas d'exemption (#15764).
    """
    commits = state.get("commits", {}).get("nodes") or []
    rollup = (commits[0]["commit"].get("statusCheckRollup") if commits else None) or {}
    contexts = drop_superseded((rollup.get("contexts", {}) or {}).get("nodes") or [])
    cut, real_red = cut_constituents(contexts)
    if not cut or real_red:
        return None
    evidence: dict[str, tuple[list[str], list[str]]] = {}
    for ctx in contexts:
        name = ctx.get("name") or ctx.get("context") or "?"
        if not is_aggregator_check(name):
            continue
        verdict = (ctx.get("conclusion") or ctx.get("state") or "").upper()
        if verdict != "FAILURE" or not ctx.get("isRequired"):
            continue
        run_id = ctx.get("databaseId")
        if run_id is None:
            continue
        if run_id not in cache:
            cache[run_id] = fetch_gate_cut_evidence(run_id)
        evidence[name] = cache[run_id]
    return evidence or None


def blocking_causes(state: dict, *, age_hours: float | None = None,
                    saturation_hours: float | None = None,
                    inherited: set[str] | None = None,
                    infra_rerun: set[str] | None = None,
                    resolved_keys_by_name: dict[str, set[str]] | None = None,
                    dwell_by_name: dict[str, dict] | None = None,
                    gate_evidence: dict[str, tuple[list[str], list[str]]] | None = None,
                    review_points_clear: bool = False,
                    ) -> list[str]:
    """Causes qui empechent VRAIMENT le merge, formulees en geste de reparation.

    `mergeStateStatus: BLOCKED` n'est deliberement PAS une cause : il vaut
    aussi pour "en attente de review", que la lane ne peut pas lever -- c'est
    au coordinateur de merger. Verifie firsthand sur #12108 le 2026-08-22 :
    BLOCKED, MERGEABLE, zero check en echec. L'accuser aurait renvoye la lane
    reparer une PR qui n'a rien a reparer.

    `file_saturation` (issue #12830, mandant c.508-L2 + ai-01 c.1331p69) : le
    3ᵉ etat distinct de `mergeStateStatus: BLOCKED` est `BLOCKED + MERGEABLE
    + statusCheckRollup.state=PENDING > saturation_hours`. La lane pioche sur
    un pool virtuellement vide parce que ce 3ᵉ etat n'etait pas declencheur
    (mesure ai-01 du 2026-08-26T04:52Z : 1000 runs en file, 14 concurrents,
    attente observee 4 h 25 -- c'est le regime nominal, plus un cas limite).
    Le critere exige qu'AUCUN check n'ait demarre (PENDING/QUEUED partout)
    sur une PR MERGEABLE : c'est exactement la file qui n'a pas bouge, pas
    un rouge substance. La cause est formulee comme geste = commentaire
    + `--ignore-red` ou `rerun/updater-branch` selon le cas -- la lane peut
    poser un acte (commenter) mais ne peut pas derainer la file seule.

    `review_points_clear` (defaut False = fail-closed) : l'appelant declare que
    l'organe du merge-gate B.0 a EVALUE les surfaces de review de cette PR et
    n'y a trouve aucun point non leve. Un `CHANGES_REQUESTED` encore affiche
    n'est alors PAS une cause -- GitHub conserve la derniere review PAR AUTEUR,
    donc la reserve d'un tiers reste `CHANGES_REQUESTED` a jamais meme quand une
    review TIERCE posterieure l'a levee ; l'organe, lui, lit la levee. Mesure
    fondatrice #18829 : CR Hermes du 02/10 10:29Z, leve par ai-01 le 04/10
    02:35Z, organe rc=0 -- et le picker ouvrait quand meme une file de
    reparation sur la PR, premier geste de la lane. Defaut False : sans verdict
    d'organe (panne, PR jamais evaluee) la cause est CONSERVEE.

    Le critere reste PASSIF si `age_hours` ou `saturation_hours` ne sont pas
    fournis (defaut=None), ce qui preserve la signature utilisee par les 12
    tests existants (cf `_state(...)` qui ne porte pas `age_hours`).
    """
    causes: list[str] = []
    advisory: list[str] = []
    commits = state.get("commits", {}).get("nodes") or []
    rollup = (commits[0]["commit"].get("statusCheckRollup") if commits else None) or {}
    contexts = drop_superseded((rollup.get("contexts", {}) or {}).get("nodes") or [])
    cut, real_red = cut_constituents(contexts)
    for ctx in contexts:
        name = ctx.get("name") or ctx.get("context") or "?"
        verdict = (ctx.get("conclusion") or ctx.get("state") or "").upper()
        if verdict not in CHECK_FAILED:
            # #15769 : un requis non conclu (CANCELLED/STALE/SKIPPED/NEUTRAL)
            # empeche le merge sans que la lane puisse quoi que ce soit -- le
            # `continue` historique le filtrait exactement comme un advisory
            # vert, AVANT le test `isRequired` : la PR etait BLOCKED sans
            # aucune cause rendue (7 PRs simultanees le 2026-09-12). Cause
            # distincte d'un echec : le geste est la reprise coordinateur, pas
            # une reparation de lane. Un advisory non conclu reste du bruit.
            if verdict in CHECK_UNCONCLUDED and ctx.get("isRequired"):
                cause = f"check requis non conclu : {name} ({verdict})"
                if cause not in causes:
                    causes.append(cause)
            continue
        if dwell_by_name and name in dwell_by_name:
            # #15910 : ce rouge est un MINUTEUR, pas un defaut. Le gate le dit
            # dans son texte (plancher de 120 min) ; le compter comme « check
            # requis en echec » envoyait la lane chercher dans son diff une
            # cause qui n'existe pas. Le seul geste correct est l'attente -- on
            # ne fabrique donc aucune cause, et le declencheur `count` ne peut
            # plus basculer tout le cycle sur une reparation inexistante.
            continue
        if infra_rerun:
            # #17154 : rouge corrobore par >=2 lanes mais VERT sur la tete de
            # `main` -- une instabilite d'execution, pas une cause de base. La
            # cause est rendue, avec le geste qui la leve, parce que la lane
            # PEUT la lever : c'est l'inverse exact de `inherited` ci-dessous,
            # qui retire la cause faute de geste possible. Position : APRES le
            # filtre DWELL -- un minuteur reste un minuteur, et un rejeu ne
            # l'avance pas (rejouer le remet a zero).
            keys = (resolved_keys_by_name or {}).get(name) or {name}
            if keys <= infra_rerun:
                cause = infra_rerun_cause(name)
                if cause not in causes:
                    causes.append(cause)
                continue
        if inherited:
            # #13545/#14537 : rouge impute a la base (cause commune corroboree
            # chez >=2 lanes distinctes) -- pas reparable par cette lane. Pour
            # un agregateur, l'appartenance se teste sur ses CAUSES resolues
            # (organes), pas sur son nom identique quel que soit l'organe tombe.
            # Un aggregateur partiellement herite (un organe a la base, un autre
            # a la lane) reste une cause : la lane doit encore reparer le sien.
            keys = (resolved_keys_by_name or {}).get(name) or {name}
            if keys <= inherited:
                continue
        if ctx.get("isRequired"):
            # #15763 : un AGREGATEUR requis rouge dont aucun constituant n'est
            # un vrai rouge, mais dont au moins un a ete COUPE, n'est pas
            # reparable par cette lane. Le dire, avec le geste qui le leve --
            # meme forme que `file_saturation` ci-dessous, qui traite deja un
            # faux-rouge non-reparable sans pour autant dispenser la lane de
            # la justification ecrite qu'exige `--ignore-red`.
            #
            # Fail-CLOSED dans le bon sens : des qu'UN constituant porte un
            # vrai rouge (FAILURE / ACTION_REQUIRED / ERROR), la cause reste
            # « check requis en echec » et la lane repare. On ne dispense
            # jamais d'une reparation reelle ; on cesse seulement d'en
            # prescrire une qui n'existe pas.
            #
            # #15764 (review bloquante) : la coexistence d'un constituant
            # COUPE dans le rollup n'etablit PAS la causalite -- un gate
            # echoue aussi sur DWELL, une regle interne ou un constituant
            # reel que la dedup temporelle a masque, pendant qu'un advisory
            # independant est coupe par `concurrency`. La preuve causale
            # bornee est le message FAIL du gate LUI-MEME (annotations du
            # check-run, `fetch_gate_cut_evidence`) : il NOMME les
            # constituants qui l'ont fait echouer, clause par clause. Sans
            # preuve -- pas de `gate_evidence`, ou un vrai rouge nomme, ou
            # des coupes nommes qui ne sont pas dans CE rollup -- on reste
            # sur « check requis en echec » : fail-closed, la lane repare.
            if is_aggregator_check(name) and cut and not real_red:
                evidence = (gate_evidence or {}).get(name)
                named_failed = list(evidence[0]) if evidence else []
                named_cut = list(evidence[1]) if evidence else []
                corroborated = [n for n in named_cut if n in cut]
                if evidence is not None and not named_failed and corroborated:
                    cause = (
                        f"{name} rouge par constituant(s) COUPE(S), nommes par son "
                        f"propre message FAIL -- pas par un defaut de code : "
                        f"{', '.join(corroborated[:3])} -- NON REPARABLE "
                        f"par la lane (un kill `timeout-minutes` ou un "
                        f"`cancel-in-progress` rend `cancelled`, jamais `failure` : "
                        f"la couleur ne distingue pas « le code est faux » de « la "
                        f"machine a ete coupee »). Geste : rejouer la jambe "
                        f"(`gh run rerun <run_id> --job <job_id>`), ou commenter la "
                        f"PR pour imputer le rouge a la base puis `--ignore-red`. "
                        f"Ne PAS chercher quoi corriger dans le diff."
                    )
                else:
                    cause = f"check requis en echec : {name}"
            else:
                cause = f"check requis en echec : {name}"
            if cause not in causes:
                causes.append(cause)
        elif name not in advisory:
            advisory.append(name)
    if state.get("mergeable") == "CONFLICTING":
        causes.append("conflits avec main -> rebaser")
    latest: dict[str, dict] = {}
    body_latest: dict[str, dict] = {}
    # #16926 : sous token COMMENT-only, le verdict d'une review vit dans son
    # CORPS (prefixe VERDICT: / marqueurs de persona), invisible a
    # reviews[].state. L'organe pool_review_verdicts lit ces voix -- importe,
    # jamais copie. Les verdicts en COMMENTAIRES d'issue restent couverts par
    # la 4e cause via check_unaddressed_nits (B.0).
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "ci"))
    from pool_review_verdicts import _voice  # noqa: E402, PLC0415 - import tardif
    for review in (state.get("reviews", {}) or {}).get("nodes") or []:
        if review["state"] in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
            latest[review["author"]["login"]] = review
            continue
        if review["state"] == "COMMENTED":
            found = _voice(review.get("body"))
            if found and found.get("verdict"):
                login = review["author"]["login"]
                prev = body_latest.get(login)
                if prev is None or (review.get("submittedAt") or "") >= prev["submittedAt"]:
                    body_latest[login] = {"login": login,
                                          "verdict": found["verdict"],
                                          "submittedAt": review.get("submittedAt") or ""}
    for login, review in latest.items():
        if review["state"] == "CHANGES_REQUESTED":
            if review_points_clear:
                # Cf la docstring : l'organe a evalue les surfaces de review et
                # n'a rien trouve de non leve. L'etat natif est alors un residu
                # de GitHub (derniere review PAR AUTEUR), pas un verdict vivant.
                # Le compter ferait ouvrir une file de reparation sur une PR que
                # le merge-gate accepte (#18829).
                continue
            causes.append(f"CHANGES_REQUESTED non leve ({login})")
    # #16926 : verdict de corps vivant sous COMMENTED -- meme regle de primaute
    # que l'etat natif : si l'organe B.0 a evalue les surfaces et n'a rien
    # trouve de non leve, le verdict est un residu, pas une file a ouvrir.
    for login in sorted(body_latest):
        entry = body_latest[login]
        if entry["verdict"] in ("CONCERNS", "CHANGES_REQUESTED") and not review_points_clear:
            cause = (f"verdict de corps non leve : {entry['verdict']} ({login})"
                     " -- organe pool_review_verdicts (#16926)")
            if cause not in causes:
                causes.append(cause)
    # 3ᵉ declencheur `file_saturation` (cf issue #12830) : aucun check n'a
    # demarre (PENDING/QUEUED partout), pas de conflit, pas de CHANGES_REQUESTED
    # non leve, et la PR est ouverte depuis plus de `saturation_hours`.
    # On ne l'ajoute que si rien d'autre n'a deja ete trouve : un rouge
    # substance prime sur la file-saturation (la lane reparera la substance,
    # la file draine naturellement).
    if (age_hours is not None and saturation_hours is not None
            and age_hours >= saturation_hours
            and state.get("mergeable") == "MERGEABLE"
            and not causes
            and contexts):
        statuses = {(c.get("conclusion") or c.get("state") or "").upper() for c in contexts}
        if statuses <= {"PENDING", "QUEUED", ""}:
            causes.append(
                f"file_saturation : {len(contexts)} check(s) tous pending depuis > "
                f"{int(saturation_hours)}h (faux-rouge non-reparable par la lane -- "
                f"commenter la PR + --ignore-red ou rerun/updater-branch si gel CI)"
            )
    if causes and advisory:
        # #13545 : l'advisory n'est pas une seconde panne independante --
        # c'est la CAUSE probable du requis rouge au-dessus (PR gate est un
        # agregateur : il est rouge PARCE QUE Scripts Tests l'est). Dire le
        # lien plutot que deux lignes qui se contredisent (« requis en
        # echec » vs « non bloquant ») sur le meme rouge.
        causes.append("(diagnostic, non bloquant : " + ", ".join(advisory[:3])
                      + " -- cause probable du requis ci-dessus, reparer UNE cause)")
    return causes


def _is_adjacency_red(body: str) -> str | bool:
    """Verdict LIGHT-genre adjacency pour le corps d'une PR rouge (#13967).

    Pont entre l'organe `scripts/ci/variation_adjacency_guard.py` (verdict
    G-VAR-3, fail-CLOSED sur `genre == prev_genre` dans la liste LIGHT) et
    le picker : la branche d'affichage specialisee `print_red_assignment`
    se declenche SI ET SEULEMENT SI tous les rouges sont detenus par cette
    cause. Enveloppe tolérante : si l'organe est indisponible (import,
    panne), on rend False -- les trois conseils generiques restent le
    fallback sur, jamais un crash de picker.

    #15184 (distinction demandee en review) : la valeur rendue distingue le
    STATUT EPISTEMIQUE du rouge, pas seulement sa presence --
      * `"measured"`  : blocking=True -- blocage PROUVE par l'organe sur
        sequence mergee (fenetre mesuree). Non produit par le picker
        actuel -- `check(body)` sans `merged_prev` resout toujours
        prev_source="declared" -- mais le contrat est pinné pour le jour
        ou un caller lui passera la sequence.
      * `"declared"`  : unmeasured=True -- conseil fonde sur la
        DECLARATION du body (predicat LIGHT matche, prev non mesure).
        C'est le seul cas que le picker voit ; le CI ne ban pas cette
        donnee (#15184), le picker CONSEILLE seulement.
      * `False`       : pas d'adjacence evaluable.
    Les deux premieres valeurs sont truthy : `all(r.get("is_adjacency"))`
    et l'override `pr["is_adjacency"] = True/False` des callers restent
    valides sans changement.
    """
    try:
        sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "ci"))
        import variation_adjacency_guard as vag  # noqa: PLC0415 - import tardif volontaire
    except Exception:  # noqa: BLE001 - le picker ne doit jamais casser sur l'organe
        return False
    try:
        verdict = vag.check(body)
    except Exception:  # noqa: BLE001 - idem : organe optionnel, picker robuste
        return False
    if verdict.get("blocking"):
        return "measured"
    if verdict.get("unmeasured"):
        return "declared"
    # `adjacent` (DEEP/MED, advisory) reste hors branche specialised : le
    # contrat fondateur #13967 couvre l'adjacence LIGHT, pas l'advisory
    # DEEP/MED.
    return False


def _newest_start_hours(stamps) -> float | None:
    """Age, en heures, du demarrage le PLUS RECENT parmi `stamps` (ISO-8601).

    None si aucun horodatage n'est lisible -- l'appelant retombe alors sur
    l'age de la PR. On prend le plus RECENT et non le plus ancien : la
    question posee est "la file a-t-elle bouge recemment ?", a laquelle un
    seul check parti il y a 5 min repond oui, meme si dix autres attendent
    depuis la veille.
    """
    best = None
    for s in stamps:
        if not s:
            continue
        try:
            when = dt.datetime.fromisoformat(str(s).replace("Z", "+00:00"))
        except ValueError:
            continue
        hours = (dt.datetime.now(dt.timezone.utc) - when).total_seconds() / 3600.0
        if best is None or hours < best:
            best = hours
    return best


def file_saturation_cause(state: dict, age_hours: float, threshold_hours: float) -> str | None:
    """#12830 : detecte le 3e etat -- PR non-mergeable non par rouge substance,
    non par attente-coordinateur (BLOCKED+MERGEABLE+zero-fail, cf #12108),
    mais par **saturation file** : tous les checks requis PENDING depuis
    longtemps sans qu'aucun n'ait demarre. Cause = "faux-rouge" : la lane ne
    peut pas la reparer (c'est l'infra CI), geste = commenter la PR (cause)
    + --ignore-red ou re-run via api, pas un push muet qui ne leve rien.

    Critere (tous requis) :
      1. mergeable=MERGEABLE (pas de conflit git)
      2. statusCheckRollup.state EXPLICITEMENT "PENDING" (pas None : les
         fixtures de test sans rollup.state ne sont pas des saturations
         file, juste des PRs sans rollup tracke)
      3. >=1 check requis existe (sans ca, c'est juste un PR sans CI)
      4. Aucun check requis en FAIL (sinon c'est un rouge substance classique)
      5. le check requis PENDING le PLUS RECEMMENT DEMARRE l'a ete il y a
         >= saturation_hours (defaut 24 h, configurable --saturation-hours)

    Le critere 5 date les **checks**, pas la PR (#13420). Une PR ouverte
    depuis 121 h dont la CI vient de re-declencher il y a 25 min n'est pas
    saturee : sa file avance. Datee sur l'age de la PR -- ce que faisait ce
    detecteur -- elle etait annoncee "PENDING depuis >24h, cause infra", et
    le geste prescrit (`--ignore-red` ou re-run) etait exactement le mauvais :
    re-run RE-EMPILE dans la file que le message dit saturee, et --ignore-red
    pousse la lane devant un garde qui allait repondre. Mesure du 2026-08-29 :
    #12757 (ouverte 121 h) et #12850 (109 h) etaient annoncees saturees alors
    que leurs checks avaient demarre a 11:39:44Z, soit 25 min plus tot.

    Quand aucun horodatage n'est lisible, on retombe sur l'age de la PR
    (comportement historique) : un champ absent ne doit pas eteindre le
    detecteur, seulement le priver de sa precision.

    Retourne la cause formulee, ou None.
    """
    if age_hours < threshold_hours:
        return None
    if state.get("mergeable") != "MERGEABLE":
        return None  # conflit git = rouge classique, pas file-saturation
    commits = state.get("commits", {}).get("nodes") or []
    rollup = (commits[0]["commit"].get("statusCheckRollup") if commits else None) or {}
    rollup_state = (rollup.get("state") or "").upper()
    # Distinction explicite : "champ absent" (None, fixtures legacy) ne doit
    # PAS etre lu comme PENDING, sinon les tests historiques et les fixtures
    # in-memory cassent. PENDING reel = la chaine "PENDING" du rollup GitHub.
    if rollup_state != "PENDING":
        return None
    required_checks = []
    stamps = []
    for ctx in drop_superseded((rollup.get("contexts", {}) or {}).get("nodes") or []):
        if ctx.get("isRequired"):
            verdict = (ctx.get("conclusion") or ctx.get("state") or "").upper()
            if verdict in CHECK_FAILED:
                # Rouge substance detecte, blocking_causes le prendra ; on ne
                # double pas la cause.
                return None
            required_checks.append(ctx.get("name") or ctx.get("context") or "?")
            if verdict in CHECK_IN_FLIGHT:
                # Check encore en vol : c'est SON demarrage qui date la file.
                stamps.append(ctx.get("startedAt") or ctx.get("createdAt"))
    if not required_checks:
        # Aucun check requis : pas un "faux-rouge CI sature", juste pas de CI.
        return None
    newest = _newest_start_hours(stamps)
    if newest is not None and newest < threshold_hours:
        # La file AVANCE : un check requis a demarre recemment. Le bon geste
        # est d'attendre, pas de re-run (qui re-empile) ni d'--ignore-red.
        return None
    n = len(required_checks)
    return (f"file-saturation : {n} check(s) requis en PENDING depuis "
            f">{threshold_hours:.0f}h (cause infra, pas substance ; "
            f"geste = commenter la PR + --ignore-red ou re-run)")


def unaddressed_review_points(numbers: list[int]) -> dict[int, int]:
    """Points de review non leves, par PR. Delegue a l'organe du merge-gate B.0.

    Mandat user 2026-08-24 : une lane ne produit plus tant qu'il lui reste des
    points a traiter sur ses vieilles PRs, et ces points lui sont proposes EN
    PREMIER a chaque cycle.

    Pourquoi deleguer plutot que redetecter : les trois surfaces qui portent la
    substance des reviews sur ce depot (nits du user en issue comments, reserves
    d'Hermes en prefixe de body sous `state: COMMENTED`, threads inline dans
    `reviewThreads`) sont invisibles a `reviews[].state`. Un jeu de motifs
    ecrit ici sous-compterait en silence -- et un detecteur qui sous-compte rend
    un chiffre plus petit et plus propre, sans jamais lever d'erreur. Le meme
    organe sert donc le pre-merge et le pre-tirage : s'ils divergeaient, une
    lane pourrait etre autorisee a tirer sur une PR que le merge-gate refuse.

    Panne d'import ou de reseau : dictionnaire vide plutot qu'une exception. Le
    garde ne doit jamais empecher un tirage pour une raison technique -- mais
    l'appelant DIT que la surface n'a pas ete regardee (cf `nits_unavailable`).
    Une erreur de CONTRAT avec l'organe (TypeError/AttributeError), en revanche,
    n'est pas une PR illisible : elle est relancee pour rester visible (#15139).

    Valeur rendue : le NOMBRE de points non leves, `0` pour une PR evaluee et
    declaree claire, et AUCUNE entree pour une PR non evaluee (panne par-PR,
    exception avalee). Le `0` porte l'information « evaluee, claire » ; une
    entree manquante reste traitee comme non evaluee (#18829).
    """
    if not numbers:
        return {}
    out: dict[int, int] = {}
    for n, info in _nits_blocking_entries_many(numbers).items():
        if info is None:
            continue
        if info["blocking"]:
            out[n] = len(info["blocking"])
        elif not info["blocked"]:
            # #18829 : l'organe a EVALUE cette PR et la declare claire. Le 0 est
            # une INFORMATION, pas une absence -- sans cette entree, l'appelant
            # ne distingue pas « evaluee, claire » de « jamais evaluee » et doit
            # conserver la cause par defaut (fail-closed). C'est ce 0 qui
            # autorise `blocking_causes` a ignorer un `CHANGES_REQUESTED` natif
            # deja leve.
            out[n] = 0
    return out


def _nits_blocking_entries(n: int) -> dict | None:
    """Une PR vue par l'organe nits : {blocking, blocked}, ou None si illisible.

    Partage entre `unaddressed_review_points` (le compte) et
    `unaddressed_review_points_detail` (compte + auteurs + verdict) : une
    seule delegation a `analyse_pr` par PR, pas de second round-trip.

    Derive de CONTRAT avec l'organe (TypeError/AttributeError) relancee
    (#15139) ; toute autre panne rend None -- une PR illisible ne bloque pas
    les autres. Sous `main`, seul un resultat effectivement evalue est cache,
    avec le meme fingerprint `updatedAt` que l'etat de la PR : une panne ou un
    budget epuise n'est jamais transforme en zero persistant.
    """
    fingerprint = _open_pr_fingerprint(n) if _pass_snapshot_enabled() else None
    cached = _repair_cached_result("nits", n, fingerprint)
    if fingerprint is not None and cached is not None:
        return cached
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    import check_unaddressed_nits as nits  # noqa: PLC0415 - import tardif volontaire

    try:
        # #15139 : delegation via le point d'entree `analyse_pr` de
        # l'organe, pas un assemblage local de kwargs -- l'assemblage
        # local avait derive (kwarg `issue_created` disparu de la
        # signature) et le TypeError avale rendait un dict vide
        # silencieux : la cause 4 ne se declenchait plus, pour aucune
        # lane, pendant que le merge-gate (qui appelle juste) refusait
        # les memes PRs.
        with _B0TransportCache(nits, n, fingerprint) as transport:
            result = nits.analyse_pr(n)
    except (TypeError, AttributeError):
        # Derive de contrat avec l'organe : bug d'appel, pas « PR
        # illisible ». Propager jusqu'au try de `red_backlog` qui rend
        # `nits_unavailable` -- visible, jamais un dict vide muet.
        raise
    except Exception:  # noqa: BLE001 - une PR illisible ne bloque pas les autres
        return None
    # #21882/#21964 : l'organe a son budget de passe epuise -- ce n'est PAS
    # « evaluee, claire ». Projeter {blocking, blocked} seulement perdait le
    # marqueur, et `elif not info["blocked"]` en dessous fabriquait un 0
    # autoritaire qui figeait le tirage de toute la flotte : propager
    # `budget_exhausted` et rendre None (fail-closed, comme la panne d'organe
    # ci-dessus), jamais un 0.
    if result.get("budget_exhausted"):
        return None
    projected = {"blocking": result.get("blocking") or [],
                 "blocked": bool(result.get("blocked")),
                 "budget_exhausted": bool(result.get("budget_exhausted"))}
    if fingerprint is not None:
        _repair_store_result("nits", n, fingerprint, projected)
        # Le transport n'est persiste que si `analyse_pr` a abouti sans
        # `budget_exhausted` : une passe tronquee ne fige pas ses payloads.
        transport.store()
    return projected


def _nits_blocking_entries_many(numbers: list[int]) -> dict[int, dict | None]:
    """Fan-out borne de `_nits_blocking_entries` sur une liste de PRs (#21882).

    Les PRs sont independantes entre elles et le cout par PR est domine par
    ~7 appels `gh` SERIES (demarrage de process) : la passe est LINEAIRE en
    nombre de PRs de la lane (62 s pour 6, 211 s pour 41) et fait exploser
    le mur de temps du tapis (#21436). Un pool de threads borne par
    `NITS_PASS_WORKERS` ramene le mur sous controle sans toucher a l'organe
    B.0 lui-meme (merge-critique) ni a son budget de passe.

    Semantique identique au chemin serie :
    - ordre : `pool.map` rend les resultats dans l'ordre d'entree, la dict
      de sortie preserve cet ordre comme la boucle for d'origine ;
    - exceptions : une TypeError/AttributeError de contrat (#15139) se
      propage depuis l'iteration, exactement comme la boucle serie qui
      s'arretait a la PR fautive ; seul ecart, les PRs deja en vol peuvent
      finir d'ecrire leur cache -- des evaluations legitimes, pas une panne
      persistee ;
    - repli serie : `NITS_PASS_WORKERS=1` ou une seule PR retire le pool.

    Surete des partages sous GIL : `_repair_cached_result`/
    `_repair_store_result` sont des lectures/ecritures dict par cle (les
    threads ne partagent jamais le meme numero), et le patch `gh_json` de
    l'organe est servi par le dispatch TLS compte en references
    (`_B0TransportCache`) -- chaque thread route par SON cache.
    """
    if len(numbers) <= 1 or NITS_PASS_WORKERS <= 1:
        return {n: _nits_blocking_entries(n) for n in numbers}
    out: dict[int, dict | None] = {}
    with concurrent.futures.ThreadPoolExecutor(
            max_workers=min(NITS_PASS_WORKERS, len(numbers))) as pool:
        for n, info in zip(numbers, pool.map(_nits_blocking_entries, numbers)):
            out[n] = info
    return out


def unaddressed_review_points_detail(numbers: list[int]) -> dict[int, dict]:
    """Variante enrichie de `unaddressed_review_points` pour la file de reparation (#16926).

    Memes presentes et memes zeros que la fonction simple (absente = non
    evaluee, count 0 = evaluee claire, #18829 ; TypeError/AttributeError
    propagees, #15139) -- mais chaque entree porte en plus :

    - ``authors`` : auteurs des points non leves, deduits des entrees
      blocking que l'organe nits a DEJA en main (pas de second appel) ;
    - ``verdict`` / ``verdict_surface`` : dernier verdict latest-wins par
      l'organe ``scripts/ci/pool_review_verdicts.py`` -- le prefixe de
      corps, PAS ``reviewDecision``, structurellement null sur ce depot
      (#15511, #16926).

    La voix de verdict n'est recherchee QUE pour les PRs a points non leves
    (une poignee, une requete GraphQL chacune) : cout borne. Panne de
    l'organe de verdicts : champs verdict omis, le compte et les auteurs
    restent rendus -- la file ne se bloque jamais sur une surface annexe.
    """
    out: dict[int, dict] = {}
    numbers_with_points: list[int] = []
    voice_numbers: list[int] = []
    for n, info in _nits_blocking_entries_many(numbers).items():
        if info is None:
            continue
        if info["blocking"]:
            authors = sorted({str(e.get("author") or "?")
                              for e in info["blocking"] if isinstance(e, dict)})
            out[n] = {"count": len(info["blocking"]), "authors": authors,
                      "verdict": None, "verdict_surface": None,
                      # #25522 : la date de la DERNIERE reserve. C'est elle
                      # qui rend la classe `coordinateur` decidable -- une
                      # declaration `[ASK]` ne repond que si elle est
                      # posterieure a la reserve.
                      "last_reserve_at": _last_blocking_at(info["blocking"])}
            numbers_with_points.append(n)
            if "verdict" not in info:
                # Une evaluation B.0 deja persistee a moins de 15 min, mais
                # dont la surface annexe n'a jamais ete lue. Ne relire QUE
                # celle-ci : les verdicts deja connus restent a zero appel.
                voice_numbers.append(n)
            else:
                out[n]["verdict"] = info["verdict"]
                out[n]["verdict_surface"] = info.get("verdict_surface")
        elif not info["blocked"]:
            out[n] = {"count": 0, "authors": [],
                      "verdict": None, "verdict_surface": None,
                      "last_reserve_at": None}
    if voice_numbers:
        try:
            sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "ci"))
            import pool_review_verdicts as verdicts
            voices = verdicts.fetch_prs(REPO, voice_numbers)
        except Exception:  # noqa: BLE001 - surface annexe, jamais bloquante
            voices = {}
        for n, entry in voices.items():
            if n in out and out[n]["count"]:
                out[n]["verdict"] = entry.get("verdict")
                out[n]["verdict_surface"] = entry.get("verdict_surface")
        if _pass_snapshot_enabled():
            # Surface annexe du meme verdict B.0 : elle ne change ni le compte
            # ni les auteurs. Une panne de `voices` n'est pas persistee : la
            # tentative suivante doit pouvoir relire cette surface, comme avant.
            for n in voice_numbers:
                if n not in voices:
                    continue
                fingerprint = _open_pr_fingerprint(n)
                cached = _repair_cached_result("nits", n, fingerprint)
                if fingerprint is None or cached is None:
                    continue
                cached["verdict"] = voices[n].get("verdict")
                cached["verdict_surface"] = voices[n].get("verdict_surface")
                _repair_store_result("nits", n, fingerprint, cached)
    return out


# #14706 — vehicules d'automatisation EXCLUS de la file d'orphelines.
# Le cron catalogue ouvre une PR PERMANENTE sans tag `Grain:` par conception
# (appartient a l'automatisation, cf catalog-pr-hygiene.md / #14577). Elle n'a
# aucune disposition valide : lui coller une lane la rendrait comptable dans le
# cap de variation d'une lane qui ne l'a pas produite ; la reparer est ecrase
# par le cron quotidien ; la fermer casse le cycle open/close du bot. Predicat
# ETROIT : auteur bot ET branche `chore/*-pending`. Un bot hors ce motif, ou une
# lane humaine sur une telle branche, restent visibles (controles negatifs).
AUTOMATION_AUTHORS = {"app/github-actions", "github-actions[bot]", "github-actions"}
AUTOMATION_BRANCH_RE = re.compile(r"^chore/[\w-]+-pending$")


def is_automation_vehicle(pr: dict) -> bool:
    """Vrai si la PR est un vehicule d'automatisation (auteur bot ET branche chore/*-pending)."""
    author = ((pr.get("author") or {}).get("login")) or ""
    branch = pr.get("headRefName") or ""
    return author in AUTOMATION_AUTHORS and bool(AUTOMATION_BRANCH_RE.match(branch))


# #17713 — PRs HORS FLOTTE exclues de la file d'orphelines. Une PR pilotee
# depuis l'exterieur du cluster (tete `claude/*`) porte la mention
# « Hors flotte » dans son body des lors qu'elle ne suit pas le protocole de
# flotte : c'est la MEME exemption que le gate `tag_required` (#17715,
# `variation_tag_required.py`), appliquee ici a l'entree du routage -- sans
# elle le sweep quotidien renverrait une lane sur une PR qui n'appartient a
# aucune. Predicat ETROIT : les DEUX conditions (tete `claude/*` ET marqueur
# present) ; une PR de flotte, ou une `claude/*` sans marqueur, restent
# visibles (controles negatifs). Les deux sites doivent rester alignes : le
# jour ou l'exemption bouge, elle bouge aux deux entrances.
def is_out_of_fleet_pr(pr: dict) -> bool:
    """Vrai si la PR est hors flotte (tete `claude/*` ET marqueur « Hors flotte »)."""
    head_ref = pr.get("headRefName") or ""
    return head_ref.startswith("claude/") and "Hors flotte" in (pr.get("body") or "")


# #22362 — PRs CROSS-REPOSITORY (fork) exclues de la file d'orphelines. Une
# contribution publique — TP etudiant, ~95 forks, cf student-pr-reviews.md — a
# pour forme NORMALE un body sans le moindre marqueur de lane : le gate de tag
# le dit par construction (variation_tag_required.py, regle 4 de sa docstring :
# « Forks are excluded ... the workflow does this before invoking us; we never
# see a fork body »), et le workflow applique cette exemption en amont sur
# `head.repo.fork` (variation-tag-guard.yml). L'absence de tag y est donc la
# forme attendue, pas un defaut a reparer : la presenter comme telle, c'est
# inventer une imputabilite et envoyer une lane sur une PR qui n'appartient a
# aucune. Mesure fondatrice : #22362 (auteur `snakechoc`, tete
# `snakechoc/CoursIA` -> base `jsboige/CoursIA`), seule PR listee sous ce
# paragraphe le 2026-10-26.
# Le predicat est le champ GitHub `isCrossRepository` — deja lu tel quel par
# `scripts/ci/update_stale_pr_branches.py:608` et
# `scripts/ci/sweep_stale_pr_branches.py:142` — et non un second critere
# invente ici. Il se lit sur le noeud `pullRequest` (`_PR_STATE_FRAGMENT`),
# deja paye par `unattributed_blocked_prs`.
def is_cross_repository_pr(state: dict | None) -> bool:
    """Vrai si la PR vient d'un depot d'origine different (fork, PR etudiante).

    Champ absent (forme partielle, mock ancien) -> `False` : le garde garde sa
    capacite sur une donnee manquante. L'inverse — traiter l'inconnu comme un
    fork — retirerait de la file de vraies PRs du depot a reparer, c'est-a-dire
    le sens dangereux.
    """
    return bool((state or {}).get("isCrossRepository"))


# #23732 — PRs de TP ETUDIANTE relayer par l'enseignant, exclues de la file
# d'orphelines. Ce sont les MEMES contributions que le cas fork ci-dessus,
# prises par l'autre bout du meme probleme : le groupe n'a pas reussi a ouvrir
# de PR depuis son fork, l'enseignant a donc pousse le carnet LUI-MEME dans
# `jsboige/CoursIA`. `isCrossRepository` vaut alors `False`, et la PR retombe
# dans la file d'orphelines -- mesuree le 2026-10-31 avec #22969 et #22991,
# deux rendus relayes dont le corps dit « Comme pour toute PR de TP, le tag
# Grain et les checklists internes ne s'appliquent pas » (student-pr-reviews.md).
# Les lister comme « tag manquant a reparer » inventerait une imputabilite et
# attribuerait un travail etudiant a une lane de la flotte.
# Le predicat est la DECLARATION en tete de corps, pas une heuristique sur le
# contenu : la PREMIERE LIGNE NON VIDE contient `PR de TP`. Restreindre a la
# premiere ligne est ce qui ferme le sens dangereux -- une PR de lane qui
# mentionne un TP plus bas dans son corps (etude pedagogique, revue, lien vers
# un rendu) reste dans la file. Un refus de matcher coute une PR mal routee ;
# un faux positif retirerait une vraie PR de flotte de la file de reparation.
STUDENT_TP_DECLARATION_RE = re.compile(r"^PR\s+de\s+TP\b", re.IGNORECASE)
# Bruit de tete : decoration markdown AVANT la declaration. Un seul caractere
# ne suffit pas -- une liste ordonnee (`1.`), une case a cocher (`- [ ]`) et un
# `+` de puce sont trois jetons distincts qui se composent (`1. [ ] PR de TP`).
# La revue Hermes du 2026-10-31 nommait exactement cette classe : « la
# couverture des marqueurs de liste dans le bruit de tete -- une classe de faux
# negatifs latente ». Le strip est donc une BOUCLE de jetons, pas un `lstrip`
# de caracteres : `lstrip` ne sait pas enjamber `1.` ni `[ ]`, et rendait la
# declaration invisible des qu'elle etait mise en liste. Le `backtick` ferme la
# derniere forme nommee par la revue (code span : `` `PR de TP` etudiante ``).
STUDENT_TP_LEAD_TOKEN_RE = re.compile(r"^(?:>+|[-*+_]|\(?\d+[.)]|\[[ xX]\]|`+)\s*")


def _strip_lead_decoration(line: str) -> str:
    """Retire les jetons de tete markdown, repetes (`> - [ ] PR de TP`)."""
    for _ in range(16):  # borne : une ligne de bruit n'est pas une boucle
        stripped = STUDENT_TP_LEAD_TOKEN_RE.sub("", line, count=1)
        if stripped == line:
            break
        line = stripped.lstrip()
    return line


def is_student_tp_pr(pr: dict) -> bool:
    """Vrai si la PR se declare en tete de corps comme un rendu de TP etudiant."""
    body = pr.get("body") or ""
    for raw in body.splitlines():
        line = _strip_lead_decoration(raw.strip())
        if not line:
            continue
        return bool(STUDENT_TP_DECLARATION_RE.match(line))
    return False


def unattributed_blocked_prs(prs: list[dict] | None = None) -> list[dict]:
    """PRs ouvertes bloquees sans tag `Grain:` lisible, AVEC leur route.

    Extraction du calcul historique de `red_backlog` (les untagged ne peuvent
    jamais appartenir a une lane, donc l'ensemble est lane-independant) pour
    que le mode `--orphans-report` et le garde partagent la meme detection --
    deux implementations de la meme question finiraient par diverger, et la
    divergence d'un detecteur se voit toujours du cote du sous-comptage.

    Enrichit l'entree historique (numero, titre, age) de `author` et `branch` :
    un constat sans destinataire n'est pas un routage (#13086). Les untagged
    SANS causes bloquantes ne comptent pas : seule la file qui pourrit est
    routee, pas les PRs en cours de CI.

    Les vehicules d'automatisation (auteur bot sur branche `chore/*-pending`,
    #14706) sont exclus : aucune lane n'a a etre renvoyee dessus et aucune
    disposition ne leur est valide. Le predicat est PARTAGE avec `red_backlog`
    (un `unattributed_blocked_prs` → le garde « reparer son rouge ») — ce qui est
    ici souhaite, aucune lane ne devant etre renvoyee sur le vehicule du bot.

    Les PRs HORS FLOTTE (tete `claude/*` ET marqueur « Hors flotte », #17713)
    sont exclues de meme : aucune lane n'est destinataire d'une PR pilotee
    depuis l'exterieur du cluster, et le gate `tag_required` les exempte deja
    (#17715) — router l'une d'elles rejouerait la contradiction que #17713
    ferme.

    Les PRs CROSS-REPOSITORY (fork, contribution publique ou TP etudiant,
    #22362) sont exclues pour la meme raison, portee par le MEME organe : le
    gate `variation_tag_required.py` ne lit jamais un body de fork (regle 4 de
    sa docstring), donc l'absence de tag y est la forme normale. Les lister
    comme « tag manquant a reparer » inventerait une imputabilite ; ce constat
    n'appartient a aucune lane.

    Les PRs de TP ETUDIANTE relayees par l'enseignant (#23732) sont exclues
    pour la MEME raison, et c'est le meme cas que le fork vu par l'autre bout :
    le groupe n'a pas pu ouvrir de PR depuis son fork, l'enseignant a pousse le
    carnet dans le depot, et `isCrossRepository` ne les distingue donc plus.
    Leur corps se declare en tete (`PR de TP`), et `student-pr-reviews.md`
    dispense ces rendus du tag `Grain:` comme des checklists internes.
    """
    if prs is None:
        prs = fetch_open_prs()
    untagged = [pr for pr in prs
                if not pr.get("isDraft")
                and parse_grain_tag(pr.get("body") or "") is None
                and not is_automation_vehicle(pr)
                and not is_out_of_fleet_pr(pr)
                and not is_student_tp_pr(pr)]
    untagged_states = fetch_pr_states([pr["number"] for pr in untagged]) if untagged else {}
    out = []
    for pr in untagged:
        state = untagged_states.get(pr["number"])
        if state is None or not blocking_causes(state):
            continue
        if is_cross_repository_pr(state):
            continue
        out.append({"number": pr["number"], "title": pr["title"],
                    "author": ((pr.get("author") or {}).get("login")) or "inconnu",
                    "branch": pr.get("headRefName") or "?",
                    "age_hours": round(_hours_since(pr["createdAt"]))})
    out.sort(key=lambda r: -r["age_hours"])
    return out


def lane_open_prs(lane: str, prs: list[dict]) -> list[dict]:
    """PRs ouvertes attribuees a la lane par SON tag, brouillons compris (Q41).

    L'unite d'attribution est le TAG `Grain: ... lane <machine:workspace>`
    (jamais `--author`, cf L721 / #9485) : meme predicat que le partage
    mine/others de `red_backlog` -- les deux gardes ne doivent jamais
    diverger sur ce qui appartient a une lane.

    Les BROUILLONS comptent, contrairement au garde rouge : un brouillon
    n'a pas de checks a reparer (le rouge l'ignore a bon droit), mais le
    plafond de WIP mesure l'ENCOURS, et convertir en draft ne doit pas
    echapper au plafond. Les PRs sans tag lisible, ou taguees sur une autre
    lane, ne comptent pas.

    Rend oldest first (age decroissant) : c'est la file a drainer, la plus
    ancienne d'abord. Les causes bloquantes ne sont PAS calculees ici --
    `red_backlog` les reporte depuis son analyse `red` quand elles existent,
    sans payer un second etat GraphQL par PR.
    """
    out = []
    for pr in prs:
        tag = parse_grain_tag(pr.get("body") or "")
        if (tag or {}).get("lane") != lane:
            continue
        out.append({"number": pr["number"], "title": pr["title"],
                    "age_hours": round(_hours_since(pr["createdAt"])),
                    "is_draft": bool(pr.get("isDraft"))})
    out.sort(key=lambda r: -r["age_hours"])
    return out


# --- #25522 : classer les PRs rouges par QUI PEUT AGIR ------------------------
#
# Le garde rouge renvoyait la lane sur des PRs qu'elle ne peut pas
# debloquer. Sous le nom « file de reparation », trois familles se
# melangeaient : des levees de reserve que seul `myia-ai-01` peut faire
# (B.0 : sous le login partage, seul le coordinateur leve par une phrase),
# des gels du coordinateur, et des etats d'infra (jambe CANCELLED, file
# saturee). La lane rejouait ces PRs a chaque cycle, rien ne bougeait, et le
# plancher G-VAR-1 n'etait pas tenu (9 cycles d'affilee, mesures sur
# po-2023 le 09/11 ; po-2028 a tire 6 fois sans rien retenir).
#
# Quatre classes, une seule arme la file :
#
#   * `lane`         -- la lane peut reparer : vrai rouge (FAILURE / ERROR /
#                        ACTION_REQUIRED), conflit, reserve sans reponse ;
#   * `coordinateur` -- le seul blocage restant est une levee, une re-review ou
#                        un merge de `myia-ai-01` ; la lane l'a DECLARE par une
#                        ligne `[ASK]` posee APRES la derniere reserve. Sans
#                        cette ligne, la PR reste `lane` (fail-closed) ;
#   * `gel`          -- la PR porte un `[FROZEN]` d'une lane habilitee ;
#   * `infra`        -- jambe CANCELLED dont une tentative plus recente est en
#                        file, constituant COUPE, rouge vert sur `main`, file
#                        saturee : le geste est un rejeu, pas une correction de
#                        diff.
#
# Seule la classe `lane` arme `nits`, `aged`, `count` et la file de
# reparation. Les trois autres sont RENDUES (texte + JSON) dans une liste
# « en attente d'autrui » : elles sont dites, elles ne bloquent pas.

# #26364 (T7) : le VOCABULAIRE des classes vit dans le module de DECISION
# (`scripts/ci/picker_red_backlog.py`) -- une seule definition, jamais deux.
# L'organe le re-expose sous ses noms historiques : le classement de la lane,
# les tests epingles et les selecteurs de rendu continuent de lire ces noms.
RED_CLASS_LANE = picker_red_backlog.RED_CLASS_LANE
RED_CLASS_COORDINATEUR = picker_red_backlog.RED_CLASS_COORDINATEUR
RED_CLASS_GEL = picker_red_backlog.RED_CLASS_GEL
RED_CLASS_INFRA = picker_red_backlog.RED_CLASS_INFRA

#: Les trois classes qui n'attendent PAS la lane : elles sont rendues, pas
#: opposees. L'ordre est celui de l'affichage.
RED_CLASSES_OTHERS = picker_red_backlog.RED_CLASSES_OTHERS

#: Autorites habilitees a poser un gel de PR. La forme canonique du marqueur
#: est `[FROZEN] <motif court> -- <autorite>` (#24516) : l'autorite y est
#: courte (`ai-01`) ou complete (`lane myia-ai-01:CoursIA`). Le login GitHub
#: etant partage, l'autorite ne se lit JAMAIS dans l'auteur du commentaire :
#: elle se lit dans le marqueur (cf `unfrozen_allowed`).
FROZEN_AUTHORITY_SHORT = frozenset({"ai-01", "po-2025"})

#: Une declaration `[ASK]` de la lane. La ligne qui porte le marqueur doit
#: declarer la lane (`lane <machine:workspace>`) : sous le login partage,
#: l'auteur du commentaire ne prouve rien, et la declaration d'une autre lane
#: ne doit pas lever une reserve qui nous concerne.
_ASK_HEADER_RE = re.compile(r"^\s*(?:#{1,6}\s*)?\[ASK\](?=\s|:|$)")

#: Lecteurs de fil de PR en parallele (une requete REST par PR).
RED_COMMENT_WORKERS = 6

#: Cause que la LANE peut lever seule, en agissant sur son diff.
#:
#: #25522 : le "vert sur main" est un VRAI rouge (FAILURE) sur un check de la
#: PR -- le geste est un rejeu de la jambe, que la lane peut faire seule
#: (cf `test_check_vert_sur_main_devient_infra_rejeu`, #17154 : la PR reste
#: dans la file, avec sa cause). La classe `infra` de #25522 ne couvre que
#: les deux etats explicitement nommes par le body de l'issue (jambe
#: CANCELLED deja rejouee, `file_saturation`).
_LANE_CAUSE_MARKERS = (
    "check requis en echec",     # FAILURE / ERROR / ACTION_REQUIRED
    "conflits avec main",       # conflit de merge
    "collision d'ordinal",
    "infra d'execution (vert sur main)",  # rouge reel, geste = rejeu
    "COUPE(S)",                 # agregat rouge par constituants coupes
)

#: Cause INFRA : le geste est un rejeu deja engage ou une attente de file,
#: jamais une correction de diff. Les deux etats nommes par #25522.
_INFRA_CAUSE_MARKERS = (
    "file_saturation",
    "file-saturation",
)

#: Cause de RESERVE : une levee, une re-review ou un merge -- le geste est
#: une phrase, pas un SHA (B.0).
_RESERVE_CAUSE_MARKERS = (
    "point(s) de review non leve(s)",
    "reserve(s) de :",
    "CHANGES_REQUESTED non leve",
    "verdict de corps non leve",
)


def _parse_ts(value) -> dt.datetime | None:
    """Un horodatage ISO-8601 -> datetime timezone-aware, ou None si illisible.

    Les deux formes qui coexistent dans la flotte sont acceptees : le
    `createdAt` de GitHub (`2026-11-07T12:00:00Z`) et l'`isoformat()` de
    l'organe B.0 (`2026-11-07T12:00:00+00:00`). Une date absente ou
    illisible rend None -- jamais une date par defaut : une comparaison de
    dates ne doit pas se faire sur une valeur inventee.
    """
    if not value or not isinstance(value, str):
        return None
    text = value.strip()
    if not text or text == "?":
        return None
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        parsed = dt.datetime.fromisoformat(text)
    except ValueError:
        return None
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=dt.timezone.utc)
    return parsed


def _first_nonempty_line(text: str) -> str:
    """La premiere ligne non vide d'un texte ("" si le texte est vide)."""
    for line in (text or "").splitlines():
        if line.strip():
            return line
    return ""


def _last_blocking_at(blocking: list) -> str | None:
    """L'horodatage de la DERNIERE reserve non levee, ou None.

    Les entrees de l'organe B.0 portent `at` (# `check_unaddressed_nits`) ;
    certaines n'ont pas de date lisible (`"?"`) : elles sont ignorees, et une
    PR dont aucune reserve n'est datee ne peut pas etre declaree « en attente
    » (fail-closed).
    """
    best = None
    for entry in blocking or []:
        if not isinstance(entry, dict):
            continue
        parsed = _parse_ts(entry.get("at"))
        if parsed is None:
            continue
        if best is None or parsed > best:
            best = parsed
    return best.isoformat() if best else None


def _frozen_authority(text: str) -> str | None:
    """L'autorite d'un marqueur `[FROZEN]`, ou None si elle n'est pas lisible.

    Deux formes acceptees : le tag de lane complet
    (`-- lane myia-ai-01:CoursIA`) et la forme courte du coordinateur
    (`-- ai-01`). Toute autre autorite -- une lane tierce, un tiers
    quelconque -- rend None : le gel n'est alors pas un gel du
    coordinateur, et la PR n'est pas classer `gel`.
    """
    lane = _declared_lane(text)
    if lane and lane in FROZEN_UNFROZEN_LANES:
        return lane
    match = re.search(r"--\s*([A-Za-z0-9_.-]+)", text or "")
    if match and match.group(1).lower() in FROZEN_AUTHORITY_SHORT:
        return match.group(1).lower()
    return None


def _frozen_lines(text: str) -> list[str]:
    """Les lignes d'un texte qui portent un en-tete `[FROZEN]`."""
    if not isinstance(text, str) or not text:
        return []
    return [line for line in _strip_code(text).splitlines()
            if _FROZEN_HEADER_RE.search(line)]


def _gel_authority(body: str | None, comments: list[dict] | None) -> str | None:
    """L'autorite du gel qui FAIT FOI, ou None (aucun gel).

    Meme lecture que `_issue_is_frozen`, avec UNE exigence de plus : le gel
    doit etre pose par une lane HABILITEE. Le login GitHub est partage,
    donc l'auteur du commentaire ne prouve rien : l'autorite se lit dans
    le marqueur.

    **Le fil se lit dans l'ordre** (regle B) : un `[FROZEN]` pose en
    commentaire est FERME par un `[UNFROZEN]` d'une lane habilitee pose
    plus tard -- le dernier etat gagne. Sans cette lecture, une PR
    degelee qui porte un vrai `FAILURE` quittait la file de sa lane
    pour toujours (fail-open a rebours du contrat fail-closed).

    Un gel pose dans le **body** reste soumis a la regle A : seul le
    retrait de la ligne le leve, pas un `[UNFROZEN]`.

    Fail-closed : un `[FROZEN]` d'une lane tierce ne cree pas de gel, et
    n'en leve pas un -- le veto du coordinateur ne se fait pas voler par
    un tiers.
    """
    # Regle A : le body d'abord. Un gel de body prime sur le fil, et le
    # fil ne le leve pas.
    for line in _frozen_lines(body or ""):
        authority = _frozen_authority(line)
        if authority:
            return authority

    # Regle B : le fil se lit dans l'ordre.
    state: str | None = None
    for comment in comments or []:
        if not isinstance(comment, dict):
            continue
        text = comment.get("body") or ""
        if not isinstance(text, str) or not text:
            continue
        # Le code **documente** un marqueur, il ne le pose pas.
        text = _strip_code(text)
        if _UNFROZEN_HEADER_RE.search(text):
            # Seul un degel d'une lane HABILITEE ferme un gel : un
            # `[UNFROZEN]` sans lane declaree, ou d'une lane tierce, ne
            # leve rien.
            if unfrozen_allowed(_declared_lane(text)):
                state = None
            continue
        for line in _frozen_lines(text):
            authority = _frozen_authority(line)
            if authority:
                state = authority
            # Un gel d'autorite tierce ne cree pas de gel et n'en leve
            # pas un : l'etat reste ce qu'il etait.
    return state


def _red_pr_comments(number: int) -> list[dict]:
    """Le fil de CONVERSATION d'une PR : ``[{created_at, body}]``.

    Lecture REST (`gh api`) -- le meme bucket que
    `_issue_comment_bodies_rest`, donc le meme cout, et l independence du
    bucket GraphQL que `gh pr view` consomme. Le corps est lu avec `@jq
    @json` : un corps multi-lignes ne peut pas casser le decoupage ligne a
    ligne, une ligne JSON par commentaire.

    Une lecture qui echoue rend une liste VIDE : la classification tombe
    alors sur `lane` (fail-closed), jamais sur `gel` ni `coordinateur`.
    """
    try:
        out = subprocess.run(
            ["gh", "api", "--paginate", "--jq",
             ".[] | [.created_at, .body] | @json",
             f"repos/{REPO}/issues/{number}/comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=_clamp_timeout(20),
        ).stdout
    except Exception:  # noqa: BLE001 - lecture best-effort, jamais bloquante
        return []
    comments: list[dict] = []
    for line in (out or "").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            created_at, body = json.loads(line)
        except Exception:  # noqa: BLE001 - ligne illisible = commentaire ignore
            continue
        comments.append({"created_at": created_at or "", "body": body or ""})
    return comments


def _red_pr_comments_many(numbers: list[int]) -> dict[int, list[dict]]:
    """Le fil de plusieurs PRs, lu en parallele (fan-out borne)."""
    numbers = list(numbers)
    if not numbers:
        return {}
    if len(numbers) <= 1 or RED_COMMENT_WORKERS <= 1:
        return {n: _red_pr_comments(n) for n in numbers}
    out: dict[int, list[dict]] = {}
    with concurrent.futures.ThreadPoolExecutor(
            max_workers=min(RED_COMMENT_WORKERS, len(numbers))) as pool:
        for number, comments in zip(numbers, pool.map(_red_pr_comments, numbers)):
            out[number] = comments
    return out


def _ask_declaration(lane: str, comments: list[dict],
                     last_reserve_at: str | None) -> str | None:
    """Une declaration `[ASK]` de la lane, posee APRES la derniere reserve.

    Renvoie l'horodatage de la declaration, ou None.

    Trois conditions, toutes exigees :
    - une ligne du commentaire porte le marqueur `[ASK]` ;
    - cette ligne declare la lane (`lane <machine:workspace>`) : le login
      GitHub est partage, donc l'auteur du commentaire ne prouve rien, et la
      declaration d'une autre lane ne doit pas lever une reserve qui nous
      concerne ;
    - la declaration est POSTERIEURE a la derniere reserve : une declaration
      posee avant une reserve ne repond pas a cette reserve.

    Une declaration dont la date de reserve est illisible n'est PAS acceptee :
    sans temoin de l'ordre, on ne peut pas affirmer que la declaration
    repond a la reserve (fail-closed).
    """
    reserve_at = _parse_ts(last_reserve_at)
    if reserve_at is None:
        return None
    for comment in comments or []:
        body = comment.get("body") or ""
        if not isinstance(body, str) or not body:
            continue
        for line in body.splitlines():
            if not _ASK_HEADER_RE.search(line):
                continue
            if _declared_lane(line) != lane:
                continue
            when = _parse_ts(comment.get("created_at"))
            if when is None or when <= reserve_at:
                continue
            return comment.get("created_at")
    return None


def _cancelled_with_newer_attempt(state: dict | None) -> set[str]:
    """Les checks CANCELLED dont une tentative plus recente est en vol.

    Le geste est alors un rejeu deja engage par l'infra : la lane qui
    rejouerait la jambe empilerait un run de plus. C'est la classe `infra`
    de #25522.

    Sans temoin d'une tentative plus recente, une jambe CANCELLED reste un
    travail de la lane (rejouer la jambe soi-meme apres l'echeance du
    plancher) : le classeur ne l'invente pas.
    """
    if not state:
        return set()
    commits = state.get("commits", {}).get("nodes") or []
    rollup = (commits[0]["commit"].get("statusCheckRollup")
              if commits else None) or {}
    contexts = drop_superseded((rollup.get("contexts", {}) or {}).get("nodes") or [])
    cut: list[tuple[str, dt.datetime | None]] = []
    for ctx in contexts:
        name = ctx.get("name") or ctx.get("context") or "?"
        verdict = (ctx.get("conclusion") or ctx.get("state") or "").upper()
        if verdict not in CHECK_CUT or not ctx.get("isRequired"):
            continue
        stamp = (ctx.get("completedAt") or ctx.get("startedAt")
                 or ctx.get("createdAt"))
        cut.append((name, _parse_ts(stamp)))
    if not cut:
        return set()
    inflight = []
    for ctx in contexts:
        verdict = (ctx.get("conclusion") or ctx.get("state") or "").upper()
        if verdict not in CHECK_IN_FLIGHT:
            continue
        parsed = _parse_ts(ctx.get("startedAt") or ctx.get("createdAt"))
        if parsed is not None:
            inflight.append(parsed)
    if not inflight:
        return set()
    newest = max(inflight)
    return {name for name, when in cut if when is None or newest > when}


def _red_cause_class(cause: str, cut_names: set[str]) -> str:
    """La classe d'une cause : `lane`, `infra`, `reserve` ou `neutre`.

    Les marqueurs sont lus dans l'ordre : une cause de verification de code
    prime sur une cause de file, et une reserve prime sur l'infra (une PR
    qui porte les deux doit etre repondue par la lane, pas rejouee).
    """
    for marker in _LANE_CAUSE_MARKERS:
        if marker in cause:
            return "lane"
    for marker in _RESERVE_CAUSE_MARKERS:
        if marker in cause:
            return "reserve"
    for marker in _INFRA_CAUSE_MARKERS:
        if marker in cause:
            return "infra"
    if cause.startswith("check requis non conclu"):
        # Une jambe CANCELLED dont une tentative plus recente est en file ou
        # en cours : le rejeu est deja engage, la lane ne doit pas empiler un
        # run de plus. Sans temoin, la jambe reste un travail de la lane.
        name = cause.split(":", 1)[-1].split("(")[0].strip()
        if name in cut_names:
            return "infra"
        return "lane"
    return "neutre"


def classify_red_pr(*, lane: str, body: str, causes: list[str], nits: dict,
                     comments: list[dict], state: dict | None = None) -> dict:
    """Classe une PR rouge par QUI PEUT AGIR (#25522).

    Rend ``{"class": ..., "reason": ...}``. Le defaut est `lane` : une
    classe non etablie ne doit jamais sortir la PR de la file de la lane
    (fail-closed).
    """
    # 1. GEL : un veto du coordinateur l'emporte sur tout -- la PR n'est pas
    #    un travail de la lane, elle attend une decision. Le fil se lit
    #    DANS L'ORDRE : un degel habilite ferme le gel qu'il suit.
    authority = _gel_authority(body, comments)
    if authority:
        return {"class": RED_CLASS_GEL, "reason": f"gel pose par {authority}"}

    cut_names = _cancelled_with_newer_attempt(state)
    kinds = [_red_cause_class(c, cut_names) for c in causes]
    lane_causes = [c for c, k in zip(causes, kinds) if k == "lane"]
    reserve_causes = [c for c, k in zip(causes, kinds) if k == "reserve"]
    infra_causes = [c for c, k in zip(causes, kinds) if k == "infra"]

    # 2. Un vrai rouge, un conflit : la lane repara, et c'est prioritaire.
    if lane_causes:
        return {"class": RED_CLASS_LANE, "reason": lane_causes[0][:180]}

    # 3. Une reserve, et rien d'autre : le geste est une levee. Elle
    #    appartient a `myia-ai-01` si la lane l'a DECLAREE par un `[ASK]`
    #    pose apres la derniere reserve ; sinon la lane doit repondre.
    if reserve_causes and not infra_causes:
        declared = _ask_declaration(lane, comments, nits.get("last_reserve_at"))
        if declared:
            return {"class": RED_CLASS_COORDINATEUR,
                    "reason": (f"reserve tierce declaree en attente de "
                               f"ai-01 (ASK du {declared})")}
        return {"class": RED_CLASS_LANE, "reason": reserve_causes[0][:180]}

    # 4. Infra seule : le geste est un rejeu, la lane n'a rien a corriger.
    if infra_causes and not reserve_causes:
        return {"class": RED_CLASS_INFRA, "reason": infra_causes[0][:180]}

    # 5. Melange (reserve + infra) ou cause inconnue : fail-closed, la PR
    #    reste dans la file de la lane.
    return {"class": RED_CLASS_LANE,
            "reason": (causes[0][:180] if causes else "cause non lisible")}


def classify_red_prs(lane: str, prs: list[dict], red_entries: list[dict],
                     nits_by_pr: dict[int, dict],
                     states: dict[int, dict] | None = None) -> dict[int, dict]:
    """Classe chaque PR rouge de la lane par QUI PEUT AGIR (#25522).

    Le fil de chaque PR (une requete REST) n'est lu que pour les PRs
    reellement rouges : c'est la que se trouvent le marqueur `[FROZEN]` et
    la declaration `[ASK]`.
    """
    states = states or {}
    by_number = {pr["number"]: pr for pr in prs}
    numbers = [entry["number"] for entry in red_entries]
    comments_by_pr = _red_pr_comments_many(numbers)
    classes: dict[int, dict] = {}
    for entry in red_entries:
        number = entry["number"]
        pr = by_number.get(number) or {}
        verdict = classify_red_pr(
            lane=lane,
            body=pr.get("body") or "",
            causes=entry.get("causes") or [],
            nits=nits_by_pr.get(number) or {},
            comments=comments_by_pr.get(number) or [],
            state=states.get(number),
        )
        verdict["number"] = number
        verdict["title"] = entry.get("title")
        verdict["age_hours"] = entry.get("age_hours")
        classes[number] = verdict
    return classes


def print_waiting_others(backlog: dict) -> None:
    """Les PRs rouges qui n'attendent PAS la lane (#25522).

    Elles sont DITES -- la lane les recopie dans son [DONE] -- mais elles ne
    retiennent pas le tapis : un gel du coordinateur, une levee en attente
    d'ai-01, ou une jambe d'infra a rejouer ne sont pas des travaux de la
    lane.
    """
    items = backlog.get("waiting_others") or []
    if not items:
        return
    print("EN ATTENTE D'AUTRUI -- rendues, elles ne retiennent pas le tapis :")
    for item in sorted(items, key=lambda i: (i.get("class") or "",
                                             -(i.get("age_hours") or 0))):
        print(f"  #{item['number']}  [{item.get('class')}]  ouverte depuis "
              f"{item.get('age_hours')} h  -- {str(item.get('title') or '')[:56]}")
        print(f"       {item.get('reason')}")
    print()


def _git_read(cwd: str, *args: str) -> str | None:
    """Une lecture `git` locale (lecture seule), ou None si elle echoue.

    Lecture seule par construction : aucune des commandes appelees ici
    n'ecrit dans le depot ni dans l'index.

    Point de couture explicite : les suites de tests qui interdisent tout
    `subprocess` neutralisent CE point (`monkeypatch.setattr(pig, "_git_read",
    ...)`) au lieu de subir l'appel reel. La sentinelle `forbid_shell_escape`
    leve une `BaseException`, que `except Exception` ne rattrape pas : sans
    ce point de couture, la lecture de perimetrie du picker ferait echouer
    une dizaine de tests qui n'ont rien a voir avec elle.
    """
    try:
        proc = subprocess.run(["git", "-C", cwd, *args],
                              capture_output=True, text=True,
                              encoding="utf-8", check=True,
                              timeout=_clamp_timeout(15))
    except Exception:  # noqa: BLE001 - lecture best-effort
        return None
    value = (proc.stdout or "").strip()
    return value or None


def picker_stale_state(script_path: "pathlib.Path | None" = None) -> dict:
    """Le picker local differe-t-il d'`origin/main` ? (#25522)

    LECTURE LOCALE, sans reseau : le blob du fichier local contre le blob du
    meme chemin a `origin/main`. C'est la mesure demandee par l'issue --
    « lecture locale, sans reseau en plus du `fetch` deja fait ».

    Mesure fondatrice (issue #25522, 09/11) : `main` local fige a 15:48Z,
    correctif du mur de boucle (#25456) sur `main` depuis 16:16Z, et des
    tirages de 19:12Z et 19:41Z rendus avec l'ancien contrat -- 0 retenu,
    70 witheld, sans que rien ne signale que le picker etait perime.

    Renvoie ``{"stale": bool, "local": sha, "origin_main": sha,
    "local_head": sha, "origin_main_head": sha, "reason": str}``. Les deux
    SHA sont ceux du FICHIER (blob) : ce sont eux qui different quand le
    contrat a change. Les SHA de commit sont rendus a cote, pour situer le
    checkout.
    """
    out = {"stale": False, "local": None, "origin_main": None,
           "local_head": None, "origin_main_head": None, "reason": ""}
    script = pathlib.Path(script_path) if script_path else pathlib.Path(__file__).resolve()
    script = script.resolve()

    def _git(*args: str) -> str | None:
        return _git_read(str(script.parent), *args)

    root = _git("rev-parse", "--show-toplevel")
    if not root:
        out["reason"] = "hors depot git"
        return out
    try:
        rel = script.relative_to(pathlib.Path(root)).as_posix()
    except ValueError:
        rel = "scripts/pick_idle_grain.py"
    out["local_head"] = _git("rev-parse", "HEAD")
    out["origin_main_head"] = _git("rev-parse", "origin/main")
    out["local"] = _git("hash-object", "--", str(script))
    out["origin_main"] = _git("rev-parse", f"origin/main:{rel}")
    if not out["origin_main"]:
        out["reason"] = "origin/main illisible (ref absente ?)"
        return out
    if not out["local"]:
        out["reason"] = "hash-object local illisible"
        return out
    out["stale"] = out["local"] != out["origin_main"]
    if out["stale"]:
        out["reason"] = ("le picker local differe d'origin/main -- le "
                         "tirage tourne avec un contrat perime")
    return out


def stale_picker_payload(state: dict) -> dict:
    """Le bloc JSON du perimetre du picker (#25522).

    `stale_picker` est un **booleen** -- « le picker local differe-t-il
    d'`origin/main` ? » -- et les deux SHA (blob local, blob a
    `origin/main`) viennent A COTE, dans `stale_picker_detail`. Les mettre
    dans la meme valeur rendrait le test d'acceptation（「vrai sur un
    checkout qui differe, faux sinon」）illisible : un dict n'est jamais
    « vrai » ou « faux ».
    """
    return {"stale_picker": bool((state or {}).get("stale")),
            "stale_picker_detail": state or {}}


def red_backlog(lane: str, threshold_hours: float,
                count_threshold: int = RED_COUNT_DEFAULT,
                saturation_hours: float | None = None,
                wip_cap: int = WIP_CAP_DEFAULT) -> dict:
    """PRs de la lane reellement bloquees, avec QUATRE declencheurs de refus.

    `aged` : au moins une rouge ouverte depuis plus de `threshold_hours` --
    la queue longue, celle qui pourrit. `count` : au moins `count_threshold`
    rouges simultanees quel que soit leur age -- le tas, que le seul critere
    d'age ne voyait pas (51/58 invisibles, mesure du 2026-08-23). `nits` : au
    moins un point de review non leve, quel que soit l'age et le nombre.
    `saturation` (#12830) : au moins une PR file-saturated (MERGEABLE mais
    rollup PENDING depuis >saturation_hours, sans rouge substance) -- le
    3e etat qu'on ratait (cf #12108 fondateur : BLOCKED+MERGEABLE+zero-fail
    volontairement ignore pour ne pas piéger la lane sur l'attente-coordinateur,
    mais cette exclusion avalait aussi les file-saturations infra-side).

    Le troisieme n'est pas un ajout de perimetre : il PRESERVE une semantique
    qui existait avant. Le filtre d'age s'appliquait en amont, donc une PR
    portant des points de review non leves n'entrait dans `red` que si elle
    etait deja vieille. Retirer ce filtre pour le declencheur `count` ferait
    tomber les PRs recentes a points non leves dans `red` sans qu'elles
    declenchent quoi que ce soit -- un affaiblissement silencieux du mandat
    user du 2026-08-24 (« les agents ne produisent plus tant qu'il leur reste
    des points a traiter »). Le declencheur `nits` rend cette regle explicite
    au lieu de la laisser dependre d'un filtre retire ailleurs.

    `file_saturation` (issue #12830) : au moins une PR file-saturee (cf
    `blocking_causes` pour le critere exact) ouverte depuis plus de
    `threshold_hours`. C'est le 3ᵉ etat distinct de `mergeStateStatus:
    BLOCKED` (le `BLOCKED + MERGEABLE + checks tous PENDING depuis > N h`)
    que le picker ratait jusqu'ici, et la lane po-2027 en etait la premiere
    victime : narrow persistant ×27 cycles dont la file CI etait la cause
    jamais diagnostiquee. Le declencheur precede `aged` parce qu'il est
    l'attribution directe du narrow : la lane doit SAVOIR qu'elle subit la
    file avant de tenter d'autres rouges.

    Rend aussi `unattributed_blocked` : les PRs bloquees dont le tag `Grain:`
    est illisible. Elles ne peuvent bloquer AUCUNE lane -- c'est la bonne
    arithmetique (deviner une lane serait pire) -- mais les taire donnerait a
    croire que le garde couvre tout l'ouvert. Il ne le couvre pas : leur tag
    manquant est lui-meme le defaut a corriger.

    Rend enfin le volet WIP (Q41) : `wip_prs` (TOUTES les PRs ouvertes de la
    lane par tag, brouillons compris, oldest first, causes du garde rouge
    reportees quand elles existent), `wip_count`, `wip_cap` et
    `wip_triggered` (compte >= plafond ; plafond 0 = desactive). Le compte
    reutilise le MEME payload `fetch_open_prs` que le garde rouge -- pas de
    seconde requete, pas de second avis sur ce qu'est une PR de la lane.

    #26364 (T7) : la DECISION (les causes, le classement par QUI PEUT AGIR,
    les declencheurs, le rendu) est dans `scripts/ci/picker_red_backlog.py`,
    un module PUR -- ni reseau, ni horloge, ni disque, ni journal. Ici, on
    garde les EFFETS : les appels GitHub, la lecture du fil des PRs, l'heure.
    Le contrat de rendu est inchange : memes cles, meme ordre, memes valeurs.
    """
    try:
        prs = fetch_open_prs()
    except Exception as exc:  # noqa: BLE001 - le garde ne doit jamais bloquer sur une panne reseau
        sat_threshold = picker_red_backlog.resolve_saturation_hours(
            saturation_hours, threshold_hours)
        return picker_red_backlog.unavailable_backlog(
            f"{type(exc).__name__}", saturation_hours=sat_threshold,
            wip_cap=wip_cap)

    mine, others = [], []
    sat_threshold = picker_red_backlog.resolve_saturation_hours(
        saturation_hours, threshold_hours)
    for pr in prs:
        if pr.get("isDraft"):
            continue
        # Plus de filtre d'age ici : une rouge recente compte pour le
        # declencheur `count`. Le tri par age se fait apres l'analyse.
        tag = parse_grain_tag(pr.get("body") or "")
        pr_lane = tag.get("lane") if tag else None
        (mine if pr_lane == lane else others).append(pr)

    states = fetch_pr_states([pr["number"] for pr in mine])
    try:
        nits_by_pr = unaddressed_review_points_detail([pr["number"] for pr in mine])
        nits_unavailable = None
    except Exception as exc:  # noqa: BLE001
        nits_by_pr, nits_unavailable = {}, f"{type(exc).__name__}"
    # #13545 : imputation a la base. Le garde n'interroge les etats que de la
    # lane par cout (docstring fetch_pr_states) ; on ne paie l'echantillon
    # etranger QUE si la lane porte un check rouge a imputer ou non, et borne
    # (16 PRs les plus recentes = 2 lots GraphQL) pour que le garde reste
    # bon marche meme sur un ouvert charge.
    # #14537 : l'unite de corroboration est le TAG DE LANE (author.login est
    # l'identite de poussee partagee des cinq lanes), la cle de regroupement
    # est la CAUSE (organe resolu pour un agregateur, nom sinon), et les
    # agregateurs non resolvables sont dits au lieu de corroborer par nom.
    lane_by: dict[int, str | None] = {}
    for pr in mine + others:
        lane_by[pr["number"]] = (parse_grain_tag(pr.get("body") or "") or {}).get("lane")
    organ_cache: dict[int, list[str]] = {}
    # #26564 : cache des verdicts d'etat NON REPARABLE (DWELL, INCONCLUSIVE).
    dwell_cache: dict[int, dict] = {}
    # #15764 : cache des verdicts FAIL parsés par check-run -- partage entre
    # PRs de la lane dans ce passage, comme organ_cache.
    gate_cache: dict[int, tuple[list[str], list[str]]] = {}
    unresolved_aggregates: list[tuple[str, int]] = []
    inherited: dict[str, list[int]] = {}
    # #17154 : la corroboration inter-lanes est mesuree CONTRE l'etat du meme
    # check sur la tete de `main`. Sonde unique par passage (une requete), et
    # son echec vaut « non mesure », jamais « main est vert ».
    infra_rerun: dict[str, list[int]] = {}
    base_undecided: dict[str, list[int]] = {}
    if any(_has_failed_check(states.get(pr["number"])) for pr in mine):
        sample = sorted(others, key=lambda p: p.get("createdAt") or "",
                        reverse=True)[:16]
        foreign_states = fetch_pr_states([p["number"] for p in sample])
        names_by_key: dict[str, set[str]] = {}
        corroborated = impute_base_reds({**states, **foreign_states}, lane_by,
                                        organ_cache=organ_cache,
                                        unresolved_out=unresolved_aggregates,
                                        names_out=names_by_key)
        inherited, infra_rerun, base_undecided = split_base_corroboration(
            corroborated, names_by_key, fetch_main_head_probe(organ_cache),
            diff_bounded=_diff_bounded_check_names())
    red_entries: list[dict] = []
    dwell_waiting: list[dict] = []
    for pr in mine:
        state = states.get(pr["number"])
        if state is None:
            continue
        # age_hours sert au critere file_saturation (cf blocking_causes). On le
        # passe ici plutot que dans la query GraphQL parce que le fragment
        # `_PR_STATE_FRAGMENT` ne porte pas `createdAt` et l'ajouter alourdirait
        # chaque appel pour 2 octets deconomie ; le PR-listing le fournit deja.
        age = _hours_since(pr["createdAt"])
        # Cles de cause des checks rouges de CETTE PR -- necessaires seulement
        # si quelque chose est herite : sans heritage l'appartenance n'est
        # jamais testee, et on ne paie aucune resolution d'annotation.
        keys_by_name: dict[str, set[str]] | None = None
        if inherited or infra_rerun:
            keys_by_name = {}
            for ctx in _failed_contexts(state):
                ctx_name = ctx.get("name") or ctx.get("context") or "?"
                keys_by_name.setdefault(ctx_name, set()).update(
                    failed_check_keys(ctx, organ_cache))
        # #15910 / #26564 : un agregateur rouge par DWELL ou par verdict
        # INCONCLUSIVE du gate n'a pas d'organe a lire. Une seule passe sur les
        # agregateurs dont AUCUN organe n'a pu etre resolu -- le cas ambigu,
        # jamais le nominal (un organe nomme tranche deja la question).
        dwell_by_name: dict[str, dict] = {}
        for ctx in _failed_contexts(state):
            ctx_name = ctx.get("name") or ctx.get("context") or "?"
            if not is_aggregator_check(ctx_name):
                continue
            if keys_by_name and keys_by_name.get(ctx_name):
                continue
            ctx_run_id = ctx.get("databaseId")
            if ctx_run_id is None:
                continue
            if ctx_run_id not in dwell_cache:
                dwell_cache[ctx_run_id] = fetch_check_unknown_verdict(ctx_run_id) or {}
            dwell = dwell_cache[ctx_run_id]
            if dwell:
                dwell_by_name[ctx_name] = dwell
        for ctx_name, info in sorted(dwell_by_name.items()):
            entry = {"number": pr["number"], "check": ctx_name,
                     "state": info.get("state", "dwell"),
                     "lift_at": info.get("lift_at"),
                     "remaining_min": info.get("remaining_min")}
            if info.get("detail"):
                entry["detail"] = info["detail"]
            dwell_waiting.append(entry)
        causes = blocking_causes(state, age_hours=age, saturation_hours=threshold_hours,
                                 inherited=set(inherited),
                                 infra_rerun=set(infra_rerun),
                                 resolved_keys_by_name=keys_by_name,
                                 dwell_by_name=dwell_by_name,
                                 gate_evidence=gate_evidence_for(state, gate_cache),
                                 # `count == 0` et non `not info` : une PR
                                 # ABSENTE du dict n'a pas ete evaluee par
                                 # l'organe, et la cause doit alors etre
                                 # conservee (fail-closed).
                                 review_points_clear=(nits_by_pr.get(pr["number"]) or {}).get("count") == 0)
        # #12830 : 3e etat file-saturation (cf docstring file_saturation_cause).
        # Seuil par defaut = threshold_hours (meme qu'aged) pour ne pas creer
        # un nouveau param a retenir ; surchargeable via --saturation-hours.
        sat_cause = file_saturation_cause(state, _hours_since(pr["createdAt"]), sat_threshold)
        # #26364 (T7) : la DECISION des CAUSES part au module PUR -- la
        # reserve de review non levee passe EN TETE (c'est la seule cause
        # qu'un `gh pr update-branch` ne levera jamais), la file saturee se
        # ferme apres les causes de fond.
        causes = picker_red_backlog.red_causes(
            causes, nits_by_pr.get(pr["number"]) or {}, sat_cause)
        if causes:
            # #13967 : verdict adjacency par organe. La cause ROUGE la plus
            # frequente (mesure 2026-09-01 = 13/25) etait silencieusement
            # recouverte par les trois conseils generiques (update-branch /
            # rebase / pousser) -- invariants au predicat, donc la lane qui
            # les suit BOUCLE. Le picker dispose deja du corps de la PR
            # (`pr["body"]` -- porte du `Grain:`), donc on appelle
            # `variation_adjacency_guard.check` localement : fonction pure,
            # pas de `gh` round-trip, cout negligible vs les 2 lots GraphQL
            # dejas payes dans `red_backlog`. On preserve le contrat
            # d'override (un caller externe peut poser `is_adjacency=False`
            # pour court-circuiter -- utile pour les tests pinnes qui ne
            # veulent pas re-parser un body realiste).
            if "is_adjacency" in pr:
                is_adj = bool(pr["is_adjacency"])
            else:
                is_adj = _is_adjacency_red(pr.get("body") or "")
            red_entries.append({"number": pr["number"], "title": pr["title"],
                                "age_hours": round(age),
                                "causes": causes,
                                "is_adjacency": is_adj})

    # #26364 (T7) : le TRI est une DECISION -- il passe au module PUR. Il est
    # pose ICI parce que le classement par QUI PEUT AGIR se lit dans cet ordre
    # (son index JSON est indexe par numero de PR, dans l'ordre de la liste) :
    # le module applique la meme regle, sur la meme fonction.
    red_entries = picker_red_backlog.sort_red_entries(red_entries)
    red_classes = classify_red_prs(lane, mine, red_entries, nits_by_pr, states)

    # #26364 (T7) : la DECISION elle-meme -- le classement qui arme la file,
    # les declencheurs, le rendu de la file et des etats de base. Le module est
    # PUR : il ne parle a personne, il ne decide qu'a partir des observations
    # mesurees ci-dessus.
    return picker_red_backlog.decide_red_backlog(
        lane=lane, threshold_hours=threshold_hours,
        count_threshold=count_threshold, saturation_hours=sat_threshold,
        wip_cap=wip_cap, red_entries=red_entries,
        red_classes=red_classes, nits_by_pr=nits_by_pr,
        nits_unavailable=nits_unavailable, dwell_waiting=dwell_waiting,
        lane_by=lane_by, inherited=inherited, infra_rerun=infra_rerun,
        base_undecided=base_undecided,
        unresolved_aggregates=unresolved_aggregates,
        unattributed=unattributed_blocked_prs(prs),
        wip_prs=lane_open_prs(lane, prs))


def print_base_inherited(backlog: dict) -> None:
    """Rouges imputes a la base (#13545) : une tache COORDINATEUR, pas lane.

    Mesure fondatrice 2026-08-29 : un test casse sur main s'est presente comme
    11 defauts de PR independants sur 4 lanes -- chaque lane envoyee reparer
    ce qu'elle n'a pas casse et ne peut pas atteindre, pendant que le seul
    reparateur possible (main) n'etait assigne a personne. Ces rouges ne
    comptent plus dans le refus ; ils sont dits ici, une fois, avec leurs
    corroborations, pour que la base ait un destinataire.
    """
    items = backlog.get("base_inherited") or []
    unresolved = backlog.get("base_unresolved") or []
    if not items and not unresolved:
        return
    print("ROUGE IMPUTE A LA BASE -- pas le votre, pas reparable par la lane :")
    for item in items:
        wits = ", ".join(f"#{n}" for n in item["corroborated_by"][:6])
        more = "" if len(item["corroborated_by"]) <= 6 else ", ..."
        print(f"  - {item['check']} : corrobore par {wits}{more}")
    if items:
        print("Ces rouges ne comptent pas dans le refus. La cause est sur main :")
        print("tache COORDINATEUR (unique reparateur possible), a router sur le")
        print("dashboard ou en DM ai-01.")
    # #14567 : fail-closed dit a voix haute. Un agregateur dont l'organe n'a
    # pas pu etre lu ne corrobore RIEN -- le rouge reste a la lane, seul cote
    # qui peut le reparer ; le taire ferait de l'echec de mesure une acquittement.
    for item in unresolved:
        check = item["check"]
        # Revue `myia-po-2023` (30/10) : les deux lots sont separes. Un rouge
        # non lisible **de la lane** reste a la lane (seul cote qui peut le
        # reparer) ; un rouge non lisible **d'une autre lane** ne lui est pas
        # imputable, et le dire evite d'envoyer la lane chercher un defaut
        # dans une PR qui n'est pas la sienne.
        lane_prs = item.get("prs_lane")
        foreign_prs = item.get("prs_foreign")
        if lane_prs is None:
            # Entree produite ailleurs (retro-compatibilite) : pas de decoupe.
            lane_prs, foreign_prs = item.get("prs") or [], []
        if lane_prs:
            prs = ", ".join(f"#{n}" for n in lane_prs[:6])
            print(f"  - {check} : organe non lisible sur {prs} -- pas pu")
            print(f"    trancher, le rouge RESTE a la lane (relancer le run ou lire")
            print(f"    l'annotation du check-run avant d'invoquer la base).")
        if foreign_prs:
            prs = ", ".join(f"#{n}" for n in foreign_prs[:6])
            print(f"  - {check} : organe non lisible sur {prs} -- ces PRs sont")
            print(f"    d'AUTRES lanes : ce rouge n'est pas imputable a votre lane,")
            print(f"    la mesure est a refaire par la lane porteuse. Ne pas y")
            print(f"    chercher un defaut de vos PRs.")
    print()


def print_infra_rerun(backlog: dict) -> None:
    """Rouges verts sur `main`, rouges chez >=2 lanes : le geste est le REJEU (#17154).

    `base_inherited` etait le seul sort : « pas le votre, pas reparable par la
    lane -- tache COORDINATEUR ». Sur une instabilite d'execution (mort de
    runner, kill `xdist-watchdog`) les deux affirmations sont fausses, et la
    seconde est le defaut : un rejeu a tete constante leve le rouge. La lane
    etait donc dissuadee du SEUL geste qui repare -- le rouge s'installait, la
    PR restait bloquee, et le cycle suivant repartait sur une reparation
    inexistante. Ce qui est dit ici, c'est le geste.

    `base_undecided` (check absent du rollup de `main`) est dit separement :
    l'imputation a la base y est un DEFAUT faute de mesure, pas un verdict.
    """
    items = backlog.get("infra_rerun") or []
    undecided = backlog.get("base_undecided") or []
    if not items and not undecided:
        return
    if items:
        print("INFRA D'EXECUTION -- rouge ici, VERT sur main : le geste est le REJEU :")
        for item in items:
            wits = ", ".join(f"#{n}" for n in item["corroborated_by"][:6])
            more = "" if len(item["corroborated_by"]) <= 6 else ", ..."
            print(f"  - {item['check']} : corrobore par {wits}{more}")
        print("Ce n'est ni un defaut de votre diff ni une cause sur main : la jambe")
        print("est tombee en execution. `gh run list --branch <votre branche>` puis")
        print("`gh run rerun <run_id> --failed`, a tete constante, sans re-armer")
        print("DWELL. Ce rouge COMPTE dans le refus tant qu'il est la, et il est")
        print("levable par la lane -- ne pas le router au coordinateur.")
    for item in undecided:
        wits = ", ".join(f"#{n}" for n in item["corroborated_by"][:6])
        print(f"  - {item['check']} : corrobore par {wits} mais ABSENT du rollup de")
        print("    main (agregateur qui ne tourne que sur pull_request) -- pas pu")
        print("    trancher : impute a la base par defaut, jamais un acquittement.")
    print()



def print_dwell_waiting(backlog: dict) -> None:
    """Agregateurs rouges par DWELL : un minuteur, pas un defaut (#15910).

    `pr_gate.py` n'applique le plancher d'anciennete que sur le chemin VERT
    (`code == 0`) : quand tout est vert et que la tete est trop jeune, il rend
    malgre tout un code non nul. Cote picker, ce rouge n'avait aucun organe a
    lire (il n'y a rien a reparer) et retombait donc sur la lane comme un grain
    reparable -- un cycle entier pouvait partir sur une reparation inexistante.
    Ce rouge ne se corrige pas : il s'ecoule. Apres l'echeance, la lane peut
    rejouer la jambe elle-meme (`gh run rerun <run_id> --job <job_id>`, sans
    push -- un push remet le plancher a zero) ou laisser le balayage
    `pr-gate-stale-sweep.yml` s'en charger (cadence MESUREE 2 h 33 - 5 h 18
    entre tirs, pas horaire -- #15197).
    """
    items = backlog.get("dwell_waiting") or []
    if not items:
        return
    dwell = [i for i in items if i.get("state", "dwell") == "dwell"]
    unknown = [i for i in items if i.get("state") == "inconclusive"]
    if dwell:
        print("PLANCHER DE DWELL -- un minuteur, pas un defaut, rien a reparer :")
        for item in dwell:
            # « reste » est le chiffre du gate AU MOMENT DU CHECK : sur une PR dont
            # le plancher est deja ecoule il est perime (mesure du 2026-09-13 :
            # #15952 annoncait « reste ~23 min » pour une levee passee depuis 20
            # min). L'heure de levee absolue est la seule donnee qui ne vieillit
            # pas -- c'est elle qui decide, « reste » n'est qu'un contexte.
            reste = item.get("remaining_min")
            reste_txt = f" (reste ~{reste} min lu au moment du check)" if reste is not None else ""
            quand = f" -- plancher ecoule a {item['lift_at']}" if item.get("lift_at") else ""
            print(f"  - #{item['number']} {item['check']}{quand}{reste_txt}")
        print("Ces rouges ne comptent pas dans le refus et ne sont PAS imputes a la")
        print("base. NE PAS repousser : un push remet le plancher a zero. Apres")
        print("l'echeance, rejouer la jambe soi-meme (`gh run rerun <run_id> --job")
        print("<job_id>`) ou enchainer un autre grain -- c'est la candidate qui")
        print("attend, pas la lane.")
    if unknown:
        gv = _gate_verdicts()
        if gv is not None:
            gv.print_inconclusive_waiting(unknown)
    print()


def print_nits_gap(backlog: dict) -> None:
    """Dire qu'une surface n'a pas ete regardee, plutot que la taire.

    Sans cette ligne, une panne de l'organe rend le meme silence qu'une lane
    sans point en souffrance : un zero de denominateur se lirait comme un zero
    de numerateur, et la lane tirerait un grain neuf en croyant son ardoise
    propre.
    """
    if not backlog.get("nits_unavailable"):
        return
    print(f"ATTENTION -- les points de review n'ont PAS pu etre lus "
          f"({backlog['nits_unavailable']}).")
    print("Ce tirage ne prouve donc pas que l'ardoise de la lane est propre.")
    print("Verifier a la main : `python scripts/check_unaddressed_nits.py <N>`")
    print("sur chaque PR ouverte de la lane avant de produire du neuf.")
    print()


def print_unattributed_blocked(backlog: dict) -> None:
    """Dire ce que le garde NE couvre PAS : les PRs bloquees sans tag lisible.

    Ces PRs ne sont imputables a aucune lane (deviner la lane serait pire), donc
    elles ne bloquent personne -- mais les taire donne a croire que le garde
    couvre tout l'ouvert. Il ne le couvre pas, et le tag manquant est lui-meme
    le defaut a corriger (le coordinateur peut les reprendre via `skill
    coordinate` phase 3.5). Cf #12738 : avant le fix, ce paragraphe vivait
    dans `print_red_assignment` et n'apparaissait que sur le chemin de la
    reparation, pas
    sur le chemin du tirage -- verdict non cable a sa preuve sur le chemin
    ou il sert.
    """
    if not backlog.get("unattributed_blocked"):
        return
    numbers = ", ".join(f"#{u['number']}" for u in backlog["unattributed_blocked"])
    print(f"Portee : {len(backlog['unattributed_blocked'])} autre(s) PR(s) "
          f"bloquee(s) ({numbers})")
    print("n'ont pas de tag")
    print("`Grain:` lisible et ne sont donc imputables a aucune lane -- ce garde ne")
    print("les voit pas. Leur tag manquant est lui-meme le defaut a corriger.")
    print()


ORPHANS_MARKER_START = "<!-- GRAIN-ORPHANS-SWEEP:START -->"
ORPHANS_MARKER_END = "<!-- GRAIN-ORPHANS-SWEEP:END -->"


def build_orphans_comment(orphans: list[dict]) -> str:
    """Corps marker-guarde du balayage des orphelines du tag Grain (#13086).

    Un orphelin n'est imputable a aucune lane (deviner la lane serait pire),
    donc aucun garde ne le proposera jamais : ce commentaire EST le routage.
    Il nomme chaque PR avec auteur et branche pour un dispatch nomme, une
    reparation directe, ou une fermeture assumee (skill coordinate, point 5).
    Upsert marker-guarde : un seul commentaire mis a jour sur place, jamais un
    flot quotidien -- et le cas vide s'ecrit aussi, parce qu'un balayage muet
    est indiscernable d'un balayage mort.
    """
    stamp = NOW.strftime("%Y-%m-%dT%H:%MZ")
    lines = [ORPHANS_MARKER_START]
    if not orphans:
        lines += [
            f"**File d'orphelines : 0.** Toute PR ouverte sans tag `Grain:` "
            f"lisible porte son tag manquant comme seul defaut ; aucune n'est "
            f"bloquee a l'instant du balayage ({stamp}).",
            ORPHANS_MARKER_END,
        ]
        return "\n".join(lines)
    lines.append(f"**File d'orphelines : {len(orphans)} PR(s) ouverte(s) bloquee(s) "
                 f"sans tag `Grain:` lisible** ({stamp}). Imputables a aucune "
                 f"lane, aucun garde ne les proposera : le tag manquant EST le "
                 f"defaut -- ajouter le tag, reparer, ou fermer en le disant. "
                 f"Regroupees par auteur pour dispatch nomme :")
    lines.append("")
    by_author: dict[str, list[dict]] = {}
    for r in orphans:
        by_author.setdefault(r["author"], []).append(r)
    for author in sorted(by_author, key=lambda a: (-len(by_author[a]), a)):
        lines.append(f"- **{author}** ({len(by_author[author])}) :")
        for r in by_author[author]:
            lines.append(f"  - #{r['number']} ({r['age_hours']} h, branche `{r['branch']}`) — {r['title']}")
    lines += ["", f"_Recalcul a la demande : `python scripts/pick_idle_grain.py "
                  f"--orphans-report`. Cf #13086._", ORPHANS_MARKER_END]
    return "\n".join(lines)


def rest_comment_id(comment: dict) -> int:
    """Id REST numerique d'un commentaire rendu par `gh issue view --json`.

    Leve ValueError si l'URL ne le porte pas : un PATCH sur un id devine
    ecrirait ailleurs ou echouerait en silence.
    """
    m = re.search(r"#issuecomment-(\d+)$", comment.get("url") or "")
    if not m:
        raise ValueError(f"id REST introuvable dans l'URL du commentaire : "
                         f"{comment.get('url')!r}")
    return int(m.group(1))


def upsert_orphans_comment(number: int, body: str) -> None:
    """Un seul commentaire marker-guarde par issue, mis a jour sur place."""
    comments = json.loads(subprocess.run(
        ["gh", "issue", "view", str(number), "--repo", REPO,
         "--json", "comments"],
        capture_output=True, text=True, encoding="utf-8", check=True, timeout=60,
    ).stdout)
    # `gh issue view --json comments` rend l'`id` GraphQL (`IC_kw...`), que
    # l'endpoint REST `issues/comments/{id}` refuse en 404 : le PATCH echouait
    # a chaque balayage depuis le premier (29/08), et le commentaire restait
    # fige. L'id numerique REST se lit dans l'URL (`#issuecomment-<n>`).
    marked = next((c for c in (comments.get("comments") or [])
                   if ORPHANS_MARKER_START in (c.get("body") or "")), None)
    cid = rest_comment_id(marked) if marked is not None else None
    if cid is not None:
        subprocess.run(
            ["gh", "api", f"repos/{REPO}/issues/comments/{cid}",
             "-X", "PATCH", "-f", f"body={body}"],
            capture_output=True, text=True, encoding="utf-8", check=True, timeout=60)
    else:
        subprocess.run(
            ["gh", "issue", "comment", str(number), "--repo", REPO,
             "--body-file", "-"],
            input=body, capture_output=True, text=True, encoding="utf-8",
            check=True, timeout=60)


# #18832 (mandat user 02/10) : tapis roulant -- la file des issues ouvertes
# triee par derniere livraison, la plus ancienne en tete. Pas de loterie, pas
# de ponderation. La derniere livraison est la date de fusion de la PR
# mergée la plus recente qui cite l'issue. Une issue jamais servie prend
# la valeur `None`, classee AVANT les dates -- c'est elle qui ouvre la file,
# pas une date arbitraire. A egalite de date, `created_at` croissant puis
# `number` croissant -- deterministe a l'execution par le seul input.
#
# Les autres gardes (rouge, WIP, secheresse de substance) restent en amont
# du tapis : ils produisent LEUR sortie (la file de reparation), pas un
# silence. Le tapis prend la releve quand la voie ponderee rendrait vide
# ou biaise vers le recent. Les filtres actifs (exclusions, urnes) restent
# appliques, et les issues tenues par une autre lane sont sautees comme
# dans la voie normale -- aucun court-circuit de ce contrat.
# Mandat user 2026-10-04 : le tapis avance au claim, pas au merge. Mesure
# fondatrice du meme jour : l'EPIC #7265 n'avait plus vu de merge depuis
# aout ; po-2027:CoursIA l'a servie a 09:50Z en creant la sous-issue #19088
# et en reservant CELLE-CI, donc l'EPIC est restee en tete de file, ni
# reservee ni visitee, et po-2024:CoursIA l'a tiree a 19:49Z -- deux lanes
# sur le meme patrimoine le meme jour.
# Une visite, c'est desormais la plus recente de trois dates :
#   1. la derniere PR mergee qui cite l'issue (`last_delivery_stamp`) ;
#   2. le plus recent marqueur de claim pose sur l'issue par une lane,
#      toutes lanes (`last_claim_stamp`, lu sur la tete de file par
#      `settle_belt_head`) ; la grammaire est celle de l'organe
#      `check_lane_claim.py` (`claim_visit_stamp`), jamais une regex propre.
#      Une cloture (`[RELEASED]`, `[DONE]`, `[DELIVERED]`...) est aussi une
#      visite : elle AVANCE la date, elle ne l'efface pas -- mesure #7742,
#      rendue le 19/09 apres deux tranches mergees, qu'une lecture « rendu =
#      rang rendu » remettait en tete comme jamais servie. Le marqueur de
#      livraison `[INFO] candidate-delivered` compte au meme titre dans le
#      probe (#19295, grammaire `_DELIVERED_MARKER_RE`) : une lane qui rend
#      la main apres avoir confronte l'issue a ses criteres l'a servie --
#      #13107 servie 4 fois sans jamais reculer etait la mesure fondatrice ;
#   3. la creation de la plus recente sous-issue ouverte qui la nomme comme
#      parent (`last_child_stamp`, `apply_child_visits`, zero appel reseau).
_PARENT_BODY_RE = re.compile(r"(?i)\bpart of #(\d+)")
_PARENT_TITLE_RE = re.compile(r"^\s*\[#(\d+)\b")
# #22504 (b) -- la forme `kind(zone,#EPIC):` en tete de titre nomme le parent
# aussi surement que `Part of #N` en corps, et elle n'etait pas reconnue.
# Mesure sur le pool reel (500 ouvertes, 2026-10-25) : 13 issues gagnent un
# parent qu'aucune autre surface ne donnait, dont #21922 -> #11268, #19754 ->
# #19468, #18397 -> #2874, #17417 -> #13504.
# Restriction volontaire au `#N` precede d'une virgule (la convention
# `type(scope,#N):`) : les formes `(PR #N)` et `(#N suite)` nomment une PR ou
# un fil de suivi, pas un EPIC -- les prendre pour un parent fausserait
# `last_child_stamp` et le plafond hebdomadaire qui s'appuie dessus. Cette
# variante large ajouterait 8 issues de plus au pool mesure ; elles restent
# hors classe, et c'est un choix, pas un oubli.
_PARENT_TITLE_KIND_RE = re.compile(r"(?i)^\s*[\w.\- ]+?\s*\([^)]*\)\s*:")
_PARENT_TITLE_KIND_EPIC_RE = re.compile(r",\s*#(\d+)")


def belt_visit_stamp(it: dict) -> str | None:
    """Derniere visite connue de l'issue, ``None`` si elle n'a jamais ete servie.

    Les trois dates sont des ISO 8601 UTC serveur (suffixe ``Z``) : l'ordre
    lexicographique est l'ordre chronologique.
    """
    stamps = [s for s in (it.get("last_delivery_stamp"),
                          it.get("last_claim_stamp"),
                          it.get("last_child_stamp")) if s]
    return max(stamps) if stamps else None


# #22500 -- la classe de priorite que le tapis ne connaissait pas. Mandat user
# du 2026-10-25, deux phrases qui disent la meme chose par les deux bouts :
# une issue de consolidation « merite d'etre visitee plusieurs fois par
# semaine », un EPIC ordinaire « ne devrait pas etre visite plus d'une fois
# par tapis roulant, c'est-a-dire plus d'une fois par semaine au grand max ».
CONSOLIDATION_TAG = "consolidation"
CONSOLIDATION_LAG_H = 48
UMBRELLA_VISIT_CAP_DAYS = 7
# #24373 -- une creation recente est une priorite de premier passage, pas une
# dette qui puisse conserver la tete du tapis indefiniment. Au-dela de la
# premiere semaine, une issue jamais visitee ne garde plus la tete : elle
# rejoint la classe 2, triee par `created_at` et melangee aux items dont une
# visite est mesuree. Relecture du 11/11 : la classe 3 disparait -- le stock
# qu'elle repoussait derriere tout item deja visite est precisement celui des
# issues anciennes a fermer, et le tapis doit le servir. Le seuil suit le
# cycle hebdomadaire deja porte par le plafond EPIC (#22500).
NEVER_VISITED_PRIORITY_DAYS = 7
# Une issue dont la date de creation est absente ou illisible n'a pas d'ordre
# dans la file : elle passe en dernier de sa classe, jamais au milieu.
NO_DATE_SENTINEL = "9999-12-31T23:59:59Z"
# #21067 correctif 1 -- le plafond de VISITES (#22500, ci-dessus) regarde un
# claim ou une sous-issue ; il ne voit pas les LIVRAISONS. Une lane qui
# enchaine les sous-grains d'un meme EPIC sans repasser par le tapis ne pose
# ni claim sur l'EPIC ni sous-issue : elle passe d'un carnet au suivant, et le
# tapis la ressert. Mesure de l'issue (fenetre 2026-10-02 -> 2026-10-16) :
# #16334 a recu 43 marqueurs en 14 j, dont 11 carnets issus d'un enchainement.
# Le plafond K compte les PRs MERGEES de la lane qui citent l'EPIC ; K=2 est
# le cap de veine que les lanes appliquent deja a la main (variation-protocol,
# `vein_cap`). 0 desactive le garde (kill switch), et le tapis NOMME toujours
# ce qu'il ecarte -- un plafond silencieux se lirait comme une famine.
EPIC_LANE_DELIVERY_CAP_DEFAULT = 2
# #21067 tranche 1 -- le seuil de la FAMILLE (l'EPIC parent de l'item servi).
# Arbitrage coordinateur 2026-11-06T12:14Z : deux cles, deux seuils. La
# cle « item » garde K=2 (le cap de veine applique a la main) ; la cle
# « famille » est plus large, donc son seuil l'est aussi (K=4) -- une lane
# n'est pas sortie d'une famille entiere apres deux livraisons.
EPIC_FAMILY_DELIVERY_CAP_DEFAULT = 4
# Les PRs de ce depot citent leur issue en trois familles (git-workflow.md :
# `Closes #N` ferme, `See #N` / `Part of #N` lient sans fermer, `Refs` tolere
# en heritage). La forme est celle des corps reels, pas une grammaire ideale :
# un `#N` nu n'est PAS pris (il nommerait une PR ou un fil voisin, et
# gonflerait le compte d'un EPIC que la lane n'a pas servi).
_DELIVERY_CITED_RE = re.compile(
    r"(?i)\b(?:part\s+of|closes?|fixed|fixes?|resolves?|see|refs?)\s*:?\s*#(\d+)")
# Hermes 2026-10-25T13:55Z (#22504) : le motif d'origine `\bconsolidations?\b`
# attrapait le MOT, pas le travail -- mesure sur le pool reel, 17 items
# classes dont 4 ou « consolidation » nomme le SUJET d'un conteneur (#22500
# « Tapis (#18832) : priorite aux issues de consolidation », #22396 et #16473
# « [EPIC] Consolidation ... », #20298 « [ICT] Consolidation par escaliers »).
#
# Arbitrage coordinateur du 2026-10-25T17:37Z (ai01-1645-c2-22504-decision) :
# le titre ne compte PLUS DU TOUT, quelle que soit la position du mot. La
# classe se lit au label `consolidation` et a lui seul. Raison donnee : un
# titre est ecrit par la lane qui ouvre l'issue, donc un repli sur le titre
# laisserait une lane se donner elle-meme la priorite ; le label, lui, est
# pose par le coordinateur (45 issues le portent au 2026-10-25). Consequence
# assumee : une issue de consolidation sans label n'est plus priorisee, et un
# EPIC parapluie qui porterait le label en heriterait l'exemption du plafond
# hebdomadaire -- c'est au poseur du label de trancher, pas a l'organe.


def is_consolidation(it: dict) -> bool:
    """Issue de la classe `consolidation` : le label `consolidation`, et lui seul.

    Aucun repli sur le titre (arbitrage coordinateur 2026-10-25T17:37Z) : un
    titre est ecrit par la lane qui ouvre l'issue, donc le lire reviendrait a
    la laisser se donner sa propre priorite. La forme du label est tolerante
    -- objet `{"name": ...}`, chaine nue, casse et espaces -- parce que les
    trois formes circulent selon la surface (`gh issue list`, cache local,
    fixture de test).
    """
    labels = it.get("labels")
    if isinstance(labels, str):
        labels = [labels]
    for lab in labels or []:
        name = lab.get("name") if isinstance(lab, dict) else lab
        if isinstance(name, str) and name.strip().lower() == CONSOLIDATION_TAG:
            return True
    return False


def _visit_age_hours(stamp, now) -> float | None:
    """Age d'un horodatage serveur en heures ; `None` s'il est absent ou
    illisible. Un horodatage naif est lu comme UTC (c'est ce que produit
    l'API) -- refuser ici couterait un repli pour rien."""
    if not stamp:
        return None
    text = str(stamp)
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        when = dt.datetime.fromisoformat(text)
    except ValueError:
        return None
    if when.tzinfo is None:
        # `fromisoformat` a rendu un horodatage naif : on le relit avec un
        # offset explicite plutot que de lui plaquer `timezone.utc`, ce qui
        # garde une seule lecture de la chaine d'origine.
        try:
            when = dt.datetime.fromisoformat(text + "+00:00")
        except ValueError:
            return None
    return (now - when).total_seconds() / 3600.0


def belt_sort_key(it: dict, *, now=None,
                  never_visited_priority_days: int =
                  NEVER_VISITED_PRIORITY_DAYS) -> tuple:
    """Cle de tri deterministe pour le tapis roulant.

    Spec #18832 : **une seule ligne de temps** -- derniere visite (merge
    d'une PR citant l'issue, claim pose sur elle, ou creation d'une
    sous-issue qui la nomme ; cf `belt_visit_stamp`), sinon date de
    creation. Une sous-issue tout juste creee repart en queue, pas en tete,
    et pousse son parent avec elle.

    #24373 -- une issue sans visite ne garde la tete du tapis que pendant sa
    premiere semaine (seuil ajustable par `never_visited_priority_days`,
    sept jours par defaut). Les issues jamais visitees creees dans cette fenetre
    passent avant les issues deja visitees, de la plus recente a la plus
    ancienne ; les issues plus anciennes (ou dont la date est illisible)
    rejoignent la classe 2 -- trie par `created_at` et melangee aux items
    visites, qui gardent leur date de visite. Relecture du 11/11 : la classe 3
    (jamais visitee ET hors fenetre, derriere tout item deja visite) a disparu.
    Le stock qu'elle repoussait est precisement celui des issues anciennes
    jamais servies -- dont beaucoup sont a fermer -- et le tapis doit le servir.

    #22500 -- la ligne de temps ne suffisait pas : elle traite une issue de
    consolidation comme n'importe quelle autre, alors que le mandat user du
    2026-10-25 demande qu'elle soit visitee « plusieurs fois par semaine ».
    Tri : `classe` place d'abord les consolidations dues encore dans la borne,
    puis les premieres visites recentes, puis les items visites -- dont les
    jamais-visitees hors fenetre, rangees par leur date de creation. Le rang
    de classe 0 garde le tri de consolidation existant pour les items jamais
    visites encore dans la borne et les items deja visites. Ces consolidations
    dues passent devant le reste et gardent entre elles l'ordre de leur
    visite : aucune ne peut attendre plus longtemps qu'un tour de tapis apres
    son echeance.

    #22500 point 2 (seconde passe) -- `rang` : dans la classe 0, un GRAIN
    borne passe devant un EPIC. Mesure du 26/10 : les EPICs de consolidation
    sont les plus anciens, ils passaient donc devant les grains bornes, et
    une lane en cycle de 30 minutes ne sait pas les servir (« le belt offre
    4 umbrellas toutes bloquees », quatre cycles de suite ; « tache
    multi-heures, non hote dans la queue d'un cycle cron »). Le rang ne
    change que l'ordre a l'interieur de la classe 0.
    """
    moment = now or NOW
    visit = belt_visit_stamp(it)
    stamp = visit or it.get("created_at") or moment.isoformat()
    priority_age_h = max(0, int(never_visited_priority_days)) * 24
    never_age = (_visit_age_hours(it.get("created_at"), moment)
                 if visit is None else None)
    stale_never = (
        visit is None
        and (never_age is None
             or never_age < 0
             or never_age > priority_age_h)
    )
    if is_consolidation(it):
        age = _visit_age_hours(visit or it.get("created_at"), moment)
        if (not stale_never and age is not None
                and age >= CONSOLIDATION_LAG_H):
            return (0, _bounded_rank(it), stamp, it.get("number", 0))
    if visit is None:
        if not stale_never:
            # L'age croissant place la creation la plus recente en premier.
            return (1, 0, never_age, it.get("number", 0))
        # Relecture du 11/11 (#24373) : la classe 3 disparait. Une issue
        # jamais visitee hors fenetre de priorite rejoint la classe 2, triee
        # par `created_at` et melangee aux items visites (tries par date de
        # visite). Le stock des issues anciennes jamais servies -- dont
        # beaucoup sont a fermer -- est ainsi servi par le tapis au lieu
        # d'etre repousse derriere tout item deja visite.
        created = it.get("created_at")
        # Une date absente ou illisible n'a pas d'ordre : elle passe en
        # dernier de la classe 2, jamais au milieu.
        return (2, 0,
                created if never_age is not None else NO_DATE_SENTINEL,
                it.get("number", 0))
    return (2, 0, stamp, it.get("number", 0))


def _bounded_rank(it: dict) -> int:
    """Rang a l'interieur de la classe 0 : 0 pour un GRAIN, 1 pour un
    conteneur (EPIC).

    Un grain borne est une tranche de travail qu'une lane peut livrer dans
    un cycle ; un EPIC de consolidation est un chantier de plusieurs cycles.
    L'EPIC n'arrive donc en tete que lorsque plus aucun grain borne n'est
    due -- ce que la boucle fait deja naturally : elle parcourt la liste
    triee et passe au candidat suivant quand un candidat n'est pas servable.
    """
    return 1 if it.get("klass") == "umbrella" else 0


def parent_refs(it: dict) -> set[int]:
    """Parents nommes par une issue : prefixe de titre ``[#N``, ``Part of #N``
    en corps, et forme ``kind(zone,#EPIC):`` en tete de titre.

    ``Part of #N`` est la syntaxe de lien sure de git-workflow.md ; le
    prefixe de titre ``[#N`` est la forme des sous-grains d'EPIC (``[#7265 -
    pepite A3] ...``) ; ``kind(zone,#EPIC):`` est la convention des titres de
    consolidation et de tranche (``consolidation(dsa,#13504): ...``). Cette
    troisieme surface manquait, et le plafond hebdomadaire ne voyait donc pas
    les EPICs nommes par elle. Une issue ne se nomme pas elle-meme.
    """
    refs = {int(m) for m in _PARENT_BODY_RE.findall(it.get("body") or "")}
    title = it.get("title") or ""
    m = _PARENT_TITLE_RE.match(title)
    if m:
        refs.add(int(m.group(1)))
    kind = _PARENT_TITLE_KIND_RE.match(title)
    if kind:
        refs.update(int(n) for n in _PARENT_TITLE_KIND_EPIC_RE.findall(kind.group(0)))
    refs.discard(it.get("number"))
    return refs


def umbrella_visit_cause(it: dict, *, now=None) -> str | None:
    """#22500 -- plafond hebdomadaire d'un EPIC hors classe `consolidation`.

    Rend la cause de refus quand l'EPIC a ete visite il y a moins de
    `UMBRELLA_VISIT_CAP_DAYS` jours, sinon `None`. « Visite » = les deux
    dates que le tapis ne compte pas autrement : un claim pose sur l'EPIC
    (`last_claim_stamp`) ou une sous-issue creee qui le nomme
    (`last_child_stamp`).

    Ce plafond est le point 2 du mandat, dans sa forme mecanique : le tapis
    ne peut pas empecher une lane de creer un sous-grain, mais il peut
    refuser de lui reproposer le meme EPIC tant qu'un sous-grain y a ete
    cree ou claimé dans la semaine. Mesure fondatrice : l'EPIC #16334
    (Serre100) a recu 11 PRs ouvertes en 10 jours, dont 9 le meme jour, par
    4 lanes -- chacune enchainait les sous-grains du meme EPIC dans sa
    propre session.

    Les EPICs de consolidation sont exempts : c'est precisement leur
    travail de revenir souvent.
    """
    if it.get("klass") != "umbrella" or is_consolidation(it):
        return None
    moment = now or NOW
    window_h = UMBRELLA_VISIT_CAP_DAYS * 24
    recent: list[tuple[float, str]] = []
    # #22687 constat 1 : le marqueur retenu SE NOMME. Mesure fondatrice --
    # sur l'EPIC #16334 le marqueur retenu etait un `[RELEASED]` du
    # 2026-10-26 et la cause affichait « claim pose sur l'EPIC » : un rendu
    # de main lu comme une prise. `last_claim_marker` n'est pas toujours
    # connu (chemins qui ne portent que la date) ; `marker_label(None)` dit
    # alors « marqueur de lane », jamais « claim ».
    for key, what in ((("last_child_stamp"), "sous-issue creee"),
                      (("last_claim_stamp"),
                       f"{marker_label(it.get('last_claim_marker'))} "
                       f"sur l'EPIC")):
        age = _visit_age_hours(it.get(key), moment)
        if age is not None and age < window_h:
            recent.append((age, what))
    if not recent:
        return None
    age, what = min(recent)
    return (f"PLAFOND EPIC (#22500) : {what} il y a {age / 24.0:.1f} j "
            f"(< {UMBRELLA_VISIT_CAP_DAYS} j) -- un sous-grain par visite. "
            f"Servir un sous-grain ouvert existant, ou passer au candidat "
            f"suivant.")


def epic_lane_delivery_counts(
    prs: list[dict] | None,
    lane: str,
    *,
    now: dt.datetime | None = None,
    days: int | None = None,
) -> dict[int, int]:
    """``{numero d'issue: livraisons de `lane`}`` sur la fenetre de `days` jours.

    Une livraison = une PR **mergee** dont le tag de lane (`parse_grain_tag`,
    l'extracteur PARTAGE avec variation-tag-guard) nomme `lane`, qui cite
    l'issue par `Closes` / `See` / `Part of` / `Refs`. L'attribution suit le
    TAG, jamais `--author` : le compte GitHub est partage sur ce depot.

    Fonction PURE (aucune requete) : elle lit le corpus que
    `fetch_lane_record_prs` a deja paye pour l'ardoise de lane. Un corpus
    absent rend un dict vide -- l'appelant doit alors laisser le garde
    INACTIF (fail-OPEN) plutot que de lire « aucune livraison » la ou rien
    n'a ete mesure.
    """
    moment = now or NOW
    # `LANE_RECORD_WINDOW_DAYS` est declare plus bas dans le module (bloc de
    # l'ardoise de lane) : la valeur se resout a l'APPEL, pas a l'import --
    # un defaut d'argument la lirait avant sa definition.
    window = LANE_RECORD_WINDOW_DAYS if days is None else days
    cutoff = moment - dt.timedelta(days=window)
    counts: dict[int, int] = {}
    for pr in prs or []:
        tag = parse_grain_tag(pr.get("body") or "")
        if not tag or tag.get("lane") != lane:
            continue
        raw = pr.get("mergedAt") or ""
        try:
            merged = dt.datetime.fromisoformat(raw.replace("Z", "+00:00"))
        except ValueError:
            continue
        if merged < cutoff:
            continue
        # UNE livraison = UNE PR. Un corps qui cite l'EPIC deux fois
        # ("Part of #16334" en tete, "Closes #16334" en pied) ne compte
        # qu'UNE fois : compter par occurrence faisait/refuser la lane
        # apres une seule livraison reelle des que K=2 (famine
        # fabriquee -- le module de tests interdit precisement ce
        # refus sur une mesure gonflee).
        cited = {int(x) for x in _DELIVERY_CITED_RE.findall(pr.get("body") or "")}
        for n in cited:
            counts[n] = counts.get(n, 0) + 1
    return counts


def _lane_cited_issues(pr: dict, lane: str) -> set[int]:
    """Issues citees par une PR **de `lane`** (tag de lane + motif de citation).

    Le tag de lane (`parse_grain_tag`, l'extracteur PARTAGE avec
    variation-tag-guard) fait foi, jamais `--author` : le compte GitHub est
    partage sur ce depot. Une PR sans tag lisible n'est attribuee a personne.
    """
    tag = parse_grain_tag(pr.get("body") or "")
    if not tag or tag.get("lane") != lane:
        return set()
    return {int(x) for x in _DELIVERY_CITED_RE.findall(pr.get("body") or "")}


def epic_lane_load_counts(
    prs: list[dict] | None,
    lane: str,
    *,
    open_prs: list[dict] | None = None,
    now: dt.datetime | None = None,
    days: int | None = None,
) -> dict[int, int]:
    """``{numero d'issue: CHARGE EN VOL de `lane`}`` -- ouvertes + mergees.

    #21067 tranche 1 (arbitrage coordinateur 2026-11-06T12:14Z) : le garde
    compte la **charge en vol**, c'est-a-dire les PRs **ouvertes** de la lane
    sur l'EPIC PLUS ses livraisons **mergees** sur 7 jours.

    Pourquoi le merge ne suffit plus : la saturation est une SALVE de PRs
    ouvertes en meme temps. Un garde qui ne lit que des PRs mergees voit la
    salve avec tout le retard du merge -- mesure du 2026-11-06 : dans 17
    couples (lane, EPIC) sur 18 a >= K, aucune PR de la salve n'avait ete
    ouverte avec un compte deja au seuil. Le compte mergé etait en retard de
    toute la latence de merge, donc il ne pouvait pas dire non.

    Les PRs ouvertes n'ont pas de fenetre : une PR ouverte est en vol, quelle
    que soit son age. Elle est comptee une fois par issue citee (le meme
    PR qui cite deux fois l'EPIC ne compte qu'une fois).

    Fonction PURE (aucune requete) : elle lit deux corpus deja payes --
    les PRs mergees de l'ardoise et l'enumeration complete des PRs
    ouvertes. Un corpus absent rend un dict vide : l'appelant laisse alors
    le garde INACTIF plutot que de lire « aucune charge » la ou rien n'a ete
    mesure (fail-OPEN).
    """
    counts = dict(epic_lane_delivery_counts(prs, lane, now=now, days=days))
    for pr in open_prs or []:
        for n in _lane_cited_issues(pr, lane):
            counts[n] = counts.get(n, 0) + 1
    return counts


def epic_lane_delivery_cause(
    it: dict,
    load: dict[int, int] | None,
    cap: int,
    lane: str | None,
    *,
    family_cap: int | None = None,
) -> str | None:
    """#21067 -- deux cles, deux seuils sur la CHARGE EN VOL de CETTE lane.

    Arbitrage coordinateur 2026-11-06T12:14Z :

    - sur l'**item servi**, K = 2 (ouvertes et mergees comprises) : c'est le
      cap de veine que les lanes appliquent deja a la main ;
    - sur la **famille** (l'EPIC parent de l'item servi), K = 4. La cle est
      plus large, le seuil l'est aussi : une lane n'est pas sortie d'une
      famille entiere apres deux livraisons, et dans 14 livraisons sur 38
      l'EPIC parent n'est pas l'item servi.

    Le refus porte sur la LANE, pas sur l'EPIC : les autres lanes le voient
    toujours. C'est la difference avec le plafond de visites (#22500), qui
    est global pendant 7 jours.

    ``None`` sinon : ``cap <= 0`` desactive la cle « item », ``family_cap <=
    0`` desactive la cle « famille », ``load`` absent ou ``lane`` absente
    laissent le garde inactif (fail-OPEN -- jamais un refus sur une mesure
    qu'on n'a pas). Les EPICs de consolidation sont exemptes : c'est
    precisement leur travail de revenir souvent.

    Le parent de l'item est lu sur l'item (``parent``, pose par
    `parent_issue` a la construction du pool) : sans lui, la cle « famille »
    est aveugle et le garde retombe sur la seule cle « item ».
    """
    if not lane or not load:
        return None
    if is_consolidation(it):
        return None
    number = it.get("number")
    if cap > 0 and number is not None:
        count = int(load.get(number, 0))
        if count >= cap:
            return (f"PLAFOND LIVRAISONS EPIC (#21067) : {count} livraison(s) "
                    f"en vol de {lane} sur l'item #{number} (>= {cap}) -- le "
                    f"tapis rend la tete suivante a cette lane ; l'item reste "
                    f"tirable par les autres.")
    if family_cap and family_cap > 0:
        parent = it.get("parent")
        if parent:
            count = int(load.get(int(parent), 0))
            if count >= family_cap:
                return (f"PLAFOND FAMILLE EPIC (#21067) : {count} livraison(s) "
                        f"en vol de {lane} sur la famille #{parent} (>= "
                        f"{family_cap}) -- le tapis rend la tete suivante a "
                        f"cette lane ; la famille reste tirable par les "
                        f"autres.")
    return None


def epic_delivery_cap_state(
    lane_record: dict | None,
    lane: str | None,
) -> tuple[str, dict[int, int]]:
    """#21067 -- l'etat du plafond, en TROIS cas et non deux.

    ``charge == {}`` veut dire deux choses opposees qu'un booleen confondait :

    - ``measured``   : la lecture de l'ardoise a abouti et la lane n'a
      aucune charge en vol sur la fenetre. Le garde EST evalue ; il n'ecarte
      rien. Publier « non mesurees » ici etait faux, et ``active: false``
      dans le JSON faisait lire un garde inactif la ou il avait tourne.
    - ``unmeasured`` : la lecture a echoue. Le garde doit rester inactif --
      fail-OPEN, jamais un refus sur une absence de measure.
    - ``not-applicable`` : pas de lane. Le plafond est par lane ; sans lane
      il n'a pas d'objet.

    La charge rendue est la **charge en vol** (`epic_load` : PRs ouvertes +
    livraisons mergees sur 7 jours). Un instantane produit par une version
    anterieure ne porte que `epic_deliveries` : il est lu tel quel (repli),
    et la cle « famille » y reste aveugle plutot que de le faire refuser.

    Le discriminant existe deja dans l'ardoise elle-meme
    (``lane_record["measured"] = error is None``) : le plafond le lisait
    simplement en moins.
    """
    if not lane or lane_record is None:
        return "not-applicable", {}
    if not lane_record.get("measured"):
        return "unmeasured", {}
    load = lane_record.get("epic_load")
    if load is None:
        load = lane_record.get("epic_deliveries") or {}
    return "measured", dict(load)


def apply_child_visits(pool: list[dict], targets: list[dict]) -> dict[int, str]:
    """Pose ``last_child_stamp`` sur ``targets`` : creer une sous-issue visite le parent.

    ``pool`` = toutes les issues ouvertes lues (corps et date de creation deja
    charges par `fetch_pool`) : zero appel reseau. Rend ``{parent: stamp}``.
    """
    latest: dict[int, str] = {}
    for child in pool:
        created = child.get("created_at")
        if not created:
            continue
        for parent in parent_refs(child):
            if created > latest.get(parent, ""):
                latest[parent] = created
    for it in targets:
        stamp = latest.get(it["number"])
        if stamp:
            it["last_child_stamp"] = stamp
    return latest


def _claim_visit_event(comments: list[dict]) -> Any | None:
    """Marqueur de lane le plus recent du fil, avec sa grammaire d'organe.

    Lecture deleguee a l'organe des claims (#19147, reserve tierce) :
    ``_sort_events`` lit les marqueurs avec sa grammaire (decorations markdown
    et non-ASCII tolerees, blocs fence neutralises, mentions en milieu de ligne
    ignorees). Tout marqueur compte -- prise, amendement, override, livraison,
    rendu : chacun dit qu'une lane a servi l'issue a cette date. Un marqueur
    sans lane (citation, gabarit) n'est la visite de personne.
    """
    from check_lane_claim import _sort_events

    cs = [c for c in comments if isinstance(c, dict)]
    events = [ev for ev in _sort_events({"comments": cs})
              if ev.lane and ev.created_at]
    return max(events, key=lambda ev: ev.created_at) if events else None


def claim_visit_stamp(comments: list[dict]) -> str | None:
    """``createdAt`` serveur du plus recent marqueur de claim attribue a une lane.

    Voir `_claim_visit_event` pour la selection. ``None`` = aucune visite de
    lane dans ce fil.
    """
    ev = _claim_visit_event(comments)
    return ev.created_at if ev else None


def claim_visit(comments: list[dict]) -> tuple[str | None, str | None]:
    """Paire ``(date, marqueur)`` de la visite de lane la plus recente.

    ``claim_visit_stamp`` ne rend que la moitie de ce qu'un appelant sait : la
    date dit QUAND une lane a servi l'issue, pas CE QU'elle a fait. Une cause
    de plafond EPIC qui n'avait que la date affirmait « claim » sur un
    ``[RELEASED]`` (#22687, constat 1) -- un rendu de main lu comme une prise.

    La paire sort du MEME evenement, donc elle ne peut pas se contredire : le
    marqueur est celui de la date rendue. ``(None, None)`` = aucune visite.
    """
    ev = _claim_visit_event(comments)
    if ev is None:
        return None, None
    return ev.created_at, ((ev.get("marker") or "").upper() or None)


def delivered_info_stamp(comments: list[dict]) -> str | None:
    """``createdAt`` serveur du plus recent marqueur [INFO] candidate-delivered.

    Un marqueur de livraison dit qu'une lane a confronte l'issue a ses
    criteres et rendu la main (#15069) : c'est une visite au sens du tapis
    (#19295 -- #13107 servie 4 fois par des lanes differentes, jamais
    recule, parce que la metrie n'ecoutait que merges/claims/sous-issues).
    Grammaire : le marqueur canonique du picker (`_DELIVERED_MARKER_RE`,
    ancre en tete de ligne, discriminants anti-mention-discursive sur la
    forme annonce), pas une regex nouvelle. Pas d'exigence de lane
    attribuee : les formes canoniques ne portent pas forcement
    `lane <machine:workspace>`, la garde anti-FP est portee par l'ancrage
    et les discriminants (cf test discursif).
    """
    stamps = [c.get("createdAt") for c in comments
              if isinstance(c, dict)
              and _DELIVERED_MARKER_RE.search(c.get("body") or "")]
    stamps = [s for s in stamps if s]
    return max(stamps) if stamps else None


def latest_claim_stamp(issue_number: int) -> str | None:
    """Date du plus recent marqueur de lane en commentaire (cf `claim_visit_stamp`).

    Deux marqueurs comptent, toutes lanes confondues, au meme titre de
    visite : le claim (grammaire `check_lane_claim`) et le ``[INFO]
    candidate-delivered`` (#19295) -- chacun dit qu'une lane a servi
    l'issue. Cout : 1 requete pour les deux, la meme charge de commentaires
    (probe de tete de `settle_belt_head`). ``None`` si aucun marqueur ou si
    la lecture echoue -- l'issue garde alors sa date de merge, comme avant.

    Note (#c.1113) : ce chemin reste utile comme repli unitaire, mais la
    voie de tete du tapis (``settle_belt_head``) passe par
    ``fetch_latest_claim_stamps_bulk`` -- une seule requete GraphQL
    multiplexee sur N issues, qui fait tomber le cout d'un cycle
    ``pick_idle_grain --belt`` de ~50 s a ~3 s sur la sonde de tete.
    Mesure c.1113 (2026-10-06) : 36 sondes x ~1.4 s = 50 s minimum avant
    patch. Symptome observe = "1 ligne au demarrage puis 1-2 min de
    silence puis exit 0 avec tapis vide" (cf `proactive-coordination.md`
    regle 7 -- un picker qui depasse la fenetre cron de 30 s ne sert pas
    la lane).
    """
    try:
        out = subprocess.run(
            ["gh", "issue", "view", str(issue_number), "--repo", REPO,
             "--json", "comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=30,
        ).stdout
        payload = json.loads(out) or {}
    except Exception as graphql_exc:  # noqa: BLE001 - on TENTE l'autre transport
        # #17038 -- sous panne GraphQL, cette sonde unitaire est le repli
        # DESIGNe du bulk (`fetch_latest_claim_stamps_bulk`, cf c.1113) :
        # si elle meurt aussi, la tete de tapis perd ses stamps de claim et
        # les issues livrees restent collees en tete (mesure : #16372 servie
        # deux jours apres son [RELEASED]). Le repli REST de l'organe des
        # claims sert la meme charge de commentaires, quota distinct.
        try:
            from check_lane_claim import _rest_issue_payload
            # `repo=REPO` : la voie GraphQL ci-dessus epingle deja sa cible
            # (`--repo REPO`, independante du cwd). Le repli REST doit viser
            # le MEME depot -- sans cet argument il infererait le slug du
            # remote `origin` du cwd et servirait silencieusement les claims
            # d'un autre depot depuis un worktree/clone etranger (reserve
            # NanoClaw du 2026-10-10 sur #20248).
            payload = _rest_issue_payload(str(issue_number), repo=REPO)
            print(
                f"[TRANSPORT] gh issue view (GraphQL) indisponible "
                f"({type(graphql_exc).__name__}) -- sonde de tete #{issue_number} "
                f"bascule REST, quota distinct.",
                file=sys.stderr,
            )
        except Exception:  # noqa: BLE001 - sonde best-effort, l'issue garde son merge
            return None
    comments = [c for c in payload.get("comments") or []
                if isinstance(c, dict)]
    stamps = [s for s in (claim_visit_stamp(comments),
                          delivered_info_stamp(comments)) if s]
    return max(stamps) if stamps else None


#: Marqueur rendu par `_sort_events` -> ce qu'il dit en francais. Le message
#: de refus d'un EPIC plafonne nommait « claim » TOUS les marqueurs, y compris
#: un `[RELEASED]` : un rendu de main n'est pas une prise, et la lane lisait
#: une cause fausse (#22687, constat 1).
#: La liste suit `_KEYWORDS` de `check_lane_claim` : un code qui n'est pas lu
#: par l'organe ne peut pas arriver ici, et en inventer un donnerait une
#: traduction qui ne correspond a aucun marqueur reel.
_MARKER_LABELS: dict[str, str] = {
    "CLAIMED": "prise",
    "CLAIMED-AMEND": "amendement",
    "RELEASED": "rendu de main",
    "CANCELLED": "annulation",
    "ABANDONED": "abandon",
    "DONE": "cloture",
    "OVERRIDE": "override",
    "DELIVERED": "livraison",
}
#: Etiquette du marqueur rendu par `delivered_info_stamp`, qui ne passe pas par
#: la grammaire des claims.
_INFO_DELIVERED_LABEL = "livraison (candidate-delivered)"


def marker_label(marker: str | None) -> str:
    """Ce que dit un marqueur, en clair. Un marqueur inconnu SE NOMME.

    Le repli n'est pas « claim » : c'est precisement le mot que #22687 retire,
    parce qu'il affirme une prise la ou un rendu de main a eu lieu. Un
    marqueur que ce module ne sait pas traduire se cite tel quel, entre
    crochets -- mieux vaut un code brut qu'une affirmation fausse.
    """
    if not marker:
        return "marqueur de lane"
    return _MARKER_LABELS.get(marker, f"marqueur [{marker}]")


def _claim_visit_from_comments(
        comments: list[dict]) -> tuple[str | None, str | None]:
    """(stamp, marqueur) du plus recent marqueur de visite -- sans reseau.

    Meme selection que ``latest_claim_stamp`` (marqueur de lane attribue le
    plus recent, ou ``[INFO] candidate-delivered`` s'il est plus tardif), mais
    rend AUSSI le marqueur retenu : la date seule ne permet pas de dire si
    l'issue a ete prise ou rendue, et le message de plafond EPIC l'affirmait
    a tort (#22687).

    ``(None, None)`` = aucun marqueur de visite dans ce fil, ce qui est une
    mesure ; une lecture reseau en echec rend ce meme couple a un autre
    niveau, ou l'appelant sait qu'il n'a pas lu.
    """
    cs = [c for c in comments if isinstance(c, dict)]
    stamp, marker = claim_visit(cs)
    info = delivered_info_stamp(cs)
    if info and (stamp is None or info > stamp):
        return info, _INFO_DELIVERED_LABEL
    return stamp, (marker or None)


def _claim_stamp_from_comments(comments: list[dict]) -> str | None:
    """Stamp canonique d'une liste de commentaires -- sans appel reseau.

    Reproduit le corps de ``latest_claim_stamp`` mais prend les commentaires
    en argument : c'est ce que ``fetch_latest_claim_stamps_bulk`` branche
    apres son unique aller-retour GraphQL. Sortie : ISO 8601 UTC ou ``None``.
    """
    return _claim_visit_from_comments(comments)[0]


def _claim_stamps_from_snapshot(
    numbers: list[int],
) -> tuple[dict[int, str | None], dict[int, str | None], list[int]]:
    """Stamps de visite servis par l'instantane local, et numeros non servis.

    #22983 -- le tapis ne doit plus interroger GitHub pour savoir QUAND une
    issue a ete visitee : l'instantane porte deja les commentaires, et la
    reduction (`_claim_stamp_from_comments`) est la MEME que la voie reseau
    applique. Un numero **non servi** (absent de l'instantane, ou entree
    perimee) est rendu a part : l'appelant le passe au transport historique
    plutot que de fabriquer un « pas de marqueur ».

    Rend `(stamps, marqueurs, non_servis)`. Un stamp `None` est une
    **mesure** (aucun marqueur de visite dans ce fil), l'absence de la cle est
    un **non-dit**. Les marqueurs suivent la meme regle : c'est l'instantane
    qui les porte, sans appel GitHub, parce qu'il porte deja les
    commentaires dont `_claim_visit_from_comments` les tire (#22687).
    """
    served: dict[int, str | None] = {}
    markers: dict[int, str | None] = {}
    missing: list[int] = []
    for n in numbers:
        comments = _snapshot_comments(n)
        if comments is None:
            missing.append(n)
            continue
        served[n], markers[n] = _claim_visit_from_comments(comments)
    return served, markers, missing


def validate_picks_live(
    picks: list[dict],
    *,
    max_to_check: int | None = None,
    timeout: int = 15,
) -> tuple[list[dict], list[tuple[int, str]]]:
    """#20923 : defense en profondeur tapis vs PRs/EPICs obsoletes.

    Cas fondateur : le tapis sert un numero que la lane lit comme « PR
    inexistante » -- alors que c'est souvent un EPIC umbrella que la lane
    a pris pour une PR (confusion PR/issue, pas un numero fantome : le
    pool vient de `gh issue list` et ses numeros sont toujours reels). Le
    WARN GH-IDENTITY rend la confusion plus probable (la lane opere sous
    le compte partage, pas sous son compte propre), mais le fond du
    probleme est que la lane n'a aucun retour explicite quand le pick
    differe de ses attentes. Cette fonction ne resout pas la confusion
    semantique -- elle borne le cas le plus dur : un pick qui n'existe
    PLUS sur GitHub (fermee/404) ou qui n'est pas dans le depot vise.

    Cout : 1 requete `gh issue view --json number,state` par pick de la
    poignee de tete, plafonnee a ``max_to_check`` (defaut = tous les
    picks, ce qui est deja petit -- ``args.grains`` vaut 4 par defaut).
    Cout total : 4 requetes a 1.4 s/req = ~6 s dans le pire cas. Une voie
    de bulk GraphQL multiplexe n'est pas cablee ici : la defense en
    profondeur n'est pas le chemin chaud, et 6 s reste sous le budget
    cron worker de 30 s.

    Sortie : ``(kept, dropped)`` ou
    - ``kept`` : picks qui passent (numero reel, state=OPEN, repo=REPO)
    - ``dropped`` : liste de ``(number, reason)`` -- raison parmi
      ``"absente (404)"``, ``"repo different"``, ``"fermee"``,
      ``"erreur reseau"`` ; le ``reason`` est un libelle lisible qui
      remonte tel quel dans la banniere tapis.
    """
    if not picks:
        return [], []
    # Les picks AU-DELA de ``max_to_check`` ne sont pas sondes : on les
    # garde tels quels dans ``kept``, sans verdict -- la defense en
    # profondeur ne pretend pas savoir ce qu'elle n'a pas regarde.
    # L'ordre des picks est preserve (tete verifiee d'abord, queue passee
    # telle quelle) : le caller veut la poignee dans l'ordre du tapis.
    if max_to_check is None:
        target_indices = list(range(len(picks)))
        tail_start = len(picks)
    else:
        target_indices = list(range(min(max_to_check, len(picks))))
        tail_start = min(max_to_check, len(picks))
    kept: list[dict] = []
    dropped: list[tuple[int, str]] = []
    for idx in target_indices:
        it = picks[idx]
        number = it.get("number")
        if not isinstance(number, int):
            kept.append(it)
            continue
        try:
            out = subprocess.run(
                ["gh", "issue", "view", str(number), "--repo", REPO,
                 "--json", "number,state"],
                capture_output=True, text=True, encoding="utf-8",
                check=True, timeout=_clamp_timeout(timeout),
            ).stdout
        except subprocess.CalledProcessError as exc:
            # 404 = issue absente ; autre rc = on ne sait pas (erreur
            # generee par stderr) -- le pick est garde, le caller le
            # saura via un autre canal. On note la cause REELE pour la
            # banniere, sans inventer un verdict que la requete n'a pas
            # porte. ``text=True`` rend stderr str ; sans, bytes. On
            # normalise pour les deux cas.
            raw = exc.stderr
            if isinstance(raw, bytes):
                stderr = raw.decode("utf-8", "replace")
            else:
                stderr = raw or ""
            if "Could not resolve" in stderr or "Not Found" in stderr \
                    or "404" in stderr:
                dropped.append((number, "absente (404)"))
            else:
                kept.append(it)
            continue
        except (subprocess.TimeoutExpired, OSError) as exc:
            # Erreur reseau muette : on garde le pick, on note la cause.
            # Le WARN GH-IDENTITY reste la verite du regime ; cette
            # fonction n'aggrave pas la situation en droppant sur
            # timeout -- c'est le caller qui decide de l'echec de la
            # poignee de toute facon.
            kept.append(it)
            continue
        try:
            payload = json.loads(out or "{}")
        except json.JSONDecodeError:
            kept.append(it)
            continue
        # Verifier que la requete a repondu SUR NOTRE depot : un
        # `gh issue view` peut repondre 200 sur un fork/redirect si
        # l'utilisateur est redirige. Le champ `number` est ce qu'on
        # a demande, mais on confirme que le repo est le bon via
        # l'absence de `__typename`/inclusions incoherent.
        # Le test le plus simple et robuste : un 200 avec number
        # correspondant a la demande + state lisible. C'est ce qu'on
        # a ici -- pas de re-resolve du repo, le caller a deja
        # epingle REPO.
        if not isinstance(payload, dict):
            kept.append(it)
            continue
        if payload.get("number") != number:
            # Repo different ou redirection : on note sans dropper
            # automatiquement -- le caller peut decider de garder
            # (pick d'un fork) ou dropper selon sa politique. Ici
            # on garde : le numero correspond a un objet reel.
            kept.append(it)
            continue
        state = (payload.get("state") or "").upper()
        if state == "OPEN":
            kept.append(it)
        elif state in ("CLOSED", "MERGED"):
            # MERGED : une PR fermee par merge -- exactement le candidat
            # obsolete que #20923 veut borner. Traitee comme CLOSED pour
            # le verdict, mais le motif differe pour la lecture du
            # rapport (cf revue Hermes c.586). Tests `state in CLOSED/MERGED`
            # ajoutes au belt_test.
            motif = "fermee" if state == "CLOSED" else "mergee"
            dropped.append((number, motif))
        else:
            kept.append(it)
    # La queue (picks au-dela de ``max_to_check``) garde sa position
    # ORIGINALE : on l'appende apres les verifies, dans l'ordre du tapis.
    # Si on a tout verifie (max_to_check=None ou >= len(picks)), la queue
    # est vide et l'append ne change rien.
    kept.extend(picks[tail_start:])
    return kept, dropped


def fetch_latest_claim_stamps_bulk(
    issue_numbers: list[int],
    *,
    cache: PayloadCache | None = None,
    cache_mode: str = "off",
    cache_status: dict[str, dict[str, Any]] | None = None,
    markers_out: dict[int, str | None] | None = None,
) -> tuple[dict[int, str | None], str | None]:
    """Stamp canonique par issue, une seule requete GraphQL multiplexee.

    Remplace ``settle_belt_head`` qui appelait ``latest_claim_stamp`` jusqu'a
    ``belt_check_window * 3 + 12 = 36 a 54`` fois, chacune un round-trip
    ``gh issue view N --json comments`` (~1.4 s/issue) : cout total ~50 s
    minimum, qui depasse le budget cron 30 s du worker et fait "stall"
    le tapis. Une requete ``gh api graphql`` multiplexee sur N issues
    retombe ce cout a ~3 s pour 36 issues.

    Cache : TTL = ``VISITS_CACHE_TTL_SECONDS`` (15 min). Le hit en mode
    ``auto`` est ``verified=False`` par defaut (pas de sonde de probe
    branchee -- l'ajout est une future PR). ``stale`` sert le hit
    anterieur si le refresh tombe, ``miss`` recharge.

    Erreurs :
    - ``subprocess.CalledProcessError`` / ``TimeoutExpired`` / ``OSError`` :
      on rend ``({}, err)`` ; le caller retombe sur les stamps partiels
      caches ou sur ``belt_pool[:need]`` non reclassees, comme avant le patch.
    - Issue inconnue (GitHub returning ``null``) : stamp ``None`` pour
      cette cle, sans bruit. Pas d'exception.
    - JSON decode : ``RuntimeError`` propagee jusqu'a `_cached_payload`,
      qui sert un hit anterieur en `stale` si present, sinon propage.
    """
    if not issue_numbers:
        return {}, None

    sorted_nums = sorted({int(n) for n in issue_numbers})
    # `_v2` : la charge porte desormais le marqueur en plus de la date
    # (#22687). Changer l'identite plutot que decoder l'ancienne forme evite
    # qu'un cache chaud rende des dates sans marqueur, ce qui afficherait
    # « marqueur de lane » la ou le marqueur est connue.
    identity = ["claim_stamps_bulk_v2"] + [str(n) for n in sorted_nums]

    def fetch_raw() -> dict[str, str | None]:
        # Les alias GraphQL doivent etre des identifiers valides. On utilise
        # `i{n}` -- convention compatible avec la validation du picker
        # (`cache_key` accepte alnum/-/_). 100 commentaires / issue : la
        # fenetre observee c.1113 -- les issues avec >100 commentaires sont
        # rares, et les marqueurs de recence vivent dans la queue recente
        # (les claims et sous-issues sont les derniers postes).
        aliases = " ".join(
            f"i{n}: issue(number: {n}) {{ ... on Issue {{ number "
            f"comments(first: 100) "
            f"{{ nodes {{ author {{ login }} body createdAt }} }} }} }}"
            for n in sorted_nums
        )
        query = (
            "query { repository(owner: \"jsboige\", name: \"CoursIA\") { "
            + aliases
            + " } }"
        )
        r = subprocess.run(
            ["gh", "api", "graphql", "-f", f"query={query}"],
            capture_output=True, text=True, encoding="utf-8",
            check=True, timeout=_clamp_timeout(30),  # #23090 : stamps bulk
        )
        try:
            data = json.loads(r.stdout)
        except json.JSONDecodeError as exc:
            raise RuntimeError(f"GraphQL decode failed: {exc}") from exc
        repo = data.get("data", {}).get("repository") or {}
        out_map: dict[str, dict[str, str | None] | None] = {}
        for n in sorted_nums:
            node = repo.get(f"i{n}")
            if not node:
                out_map[str(n)] = None
                continue
            comments = (node.get("comments") or {}).get("nodes") or []
            stamp, marker = _claim_visit_from_comments(comments)
            out_map[str(n)] = {"s": stamp, "m": marker}
        return out_map

    try:
        result = _cached_payload(
            "claim_stamps",
            identity,
            fetch_raw,
            cache=cache,
            cache_mode=cache_mode,
            ttl_seconds=VISITS_CACHE_TTL_SECONDS,
            cache_status=cache_status,
        )
    except Exception as exc:  # noqa: BLE001 - repli sur belt_pool[:need] non reclasse
        return {}, f"{type(exc).__name__}: {exc}"
    # La cache rend des cles str ; on remet en `int` pour matcher les
    # `issue["number"]` du `belt_pool` (et la cle `int -> str | None` du JSON).
    # Une charge d'avant #22687 (date seule) reste lisible : elle se lit
    # comme une date sans marqueur, jamais comme un marqueur invente.
    int_map: dict[int, str | None] = {}
    for k, v in result.items():
        if isinstance(v, dict):
            int_map[int(k)] = v.get("s")
            if markers_out is not None:
                markers_out[int(k)] = v.get("m")
        else:
            int_map[int(k)] = v
    return int_map, None


def latest_claim_lane(issue_number: int) -> str | None:
    """Lane du plus recent marqueur de lane en commentaire (#19804).

    Symetrique de `latest_claim_stamp` mais retourne la LANE (et non le
    timestamp). Coute 1 requete (`gh issue view --json comments`), meme
    charge de commentaires que la sonde de tete `settle_belt_head`.

    Selection : parmi les `ClaimEvent` (grammaire `check_lane_claim`)
    portes par n'importe quel commentaire, on garde le plus recent
    (`createdAt` serveur) qui porte un `lane` non vide. Les marqueurs
    concernes sont les memes que `latest_claim_stamp` (claim, claim-amend,
    [RELEASED], [DONE], [INFO] candidate-delivered) -- tout marqueur
    avec lane = une visite attribuable a la lane.

    Renvoie ``None`` si aucun marqueur avec lane n'est trouve, ou si la
    lecture reseau echoue. L'appelant peut alors retomber sur sa valeur
    par defaut (ex. ``_manuel`` dans `coordination/belt/belt_service_balance.py`).

    Cette fonction sert le follow-up #19804 : les fermetures sans PR
    liee (canal `closedAt` du compteur de service) representent 81 % du
    service reel au 2026-10-07, et la majorite est en fait servie par
    une lane (claim ou livraison), pas manuelle. La mesure tire maintenant
    la lane du dernier marqueur, pas le seau `_manuel`.
    """
    try:
        out = subprocess.run(
            ["gh", "issue", "view", str(issue_number), "--repo", REPO,
             "--json", "comments"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=30,
        ).stdout
        comments = [c for c in (json.loads(out) or {}).get("comments") or []
                    if isinstance(c, dict)]
        from check_lane_claim import _sort_events

        events = [ev for ev in _sort_events({"comments": comments})
                  if ev.lane and ev.created_at]
        if not events:
            return None
        # `_sort_events` est deja chronologique asc ; on prend le dernier.
        return events[-1].lane
    except Exception:  # noqa: BLE001 - sonde best-effort, l'appelant decide
        return None


def latest_claim_lane_from_payload(comments: list[dict]) -> str | None:
    """Variante offline de `latest_claim_lane` (accepte le payload deja charge).

    Sert quand l'appelant a deja les commentaires en memoire (ex. `search`
    GraphQL etendu avec `comments(first: 100)`). Meme selection que
    `latest_claim_lane` : le plus recent `ClaimEvent` avec `lane` non vide.

    Renvoie ``None`` si aucun marqueur avec lane. Pas d'appel reseau.
    """
    from check_lane_claim import _sort_events

    events = [ev for ev in _sort_events({"comments": comments})
              if ev.lane and ev.created_at]
    if not events:
        return None
    return events[-1].lane


def settle_belt_head(
    belt_pool: list[dict],
    need: int,
    probe: Callable[[int], str | None],
    max_probes: int,
) -> set[int]:
    """Lit les claims de la tete de file jusqu'a ce que ses ``need`` premieres places soient stables.

    Une issue reservee depuis son dernier merge recule a la date de sa
    reservation ; la place liberee est prise par la suivante, qui est lue a
    son tour. Trie ``belt_pool`` en place et rend les numeros sondes. Le
    plafond ``max_probes`` borne le cout reseau si toute la tete est reservee.
    """
    probed: set[int] = set()
    belt_pool.sort(key=belt_sort_key)
    while len(probed) < max_probes:
        todo = [it for it in belt_pool[:need] if it["number"] not in probed]
        if not todo:
            break
        for it in todo:
            if len(probed) >= max_probes:
                break
            probed.add(it["number"])
            stamp = probe(it["number"])
            if stamp:
                it["last_claim_stamp"] = stamp
        belt_pool.sort(key=belt_sort_key)
    return probed


def belt_filter(
    admitted: list[dict],
    args,
    urns: set[str] | None = None,
    epic_load: dict[int, int] | None = None,
    drops: list[tuple[dict, str]] | None = None,
    label_drops: list[tuple[dict, str]] | None = None,
    notes: list[str] | None = None,
) -> list[dict]:
    """Filtre le pool admissible pour le mode --belt.

    Meme jeu de filtres que la voie ponderee (exclusions, labels, bornes,
    urnes), sauf l'admissibilite par DWELL/zone -- le tapis ne refuse
    JAMAIS, par contrat (cf issue #18832). Les bornes du tapis sont
    uniquement celles que le caller passe en CLI.

    ``urns`` : urnes EFFECTIVES, deja passees par
    ``apply_delivered_urn_gate`` (#15069). Le caller ``main`` les fournit
    toujours ; relire ``args.urns`` brut rendrait l'urne ``delivered``
    (presente par defaut) a une lane worker, qui ne doit jamais la recevoir.
    ``None`` garde la lecture de ``args.urns`` pour les appels sans lane.

    ``epic_load`` : la CHARGE EN VOL de la lane (PRs ouvertes +
    livraisons mergees sur 7 jours), pas le seul corpus merge. Le plafond
    s'applique en DERNIER -- apres les autres filtres, pour que le rapport
    nomme une cause qui aurait vraiment ete servie -- et son refus
    REDIRIGE : il ne doit jamais vider le tapis pour cette lane. Quand le
    refus viderait le pool admissible, le garde s'auto-suspend et le dit
    (`notes`) : arbitrer une famine n'est pas le role du garde
    (#21067, arbitrage du 2026-11-06T12:14Z : « un refus redirige, il ne
    freine pas ; le tirage rend la tete suivante du tapis, jamais un vide »).
    """
    excluded_issues_set = {int(v) for v in _csv_values(args.exclude_issue)}
    required_labels_set = set(_csv_values(args.require_label))
    excluded_labels_set = set(_csv_values(args.exclude_label))
    if urns is None:
        selected_urns_set = {v.casefold() for v in _csv_values([args.urns])}
    else:
        selected_urns_set = {v.casefold() for v in urns}

    def _keep_others(item: dict) -> bool:
        n = item["number"]
        if n in excluded_issues_set:
            return False
        labels = set(item.get("labels") or [])
        # #24461 -- le LABEL `candidate-delivered` est DEJA dans le payload du
        # pool (une seule requete `gh issue list --json labels` pour tout le
        # pool) : l'exclure ici ne coute AUCUNE sonde par issue, la ou la
        # sonde de livraison en coute une et sature -- et quand le budget ou
        # le mur de temps est atteint, elle rend fail-OPEN et l'issue est
        # servie comme un grain neuf (mesure #24461 : 37 des 120 grains
        # servis portaient un marqueur vivant).
        #
        # L'exclusion vise les lanes HORS `DELIVERED_URN_LANES` (#15069) :
        # l'urne `delivered` -- et la lecture du label -- sont reservees au
        # coordinateur et a l'adjoint, qui decident de la fermeture.
        # `--include-delivered` reste l'echappatoire NOMMEE (son help dit
        # « typiquement pour une lane habilitee a fermer ») : il leve
        # l'exclusion comme il leve les exclusions par sonde.
        if (DELIVERED_LABEL in labels
                and not delivered_urn_allowed(getattr(args, "lane", None))
                and not getattr(args, "include_delivered", False)):
            if label_drops is not None:
                label_drops.append((item, _DELIVERED_LABEL_CAUSE))
            return False
        if required_labels_set and not required_labels_set.issubset(labels):
            return False
        if excluded_labels_set and excluded_labels_set.intersection(labels):
            return False
        if args.min_age_days and item.get("age", 0) < args.min_age_days:
            return False
        if args.max_age_days is not None and item.get("age", 0) > args.max_age_days:
            return False
        if args.min_idle_days and item.get("idle", 0) < args.min_idle_days:
            return False
        if args.max_idle_days is not None and item.get("idle", 0) > args.max_idle_days:
            return False
        urn = item.get("klass") or "grain"
        if urn not in selected_urns_set:
            return False
        return True

    kept = [it for it in admitted if _keep_others(it)]

    # #21067 tranche 1 -- le plafond de charge en vol, sur DEUX cles : l'item
    # servi (K=2) et sa famille, l'EPIC parent (K=4). Applique apres les
    # autres filtres pour que le rapport nomme une cause qui aurait
    # vraiment ete servie.
    cap = getattr(args, "epic_delivery_cap", 0) or 0
    family_cap = getattr(args, "epic_family_cap", None)
    if family_cap is None:
        family_cap = EPIC_FAMILY_DELIVERY_CAP_DEFAULT
    lane = getattr(args, "lane", None)
    kept_with_cap: list[dict] = []
    dropped_by_cap: list[tuple[dict, str]] = []
    for item in kept:
        cause = epic_lane_delivery_cause(item, epic_load, cap, lane,
                                          family_cap=family_cap)
        if cause:
            dropped_by_cap.append((item, cause))
        else:
            kept_with_cap.append(item)

    if kept and not kept_with_cap:
        # Le refus viderait le tapis pour cette lane : le garde s'auto-
        # suspend (fail-OPEN) plutot que de lui servir une famine.
        if notes is not None:
            notes.append(
                "PLAFOND SUSPENDU (#21067) : le refus de charge viderait le "
                "tapis pour cette lane -- garde auto-suspendu, le candidat "
                "est servi (un refus ne doit jamais produire un vide).")
        return kept

    if drops is not None:
        drops.extend(dropped_by_cap)
    return kept_with_cap


def resolve_belt_families(pool: list[dict], issue_to_family: dict | None,
                           series: dict | None, *,
                           measured: bool = True) -> dict:
    """Zone de chaque grain du tapis : resolue, comptee, et nommee si absente.

    La resolution de famille vivait dans `weight()` -- donc dans la voie
    PONDEREE. Le tapis (`--belt`) trie et retient sans passer par `weight()` :
    la zone restait absente de chaque pick, et le facteur de saturation (le
    seul endroit ou la polarite `consolidation` pese -- une zone saturee a
    besoin de son REMEDE, pas d'une instance de plus) ne jouait donc jamais
    en mode tapis.

    Mesure du 2026-11-07 (issue #25082, mesure 4) : `family` valait `null`
    sur 50 tirages sur 50, et le facteur de saturation etait inerte sur la
    totalite de la surface tiree.

    Cet instrument ne change AUCUN tirage : il resout et il compte. La
    repondersion qui consommera ces zones (points A et B de l'issue) est une
    autre PR ; celle-ci n'eprouve que la mesure, et elle la rend lisible.

    Trois etats sont distingues, parce que « zone nulle » veut dire trois
    choses differentes qu'il ne faut pas confondre :

    - **mesure faite, zone trouvee** : la zone est nommee ;
    - **mesure faite, zone absente** : le grain ne porte aucune zone
      (issue hors serie, ou zone jamais renommee dans le texte) ;
    - **mesure NON faite** : la saturation n'a pas ete mesuree (echec de
      l'organe amont). La zone est alors absente PARCE QUE RIEN n'a ete
      mesure -- pas parce que le grain n'en porte pas. Les deux se
      confondent dans un `null`, et cette confusion est exactement ce que la
      mesure 4 reprochait a l'organe.
    """
    families = tuple(series or ())
    resolved = 0
    for it in pool:
        fam = resolve_family(it, issue_to_family or {}, families, series or {})
        it["family"] = fam
        it["family_new_notebooks"] = (
            ((series or {}).get(fam) or {}).get("new_notebooks", 0)
            if fam else 0
        )
        if fam:
            resolved += 1
    total = len(pool)
    return {
        "measured": bool(measured),
        "resolved": resolved,
        "total": total,
        "ratio": round(resolved / total, 3) if total else None,
        "zones": sorted({it["family"] for it in pool if it.get("family")}),
    }


# --- #25082 A + B : recompense de fermeture et prior de consolidation -------
#
# Le mandat user du 2026-11-07 (session directe avec ai-01) : « Attention, je
# vois beaucoup de add qui ne repondent ni a la demande de prioriser les
# issues de consolidation, ni a celle de variete du picker sur le pool
# d'issues. L'objectif est de cloturer le max d'issues en les visitant de
# facon intelligente (bandit manchots?) ».
#
# A -- RECOMPENSE DE FERMETURE, BRAS = ZONE. Chaque zone (chemin de serie) est
# un bras ; le genre sert de repli quand la zone n'est pas resolue. Ce qui
# rapporte, c'est la FERMETURE de l'issue, pas la visite : une visite qui ne
# ferme rien ne rapporte rien. Fenetre : 14 jours. Le tirage est un echantillon
# de Thompson, theta ~ Beta(fermees + 1, visitees_sans_fermeture + 1).
#
# B -- PRIOR DE CONSOLIDATION, INDEPENDANT DE LA ZONE. Trois classes : le
# label `consolidation`, l'urne `delivered` (livree, non fermee : la plus
# proche de la fermeture), et les partitions d'audit `[Audit #17073]`.
#
# Contrainte du mandat (decision user du 12/10) : des POIDS SEULEMENT. Aucun
# refus de tirage, aucun plafond, aucun filtre nouveau. La repondersion change
# l'ORDRE de service ; l'admissibilite n'est pas touchee.

BANDIT_WINDOW_DAYS = 14
CONSOLIDATION_PRIOR = 3.0
DELIVERED_URN_PRIOR = 2.5
AUDIT_17073_PRIOR = 2.0
AUDIT_17073_MARKER = "[Audit #17073]"
#: Le seuil du veto de creation : au-dessus, le grain d'expansion (carnet
#: neuf) est d'autant plus streme que le pool s'en eloigne. Le veto dur
#: (`creation_budget.VETO_ACTIF`) est leve depuis le 12/11 ; ce seuil reste
#: le pivot de la ponderation douce, qui ne refuse jamais.
EXPANSION_VETO_THRESHOLD = 400
#: Plancher du poids d'expansion : un poids nul serait un REFUS, et le
#: mandat du 12/10 l'interdit.
EXPANSION_FACTOR_FLOOR = 0.25


def run_rng(args, now: dt.datetime | None = None) -> tuple[str, random.Random]:
    """La graine du tirage : (lane, heure UTC, reroll).

    Lanes differentes -> tirages differents ; meme lane dans l'heure ->
    tirage identique (idempotent). La fonction est **partagee** : la
    repondersion du tapis (#25082) tire ses echantillons de Thompson sur
    la MEME graine, mais depuis une INSTANCE distincte -- la voie ponderee
    garde ainsi son determinisme, qui ne doit pas dependre du fait que le
    tapis ait consomme des tirages avant elle.
    """
    moment = now or NOW
    seed_src = f"{args.lane}|{moment.strftime('%Y-%m-%dT%H')}|{args.reroll}"
    seed = int(hashlib.sha256(seed_src.encode()).hexdigest()[:16], 16)
    return seed_src, random.Random(seed)


def bandit_arm(item: dict) -> str:
    """Le bras d'un grain : sa zone (chemin de serie), sinon son genre.

    La zone est le bras naturel : c'est elle que la saturation de zone
    (`nb_new`) mesure deja. Le genre est le repli quand la zone n'est pas
    resolue -- un grain sans zone reste mesurable, il change de bras.
    """
    fam = item.get("family")
    if fam:
        return "zone:" + str(fam)
    genre = item.get("genre") or "inconnu"
    return "genre:" + str(genre)


def arm_outcomes(closed_arms: dict[str, int],
                  visited_arms: dict[str, int]) -> dict[str, tuple[int, int]]:
    """Chaque bras : (fermees, visitees sans fermeture)."""
    arms = set(closed_arms or {}) | set(visited_arms or {})
    return {arm: (int((closed_arms or {}).get(arm, 0)),
                  int((visited_arms or {}).get(arm, 0)))
            for arm in sorted(arms)}


def sample_arm_thetas(arms: dict[str, tuple[int, int]],
                      rng: random.Random) -> dict[str, float]:
    """theta ~ Beta(fermees + 1, visitees sans fermeture + 1) -- Thompson.

    Le prior Beta(1, 1) rend un bras sans donnee UNIFORME : il n'est ni
    favorise ni ecarte. C'est ce qui evite qu'une zone jamais mesuree
    herite du credit d'une zone qui ferme, et qu'une zone qui ne ferme pas
    soit ecartee sur une simple absence de donnee.
    """
    return {arm: rng.betavariate(closed + 1.0, visited + 1.0)
            for arm, (closed, visited) in arms.items()}


def consolidation_prior(item: dict) -> tuple[float, str]:
    """Le prior de consolidation d'un grain : (facteur, classe).

    Les classes sont CUMULABLES : un grain peut etre a la fois livre et
    porte du label de consolidation. Le facteur retenu est le plus fort, et
    la classe nommee est celle qui l'a porte -- le rapport dit donc pourquoi
    le grain est prioritaire.
    """
    factors: list[tuple[float, str]] = []
    if item.get("klass") == "delivered":
        factors.append((DELIVERED_URN_PRIOR, "delivered"))
    if AUDIT_17073_MARKER.lower() in (item.get("title") or "").lower():
        factors.append((AUDIT_17073_PRIOR, "audit_17073"))
    if is_consolidation(item):
        factors.append((CONSOLIDATION_PRIOR, "consolidation"))
    if not factors:
        return 1.0, ""
    return max(factors, key=lambda couple: couple[0])


def expansion_factor(open_count: int) -> float:
    """Le grain d'expansion se pondere par l'ecart du pool au seuil du veto.

    Sous le seuil, rien n'est penalise. Au-dessus, le grain d'expansion
    (carnet neuf) est d'autant plus streme que le pool s'en eloigne -- mais
    jamais annule : un poids nul serait un refus de tirage, et le mandat du
    12/10 l'interdit.
    """
    if open_count <= EXPANSION_VETO_THRESHOLD:
        return 1.0
    gap = ((open_count - EXPANSION_VETO_THRESHOLD)
           / float(EXPANSION_VETO_THRESHOLD))
    return max(EXPANSION_FACTOR_FLOOR, 1.0 - gap)


def belt_score(item: dict, thetas: dict[str, float], mean_theta: float,
               open_count: int) -> dict:
    """Le score de service d'un grain : un POT UNIQUE.

    `bucket = round(log2(rel) + log2(prior) + log2(expansion))` : le prior
    de consolidation pese en POTS (x3 ~ +1,6 pot, x2 = +1 pot), pas en rang
    lexicographique. Un rang dur (tout grain prioritaire devant tout grain
    neutre, quelle que soit la zone) vidait la tete de sa variete -- 45/50
    grains de tier 0 au rejeu du 07/11 : le mandat demande la consolidation
    ET la variete. Avec le pot unique, le grain de consolidation d'une zone
    sterile peut passer derriere un grain neutre d'une zone qui ferme
    nettement mieux : c'est le bandit qui fait son travail, et c'est voulu
    (#25082, revue du 07/11 -- « independante de la famille » voulait dire
    « ne depend pas de la resolution de zone pour agir », pas un rang dur).
    La consolidation DUE garde son garde-fou : `legacy[0]` en tete de cle,
    borne par CONSOLIDATION_LAG_H.

    Le bandit est un RELATIF : theta ramene a la moyenne des bras du pool,
    pour qu'une zone qui ferme bien soit devant la moyenne sans que le
    niveau absolu des poids deplace l'ensemble du tirage. La variete vient
    de l'echantillonnage de Thompson ; a pot egal, la ligne de temps tranche.
    """
    arm = bandit_arm(item)
    theta = float(thetas.get(arm, 0.0))
    rel = (theta / mean_theta) if mean_theta and mean_theta > 0 else 1.0
    prior, classe = consolidation_prior(item)
    expansion = expansion_factor(open_count)
    mult = expansion if item.get("polarity") == EXPANSION else 1.0
    bucket = int(round(math.log2(max(rel, 1e-6))
                       + math.log2(max(prior, 1e-6))
                       + math.log2(max(mult, 1e-6))))
    return {"arm": arm, "theta": round(theta, 4), "rel": round(rel, 4),
            "prior": prior, "classe": classe, "expansion": mult,
            "bucket": bucket,
            "score": round(max(rel, 1e-6) * prior * mult, 4)}


def belt_weight_key(it: dict, detail: dict, *, now=None) -> tuple:
    """La cle de tri ponderee du tapis.

    La CLASSE et le RANG du tapis d'abord (le grain borne avant le
    conteneur dans la classe des consolidations dues -- `legacy[0]`, le
    garde-fou de fraicheur #22500), puis le POT UNIQUE (bandit + prior +
    expansion, cf. `belt_score`), puis la ligne de temps.

    Le pot est un entier de log2 : un ecart d'un pot vaut un doublement de
    poids, et la LIGNE DE TEMPS reste decisive entre deux grains de meme
    pot (le moins visite d'abord).

    C'est ce qui rend la repondersion lisible : le tapis ne se met pas a
    tirer au hasard, il se met a peser, et le temps tranche les ex aequo.
    """
    moment = now or NOW
    legacy = belt_sort_key(it, now=moment)
    bucket = int((detail or {}).get("bucket", 0))
    return (legacy[0], legacy[1], -bucket, legacy[2], legacy[3])


def fetch_closed_issues(window_days: int = BANDIT_WINDOW_DAYS, *,
                         now: dt.datetime | None = None,
                         limit: int = 400) -> tuple[list[dict], str | None]:
    """Les issues FERMEES de la fenetre : la recompense du bandit.

    Une erreur de lecture rend `(liste vide, cause)`. L'appelant doit alors
    dire que la recompense n'a pas ete MESUREE -- jamais laisser un zero
    d'absence de mesure se lire comme un zero de fermeture.
    """
    moment = now or NOW
    start = (moment - dt.timedelta(days=window_days)).date().isoformat()
    cmd = ["gh", "issue", "list", "--repo", REPO, "--state", "closed",
           "--search", f"closed:>={start}", "--limit", str(limit),
           "--json", "number,title,body,labels"]
    try:
        res = _run_bounded(cmd, timeout=90)
    except (subprocess.TimeoutExpired, OSError) as exc:  # noqa: BLE001
        return [], f"lecture des issues fermees impossible : {exc}"
    if res.returncode != 0:
        return [], ((res.stderr or "").strip()[:200]
                    or "gh issue list (fermees) a echoue")
    try:
        data = json.loads(res.stdout or "[]")
    except (json.JSONDecodeError, TypeError):
        return [], "reponse illisible de gh issue list (fermees)"
    if not isinstance(data, list):
        return [], "reponse inattendue de gh issue list (fermees)"
    return data, None


def _arm_of_issue(issue: dict, issue_to_family: dict | None,
                  families, zones=None) -> str:
    """Le bras d'une issue qui n'est plus dans le pool (fermee).

    Les labels sont normalises en NOMS avant d'etre lus : `gh issue list`
    rend des objets `{name, ...}`, la ou le pool du picker porte des
    chaines. `infer_genre` concatene les labels -- un objet la fait
    echouer, et l'echec tuait le tirage entier sur une issue fermee sans
    zone (mesure du 07/11, premier rejeu du bandit).
    """
    fam = resolve_family(issue, issue_to_family or {}, tuple(families or ()),
                         zones)
    if fam:
        return "zone:" + str(fam)
    labels = issue.get("labels") or []
    names = [lab.get("name") if isinstance(lab, dict) else str(lab)
             for lab in labels]
    genre = infer_genre(issue.get("title") or "", names)
    return "genre:" + (genre or "inconnu")


def arm_outcomes_from_pool(pool: list[dict], closed_issues: list[dict],
                            merged_prs: list[dict], *, series=None,
                            issue_to_family=None, zones=None,
                            now=None) -> dict[str, tuple[int, int]]:
    """Les recompenses et les echecs, par bras.

    Une issue FERMEE de la fenetre est la recompense du bras qui la
    portait. Une issue ENCORE OUVERTE, mais citee par une PR mergee de la
    fenetre, est un echec de ce bras : la visite n'a pas produit la
    fermeture.

    Les visites sont lues dans le corpus des PRs MERGEES, avec la meme
    definition de « declare servir » que partout ailleurs dans le depot
    (`cited_issues`) : une renvoi de contexte n'est pas une visite.
    """
    moment = now or NOW
    families = tuple(series or ())
    closed_arms: dict[str, int] = {}
    visited_arms: dict[str, int] = {}
    for issue in closed_issues or []:
        arm = _arm_of_issue(issue, issue_to_family, families, zones)
        closed_arms[arm] = closed_arms.get(arm, 0) + 1
    open_by_number = {int(it["number"]): it for it in (pool or [])
                      if it.get("number")}
    for pr in merged_prs or []:
        for num in cited_issues(pr):
            it = open_by_number.get(int(num))
            if it is None:
                continue
            arm = bandit_arm(it)
            visited_arms[arm] = visited_arms.get(arm, 0) + 1
    return arm_outcomes(closed_arms, visited_arms)


def belt_order_composition(items: list[dict]) -> dict:
    """La composition d'une tete de file : ce que le tapis va servir.

    Les trois classes du prior de consolidation sont comptees, et leur
    somme donne le taux de « grains prioritaires » -- c'est la mesure que
    l'acceptance 2 de #25082 lit (au moins 15 % des 50 tirages en
    `consolidation` ou `delivered`). Le nombre de BRAS distincts dit la
    variete servie : une tete mono-bras est le symptome du rang dur que la
    revue du 07/11 a retire (45/50 grains de tier 0).
    """
    total = len(items)
    consolidation = sum(1 for it in items if is_consolidation(it))
    delivered = sum(1 for it in items if it.get("klass") == "delivered")
    q170 = sum(1 for it in items
               if AUDIT_17073_MARKER.lower() in (it.get("title") or "").lower())
    priority = consolidation + delivered
    return {"total": total, "consolidation": consolidation,
            "delivered": delivered, "audit_17073": q170,
            "priority": priority,
            "ratio": round(priority / total, 3) if total else None,
            "arms": len({bandit_arm(it) for it in items}) if total else 0}


# Rotation des tetes mortes (mandat user 2026-11-11 : « Les workers ne doivent
# plus etre bloques, et le tapis doit servir toutes les issues »). Mesure du
# 11/11 sur le journal de tirage d'ai-01 : en 24 h, la lane worker
# `myia-ai-01:CoursIA-2` a tire 43 fois le tapis, et s'est vu servir #21310
# 15 fois, #18258 et #25497 9 fois, #13737 8 fois. Le tapis trie par derniere
# visite ; une issue sautee (barriere de lane, EPIC sans sous-grain libre,
# origami non servable) n'est PAS une visite, elle reste donc en tete et
# chaque tirage de la lane la lui ressert. La rotation lit le journal de la
# MACHINE (le seul registre des propositions deja faites a la lane) : une
# issue servie a la lane au moins `draws` fois en `hours` heures, sans visite
# depuis le premier de ces services, passe en QUEUE pour cette lane. Les
# autres lanes la voient toujours en tete ; la lane la retrouve quand la
# fenetre du journal l'a oubliee. Un service compte une fois par tranche de
# `min_gap_min` minutes : une lane qui retire le tapis dans le meme cycle ne
# se fabrique pas de tete morte.
DEAD_HEAD_HOURS = 24.0
DEAD_HEAD_DRAWS = 2
DEAD_HEAD_MIN_GAP_MIN = 30.0


def _journal_ts(ts: str) -> dt.datetime | None:
    try:
        return dt.datetime.strptime(ts, "%Y-%m-%dT%H:%M:%SZ").replace(
            tzinfo=dt.timezone.utc)
    except (TypeError, ValueError):
        return None


def belt_dead_heads(pool: list[dict], records, *, lane: str, now: dt.datetime,
                    hours: float = DEAD_HEAD_HOURS,
                    draws: int = DEAD_HEAD_DRAWS,
                    min_gap_min: float = DEAD_HEAD_MIN_GAP_MIN) -> list[dict]:
    """Issues du pool deja servies a `lane` sans avoir ete visitees depuis.

    Pure : `records` est la liste des `TirageRecord` du journal (ou tout objet
    portant `lane`, `mode`, `ts`, `candidates`). Rend, dans l'ordre du pool,
    `{"number", "served", "first_served"}` pour chaque issue servie au moins
    `draws` fois (services espaces d'au moins `min_gap_min` minutes) dans les
    `hours` dernieres heures, et dont la derniere visite (`belt_visit_stamp`)
    est anterieure au premier de ces services.
    """
    if draws <= 0 or hours <= 0:
        return []
    cutoff = now - dt.timedelta(hours=hours)
    gap = dt.timedelta(minutes=max(0.0, min_gap_min))
    served: dict[int, list[dt.datetime]] = {}
    for rec in records:
        if getattr(rec, "lane", None) != lane or getattr(rec, "mode", None) != "belt":
            continue
        ts = _journal_ts(getattr(rec, "ts", ""))
        if ts is None or ts < cutoff or ts > now:
            continue
        for n in getattr(rec, "candidates", None) or []:
            try:
                served.setdefault(int(n), []).append(ts)
            except (TypeError, ValueError):
                continue
    if not served:
        return []
    out = []
    for it in pool:
        try:
            n = int(it.get("number"))
        except (TypeError, ValueError):
            continue
        stamps = served.get(n)
        if not stamps:
            continue
        visit = _journal_ts(belt_visit_stamp(it) or "")
        if visit is None and belt_visit_stamp(it):
            # Une visite illisible n'est pas une absence de visite : on ne
            # deplace pas ce qu'on ne sait pas dater.
            continue
        kept = sorted(t for t in stamps if visit is None or t > visit)
        counted: list[dt.datetime] = []
        for t in kept:
            if not counted or t - counted[-1] >= gap:
                counted.append(t)
        if len(counted) >= draws:
            out.append({"number": n, "served": len(counted),
                        "first_served": counted[0].strftime("%Y-%m-%dT%H:%M:%SZ")})
    return out


def rotate_dead_heads(pool: list[dict], dead_numbers) -> int:
    """Deplace en queue, en place et sans perturber l'ordre relatif, les items
    dont le numero est dans `dead_numbers`. Rend le nombre d'items deplaces."""
    dead = {int(n) for n in dead_numbers}
    if not dead:
        return 0

    def _is_dead(it: dict) -> bool:
        try:
            return int(it.get("number")) in dead
        except (TypeError, ValueError):
            return False

    head = [it for it in pool if not _is_dead(it)]
    tail = [it for it in pool if _is_dead(it)]
    pool[:] = head + tail
    return len(tail)


def apply_belt_weights(pool: list[dict], *, rng: random.Random,
                       merged_prs: list[dict] | None = None,
                       open_count: int = 0, series=None,
                       issue_to_family=None, zones=None,
                       now=None, closed_issues: list[dict] | None = None,
                       closed_error: str | None = None,
                       head: int = 0) -> dict:
    """La repondersion du tapis : des poids, jamais un refus.

    Renvoie la mesure ET reordonne le pool en place. L'admissibilite (les
    filtres, les urnes, les plafonds de charge) n'est pas touchee : seule
    la FILE de service change.

    Si les recompenses de fermeture n'ont pas pu etre lues, la repondersion
    est NON MESUREE : le prior de consolidation, qui ne depend d'aucune
    lecture reseau, s'applique quand meme, et le bandit ne joue pas.
    """
    moment = now or NOW
    if closed_issues is None and closed_error is None:
        closed_issues, closed_error = fetch_closed_issues(
            BANDIT_WINDOW_DAYS, now=moment)
    families = tuple(series or ())
    pool_arms = sorted({bandit_arm(it) for it in pool or []})
    if closed_error is None:
        outcomes = arm_outcomes_from_pool(
            pool, closed_issues or [], merged_prs or [], series=series,
            issue_to_family=issue_to_family, zones=zones, now=moment)
    else:
        outcomes = {}
    thetas: dict[str, float] = {}
    for arm in pool_arms:
        closed_n, visited_n = outcomes.get(arm, (0, 0))
        thetas[arm] = rng.betavariate(closed_n + 1.0, visited_n + 1.0)
    mean_theta = (sum(thetas.values()) / len(thetas)) if thetas else 0.0
    scores: dict[int, dict] = {}
    classes = {"consolidation": 0, "delivered": 0, "audit_17073": 0}
    for it in pool or []:
        detail = belt_score(it, thetas, mean_theta, open_count)
        scores[int(it["number"])] = detail
        it["bandit_arm"] = detail["arm"]
        it["belt_score"] = detail["score"]
        it["belt_score_class"] = detail["classe"]
        if detail["classe"] in classes:
            classes[detail["classe"]] += 1
    # L'AVANT : la file telle que le tapis la servait, sans repondersion.
    legacy_head = list(pool or [])[:head] if head else []
    pool.sort(key=lambda it: belt_weight_key(
        it, scores.get(int(it["number"]), {}), now=moment))
    weighted_head = list(pool or [])[:head] if head else []
    return {
        "measured": closed_error is None,
        "error": closed_error,
        "arms": len(pool_arms),
        "scored": len(pool or []),
        "mean_theta": round(mean_theta, 4) if mean_theta else None,
        "outcomes": {arm: list(pair) for arm, pair in outcomes.items()},
        "classes": classes,
        "open_count": open_count,
        "legacy_head": belt_order_composition(legacy_head),
        "weighted_head": belt_order_composition(weighted_head),
    }


BELT_REPLAY_SCHEMA = "coursia-belt-replay-input-v1"
BELT_REPLAY_MAX_AGE_SECONDS = 1800
BELT_REPLAY_MIN_FAMILY_RATIO = 0.80


class BeltReplayError(ValueError):
    """L'instantane ne contient pas les donnees necessaires au rejeu."""


#: Perimetre de l'empreinte qui scelle un export de rejeu. Le mot du scope
#: entre dans le digest : un export d'une autre version du contrat ne peut pas
#: passer pour celui-ci.
BELT_REPLAY_FINGERPRINT_SCOPE = "belt-replay-export/v1"


def belt_replay_fingerprint(payload: dict) -> str:
    """Empreinte sha256 du contenu canonique d'un export de rejeu.

    **Ce qu'elle prouve** : que le fichier n'a pas ete modifie entre son
    ecriture et sa relecture (integrite). Les quatre attaques mesurees par la
    revue Hermes 5830473523 -- `seed_source` trafique, titre de pool edite,
    corpus `merged_prs` fabrique, `open_count` gonfle -- modifient le contenu
    de l'export et echouent donc sur cette empreinte.

    **Ce qu'elle ne prouve pas** : l'authenticite face a un forger qui
    recalcule l'empreinte apres avoir bidouille le contenu. Une empreinte
    auto-portee scelle l'integrite, pas l'origine ; l'authenticite exigerait une
    cle de signature ou un temoin externe (un tiers qui consigne le digest).
    Ce qui est mesurable ici -- et qui est mesure -- c'est l'integrite.
    """
    body = {key: value for key, value in payload.items()
            if key != "fingerprint"}
    canonical = json.dumps(body, sort_keys=True, ensure_ascii=False,
                           separators=(",", ":"))
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return f"{BELT_REPLAY_FINGERPRINT_SCOPE}:{digest}"


def seal_belt_replay_input(payload: dict) -> dict:
    """Pose l'empreinte d'un export de rejeu (copie, entree non modifiee)."""
    sealed = copy.deepcopy(payload)
    sealed["fingerprint"] = {
        "algorithm": "sha256",
        "scope": BELT_REPLAY_FINGERPRINT_SCOPE,
        "digest": belt_replay_fingerprint(sealed),
    }
    return sealed


def validate_belt_replay_input(payload: dict, replay_at: str) -> dict:
    """Valide toutes les preuves d'entree avant de consommer la moindre graine.

    Le fichier est un export du tapis live. Sa provenance de transport reste
    celle de ``coordination.gh_snapshot`` ; les verdicts claims et les familles
    sont les donnees preparees par le producteur, pas des conclusions recalculees
    depuis le tail de commentaires d'une issue.
    """
    if not isinstance(payload, dict) or payload.get("schema") != BELT_REPLAY_SCHEMA:
        raise BeltReplayError("schema de rejeu absent ou inconnu")
    source = payload.get("source")
    if not isinstance(source, dict):
        raise BeltReplayError("provenance d'instantane malformee")
    if not isinstance(replay_at, str):
        raise BeltReplayError("date de capture invalide")
    try:
        moment = dt.datetime.fromisoformat(replay_at.replace("Z", "+00:00"))
        exported = dt.datetime.fromisoformat(
            str(source["computed_at"]).replace("Z", "+00:00"))
        refreshed = dt.datetime.fromisoformat(
            str(source["gh_snapshot_refreshed_at"]).replace(
                "Z", "+00:00"))
        draw_at = dt.datetime.fromisoformat(
            str(payload["draw_at"]).replace("Z", "+00:00"))
    except (KeyError, TypeError, ValueError) as exc:
        raise BeltReplayError("date ou provenance d'instantane illisible") from exc
    if (moment.tzinfo is None or exported.tzinfo is None
            or refreshed.tzinfo is None or draw_at.tzinfo is None
            or moment.utcoffset() != dt.timedelta(0)
            or exported.utcoffset() != dt.timedelta(0)
            or refreshed.utcoffset() != dt.timedelta(0)
            or draw_at.utcoffset() != dt.timedelta(0)):
        raise BeltReplayError("les dates du rejeu doivent etre en UTC")
    if moment != exported:
        raise BeltReplayError("--belt-replay-at doit etre la date exacte de l'export")
    if draw_at > moment:
        raise BeltReplayError("horloge du tirage posterieure a la capture")
    if payload.get("repo") != REPO or source.get("repo") != REPO:
        raise BeltReplayError("depot de l'export different du depot courant")
    if source.get("gh_snapshot_version") != 1:
        raise BeltReplayError("version gh_snapshot absente ou incompatible")
    if source.get("transport") != \
            "scripts/coordination/gh_snapshot.py":
        raise BeltReplayError("transport source absent ou incompatible")
    age = (moment - refreshed).total_seconds()
    if age < 0 or age > BELT_REPLAY_MAX_AGE_SECONDS:
        raise BeltReplayError("instantane gh_snapshot perime a la date du rejeu")

    pool = payload.get("pool")
    if not isinstance(pool, list) or not pool:
        raise BeltReplayError("pool exporte absent ou vide")
    numbers = [it.get("number") for it in pool if isinstance(it, dict)]
    if len(numbers) != len(pool) or any(not isinstance(n, int) for n in numbers):
        raise BeltReplayError("pool exporte malforme")
    if len(set(numbers)) != len(numbers):
        raise BeltReplayError("numero duplique dans le pool")
    for item in pool:
        if (not isinstance(item.get("title"), str)
                or not isinstance(item.get("labels"), list)
                or not isinstance(item.get("klass"), str)
                or item.get("family") is not None
                and not isinstance(item.get("family"), str)):
            raise BeltReplayError("champs de candidat incomplets")

    signal = payload.get("family_signal")
    if not isinstance(signal, dict) or signal.get("measured") is not True:
        raise BeltReplayError("mesure de familles absente")
    resolved = sum(1 for it in pool if it.get("family"))
    ratio = resolved / len(pool)
    if signal.get("total") != len(pool) or signal.get("resolved") != resolved:
        raise BeltReplayError("mesure de familles incoherente avec le pool")
    if signal.get("ratio") != round(resolved / len(pool), 3):
        raise BeltReplayError("ratio de familles incoherent avec le pool")
    if ratio < BELT_REPLAY_MIN_FAMILY_RATIO:
        raise BeltReplayError(
            f"couverture des familles insuffisante pour le rejeu ({ratio:.1%})")

    window = payload.get("claim_window")
    claim_payloads = payload.get("claim_payloads")
    stamps = source.get("claim_comment_stamps")
    if (not isinstance(window, list) or not window
            or not isinstance(claim_payloads, dict)):
        raise BeltReplayError("fenetre ou payloads de claims absents")
    if len(set(window)) != len(window) or set(window) != set(numbers):
        raise BeltReplayError("fenetre de claims incoherente avec le pool")
    claim_keys = {str(n) for n in numbers}
    if set(claim_payloads) != claim_keys:
        raise BeltReplayError("payload de commentaire manquant ou hors pool")
    if not isinstance(stamps, dict) or set(stamps) != claim_keys:
        raise BeltReplayError("horodatage de commentaire manquant pour un claim")
    for key in claim_keys:
        stamp = stamps.get(key)
        if (isinstance(stamp, bool) or not isinstance(stamp, (int, float))
                or not math.isfinite(float(stamp))):
            raise BeltReplayError(f"horodatage de claim invalide pour #{key}")
        stamp_age = moment.timestamp() - float(stamp)
        if stamp_age < 0 or stamp_age > BELT_REPLAY_MAX_AGE_SECONDS:
            raise BeltReplayError(f"claim perime pour #{key}")
        comments = claim_payloads.get(key)
        if not isinstance(comments, list):
            raise BeltReplayError(f"payload de commentaires invalide pour #{key}")
        if any(not isinstance(comment, dict)
               or not isinstance(comment.get("body"), str)
               or not isinstance(comment.get("createdAt"), str)
               for comment in comments):
            raise BeltReplayError(f"commentaire incomplet pour #{key}")

    if not isinstance(payload.get("series"), dict):
        raise BeltReplayError("donnees de series absentes")
    if not isinstance(payload.get("issue_to_family"), dict):
        raise BeltReplayError("correspondance issue-famille absente")
    try:
        for key in payload["issue_to_family"]:
            int(key)
    except (TypeError, ValueError) as exc:
        raise BeltReplayError("cle issue-famille invalide") from exc
    if not isinstance(payload.get("merged_prs"), list):
        raise BeltReplayError("corpus de PR fusionnees absent")
    if not isinstance(payload.get("closed_issues"), list):
        raise BeltReplayError("corpus d'issues fermees absent")
    if not isinstance(payload.get("closed_error"), (str, type(None))):
        raise BeltReplayError("etat du corpus de fermetures invalide")
    if not isinstance(payload.get("seed_source"), str) or not payload["seed_source"]:
        raise BeltReplayError("graine de production absente")
    if (isinstance(payload.get("open_count"), bool)
            or not isinstance(payload.get("open_count"), int)
            or payload["open_count"] < len(pool)):
        raise BeltReplayError("taille du pool ouvert invalide")
    if (any(not isinstance(item, dict) for item in payload["merged_prs"])
            or any(not isinstance(item, dict) for item in payload["closed_issues"])):
        raise BeltReplayError("corpus bandit malforme")
    # #25082 (revue Hermes 5830473523) : le validateur ne verifiait que la
    # COHERENCE interne, pas l'INTEGRITE du fichier -- un export bidouille
    # passait. L'empreinte scelle le contenu : elle est verifiee en DERNIER,
    # pour que chaque message de refus specifique reste prioritaire, et avant
    # toute consommation du tirage.
    fingerprint = payload.get("fingerprint")
    if not isinstance(fingerprint, dict):
        raise BeltReplayError("empreinte de l'export absente : rejeu refuse")
    if (fingerprint.get("algorithm") != "sha256"
            or fingerprint.get("scope") != BELT_REPLAY_FINGERPRINT_SCOPE
            or fingerprint.get("digest") != belt_replay_fingerprint(payload)):
        raise BeltReplayError(
            "empreinte de l'export invalide : le contenu de l'export a ete modifie")
    return {"moment": draw_at, "capture_at": moment, "pool": pool, "ratio": ratio,
            "claim_window": window, "claim_payloads": claim_payloads}


def replay_belt_weights(payload: dict, replay_at: str, *, head: int = 50) -> dict:
    """Rejoue le classement avec la fonction de poids appelee en production."""
    validated = validate_belt_replay_input(payload, replay_at)
    seed = int(hashlib.sha256(payload["seed_source"].encode()).hexdigest()[:16], 16)
    pool = copy.deepcopy(validated["pool"])
    signal = apply_belt_weights(
        pool, rng=random.Random(seed), merged_prs=payload["merged_prs"],
        closed_issues=payload["closed_issues"],
        closed_error=payload["closed_error"],
        open_count=int(payload["open_count"]), series=payload["series"],
        issue_to_family={int(k): v for k, v in payload["issue_to_family"].items()},
        zones=payload["series"], now=validated["moment"], head=head,
    )
    return {
        "mode": "simulation-rejeu-ordre",
        "service_effectif": False,
        "limite": "simulation du classement; aucun grain n'est claim ou servi",
        "source": copy.deepcopy(payload["source"]),
        "replay_at": replay_at,
        "seed_source": payload["seed_source"],
        "family_coverage": {
            "resolved": signal["scored"] - sum(
                1 for it in pool if not it.get("family")),
            "total": signal["scored"],
            "ratio": round(validated["ratio"], 3),
        },
        "claim_payloads": len(validated["claim_payloads"]),
        "fingerprint": copy.deepcopy(payload.get("fingerprint")),
        "weighted_head": signal["weighted_head"],
        "picks": [{"number": it["number"], "title": it["title"],
                   "klass": it["klass"], "family": it.get("family"),
                   "belt_score_class": it.get("belt_score_class")}
                  for it in pool[:head]],
        "bandit_measured": signal["measured"],
        "bandit_error": signal["error"],
    }


def write_belt_replay_input(path: str | pathlib.Path, payload: dict) -> pathlib.Path:
    """Ecrit hors depot un export prepare par le tapis live."""
    target = pathlib.Path(path).expanduser().resolve()
    repo_root = pathlib.Path(__file__).resolve().parents[1]
    if target == repo_root or repo_root in target.parents:
        raise BeltReplayError("export de rejeu interdit dans le depot Git")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
                      encoding="utf-8")
    return target


def build_belt_replay_input(*, pool: list[dict], family_signal: dict,
                            series: dict, issue_to_family: dict,
                            merged_prs: list[dict], closed_issues: list[dict],
                            closed_error: str | None, open_count: int,
                            seed_source: str, snapshot: dict,
                            computed_at: dt.datetime,
                            captured_at: dt.datetime | None = None) -> dict:
    """Prepare un export à partir de l'instantané canonique déjà chargé."""
    gh_snapshot = _gh_snapshot_module()
    numbers = [int(item["number"]) for item in pool]
    if not gh_snapshot.serves(snapshot, numbers):
        raise BeltReplayError(
            "gh_snapshot ne sert pas des commentaires frais pour tout le pool")
    meta = snapshot.get("meta") or {}
    comments = snapshot.get("comments") or {}
    stamps = meta.get("comment_stamps") or {}
    claim_payloads = {}
    for number in numbers:
        key = str(number)
        payload = comments.get(key, comments.get(number))
        if not isinstance(payload, list):
            raise BeltReplayError(f"commentaires canoniques absents pour #{number}")
        claim_payloads[key] = payload
    computed_iso = computed_at.astimezone(dt.timezone.utc).isoformat().replace(
        "+00:00", "Z")
    capture_iso = ((captured_at or dt.datetime.now(dt.timezone.utc))
                   .astimezone(dt.timezone.utc)
                   .isoformat(timespec="microseconds")
                   .replace("+00:00", "Z"))
    replay_input = {
        "schema": BELT_REPLAY_SCHEMA,
        "repo": REPO,
        "draw_at": computed_iso,
        "source": {
            "transport": "scripts/coordination/gh_snapshot.py",
            "repo": meta.get("repo"),
            "gh_snapshot_version": meta.get("version"),
            "gh_snapshot_refreshed_at": meta.get("refreshed_at"),
            "computed_at": capture_iso,
            "claim_comment_stamps": {
                str(n): stamps.get(str(n), stamps.get(n)) for n in numbers
            },
        },
        "pool": copy.deepcopy(pool),
        "claim_window": numbers,
        "claim_payloads": claim_payloads,
        "family_signal": copy.deepcopy(family_signal),
        "series": copy.deepcopy(series),
        "issue_to_family": {str(k): v for k, v in issue_to_family.items()},
        "merged_prs": copy.deepcopy(merged_prs),
        "closed_issues": copy.deepcopy(closed_issues),
        "closed_error": closed_error,
        "open_count": int(open_count),
        "seed_source": seed_source,
    }
    # L'export est scelle par une empreinte sha256 de son contenu canonique
    # (revue Hermes 5830473523) : le rejeu refuse un fichier modifie, et refuse
    # un export sans empreinte (fail-CLOSED, pas d'export ancien non scelle).
    replay_input = seal_belt_replay_input(replay_input)
    validate_belt_replay_input(replay_input, capture_iso)
    return replay_input


def draw_belt(
    admitted: list[dict],
    args,
    *,
    epic_load: dict[int, int] | None = None,
    drops: list[tuple[dict, str]] | None = None,
    notes: list[str] | None = None,
) -> list[dict]:
    """Mode --belt : trie le pool admissible et tire `args.grains` candidats.

    Cout : 0 requete `gh` supplementaire. Les dates de derniere livraison
    sont deja patchees sur les items (`last_delivery_stamp`) par la phase
    du fetch_pool. Le tri est en memoire, O(N log N) sur N <= ~1k.

    Applique dans l'ordre :
    1. exclusions explicites (`args.exclude_issue`)
    2. labels requis / exclus
    3. bornes d'age / idle
    4. urnes (memes que la voie ponderee)
    5. plafond de livraisons EPIC (#21067), quand la mesure est fournie

    Les claims tenes par une autre lane ne sont pas elimines ici -- c'est
    le caller (`main`) qui les passe par `check_claims` sur la fenetre et
    retire les tenus. La fonction double : le modele du tapis roulant est
    deterministe, et le check de claims doit toujours regarder le reel,
    jamais d'abord un re-cache local.

    La file ne refuse JAMAIS (cf issue #18832) : le tapis prend la releve
    quand la voie ponderee rendrait vide ou biaise vers le recent. Un DWELL
    ou un avis de zone ne vide pas la sortie : il figure en rappel dans la
    banniere texte, pas dans le predicat de selection.

    `epic_load` / `drops` : transmis a `belt_filter` pour que ce point
    d'entree ne puisse pas contourner le plafond #21067. Aucun appelant ne
    l'utilise aujourd'hui (mesure du 2026-10-29 : `draw_belt` n'est appele
    nulle part hors d'un docstring de test) ; les parametres existent pour
    que le prochain le fasse sans rouvrir le trou.
    """
    filtered = belt_filter(admitted, args, epic_load=epic_load,
                           drops=drops, notes=notes)
    filtered.sort(key=belt_sort_key)
    # #21436 : tri AVANT slice -- la tete du tri (le grain le plus ripe)
    # reste dans le slice quel que soit N >= 1. max(1, ...) aligne ce
    # chemin sur le board-consumer (l.11735) : --grains 0 ou negatif ne
    # doit jamais vider la sortie ni tronquer le bout de liste.
    return filtered[:max(1, args.grains)]


def _origami_parking_state(pool: list[dict]) -> tuple[dict[int, str], dict]:
    """Verdicts de parcage des EPICs Origami dont le pli suivant n'est pas deplie (#24373).

    Rend ``(parked, state)`` : ``parked`` mappe le numero d'un EPIC parque a
    la raison de son parcage ; ``state`` porte la mesure brute (pour le JSON
    et le tableau du coordinateur).

    **Fail-OPEN.** Module absent, mesure en echec, aucune mesure : rien
    n'est parque, et ``state`` nomme l'echec. Un parcage applique sur une
    absence de mesure supprimerait un grain du tapis -- le pire des deux
    sens.

    La lecture de « pli livre » passe par le corpus de PRs mergees que le
    tapis a deja paye (``last_delivery_stamp`` du pool) : **zero appel
    reseau** pour la livraison. L'organe ne fait que la recherche des
    sous-issues et la lecture des commentaires (deux appels).
    """
    state: dict = {"active": False, "measured": False, "parked": [],
                   "reason": "module indisponible"}
    if origami_parking is None:
        return {}, state
    by_number = {int(it["number"]): it for it in pool}

    def _delivered(number: int) -> bool:
        # Le pool est la liste des issues OUVERTES : une sous-issue ouverte
        # s'y trouve, avec son stamp de livraison s'il y en a une. Pas de
        # stamp = pas de livraison tracee dans le corpus (fenetre de 90 j).
        return bool((by_number.get(int(number)) or {}).get("last_delivery_stamp"))

    try:
        verdicts = origami_parking.measure(pool, delivered_probe=_delivered)
    except Exception as exc:  # noqa: BLE001 - un garde ne doit pas casser le tirage
        state["reason"] = f"mesure en echec ({type(exc).__name__})"
        return {}, state
    parked = {int(v["epic"]): v.get("reason") or ""
              for v in verdicts if v.get("parked")}
    state.update({
        "active": True,
        "measured": True,
        "epics": len(verdicts),
        "parked": sorted(parked),
        "details": [{"epic": int(v["epic"]), "parked": bool(v.get("parked")),
                     "reason": v.get("reason"),
                     "next_pli": v.get("next_pli"),
                     "title": v.get("title")}
                    for v in verdicts],
        "reason": "mesure faite",
    })
    return parked, state


def belt_report_metrics(
    pool: list[dict],
    closed_7d: int | None,
) -> tuple[float | None, int | None, int]:
    """Mode --belt --report : deux nombres, point.

    1. `min_gap_days` : ecart (en jours) depuis la visite la MOINS recente
       parmi les issues ouvertes -- jamais-servies incluses a leur date de
       creation. La spec #18832 demande **une seule ligne de temps** :
       derniere PR mergee qui cite l'issue, sinon date de creation. C'est
       le MIN, pas le max (le max valait la livraison la plus fraiche,
       d'ou `0.0 j` dans le body initial, ce qui ne dit rien).
       `None` si le pool est vide.
    2. `closed_7d` : nombre d'issues fermees sur 7 j (compteur externe,
       fourni par le caller -- `last_delivery_per_issue` ne lit que les
       merges cites).

    Rend le triplet `(min_gap_days, closed_7d, sample_size)`. Le rendu
    console vit dans `print_belt_report`.
    """
    if not pool:
        return None, closed_7d, 0
    candidate_stamps: list[dt.datetime] = []
    for it in pool:
        stamp = it.get("last_delivery_stamp")
        if stamp:
            candidate_stamps.append(
                dt.datetime.fromisoformat(stamp.replace("Z", "+00:00"))
            )
            continue
        # Jamais servie : la date de creation tient lieu de derniere visite.
        created = it.get("created_at")
        if created:
            candidate_stamps.append(
                dt.datetime.fromisoformat(created.replace("Z", "+00:00"))
            )
    if not candidate_stamps:
        return None, closed_7d, len(pool)
    # La spec demande la visite la moins recente = MIN.
    min_stamp = min(candidate_stamps)
    min_gap_days = round((NOW - min_stamp).total_seconds() / 86400.0, 2)
    return min_gap_days, closed_7d, len(pool)


def print_belt_report(metrics: tuple[float | None, int | None, int],
                      elapsed_s: float | None = None) -> None:
    """Sortie texte de `--belt --report` (cf #18832 acceptance).

    #22500 -- troisieme nombre : la duree reelle d'une passe complete du
    tapis (lecture du pool incluse). Le user raisonne en « une passe ≈ une
    semaine » : sans cette duree, personne ne peut dire si les frequences
    tenues par l'organe sont atteignables. `None` = non mesuree, et on
    l'ecrit plutot que d'afficher un zero.
    """
    min_gap, closed_7d, sample = metrics
    print(f"belt --report : ecart_min_depuis_derniere_visite = "
          f"{min_gap} j (sur {sample} issues avec livraison)")
    # `closed_7d` peut etre None (non mesure) : on imprime alors "non mesure"
    # au lieu d'inventer un 0 par `or 0` -- un compteur absent ne vaut pas
    # un compteur nul, cf le deuxieme des deux nombres demandes par #18832.
    if closed_7d is None:
        closed_str = "non mesure (compteur externe a fournir)"
    else:
        closed_str = str(closed_7d)
    print(f"belt --report : issues fermees sur 7 j = {closed_str}")
    duree = ("non mesuree" if elapsed_s is None
             else f"{elapsed_s:.1f} s ({elapsed_s / 60.0:.1f} min)")
    print(f"belt --report : duree d'une passe complete = {duree}")


# ---------------------------------------------------------------------------
# Tableau du tapis partage -- producteur / consommateur (#20053)
# ---------------------------------------------------------------------------
#
# Le calcul du tapis est identique pour toutes les lanes, a un filtre pres, et
# chaque machine le refait pour elle seule : mesure #20053, 648 s a froid et
# 258 s a chaud sur ai-01, au-dela du timeout (~120 s) des outils shell des
# agents. Ce bloc publie le RESULTAT -- la tete du tapis -- pour que la flotte
# le paie une fois par periode de validite au lieu d'une fois par machine et
# par lane.
#
# Ce qui se partage est un instantane de FAITS dates, pas un verdict : chaque
# item porte de quoi rejouer `belt_filter` et `belt_sort_key`, et le
# consommateur re-verifie VIVANT le claim du seul candidat qu'il retient. Le
# claim reste le verrou : deux lanes qui lisent la meme tete se departagent
# par le claim, exactement comme aujourd'hui.
#
# Transport : section `status` d'un dashboard dedie (`CoursIA-belt`), sur le
# modele deja en service de `debt_ledger.py` -- le script ECRIT en local et
# IMPRIME l'appel MCP, l'agent l'execute. Aucune ecriture sous
# `$ROOSYNC_SHARED_PATH`.

BOARD_SCHEMA = "belt-board/v1"
BOARD_WORKSPACE = "CoursIA-belt"
BOARD_DEFAULT_MAX_AGE_MIN = 60.0
BOARD_MAX_BYTES = 10 * 1024
BOARD_HEAD_DEFAULT = 50
BOARD_TITLE_MAX = 90

#: Champ long -> cle courte. L'instantane doit tenir sous 10 Ko pour ~50
#: items : les noms de champs pesent alors plus lourd que les valeurs.
BOARD_ITEM_KEYS: tuple[tuple[str, str], ...] = (
    ("number", "n"),
    ("klass", "k"),
    ("age", "a"),
    ("idle", "i"),
    ("genre", "g"),
    ("labels", "l"),
    ("title", "t"),
    ("created_at", "c"),
    ("last_delivery_stamp", "d"),
    ("last_claim_stamp", "m"),
    ("last_child_stamp", "h"),
    # #21067 tranche 1 : le PARENT de l'item (l'EPIC famille). Sans lui, la
    # cle « famille » du plafond est aveugle sur la voie de l'instantane --
    # le consommateur ne verrait que la cle « item ». Le decodeur rend les
    # champs absents par defaut (`belt_filter` lit par `.get`), donc un
    # instantane anterieur reste lisible : la cle famille y est simplement
    # inoperative (fail-OPEN), jamais une erreur.
    ("parent", "p"),
)

#: Verdicts de claim qui laissent le candidat consommable par cette lane.
#: `OWNED_BY_ME` en fait partie : un claim pose par MA lane est celui que je
#: viens travailler, pas une collision.
#: `FREE_NAMED` (#23500) en fait partie pour la meme raison que `FREE` : la
#: jambe « worktrees nommes » NOMME le grain (un worktree peut en porter le
#: numero) sans le RETENIR -- le retenir produirait l'idle fabrique par
#: l'instrument que #23500 decrit.
BOARD_CONSUMABLE_CLAIMS = frozenset(
    {CLAIM_CODE_FREE, CLAIM_CODE_FREE_STALE, CLAIM_CODE_OWNED_BY_ME,
     CLAIM_CODE_FREE_NAMED}
)


class BoardSnapshotError(ValueError):
    """Instantane absent, tronque, ou d'un schema que ce lecteur ne sait lire."""


def board_utcnow() -> str:
    """Horodatage UTC a la seconde.

    Suffixe `Z` : l'ordre lexicographique est alors l'ordre chronologique,
    comme pour les trois dates de visite que `belt_visit_stamp` compare.
    """
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def board_item_encode(it: dict) -> dict:
    """Un item du tapis -> sa forme compacte.

    Les champs vides ou faux sont OMIS (un `labels` vide coute 12 octets par
    item, sur ~50 items) ; le decodeur les rend absents, et `belt_filter`
    comme `belt_sort_key` lisent deja par `.get(..., defaut)`.
    """
    out: dict = {}
    for long_key, short_key in BOARD_ITEM_KEYS:
        value = it.get(long_key)
        if value in (None, "", [], 0):
            continue
        out[short_key] = value
    return out


def board_item_decode(compact: dict) -> dict:
    """Forme compacte -> item, avec les memes defauts que le produit du tapis."""
    out: dict = {}
    for long_key, short_key in BOARD_ITEM_KEYS:
        if short_key in compact:
            out[long_key] = compact[short_key]
    return out


def board_withhold_code(cause: str) -> str:
    """Cause d'ecart -> code court.

    Les causes du tapis sont des phrases (« LIVRAISON : SIGNAL LIVRAISON
    (commentaire ...) une lane a deja rendu la main ... ») : ~200 octets
    chacune, et `withheld` n'est pas borne. Le code garde ce qui se lit par
    machine ; la phrase complete reste sur la sortie texte du tapis.
    """
    text = (cause or "").strip()
    return (text.split(" : ", 1)[0] or "ECARTE")[:40]


def board_withheld_from_claims(
    belt_pool: list[dict],
    belt_withheld: list[tuple[dict, str]],
    claims: dict,
    depth: int,
) -> list[tuple[dict, str]]:
    """Etend les ecartes du tableau des verdicts NON consommables de la tete.

    Le tapis ne met dans ``belt_withheld`` que les ``BLOCKED`` explicites : un
    candidat ``IMPLICIT`` (une PR ouverte d'une autre lane cite l'issue) passe et
    se fait servir comme grain. Le consommateur du tableau, lui, ne fait qu'UN
    controle vivant -- sur la TETE -- et tient ``IMPLICIT`` pour non consommable :
    il retombe alors sur le calcul local, si bien que le chemin rapide ne sert
    jamais des que la tete est ``IMPLICIT``. Or c'est le profil ordinaire de la
    tete : l'issue la plus anciennement visitee qu'une autre lane a ouverte.

    On ecarte donc de la tete PUBLIEE tout verdict que le consommateur
    refuserait (``BOARD_CONSUMABLE_CLAIMS``), en reutilisant les claims que le
    tapis a DEJA calcules. Les picks ne changent pas : cette extension ne vit que
    dans le document publie, et le consommateur garde son controle vivant, qui
    seul ferme la course entre l'instantane et la consommation.
    """
    extended = list(belt_withheld)
    seen = {it["number"] for it, _ in extended}
    # La profondeur est celle de la tete PUBLIEE, pas la fenetre de sonde
    # initiale : le consommateur retire les ecartes, si bien que le premier
    # candidat qu'il retient peut etre loin dans la tete. Mesure du 2026-10-09 :
    # 29 ecartes sur 50 publies, et le retenu au RANG 16 -- hors de la fenetre
    # de sonde (8), donc jamais ecarte, donc toujours tenu, donc toujours repli.
    # Le tapis a pourtant DEJA le verdict : il sonde au fil de l'eau jusqu'a
    # servir ses picks, et le candidat retenu est justement celui qu'il sert.
    for item in belt_pool[:max(0, depth)]:
        number = item["number"]
        if number in seen:
            continue
        verdict = claims.get(number)
        if verdict and verdict[0] not in BOARD_CONSUMABLE_CLAIMS:
            extended.append((item, verdict[1]))
            seen.add(number)
    return extended


def build_board_snapshot(
    belt_pool: list[dict],
    withheld: list[tuple[dict, str]],
    *,
    lane: str | None,
    computed_at: str,
    head: int,
) -> dict:
    """Instantane de la tete du tapis : des faits dates, pas des verdicts.

    ``belt_pool`` est le pool ADMISSIBLE deja trie par `belt_sort_key` ;
    ``withheld`` la liste ``[(item, cause)]`` des candidats que le tapis a
    ecartes (claim d'une autre lane, livraison deja rendue). On transporte les
    deux : sans `withheld`, le consommateur re-servirait un candidat que le
    producteur venait d'ecarter.
    """
    items = [board_item_encode(it) for it in belt_pool[:max(0, head)]]
    return {
        "schema": BOARD_SCHEMA,
        "computed_at": computed_at,
        "producer_lane": lane,
        "head_size": len(items),
        "pool_size": len(belt_pool),
        "items": items,
        "withheld": [
            {"n": it["number"], "c": board_withhold_code(cause)}
            for it, cause in withheld
        ],
    }


def encode_board_snapshot(
    snapshot: dict, *, max_bytes: int = BOARD_MAX_BYTES
) -> tuple[str, dict, str]:
    """Rend ``(texte, instantane, title_policy)``, sous le plafond de transport.

    Le plafond est un contrat (un dashboard RooSync porte ~50 Ko, et sa section
    `status` en porte d'autres) : on le tient en reduisant d'abord la longueur
    des titres, puis en les retirant, et on l'ECRIT (`title_policy`) plutot que
    de laisser un consommateur deviner pourquoi un titre manque.
    """
    policy = "full"
    candidate = snapshot
    text = ""
    for policy in ("full", "short", "none"):
        items = []
        for compact in snapshot["items"]:
            row = dict(compact)
            title = row.get("t")
            if title is not None:
                if policy == "none":
                    row.pop("t", None)
                elif policy == "short":
                    row["t"] = title[:40]
                else:
                    row["t"] = title[:BOARD_TITLE_MAX]
            items.append(row)
        candidate = dict(snapshot, items=items, title_policy=policy)
        text = json.dumps(candidate, ensure_ascii=False, separators=(",", ":"))
        if len(text.encode("utf-8")) <= max_bytes:
            return text, candidate, policy
    return text, candidate, policy


def write_board_snapshot(
    path: str, snapshot: dict, *, max_bytes: int = BOARD_MAX_BYTES
) -> dict:
    """Ecrit l'instantane en local ; rend le rapport d'ecriture.

    `write_bytes` (et non `write_text`) : pas de BOM, pas de traduction de fins
    de ligne -- l'artefact est un document JSON lu par un autre outil, pas un
    fichier de travail Windows.
    """
    text, written, policy = encode_board_snapshot(snapshot, max_bytes=max_bytes)
    payload = text.encode("utf-8")
    target = pathlib.Path(path)
    if str(target.parent) not in ("", "."):
        target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(payload)
    return {
        "path": str(target),
        "bytes": len(payload),
        "title_policy": policy,
        "within_budget": len(payload) <= max_bytes,
        "items": len(written.get("items") or []),
        "withheld": len(written.get("withheld") or []),
    }


def board_publish_call(path: str | None = None) -> str:
    """L'appel MCP prescrit, en TEXTE (jamais une commande shell a executer).

    Meme forme que `debt_ledger.dashboard_calls` : le producteur ecrit en local,
    l'agent execute l'appel. Le contenu publie est l'instantane lui-meme, pas
    son chemin -- un dashboard ne lit pas le disque d'une lane ; le chemin n'est
    la que pour dire a l'agent QUOI lire, sur la ligne precedente.
    """
    source = f"<le contenu de {path}>" if path else "<le contenu du fichier ecrit>"
    return (
        f'roosync_dashboard(action:"update", type:"workspace", '
        f'workspace:"{BOARD_WORKSPACE}", section:"status", '
        f'content:"{source}")'
    )


def read_board_snapshot(path: str) -> dict:
    """Lit et valide un instantane ; leve `BoardSnapshotError` sinon.

    La validation est du cote LECTURE et elle est stricte : un instantane
    malforme doit faire basculer le consommateur sur le calcul local, jamais
    produire une tete silencieusement fausse.
    """
    try:
        raw = pathlib.Path(path).read_text(encoding="utf-8")
    except OSError as exc:
        raise BoardSnapshotError(f"illisible : {exc}") from exc
    try:
        snapshot = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise BoardSnapshotError(f"JSON invalide : {exc}") from exc
    if not isinstance(snapshot, dict):
        raise BoardSnapshotError("la racine n'est pas un objet")
    schema = snapshot.get("schema")
    if schema != BOARD_SCHEMA:
        raise BoardSnapshotError(
            f"schema inconnu : {schema!r} (attendu {BOARD_SCHEMA!r})")
    items = snapshot.get("items")
    if not isinstance(items, list):
        raise BoardSnapshotError("`items` absent ou non-liste")
    if not snapshot.get("computed_at"):
        raise BoardSnapshotError("`computed_at` absent")
    for index, compact in enumerate(items):
        if not isinstance(compact, dict):
            raise BoardSnapshotError(f"item {index} : pas un objet")
        if not isinstance(compact.get("n"), int):
            raise BoardSnapshotError(f"item {index} : numero d'issue absent")
    return snapshot


def board_age_minutes(snapshot: dict, *, now=None) -> float:
    """Age de l'instantane en minutes ; leve s'il est indatable."""
    moment = now or dt.datetime.now(dt.timezone.utc)
    raw = str(snapshot.get("computed_at") or "")
    try:
        when = dt.datetime.fromisoformat(raw.replace("Z", "+00:00"))
    except ValueError as exc:
        raise BoardSnapshotError(f"computed_at illisible : {raw!r}") from exc
    if when.tzinfo is None:
        # Un instantane naif est traite comme UTC : c'est ce que produit le
        # producteur, et refuser ici couterait un repli local pour rien.
        when = when.replace(tzinfo=dt.timezone.utc)
    return (moment - when).total_seconds() / 60.0


def board_is_fresh(snapshot: dict, max_age_min: float, *, now=None) -> bool:
    """L'instantane est-il dans sa periode de validite ?"""
    return board_age_minutes(snapshot, now=now) <= max_age_min


def consume_board(
    snapshot: dict,
    args,
    *,
    urns: set[str] | None = None,
    lane: str | None = None,
    live_check: bool = True,
    epic_load: dict[int, int] | None = None,
) -> tuple[list[dict], dict]:
    """Retient les candidats d'un instantane, avec UN controle vivant.

    Rend ``(picks, meta)``. Le premier candidat retenu est verifie VIVANT
    (`check_lane_claim.py`) : c'est le seul controle reseau de ce chemin, et il
    porte sur le seul candidat que la lane s'apprete a servir. Les suivants sont
    rendus tels que l'instantane les connaissait -- leur claim sera re-verifie
    par la lane avant edition, comme toujours.

    Un candidat retenu tenu par une autre lane rend ``picks == []`` : le caller
    bascule alors sur le calcul local, qui est le comportement d'aujourd'hui --
    jamais une regression.

    `epic_load` : livraisons par EPIC de CETTE lane, pour que le plafond
    #21067 s'applique ICI aussi (il ne l'etait que sur le calcul local --
    ce chemin pouvait servir a une lane un EPIC qu'elle avait deja livre).
    ``None`` = mesure absente : le plafond reste inactif, jamais un refus sur
    une absence de mesure.
    """
    items = [board_item_decode(c) for c in (snapshot.get("items") or [])]
    withheld = {w.get("n") for w in (snapshot.get("withheld") or [])
                if isinstance(w, dict)}
    epic_drops: list[tuple[dict, str]] = []
    eligible = belt_filter(items, args, urns=urns,
                            epic_load=epic_load,
                            drops=epic_drops)
    eligible = [it for it in eligible if it["number"] not in withheld]
    eligible.sort(key=belt_sort_key)
    meta = {
        "pool_size": len(items),
        "eligible": len(eligible),
        "withheld_skipped": len(withheld),
        "retained": eligible[0]["number"] if eligible else None,
        "live_check": None,
        # #21067 correctif 1 : ce que le plafond de livraisons a ecarte SUR
        # CE CHEMIN. Nomme, jamais silencieux -- un plafond muet se lit
        # comme une famine du pool.
        # Correctif 3 : `state` dit POURQUOI, pas seulement si. Le chemin
        # consommateur ne peut pas mesurer les livraisons de la lane sans
        # payer le corpus de PRs mergees (`fetch_lane_record_prs`, 7,5 s /
        # 3,7 Mo mesures) que l'acceptance #20053 interdit ici -- un seul
        # controle vivant, aucun fetch de pool. L'etat est donc `unmeasured`
        # et la sortie le dit ; un appelant qui A la mesure la passe.
        "epic_delivery_cap": {
            "state": ("measured" if epic_load is not None
                      else "unmeasured"),
            "applied": epic_load is not None,
            "dropped": [{"number": it["number"], "title": it["title"],
                         "cause": cause} for it, cause in epic_drops],
        },
        "reason": "ok",
    }
    if not eligible:
        meta["reason"] = "instantane vide apres filtrage de lane"
        return [], meta
    if not live_check:
        meta["reason"] = "controle vivant desactive (--no-check-claims)"
        return eligible[:max(1, args.grains)], meta
    head = eligible[0]
    verdicts = check_claims([head["number"]],
                            lane or getattr(args, "lane", None) or "")
    code, human = verdicts.get(head["number"], (CLAIM_CODE_ERROR, "(no check)"))
    meta["live_check"] = {"number": head["number"], "code": code, "human": human}
    if code not in BOARD_CONSUMABLE_CLAIMS:
        meta["reason"] = f"candidat retenu tenu ({code}) : {human}"
        return [], meta
    return eligible[:max(1, args.grains)], meta


def print_board_consumer(snapshot: dict, picks: list[dict], meta: dict,
                         *, age_min: float, as_json: bool) -> None:
    """Sortie du consommateur : meme forme que le tapis, source declaree.

    La provenance est ecrite, jamais implicite : un lecteur doit voir que cette
    tete vient d'un instantane de `N` minutes et non d'un calcul local, et que
    le garde rouge n'a PAS ete evalue sur ce chemin.
    """
    live = meta.get("live_check") or {}
    if as_json:
        out = {
            "mode": "belt-board",
            "lane": snapshot.get("producer_lane"),
            "board": {
                "computed_at": snapshot.get("computed_at"),
                "age_min": round(age_min, 2),
                "producer_lane": snapshot.get("producer_lane"),
                "title_policy": snapshot.get("title_policy"),
            },
            "picks": picks,
            "board_meta": meta,
            # Le garde rouge est un calcul de pool : ce chemin ne le fait pas.
            # Le dire explicitement empeche de lire son absence comme un "vert".
            "red_guard": "non evalue (chemin --board-export)",
        }
        print(json.dumps(out, ensure_ascii=False, indent=2))
        return
    print(f"#20053 tete du tapis lue sur l'instantane "
          f"({snapshot.get('computed_at')}, il y a {age_min:.0f} min, "
          f"producteur {snapshot.get('producer_lane')}).")
    print(f"   eligibles : {meta['eligible']} / {meta['pool_size']} items ; "
          f"{meta['withheld_skipped']} ecarte(s) par le producteur.")
    if live:
        print(f"   controle vivant sur #{live['number']} : {live['code']} "
              f"-- {live['human']}")
    print("   garde rouge NON evalue sur ce chemin (--board-export) : "
          "un rouge propre reste a traiter avant ce grain.")
    cap = meta.get("epic_delivery_cap") or {}
    if cap.get("dropped"):
        print("   plafond de livraisons EPIC ecarte sur ce chemin : "
              + ", ".join(f"#{d['number']}" for d in cap["dropped"][:6]))
    elif not cap.get("applied"):
        print("   plafond de livraisons EPIC NON evalue sur ce chemin "
              "(mesure absente) : le garde reste inactif, il ne refuse pas.")
    if meta.get("reason") != "ok":
        print(f"   repli : {meta['reason']}")
    print()
    header = (f"{'urne':<10} {'age':>4} {'inact':>5} {'genre':<14}  titre")
    print(header)
    print("-" * len(header))
    for it in picks:
        urn = it.get("klass", "grain")
        marker = "[NEVER] " if belt_visit_stamp(it) is None else ""
        print(f"{urn:<10} {int(it.get('age', 0)):>4}j "
              f"{int(it.get('idle', 0)):>5}j {it.get('genre', ''):<14}  "
              f"{marker}{it.get('title', '')[:60]}")


def print_red_assignment(lane: str, backlog: dict, threshold_hours: float) -> None:
    red = backlog["red"]
    triggers = backlog.get("triggers") or []
    aged = backlog.get("aged") or []
    n_nits = sum(1 for r in red
                 if any("point(s) de review" in c for c in (r.get("causes") or [])))
    motifs = []
    if "nits" in triggers:
        # En tete : c'est la seule cause qu'un `gh pr update-branch` ne levera
        # jamais -- ce qui leve une remarque est une phrase, pas un SHA.
        motifs.append(f"porte {n_nits} PR(s) a points de review non leves")
    if "count" in triggers:
        motifs.append(f"porte {len(red)} PR(s) bloquee(s) simultanees (seuil "
                      f"{backlog.get('red_count_threshold', RED_COUNT_DEFAULT)})")
    if "aged" in triggers:
        motifs.append(f"porte {len(aged)} PR(s) bloquee(s) ouverte(s) depuis plus "
                      f"de {threshold_hours:g} h")
    print(f"FILE DE REPARATION -- lane {lane} : reparer ses propres PRs.")
    print("Motif : la lane " + ", ".join(motifs) + ".")
    print()
    print("Ce n'est PAS un refus de tirage : le travail de ce cycle est nomme")
    print("ci-dessous. Aucune sortie de cet outil n'autorise une lane a ne rien")
    print("produire -- ni celle-ci, ni un tirage dont aucun candidat ne plait.")
    print()
    print_nits_gap(backlog)
    print("Drainer cette file est la PREMIERE sequence de la session, avant les")
    print("grains neufs : chaque PR ne peut etre reparee que par sa lane. Pour")
    print("chaque rouge propre, reproduire, corriger et relancer les tests avant")
    print("d'impliquer reviewer, adjoint ou coordinateur. Puis poursuivre aussitot")
    print("la file productive sans attendre review, CI, DWELL ou merge.")
    print()
    for item in red:
        print(f"  #{item['number']}  ouverte depuis {item['age_hours']} h  -- {item['title'][:66]}")
        for cause in item["causes"]:
            print(f"       {cause}")
    print()
    # #25522 : les PRs rouges qui n'attendent PAS la lane. Elles sont dites
    # (la lane les recopie dans son [DONE]) et ne retiennent pas le tapis.
    print_waiting_others(backlog)
    if red and all(r.get("is_adjacency") for r in red):
        # #13967 : quand la cause du rouge est `adjacency` (G-VAR-3, mesure
        # du 2026-09-01 = 13 PRs / 25 rouges mesurables = premiere cause de
        # rouge de la flotte), les trois conseils generiques
        # (`update-branch` / rebase / pousser) sont invariants au predicat
        # (aucun ne modifie le `prev_genre` ni le `genre` courant), donc
        # aucun ne leve le blocage. L'organe `variation_adjacency_guard`
        # produit deja le bon message (« piochez un grain d'UN AUTRE genre,
        # ne retaguez pas le meme travail ») -- ici on le dit EN CLAIR
        # pour que la lane ne perde pas son cycle a pousser une PR dont
        # la cause est ailleurs.
        # #15184 (review) : distinguer CONSEIL fonde sur declaration et
        # BLOCAGE prouve par fenetre mesuree. `_is_adjacency_red` rend le
        # statut epistemique ("declared" / "measured") ; un override
        # `is_adjacency=True` pose par un caller ne porte pas de statut --
        # on ne reclame jamais "mesure/proouve" sans le verdict de l'organe.
        kinds = [r["is_adjacency"] if isinstance(r.get("is_adjacency"), str)
                 else "declared"
                 for r in red if r.get("is_adjacency")]
        n_measured = sum(1 for k in kinds if k == "measured")
        if n_measured == len(kinds):
            print("Cause determinante : `adjacency` MESUREE (G-VAR-3, sequence")
            print("mergee -- blocage PROUVE par l'organe variation_adjacency_guard).")
            print("Aucun des trois gestes generiques ne leve ce blocage : la cause")
            print("n'est pas dans le diff, elle est dans le **genre du grain")
            print("suivant**. Le remede :")
        elif n_measured:
            print(f"Cause determinante : `adjacency` (G-VAR-3) -- {n_measured} PR(s)")
            print(f"MESUREE(s) (blocage prouve, sequence mergee) + "
                  f"{len(kinds) - n_measured} DECLAREE(s)")
            print("(conseil sur donnee non mesuree). Les trois gestes generiques")
            print("sont invariants au predicat dans les deux cas. Le remede :")
        else:
            print("Cause determinante : `adjacency` DECLAREE, NON MESUREE (G-VAR-3")
            print("advisory -- prev lu dans le body, pas de fenetre mergee consultee")
            print("par le picker ; le CI ne BAN pas cette donnee depuis #15184, le")
            print("picker CONSEILLE). Les trois gestes generiques ne changent pas le")
            print("genre non plus -- la cause n'est pas dans le diff, elle est dans")
            print("le **genre du grain suivant**. Le remede :")
        print()
        print("  -> Piocher un grain d'UN AUTRE genre (LIGHT/{guard,ledger,")
        print("     docs,readme,test} apres un autre grain du meme genre est")
        print("     un monoculture interdit par le protocole variation §2).")
        print("  -> Ne PAS retaguer la PR existante -- le re-tag du meme")
        print("     travail sous un autre genre est l'echappatoire que le")
        print("     protocole ferme explicitement.")
        print("  -> Produire un grain frais (DEEP ou MED, ou un CONTENU dans")
        print("     un genre distinct du precedent merge) : c'est lui qui")
        print("     decale la file et leve le blocage.")
        print()
        print("Mesure du 2026-09-01 : 13 PRs / 25 rouges mesurables tenues par")
        print("adjacency -- premiere cause de rouge de la flotte, devant")
        print("`tag_required` (5), `lane_claim` (3), `perimeter` (2).")
    else:
        print("Trois gestes, dans cet ordre -- le premier repare souvent seul :")
        print("  1. `gh pr update-branch <N>` : rejoue les checks sur une tete fraiche.")
        print("     Un rouge peut dater d'AVANT la correction du garde qui l'a produit")
        print("     (mesure du 2026-08-21 : 5 PRs sur 9 n'avaient rien a corriger).")
        print("     Dater le garde -- `git log -- <script>` -- avant de conclure.")
        print("  2. conflits : rebaser sur origin/main, `--force-with-lease` si la lane")
        print("     est seule sur la branche.")
        print("  3. corriger la substance, pousser, et REPONDRE par ecrit -- au")
        print("     CHANGES_REQUESTED comme au nit : un push muet ne leve aucune")
        print("     remarque. `python scripts/check_unaddressed_nits.py <N>` detaille")
        print("     chaque point non leve, son auteur et sa surface.")
    print()
    print_unattributed_blocked(backlog)
    print_base_inherited(backlog)
    print_infra_rerun(backlog)
    print_dwell_waiting(backlog)
    print("Si un rouge n'est PAS reparable par cette lane (garde casse sur main,")
    print("dependance d'une autre PR), l'ECRIRE en commentaire sur la PR concernee,")
    print("puis relancer avec --ignore-red. L'echappatoire se justifie par ecrit,")
    print("elle ne se prend pas en silence.")


def print_wip_assignment(lane: str, backlog: dict, *, standalone: bool = True) -> None:
    """Plafond de WIP (Q41) : au-dela, la lane recoit SA file, pas un grain neuf.

    Meme convention de sortie que `print_red_assignment` : en-tete
    "FILE DE REPARATION", aucune occurrence du mot refus, le chemin REND un
    travail -- drainer sa file EST le travail du cycle. Le garde rouge ne
    compte que les PRs bloquees ; le plafond compte l'encours ENTIER parce
    que le temps de passage est WIP / debit (loi de Little) : au-dela du
    plafond, un grain neuf rallonge la file au lieu de la faire avancer.

    `standalone=False` quand le garde rouge a deja rendu son assignation :
    l'en-tete et le paragraphe "ce n'est pas un refus" sont deja sous les
    yeux, on n'imprime que le motif et la file. Les deux gardes se
    composent -- aucun ne masque l'autre.
    """
    wip = backlog.get("wip_prs") or []
    cap = backlog.get("wip_cap", WIP_CAP_DEFAULT)
    count = backlog.get("wip_count")
    if count is None:
        count = len(wip)
    if standalone:
        print(f"FILE DE REPARATION -- lane {lane} : drainer son WIP avant de piocher.")
        print(f"Motif : la lane porte {count} PR(s) ouverte(s), plafond de WIP = {cap}.")
        print()
        print("Ce n'est PAS un refus de tirage : le travail de ce cycle est nomme")
        print("ci-dessous. Le garde rouge ne compte que les PRs bloquees ; le")
        print("plafond compte l'encours ENTIER, brouillons compris -- une PR verte")
        print("n'a rien casse, mais le temps de passage est WIP / debit (loi de")
        print("Little) : au-dela du plafond, un grain neuf rallonge la file au")
        print("lieu de la faire avancer.")
        print()
    else:
        print(f"PLAFOND DE WIP, en plus du rouge : {count} PR(s) ouverte(s), "
              f"plafond = {cap}.")
        print("Les deux gardes declenchent -- aucun ne masque l'autre. Drainer la")
        print("file ci-dessous APRES les rouges ci-dessus.")
        print()
    print("File de la lane, la plus ancienne d'abord -- chaque PR fait avancer la")
    print("file : pousser, repondre aux reviews par ecrit, joindre un dossier de")
    print("prevalidation, ou demander le merge a l'adjoint/coordinateur.")
    for item in wip:
        draft = "  [brouillon]" if item.get("is_draft") else ""
        print(f"  #{item['number']}  ouverte depuis {item['age_hours']} h{draft}"
              f"  -- {item['title'][:60]}")
        for cause in item.get("causes") or []:
            print(f"       {cause}")
        if item.get("is_draft") and not (item.get("causes") or []):
            print("       (brouillon : compte dans l'encours, convertir en draft")
            print("        n'echappe pas au plafond)")
    print()
    print("Le plafond ne se leve pas en silence : si un gel coordinateur tient la")
    print("file ENTIERE (et non une PR isolee), l'ECRIRE puis relancer avec")
    print("--ignore-wip --wip-reason '<justification>'.")


# --- Secheresse de substance : G-VAR-1 recoit son organe (#13086) ----------
#
# Mandat user verbatim (#13086, 2026-08-31) : "JE NE VEUX PLUS JAMAIS DE
# SESSION IDLE. Je l'ai signalee une bonne dizaine de fois. Tu escalades tout
# de suite et de la facon la plus ferme possible, et tu prends un deep grain
# stp."
#
# "une bonne dizaine de fois" est le fait qui dicte la forme du remede. La
# regle existe DEJA en prose a quatre endroits -- proactive-coordination
# R1/R5/R6/R7, coordinator-discipline R4, variation-protocol G-VAR-1 -- et
# elle a echoue a chaque fois. En rajouter une cinquieme serait l'echec-
# pendule que le CLAUDE.md global interdit. Ce qui manquait n'est pas une
# phrase : c'est un ORGANE.
#
# Le defaut precis, mesure : ce module PONDERE deja le genre CONTENU dans
# `weight()` et le marque d'une etoile a l'affichage -- mais il pondere le
# CANDIDAT, jamais l'HISTOIRE. Le picker n'a aucune memoire. Une lane qui
# vient de livrer six grains META recoit exactement le meme tirage qu'une
# lane qui vient de livrer une preuve Lean. G-VAR-1 exige que le grain-
# plancher soit DEEP/MED **et** CONTENU ; aucun organe ne l'a jamais mesure.
# `variation_light_cap.py` n'emet que quatre signaux, tous de comptabilite
# LIGHT (TIER-INFLATION, GENRE-RUN, CAP-EXCEEDED-BY-GENRE, GENRE-MISMATCH) :
# une lane qui alterne guard -> tooling -> docs -> test ne declenche JAMAIS
# GENRE-RUN tout en produisant zero contenu indefiniment. C'est exactement le
# profil de l'agent que le user a fait escalader.
#
# Mesure du 2026-08-31 sur les 400 dernieres PRs mergees (398 taguees, 2 sans
# tag), genres passes par `canonicalize_genre` :
#
#   lane                       merges  contenu  runs sans contenu
#   myia-po-2025:CoursIA           45       41  [2, 1, 1]        <- la plus saine
#   myia-po-2024:CoursIA           58       38  [4, 3, 3, 2, ...]
#   myia-po-2026:CoursIA           73       31  [8, 6, 6, 5, ...]
#   myia-ai-01:CoursIA             29        2  [16, 8, 3]       <- la pire
#
# D'ou le seuil par defaut de 3, qui n'est pas un chiffre d'intuition : la
# lane la plus saine de la flotte (po-2025:CoursIA, 41 CONTENU sur 45 merges)
# ne depasse JAMAIS un run de 2. Trois est donc la plus petite valeur qui ne
# peut pas se declencher sur un comportement demontrablement sain. 71 % de
# tous les runs mesures sont <= 2 et restent intouches.
#
# Le geste, quand le seuil est atteint : le tirage n'est pas refuse -- il est
# RESTREINT aux genres CONTENU. La lane recoit un grain, toujours ; c'est le
# "tu prends un deep grain" du mandat, rendu mecanique. La lecon de la forme
# precedente du garde rouge ("REFUS DE TIRAGE", sortie 2, aucun candidat) est
# reprise telle quelle : aucune sortie de cet outil n'autorise une lane a ne
# rien produire.

DROUGHT_RUN_DEFAULT = 3

# Fenetre de lecture. Large : le run se compte sur l'historique de la lane,
# et une lane peu active peut n'avoir que quelques merges dans 400 PRs de
# flotte. Le cout est une seule requete, partagee par tout le tirage.
DROUGHT_FETCH_LIMIT = 400


def fetch_merged_grains(limit: int = DROUGHT_FETCH_LIMIT) -> tuple[list[dict], str | None]:
    """Les PRs mergees recentes, taguees, du plus ANCIEN au plus RECENT.

    Rend `(grains, erreur)`. En cas d'echec de lecture la liste est vide ET
    l'erreur est nommee : un organe qui ne peut pas mesurer doit le DIRE, pas
    rendre un zero indiscernable d'une ardoise propre.
    """
    try:
        out = subprocess.run(
            ["gh", "pr", "list", "--repo", REPO, "--state", "merged",
             "--limit", str(limit), "--json", "number,body,mergedAt,title"],
            capture_output=True, text=True, encoding="utf-8", timeout=120)
    except (OSError, subprocess.SubprocessError) as exc:
        return [], f"{type(exc).__name__}: {exc}"
    if out.returncode != 0:
        return [], (out.stderr or "").strip()[:200] or f"gh exit {out.returncode}"
    try:
        data = json.loads(out.stdout or "[]")
    except json.JSONDecodeError as exc:
        return [], f"JSON illisible: {exc}"
    data.sort(key=lambda p: p.get("mergedAt") or "")
    grains = []
    for pr in data:
        tag = parse_grain_tag(pr.get("body") or "")
        if not tag or not tag.get("lane"):
            continue
        raw = (tag.get("genre") or "").strip().lower()
        grains.append({"number": pr.get("number"),
                       "title": pr.get("title") or "",
                       "lane": tag["lane"],
                       "genre_raw": raw,
                       "genre": canonicalize_genre(raw),
                       "mergedAt": pr.get("mergedAt")})
    return grains, None


def substance_drought(lane: str, grains: list[dict], threshold: int,
                      error: str | None = None) -> dict:
    """Compte les merges consecutifs de `lane` SANS genre CONTENU.

    Le run se lit depuis le merge le plus recent en remontant, et s'arrete au
    premier genre CONTENU. Un genre qui ne se resout pas dans l'enumeration
    close compte NON-CONTENU (fail-CLOSED, meme direction que la politique
    #13475 de `variation_light_cap.genre_counts_light`) mais il est NOMME
    dans la sortie : un mis-tag est un faux positif que la lane conteste en
    re-taguant, alors qu'un silence qui relache le garde ne prouve rien. La
    surface est bornee et mesuree -- 4 PRs sur 398 (1 %) au 2026-08-31.

    `measured` est False quand la lecture a echoue : le run vaut alors 0 et
    ne declenche rien, mais l'appelant doit dire qu'il n'a pas mesure.
    """
    mine = [g for g in grains if g["lane"] == lane]
    run: list[dict] = []
    last_content = None
    for g in reversed(mine):
        if g["genre"] in CONTENU:
            last_content = g
            break
        run.append(g)
    run.reverse()
    unresolved = [g for g in run
                  if g["genre"] not in CONTENU and g["genre"] not in META]
    return {
        "lane": lane,
        "measured": error is None,
        "error": error,
        "threshold": threshold,
        "run": len(run),
        "run_prs": [{"number": g["number"], "genre": g["genre_raw"],
                     "title": g["title"][:70]} for g in run],
        "unresolved": [{"number": g["number"], "genre": g["genre_raw"]}
                       for g in unresolved],
        "last_content": ({"number": last_content["number"],
                          "genre": last_content["genre"],
                          "mergedAt": last_content["mergedAt"]}
                         if last_content else None),
        "lane_merges": len(mine),
        "lane_content": sum(1 for g in mine if g["genre"] in CONTENU),
        "triggered": error is None and len(run) >= threshold,
    }


def print_drought_banner(d: dict, restricted: int, fell_back: bool) -> None:
    """L'escalade, "de la facon la plus ferme possible" (mandat #13086)."""
    bar = "=" * 72
    print(bar)
    print(f"SECHERESSE DE SUBSTANCE -- lane {d['lane']} : {d['run']} merges "
          f"consecutifs sans genre CONTENU (seuil {d['threshold']}).")
    print(bar)
    print()
    print("G-VAR-1 exige que le grain-plancher du cycle soit DEEP ou MED **et**")
    print("porte un genre de la classe CONTENU. Cette lane ne l'a pas tenu sur")
    print(f"ses {d['run']} derniers merges :")
    print()
    for pr in d["run_prs"]:
        print(f"  #{pr['number']}  {pr['genre']:<18s} {pr['title']}")
    print()
    if d["last_content"]:
        lc = d["last_content"]
        print(f"Dernier grain de CONTENU : #{lc['number']} ({lc['genre']}), "
              f"merge {lc['mergedAt']}.")
    else:
        print("Aucun grain de CONTENU dans la fenetre lue : la lane n'a jamais")
        print("tenu le plancher sur l'historique mesure.")
    print(f"Sur toute la fenetre : {d['lane_content']} CONTENU / "
          f"{d['lane_merges']} merges taguees.")
    print()
    if d["unresolved"]:
        print("Genres non resolus dans l'enumeration close (comptes NON-CONTENU,")
        print("fail-CLOSED) -- si l'un d'eux est du contenu, le re-taguer leve")
        print("le compte, et c'est la bonne facon de contester :")
        for u in d["unresolved"]:
            print(f"  #{u['number']}  genre declare : {u['genre']}")
        print()
    print("Mandat user (#13086, verbatim) : \"JE NE VEUX PLUS JAMAIS DE SESSION")
    print("IDLE. Je l'ai signalee une bonne dizaine de fois. Tu escalades tout de")
    print("suite et de la facon la plus ferme possible, et tu prends un deep")
    print("grain stp.\"")
    print()
    if fell_back:
        print("ATTENTION : la restriction aux genres CONTENU ne laissait AUCUN")
        print("candidat admissible. Le tirage ci-dessous est donc RENDU SANS")
        print("restriction -- ne rien rendre fabriquerait l'idle que ce garde")
        print("existe pour empecher. Mais l'absence de grain de contenu piochable")
        print("est elle-meme un defaut de provisionnement : l'ECRIRE au")
        print("coordinateur (variation-protocol section 4), ne pas la traverser")
        print("en silence.")
    else:
        print(f"Le tirage ci-dessous est RESTREINT ({restricted} candidats) : "
              f"les genres CONTENU, plus")
        print("les umbrellas et les items dont le genre n'est qu'un repli de")
        print("l'inference de titre. Ce n'est pas un refus : la lane recoit un")
        print("grain, et ce grain tient le plancher. Prendre un META de plus")
        print("avant d'avoir casse la sequence, c'est la monoculture que le")
        print("mandat interdit.")
        print()
        print("Si le candidat retenu est une UMBRELLA ou porte un genre replie,")
        print("l'obligation de contenu n'est pas levee -- elle se deplace sur le")
        print("SOUS-GRAIN : le grain cree dedans doit etre DEEP/MED et porter un")
        print("genre CONTENU. Une Epic dont le titre ressemble a de la doc peut")
        print("parfaitement abriter une preuve Lean ; c'est le livrable qui tient")
        print("le plancher, jamais le titre de l'Epic.")
    print()
    print("Echappatoire : si la secheresse n'est pas reparable par cette lane")
    print("(aucun grain de contenu dans sa capability -- GPU-only, vision-only),")
    print("l'ECRIRE au coordinateur, puis relancer avec --ignore-drought.")
    print("Elle se justifie par ecrit, elle ne se prend pas en silence.")
    print()


# --- L721 : ardoise de lane, la mesure rendue AU MOMENT de la decision --------
#
# Mesure du 2026-09-12. La lane myia-po-2023:CoursIA-2 a envoye une
# escalation URGENT claimant "x22 cycles, rien livre par ma lane, pool
# global tari structurellement" -- alors que cette meme lane avait CREE
# 8 PRs DEEP de genre CONTENU dans les 48 h precedentes (#15662, #15607,
# #15595, #15582, #15542, #15540, #15537, #15519), la plus recente 10 h
# avant l'alerte, et que 337 issues etaient ouvertes a cet instant.
#
# La lecon L721 (proactive-coordination.md, "stale-tracker guard") dit
# deja de compter par le TAG de lane, jamais par `--author` (le compte de
# poussee `jsboige` est partage par toutes les lanes -- 50 PRs ouvertes
# sur 55 sous ce login, mesure du 2026-08-22). La regle etait correcte ;
# rien ne la faisait mordre. Ajouter une regle de plus serait l'echec-
# pendule : ce qui manquait est un ORGANE qui rend la mesure visible au
# moment ou la decision se prend. Le picker est le premier geste de
# chaque cycle (regle 5 de proactive-coordination) : c'est lui qui porte
# l'ardoise.
#
# Elle est INFORMATIONNELLE : elle ne change pas le tirage, ne refuse
# rien, n'ajoute aucune condition bloquante. Un garde qui refuserait sur
# une ardoise vide reproduirait l'incident des "lanes 2" (un garde qui
# drainait les lanes actives) -- et une ardoise vide PEUT etre vraie, au
#quel cas c'est un fait a escalader, pas un motif de blocage.

LANE_RECORD_WINDOW_HOURS = 24
LANE_RECORD_WINDOW_DAYS = 7
# ~100 merges/jour sur la flotte => ~700 attendues sur 7 j ; 1000 laisse
# la marge, et le franchissement est SURVEILLE (champ `truncated` du
# record), pas muet -- convention POOL_FETCH_LIMIT.
LANE_RECORD_FETCH_LIMIT = 1000
LANE_RECORD_TIERS = ("DEEP", "MED", "LIGHT")


def fetch_lane_record_prs(
    *,
    cache: PayloadCache | None = None,
    cache_mode: str = "off",
    cache_status: dict[str, dict[str, Any]] | None = None,
) -> tuple[list[dict], str | None]:
    """Corpus brut de l'ardoise : les PRs mergees des 7 derniers jours.

    Rend ``(prs, erreur)``. En cas d'echec, liste vide ET erreur nommee :
    l'ardoise sera rendue NON MESUREE, jamais un zero d'absence de mesure
    (un zero silencieux fabriquerait exactement le faux "rien livre" que
    cet organe existe pour refuter).

    Le filtre de date est SERVEUR (``--search merged:>=...``) : la lecon
    de ``fetch_visits`` (mesure du 2026-08-23 -- 44 % de la population de
    la fenetre perdue par un tri par date de creation coupe a N puis filtre
    cote client) vaut ici mot pour mot. Une ardoise sous-comptee
    CONSENTIRAIT le faux constat d'idle au lieu de le refuter.
    """
    cutoff = NOW - dt.timedelta(days=LANE_RECORD_WINDOW_DAYS)
    stamp = cutoff.strftime("%Y-%m-%dT%H:%M:%S+00:00")
    command = [
        "gh", "pr", "list", "--repo", REPO, "--state", "merged",
        "--limit", str(LANE_RECORD_FETCH_LIMIT),
        "--search", f"merged:>={stamp}",
        "--json", "number,body,mergedAt",
    ]
    identity = [
        "gh", "pr", "list", "--repo", REPO, "--state", "merged",
        "--limit", str(LANE_RECORD_FETCH_LIMIT),
        "--window-days", str(LANE_RECORD_WINDOW_DAYS),
        "--json", "number,body,mergedAt",
    ]

    def fetch_raw() -> list[dict]:
        out = subprocess.run(
            command,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=True, timeout=_clamp_timeout(60),  # #23090 : ardoise pre-tapis
        ).stdout
        return json.loads(out)

    try:
        prs = _cached_payload(
            "lane_record", identity, fetch_raw,
            cache=cache, cache_mode=cache_mode,
            ttl_seconds=VISITS_CACHE_TTL_SECONDS,
            cache_status=cache_status,
        )
    except (subprocess.CalledProcessError, json.JSONDecodeError,
            subprocess.TimeoutExpired, OSError) as exc:
        return [], f"{type(exc).__name__}: {exc}"

    cache_entry = (cache_status or {}).get("lane_record") or {}
    if cache_entry.get("status") == "stale":
        # Le payload date du dernier refresh reussi : le bacquet 24 h est
        # potentiellement ampute des merges les plus recents. Le dire
        # plutot que de rendre une mesure retiree pour une mesure fraiche.
        return prs, ("cache stale apres echec du refresh: " + str(
            cache_entry.get("error") or "erreur inconnue"))
    return prs, None


def _lane_record_bucket() -> dict:
    return {"total": 0,
            "by_tier": {tier: 0 for tier in LANE_RECORD_TIERS},
            "contenu": 0, "meta": 0, "hors_enumeration": 0,
            "prs": []}


def _open_prs_needed(args) -> bool:
    """La CHARGE EN VOL (PRs ouvertes) doit-elle etre mesuree ?

    #21067 tranche 1 : elle n'est consommee que par le plafond du tapis
    (`--belt`) et par l'ardoise publiee (tableau ecrit ou exporte). Dans
    les autres modes, l'enumeration complete des PRs ouvertes serait une
    source reseau payee pour rien -- et un chemin que les tests n'ont pas
    a simuler (rouge CI du 2026-11-06 : 9 tests du picker en echec sur
    `gh repo view`, la sentinelle `forbid_shell_escape` nommant la
    commande refusee).

    Le mode nu garde la mesure MERGEE (`epic_lane_delivery_counts`), qui ne
    coute aucune requete : la charge en vol y est sous-informee, et
    `open_prs_measured: false` le dit.
    """
    return bool(
        getattr(args, "belt", False)
        or getattr(args, "board_write", False)
        or getattr(args, "board_export", False)
    )


def lane_delivery_record(lane: str, prs: list[dict] | None, *,
                         open_prs: list[dict] | None = None,
                         now: dt.datetime | None = None,
                         error: str | None = None,
                         truncated: bool = False) -> dict:
    """Ardoise de `lane` : ses PRs MERGEES par fenetre, tier et classe.

    Fenetres : 24 h et 7 j. Decompte par tier DECLARE (DEEP/MED/LIGHT ; un
    tier hors enumeration garde sa propre cle plutot que d'etre jete -- un
    compte qui somme a moins que le total sans le dire est un sous-compte)
    et par classe de genre (CONTENU / META, l'enumeration fermee de
    variation-protocol reprise telle quelle des constantes du module ; un
    genre non resolu compte `hors_enumeration`, fail-CLOSED et NOMME --
    meme politique que `substance_drought`).

    L'attribution suit le TAG DE LANE -- via `parse_grain_tag`,
    l'extracteur PARTAGE avec variation-tag-guard.yml (formes tolerees :
    `Grain:`, `## Grain` + ligne suivante, `**Grain** :`, casse
    indifferentes), jamais `--author` : l'auteur GitHub ne porte aucune
    information de lane sur ce depot. Une PR sans tag lisible n'est
    comptee nulle part (deviner sa lane serait pire -- meme arithmetique
    que `red_backlog` et `unattributed_blocked_prs`).
    """
    now = NOW if now is None else now
    cutoffs = {
        "24h": now - dt.timedelta(hours=LANE_RECORD_WINDOW_HOURS),
        "7d": now - dt.timedelta(days=LANE_RECORD_WINDOW_DAYS),
    }
    buckets = {"24h": _lane_record_bucket(), "7d": _lane_record_bucket()}
    undated = 0
    for pr in prs or []:
        tag = parse_grain_tag(pr.get("body") or "")
        if not tag or tag.get("lane") != lane:
            continue
        raw_merged = pr.get("mergedAt") or ""
        try:
            merged = dt.datetime.fromisoformat(raw_merged.replace("Z", "+00:00"))
        except ValueError:
            undated += 1
            continue
        tier = tag.get("tier") or "?"
        genre = canonicalize_genre(tag.get("genre") or "")
        if genre in CONTENU:
            klass = "contenu"
        elif genre in META:
            klass = "meta"
        else:
            klass = "hors_enumeration"
        item = {"number": pr.get("number"), "tier": tier,
                "genre": tag.get("genre"), "mergedAt": raw_merged}
        for key, cutoff in cutoffs.items():
            if merged >= cutoff:
                bucket = buckets[key]
                bucket["total"] += 1
                bucket["by_tier"][tier] = bucket["by_tier"].get(tier, 0) + 1
                bucket[klass] += 1
                bucket["prs"].append(item)
    return {
        "lane": lane,
        "measured": error is None,
        "error": error,
        "truncated": bool(truncated),
        "windows": buckets,
        "undated": undated,
        # #21067 correctif 1 : les livraisons par EPIC, lues sur le MEME
        # corpus (aucune requete de plus). Vide quand la mesure a echoue --
        # le garde du tapis reste alors inactif, il ne refuse jamais sur une
        # absence de mesure.
        "epic_deliveries": ({} if error is not None
                            else epic_lane_delivery_counts(prs, lane, now=now)),
        # #21067 tranche 1 : la CHARGE EN VOL (PRs ouvertes + livraisons
        # mergees sur 7 jours). C'est elle que le garde du tapis lit : la
        # saturation est une salve de PRs OUVERTES, et un compte qui ne voit
        # que les merges la voit avec tout le retard du merge. Quand
        # l'enumeration des PRs ouvertes a echoue, la charge ne compte que
        # les merges (fail-OPEN) et `open_prs_measured` le dit -- un garde
        # sous-informe qui se dit sous-informe, jamais un garde muet.
        "epic_load": ({} if error is not None
                      else epic_lane_load_counts(prs, lane, open_prs=open_prs,
                                                  now=now)),
        "open_prs_measured": open_prs is not None,
    }


def print_lane_record(record: dict | None) -> None:
    """L'ardoise en texte -- le rappel L721 qui rend un faux "rien livre"
    impossible a ecrire honnetement.

    Rien sur un record absent (modes sans lane) : pas de paragraphe
    parasite. Le cas NON MESURE parle en MAJUSCULES comme les autres
    fail-open du picker ("NON MESUREE" lisible au survol) et donne la
    commande de verification manuelle -- un record illisible est une
    question, pas une mesure de zero.
    """
    if not record:
        return
    lane = record.get("lane")
    if not record.get("measured"):
        cutoff = (NOW - dt.timedelta(days=LANE_RECORD_WINDOW_DAYS)).strftime("%Y-%m-%d")
        print(f"ARDOISE DE LA LANE NON MESUREE ({record.get('error') or 'erreur inconnue'}) :")
        print("ce tirage ne dit RIEN des livraisons recentes de la lane -- un zero")
        print("d'ardoise ne serait pas une mesure (L721). Verifier a la main AVANT")
        print("d'escalader un constat d'idle :")
        print(f"  gh pr list --state merged --search 'merged:>={cutoff}' "
              f"--json number,body,mergedAt")
        print()
        return
    print(f"Ardoise de la lane {lane} -- PRs MERGEES dont le body porte "
          f"`lane {lane}` (L721) :")
    for key, label in (("24h", "24 h"), ("7d", "7 j")):
        b = record["windows"][key]
        tiers = " / ".join(f"{t} {b['by_tier'].get(t, 0)}"
                           for t in LANE_RECORD_TIERS)
        extra = ""
        if b["hors_enumeration"]:
            extra = f" | hors-enumeration {b['hors_enumeration']}"
        print(f"  {label:>4} : {b['total']} merge(s) | {tiers} "
              f"| CONTENU {b['contenu']} / META {b['meta']}{extra}")
    if record.get("undated"):
        print(f"  ({record['undated']} PR(s) sans mergedAt lisible, non comptees)")
    if record.get("truncated"):
        print(f"  ATTENTION : corpus tronque a la limite de fetch "
              f"({LANE_RECORD_FETCH_LIMIT}) -- les comptes ci-dessus sont des")
        print("  bornes INFERIEURES, pas des totaux.")
    w24 = record["windows"]["24h"]
    w7 = record["windows"]["7d"]
    if w24["total"] == 0 and w7["total"] == 0:
        print("  0 merge sur les deux fenetres. Avant d'ecrire 'rien livre par ma")
        print("  lane', verifier que tes PRs portent le tag `Grain: ... lane")
        print(f"  {lane}` : une PR sans tag lisible n'est comptee nulle part.")
    else:
        pool = w24["prs"] if w24["prs"] else w7["prs"]
        top = sorted(pool, key=lambda p: p.get("mergedAt") or "",
                     reverse=True)[:3]
        listing = ", ".join(f"#{p['number']} {p['tier']}/{p['genre']}"
                            for p in top)
        print(f"  derniers merges : {listing}")
        print("Avant d'ecrire 'rien livre par ma lane' ou 'pool tari' : confronter")
        print("le constat a CETTE mesure. L'attribution se lit sur le tag `Grain:`,")
        print("jamais sur --author (le compte de poussee jsboige est partage par")
        print("toutes les lanes).")
    print()


# --- #14591 Volet A : persistance CSV de --prev-genre entre cycles ----------------
#
# Le picker penalise le genre precedent via --prev-genre (G-VAR-3, variation-
# protocol §2 : pas deux fois le meme GENRE LIGHT consecutif). Mais l'argument
# est per-cycle : la compaction de session + wakeup cron effacent la memoire
# du grain precedent, et le mono-genre consecutif redevient possible des le
# cycle suivant (pourquoi #14591 -- 13 grains monotones sur la lane po-2027).
#
# Le remede : un etat CSV persistant par lane, que le picker lit au debut
# du run pour auto-appliquer --prev-genre, et qu'il ecrit a la fin si
# --write-state est passe. Format : `lane,last_genres,last_ts` (3 colonnes,
# genres separes par `|`). L'ancien header/scalair est accepte en lecture.
# Le fichier est laisse a la lane (chemin standard
# `~/.cache/picker_state.csv` ou override via --csv-state).

CSV_STATE_HEADER = "lane,last_genres,last_ts\n"


def read_prev_genre_csv(path: str, lane: str) -> tuple[str | None, str | None]:
    """Lire les genres de session et leur timestamp pour une lane.

    La valeur rendue reste une chaine pour compatibilite avec les appelants de
    #14591. ``normalize_prev_genres`` lui donne la semantique d'un ensemble :
    un ancien scalaire vaut un ensemble a un element, une valeur neuve utilise
    ``|``. Les deux headers ``last_genre`` et ``last_genres`` sont acceptes.
    """
    if not os.path.exists(path):
        return (None, None)
    try:
        with open(path, "r", encoding="utf-8") as fh:
            lines = fh.readlines()
    except OSError:
        return (None, None)
    for line in lines[1:]:
        parts = line.rstrip("\n").split(",", 2)
        if len(parts) != 3:
            continue
        if parts[0].strip() == lane:
            genre = parts[1].strip()
            ts = parts[2].strip()
            return (genre or None, ts or None)
    return (None, None)


def write_prev_genre_csv(path: str, lane: str, genre: str, ts: str) -> None:
    """#14591 Volet A : upsert (genre, ts) pour la lane dans le CSV.

    Le picker doit rester utilisable si le CSV ne peut pas etre ecrit : toute
    OSError est avalee silencieusement. Le parent dir est cree si necessaire.
    """
    try:
        parent = os.path.dirname(path)
        if parent:
            os.makedirs(parent, exist_ok=True)
    except OSError:
        pass
    rows = []
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as fh:
                lines = fh.readlines()
            for line in lines[1:]:
                parts = line.rstrip("\n").split(",", 2)
                if len(parts) != 3:
                    continue
                rows.append(parts)
        except OSError:
            rows = []
    encoded_genres = "|".join(sorted(normalize_prev_genres(genre)))
    found = False
    for row in rows:
        if row[0].strip() == lane:
            row[1] = encoded_genres
            row[2] = ts
            found = True
            break
    if not found:
        rows.append([lane, encoded_genres, ts])
    try:
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(CSV_STATE_HEADER)
            for row in rows:
                fh.write(",".join(row) + "\n")
    except OSError:
        pass


def belt_probe_budget(belt_check_window: int) -> int:
    """Plafond de sondes de livraison de la boucle de service (#19969).

    Doit couvrir la MEME tete que ``settle_belt_head``, qui recoit deja
    ``belt_check_window * 3 + 12`` sondes pour la stabiliser : deux compteurs
    distincts (l'un avance la date de visite, l'autre decide du retrait), mais
    une seule region de la file -- donc un seul plafond reseau raisonnable.

    Tant que ce budget valait la seule fenetre (8 pour ``--grains`` par
    defaut), toute tete portant plus de huit candidats deja livres faisait
    rendre ``DELIVERED_SIGNAL_UNPROBED`` au-dela, et le tapis les servait
    comme des grains neufs : mesure firsthand, huit candidats d'un seul
    tirage, tous deja livres. Le plafond remonte (c2817) et le fail-OPEN du
    plafond est abroge : un candidat non lu est ecarte « a sonder », il
    n'est plus servi. Le plafond reste un plafond de cout -- il ne change
    pas le nombre de lectures autorisees.
    """
    return belt_check_window * 3 + 12


def recent_marker_probe_inert(number):
    """Defaut inerte du filtre recent du tapis (doctrine #19913, #19768).

    Rend ``None`` = « lecture en echec » : la boucle enchaine sur la sonde
    pleine sans ecarter le candidat -- fail-OPEN, comme partout.
    """
    return None


def container_marker_probe_inert(number):
    """Defaut inerte du filtre de CONTENEUR (doctrine #19913).

    Meme contrat que `recent_marker_probe_inert` : ``None`` = lecture en
    echec, fail-OPEN. Un test qui n'injecte pas de sonde ne sort jamais sur
    le reseau.
    """
    # Pas de sonde injectee -> pas de mesure -> retour IMPLICITE `None`.
    # (Ecrire `return None` ici ajouterait un finding RET501 au fichier.)


def frozen_probe_inert(number):
    """Defaut inerte de la sonde de GEL (doctrine #19913).

    Rend ``False`` = « aucun gel releve » : la boucle applique ses filtres
    habituels, sans neutraliser aucune surface. Un test qui n'injecte pas
    de sonde ne sort jamais sur le reseau.

    Le retour n'est PAS ``None`` : ici ``None`` signifierait « lecture en
    echec », et l'appelant le traiterait en fail-OPEN *signale*. Un defaut
    inerte n'a pas d'echec a signaler : il n'a rien mesure (meme contrat que
    `delivery_event_probe_inert`).
    """
    return False


def delivery_event_probe_inert(number):
    """Defaut inerte de la lecture d'evenement de livraison (#22500 point 1).

    Rend ``(False, False, None)`` = « aucun marqueur releve, aucune heure » :
    la boucle applique alors les filtres habituels, sans neutraliser aucune
    surface. Un test qui n'injecte pas de sonde ne sort jamais sur le
    reseau (doctrine #19913).

    Le retour n'est PAS ``None`` : ici ``None`` signifierait « lecture en
    echec », et l'appelant le traiterait en fail-OPEN explicite. Un defaut
    inerte n'a pas d'echec a signaler : il n'a rien mesure.
    """
    return (False, False, None)


def belt_service_window(args, pool_size: int) -> int:
    """La fenetre que la boucle de service va parcourir (#22983).

    La boucle (`belt_pick_with_replacements`) s'arrete a `max_iters`
    positions. La fenetre des CLAIMS doit la COUVRIR : sinon chaque
    candidat au-dela de la fenetre de claims declenche une verification
    unitaire -- un sous-processus par candidat, ~1,5 s chacun (mesure du
    27/10 : 166 s de boucle pour 126 candidats hors fenetre, soit la
    totalite du temps du tapis).
    """
    return max(0, min(int(args.grains) * 5 + 50, int(pool_size)))


def belt_pick_with_replacements(belt_pool, belt_claims, args, probe_budget,
                                delivered_probe=None, cover_probe=None,
                                claims_probe=None,
                                merged_pr_probe=None,
                                revocation_probe=None,
                                recent_marker_probe=None,
                                snapshot_prime=None,
                                container_marker_probe=None,
                                delivery_event_probe=None,
                                time_budget_s=None,
                                gpu_probe=None,
                                frozen_probe=None,
                                service_window=None):
    """La boucle de service du tapis : claims, livraison, remplacement.

    Extraite de ``main`` (#19390) pour etre testable sans harnais complet :
    chaque predicat du tapis se teste sur CETTE boucle, sans appeler
    ``main`` -- le fichier de test n'appelle ``main`` qu'a pool vide,
    convention etablie.

    #26364 (T7) : la DECISION de cette boucle (ce qu'un candidat devient,
    pourquoi, et la FORME des entrees de rapport) est dans le module pur
    ``scripts/ci/picker_belt_replacements.py`` ; l'organe garde les EFFETS
    (les sondes, l'horloge, l'instantane, le journal) et le point d'entree.

    ``probe_budget`` (entier > 0) borne les sondes de livraison, meme
    doctrine que ``check_claims`` : le tapis ne paie une requete commentaire
    que pour les candidats qu'il considere reellement. Le caller lui passe
    ``belt_probe_budget(belt_check_window)`` -- la valeur doit couvrir la tete
    que la boucle peut servir, sinon les candidats au-dela ne sont pas lus.
    Epuisement = ``DELIVERED_SIGNAL_UNPROBED``. ``delivered_probe`` et ``merged_pr_probe``
    (tests) remplacent les sondes reseau ; ``claims_probe`` (tests) remplace
    la verification au fil de l'eau des items hors fenetre ;
    ``recent_marker_probe`` (tests) remplace le filtre bon marche du dernier
    commentaire (#19768) -- HORS budget de sonde, il ecarte les clotures
    marquees sans consommer une unite : l'epuisement ne peut plus les servir.
    ``snapshot_prime`` (tests) remplace le rafraichissement UNIQUE de
    l'instantane partage (#22630) ; son defaut est inerte, comme les sondes.
    ``container_marker_probe`` (tests) remplace, pour l'urne `umbrella`, le
    filtre du MARQUEUR DE CONTENEUR (`[INFO] candidate-delivered` pose dans le
    dernier commentaire) -- meme cout (1 requete, hors budget), meme
    fail-OPEN, meme tri-etat. Il ne remplace pas la sonde pleine : sur une
    umbrella, le LABEL `candidate-delivered` n'est pas un verdict de
    fermeture (une umbrella accumule des PRs d'arc), seul le marqueur pose
    dans un commentaire l'est.

    ``delivery_event_probe`` (tests) remplace la lecture qui rend l'HEURE du
    dernier evenement de cloture (#22500 point 1) : pour une consolidation,
    elle seule permet de distinguer « livree a l'instant » de « livree il y a
    plus de 48 h, donc DUE a nouveau ». Elle remplace le filtre recent pour
    les consolidations (meme grammaire, meme lecture, une de moins).

    ``frozen_probe`` (tests) remplace la lecture du GEL (#19309). Elle est
    **distincte** de `recent_marker_probe` sur deux points qui sont le
    fond du defaut corrige : (a) elle ne lit QUE le gel -- ni le marqueur de
    livraison de l'item, ni celui de ses enfants -- donc une umbrella n'herite
    pas de la livraison de ses enfants ; (b) elle vaut pour TOUTES les
    classes (`grain`, `umbrella`, `delivered`), la ou le filtre recent
    n'etait cable que sur l'urne `grain`. Elle rend la SOURCE du gel
    (``"body"`` / ``"comment"``), ``False`` si l'item n'est pas gele, ``None``
    si la lecture a echoue (fail-OPEN signale, `frozen_unread`).

    Defauts INERTES (doctrine ``delivered_probe_inert`` / #19913) : un test
    qui appelle cette boucle sans injecter ses sondes n'emet AUCUNE requete
    reseau. Qui veut le vrai signal l'injecte -- ``main`` le fait
    explicitement. Le defaut precedent (sonde reseau) etait un piege : un
    test neuf qui oubliait l'injection pendait sur un vrai ``gh`` (mesure
    2026-10-09 : 99 s pour un seul test, cf. coordinateur #19913).

    Rend ``(picks, withheld, etat)`` avec ``etat = {"failures": [numeros
    illisibles], "budget_hit": bool, "claim_unread": [numeros servis sur une
    lecture de claim en echec], "container_unread": [numeros servis sur une
    lecture du DERNIER COMMENTAIRE en echec], "marker_unread": [numeros servis
    sur une lecture du marqueur RECENT en echec], "cover_failures": [numeros
    dont la sonde de couverture a echoue], "time_budget_hit": bool}``.
    Les seaux ``*_unread`` sont les pendants du ``failures`` de livraison :
    des lectures qui n'ont pas ABOUTI, servies quand meme (fail-OPEN) et
    rapportees a la lane -- jamais muettes (#20265, #17528).

    ``prime_truncated`` (#21436, 2026-10-30) compte les issues de tete que le
    mur de temps a fait **ecarter du priming** : l'instantane n'est pas un
    gate, la boucle reprend avec le reste de son budget, mais la troncature
    est rapportee au lieu d'etre tu (meme doctrine que ``claim_unread``). La
    cle est absente quand le priming est alle au bout -- un ``0`` et une cle
    manquante ne disent pas la meme chose.

    ``time_budget_s`` (#21436) est un mur de temps sur la BOUCLE : passe
    l'echeance, plus aucune sonde n'est emise (claims hors fenetre, filtre
    recent, sondes de livraison), les candidats restants sont servis en
    fail-OPEN et ``time_budget_hit`` le dit. Le caller lui passe le RESTE de
    son budget de run (echeance absolue, pas duree par appel) : c'est ce qui
    rend le mur du tapis deterministe au lieu de dependre du nombre de
    candidats bloques. ``None`` (defaut) = pas de mur, comportement d'avant.

    ``service_window`` (#25920) est la fenetre que la boucle va parcourir
    (`belt_service_window`). Quand il est fourni, le PLAFOND de sondes est
    elargi pour COUVRIR cette fenetre : le plafond etait calcule sur la
    fenetre de TETE (36 sondes pour `grains=4`), alors que la boucle parcourt
    70 positions et que chaque candidat livre en coute 3 (livraison + PR
    mergee + couverture). Sur une tete de tapis saturee de livraisons, le
    plafond etait donc atteint bien avant la fin de la fenetre parcourue :
    le tapis rendait 0 grain alors que des grains LIBRES existaient plus
    loin dans la meme fenetre (mesure Hermes, review du 2026-11-12 sur
    #25920). Le plafond est un PLAFOND, pas une depense -- la boucle
    s'arrete des que `grains` grains sont servis -- l'elargissement ne
    coute donc rien quand la tete est libre, et il reste borne par le mur
    de temps de la boucle. ``None`` (defaut) = le plafond du caller est
    respecte a la lettre (les tests du contrat c2817 s'appuient dessus).
    """
    budget = [int(probe_budget)]
    if service_window is not None:
        # Le plafond doit couvrir la fenetre PARCOURUE : trois sondes par
        # position (livraison, PR mergee, couverture) plus la marge.
        _cover = int(service_window) * 3 + 12
        if _cover > budget[0]:
            budget[0] = _cover
    state = {"failures": [], "budget_hit": False, "recent_filtered": 0,
             "claim_unread": [], "container_unread": [], "marker_unread": [],
             "cover_failures": [], "time_budget_hit": False,
             "frozen_unread": [], "frozen_filtered": 0,
             "probe_budget_ceiling": budget[0],
             "probe_budget_requested": int(probe_budget)}
    # #22630 -- l'instantane local est rafraichi UNE FOIS pour les candidats
    # de la fenetre : toutes les sondes de commentaires (filtre recent et
    # sonde pleine de livraison) le lisent ensuite sans requete GitHub par
    # candidat. Les sondes INJECTEES (tests) sont inchangees : elles ne
    # passent pas par cette lecture. Le rafraichissement est lui-meme une
    # sonde injectable : `main` passe `_belt_snapshot_prime`, le defaut est
    # `belt_snapshot_prime_inert` -- aucune requete sur un appel direct.
    #
    # Il n'est PAS conditionne a l'absence de sonde injectee : `main` injecte
    # ses trois sondes reelles, et l'ancienne condition `any(p is None)`
    # etait donc TOUJOURS fausse en production -- le cache n'etait jamais
    # amorce, alors que les sondes le consultaient. C'est l'injection du
    # prime, et elle seule, qui decide du reseau.
    # #21436 — `probe_budget` borne le NOMBRE de sondes de livraison. Il ne
    # borne ni leur DUREE, ni les deux surfaces que la boucle paie par
    # candidat hors fenetre : `claims_probe` (un `check_claims` unitaire) et
    # `recent_marker_probe` (un commentaire). Mesure du 22/10 sur ce siege :
    # 8 verdicts de claim coutent 47 s a froid, donc `max_iters` = 70 laisse
    # ~410 s de travail avant la premiere sonde de livraison -- c'est le
    # `pick_with_replacements start` ou les taps de po-2023, po-2025 et de
    # cette lane se sont tous arretes (#21436, cinq mesures independantes).
    # Mur de temps pose ICI, sur la boucle entiere : l'echeance est absolue
    # (`monotonic`), donc le caller peut lui passer le RESTE d'un budget de
    # run, pas une duree par appel.
    #
    # #21436 (2026-10-30) — le priming s'executait AVANT l'installation de
    # `deadline`, donc sans jamais lire le mur, alors qu'il est la PREMIERE
    # depense reseau de la boucle : un `gh api` par issue de tete, en serie
    # (`_belt_snapshot_prime` -> `refresh` -> `ensure_issue_payloads`).
    # Mesure sur ce siege, quatre executions consecutives : la phase
    # `pick_with_replacements start` s'ouvre a t=35 s en annonçant « 205 s
    # restants », puis plus aucune ligne, run tue a 240 s sans avoir servi un
    # seul grain. Le budget etait calcule puis ignore.
    deadline = _COMMAND_DEADLINE[0]
    if time_budget_s is not None:
        loop_deadline = time.monotonic() + max(0.0, float(time_budget_s))
        deadline = (loop_deadline if deadline is None
                    else min(deadline, loop_deadline))
    prime = (belt_snapshot_prime_inert if snapshot_prime is None
             else snapshot_prime)
    # #22983 -- la fenetre de priming est la fenetre que la boucle va
    # parcoursser (`max_iters`), pas 70 positions en dur. Les candidats
    # AU-DELA de 70 n'etaient pas dans l'instantane : chaque sonde les
    # relisait sur le reseau (un `gh issue view` par candidat), et la
    # boucle de service payait 221 s sur 294 s de tapis (mesure du
    # 2026-10-27, ce siege, pool de 546 candidates).
    max_iters = belt_service_window(args, len(belt_pool))
    # #22983 -- la phase reseau est faite UNE FOIS, par `main`, avant le
    # calcul des stamps. La boucle ne rafraichit que si la fenetre qu'elle
    # va parcoursser n'est pas deja servie (un appel direct a la boucle, sans
    # `main`, n'a pas de phase reseau : elle fait la sienne).
    wanted = [int(it.get("number", 0))
              for it in (belt_pool or [])[:max_iters] if it.get("number")]
    # #21436 (2026-10-30) — Deux bornes, et le comportement d'un appel SANS
    # budget est inchange : (1) le priming ne consomme que la MOITIE du
    # reste -- l'instantane est un confort dont la boucle doit pouvoir se
    # passer (`_belt_snapshot_prime` le dit deja) ; un priming qui mange tout
    # le mur reproduirait le defaut sous une autre forme, en rapportant
    # l'echeance au lieu de servir ; (2) il avance par tranches et relit
    # l'echeance entre deux, donc il s'arrete au mur et non au bout de la
    # fenetre -- et le nombre d'issues laissees de cote est rapporte, jamais
    # tu.
    PRIME_SLICE = 8
    already_primed = set(wanted).issubset(
        globals().get("_BELT_PRIMED_WINDOW") or set())
    if already_primed:
        # #22983 -- `main` a deja fait la phase reseau pour cette fenetre
        # (une seule passe, pas deux) : la boucle n'en refait pas une.
        pass
    elif deadline is None:
        prime(REPO, wanted)
    else:
        prime_deadline = time.monotonic() + max(
            0.0, (deadline - time.monotonic()) / 2.0)
        for start in range(0, len(wanted), PRIME_SLICE):
            if time.monotonic() >= prime_deadline:
                state["prime_truncated"] = len(wanted) - start
                break
            prime(REPO, wanted[start:start + PRIME_SLICE])
    # Le pool et l'enumeration des PRs ouvertes ont ete lus AVANT cette
    # fonction : on persiste ici, sinon leurs entrees de la passe
    # disparaitraient au retour (le flush de `red_backlog` est deja passe).
    _flush_repair_snapshot()

    # #21436 -- publie l'echeance pour les sondes LENTES (`check_claims`,
    # `has_recent_delivery_marker`) : elles lisent `_clamp_timeout` pour ne
    # jamais courir au-dela du mur. Restauree en sortie de boucle (try/finally
    # plus bas) pour qu'un run ulterieur du meme process -- les tests, qui
    # appellent ces deux fonctions directement -- ne mesure pas l'echeance
    # d'un tapis precedent.
    _previous_belt_deadline = _BELT_DEADLINE[0]
    _BELT_DEADLINE[0] = deadline

    try:

        def expired():
            """Echeance atteinte ? Le drapeau se pose une fois, et il est lu par
            TOUTES les surfaces couteuses de la boucle -- y compris celles qui ne
            consomment pas `probe_budget`."""
            if deadline is None:
                return False
            if time.monotonic() < deadline:
                return False
            state["time_budget_hit"] = True
            return True

        # #22983 -- candidats dont une sonde n'a pas pu etre emise PARCE
        # QUE LE MUR DE TEMPS EST ATTEINT : ils seront ECARTES, pas
        # servis (le fail-OPEN par mur de temps est retire).
        deadline_unprobed: set[int] = set()

        # c2817 (dispatch du coordinateur, 11/11) -- candidats dont la SONDE
        # DE LIVRAISON n'a pas pu etre emise PARCE QUE LE PLAFOND DE SONDES
        # EST ATTEINT. Le mur de temps ecarte deja le candidat
        # (`deadline_unprobed`) ; le plafond, lui, le SERVAIT jusqu'ici en
        # fail-OPEN -- et la lane recevait alors « ACTION REQUISE : poser
        # [CLAIMED] » sur un travail jamais lu (mesure c3128 : #23500 et
        # #25375, deja livres). Le plafond reste un plafond de COUT, mais il
        # ne peut plus produire un candidat NON VERIFIE portant un ordre de
        # claim : un candidat non sonde est « a sonder », pas « a servir ».
        budget_unprobed: set[int] = set()

        # Le budget enrobe TOUTE sonde, injectee ou reelle : un test qui fournit
        # sa sonde doit voir le plafond s'appliquer aussi -- sinon la borne de
        # cout ne serait testable qu'avec le reseau reel.
        user_probe = delivered_probe or delivered_probe_inert
        user_cover_probe = cover_probe or open_cover_inert
        user_merged_pr_probe = merged_pr_probe or merged_pr_probe_inert
        user_revocation_probe = revocation_probe or revocation_probe_inert
        user_recent_marker_probe = (recent_marker_probe
                                    or recent_marker_probe_inert)
        user_container_marker_probe = (container_marker_probe
                                       or container_marker_probe_inert)
        user_delivery_event_probe = (delivery_event_probe
                                      or delivery_event_probe_inert)
        # #19309 -- la sonde de GEL est distincte de la sonde de LIVRAISON :
        # elle ne lit que le gel, et elle vaut pour toutes les classes.
        user_frozen_probe = frozen_probe or frozen_probe_inert

        def marker_read_is_local(number):
            """La lecture du marqueur de `number` resterait-elle LOCALE ?

            Le mur de temps (`expired`) borne le RESEAU ; il ne borne pas une
            lecture locale. Les deux filtres de marqueur (recent, conteneur)
            lisent `_last_state_comment`, qui sert depuis l'instantane de la passe
            quand il le peut (#22630). Les sauter au motif de l'echeance sert
            donc un candidat dont la cloture etait CONNUE.

            Mesure du 2026-11-03 (draw `32e6c570269a`, lane
            `myia-po-2027:CoursIA`) : le tapis a servi 4 candidats sur 4
            portant chacun un marqueur de livraison dans leur dernier
            commentaire, avec un `ACTION REQUISE` « poser [CLAIMED] sur
            #19694 » -- alors que l'instantane avait servi 36 stamps sur 36
            SANS une seule requete et que `time_budget_hit` etait vrai. Le
            cout du filtre n'etait pas le reseau : c'etait le mur.

            Le predicat est lu sur la MEME surface que la sonde
            (`_snapshot_comments`), donc il ne peut pas promettre une lecture
            locale que la sonde ne ferait pas : hors instantané, la garde
            `expired()` reste entiere et le fail-OPEN reste celui d'avant.

            RESERVE #24505 (review Hermes, reproduite par execution) :
            « instantané présent » ne suffit pas. Un corps de DOSSIER DE
            CLOTURE (verdict CLOSE, ou annonce en prose) déclenche dans
            `has_recent_delivery_marker` l'appel `_delivery_voided_by_reopen`
            -> `_reopen_events` -> une requete REST du TIMELINE, tiree
            APRES le mur. Le predicat rend donc faux pour cette classe de
            corps : le fail-OPEN historique (sauter le filtre, le dire)
            reprend, au lieu d'une requete reseau non budgetee. Les corps
            ordinaires (`[DELIVERED]`, `[FROZEN]`, `[INFO]
            candidate-delivered`, `[RELEASED]`) restent 100 % locaux --
            c'est exactement la classe que la mesure fondatrice couvrait.
            """
            comments = _snapshot_comments(number)
            if comments is None:
                return False
            if not isinstance(comments, list) or not comments:
                return True
            last = comments[-1]
            body = (last or {}).get("body") if isinstance(last, dict) else None
            if not isinstance(body, str):
                return True
            # Un dossier de cloture rallume le reseau (regle de reouverture
            # #24250) : il ne compte pas comme une lecture locale.
            return not (_closure_dossier_verdict(body) == "CLOSE"
                        or _closure_announced_close(body))

        def _sonde_admise(number, appel):
            """Une sonde peut-elle encore etre EMISE ? (la decision est pure)

            Les EFFETS restent ici : le budget baisse, l'etat des refus est
            note. Le module pur (#26364, T7) decide QUELLE porte est fermee
            -- le mur de temps d'abord (#22983), le plafond de sondes ensuite
            (c2817) : les deux sont fail-CLOSED, un candidat non lu n'est
            jamais servi. Le plafond reste dit a la lane (« a sonder »).
            """
            admission = picker_belt_replacements.probe_admission(
                expired=expired(), budget_left=budget[0])
            if admission == picker_belt_replacements.SONDE_MUR_ATTEINT:
                deadline_unprobed.add(number)
                return DELIVERED_SIGNAL_UNPROBED
            if admission == picker_belt_replacements.SONDE_PLAFOND_EPUISE:
                state["budget_hit"] = True
                budget_unprobed.add(number)
                return DELIVERED_SIGNAL_UNPROBED
            budget[0] -= 1
            return appel()

        def counted_probe(number, lane_name):
            return _sonde_admise(
                number, lambda: user_probe(number, lane_name))

        def counted_merged_pr_probe(number, lane_name):
            return _sonde_admise(
                number, lambda: user_merged_pr_probe(number, lane_name))

        def counted_revocation_probe(number, lane_name, merged_at):
            # #22987 -- meme budget, meme echeance, meme fail-CLOSED que la
            # sonde qu'elle prolonge : atteinte seulement sur un candidat
            # deja retenu par « PR MERGEE ».
            return _sonde_admise(
                number,
                lambda: user_revocation_probe(number, lane_name,
                                              merged_at))

        def counted_cover_probe(number):
            # #16589 etait cable sur la seule voie PONDEREE : le tapis rendait
            # donc des candidats dont une PR ouverte porte deja le travail, et
            # la lane recevait un `ACTION REQUISE` sur une issue deja servie
            # (mesure du 2026-10-27 : `open_cover_signal_complete(22374)` rend
            # 'PR #22515' sur 389 PRs ouvertes enumerees, et le tapis a quand
            # meme servi #22374). Meme doctrine que la voie ponderee : la sonde
            # de couverture partage le MEME budget que la sonde de livraison,
            # avec le meme fail-OPEN dit a la lane.
            return _sonde_admise(number,
                                  lambda: user_cover_probe(number))

        if claims_probe is None:
            # #22983 -- la sonde unitaire du tapis est STRICTE elle aussi :
            # la fenetre des claims couvre la fenetre de service (cf.
            # `belt_service_window`), donc cette sonde est un filet de
            # securite. La faire passer par le transport historique
            # rouvrirait exactement le trou que le mode STRICT ferme --
            # un sous-processus par candidat, ~1,5 s chacun.
            def claims_probe(numbers):
                return check_claims(numbers, args.lane, strict_snapshot=True)

        def _extend_tranche(fresh):
            """Tranche d'extension (11/11) : priming PUIS claims en un appel.

            Le priming suit la borne du priming initial (la moitie du reste
            sous le mur, par tranches de ``PRIME_SLICE``) : une tranche qui
            manque de temps n'est lue qu'en partie, et ses numeros non primes
            retombent sur la verification unitaire de la boucle -- qui rend
            `BLOCKED` en mode STRICT (fail-CLOSED, motif nomme). Le budget de
            sondes de livraison est re-arme pour la tranche : la meme borne
            par fenetre, pas une fenetre servie a l'aveugle.
            """
            if snapshot_prime is not None:
                primed: list[int] = []
                stop = (None if deadline is None else
                        time.monotonic() + max(
                            0.0, (deadline - time.monotonic()) / 2.0))
                for start in range(0, len(fresh), PRIME_SLICE):
                    if stop is not None and time.monotonic() >= stop:
                        break
                    chunk = fresh[start:start + PRIME_SLICE]
                    if snapshot_prime is _belt_snapshot_prime:
                        # Seed memoire (lock-timeout) : la voie du re-prime.
                        _belt_reprime_claims_delta(chunk)
                    else:
                        snapshot_prime(REPO, chunk)
                    primed.extend(chunk)
                if primed and snapshot_prime is _belt_snapshot_prime:
                    _belt_pr_prefetches(primed, args.lane,
                                        _BELT_OPEN_PRS_CACHE)
                if primed:
                    state["service_tranches_primed"] += 1
                fresh = primed
            if not fresh:
                return
            try:
                belt_claims.update(claims_probe(fresh))
            except Exception:  # noqa: BLE001 - la verification unitaire reste le filet
                return
            budget[0] += max(0, int(probe_budget))

        belt_picks: list[dict] = []
        belt_withheld: list[tuple[dict, str]] = []
        # Garde-fou : on n'itère pas plus loin que la fenetre + un certain
        # quota au cas ou le pool est entierement BLOQUE. Sans plafond, un
        # tapis sans service appellerait `check_claims` indefiniment.
        # `max_iters` est calcule plus haut (#22983 : la fenetre de priming
        # doit couvrir celle que la boucle parcours).
        #
        # #25522 point 4 -- la fenetre S'ETEND par tranches (70 -> 140 ->
        # 210...) quand la boucle ne retient RIEN et qu'il reste du temps
        # sous le mur. Mesure fondatrice du 09/11 : la boucle s'achevait sur
        # 0 retenu et 70 positions parcourues, sans que rien ne dise si le
        # pool portait encore des grains servables plus loin. L'extension est
        # bornee par le MUR (au-dela, plus aucune sonde n'est emise) et par
        # la TAILLE du pool -- elle ne sert jamais un candidat que la lane
        # n'aurait pas pu voir sans elle.
        #
        # 11/11 (mandat user « les workers ne doivent plus etre bloques ») --
        # l'extension joue tant que le QUOTA n'est pas rempli, plus seulement
        # quand rien n'est retenu. Mesure du jour, lane po-2024:CoursIA-2 :
        # 70 positions parcourues, 45 livraisons en attente de cloture et 19
        # claims d'autres lanes, 3 retenus sur 4 -- la fenetre ne s'etendait
        # jamais (un retenu suffisait a la geler) et la lane rendait la meme
        # tete au cycle suivant. Chaque tranche neuve est PRIMEE puis ses
        # claims sont lus EN UN APPEL : en mode STRICT, un numero que
        # l'instantane ne couvre pas rend `BLOCKED` (instantane absent), donc
        # une extension sans priming n'aurait rien pu servir en production.
        window = max_iters
        # #26364 (T7) : le calcul de la TRANCHE d'extension est dans le
        # module pur.
        tranche = picker_belt_replacements.service_tranche(max_iters)
        positions = 0
        state["service_window"] = window
        state["service_window_extended"] = False
        state["service_tranches_primed"] = 0
        for i, it in enumerate(belt_pool):
            if i >= window:
                # #26364 (T7) : la DECISION d'EXTENSIONNER la fenetre de
                # service (et le calcul des numeros frais) est dans le module
                # pur ; l'organe garde l'EFFET (primer la tranche neuve).
                # L'echeance n'est lue que si le quota n'est pas atteint :
                # c'est l'ordre de lecture d'origine, et `expired()` a un
                # effet de bord (il pose `time_budget_hit`).
                extension = picker_belt_replacements.service_window_extension(
                    grains_atteints=len(belt_picks) >= args.grains,
                    expire=(expired()
                            if len(belt_picks) < args.grains else False),
                    window=window, tranche=tranche,
                    pool_size=len(belt_pool), pool=belt_pool,
                    claims=belt_claims)
                if extension is None:
                    break
                window, fresh = extension
                state["service_window"] = window
                state["service_window_extended"] = True
                if fresh:
                    _extend_tranche(fresh)
            if len(belt_picks) >= args.grains:
                break
            positions += 1
            n = it["number"]
            if n in belt_claims:
                code, human = belt_claims[n]
            elif expired():
                # #22983 -- le mur de temps ne sert plus un grain dont le
                # claim n'a jamais ete lu (fail-OPEN par mur de temps) :
                # le candidat est ECARTE, raison nommee. Le mur reste une
                # BORNE de duree ; il ne decide plus du verdict.
                # #26364 (T7) : la FORME de l'ecartement par le mur de
                # temps est dans le module pur.
                code, human = (CLAIM_CODE_BLOCKED,
                               picker_belt_replacements.claim_timeout_entry())
                belt_claims[n] = (code, human)
            else:
                # Verification au fil de l'eau : on n'a pas regarde plus
                # loin que `belt_check_window` initialement ; un item hors
                # fenetre qui n'est pas dans `belt_claims` doit etre verifie
                # ICI, sinon le tapis le sert sans l'avoir jamais teste -- le
                # bug fondateur du 6e CHANGES_REQUESTED.
                extra = claims_probe([n])
                code, human = extra.get(n, (CLAIM_CODE_ERROR, "(no check)"))
                belt_claims[n] = (code, human)
            # #26364 (T7) : la DECISION du claim est dans le module pur --
            # l'organe garde le CODE (le vocabulaire du claim lui appartient).
            decision = picker_belt_replacements.claim_decision(
                code, human, code_tenu=CLAIM_CODE_BLOCKED)
            if decision.verdict == picker_belt_replacements.VERDIKT_ECARTE:
                belt_withheld.append((it, decision.motif))
                continue
            # #19309 -- le GEL est un VETO transversal, valable pour toutes
            # les classes : la doctrine complete est dans le module de
            # DECISION (`picker_belt_replacements.gel_decision`).
            gel = user_frozen_probe(n)
            # #26364 (T7) : la DECISION du gel est dans le module pur --
            # y compris son fail-OPEN signale (une lecture en echec est
            # assumee, mais DITE : le silence n'est pas un fail-OPEN, c'est
            # un trou).
            decision = picker_belt_replacements.gel_decision(gel)
            if decision.illisible:
                state["frozen_unread"].append(n)
            if decision.verdict == picker_belt_replacements.VERDIKT_ECARTE:
                state["frozen_filtered"] += 1
                belt_withheld.append((it, decision.motif))
                continue
            # #22500 -- plafond hebdomadaire d'un EPIC hors consolidation :
            # la doctrine et la nomination des sous-grains sont dans le module
            # de DECISION (`picker_belt_replacements.epic_decision`).
            epic_cause = umbrella_visit_cause(it)
            if epic_cause is not None:
                # #26364 (T7) : la FORME de l'ecartement (et la NOMINATION
                # des sous-grains ouverts) est dans le module pur.
                siblings = [p.get("number") for p in belt_pool
                            if p is not it and it["number"] in parent_refs(p)]
                decision = picker_belt_replacements.epic_decision(
                    epic_cause, siblings)
                belt_withheld.append((it, decision.motif))
                continue
            # Sonde de livraison (#19390) : la voie ponderee ecartait et
            # remplacait les candidats marques [INFO] candidate-delivered,
            # le tapis les servait comme grains neufs -- chaque lane qui
            # tirait une issue livree refaisait la verification puis
            # reposait le marqueur (mesure 06/10 : #15974 et #16048, deux
            # marqueurs chacune, servies a deux reprises). Portee : l'urne
            # grain SEULE, comme la voie ponderee -- l'urne delivered sert
            # precisement ces issues aux lanes habilitees (#15069). Pour
            # l'urne umbrella, le LABEL `candidate-delivered` ne dit rien
            # (il est pose mecaniquement par le workflow advisory des qu'une
            # PR d'arc merge -- une umbrella ACCUMULE des PRs, ce marqueur
            # n'y est donc pas un verdict de fermeture) ; en revanche le
            # MARQUEUR DE CONTENEUR pose dans un commentaire, lui, l'est
            # (cf. la branche umbrella ci-dessous).
            if it.get("klass") == "grain" and not args.include_delivered:
                # #19768 (perimetre restant, NOT-DELIVERED du 12/10) : filtre
                # RECENT du tapis -- le meme que l'urne grain (draw_unclaimed),
                # absent de cette boucle au merge de #19770. Mesure po-2023 du
                # 10-09 : les 5 candidats servis non prenables du tapis
                # portaient TOUS un marqueur identifiable ; le budget de sonde
                # pleine eteint, chaque candidat au-dela etait servi SANS
                # lecture (fail-OPEN). Le filtre recent coute 1 requete HORS
                # budget et ecarte la cloture marquee AVANT la sonde pleine ;
                # lecture en echec (None) = fail-OPEN, la sonde pleine suit.
                #
                # #22500 point 1 -- pour une CONSOLIDATION, ce filtre est remplace
                # par la lecture qui rend l'HEURE du dernier evenement de
                # cloture. Une consolidation est un chantier multi-tranches : une
                # lane qui en livre UNE poste `[DELIVERED]` (continue.md P1,
                # « rendre la main »), et le tapis lisait ce marqueur comme une
                # livraison COMPLETE -- l'issue restait ouverte ET invisible.
                # Mesure du 2026-10-26 sur les 48 issues ouvertes label
                # `consolidation` : 10 consolidations bornees ecartees par un
                # marqueur de plus de 48 h, dont #20381 (Dynamics, citee par le
                # user depuis le 23/10).
                #
                # Meme grammaire, meme commentaire lu, une requete de moins : la
                # lecture d'evenement remplace le filtre recent pour cette classe.
                # Le marqueur n'ecarte plus au-dela de 48 h ; la surface
                # « commentaire » de la sonde pleine est neutralisee elle aussi
                # (`skip_marker`), le LABEL reste intact (il continue d'ecarter,
                # quel que soit l'age), et la surface « PR MERGEE » est
                # neutralisee seulement quand la derniere livraison par PR est
                # deja connue et depasse 48 h (`skip_merged_pr`) : une
                # consolidation accumule les PRs, et une tranche mergee depuis
                # plus de 48 h ne dit plus « la consolidation est finie ».
                marker_expired = False
                merged_pr_expired = False
                # `True` quand l'evenement de livraison est un DOSSIER DE
                # CLOTURE CLOSE : la sonde rend alors `stamp=None` (aucune
                # heure), donc la regle des 48 h ne peut pas l'expirer. La
                # surface est NOMMEE dans la sortie, sinon le retrait du
                # candidat serait lu comme un simple marqueur perime.
                terminal_closure = False
                if is_consolidation(it):
                    # #22500 -- la surface « PR MERGEE » cesse elle aussi
                    # d'ecarter la consolidation au-dela de 48 h : le timestamp
                    # de la derniere livraison par PR est DEJA calcule en amont
                    # (`last_delivery_stamp`, corpus `fetch_merged` partage) --
                    # le reutiliser evite une requete `gh` supplementaire.
                    # Age inconnu (aucune livraison dans la fenetre, ou corpus
                    # indisponible) -> la sonde garde son comportement anterieur.
                    delivery_age_h = _visit_age_hours(
                        it.get("last_delivery_stamp"), NOW)
                    # #26364 (T7) : le predicat d'EXPIRATION est dans le
                    # module pur -- l'organe garde la MESURE (l'age).
                    merged_pr_expired = (
                        picker_belt_replacements.merged_pr_expiry(
                            age_hours=delivery_age_h,
                            lag_hours=CONSOLIDATION_LAG_H))
                    # Le mur de temps est atteint : la sonde n'est pas lue (elle
                    # coute) et rien n'est neutralise -- fail-OPEN explicite.
                    # Le TUPLE est forme ici : un `False` nu n'est pas
                    # decomposable en trois. Mesure du 26/10 : le tapis levait
                    # `TypeError: cannot unpack non-iterable bool object`
                    # des que le budget de temps etait epuise -- donc des que
                    # la boucle de service demarrait, et le tirage entier
                    # rendait zero grain (aucune consolidation servie).
                    # #22983 -- meme exigence, mesure de nouveau cote cette
                    # branche : le mur de temps atteint rend un triplet VIDE,
                    # pas un booleen (le destructureur plus bas,
                    # `recent_flag, delivered_flag, stamp = verdict`, leve
                    # `TypeError` sur un scalaire). Mesure du 27/10 : le tapis
                    # a CRASSE quand la phase des claims avait consomme tout le
                    # budget (fenetre de service portee a 150 numeros).
                    if expired():
                        deadline_unprobed.add(n)
                        verdict = (False, False, None)
                    else:
                        verdict = user_delivery_event_probe(n)
                    if picker_belt_replacements.sonde_illisible(verdict):
                        # Lecture en echec : fail-OPEN, rien n'est neutralise --
                        # mais l'echec est PUBLIE (mesure #17528, 2026-10-26 :
                        # un `None` indistinguable d'un « pas de marqueur » est
                        # ce qui a laisse le tapis resservir des conteneurs
                        # livres).
                        state.setdefault("marker_unread", []).append(n)
                        verdict = (False, False, None)
                    recent_flag, delivered_flag, stamp = verdict
                    # Un dossier de cloture CLOSE est TERMINAL : il rend
                    # `stamp=None`, donc `_visit_age_hours` rend `None` et la
                    # regle des 48 h (#22500) ne peut pas l'expirer. Mesure
                    # #19253 : le marqueur du 30/10 a expire et la
                    # consolidation a ete resservie trois fois dans la
                    # journee, alors que son dossier CLOSE datait du 02/11.
                    terminal_closure = (
                        picker_belt_replacements.consolidation_terminal_closure(
                            delivered=delivered_flag, has_stamp=stamp is not None))
                    age_h = _visit_age_hours(stamp, NOW)
                    # #25159 (reserve coordinateur 12:25Z) : un `[DELIVERED]`
                    # SANS lane ne pose pas `delivered_flag` mais pose bien
                    # `recent_flag` et `stamp` -- le marqueur expire des que
                    # l'evenement est RECENT et porte une heure (une cloture
                    # terminale rend `stamp=None` : elle reste inexpirable,
                    # c'est le contrat #19253). Le predicat est dans le module
                    # de DECISION.
                    marker_expired = (
                        picker_belt_replacements.consolidation_expiry(
                            delivered=delivered_flag, recent=recent_flag,
                            has_stamp=stamp is not None, age_hours=age_h,
                            lag_hours=CONSOLIDATION_LAG_H))
                else:
                    if expired() and not marker_read_is_local(n):
                        # #22983 -- lecture RESEAU non emise -> ecarte.
                        deadline_unprobed.add(n)
                        recent_flag = False
                    else:
                        recent_flag = user_recent_marker_probe(n)
                    if recent_flag is None:
                        # Meme traitement que ci-dessus : le fail-OPEN reste
                        # assume, le SILENCE ne l'est pas. La sonde du marqueur
                        # RECENT et celle du marqueur de CONTENEUR lisent le
                        # meme fil : un echec de l'une predit l'echec de l'autre,
                        # et les deux verdicts doivent etre distincts dans la
                        # sortie (conteneur livre / non livre).
                        state.setdefault("marker_unread", []).append(n)
                # #24461 (c) point 4 -- le MOTIF d'ecartement est NOMME :
                # la cause rendue dit POURQUOI l'issue a ete ecartee.
                # Lecture par l'instantane local : ZERO requete. La DECISION
                # et la FORME sont dans le module pur ; l'organe garde la
                # LECTURE du motif.
                motif = _delivery_motif(n)
                decision = picker_belt_replacements.delivery_marker_decision(
                    recent=recent_flag, expired=marker_expired,
                    terminal=terminal_closure, motif=motif,
                    motif_suffix=delivery_grammar.MOTIF_SUFFIX)
                if decision.verdict == picker_belt_replacements.VERDIKT_ECARTE:
                    state["recent_filtered"] += 1
                    belt_withheld.append((it, decision.motif))
                    continue
                # Le motif a ete lu UNE FOIS par candidat, avant les deux
                # sites d'ecartement : il est lu dans l'instantane local
                # (ZERO requete) et sert a nommer la cause.
                reason = delivered_signal_reason(
                    it, args.lane, counted_probe, state["failures"],
                    counted_merged_pr_probe, counted_revocation_probe,
                    skip_marker=marker_expired,
                    skip_merged_pr=merged_pr_expired)
                # #26364 (T7) : la DECISION du signal de livraison (et sa
                # FORME) est dans le module pur.
                decision = picker_belt_replacements.delivery_signal_decision(
                    reason, motif, delivery_grammar.MOTIF_SUFFIX)
                if decision.verdict == picker_belt_replacements.VERDIKT_ECARTE:
                    belt_withheld.append((it, decision.motif))
                    continue
                # #16589/#21757 : la sonde de PR couvrante vient APRES le filtre
                # de livraison -- un travail deja livre prime sur un travail en
                # cours -- et seulement sur les candidats SURVIVANTS. Sans cet
                # appel, le tapis sert une issue dont une PR ouverte porte deja
                # le travail : la voie ponderee l'ecartait, le tapis non.
                cover = open_cover_reason(
                    it, counted_cover_probe,
                    state.setdefault("cover_failures", []))
                # #26364 (T7) : la DECISION de la PR couvrante (et sa FORME)
                # est dans le module pur.
                decision = picker_belt_replacements.cover_decision(cover)
                if decision.verdict == picker_belt_replacements.VERDIKT_ECARTE:
                    belt_withheld.append((it, decision.motif))
                    continue
            elif it.get("klass") == "umbrella" and not args.include_delivered:
                # Umbrella livree : le MARQUEUR DE CONTENEUR pose dans le dernier
                # commentaire (`[INFO] candidate-delivered`) dit « plus rien a
                # faire DEDANS ». C'est un MARQUEUR DE COMMENTAIRE, pose par une
                # lane apres avoir mesure le conteneur -- et il se distingue du
                # LABEL `candidate-delivered`, que le workflow advisory pose
                # mecaniquement des qu'une PR d'arc merge : sur une umbrella qui
                # accumule des PRs, ce label n'est PAS un verdict de fermeture et
                # n'ecarte donc rien ici.
                #
                # Mesure du 2026-10-26 (#17528) : le meme EPIC a ete servi
                # quatre fois en cinq jours (21/10, 22/10, 25/10 x2) et quatre
                # lanes y ont repose le meme marqueur -- le tapis le resservait
                # malgre le marqueur, parce que le filtre de livraison ne
                # s'appliquait qu'a l'urne `grain`. La lecture est HORS budget de
                # sonde (1 requete, comme le filtre recent) et reste fail-OPEN :
                # une lecture en echec laisse l'umbrella servable.
                if expired() and not marker_read_is_local(n):
                    deadline_unprobed.add(n)
                    recent = False
                else:
                    recent = user_container_marker_probe(n)
                # #26364 (T7) : la DECISION du marqueur de CONTENEUR (et
                # sa FORME) est dans le module pur ; l'organe garde la LECTURE.
                decision = picker_belt_replacements.container_decision(recent)
                if decision.illisible:
                    # La lecture a ECHOUE (reseau, 403, payload illisible) : l'etat
                    # de livraison du CONTENEUR est INCONNU, pas « libre ». Le
                    # fail-OPEN reste assume (le candidat est servi -- on ne refuse
                    # pas un grain faute d'avoir pu lire un commentaire), mais le
                    # SILENCE ne l'est pas : le numero est reporte, exactement
                    # comme `claim_unread` le fait pour le claim (#20265).
                    # Mesure #17528 (2026-10-26) : le conteneur portait un
                    # marqueur `[INFO] candidate-delivered` et la LECTURE a echoue
                    # -- le tapis a resservi un conteneur deja livre, et rien dans
                    # la sortie ne distinguait ce cas d'un conteneur libre.
                    state.setdefault("container_unread", []).append(n)
                if decision.verdict == picker_belt_replacements.VERDIKT_ECARTE:
                    state["recent_filtered"] += 1
                    belt_withheld.append((it, decision.motif))
                    continue
            # FREE, FREE_STALE, OWNED_BY_ME, ERROR -- servable.
            # ERROR (check indisponible, parse rate...) est servable par
            # defaut : on ne peut pas refuser un grain faute d'avoir pu
            # verifier son claim, ce serait introduire un faux BLOQUE.
            # Le fail-OPEN est assume, le SILENCE ne l'est pas (#20265) : un
            # candidat servi sur une lecture en echec part avec un statut de
            # claim INCONNU, et rien ne le distinguait d'un claim verifie libre.
            # Le signal de livraison annoncait deja sa lecture ratee ; le claim
            # le fait ici, au moment ou le candidat est retenu.
            # #26364 (T7) : la DECISION « ce claim illisible se dit-il ? »
            # est dans le module pur.
            if picker_belt_replacements.claim_illisible(
                    code, code_illisible=CLAIM_CODE_ERROR, lane=args.lane):
                state["claim_unread"].append(n)
            # Gate GPU (#22747) : meme verdict, meme fail-CLOSED sur cible
            # resolue, meme motif nomme que sur la voie ponderee -- le tapis est
            # le chemin que le `/continue` emprunte (`--belt`), c'etait donc la
            # ou le defaut aurait ete le plus visible. Sans cible declaree, le
            # grain est servi et le fait est rapporte dans `etat` (revue #22939
            # point 1 : ecarter tout le genre retirait 41 grains sans proteger
            # un seul device).
            gpu_cause = gpu_gate_reason(
                it, args, gpu_probe,
                state.setdefault("gpu_target_unresolved", []))
            # #26364 (T7) : la DECISION du gate GPU (et sa FORME) est dans
            # le module pur ; l'organe garde la MESURE (la lecture du ledger).
            decision = picker_belt_replacements.gpu_decision(gpu_cause)
            if decision.verdict == picker_belt_replacements.VERDIKT_ECARTE:
                belt_withheld.append((it, decision.motif))
                continue
            if n in deadline_unprobed:
                # #22983 -- fail-CLOSED : une sonde n'a pas pu etre emise
                # (mur de temps atteint). Servir ce candidat serait un
                # fail-OPEN par mur de temps : il est ecarte, et la
                # raison est nommee.
                belt_withheld.append(
                    (it, picker_belt_replacements.deadline_entry()))
                continue
            if n in budget_unprobed:
                # c2817 -- le PLAFOND DE SONDES ne peut plus servir un
                # candidat NON VERIFIE. Le mur de temps ecarte deja le
                # candidat (#22983) ; le plafond le servait en fail-OPEN, et
                # la lane recevait alors « ACTION REQUISE : poser [CLAIMED] »
                # sur un travail dont la livraison n'avait pas ete lue
                # (mesure c3128 : #23500, #25375, deja livres -- un claim
                # pose dessus relockait l'issue pour toute la flotte).
                # Ici le candidat est ECARTE comme le mur, avec un motif
                # nomme : « a sonder ». Le tapis ne refuse pas de grain --
                # il le remplace dans la meme urne, comme les autres
                # ecartements.
                state.setdefault("budget_unprobed", []).append(n)
                belt_withheld.append(
                    (it, picker_belt_replacements.probe_budget_entry()))
                continue
            belt_picks.append(it)
        # #25522 point 4 : la sortie doit dire CE QUE la boucle a couvert,
        # pas seulement ce qu'elle a rendu. Deux nombres : les positions
        # parcourues (la fenetre reellement vue) et les livraisons en
        # attente (les candidats ecartees par le filtre de livraison --
        # un travail deja rendu ou en cours, que l'urne `delivered` sert).
        # Sans eux, « 0 retenu » est muet : la lane ne peut pas distinguer
        # « le pool est vide » de « les 70 positions vues etaient toutes
        # livrees ».
        state["service_positions"] = positions
        # #26364 (T7) : le COMPTE des livraisons en attente est dans le
        # module pur -- c'est lui qui porte le prefixe `LIVRAISON`.
        state["pending_deliveries"] = (
            picker_belt_replacements.count_pending_deliveries(belt_withheld))
        return belt_picks, belt_withheld, state


    finally:
        # #21436 -- l'echeance du tapis ne survit pas a la boucle : les appels
        # directs a `check_claims` / `has_recent_delivery_marker` (tests, usages
        # hors tapis) retrouvent leur timeout plein. En finally, pas en fin de
        # boucle : une exception levee entre l'armement et la sortie laisserait
        # sinon le mur pose pour le reste du process -- et c'est precisement le
        # cas in-process que les tests exercent (#23340 point 2).
        _BELT_DEADLINE[0] = _previous_belt_deadline


# --- le compte REEL des issues ouvertes (#23174) -----------------------------

# `len(pool)` n'est PAS le compte des issues ouvertes : le pool est une VUE
# (filtres d'admission, urnes, troncature de la voie REST). Le mandat user
# du 30/10 porte sur les issues OUVERTES, pas sur la vue du tapis : un veto
# compare a la vue peut se lever alors que le depot est encore au-dessus du
# seuil. Le compte se mesure donc A PART -- une seule requete, sur le quota
# de RECHERCHE (distinct du quota core du listing), et un seul resultat par
# process.
_OPEN_COUNT_CACHE: dict[str, object] = {"done": False, "value": None}

# Le plafond de `total_count` cote GitHub : au-dela, la reponse plafonne et
# ne dit plus le compte exact. Un compte plafonne est traite comme
# « au moins 1000 » -- c'est au-dessus du seuil du veto, donc la seule
# lecture qui ne change pas la decision.
_OPEN_COUNT_CAP = 1000


def measure_open_issue_count() -> int | None:
    """Le nombre d'issues ouvertes du depot, MESURE.

    Rend ``None`` quand la mesure est impossible (quota, reseau, reponse
    inattendue) : l'appelant retombe alors sur la taille du pool et le dit.
    Une mesure impossible ne vaut jamais ZERO -- zero ecarterait tout.
    """
    if _OPEN_COUNT_CACHE.get("done"):
        return _OPEN_COUNT_CACHE.get("value")  # type: ignore[return-value]
    count: int | None = None
    try:
        out = subprocess.run(
            ["gh", "api",
             f"search/issues?q=repo:{REPO}+type:issue+state:open&per_page=1"],
            capture_output=True, text=True, encoding="utf-8", check=True,
            timeout=_clamp_timeout(30),
        ).stdout
        payload = json.loads(out)
        if isinstance(payload, dict):
            total = payload.get("total_count")
            if isinstance(total, int) and not isinstance(total, bool):
                count = min(total, _OPEN_COUNT_CAP)
    except Exception:  # noqa: BLE001 - une mesure impossible ne vaut pas zero
        count = None
    _OPEN_COUNT_CACHE["done"] = True
    _OPEN_COUNT_CACHE["value"] = count
    return count


def open_count_for_gates(pool_size: int) -> tuple[int, str]:
    """Le compte a comparer au seuil, et sa source.

    Le compte mesure est le compte REEL des issues ouvertes ; a defaut de
    mesure, on retombe sur la taille du pool (fail-OPEN sur le veto : une
    mesure impossible ne doit pas ecarter un grain que la mesure reelle
    ecarterait, ni en servir un que la mesure reelle servirait).

    Sous pytest, la mesure n'est PAS tentee : la surface reseau du tapis
    est stubee par les tests, et une requete reelle depuis un test est une
    panne de la suite, pas une mesure (cf `forbid_shell_escape` et le meme
    garde pour le cache des PRs ouvertes).
    """
    n = None
    if "PYTEST_CURRENT_TEST" not in os.environ:
        n = measure_open_issue_count()
    if n is None:
        return pool_size, "pool (compte reel indisponible)"
    return n, "mesure"


def _belt_delivery_status(item: dict) -> str:
    """Statut court affiche sur chaque ligne servie par le tapis."""
    klass = item.get("klass", "grain")
    if klass == "delivered":
        return "livre"
    if klass == "grain":
        return "libre"
    return "servable"


def creation_budget_gate(pool: list[dict], *,
                         open_count: int | None = None) -> dict[int, str]:
    """#23174 -- les grains de creation a ecarter, avec la cause nommee.

    Rend ``{numero: cause}``. Vide quand rien n'est ecarte.

    Le contrat est **fail-OPEN a triple** : module absent, etat absent ou
    illisible, catalogue du depot inconnu -> aucun grain n'est ecarte. Un
    `git` muet ou un compteur qui n'a pas tourne ne doivent JAMAIS vider le
    tapis : le regime ralentit la creation, il ne l'arrete pas.

    La cause nommee est `BUDGET CRÉATION` (accent compris) : elle doit se
    retrouver telle quelle dans le journal de tirage et dans la sortie JSON.

    `open_count` est le compte des issues ouvertes a comparer au seuil du
    veto : par defaut la porte prend la taille du pool, mais l'appelant lui
    passe le compte REEL mesure (cf `open_count_for_gates`).
    """
    try:
        import creation_budget as cb
    except Exception:  # noqa: BLE001 - module absent = porte inactive
        # T3-d (#26104) : le module vit dans scripts/ci/ -- amorcage du
        # repertoire de famille, meme motif que tirage_journal/origami_parking.
        try:
            sys.path.insert(0, os.path.join(
                os.path.dirname(os.path.abspath(__file__)), "ci"))
            import creation_budget as cb  # type: ignore[no-redef]
        except Exception:  # noqa: BLE001 - module absent = porte inactive
            return {}
    try:
        return cb.creation_gate(pool, open_count=open_count)
    except Exception:  # noqa: BLE001 - une porte qui leve n'ecarte personne
        return {}


def _log_tirage_safe(*, lane, candidates, retained, urn, mode):
    """Geste 5 #18203 : consigner le tirage dans le journal inter-process.

    Best-effort par construction : le journal est une COUCHE
    D'OBSERVABILITE, pas un gate -- un defaut d'ecriture (chemin non
    inscriptible, verrou fichier expire) ne doit jamais priver la lane
    du grain que la commande vient de lui rendre.

    Sous pytest, la consigne est INERTE sans ``TIRAGE_JOURNAL_PATH``
    explicite (meme commutateur d'environnement que le cache et la sonde
    delivered, cf main()) : un test unitaire n'ecrit pas dans le state
    dir machine. Un test qui veut le journal pose la variable vers un
    chemin temporaire.
    """
    if tirage_journal is None:
        print("(journal de tirage indisponible : module absent)",
              file=sys.stderr)
        return None
    if ("PYTEST_CURRENT_TEST" in os.environ
            and not os.environ.get("TIRAGE_JOURNAL_PATH")):
        return None
    try:
        record = tirage_journal.log_tirage(
            lane=lane, candidates=list(candidates), retained=retained,
            urn=urn, mode=mode)
    except Exception as exc:  # noqa: BLE001 - observabilite best-effort
        print(f"(journal de tirage NON ECRIT : {exc})", file=sys.stderr)
        return None
    print(f"(journal de tirage : draw_id={record.draw_id} mode={mode} "
          f"retenu={retained} candidats={len(list(candidates))})",
          file=sys.stderr)
    return record


# #26926 : le tapis lourd ne sert plus de grains aux lanes. Il mettait ~240 s a
# rendre des grains non verifies (livres, couverts, chantiers coordinateur), et
# la consigne ecrite n'a pas suffi : une lane qui le tirait de memoire repartait
# pour quatre minutes de propositions bloquantes. Le refus vit donc dans
# l'organe : un `--belt` sans `--diagnostic` rend la main tout de suite et
# nomme le tapis rapide. La variable d'environnement sert aux tests, qui
# exercent le tapis lourd comme outil de diagnostic.
HEAVY_BELT_DIAGNOSTIC_ENV = "COURSIA_HEAVY_BELT_DIAGNOSTIC"
FAST_BELT_COMMAND = "python scripts/coordination/tapis_rapide.py --lane {lane} --json"


def heavy_belt_refusal(lane: str | None) -> dict:
    """Le refus du tapis lourd, avec la commande qui le remplace."""
    commande = FAST_BELT_COMMAND.format(lane=f'"{lane}"' if lane else "<machine:workspace>")
    return {
        "mode": "tapis-lourd-refuse",
        "issue": 26926,
        "raison": ("le tapis lourd ne sert plus de grains (240 s, grains non "
                   "verifies) ; le tirage passe par le tapis rapide"),
        "commande": commande,
        "diagnostic": "--diagnostic (ou %s=1) pour un usage de diagnostic"
                      % HEAVY_BELT_DIAGNOSTIC_ENV,
    }


def main(argv: list[str] | None = None) -> int:
    # Console Windows cp1252 : un titre d'issue portant un caractere hors table
    # (fleche U+2192 etc.) fait crasher le print en UnicodeEncodeError et perd
    # le tirage entier. UTF-8 + replace : le titre s'affiche degrades, le
    # tirage vit.
    for _stream in (sys.stdout, sys.stderr):
        if hasattr(_stream, "reconfigure"):
            _stream.reconfigure(encoding="utf-8", errors="replace")
    warn_gh_identity: bool = False
    # #25522 : le picker dit qu'il est PERIME. La mesure est LOCALE (deux
    # blob SHA) et ne coute aucun reseau ; l'avertissement sort sur stderr,
    # parce que le stdout porte le document JSON et un en-tete de sortie
    # teste par ailleurs.
    # #25082 (cette branche) : le `pin_gh_token()` reste plus bas, APRES le
    # parse d'arguments et apres le retour du mode rejeu -- le mode rejeu
    # n'epingle jamais de jeton (revue Hermes 5830473523). On ne remonte donc
    # pas l'appel de main ici : la resolution garde l'avertissement de
    # perimetrisation (nouveau sur main) et preserve l'ordre de la branche.
    stale_picker = picker_stale_state()
    if stale_picker.get("stale"):
        print("[PICKER PERIME] le picker local differe d'origin/main "
              f"(blob local {(stale_picker.get('local') or '')[:12]} vs "
              f"origin/main {(stale_picker.get('origin_main') or '')[:12]}) "
              "-- le tirage tourne avec un contrat perime. Corriger par "
              "`git fetch origin && git merge --ff-only origin/main` dans le "
              "checkout de la lane, puis rejouer le tirage.",
              file=sys.stderr)
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lane", default=None,
                    help="machine:workspace, ex. myia-po-2026:CoursIA (requis hors --orphans-report)")
    ap.add_argument("--gpu-entity", dest="gpu_entity", action="append",
                    default=[], metavar="<machine>#gpu<n>",
                    help="entite GPU device que ce tirage peut offrir ; "
                         "option repetable. Elle sert quand le corps du "
                         "candidat ne designe pas sa cible : la premiere "
                         "valeur est consultee. Sans cible (ni ligne dediee "
                         "`GPU: <machine>#gpu<n>`, ni entite unique dans le "
                         "corps, ni cette option), le grain GPU-bound est "
                         "SERVI et le fait est nomme "
                         "(`[INFO gpu-reservation target-unresolved]`) ; "
                         "plusieurs entites distinctes le font ECARTER "
                         "(verdict TARGET_AMBIGUOUS)")
    ap.add_argument("--prev-genre", action="append", default=[],
                    metavar="GENRE[,GENRE...]",
                    help="genres deja consommes dans la session ; option repetable "
                         "ou separee par virgules (tous penalises au tirage)")
    ap.add_argument("--csv-state", dest="csv_state", default=None,
                    metavar="PATH",
                    help="#14591 Volet A : chemin d'un CSV d'etat par lane. "
                         "Si la lane a une entree (lane,last_genres,last_ts ; genres "
                         "separes par |, ancien scalaire accepte), le picker auto-applique "
                         "--prev-genre sans qu'il faille le "
                         "passer en argument. Defaut : aucun.")
    ap.add_argument("--write-state", dest="write_state",
                    choices=("none", "candidate"), default=None,
                    help="#14591 Volet A : ecrire le CSV au moment du tirage "
                         "('candidate'). Defaut : aucun. L'ancien choix 'merged' "
                         "etait un no-op et a ete retire (#14704).")
    ap.add_argument("--grains", type=int, default=4,
                    help="candidats urne 'grain' (defaut 4, plafonne a 200 -- "
                         "#21436 : le grain le plus ripe reste servi en tete "
                         "quel que soit ce nombre, le tri precede le slice)")
    ap.add_argument("--belt-time-budget", dest="belt_time_budget", type=float,
                    default=float(os.environ.get("PICK_BELT_TIME_BUDGET_S") or 240),
                    help="#21436 mur de temps du mode --belt, en SECONDES pour la "
                         "BOUCLE de sondage (pas par etape) : passe l'echeance, "
                         "la boucle cesse de sonder et ECARTE les candidats "
                         "dont aucune sonde n'a pu etre emise (fail-CLOSED, "
                         "raison nommee dans `withheld`), au lieu de les "
                         "servir ; le mur reste signale (`time_budget_hit`). "
                         "#25449 le mur s'arme a l'ENTREE de la boucle : les "
                         "phases qui la precedent (chargement du pool, "
                         "reparation, claims, settle) ne le consomment plus, "
                         "elles ont leur PROPRE plafond "
                         "(`PICK_BELT_POOL_CEILING_S`, defaut 900 s) ; son "
                         "depassement arrete le run en nommant la phase qui a "
                         "consomme le budget (code de sortie 3). La valeur ne "
                         "borne donc plus une duree totale de run. Defaut : "
                         "PICK_BELT_TIME_BUDGET_S, ou 240 s. 0 desactive le "
                         "mur (boucle ET plafond d'amont).")
    ap.add_argument("--no-dead-head-rotation", dest="dead_head_rotation",
                    action="store_false", default=True,
                    help="tapis (mandat user 2026-11-11) : ne PAS envoyer en "
                         "queue les tetes mortes de la lane -- issues que le "
                         "journal de tirage de la machine montre servies a "
                         "cette lane au moins --dead-head-draws fois en "
                         "--dead-head-hours heures sans visite depuis. Les "
                         "lanes d'urne (coordinateur, adjoint, secretaire) les "
                         "voient nommees dans `dead_heads` sans rotation.")
    ap.add_argument("--dead-head-hours", dest="dead_head_hours", type=float,
                    default=DEAD_HEAD_HOURS,
                    help="fenetre du journal lue par la rotation des tetes "
                         f"mortes (defaut {DEAD_HEAD_HOURS:g} h)")
    ap.add_argument("--dead-head-draws", dest="dead_head_draws", type=int,
                    default=DEAD_HEAD_DRAWS,
                    help="services sans visite qui font une tete morte "
                         f"(defaut {DEAD_HEAD_DRAWS}, espaces d'au moins "
                         f"{DEAD_HEAD_MIN_GAP_MIN:g} min)")
    ap.add_argument("--umbrellas", type=int, default=2, help="candidats urne 'umbrella' (defaut 2)")
    ap.add_argument("--delivered", type=int, default=2, help="candidats urne 'delivered' (defaut 2)")
    ap.add_argument("--reroll", type=int, default=0, help="decale la graine pour un nouveau tirage")
    ap.add_argument("--belt-merge-only", dest="belt_merge_only",
                    action="store_true",
                    help="tapis : ne compter comme visite que le merge d'une "
                         "PR citant l'issue (ordre d'avant le 2026-10-04 ; "
                         "par defaut, un claim et la creation d'une sous-issue "
                         "comptent aussi)")
    ap.add_argument("--belt", action="store_true",
                    help="#18832 mode 'tapis roulant' : trie le pool ouvert "
                         "par classe de service -- une issue jamais servie "
                         "creeee dans sa premiere semaine (7 jours par defaut) "
                         "passe en tete ; au-dela, elle rejoint la file des "
                         "items deja servis, trie par createdAt, comme eux par "
                         "date de derniere livraison -- puis par createdAt puis "
                         "par numero. Pas de ponderation, pas d'urne. Les gardes "
                         "(rouge, WIP, secheresse) restent en tete et rende la "
                         "file comme rappel, jamais comme motif de vide. "
                         "#26926 : sans --diagnostic, refuse et nomme le "
                         "tapis rapide (tapis_rapide.py).")
    ap.add_argument("--diagnostic", action="store_true",
                    help="#26926 : autorise le tapis lourd (--belt) pour un "
                         "diagnostic ; il ne sert plus de grains aux lanes")
    ap.add_argument("--belt-replay-export", default=None, metavar="PATH",
                    help="#25082 : exporter hors depot les entrees preparees "
                         "par un tapis live pour un rejeu deterministe. Requiert "
                         "--belt ; ne valide pas un service effectif.")
    ap.add_argument("--belt-replay-input", default=None, metavar="PATH",
                    help="#25082 : simuler le classement depuis un export "
                         "prepare ; aucun appel GitHub ni claim n'est emis.")
    ap.add_argument("--belt-replay-at", default=None, metavar="ISO-UTC",
                    help="#25082 : date exacte de l'export a rejouer. Requise "
                         "avec --belt-replay-input.")
    ap.add_argument("--report", action="store_true",
                    help="avec --belt : affiche deux nombres - ecart maximal (en "
                         "jours) depuis la derniere visite sur les issues "
                         "ouvertes, et nombre d'issues fermees sur 7 j. Mode "
                         "rapport, pas de tirage.")
    ap.add_argument("--board-write", dest="board_write", default=None,
                    metavar="PATH",
                    help="#20053 producteur : ecrit la tete du tapis dans PATH "
                         "(JSON versionne, horodatage UTC, < 10 Ko) et imprime "
                         "l'appel MCP de publication. A combiner avec --belt.")
    ap.add_argument("--board-head", dest="board_head", type=int,
                    default=BOARD_HEAD_DEFAULT,
                    help=f"producteur : nombre d'items de la tete publiee "
                         f"(defaut {BOARD_HEAD_DEFAULT}).")
    ap.add_argument("--board-export", dest="board_export", default=None,
                    metavar="PATH",
                    help="#20053 consommateur : sert la tete depuis l'instantane "
                         "PATH au lieu de recalculer le tapis. UN seul controle "
                         "vivant (check_lane_claim) sur le candidat retenu ; "
                         "retour au calcul local si l'instantane est perime, "
                         "malforme, ou si le candidat retenu est tenu.")
    ap.add_argument("--board-max-age", dest="board_max_age", type=float,
                    default=BOARD_DEFAULT_MAX_AGE_MIN, metavar="MIN",
                    help=f"consommateur : age maximal accepte de l'instantane, "
                         f"en minutes (defaut {BOARD_DEFAULT_MAX_AGE_MIN:.0f}).")
    ap.add_argument("--no-check-claims", dest="check_claims",
                    action="store_false",
                    help="ne pas verifier les claims sur les tires "
                         "(par defaut : verifie, et remplace les tenus)")
    ap.add_argument("--red-hours", type=float, default=RED_HOURS_DEFAULT,
                    help=f"seuil du garde 'reparer son rouge d'abord' (defaut {RED_HOURS_DEFAULT} h)")
    ap.add_argument("--red-count", type=int, default=RED_COUNT_DEFAULT,
                    help=f"nombre de rouges simultanees qui refuse le tirage "
                         f"quel que soit leur age (defaut {RED_COUNT_DEFAULT})")
    ap.add_argument("--red-budget", type=float, default=RED_BUDGET_DEFAULT,
                    metavar="SECONDES",
                    help=f"budget mural de la commande entiere, arme avant le "
                         f"traitement et partage par toutes les phases ; la "
                         f"reparation B.0 consomme ce meme reste, les PRs non "
                         f"atteintes sont NON EVALUEES, jamais claires ; "
                         f"0 = non borne (defaut {RED_BUDGET_DEFAULT:.0f} s)")
    ap.add_argument("--wip-cap", type=int, default=WIP_CAP_DEFAULT, metavar="N",
                    help=f"plafond de WIP par lane (Q41) : au-dela de N PRs "
                         f"ouvertes attribuees par tag, brouillons compris, la "
                         f"lane recoit sa file au lieu d'un grain neuf -- le "
                         f"temps de passage est WIP / debit (loi de Little). "
                         f"(defaut {WIP_CAP_DEFAULT} ; 0 desactive le garde)")
    ap.add_argument("--saturation-hours", type=float, default=None,
                    help="#12830 : seuil du declencheur file-saturation (defaut "
                         f"= --red-hours, soit {RED_HOURS_DEFAULT} h). Separe de "
                         "--red-hours pour ne pas confondre les deux causes "
                         "(rouge substance vs file-saturated infra-side).")
    ap.add_argument("--dwell-hours", type=float, default=DWELL_HOURS_DEFAULT,
                    help="delai avant qu'une issue neuve soit consommable "
                         f"(defaut {DWELL_HOURS_DEFAULT:.0f} h ; 0 desactive le garde)")
    ap.add_argument("--epic-delivery-cap", type=int,
                    default=EPIC_LANE_DELIVERY_CAP_DEFAULT, metavar="K",
                    help="#21067 tranche 1 : l'ITEM servi sur lequel cette "
                         "lane a K livraisons EN VOL (PRs ouvertes citant "
                         "l'item + PRs mergees sur "
                         f"{LANE_RECORD_WINDOW_DAYS} j) sort du tirage POUR "
                         f"ELLE (defaut {EPIC_LANE_DELIVERY_CAP_DEFAULT} ; 0 "
                         "desactive la cle « item »). Les autres lanes le "
                         "voient toujours, et le tapis nomme ce qu'il ecarte.")
    ap.add_argument("--epic-family-cap", type=int,
                    default=EPIC_FAMILY_DELIVERY_CAP_DEFAULT, metavar="K",
                    help="#21067 tranche 1 : la FAMILLE (l'EPIC parent de "
                         "l'item servi) sur laquelle cette lane a K livraisons "
                         "en vol sort du tirage POUR ELLE (defaut "
                         f"{EPIC_FAMILY_DELIVERY_CAP_DEFAULT} ; 0 desactive "
                         "la cle « famille »). La cle est plus large que "
                         "l'item, le seuil l'est aussi : deux livraisons "
                         "n'evacuent pas une famille entiere.")
    ap.add_argument("--delivery-boost-max", type=float, default=0.0,
                    help="#15491 Phase 1 : plafond du facteur d'age de derniere "
                         "livraison des umbrellas (defaut 0 = inactif, kill "
                         "switch ; activation proposee a 0.5 apres calibration)")
    ap.add_argument("--admit-reason", default=None, metavar="TEXTE",
                    help="passer outre le garde d'admission -- exige une "
                         "justification ECRITE, a reporter sur l'issue")
    ap.add_argument("--belt-validate", dest="belt_validate", default=None,
                    choices=("auto", "on", "off"),
                    help="#20923 : verification live des candidats du tapis "
                         "par `gh issue view` (drop si 404 ou fermee). "
                         "Defaut `auto` : active en mode WARN GH-IDENTITY, "
                         "inactive sinon. `on` la force en nominal (cout : "
                         "1 requete / candidat de la poignee de tete). "
                         "`off` la desactive meme en WARN.")
    ap.add_argument("--admissible", type=int, default=None, metavar="ISSUE",
                    help="mode verdict : cette issue est-elle consommable "
                         "maintenant ? sortie 0 = oui, 1 = non. A appeler AVANT "
                         "de dispatcher ou de claim, quel que soit le chemin de "
                         "selection (steer inclus).")
    ap.add_argument("--ignore-red", action="store_true",
                    help="passer outre le garde -- exige une justification ECRITE sur la PR concernee")
    ap.add_argument("--ignore-creation-budget", action="store_true",
                    help="#23174 : passer outre le BUDGET DE CREATION "
                         "(la porte `BUDGET CRÉATION`). Exige une justification "
                         "ECRITE : le regime ralentit la creation, il ne "
                         "l'arrete pas -- on ne le contourne que par ecrit, "
                         "jamais en silence.")
    ap.add_argument("--ignore-wip", action="store_true",
                    help="passer outre le plafond de WIP (Q41) -- exige "
                         "--wip-reason '<justification ECRITE>' : contrairement "
                         "a --ignore-red, le plafond n'a pas de PR particuliere "
                         "ou poser la justification")
    ap.add_argument("--wip-reason", default=None, metavar="TEXTE",
                    help="justification ECRITE de --ignore-wip, a reporter sur "
                         "l'issue retenue. Distincte de --admit-reason, qui "
                         "leverait aussi le garde d'admission")
    ap.add_argument("--drought-run", type=int, default=DROUGHT_RUN_DEFAULT,
                    metavar="N",
                    help="merges consecutifs sans genre CONTENU a partir "
                         "desquels le tirage est restreint au CONTENU "
                         "(defaut %(default)s)")
    ap.add_argument("--ignore-drought", action="store_true",
                    help="passe outre la restriction CONTENU. A justifier "
                         "PAR ECRIT aupres du coordinateur -- elle ne se "
                         "prend pas en silence.")
    ap.add_argument("--cache", choices=("auto", "off", "refresh"), default="auto",
                    help="cache des payloads GitHub partages (defaut auto)")
    ap.add_argument("--cache-dir", type=pathlib.Path, default=None,
                    help="repertoire cache explicite (utile aux tests/diagnostics)")
    ap.add_argument("--cache-status", action="store_true",
                    help="affiche hit/miss/refresh/stale/bypass en sortie texte")
    ap.add_argument("--exclude-issue", action="append", default=[], metavar="N[,N...]",
                    help="ecarte des issues deja refutees ; option repetable")
    ap.add_argument("--require-label", action="append", default=[], metavar="LABEL[,LABEL...]",
                    help="exige tous ces labels, sans distinction de casse")
    ap.add_argument("--exclude-label", action="append", default=[], metavar="LABEL[,LABEL...]",
                    help="ecarte si au moins un de ces labels est present")
    ap.add_argument("--min-age-days", type=int, default=None)
    ap.add_argument("--max-age-days", type=int, default=None)
    ap.add_argument("--min-idle-days", type=int, default=None)
    ap.add_argument("--max-idle-days", type=int, default=None)
    ap.add_argument("--urns", default="grain,umbrella,delivered",
                    help="urnes admises : grain,umbrella,delivered")
    ap.add_argument("--include-delivered", dest="include_delivered",
                    action="store_true",
                    help="ne PAS ecarter de l'urne grain les issues "
                         "portant un signal de livraison (label "
                         "candidate-delivered ou commentaire [INFO] "
                         "candidate-delivered), NI les grains couverts "
                         "par une PR ouverte (#16589 : meme rang que "
                         "candidate-delivered) -- echappatoire nommee "
                         "pour les DEUX rangs d'exclusion, typiquement "
                         "pour une lane habilitee a fermer")
    ap.add_argument("--json", action="store_true", help="sortie machine")
    ap.add_argument("--orphans-report", action="store_true",
                    help="mode rapport : PRs bloquees sans tag Grain lisible, groupees par "
                         "auteur (routage coordinateur, #13086). Ne tire PAS de grain.")
    ap.add_argument("--apply-comment", type=int, default=None, metavar="ISSUE",
                    help="avec --orphans-report : upsert du commentaire marker-guarde sur "
                         "l'issue N (defaut : dry-run, impression seule)")
    ap.set_defaults(check_claims=True)
    args = ap.parse_args(argv)
    if args.belt and not (args.diagnostic
                          or os.environ.get(HEAVY_BELT_DIAGNOSTIC_ENV) == "1"):
        refus = heavy_belt_refusal(args.lane)
        if args.json:
            print(json.dumps(refus, ensure_ascii=False, indent=2))
        else:
            print(f"REFUS (#26926) : {refus['raison']}.\n"
                  f"Tirer : {refus['commande']}\n"
                  f"Diagnostic seulement : {refus['diagnostic']}.")
        return 2
    args.prev_genre = sorted(normalize_prev_genres(args.prev_genre))
    # #21436 : la borne de --grains est enforcee, pas seulement documentee.
    # Au-dela, la fenetre de service (grains*5+50) explose le mur de temps
    # du tapis ; en dessous de 1, le slice viderait la sortie (le tri
    # precedent le slice garantit par ailleurs 0 faux negatif sur un grain
    # ripe quel que soit ce nombre -- cf test_pick_idle_grain_21436_grains).
    if not 1 <= args.grains <= 200:
        ap.error("--grains doit valoir entre 1 et 200 (defaut 4)")
    if args.apply_comment is not None and not args.orphans_report:
        ap.error("--apply-comment n'a de sens qu'avec --orphans-report")
    # Q41 : l'echappatoire du plafond de WIP est AUDITEE a la difference de
    # --ignore-red (dont la justification vit sur la PR concernee) : le
    # plafond n'a pas de PR particuliere ou ecrire, donc la justification
    # passe --wip-reason ou ne se prend pas. Pas --admit-reason : elle leve
    # aussi le garde d'admission, et passer le plafond ne doit pas ouvrir en
    # silence les issues retenues par un claim ou un DWELL.
    if args.ignore_wip and not args.wip_reason:
        ap.error("--ignore-wip exige --wip-reason '<justification ECRITE>'")
    if args.wip_reason and not args.ignore_wip:
        ap.error("--wip-reason n'a de sens qu'avec --ignore-wip")
    if args.wip_cap < 0:
        ap.error("--wip-cap doit etre positif ou nul (0 desactive le garde)")
    if not args.lane and not args.orphans_report and args.admissible is None \
            and not args.belt_replay_input:
        ap.error("--lane est requis (--orphans-report et --admissible s'en dispensent)")
    if args.belt_replay_input:
        if not args.belt_replay_at:
            ap.error("--belt-replay-input exige --belt-replay-at")
        if args.belt_replay_export:
            ap.error("--belt-replay-input et --belt-replay-export sont exclusifs")
        try:
            raw = pathlib.Path(args.belt_replay_input).read_text(encoding="utf-8")
            payload = json.loads(raw)
            result = replay_belt_weights(payload, args.belt_replay_at,
                                         head=args.grains)
        except (OSError, json.JSONDecodeError, BeltReplayError) as exc:
            print(json.dumps({"mode": "simulation-rejeu-ordre",
                              "error": str(exc), "draw": "aucun"},
                             ensure_ascii=False, indent=2))
            return 2
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0
    if args.belt_replay_at:
        ap.error("--belt-replay-at ne s'utilise qu'avec --belt-replay-input")
    if args.belt_replay_export and not args.belt:
        ap.error("--belt-replay-export requiert --belt")
    # #17418 Phase A : epingle le jeton machine AVANT tout appel gh — les
    # enfants (check_lane_claim, nits...) heritent via os.environ propage par
    # _utf8_child_env(). Warn-fort + poursuite : le FAIL bruyant est porte
    # par gh_identity --whoami et detect_shared_login.py (transition B/C).
    # #20923 : on capture aussi l'evenement dans un flag de portee main(),
    # parce que la defense en profondeur (validate_picks_live) doit savoir
    # si elle sert un environnement WARN ou un environnement nominal.
    try:
        gh_identity.pin_gh_token()
    except gh_identity.GhIdentityError as exc:
        warn_gh_identity = True
        print(f"GH-IDENTITY (WARN, poursuite sous compte actif): {exc}", file=sys.stderr)
    if args.report and not args.belt:
        ap.error("--report n'a de sens qu'avec --belt (mode rapport du tapis roulant)")
    # #20053 : les deux modes du tableau partage portent sur la TETE DU TAPIS.
    # Sans --belt, `--board-write` publierait un classement qui n'en est pas un,
    # et le repli de `--board-export` tomberait dans le tirage pondere -- un
    # autre résultat, sous le meme nom.
    if args.board_write and not args.belt:
        ap.error("--board-write ecrit la tete du tapis : --belt est requis")
    if args.board_export and not args.belt:
        ap.error("--board-export sert la tete du tapis : --belt est requis")
    for low_name, high_name in (
        ("min_age_days", "max_age_days"),
        ("min_idle_days", "max_idle_days"),
    ):
        low, high = getattr(args, low_name), getattr(args, high_name)
        if low is not None and low < 0:
            ap.error(f"--{low_name.replace('_', '-')} doit etre positif")
        if high is not None and high < 0:
            ap.error(f"--{high_name.replace('_', '-')} doit etre positif")
        if low is not None and high is not None and low > high:
            ap.error(
                f"--{low_name.replace('_', '-')} ne peut pas depasser "
                f"--{high_name.replace('_', '-')}"
            )
    try:
        excluded_issues = {int(value) for value in _csv_values(args.exclude_issue)}
    except ValueError:
        ap.error("--exclude-issue attend des numeros separes par des virgules")
    required_labels = set(_csv_values(args.require_label))
    excluded_labels = set(_csv_values(args.exclude_label))
    selected_urns = {value.casefold() for value in _csv_values([args.urns])}
    invalid_urns = selected_urns - URN_NAMES
    if not selected_urns or invalid_urns:
        detail = ", ".join(sorted(invalid_urns)) or "liste vide"
        ap.error(f"--urns invalide ({detail})")

    # #22630 -- le cache de reparation ne s'active QUE pour une invocation de
    # main, apres la validation des arguments. Les appels directs aux fetchers,
    # notamment par les tests historiques, restent sur la voie reseau d'avant.
    _activate_pass_snapshot(REPO)

    # #15069 : l'urne `delivered` prescrit une fermeture -- reservee au
    # coordinateur et a l'adjoint. Une lane worker ne la recoit JAMAIS :
    # demande explicite refusee, presence par defaut retiree avec un avis.
    try:
        selected_urns, delivered_notice = apply_delivered_urn_gate(
            args.lane, args.urns, ap.get_default("urns"), selected_urns)
    except ValueError as exc:
        ap.error(str(exc))
    if delivered_notice:
        # stderr : stdout porte un contrat JSON en mode --json (#15069).
        print(delivered_notice, file=sys.stderr)

    effective_cache_mode = args.cache
    if "PYTEST_CURRENT_TEST" in os.environ and args.cache_dir is None:
        effective_cache_mode = "off"
    # Sonde de livraison. Sous pytest, la sonde par defaut est INERTE : un
    # test unitaire ne doit pas emettre une requete `gh` par candidat tire.
    # Meme precedent d'environnement que le mode cache juste au-dessus ; un
    # test qui veut le signal l'injecte explicitement.
    delivered_probe = (
        delivered_probe_inert
        if "PYTEST_CURRENT_TEST" in os.environ and args.cache_dir is None
        else has_delivered_signal
    )
    # Sonde de couverture (#16589) : meme commutateur d'inertie sous pytest --
    # un test qui veut le signal l'injecte explicitement.
    # #21757 -- la sonde DECIDE sur l'enumeration COMPLETE des PRs ouvertes
    # (la recherche serveur, plafonnee a 20 resultats, ne fournit plus que
    # le descripteur).
    cover_probe = (
        open_cover_inert
        if "PYTEST_CURRENT_TEST" in os.environ and args.cache_dir is None
        else open_cover_signal_complete
    )
    delivered_state: dict = {"failures": [], "budget_hit": False,
                              "recent_filtered": 0}
    # Sonde de GEL (#19309) : meme commutateur d'inertie sous pytest que les
    # deux sondes ci-dessus. Le gel est un veto transversal -- toutes
    # classes -- et il est distinct de la sonde de livraison : un parapluie
    # n'herite pas des marqueurs de livraison de ses enfants.
    frozen_probe = (
        frozen_probe_inert
        if "PYTEST_CURRENT_TEST" in os.environ and args.cache_dir is None
        else has_frozen_marker
    )

    # Capacite dimensionnee pour le cache PAR TRANCHE (#19236) : la fenetre du
    # tapis (90 j) couvre ~30 tranches de 3 j, qui s'ajoutent aux entrees
    # pool / visites / series. Au plafond par defaut (32), les tranches les
    # plus anciennes seraient evincees (LRU par mtime) et re-telechargees au
    # tour suivant -- le cache par tranche serait annule par sa propre
    # pression. 64 laisse la marge d'un tour complet plus les autres entrees.
    payload_cache = PayloadCache(args.cache_dir, max_entries=64)
    cache_status: dict[str, dict[str, Any]] = {}
    # Observabilite du cache PAR TRANCHE (#19236) : combien de tranches
    # servies par le cache contre telechargees. Hors de `cache_status`, dont
    # le contrat est `nom -> verdict de cache` (cf fetch_merged).
    slice_stats: dict[str, int] = {}

    # #14591 Volet A : auto-appliquer --prev-genre depuis le CSV d'etat si
    # la lane y est connue. L'utilisateur peut toujours surcharger via
    # --prev-genre explicite (prioritaire sur le CSV).
    if args.csv_state and args.lane and not args.prev_genre:
        csv_genre, csv_ts = read_prev_genre_csv(args.csv_state, args.lane)
        if csv_genre:
            args.prev_genre = sorted(normalize_prev_genres(csv_genre))
            print(f"(prev-genre auto-applique depuis CSV : {csv_genre} "
                  f"(dernier grain @ {csv_ts}))", file=sys.stderr)

    # Mode rapport : le garde rouge (lane) ne concerne pas ce chemin -- la file
    # des orphelines est lane-independante et ce mode ne tire pas de grain.
    if args.orphans_report:
        body = build_orphans_comment(unattributed_blocked_prs())
        print(body)
        if args.apply_comment is not None:
            upsert_orphans_comment(args.apply_comment, body)
            print()
            print(f"[apply] commentaire marker-guarde mis a jour sur #{args.apply_comment}")
        return 0

    # Mode verdict : lane-independant, pas de tirage, pas de garde rouge --
    # la question posee est "ce grain-ci est-il consommable maintenant ?",
    # et elle doit pouvoir etre posee sur un grain STEERE, chemin par lequel
    # arrive l'essentiel du travail (mesure du 2026-08-29).
    if args.admissible is not None:
        pool, pool_error = fetch_pool(
            cache=payload_cache,
            cache_mode=effective_cache_mode,
            cache_status=cache_status,
        )
        # #17038 : ce mode repond « ce grain-ci est-il consommable maintenant ? ».
        # Sur un pool non lu, la seule reponse honnete est « je n'ai pas mesure » --
        # `1` dit deja « absente du pool », et le confondre ferait lire une panne
        # de transport comme une issue fermee.
        unmeasured = draw_verdict(pool_error)
        if unmeasured:
            print(unmeasured)
            print()
            return RC_POOL_UNMEASURED
        series, issue_to_family, series_err = fetch_series_visits(
            cache=payload_cache,
            cache_mode=effective_cache_mode,
            cache_status=cache_status,
            cache_ttl_seconds=SERIES_CACHE_TTL_SECONDS,
        )
        balance = zone_balance(series, issue_to_family, pool)
        stale = {
            name: entry for name, entry in cache_status.items()
            if entry.get("status") == "stale"
        }
        if stale:
            details = ", ".join(
                f"{name}: {entry.get('error') or 'refresh echoue'}"
                for name, entry in sorted(stale.items())
            )
            print(f"(cache STALE explicite : {details})", file=sys.stderr)
        hit = next((x for x in pool if x["number"] == args.admissible), None)
        if hit is None:
            print(f"#{args.admissible} : absente du pool ouvert "
                  "(fermee, ou au-dela de la limite de la requete).")
            return 1
        cause = admissibility(hit, balance, issue_to_family, args.dwell_hours)
        # #19309 -- le mode `--admissible` ne passait par AUCUN des filtres de
        # gel : il rendait `ADMISSIBLE` sur une issue gelee. Le gel est un
        # veto transversal, donc cette urine le voit aussi -- et la sortie le
        # dit, plutot que de laisser lire un `ADMISSIBLE` muet.
        gel_text = gel_cause_text(frozen_probe(hit["number"]))
        if gel_text:
            cause = (cause + " " + gel_text) if cause else gel_text
        if series_err:
            if (cache_status.get("series") or {}).get("status") == "stale":
                print(f"(saturation FRAICHE NON MESUREE : {series_err} -- "
                      "parite evaluee sur le payload stale explicitement signale)",
                      file=sys.stderr)
            else:
                print(f"(saturation de zone NON MESUREE : {series_err} -- "
                      "le volet parite n'a PAS ete evalue)", file=sys.stderr)
        print(f"#{hit['number']} {hit['title'][:70]}")
        print(f"  genre {hit['genre']} | polarite {hit['polarity']} | "
              f"age {_hours_old(hit['created_at']):.0f} h")
        if cause is None:
            print("  ADMISSIBLE")
            return 0
        print(f"  REFUS -- {cause}")
        print("  Passer outre exige --admit-reason '<justification>', "
              "a reporter sur l'issue.")
        return 1

    # #23090 -- le mur du tapis est arme ICI, avant la premiere phase chere du
    # run, et pas dans la branche `--belt` trois cents lignes plus bas. Ce qu'il
    # doit couvrir : l'export du tableau (sondes `live_check`), l'ardoise de
    # lane, la file de reparation, `fetch_pool` et les stamps bulk, la fenetre
    # de claims, la boucle. Armer dans la branche publiait l'echeance une fois
    # le budget deja depense par ces phases d'amont (mesure dans le docstring
    # de `_arm_belt_run_clock`).
    _belt_t0 = None
    if args.belt:
        _belt_t0 = _arm_belt_run_clock(args.belt_time_budget)

    # #23500 (remede 2) -- la jambe « worktrees nommes » (L1356) est MESUREE
    # ici, AVANT toute reduction de verdict : depuis #22983, `check_claims` ne
    # lance aucun enfant, la mesure se fait donc hors du reducteur. Lecture
    # locale, unique par processus, par le point de couture `_git_read` ; une
    # lecture muete ne fabrique aucun verdict (la jambe se tait, et le dit).
    if named_worktrees is not None:
        named_worktrees.prepare(
            _git_read(os.getcwd(), "worktree", "list", "--porcelain"))

    # #20053 consommateur : court-circuit AVANT tout fetch de pool. C'est tout
    # l'objet du chemin -- une tete lue sur un instantane frais coute un
    # processus local, pas les 258 s de sondes mesurees dans l'issue. Le garde
    # rouge et l'ardoise de lane sont des calculs de pool : ils ne sont PAS
    # evalues ici, et la sortie le dit explicitement plutot que de laisser lire
    # leur absence comme un vert.
    if args.board_export:
        snapshot = None
        age_min = 0.0
        try:
            snapshot = read_board_snapshot(args.board_export)
            age_min = board_age_minutes(snapshot)
        except BoardSnapshotError as exc:
            print(f"(tableau du tapis inutilisable : {exc} -- calcul local)",
                  file=sys.stderr)
        if snapshot is not None and age_min > args.board_max_age:
            print(f"(instantane perime : {age_min:.0f} min > "
                  f"{args.board_max_age:.0f} min -- calcul local, puis "
                  f"republication)", file=sys.stderr)
            snapshot = None
        if snapshot is not None:
            picks, board_meta = consume_board(
                snapshot, args, urns=selected_urns, lane=args.lane,
                live_check=args.check_claims)
            if picks:
                print_board_consumer(snapshot, picks, board_meta,
                                     age_min=age_min, as_json=args.json)
                if args.belt:
                    _disarm_belt_run_clock()
                return 0
            print(f"(tableau du tapis sans candidat retenu : "
                  f"{board_meta.get('reason')} -- calcul local)",
                  file=sys.stderr)
        # Repli assume : le calcul local reprend la main (comportement
        # d'aujourd'hui, donc aucune regression), et son resultat est republie
        # pour que la flotte n'ait pas a repayer la meme chose.
        args.board_write = args.board_write or args.board_export

    # L721 : ardoise de la lane, calculee AVANT le garde rouge pour que les
    # DEUX chemins (reparation comme tirage) la portent -- c'est au moment ou
    # la lane consulte l'outil que la mesure doit etre sous ses yeux.
    # INFORMATIONNELLE : aucun gate, aucun changement du tirage (cf section
    # L721 en tete de fichier).
    lane_record = None
    if args.lane:
        record_prs, record_err = fetch_lane_record_prs(
            cache=payload_cache,
            cache_mode=effective_cache_mode,
            cache_status=cache_status,
        )
        # #21067 tranche 1 : la charge EN VOL se compte aussi sur les PRs
        # OUVERTES de la lane -- la saturation est une salve de PRs ouvertes
        # en meme temps, et un garde qui ne lit que les merges la voit avec
        # tout le retard du merge (mesure du 2026-11-06 : 17 couples sur 18
        # a >= K n'avaient aucune PR de salve ouverte avec un compte deja au
        # seuil). L'enumeration des PRs ouvertes est MEMOISEE
        # (`_complete_open_prs`) : la passe de claims qui suit la partage au
        # lieu de la repayer. Echec d'enumeration -> `open_prs = None` : la
        # charge ne compte alors que les merges (fail-OPEN) et l'ardoise le
        # dit (`open_prs_measured: false`).
        #
        # L'enumeration n'est faite que si la charge en vol est CONSOMMEE :
        # par le plafond #21067 (arme dans le tapis, `--belt`) et par
        # l'ardoise publiee (tableau ecrit ou exporte). En mode texte nu,
        # la mesure ne sert a rien -- et la payer quand meme introduisait
        # une source reseau dans un chemin que les tests n'ont pas a
        # simuler (rouge CI du 2026-11-06 : 9 tests du picker en echec sur
        # `gh repo view`). On ne paie pas une enumeration complete de PRs
        # pour un simple rappel de board.
        open_prs = None
        if _open_prs_needed(args):
            try:
                open_prs = _complete_open_prs()
            except Exception as exc:  # noqa: BLE001 - un echec de transport ne
                # doit pas faire echouer le tirage : le garde reste sous-informe
                # et le DIT.
                print(f"[PR-OUVERTES] enumeration impossible "
                      f"({type(exc).__name__}: {exc}) : la charge en vol ne "
                      f"compte que les livraisons mergees (fail-OPEN).",
                      file=sys.stderr)
        lane_record = lane_delivery_record(
            args.lane, record_prs, open_prs=open_prs, error=record_err,
            truncated=record_err is None
            and len(record_prs) >= LANE_RECORD_FETCH_LIMIT)

    # Garde "reparer son rouge d'abord" : AVANT le tirage, sinon le grain neuf
    # est deja sous les yeux quand le refus arrive, et c'est lui qui gagne.
    # Le plafond de WIP (Q41) partage ce moment et ce payload : les deux gardes
    # se composent, aucun ne masque l'autre.
    # #21436 : la phase porte sa PROPRE echeance (--red-budget). Sans elle, elle
    # courait 172,7 s mesures avant que le tapis ne prenne la main, et le mur du
    # tapis ne pouvait rien y faire -- il commencait apres.
    _red_token = _publish_phase_deadline(args.red_budget)
    try:
        backlog = red_backlog(args.lane, args.red_hours, args.red_count,
                                saturation_hours=args.saturation_hours,
                                wip_cap=args.wip_cap)
    finally:
        _restore_phase_deadline(_red_token)
        _flush_repair_snapshot()
    red_hit = bool(backlog.get("triggers")) and not args.ignore_red
    wip_hit = bool(backlog.get("wip_triggered")) and not args.ignore_wip
    if red_hit or wip_hit:
        # Sortie 0, et le mot "refus" ne parait nulle part : ce chemin REND un
        # grain -- la reparation des PRs de la lane -- il n'en prive pas. La
        # forme precedente ("REFUS DE TIRAGE", sortie 2, aucun candidat) rendait
        # un travail nomme sous l'apparence d'un vide, et se declenchait
        # d'autant plus souvent que la lane etait active.
        # Mode --belt (#18832) : on n'imprime PAS le rappel rouge/wip en
        # standalone -- il sera fusionne dans l'objet JSON du tapis (cle
        # `repair`) pour rendre UN SEUL document. Cf #18866 point 2.
        assignment = None
        grain = None
        if red_hit:
            assignment = "reparer-son-rouge"
            grain = (backlog.get("red") or [None])[0]
        if wip_hit:
            assignment = ((assignment + "+") if assignment else "") + "drainer-son-wip"
            grain = grain or (backlog.get("wip_prs") or [None])[0]
        if not args.belt:
            # Geste 5 #18203 : le chemin reparation est un tirage a part
            # entiere -- c'est le plus frequent pour une lane chargee. Sans
            # cette entree, le journal ne verrait que les tirages propres
            # et sur-estimerait la part du pool reellement proposee. En
            # mode belt, pas de consigne ici : le tapis journalise sa propre
            # proposition plus bas (une invocation = une entree).
            _log_tirage_safe(
                lane=args.lane,
                candidates=[r["number"] for r in (backlog.get("red") or [])],
                retained=(grain.get("number") if isinstance(grain, dict)
                          else grain),
                urn="repair", mode="repair")
        if args.belt and args.json:
            # Conserve pour fusion dans la sortie tapis plus bas.
            repair_payload = {
                "assignment": assignment or "drainer-son-wip",
                "grain": grain,
                "red_hours": args.red_hours,
                **backlog,
            }
        elif args.json:
            # Mode nominal hors --belt : impression standalone du garde
            # rouge/WIP, puis fin de la commande.
            print(json.dumps({"lane": args.lane, "mode": "repair",
                              "assignment": assignment or "drainer-son-wip",
                              "grain": grain,
                              "red_hours": args.red_hours,
                              "lane_record": lane_record,
                              **stale_picker_payload(stale_picker), **backlog},
                             ensure_ascii=False, indent=2))
            return 0
        else:
            if red_hit:
                print_red_assignment(args.lane, backlog, args.red_hours)
            # standalone : l'en-tete "FILE DE REPARATION" (test pinne) vient
            # du garde WIP lui-meme s'il est seul, du garde rouge sinon.
            if wip_hit:
                print_wip_assignment(args.lane, backlog, standalone=not red_hit)
            # Apres l'assignation : l'en-tete "FILE DE REPARATION" doit rester
            # la premiere ligne lue (test pinne), l'ardoise vient en rappel.
            print_lane_record(lane_record)
            if not args.belt:
                return 0
        # #18832 spec : "les gardes restent en amont du tapis et produisent
        # LEUR sortie, jamais un silence". Mais le tapis ne refuse JAMAIS :
        # une lane avec un rouge doit quand meme recevoir la tete du tapis,
        # et la sortie ne doit jamais etre sans grain (cf CHANGES_REQUESTED
        # coordinateur, review 5391008313, point 4). On ne return PAS ici en
        # mode --belt : on imprime le rappel rouge, puis on enchaîne sur le
        # tapis qui produit ses grains.
        # Mode --belt : on continue pour tirer la tete du tapis en plus du
        # rappel rouge/wip deja imprime. La sortie reste sans aucun vide.
    if not args.json:
        print_nits_gap(backlog)
        if not red_hit:
            # #25522 : la liste « en attente d'autrui » doit etre lue meme
            # quand le garde rouge ne declenche rien : c'est elle qui dit a la
            # lane ce qu'elle ne doit pas rejouer. Quand le garde declenche,
            # `print_red_assignment` l'a deja rendue.
            print_waiting_others(backlog)
        print_base_inherited(backlog)
        print_infra_rerun(backlog)
        print_dwell_waiting(backlog)
    if backlog.get("unavailable") and not args.json:
        print(f"(garde rouge/WIP indisponible : {backlog['unavailable']} -- tirage rendu sans verification)",
              file=sys.stderr)
        print()

    # #22500 -- l'horloge d'une PASSE COMPLETE part d'ici, pas du debut du
    # tirage : la lecture du pool est la part dominante (mesure #20053 : 648 s
    # a froid, 258 s a chaud sur ai-01), et une duree qui l'exclurait
    # donnerait a lire une passe plus rapide qu'elle n'est.
    import time as _time_pass
    _pass_t0 = _time_pass.monotonic()
    # #25449 correctif 4 -- duree MESUREE du chargement du pool. C'est elle
    # qui permet a l'echec rapide de nommer le POOL plutot que l'ensemble
    # « export + ardoise + pool » (cf. `_belt_pool_overrun`).
    _pool_t0 = time.monotonic()
    pool, pool_error = fetch_pool(
        cache=payload_cache,
        cache_mode=effective_cache_mode,
        cache_status=cache_status,
    )
    _BELT_POOL_SPAN[0] = max(0.0, time.monotonic() - _pool_t0)
    # #17038 : « je n'ai pas pu lire » n'est pas « aucun candidat ». Le dire,
    # et sortir avec un rc DEDIE avant tout tirage -- sans pool il n'y a pas
    # de tirage a rendre, et le vocabulaire de l'epuisement (« FILE LOCALE
    # EPUISEE ») serait un mensonge sur un pool qu'on n'a jamais vu.
    unmeasured = draw_verdict(pool_error)
    if unmeasured:
        if args.json:
            print(json.dumps(
                {"lane": args.lane, "mode": "unmeasured",
                 "draw": "non mesure", "transport_error": pool_error,
                 "rc": RC_POOL_UNMEASURED}, ensure_ascii=False, indent=2))
        else:
            print(unmeasured)
            print()
        if args.belt:
            _disarm_belt_run_clock()  # #23090 : pas de fuite hors du run
        return RC_POOL_UNMEASURED
    visits, visits_err = fetch_visits(
        cache=payload_cache,
        cache_mode=effective_cache_mode,
        cache_status=cache_status,
    )
    long_visits, long_visits_err = fetch_visits(
        days=LONG_VISITS_WINDOW_DAYS,
        cache_name="long_visits",
        cache=payload_cache,
        cache_mode=effective_cache_mode,
        cache_status=cache_status,
    )
    series, issue_to_family, series_err = fetch_series_visits(
        cache=payload_cache,
        cache_mode=effective_cache_mode,
        cache_status=cache_status,
        cache_ttl_seconds=SERIES_CACHE_TTL_SECONDS,
    )
    issue_to_family = enrich_parent_families(
        pool, issue_to_family, series)
    balance = zone_balance(series, issue_to_family, pool)

    # Age de derniere livraison reelle des umbrellas (#15491 Phase 1). Le
    # fetch repasse par le meme payload cache que fetch_series_visits : hit,
    # pas de requete gh supplementaire. Fenetre identique a celle de la
    # saturation, pour que les deux mesures se lisent ensemble.
    # Mode --belt (#18832, #18866) : la fenetre par defaut (14 j) oublie les
    # livraisons au-dela, et `belt_sort_key` reclasse alors l'issue a sa
    # date de creation. On bascule sur `BELT_WINDOW_DAYS` (90 j), qui couvre
    # un tour complet de la file au regime lent (10-20 grains/jour). La cle
    # de cache integre `days` (cf fetch_merged identity), donc le payload
    # 14 j et 90 j ne se chevauchent pas.
    delivery_window_days = BELT_WINDOW_DAYS if args.belt else DEFAULT_WINDOW_DAYS
    umbrella_numbers = [it["number"] for it in pool if it["klass"] == "umbrella"]
    delivery_prs, delivery_fetch_err = fetch_merged(
        delivery_window_days,
        fields=MERGED_FIELDS_NO_FILES,
        cache=payload_cache,
        cache_mode=effective_cache_mode,
        cache_status=cache_status,
        cache_ttl_seconds=SERIES_CACHE_TTL_SECONDS,
        slice_stats=slice_stats,
    )
    delivery_sig = measure_delivery(
        delivery_prs, umbrella_numbers, now=NOW, days=delivery_window_days,
        fetch_error=delivery_fetch_err)
    delivery_weights = {
        num: delivery_factor(item["state"], item["age_days"],
                             delivery_sig["window_days_effective"],
                             args.delivery_boost_max)
        for num, item in delivery_sig["items"].items()
    }

    # #24823 -- index local des PRs MERGEEs pour la sonde par candidat du
    # tapis : la question « une PR MERGEE cite-t-elle #N ? » etait une
    # recherche serveur PAR NUMERO dans la boucle (41 appels mesures sur
    # un tirage de 50 grains). Le meme materiaux se precharge ici en une
    # PASSE GROUPEE par tranches -- la meme voie que `delivery_prs` au-
    # dessus -- et la boucle repond ensuite localement (fail-CLOSED
    # preserve : l'echec de la passe laisse la sonde sur sa voie reseau
    # historique, il ne se lit jamais comme « aucune PR mergee »).
    # Commutateur pytest identique aux sondes ci-dessus : un test qui
    # veut la voie locale injecte sa sonde explicitement, le CLI n'y
    # construit pas d'index (la passe groupee est un appel gh reel).
    belt_merged_pr_probe = merged_pr_signal
    merged_prs_local = None
    if args.belt and not (
            "PYTEST_CURRENT_TEST" in os.environ and args.cache_dir is None):
        merged_prs_local = merged_prs_index(
            cache=payload_cache,
            cache_mode=effective_cache_mode,
            cache_status=cache_status,
        )  # slice_stats: fetch_merged l'enrichit via son propre compteur
        if merged_prs_local is not None:
            # Capture par defaut : la sonde transporte l'index, la boucle
            # ne le connait pas -- meme signature qu'avant, aucun autre
            # site d'appel ne change.
            belt_merged_pr_probe = (
                lambda issue_number, lane=None, _idx=merged_prs_local:
                    merged_pr_signal(issue_number, lane, index=_idx)
            )
            # Le bandeau part sur STDERR : en mode `--json`, stdout ne doit
            # porter QUE le document JSON -- sinon `json.load` echoue sur la
            # sortie (#c2818, mesure du coordinateur). La branche d'echec
            # ci-dessous ecrivant deja sur stderr, les deux messages sont
            # desormais sur le meme flux.
            print(f"(index local des PRs mergees : {len(merged_prs_local)} "
                  f"PRs sur {MERGED_PR_WINDOW_DAYS} j -- la sonde par "
                  f"candidat ne sort plus sur le reseau, #24823)",
                  file=sys.stderr)
        else:
            print("(index local des PRs mergees INDISPONIBLE (echec de la "
                  "passe groupee) -- repli sur la sonde reseau par numero, "
                  "#24823)", file=sys.stderr)

    # Geste 3 #18203 : `idle_since_delivery` pour TOUT le pool, pas seulement
    # les umbrellas. `measure_delivery` ne couvre que les umbrellas et ignore
    # les grains -- or le facteur de poids du tirage veut une mesure sur la
    # derniere livraison reelle, identique sur les deux classes. Cout : zero
    # appel reseau, on reutilise le meme corpus `delivery_prs`.
    pool_numbers = [it["number"] for it in pool]
    last_delivery_map = last_delivery_per_issue(delivery_prs, pool_numbers)
    # Geste 3 #18203 (CR ai-01 c.1342) : tester l'erreur de fetch, PAS le
    # dict. `last_delivery_per_issue([], pool_numbers)` rend
    # `{n: None pour chaque n}` (dict non vide des que le pool l'est), donc
    # `if last_delivery_map:` est toujours vrai sur echec de fetch -- le
    # `else` (corpus indisponible) etait inatteignable. La doctrine
    # "defaut de mesure n'est pas negligence" impose un test sur l'erreur
    # elle-meme, pas sur la structure du resultat.
    if not delivery_fetch_err and last_delivery_map:
        # Cas nominal : corpus de PRs disponible et fenetre respectee. On
        # patche `idle_since_delivery` pour chaque item. Issue livree dans la
        # fenetre -> jours depuis la fusion ; sinon -> `age` (l'age de
        # creation, qui dit "issue neuve jamais livree" sans la faire passer
        # pour "fraiche" via un `updatedAt` recent).
        for it in pool:
            stamp = last_delivery_map.get(it["number"])
            if stamp:
                when = dt.datetime.fromisoformat(stamp.replace("Z", "+00:00"))
                it["idle_since_delivery"] = round(
                    (NOW - when).total_seconds() / 86400.0, 2)
                it["last_delivery_stamp"] = stamp
            else:
                it["idle_since_delivery"] = it["age"]
                it["last_delivery_stamp"] = None
    else:
        # Corpus indisponible : on conserve la valeur placeholder (`idle`,
        # jours depuis `updatedAt`) -- la doctrine "defaut de mesure n'est
        # pas negligence" s'applique. Le runner peut etre rejoue des que la
        # fenetre `gh pr list` redevient lisible.
        for it in pool:
            it["idle_since_delivery"] = it["idle"]
            it["last_delivery_stamp"] = None

    # Admission AVANT les urnes : un grain inadmissible ne doit pas
    # apparaitre dans le tirage, sinon il est sous les yeux quand le
    # refus arrive -- et c'est lui qui gagne (meme raison que le garde
    # rouge, qui s'execute avant le tirage pour cette raison exacte).
    # L'urne `delivered` en est exempte : verifier puis fermer une issue
    # deja livree fait REFLUER le pool, c'est l'inverse de l'emballement.
    withheld: list[tuple[dict, str]] = []
    admitted = []
    # #23174 -- budget de creation de carnets, a l'echelle de la flotte.
    # La porte est lue AVANT l'admission : un grain de creation ecarte ne
    # doit pas apparaitre dans le tirage. Elle est fail-OPEN a triple
    # (module absent, etat absent, catalogue du depot inconnu) et elle ne
    # s'active QUE sur un depassement de budget MESURE -- le regime ralentit
    # la creation, il ne l'arrete pas.
    # Le compte compare au seuil du veto est le compte REEL des issues
    # ouvertes, mesure a part (action myia-ai-01 du 11/11) : la taille du
    # pool est une vue, et un veto compare a une vue se leve trop tot.
    open_count, open_count_source = open_count_for_gates(len(pool))
    print(f"issues ouvertes: {open_count} ({open_count_source})",
          file=sys.stderr)
    budget_gate = ({} if args.ignore_creation_budget
                   else creation_budget_gate(pool, open_count=open_count))
    creation_withheld: list[tuple[dict, str]] = []
    for it in pool:
        if it["klass"] == "delivered":
            admitted.append(it)
            continue
        budget_cause = budget_gate.get(it["number"])
        if budget_cause:
            creation_withheld.append((it, budget_cause))
            withheld.append((it, budget_cause))
            continue
        cause = admissibility(it, balance, issue_to_family, args.dwell_hours)
        if cause and not args.admit_reason:
            withheld.append((it, cause))
        else:
            admitted.append(it)
    if creation_withheld:
        print(f"   BUDGET CRÉATION : {len(creation_withheld)} grain(s) de "
              f"creation écarté(s) du tirage — {creation_withheld[0][1]}")
    filter_active = {
        "exclude_issue": sorted(excluded_issues),
        "require_label": sorted(required_labels, key=str.casefold),
        "exclude_label": sorted(excluded_labels, key=str.casefold),
        "min_age_days": args.min_age_days,
        "max_age_days": args.max_age_days,
        "min_idle_days": args.min_idle_days,
        "max_idle_days": args.max_idle_days,
        "urns": sorted(selected_urns),
        # #23174 -- le garde de creation laisse une trace dans l'etat du
        # tirage : sans lui, un tapis qui ecarte des grains de creation
        # parait ne rien avoir refuse.
        "creation_budget": {
            "active": bool(budget_gate),
            "ecartes": sorted(budget_gate),
            "ignore": bool(args.ignore_creation_budget),
        },
    }
    filter_active = {
        "exclude_issue": sorted(excluded_issues),
        "require_label": sorted(required_labels, key=str.casefold),
        "exclude_label": sorted(excluded_labels, key=str.casefold),
        "min_age_days": args.min_age_days,
        "max_age_days": args.max_age_days,
        "min_idle_days": args.min_idle_days,
        "max_idle_days": args.max_idle_days,
        "urns": sorted(selected_urns),
    }

    # Mode --belt (cf #18832) : court-circuit avant la voie ponderee. Le tapis
    # roulant prend la releve quand la voie ponderee rendrait vide ou
    # biaise. Les filtres actifs (memes cles que `filter_active`) sont
    # appliques par `belt_filter` ; les bornes du tapis sont
    # strictement celles passees en CLI.
    if args.belt:
        # Mode rapport : deux nombres, pas de tirage.
        if args.report:
            metrics = belt_report_metrics(pool, closed_7d=None)
            print_belt_report(metrics,
                              elapsed_s=_time_pass.monotonic() - _pass_t0)
            _disarm_belt_run_clock()  # #23090 : pas de fuite hors du run
            return 0
        # Phases tapees sur stderr au fil de l'eau (cf review ai-01
        # 5571014393, CHANGES_REQUESTED v2). Permettent a un run
        # interrompu par timeout de dire ou il en etait.
        # L'horloge du run est celle de `main`, pas un module reimporte : garder
        # `import time as _time_belt` a cote d'un `_belt_t0` pris sur `time`
        # melangeait deux horloges des que l'une est substituee (les tests
        # remplacent `pig.time`), et les `[t=...]` comme le reste-a-courir de
        # la boucle se lisaient alors sur une echelle differente de l'origine.
        _time_belt = time
        # #23090 -- l'echeance du run n'est PAS reposee ici : elle a ete armee
        # avant `fetch_pool` (cf. `_arm_belt_run_clock`), et la remettre a
        # `now + budget` a l'entree du tapis rendrait au run les phases d'amont
        # deja depensees -- le mur repartirait a zero une fois entame.
        # `_belt_t0` est donc l'origine du RUN, ce qui rend les horodatages
        # `[t=...]` plus honnetes : ils datent du debut du travail, pas de la
        # fin des sondes de pool.
        # #21436 reste vrai : le mur doit couvrir la fenetre de claims, qui est
        # payee plus haut -- il la couvre desormais avec l'avance restante.
        if _belt_t0 is None:  # main() non cable : comportement d'avant
            _belt_t0 = _time_belt.monotonic()
            if args.belt_time_budget and args.belt_time_budget > 0:
                # #25449 : le plafond d'AMONT (le pool), pas le budget de
                # boucle -- celui-ci s'arme a l'entree de la boucle.
                _BELT_DEADLINE[0] = _belt_t0 + _belt_pool_ceiling()
                _BELT_LOOP_BUDGET[0] = float(args.belt_time_budget)
        def _belt_phase(name: str) -> None:
            # #25449 : la phase en cours est nommee -- l'echec rapide doit
            # pouvoir dire QUELLE phase a consume le budget.
            _BELT_PHASE_LABEL[0] = name
            print(f"[t={_time_belt.monotonic() - _belt_t0:.2f}s] belt {name}",
                  file=sys.stderr, flush=True)
        # #25449 -- plafond du chargement du pool : verifie DES que le pool
        # est charge, avant les phases de preparation du tapis (settle,
        # claims). Depasse, le run s'arrete en nommant la phase qui a
        # consomme le budget -- fail-CLOSED, et non une boucle a vide qui
        # ecarte 70 candidats comme si un filtre l'avait decide.
        _belt_overrun = _belt_pool_overrun(_belt_t0, _time_belt.monotonic())
        if _belt_overrun is not None:
            _belt_phase(f"ECHEC RAPIDE -- {_belt_overrun['message']}")
            _belt_emit_overrun(args, _belt_overrun)
            _disarm_belt_run_clock()
            return 3
        _belt_phase(f"start: grains={args.grains} lane={args.lane}")
        # #21067 correctif 1 : les livraisons par EPIC de CETTE lane, lues
        # sur le corpus de l'ardoise deja paye. Sans ardoise (pas de lane,
        # ou mesure en echec) le garde reste inactif et le dit -- jamais un
        # refus sur une absence de mesure.
        # Correctif 2 : `epic_delivery_cap_state` separe « mesure a ZERO »
        # de « pas mesure ». Les deux rendent un dict vide, et les confondre
        # publiait « non mesurees » sur une mesure qui avait abouti.
        _epic_cap_state, _epic_load = epic_delivery_cap_state(
            lane_record, args.lane)
        _epic_drops: list[tuple[dict, str]] = []
        _epic_notes: list[str] = []
        if _epic_cap_state == "unmeasured":
            _belt_phase("plafond livraisons EPIC: INACTIF (mesure de la lane "
                        "en echec -- aucun refus sur une absence de mesure)")
        elif _epic_cap_state == "not-applicable":
            _belt_phase("plafond livraisons EPIC: INACTIF (pas de lane -- le "
                        "plafond est par lane)")
        elif not _epic_load:
            _belt_phase("plafond livraisons EPIC: MESURE, aucune charge en "
                        "vol de la lane sur la fenetre (rien a ecarter)")
        else:
            _belt_phase(f"plafond livraisons EPIC: MESURE, "
                        f"{sum(_epic_load.values())} livraison(s) en vol "
                        f"sur {len(_epic_load)} EPIC(s) "
                        f"(ouvertes + mergees)")
        # #24461 -- les issues porteuses du LABEL `candidate-delivered` sont
        # exclues du tapis des lanes hors `DELIVERED_URN_LANES` A LA LECTURE
        # DE LA LISTE (le label est dans le payload du pool) : aucune sonde
        # par issue n'est depensee, et l'exclusion ne peut pas s'eteindre sur
        # un budget de sondes-epuise. Le compte est RAPPORTE : une exclusion
        # invisible est un silence, et un silence se lit comme une absence.
        _label_drops: list[tuple[dict, str]] = []
        belt_pool = belt_filter(admitted, args, urns=selected_urns,
                                epic_load=_epic_load,
                                drops=_epic_drops,
                                label_drops=_label_drops,
                                notes=_epic_notes)
        for _note in _epic_notes:
            _belt_phase(_note)
        # #24373 -- parcage des EPICs Origami dont le pli suivant n'est pas
        # deplie. Le depliage est un geste du COORDINATEUR : aucune lane
        # worker ne peut le lever, donc le tapis qui les ressertait epuisait
        # des cycles en `[RELEASED]` (34 sur #19309, 31 depuis le 27/10).
        # L'EPIC parque n'est plus servi aux lanes, et apparait dans la
        # rubrique « Origami en attente de depliage » du tableau du
        # coordinateur (`belt_queues.py board`).
        # Le geste est fail-OPEN : sans mesure, rien n'est parque.
        _origami_parked, _origami_state = _origami_parking_state(pool)
        if _origami_parked:
            for it in belt_pool:
                verdict = _origami_parked.get(int(it["number"]))
                if verdict is None:
                    continue
                _origami_state.setdefault("dropped", []).append(
                    {"number": int(it["number"]), "title": it.get("title"),
                     "cause": f"PARCAGE ORIGAMI (#24373) : {verdict}"})
            belt_pool = [it for it in belt_pool
                         if int(it["number"]) not in _origami_parked]
            _belt_phase(f"parcage origami: {len(_origami_parked)} EPIC(s) "
                        f"parque(s) -- " + ", ".join(
                            f"#{n}" for n in sorted(_origami_parked)[:8])
                        + (f" (+{len(_origami_parked) - 8})"
                           if len(_origami_parked) > 8 else ""))
        belt_pool.sort(key=belt_sort_key)
        # #25082 point C -- la zone de chaque grain, resolue et COMPTEE.
        # La resolution vivait dans `weight()` (voie ponderee) : le tapis ne
        # passe pas par elle, donc la zone restait absente de chaque pick et
        # le facteur de saturation ne jouait jamais. Mesure du 2026-11-07 :
        # `family` valait `null` sur 50 tirages sur 50.
        belt_family_signal = resolve_belt_families(
            belt_pool, issue_to_family, series, measured=series_err is None)
        if not belt_family_signal["measured"]:
            _belt_phase("zone des grains: NON MESUREE (l'organe de saturation "
                        "n'a pas repondu -- l'absence de zone ici ne dit rien "
                        "sur le grain)")
        else:
            _belt_phase(f"zone des grains: {belt_family_signal['resolved']}"
                        f"/{belt_family_signal['total']} resolue(s)")
        _belt_phase(f"pool charge: {len(belt_pool)} candidates "
                    f"(apres belt_filter)")
        if _epic_drops:
            _belt_phase("plafond livraisons EPIC: "
                        + ", ".join(f"#{it['number']} ({cause.split('(')[0].strip()})"
                                    for it, cause in _epic_drops[:6])
                        + (f" (+{len(_epic_drops) - 6})"
                           if len(_epic_drops) > 6 else ""))
        if _label_drops:
            _belt_phase("label `candidate-delivered` : "
                        f"{len(_label_drops)} issue(s) exclue(s) a la lecture "
                        "de la liste, sans sonde (#24461) : "
                        + ", ".join(f"#{it['number']}"
                                    for it, _ in _label_drops[:6])
                        + (f" (+{len(_label_drops) - 6})"
                           if len(_label_drops) > 6 else ""))
        # Verification des claims tenes par une autre lane : on regarde
        # plus large que `args.grains` pour tolerer un remplacement si
        # la tete de file est tenue. Cout borne : au plus `grains + 4`
        # requetes `gh`. _summarize_claim rend un tuple (code, human) ; le
        # tapis ne regarde QUE le code machine (cf CHANGES_REQUESTED #18836
        # point 6 -- le verbe "CLEAR" humain est reserve a l'affichage).
        belt_check_window = max(args.grains + 4, 8)
        belt_check_window = min(belt_check_window, len(belt_pool))
        # Le tapis avance au claim, pas au merge (mandat user 2026-10-04,
        # cf `belt_visit_stamp`). La sous-issue d'abord (gratuit), puis les
        # claims de la tete de file. `--belt-merge-only` rend l'ancien ordre.
        if not args.belt_merge_only:
            apply_child_visits(pool, belt_pool)
            # #c.1113 : GraphQL multiplex pour la sonde de tete. Avant ce
            # patch, `settle_belt_head` appelait `latest_claim_stamp` jusqu'a
            # `belt_check_window * 3 + 12 = 36 a 54` fois -- un round-trip
            # `gh issue view N --json comments` a chaque fois, ~1.4 s/appel,
            # ~50 s minimum en pure sonde. La voie multiplexee tombe a ~3 s
            # pour 36 issues et tient sous le budget cron worker de 30 s.
            # Si la voie multiplexee echoue, on retombe sur la sonde unitaire
            # (chemin d'avant patch, lent mais fonctionnel) et on marque le
            # fait en banniere. Cf memo c.1113 §4.
            bulk_targets = [it["number"] for it in belt_pool[:belt_check_window * 3 + 12]]
            # #22983 -- PHASE RESEAU, avant tout calcul de la boucle : les
            # commentaires de la fenetre que le tapis va parcoursser sont
            # lus UNE FOIS. Apres ce point, la boucle (sondes de livraison,
            # verifications de claim, stamps de visite) lit l'instantane et
            # n'emet plus aucun appel GitHub. La boucle refait l'appel par
            # elle-meme (`prime`), mais il ne coute alors qu'un balayage : le
            # second passage trouve les entrees fraiches.
            # #24823 tranche 3 -- la fenetre PRIMEE couvre TOUT le pool,
            # plus seulement la fenetre de service (`belt_service_window`).
            # Mesure du 29/12 (lane myia-ai-01:CoursIA-2, tirage de 50
            # grains, pool de 446) : la boucle de tirage emettait 25 appels
            # `gh` -- dont 7 `gh api repos/.../issues` (le re-prime de
            # l'instantane sur le DELTA de la tranche d'extension) et 2
            # `gh api --paginate` (les TIMELINE de reouverture de deux
            # candidats hors fenetre primee). La cause est unique : la
            # fenetre primee s'arrêtait a 300 numeros, la tranche
            # d'extension allait plus loin, et le DELTA n'avait donc jamais
            # ete lu. Primer TOUT le pool rend le DELTA vide : le re-prime
            # ne lit plus rien (il ne fait qu'un `delta` vide) et la sonde
            # de reouverture lit un cache deja chaud.
            # Le cout est dans la PHASE RESEAU (amont), qui est le lieu
            # voulu pour lui : le balayage est incremental
            # (`ensure_comments`), donc les numeros deja couverts par
            # l'instantane de la machine ne paient rien.
            primed_window = [
                int(it.get("number", 0)) for it in belt_pool
                if it.get("number")]
            _belt_snapshot_prime(REPO, primed_window)
            global _BELT_PRIMED_WINDOW
            # #22983 -- la fenetre PRIMEE, et rien de plus : un numero hors
            # fenetre n'a pas ete lu, il ne doit pas se dire servi. La garde
            # de la boucle (`wanted` ⊆ `_BELT_PRIMED_WINDOW`) repose sur la
            # fenetre de service, donc la declaration doit etre exacte.
            # #24823 tranche 3 -- la fenetre primee est ici le pool entier :
            # la declaration reste exacte (ce sont precisement les numeros
            # primes), et elle couvre la tranche d'extension.
            _BELT_PRIMED_WINDOW = set(primed_window)
            # Le registre du prefetch d'activite est propre a cette passe :
            # un processus qui fait plusieurs tirages (les tests) ne doit pas
            # croire qu'une activite prechargee pour l'un vaut pour l'autre.
            _BELT_PR_PREFETCHED.clear()
            # #24823 tranche 4 -- meme doctrine pour les REFERENCES de PR
            # dont les etats ont ete demandes : une reference que le lot
            # GraphQL n'a pas pu lire ne doit pas etre redemandee dans la
            # boucle de tirage.
            _BELT_PR_REFS_REQUESTED.clear()
            # ... et pour les FICHIERS des PRs citees (meme doctrine).
            _BELT_PR_FILES_REQUESTED.clear()
            # #24823 tranche 2 -- les TIMELINE des decideurs de cloture de
            # la fenetre primee sont lus ICI, en phase reseau : la boucle
            # (`_delivery_voided_by_reopen` -> `_reopen_events`) y lit un
            # cache chaud au lieu d'emettre une requete REST par candidat
            # porteux de dossier CLOSE. Commutateur pytest identique aux
            # precharges ci-dessus ; l'instantane vient d'etre prime, les
            # commentaires lus ici ne coutent aucun appel.
            if not ("PYTEST_CURRENT_TEST" in os.environ
                    and args.cache_dir is None):
                _reopened_warmed = _precharge_reopen_events(primed_window)
                print(f"(precharge des evenements de reouverture : "
                      f"{len(_reopened_warmed)} decideur(s) de cloture dans "
                      f"la fenetre -- la sonde de reouverture ne sort plus "
                      f"sur le reseau en boucle, #24823)",
                      file=sys.stderr)
            # #22983 -- les stamps viennent de l'instantane quand il sert
            # la cible : c'est la meme reduction que la voie reseau
            # (`_claim_stamp_from_comments`), sans appel GitHub. Seuls les
            # numeros NON SERVIS passent par le bulk GraphQL.
            snapshot_stamps, snapshot_markers, stamp_missing = (
                _claim_stamps_from_snapshot(bulk_targets))
            bulk_stamps: dict[int, str | None] = dict(snapshot_stamps)
            # #22687 : le marqueur voyage avec la date. Il sert au message de
            # plafond EPIC, qui nommait « claim » un `[RELEASED]`.
            bulk_markers: dict[int, str | None] = dict(snapshot_markers)
            bulk_err = None
            if stamp_missing:
                net_stamps, bulk_err = fetch_latest_claim_stamps_bulk(
                    stamp_missing,
                    cache=payload_cache,
                    cache_mode=effective_cache_mode,
                    cache_status=cache_status,
                    markers_out=bulk_markers,
                )
                bulk_stamps.update(net_stamps)
            _belt_phase(f"stamps: {len(bulk_stamps)} servis "
                        f"({len(snapshot_stamps)} par l'instantane, "
                        f"{len(stamp_missing)} par le reseau)")
            if bulk_stamps:
                # Closure qui sert les stamps depuis la map ; les numeros
                # absents de la map (issue inconnue, rate-limit, ...) tombent
                # sur la sonde unitaire, comme un repli.
                fallback_used: list[int] = []
                _belt_phase(f"bulk fait: {len(bulk_stamps)} stamps "
                            f"(window={belt_check_window * 3 + 12})")

                def _probe(n: int) -> str | None:
                    if n in bulk_stamps:
                        return bulk_stamps[n]
                    fallback_used.append(n)
                    return latest_claim_stamp(n)

                settle_belt_head(belt_pool, belt_check_window, _probe,
                                 max_probes=belt_check_window * 3 + 12)
                # #22687 : le marqueur n'est pose que sur les items dont la
                # DATE vient du bulk. Un numero servi par la sonde unitaire
                # de repli porte une date sans marqueur (elle coute une
                # requete de plus pour le nommer) -- `marker_label(None)` le
                # dit honnetement au lieu d'affirmer une prise.
                for it in belt_pool:
                    n = it.get("number")
                    stamp = bulk_markers.get(n)
                    if stamp and it.get("last_claim_stamp") == bulk_stamps.get(n):
                        it["last_claim_marker"] = stamp
                _belt_phase(f"settle_belt_head fait: "
                            f"{len(fallback_used)} fallback(s) unitaire(s)")
                if fallback_used:
                    # ai-01 review 5568273366 : en --json, le silence du
                    # comptage masquait la cause (cf c.1113). On emet
                    # toujours la mesure -- sur stderr en mode --json
                    # pour ne pas polluer le document, en stdout sinon.
                    msg = (f"   Sonde unitaire repli sur {len(fallback_used)} "
                           f"issue(s) absente(s) du bulk GraphQL : "
                           f"{', '.join('#'+str(n) for n in fallback_used[:5])}"
                           f"{'...' if len(fallback_used) > 5 else ''}.")
                    if args.json:
                        print(msg, file=sys.stderr)
                    else:
                        print(msg)
            else:
                # Bulk totalement en echec : on laisse `latest_claim_stamp`
                # gerer -- lent. On previent le lecteur.
                if not args.json:
                    print(f"   Sonde de tete en repli unitaire (bulk GraphQL "
                          f"indisponible : {bulk_err or 'cache miss sans refresh'}).")
                settle_belt_head(belt_pool, belt_check_window, latest_claim_stamp,
                                 max_probes=belt_check_window * 3 + 12)
                _belt_phase("settle_belt_head fait: chemin unitaire (bulk absent)")
        # Exporte une copie AVANT la repondersion : le rejeu doit pouvoir
        # rappeler exactement la fonction de production, avec la meme graine.
        belt_replay_pool = copy.deepcopy(belt_pool)
        # #25082 A + B -- la REPONDERION du tapis : recompense de fermeture
        # par bras (bandit de Thompson) et prior de consolidation.
        # Des POIDS SEULEMENT (decision user du 12/10) : l'ordre de service
        # change, l'admissibilite non -- aucun refus, aucun plafond.
        # Le corpus des PRs mergees est celui du DEJA mesure (fenetre de
        # livraison) : la recompense lit la meme fenetre, sans appel reseau
        # supplementaire ; seule la lecture des issues fermees en ajoute un.
        closed_issues, closed_error = fetch_closed_issues(
            BANDIT_WINDOW_DAYS, now=NOW)
        seed_source, belt_rng = run_rng(args, NOW)
        belt_weight_signal = apply_belt_weights(
            belt_pool,
            rng=belt_rng,
            merged_prs=delivery_prs,
            closed_issues=closed_issues,
            closed_error=closed_error,
            open_count=open_count,
            series=series,
            issue_to_family=issue_to_family,
            zones=series,
            now=NOW,
            head=args.grains,
        )
        if not belt_weight_signal.get("measured"):
            _belt_phase("repondersion: NON MESUREE (les recompenses de "
                        "fermeture n'ont pas ete lues -- le bandit ne joue "
                        "pas ; le prior de consolidation s'applique quand meme)")
        else:
            _belt_phase(f"repondersion: {belt_weight_signal['scored']} grain(s) "
                        f"pondu(s), {belt_weight_signal['arms']} bras(s) -- "
                        f"consolidation {belt_weight_signal['classes']['consolidation']}"
                        f", delivered {belt_weight_signal['classes']['delivered']}"
                        f", audit-17073 {belt_weight_signal['classes']['audit_17073']}")
        # Rotation des tetes mortes (mandat user 2026-11-11) : APRES la
        # repondersion (dernier tri du pool) et AVANT la fenetre des claims,
        # pour que la fenetre primee et sondee soit lue sur l'ordre final.
        # Fail-OPEN : un journal illisible laisse l'ordre intact.
        belt_dead_signal: dict = {"enabled": bool(args.dead_head_rotation),
                                  "applied": False, "moved": 0,
                                  "hours": args.dead_head_hours,
                                  "draws": args.dead_head_draws,
                                  "items": [], "error": None}
        if args.dead_head_rotation:
            try:
                if tirage_journal is None:
                    raise RuntimeError("module tirage_journal absent")
                if ("PYTEST_CURRENT_TEST" in os.environ
                        and not os.environ.get("TIRAGE_JOURNAL_PATH")):
                    _dead_records = []
                else:
                    _dead_records = tirage_journal.read_journal()
                _dead = belt_dead_heads(
                    belt_pool, _dead_records, lane=args.lane, now=NOW,
                    hours=args.dead_head_hours, draws=args.dead_head_draws)
                belt_dead_signal["items"] = _dead
                if _dead and not delivered_urn_allowed(args.lane):
                    belt_dead_signal["moved"] = rotate_dead_heads(
                        belt_pool, [d["number"] for d in _dead])
                    belt_dead_signal["applied"] = True
            except Exception as exc:  # noqa: BLE001 - fail-OPEN, ordre intact
                belt_dead_signal["error"] = str(exc)
            _dead_nums = ", ".join(f"#{d['number']}x{d['served']}"
                                   for d in belt_dead_signal["items"][:12])
            if belt_dead_signal["error"]:
                _belt_phase("tetes mortes: journal ILLISIBLE, ordre intact "
                            f"({belt_dead_signal['error']})")
            elif belt_dead_signal["applied"]:
                _belt_phase(f"tetes mortes: {belt_dead_signal['moved']} "
                            f"issue(s) en queue pour cette lane ({_dead_nums})")
            elif belt_dead_signal["items"]:
                _belt_phase(f"tetes mortes: {len(belt_dead_signal['items'])} "
                            f"nommee(s), lane d'urne -- pas de rotation "
                            f"({_dead_nums})")
            else:
                _belt_phase("tetes mortes: aucune")
        # #22983 -- la fenetre des CLAIMS couvre la fenetre que la boucle de
        # service va parcourir (`belt_service_window`), pas seulement la
        # tete. La boucle ne declenche alors AUCUNE verification unitaire :
        # chaque candidat hors tete a deja son verdict, servi par
        # l'instantane (une passe, pas une par candidat).
        belt_claim_window = min(belt_service_window(args, len(belt_pool)),
                                len(belt_pool))
        belt_check_nums = [it["number"] for it in belt_pool[:belt_claim_window]]
        _belt_phase(f"claims start: {len(belt_check_nums)} numeros "
                    f"(fenetre de service={belt_claim_window})")
        # #22983 -- le pool a ete RE-TRIE en place (settle_belt_head, puis
        # apply_belt_weights) DEPUIS le priming : la fenetre ci-dessus est
        # lue sur l'ordre FINAL et peut contenir des numeros que le priming
        # n'a jamais rafraichis. On re-prime le delta AVANT la phase STRICT
        # (garde en miroir du priming initial : merge-only ne prime pas).
        if not args.belt_merge_only:
            _belt_reprime_claims_delta(belt_check_nums)
        # #22983 -- PHASE RESEAU, avant le tirage : le cache des PRs
        # ouvertes est enumere UNE fois, et les etats des PRs citees par les
        # marqueurs `[DELIVERED]` sont lus en UN appel groupe. Apres ce
        # bloc, `check_claims(..., strict_snapshot=True)` ne peut que
        # repondre « instantane absent » : il ne complete pas a la volee.
        # L'instantane lui-meme a ete rafraichi plus haut, sur la fenetre
        # de SERVICE PRE-TRIS, puis complete ci-dessus sur le DELTA des
        # numeros que les tris (settle, repondersion) ont fait entrer en
        # fenetre : la fenetre de claims n'est PAS un prefixe de la
        # fenetre primee -- c'etait l'hypothese fausse du refus
        # intermittent STRICT (mesure du 08/11 : 56/70 hors fenetre).
        global _BELT_OPEN_PRS_CACHE
        if "PYTEST_CURRENT_TEST" not in os.environ:
            _BELT_OPEN_PRS_CACHE = _build_open_prs_cache_for_belt(args.lane)
        # #24823 tranche 3 -- le prefetch porte sur le POOL entier, pas
        # seulement sur la fenetre de claims : la tranche d'extension de la
        # boucle demande les etats et l'activite des PRs citees par des
        # numeros quisortent de cette fenetre. Sans ce perimetre, la boucle
        # emettait 15 `gh api graphql` (les lots de 50 aliases de
        # `_prefetch_pr_states`) et un `gh pr view` (l'activite d'une PR
        # citee par un numero hors fenetre).
        # En mode `--belt-merge-only`, le PRIMING est saute : la fenetre
        # lue est alors celle des claims (`belt_check_nums`). La tranche 3
        # avait remplace l'argument par `primed_window`, qui n'existe que
        # dans l'autre mode -- `UnboundLocalError` mesure le 29/12 par le
        # test `test_belt_merge_only_flag_is_accepted`.
        prefetch_numbers = (primed_window if not args.belt_merge_only
                            else belt_check_nums)
        _belt_phase(f"PRs prechargees: "
                    f"{_belt_pr_prefetches(prefetch_numbers, args.lane, _BELT_OPEN_PRS_CACHE)}")
        # #22983 -- mode STRICT : la fenetre de claims vient de l'instantane
        # local, jamais d'un sous-processus par candidat. Si l'instantane ne
        # peut pas la servir, le tapis ne complete pas a la volee : il ne
        # sert aucun grain, et il le dit (fail-CLOSED).
        belt_claims = check_claims(belt_check_nums, args.lane,
                                    strict_snapshot=True)
        _belt_phase(f"claims faits: {len(belt_claims)} verdicts")
        if args.belt_replay_export:
            try:
                gh_snapshot = _gh_snapshot_module()
                source_snapshot = gh_snapshot.load_snapshot(REPO)
                replay_input = build_belt_replay_input(
                    pool=belt_replay_pool,
                    family_signal=belt_family_signal,
                    series=series,
                    issue_to_family=issue_to_family,
                    merged_prs=delivery_prs,
                    closed_issues=closed_issues,
                    closed_error=closed_error,
                    # L'invariant du rejeu : `open_count` ne peut pas etre
                    # inferieur au pool exporte. Le compte REEL y est mis,
                    # borne par la taille du pool exporte -- une fermeture
                    # survenue entre la lecture du pool et la mesure ne doit
                    # pas rendre l'export illegible.
                    open_count=max(open_count, len(belt_replay_pool)),
                    seed_source=seed_source,
                    snapshot=source_snapshot,
                    computed_at=NOW,
                )
                path = write_belt_replay_input(args.belt_replay_export,
                                               replay_input)
                print(f"(entrees de rejeu #25082 exportees hors depot : {path})",
                      file=sys.stderr)
            except (BeltReplayError, OSError) as exc:
                print(f"(export de rejeu #25082 non produit : {exc})",
                      file=sys.stderr)
        if belt_claims and all(
                code == CLAIM_CODE_BLOCKED
                and human == CLAIM_HUMAN_SNAPSHOT_ABSENT
                for code, human in belt_claims.values()):
            _msg = ("[22983] l'instantane local ne peut pas servir la fenetre "
                    f"de claims ({len(belt_claims)} numeros) -- le tapis ne "
                    "complete pas a la volee et ne sert AUCUN grain "
                    "(fail-CLOSED).")
            print(_msg, file=sys.stderr if args.json else sys.stdout)
        # Boucle de service extraite (#19390) : claims + sonde de livraison
        # bornee a la fenetre de tete, remplacement dans la meme urne.
        # Epuisement du budget de sondes = fail-OPEN, rapporte en banniere
        # et en JSON (cf belt_pick_with_replacements). Les sondes reelles
        # sont injectees ICI explicitement : les defauts de la boucle sont
        # inertes (#19913) pour que les tests ne sortent jamais sur le
        # reseau par oubli.
        # #25449 -- le budget de BOUCLE s'arme a l'ENTREE de la boucle, comme
        # l'annonce l'aide de `--belt-time-budget` (« en SECONDES pour la
        # BOUCLE de sondage (pas par etape) »). Avant, il etait mesure depuis
        # le debut du RUN : le chargement du pool (258-648 s mesures, #22500)
        # le consumait entierement, et la boucle entrait avec 0 s -- elle
        # ecartait alors TOUS ses candidats comme si un filtre l'avait
        # decide (run B de #25449 : budget 600 s, boucle entree a 511 s
        # restantes, meme issue).
        # Les phases d'amont ont leur PROPRE plafond -- celui du pool, verifie
        # et nomme plus haut -- donc le run reste borne et fail-CLOSED sans
        # que le mur de boucle soit consomme avant d'exister.
        belt_time_remaining, _belt_overrun = _belt_loop_entry(
            args, _belt_t0, _time_belt.monotonic())
        if _belt_overrun is not None:
            _belt_phase(f"ECHEC RAPIDE -- {_belt_overrun['message']}")
            _belt_emit_overrun(args, _belt_overrun)
            _disarm_belt_run_clock()
            return 3
        if belt_time_remaining is not None:
            _belt_phase(f"mur de temps: {belt_time_remaining:.0f}s pour la "
                        f"boucle, arme a son entree ; les phases d'amont ont "
                        f"leur propre plafond (pool : "
                        f"{_belt_pool_ceiling():.0f}s, verifie et nomme)")
        _belt_phase("pick_with_replacements start")
        belt_picks, belt_withheld, belt_pick_state = (
            belt_pick_with_replacements(belt_pool, belt_claims, args,
                                        belt_probe_budget(belt_check_window),
                                        delivered_probe=has_delivered_signal,
                                        cover_probe=cover_probe,
                                        merged_pr_probe=belt_merged_pr_probe,
                                        revocation_probe=(
                                            revoked_after_merge_signal),
                                        recent_marker_probe=(
                                            has_recent_delivery_marker),
                                        snapshot_prime=_belt_snapshot_prime,
                                        container_marker_probe=(
                                            has_recent_container_delivery_marker),
                                        delivery_event_probe=delivery_event,
                                        time_budget_s=belt_time_remaining,
                                        gpu_probe=gpu_gate_probe,
                                        frozen_probe=frozen_probe,
                                        # #25920 -- le plafond doit couvrir la
                                        # fenetre PARCOURUE, pas seulement la
                                        # tete : sinon une tete saturee de
                                        # livraisons epuise le plafond avant
                                        # la fin de la fenetre et le tapis rend
                                        # 0 grain alors que des grains libres
                                        # existent plus loin (mesure Hermes du
                                        # 2026-11-12).
                                        service_window=belt_claim_window))
        _belt_phase(f"pick_with_replacements fait: "
                    f"{len(belt_picks)} retenu(s), {len(belt_withheld)} witheld")
        belt_delivered_failures = belt_pick_state["failures"]
        belt_probe_budget_hit = [belt_pick_state["budget_hit"]]
        # #21436 — deux plafonds distincts, deux rapports distincts : le mur de
        # temps n'est pas le plafond de cout, et une lane qui lit l'un pour
        # l'autre se trompe sur ce qu'elle doit relancer.
        belt_time_budget_hit = [belt_pick_state.get("time_budget_hit", False)]
        if belt_time_budget_hit[0]:
            _belt_phase("mur de temps atteint dans pick_with_replacements : "
                        "sondes restantes non emises (fail-CLOSED : le "
                        "candidat est ecarte, pas servi)")
        # #20923 : defense en profondeur tapis vs candidats obsoletes.
        # Mode `auto` (defaut) : on n'active que si on est en WARN
        # GH-IDENTITY (le compte est partage, le pool est plus sujet a
        # presenter des candidats obsoletes que la lane lirait comme
        # « PRs inexistantes »). Mode `on` : force la verification ; cout
        # additionnel ~1.4 s/candidat, borne par la poignee de tete.
        # Mode `off` : on ne touche pas, le tapis reste silencieux.
        # Le defense en profondeur reste best-effort : on garde un pick
        # dont la requete reseau a echoue (timeout, 5xx, etc.), on ne
        # droppe que les 404/CLOSED confirmes.
        belt_validate_mode = (args.belt_validate or "auto").lower()
        if belt_validate_mode == "auto":
            do_validate = warn_gh_identity
        else:
            do_validate = (belt_validate_mode == "on")
        belt_dropped_validate: list[tuple[int, str]] = []
        if do_validate and belt_picks:
            kept, dropped = validate_picks_live(belt_picks)
            belt_picks = kept
            belt_dropped_validate = dropped
        # #21436 -- le run du tapis est termine : l'echeance cesse d'etre
        # publiee. Les sondes rappelees plus tard dans ce process (tests,
        # appels directs) retrouvent leur timeout plein.
        _BELT_DEADLINE[0] = None
        # #22983 -- le cache des PRs ouvertes a ete produit par la phase
        # reseau ; il ne sert plus apres le tirage.
        if _BELT_OPEN_PRS_CACHE:
            try:
                os.unlink(_BELT_OPEN_PRS_CACHE)
            except OSError:
                pass
            _BELT_OPEN_PRS_CACHE = None
        # Geste 5 #18203 : consigner le tirage du tapis -- candidats servis
        # et tete retenue. Les ecartes (claims tenus, signal de livraison)
        # restent dans la sortie (`withheld`) ; le journal porte la
        # proposition faite a la lane, pas l'arbitrage qui l'a precedee.
        _log_tirage_safe(
            lane=args.lane,
            candidates=[it["number"] for it in belt_picks],
            retained=belt_picks[0]["number"] if belt_picks else None,
            urn="belt", mode="belt")
        # Banniere legere : le tapis ne refuse jamais, mais rappelle
        # les DWELL/zone pour le lecteur (information sans journal).
        if not args.json:
            print(f"#18832 mode tapis roulant -- "
                  f"pool trie par derniere visite, la plus ancienne en tite.")
            print(f"   file complete : {len(belt_pool)} issues ; "
                  f"picks : {len(belt_picks)}.")
            # #25522 point 4 : la fenetre de service et les livraisons en
            # attente sont NOMMEES. « 0 retenu » doit dire ce que la boucle
            # a couvert, sinon la lane ne peut pas distinguer un pool vide
            # d'une fenetre de positions toutes livrees.
            _svc_positions = belt_pick_state.get("service_positions")
            if _svc_positions is not None:
                _svc_extended = (" (fenetre ETENDUE -- moins de grains "
                                 "retenus que demandes, et il restait du "
                                 "temps sous le mur)"
                                 if belt_pick_state.get("service_window_extended")
                                 else "")
                print(f"   fenetre de service : {_svc_positions} "
                      f"position(s) parcourue(s), fenetre "
                      f"{belt_pick_state.get('service_window')}"
                      f"{_svc_extended} ; "
                      f"{belt_pick_state.get('pending_deliveries', 0)} "
                      f"livraison(s) en attente.")
            # #25920 -- le plafond elargi est DIT : une lane qui lit
            # « plafond atteint » doit pouvoir distinguer « la tete est
            # saturee » de « la fenetre parcourue n'a pas ete couverte ».
            _ceil = belt_pick_state.get("probe_budget_ceiling")
            _req = belt_pick_state.get("probe_budget_requested")
            if _ceil and _req and _ceil > _req:
                print(f"   plafond de sondes : {_req} -> {_ceil} "
                      f"(couvre la fenetre de service parcourue)")
            if belt_dead_signal.get("applied"):
                print(f"   tetes mortes : {belt_dead_signal['moved']} issue(s) "
                      f"deja servie(s) a cette lane sans visite, passee(s) en "
                      f"queue pour elle (--no-dead-head-rotation pour les "
                      f"garder en tete).")
            if belt_dropped_validate:
                # #20923 : la lane lit des « PRs inexistantes » alors que
                # le pool vient de `gh issue list` et ses numeros sont
                # toujours reels -- la confusion est ailleurs (souvent
                # EPIC/issue vs PR). On rend la liste explicite plutot
                # que silencieuse : la lane peut confronter a `gh issue
                # view` et lire le verdict au survol. Le mode
                # `belt-validate` se rappelle sur la ligne suivante pour
                # que le lecteur sache COMMENT la liste a ete produite.
                lines = ", ".join(f"#{n} ({c})" for n, c in belt_dropped_validate[:5])
                extra = "" if len(belt_dropped_validate) <= 5 else ", ..."
                print(f"   Validation live (#20923) : {len(belt_dropped_validate)} "
                      f"candidat(s) DROPPE(S) sur la poignee de tete : "
                      f"{lines}{extra}.")
                print(f"      (mode `{belt_validate_mode}`, defense en "
                      "profondeur tapis -- un drop explicite vaut mieux "
                      "qu'un pick que la lane interpreterait comme "
                      "fantome).")
            if belt_withheld:
                held = ", ".join(f"#{it['number']} ({c})" for it, c in belt_withheld[:5])
                print(f"   BLOQUE par une autre lane (skip + replacement) : {held}")
            # Volet GPU (#22747, revue #22939) : les grains SERVIS faute de
            # cible declaree se lisent ici, pas dans les ecarts ci-dessus.
            print_gpu_target_unresolved(
                belt_pick_state.get("gpu_target_unresolved"), indent="   ")
            # Volet livraison (#19390) : ligne propre, distincte du BLOQUE --
            # le motif n'est pas une collision mais un travail deja rendu.
            # #19907 acceptance 2 : une ligne par candidat ecarte pour
            # livraison, avant les agregats -- chaque ecart se lit seul.
            print_delivered_resolved_lines(belt_withheld, indent="   ")
            # #19309 : le gel a sa ligne a lui -- c'est un VETO du
            # coordinateur, pas une livraison, et la lane doit voir POURQUOI
            # le candidat manque.
            print_frozen_resolved_lines(belt_withheld, indent="   ")
            # #19768 : le filtre recent a sa ligne a lui, HORS budget -- ne
            # pas le fondre dans « Signal de livraison », la distinction est
            # la mesure (un candidat ecarte hors budget n'a pas consomme de
            # sonde ; un candidat ecarte par la sonde en a consomme une).
            recent_held = [(it, c) for it, c in belt_withheld
                           if c.startswith("LIVRAISON (recent)")]
            if recent_held:
                numbers = ", ".join(f"#{it['number']}"
                                    for it, _ in recent_held[:5])
                print(f"   Filtre recent (#19768) : {len(recent_held)} "
                      f"candidat(s) ECARTE(S) HORS BUDGET : {numbers}.")
                print("   Marqueur de cloture sur le DERNIER commentaire "
                      "([DELIVERED] / [RELEASED] / [FROZEN] / [INFO] "
                      "candidate-delivered) -- ecarte sans "
                      "consommer de sonde de livraison.")
            delivered_held = [(it, c) for it, c in belt_withheld
                              if c.startswith("LIVRAISON")
                              and not c.startswith("LIVRAISON (recent)")]
            if delivered_held:
                numbers = ", ".join(f"#{it['number']}"
                                    for it, _ in delivered_held[:5])
                print(f"   Signal de livraison : {len(delivered_held)} "
                      f"candidat(s) ECARTE(S) (livre(s) sur main, urne "
                      f"delivered) : {numbers}.")
            if belt_delivered_failures:
                numbers = ", ".join(f"#{n}"
                                    for n in sorted(set(belt_delivered_failures)))
                print(f"!! signal de livraison NON LU sur {numbers} : le tirage")
                print("   est MAINTENU et ces candidats CONSERVES -- une lecture")
                print("   qui n'a pas ABOUTI n'est PAS une absence de signal.")
            belt_cover_failures = belt_pick_state.get("cover_failures") or []
            if belt_cover_failures:
                numbers = ", ".join(f"#{n}"
                                    for n in sorted(set(belt_cover_failures)))
                print(f"!! sonde de couverture NON LUE sur {numbers} : la")
                print("   recherche de PR couvrante n'a pas abouti (reseau, 403,")
                print("   payload illisible). Le tirage est MAINTENU et ces")
                print("   candidats CONSERVES -- une lecture qui n'a pas ABOUTI")
                print("   n'est PAS une absence de PR couvrante.")
            # #20265 : meme doctrine pour le claim, juxtaposee a la ligne
            # ci-dessus -- les deux lectures ratees se lisent ensemble.
            print_claim_unread_report(belt_pick_state.get("claim_unread"),
                                      args.lane)
            # Mesure #17528 : la SONDE DE LIVRAISON DU CONTENEUR se taisait
            # elle aussi en cas d'echec de lecture -- un conteneur portant un
            # marqueur `[INFO] candidate-delivered` pouvait etre resservi sans
            # que rien ne le signale. Meme doctrine que pour le claim.
            print_container_unread_report(
                belt_pick_state.get("container_unread"), args.lane)
            # Mesure #17528 : la SONDE DU MARQUEUR RECENT se taisait
            # elle aussi sur echec de lecture (403 / reseau) -- et son
            # `None` etait indiscernable d'un « pas de marqueur ».
            print_marker_unread_report(
                belt_pick_state.get("marker_unread"), args.lane)
            # #24516 : meme doctrine pour la SONDE DE GEL. Le gel est un veto
            # transversal : un gel non lu laisse passer un candidat que le
            # gel aurait ecarte, et l'operateur n'apprendait l'echec que par
            # le JSON (`frozen_signal.unread`) -- jamais en texte, alors que
            # les quatre lectures voisines ont chacune leur rapport.
            print_frozen_unread_report(
                belt_pick_state.get("frozen_unread"), args.lane)
            print_belt_budget_report(belt_probe_budget_hit[0])
            # c2817 -- les candidats dont la livraison n'a pas pu etre lue
            # (plafond de sondes) sont nommes comme « a sonder » : ils ne
            # portent AUCUN ordre de claim, et la lane ne doit pas les
            # traiter comme des grains libres.
            unprobed_budget = belt_pick_state.get("budget_unprobed") or []
            if unprobed_budget:
                numbers = ", ".join(f"#{n}"
                                    for n in sorted(set(unprobed_budget)))
                print(f"   A SONDER : {len(set(unprobed_budget))} "
                      "candidat(s) NON VERIFIE(S) -- plafond de sondes "
                      f"atteint avant la lecture de livraison : {numbers}.")
                print("   Aucun de ces candidats ne porte d'ordre de claim : "
                      "les sonder avant de les servir (c2817).")
                if not belt_picks:
                    # Le mandat du 11/11 (11:45Z) : « le tapis doit servir
                    # toutes les issues, repare ce qui doit etre repare ».
                    # Le plafond vide la fenetre lue : le tapis ne rend
                    # alors AUCUN grain -- il ne le doit pas (un grain non
                    # lu = un claim sur un travail deja livre), mais il doit
                    # DIRE comment rouvrir la fenetre.
                    print("   AUCUN GRAIN SERVI : le plafond de sondes a "
                          "vide la fenetre lue.")
                    print("   Pour elargir la fenetre lue, relancer avec un "
                          "quota plus grand")
                    print("   (--grains N : la fenetre vaut max(N + 4, 8) et "
                          "le plafond 3 x fenetre + 12).")
            if belt_time_budget_hit[0]:
                print("   Mur de temps du tapis atteint (#21436, #22983) : la")
                print("   boucle a cesse de sonder a l'echeance, et les sondes")
                print("   lentes (claims, marqueur recent, validate_picks_live)")
                print("   sont clampees au temps restant. Un candidat dont une")
                print("   lecture n'a pas pu etre emise est ECARTE, avec la")
                print("   raison nommee dans la sortie : le tirage ne rend donc")
                print("   AUCUN grain non verifie. Relancer avec un budget plus")
                print("   large (--belt-time-budget) pour elargir la fenetre")
                print("   servie si aucun grain n'a ete rendu.")
            # #18832 spec : la fenetre collision entre tirage et pose du
            # [CLAIMED] reste ouverte tant que la lane n'a pas poste le
            # claim. On rappelle ici que la lane doit poser le claim
            # AVANT toute autre action sur la tete du tapis -- sinon deux
            # lanes peuvent croire leur chacune leur copie de la meme issue.
            # Le picker n'a pas de flag --dry-run ; la fenetre collision
            # reste ouverte par construction et la lane DOIT poser le
            # claim avant edition (cf lane-claim-protocol.md regle 1).
            if belt_picks:
                top = belt_picks[0]
                print(f"   ACTION REQUISE : poser [CLAIMED] lane {args.lane} sur "
                      f"#{top['number']} avant edition -- cf lane-claim-protocol.")
                if belt_probe_budget_hit[0]:
                    # c2817 -- le plafond de sondes n'est PLUS fail-OPEN : un
                    # candidat dont la livraison n'a pas ete lue est ecarte
                    # (« a sonder », liste nommee plus haut) et n'atteint donc
                    # jamais cette ligne. La tete servie ici a ETE lue. Ce qui
                    # reste a dire, c'est que le plafond a touche la fenetre
                    # servie : d'autres candidats ont ete laisses non lus, et
                    # ils sont nommes dans le rapport « A SONDER ».
                    print("   Plafond de sondes atteint sur la fenetre servie :")
                    print("   la tete ci-dessus a ETE lue ; les candidats dont la")
                    print("   livraison n'a pas pu etre lue sont nommes « A")
                    print("   SONDER » plus haut et ne portent AUCUN ordre de")
                    print("   claim (c2817).")
            # #17038 (residu du 2026-10-09) -- contrat de verdict : un pick
            # dont le claim est ERROR n'est PAS un candidat libre, c'est un
            # candidat NON MESURE. Le servir reste le comportement (le tapis
            # ne refuse jamais, faux-BLOQUE interdit cf #18836), mais jamais
            # sous le vocabulaire du libre : la lane doit relire le claim a
            # la main avant toute edition dessus.
            unmeasured = [
                it["number"] for it in belt_picks
                if belt_claims.get(it["number"],
                                   (CLAIM_CODE_ERROR, ""))[0] == CLAIM_CODE_ERROR
            ]
            if unmeasured:
                print(f"   claim NON MESURABLE (sonde de claim tombee, GraphQL"
                      f" puis REST) : "
                      f"{', '.join('#'+str(n) for n in unmeasured)} -- pas des"
                      f" candidats 'libres' : relire "
                      f"`python scripts/check_lane_claim.py <N>` avant edition.")
            print()
        if args.json:
            # Surface JSON compatible avec la volee ponderee : `picks`,
            # `claims`, `withheld` -- les consommateurs existants
            # (`continue` skill, dashboards) ne lisent pas d'autres champs.
            # ``claims`` rend maintenant un objet ``{code, human}`` par item
            # servi : le code machine est ce que le tapis a tranche, le
            # human reste lisible. Cf CHANGES_REQUESTED #18836 point 6.
            out_belt = {
                "mode": "belt",
                "lane": args.lane,
                "pool_initial": len(admitted),
                "belt_pool_size": len(belt_pool),
                # #25449 -- le budget de BOUCLE reellement arme a son entree
                # (None si le mur est desactive). C'est ce que la boucle a
                # pu utiliser : une lane qui compare le mur a une duree de
                # run doit lire CECI, pas le plafond d'amont.
                "belt_loop_budget_s": belt_time_remaining,
                "filter_active": filter_active,
                # #20923 : defense en profondeur tapis vs candidats obsoletes.
                # Surface JSON stable : `belt_validate` renseigne la policy
                # employee, `dropped_by_validate` la liste des drops avec
                # leur cause. Les consommateurs (continue skill, dashboards)
                # peuvent confronter picks vs dropped -- le chiffre rendu
                # ici n'est PAS un verdict sur la validite du pool, c'est
                # un echo du geste de la poignee de tete.
                "belt_validate": {
                    "mode": belt_validate_mode,
                    "active": do_validate,
                    "triggered": bool(warn_gh_identity),
                    "dropped": [{"number": n, "reason": c}
                                for n, c in belt_dropped_validate],
                },
                "picks": [
                    {**it, "delivery_status": _belt_delivery_status(it)}
                    for it in belt_picks
                ],
                # #25082 point C -- l'etat de la resolution de zone, sur le
                # tirage lui-meme. `measured: false` se distingue de
                # `resolved: 0` : le premier dit « l'organe amont n'a pas
                # repondu », le second dit « le grain ne porte aucune zone ».
                "family_signal": belt_family_signal,
                # #25082 A + B -- la repondersion et son effet mesure :
                # `legacy_head` est la tete de file AVANT repondersion,
                # `weighted_head` apres. Les deux sont lus sur le meme
                # pool et la meme graine : c'est le rejeu de l'acceptance 2.
                "weight_signal": belt_weight_signal,
                # #24373 : les EPICs Origami parques (le pli suivant n'est pas
                # deplie -- geste reserve au coordinateur). Ils ne sont pas
                # servis aux lanes ; le tableau du coordinateur les affiche
                # dans « Origami en attente de depliage ».
                "origami_parking": _origami_state,
                "claims": {str(it["number"]): {
                    "code": (belt_claims.get(it["number"],
                                              (CLAIM_CODE_ERROR, "(no check)"))[0]),
                    "human": (belt_claims.get(it["number"],
                                               (CLAIM_CODE_ERROR, "(no check)"))[1]),
                } for it in belt_picks},
                "withheld": [{"number": it["number"], "title": it["title"],
                              "cause": c} for it, c in belt_withheld],
                # #21067 correctif 1 : ce que le plafond de livraisons a
                # ecarte POUR CETTE LANE (les autres lanes le voient). Nomme,
                # jamais silencieux -- un plafond muet se lit comme une
                # famine du pool.
                "epic_delivery_cap": {
                    "cap": args.epic_delivery_cap,
                    # Correctif 2 : `state` porte le troisieme cas que le
                    # booleen `active` ecrasait. `active: false` sur une
                    # mesure a zero faisait lire un garde inactif la ou il
                    # avait tourne ; `active` reste pour les consommateurs
                    # existants et vaut « le garde a pu s'appliquer ».
                    "state": _epic_cap_state,
                    "active": _epic_cap_state == "measured",
                    "dropped": [{"number": it["number"],
                                 "title": it["title"],
                                 "cause": c} for it, c in _epic_drops],
                },
                # Volet livraison du tapis (#19390) : les trois etats ont
                # trois messages distincts (ecarte / lecture en echec /
                # non sonde), fail-OPEN sur les deux derniers -- meme
                # contrat que print_delivered_signal_report.
                "delivered_signal": {
                    "withheld": [it["number"] for it, c in belt_withheld
                                 if c.startswith("LIVRAISON")],
                    # #16589 (releve po-2025 du 2026-11-03) : quand un
                    # plafond a coupe la sonde, `withheld` est une borne
                    # INFERIEURE, jamais un etat propre -- sans cette cle,
                    # un `[]` se lit « rien a signaler » alors que la fin
                    # d'urne n'a pas ete verifiee.
                    "withheld_complete": not (belt_probe_budget_hit[0]
                                              or belt_time_budget_hit[0]),
                    # #19768 : les exclusions du filtre recent sont HORS
                    # budget -- les nommer separement, sinon la distinction
                    # « ecarte sans consommer de sonde » disparait du JSON.
                    # ``withheld`` reste le SURSET (toutes causes LIVRAISON)
                    # pour les consommateurs existants.
                    "recent_withheld": [it["number"] for it, c in belt_withheld
                                        if c.startswith("LIVRAISON (recent)")],
                    "recent_filtered": belt_pick_state.get(
                        "recent_filtered", 0),
                    "unread": sorted(set(belt_delivered_failures)),
                    "cover_probes_failed": sorted(
                        set(belt_pick_state.get("cover_failures") or [])),
                    "budget_hit": belt_probe_budget_hit[0],
                    # #21436 : le mur de temps est un plafond DISTINCT du
                    # plafond de sondes -- les confondre ferait lire « cout
                    # epuise » la ou la borne de run a coupe.
                    "time_budget_hit": belt_time_budget_hit[0],
                },
                # Volet claim (#20265) : le pendant du volet livraison. Une
                # liste vide dit « toutes les lectures TENTEES ont abouti » --
                # jamais « aucun candidat ». Un controle non demande
                # (`--no-check-claims`, tirage sans lane) n'y figure pas : le
                # code de repli y est indistinguable d'un echec, seul le
                # premier est un fail-OPEN a signaler.
                "claim_signal": {
                    "probes_attempted": bool(args.lane),
                    "unread": sorted(set(belt_pick_state.get("claim_unread")
                                         or [])),
                },
                # Volet GPU (#22747, revue #22939) : meme contrat que la
                # volee ponderee -- `target_unresolved` liste les grains
                # SERVIS sans cible declaree (aucun device protege, et le
                # fait est nomme), `withheld` les grains ecartes par la
                # porte.
                "gpu_signal": {
                    "target_unresolved": belt_pick_state.get(
                        "gpu_target_unresolved") or [],
                    "withheld": [it["number"] for it, c in belt_withheld
                                 if c.startswith("GPU : ")],
                },
                # Volet marqueur de LIVRAISON (mesure #17528, 2026-10-26) :
                # deux sondes de commentaire distinctes, deux verdicts
                # distincts. Un `None` (lecture ratee) y etait muet et
                # indiscernable d'un « pas de marqueur » -- le tapis pouvait
                # donc resservir un conteneur livre sans que la sortie le
                # dise. Les deux listes sont videes SI la lecture n'a pas ete
                # tentee, et renseignees si elle a echoue.
                "marker_signal": {
                    "recent_unread": sorted(set(belt_pick_state.get(
                        "marker_unread") or [])),
                    "container_unread": sorted(set(belt_pick_state.get(
                        "container_unread") or [])),
                },
                # Volet GEL (#19309) : le gel est un veto transversal, et son
                # propre volet est separe des marqueurs de livraison -- un
                # parapluie n'herite pas de la livraison de ses enfants, mais
                # il herite de son PROPRE gel. `withheld` = candidats ecartes
                # par la porte de gel, `unread` = lectures ratees (fail-OPEN
                # signale).
                "frozen_signal": {
                    "withheld": [it["number"] for it, c in belt_withheld
                                 if c.startswith("GEL (")],
                    "filtered": belt_pick_state.get("frozen_filtered", 0),
                    "unread": sorted(set(belt_pick_state.get(
                        "frozen_unread") or [])),
                },
                # #25522 point 4 : ce que la boucle de service a COUVERT.
                # Sans ces nombres, « 0 retenu » est muet : la lane ne peut
                # pas distinguer « le pool est vide » de « les positions
                # vues etaient toutes livrees ». `extended` dit si la
                # fenetre a ete elargie (11/11 : elle l'est tant que la lane
                # a moins de grains que demandes ET qu'il reste du temps
                # sous le mur ; `tranches_primed` compte les tranches dont
                # l'instantane a ete complete en cours de boucle).
                "service_window": {
                    "positions": belt_pick_state.get("service_positions"),
                    "window": belt_pick_state.get("service_window"),
                    "extended": bool(belt_pick_state.get(
                        "service_window_extended")),
                    "pending_deliveries": belt_pick_state.get(
                        "pending_deliveries", 0),
                    "tranches_primed": belt_pick_state.get(
                        "service_tranches_primed", 0),
                },
                # Mandat user 2026-11-11 : issues servies a la lane sans
                # visite depuis (journal de la machine). `applied` dit si
                # elles sont passees en queue (jamais pour une lane d'urne :
                # le coordinateur les voit nommees, pour decomposer, geler ou
                # fermer).
                "dead_heads": belt_dead_signal,
                # Volet bulk GraphQL (#19643, ai-01 review 5568273366) :
                # `fallback_count` est le nombre de numeros absents de
                # la map bulk et qui ont du recourir a la sonde unitaire
                # (`gh issue view --json comments` ~1.4 s/appel). Une
                # valeur elevee (>= 1) signale que la fenetre du bulk
                # est plus etroite que celle de `settle_belt_head` --
                # la piste 1 a deja ete appliquee (bulk_targets elargi
                # a `belt_check_window * 3 + 12`), mais le compteur
                # reste utile comme diagnostic en cas de regression.
                "bulk_signal": {
                    "bulk_targets": bulk_targets if "bulk_targets" in locals() else [],
                    "fallback_count": len(fallback_used) if "fallback_used" in locals() else 0,
                    "fallback_nums": (sorted(fallback_used)
                                      if ("fallback_used" in locals()
                                          and fallback_used) else []),
                    "bulk_err": bulk_err if "bulk_err" in locals() else None,
                },
                "last_delivery_window_days": delivery_window_days,
                "substance_drought": {"triggered": False, "measured": False,
                                      "run": 0, "mode": "belt-bypassed"},
                "lane_record": lane_record,
                "cache": cache_status,
            }
            # #18866 point 2 : la sortie --json rend UN document. Si le
            # garde rouge/WIP s'est declenche, sa charge utile est fusionnee
            # sous la cle `repair` (memes champs que le document standalone
            # du mode non-belt). Sinon la cle est None, ce qui dit au
            # consommateur que la lane n'a pas de reparation a faire.
            if "repair_payload" in locals():
                out_belt["repair"] = repair_payload
            else:
                out_belt["repair"] = None
            # #24461 (c) point 4 -- ce que le tapis ecarte ne disparait
            # pas : la liste des issues ecartees pour CHACUN des deux motifs
            # est nommee, separement, dans la sortie JSON.
            _motif_withheld = [
                {"number": it["number"], "cause": c or "",
                 "classe": delivery_grammar.motif_class(c or "")}
                for it, c in belt_withheld
            ]
            out_belt["delivery_motifs"] = {
                "epic_wide": sorted({w["number"] for w in _motif_withheld
                                     if w["classe"] == "epic_wide"}),
                "living_dossier": sorted({w["number"] for w in _motif_withheld
                                          if w["classe"] == "living_dossier"}),
                # La classe est lue dans le MOTIF, pas dans toute la cause :
                # une cause « dossier CLOSE » porte aussi la chaine
                # `CLOSURE PREFLIGHT`, et une sous-chaine la classait a tort
                # comme « dossier vivant ».
                "unclassified": sorted({w["number"] for w in _motif_withheld
                                        if w["classe"] is None
                                        and w["cause"].startswith("LIVRAISON")}),
            }
            print(json.dumps(out_belt, ensure_ascii=False, indent=2))
        else:
            # Sortie texte : un tableau compact, aligne sur la volee
            # ponderee. Meme format de colonnes : urn, age, inact, vus,
            # genre, p, titre.
            header = (f"{'urne':<10} {'statut':<9} {'age':>4} {'inact':>5} "
                      f"{'vus':>4} {'genre':<14} {'p':>5}  titre")
            print(header)
            print("-" * len(header))
            for it in belt_picks:
                urn = it.get("klass", "grain")
                delivery_status = _belt_delivery_status(it)
                age = int(it.get("age", 0))
                inact = int(it.get("idle", 0))
                vus = visits.get(it["number"], 0)
                genre = it.get("genre", "")
                stamp = belt_visit_stamp(it)
                # Le titre est precede du marqueur "jamais servie" quand
                # aucune visite n'est connue (ni merge, ni claim, ni
                # sous-issue) : c'est elle que la file remonte en tete.
                marker = "[NEVER] " if stamp is None else ""
                title = it.get("title", "")[:60]
                print(f"{urn:<10} {delivery_status:<9} {age:>4}j "
                      f"{inact:>5}j {vus:>4} "
                      f"{genre:<14} {'-':>5}  {marker}{title}")
            print()
            print("Belt : pool trie par date de derniere visite -- merge, "
                  "claim ou sous-issue (None = jamais servie, classee par sa "
                  "creation). Deterministe, sans ponderation.")
        # #20053 producteur : la tete du tapis vient d'etre calculee, on la
        # publie. L'ecriture est LOCALE et l'appel MCP est IMPRIME -- c'est
        # l'agent qui l'execute (modele `debt_ledger`), aucune ecriture sous
        # `$ROOSYNC_SHARED_PATH`. Le compte rendu va sur stderr quand stdout
        # porte un document machine (--json), sur stdout sinon.
        if args.board_write:
            stream = sys.stderr if args.json else sys.stdout
            board_withheld = board_withheld_from_claims(
                belt_pool, belt_withheld, belt_claims, args.board_head)
            snapshot = build_board_snapshot(
                belt_pool, board_withheld, lane=args.lane,
                computed_at=board_utcnow(), head=args.board_head)
            written = write_board_snapshot(args.board_write, snapshot)
            over = "" if written["within_budget"] else " -- PLAFOND DEPASSE"
            print(f"[board] tete du tapis : {written['items']} item(s) et "
                  f"{written['withheld']} ecarte(s), {written['bytes']} octets "
                  f"(plafond {BOARD_MAX_BYTES}), titres={written['title_policy']}"
                  f"{over}", file=stream)
            print(f"[board] ecrit : {written['path']}", file=stream)
            print(f"[board] publier avec : "
                  f"{board_publish_call(written['path'])}", file=stream)
        return 0
    filtered, filter_funnel = filter_candidates_with_continuity(
        admitted,
        exclude_issues=excluded_issues,
        required_labels=required_labels,
        excluded_labels=excluded_labels,
        min_age_days=args.min_age_days,
        max_age_days=args.max_age_days,
        min_idle_days=args.min_idle_days,
        max_idle_days=args.max_idle_days,
        urns=selected_urns,
    )
    # Reserve globale admissible : utilisee seulement si la poignee locale est
    # epuisee APRES les checks live de claim/livraison. Les deux protections
    # structurelles restent appliquees ici : exclusions explicites et urnes.
    fallback_filtered, _ = filter_candidates(
        admitted,
        exclude_issues=excluded_issues,
        urns=selected_urns,
    )
    fallback_by_class = {
        k: [it for it in fallback_filtered if it["klass"] == k]
        for k in ("grain", "umbrella", "delivered")
    }
    filter_funnel.update({
        "pool_initial": len(pool),
        "admitted": len(admitted),
        "admission_withheld": len(pool) - len(admitted),
    })
    by_class = {k: [it for it in filtered if it["klass"] == k]
                for k in ("grain", "umbrella", "delivered")}

    # Graine : (lane, heure UTC, reroll). Lanes differentes -> tirages
    # differents ; meme lane dans l'heure -> tirage identique (idempotent).
    seed_src, rng = run_rng(args, NOW)

    # Le tirage est claim-aware, et le remplacement est ce qui compte.
    # Mesure du 2026-08-29 : quatre collisions en quatre jours (#13310, et
    # les trois paires #12948<-#12791, #12984<-#12983, #13016<-#12758,
    # PRs ouvertes le 25/08 et supersedees le 28/08 par d'autres lanes sur
    # les MEMES issues). Le gate CI `lane_claim_required` dit lui-meme ce
    # qu'il ne fait pas : << The gate cannot prevent the collision (once
    # the PR exists the work is written) >>. Il empeche le MERGE, pas
    # l'ecriture. La prevention doit donc vivre en amont, ici -- et elle ne
    # peut pas etre optionnelle : un tirage qui propose une issue tenue par
    # une autre lane FABRIQUE la collision qu'il faudra arbitrer ensuite.
    # G-VAR-1 recoit son organe (#13086) : le tirage a une MEMOIRE. Une lane
    # en secheresse de substance ne recoit plus une loterie ou le CONTENU est
    # seulement mieux pondere -- elle recoit un tirage RESTREINT au CONTENU.
    # Place APRES le garde rouge (reparer son rouge reste la premiere tache,
    # mandat user 2026-08-24) et AVANT le tirage, pour la meme raison que lui :
    # un candidat META deja sous les yeux quand la restriction arrive, c'est
    # lui qui gagne.
    drought = {"triggered": False, "measured": False, "run": 0}
    drought_fell_back = False
    if args.lane:
        grains_hist, grains_err = fetch_merged_grains()
        drought = substance_drought(args.lane, grains_hist, args.drought_run,
                                    grains_err)
        if drought["triggered"] and not args.ignore_drought:
            restricted = {k: [it for it in v if drought_admits(it)]
                          for k, v in by_class.items()}
            # Degradation gracieuse : si la restriction vide les urnes, on rend
            # le tirage NON restreint plutot que rien. Ne rien rendre
            # fabriquerait l'idle que ce garde existe pour empecher -- et
            # l'absence de grain de contenu piochable est un defaut de
            # provisionnement a ECRIRE, pas un motif de silence.
            if restricted["grain"] or restricted["umbrella"]:
                by_class = restricted
                by_class["delivered"] = []
                fallback_by_class = {
                    k: [it for it in v if drought_admits(it)]
                    for k, v in fallback_by_class.items()
                }
                fallback_by_class["delivered"] = []
            else:
                drought_fell_back = True
            if not args.json:
                print_drought_banner(
                    drought,
                    len(by_class["grain"]) + len(by_class["umbrella"]),
                    drought_fell_back)
        elif drought["triggered"] and args.ignore_drought and not args.json:
            print(f"(secheresse de substance ignoree : {drought['run']} merges "
                  f"sans CONTENU -- justification ecrite attendue)",
                  file=sys.stderr)
            print()
        elif not drought["measured"] and not args.json:
            print(f"(secheresse NON MESUREE : {drought['error']} -- le tirage "
                  "ne prouve donc rien sur le plancher G-VAR-1)",
                  file=sys.stderr)
            print()

    # Le mode --json doit dire la MEME chose que la banniere texte. Sans ces
    # deux cles, un consommateur machine voit `triggered: true` sans pouvoir
    # distinguer les deux issues opposees : le tirage a-t-il ete RESTREINT aux
    # genres CONTENU (le garde a mordu, la lane recoit un grain qui tient le
    # plancher), ou a-t-il ete rendu SANS restriction faute de candidat de
    # contenu piochable ? Le second cas est un defaut de PROVISIONNEMENT a
    # ecrire au coordinateur (variation-protocol section 4), et c'est
    # precisement celui qu'un silence rendrait invisible. Finding NanoClaw
    # sur #13884, tenue : la forme du payload est stable quel que soit le
    # chemin, pour qu'une absence de cle ne se lise jamais comme un faux.
    drought["fell_back"] = drought_fell_back
    drought["restricted_candidates"] = (
        len(by_class["grain"]) + len(by_class["umbrella"])
        if drought.get("triggered") and not args.ignore_drought
        and not drought_fell_back
        else None)

    continuity = {"used": False}
    picks, claims, claim_conflicts = draw_unclaimed(
        by_class, args, rng, visits, series, issue_to_family,
        delivery=delivery_weights if args.delivery_boost_max > 0 else None,
        delivered_probe=delivered_probe, delivered_state=delivered_state,
        cover_probe=cover_probe,
        fallback_by_class=fallback_by_class,
        continuity_state=continuity,
        long_visits=long_visits,
        gpu_probe=gpu_gate_probe,
        frozen_probe=frozen_probe)
    withheld.extend(claim_conflicts)
    delivery = recent_delivery(picks)
    # Geste 5 #18203 : consigner la volee ponderee. L'urne journalisee est
    # celle du grain retenu (tete de la poignee servie) ; une poignee vide
    # se consigne aussi -- c'est un fait de tirage, pas une absence.
    _log_tirage_safe(
        lane=args.lane,
        candidates=[p["number"] for p in picks],
        retained=picks[0]["number"] if picks else None,
        urn=(picks[0]["klass"] if picks else "aucun"), mode="weighted")

    # Calcule AVANT la branche --json : sans ca, l'avertissement de cache
    # disparaissait sur la surface que les lanes utilisent reellement (`.vibe/
    # commands/continue.md` documente `--json` comme premier geste de
    # selection). Un hit non verifie serait reste visible en structure
    # (`cache.pool.verified == false`) mais muet en clair -- or c'est
    # precisement le silence que #17096 designe comme le defaut.
    notice = cache_notice_lines(cache_status, show_all=args.cache_status)
    if args.cache_status and slice_stats:
        # #19236 : le cout du corpus etait invisible -- dire combien de
        # tranches le cache a servies est ce qui rend le gain mesurable.
        notice.append(
            "Cache tranches (#19236) : {} servie(s) depuis le cache, "
            "{} telechargee(s)".format(
                slice_stats.get("hits", 0), slice_stats.get("fetches", 0))
        )

    if args.json:
        print(json.dumps({
            "lane": args.lane, "seed_src": seed_src,
            "session_genres_penalized": list(args.prev_genre),
            "pool": {k: len(v) for k, v in by_class.items()},
            "picks": picks, "claims": {str(k): {"code": code, "human": human}
                                  for k, (code, human) in claims.items()},
            "withheld": [{"number": it["number"], "title": it["title"],
                          "cause": c} for it, c in withheld],
            "dwell_hours": args.dwell_hours,
            "admit_reason": args.admit_reason,
            "wip_reason": args.wip_reason,
            "series_measured": series_err is None,
            "series_error": series_err,
            "series_zones": sorted(
                ({"family": f, **z} for f, z in series.items()),
                key=lambda d: (-d["new_notebooks"], -d["prs"]))[:10],
            "zone_balance": sorted(
                ({"family": f, **b} for f, b in balance.items()),
                key=lambda d: (-d["new_notebooks"], -d["expansion"]))[:10],
            "visits_window_days": VISITS_WINDOW_DAYS,
            "visits_measured": visits_err is None,
            "visits_error": visits_err,
            "visits_top": sorted(({"issue": k, "n": v} for k, v in visits.items()),
                                 key=lambda d: (-d["n"], d["issue"]))[:10],
            "long_visits_window_days": LONG_VISITS_WINDOW_DAYS,
            "long_visits_measured": long_visits_err is None,
            "long_visits_error": long_visits_err,
            "long_visits_top": sorted(
                ({"issue": k, "n": v} for k, v in long_visits.items()),
                key=lambda d: (-d["n"], d["issue"]))[:10],
            "umbrella_delivery": {
                **delivery_sig,
                "items": {str(k): v for k, v in delivery_sig["items"].items()},
                "boost_max_applied": args.delivery_boost_max,
                "calibration_max": 0.5,
            },
            "recent_delivery": {str(k): v for k, v in delivery.items()},
            "delivered_signal": {
                "include_delivered": bool(args.include_delivered),
                "probes_failed": sorted(set(delivered_state["failures"])),
                "cover_probes_failed": sorted(
                    set(delivered_state.get("cover_failures") or [])),
                "budget_hit": delivered_state["budget_hit"],
                # #16589, pendant pondere de la cle belt : `withheld`
                # (niveau racine) est complet seulement si aucun plafond
                # n'a coupe la sonde.
                "withheld_complete": not delivered_state["budget_hit"],
                "max_probes": DELIVERED_SIGNAL_MAX_PROBES,
            },
            # Pendant du volet livraison, meme doctrine (#20265) :
            # `probes_attempted` est la parce que ce chemin peut legitimement
            # NE PAS sonder (`--no-check-claims`, tirage sans lane) -- sans
            # elle, une liste vide se lirait « tout a abouti » alors qu'elle
            # peut dire « rien n'a ete mesure ». Les deux etats ne se disent
            # pas avec le meme silence.
            "claim_signal": {
                "probes_attempted": bool(args.check_claims and args.lane),
                "unread": sorted(set(delivered_state.get("claim_unread")
                                     or [])),
            },
            # Volet GPU (#22747, revue #22939) : `target_unresolved` est la
            # liste des grains GPU-borneS **SERVIS** faute de cible
            # declaree -- l'inverse d'un ecart, et c'est pourquoi il ne vit
            # pas dans `withheld`. Sans cette cle, la porte se lirait
            # « tout est protege » alors qu'elle n'a rien eu a proteger.
            "gpu_signal": {
                "target_unresolved": delivered_state.get(
                    "gpu_target_unresolved") or [],
                "withheld": [it["number"] for it, c in withheld
                             if c.startswith("GPU : ")],
            },
            # Volet GEL (#19309) : distinct du volet livraison -- le gel est
            # un veto transversal, la livraison reste un fait de classe.
            "frozen_signal": {
                "withheld": [it["number"] for it, c in withheld
                             if c.startswith("GEL (")],
                "filtered": delivered_state.get("frozen_filtered", 0),
                "unread": sorted(set(delivered_state.get("frozen_unread")
                                     or [])),
            },
            "red_backlog": backlog,
            # #25522 : le picker dit qu'il est perime (booleen), et porte
            # les deux SHA (blob local vs blob a `origin/main`) a cote.
            **stale_picker_payload(stale_picker),
            "substance_drought": drought,
            "lane_record": lane_record,
            "cache": cache_status,
            "filters": {
                "active": filter_active,
                "excluded": requested_filter_funnel(filter_funnel)["excluded"],
                "funnel": filter_funnel,
                "fallback_after_claims": continuity["used"],
            },
        }, ensure_ascii=False, indent=2))
        # STDERR : la sortie machine reste du JSON pur (stdout), mais l'humain
        # qui lit la console -- et tout log qui capture stderr -- voit
        # l'avertissement. Le rendre seulement en structure laissait le doute
        # lisible par la machine et invisible pour l'operateur.
        for line in notice:
            print(line, file=sys.stderr)
        return 0

    if notice:
        for line in notice:
            print(line)
        print()
    non_default_filters = {
        key: value
        for key, value in filter_active.items()
        if value not in (None, [], sorted(URN_NAMES))
    }
    if non_default_filters:
        requested_funnel = requested_filter_funnel(filter_funnel)
        details = ", ".join(
            f"{name}={count}"
            for name, count in requested_funnel["excluded"].items()
        ) or "aucune exclusion"
        print(
            f"Filtres locaux : {requested_funnel['initial']} admis -> "
            f"{requested_funnel['final']} candidats ({details})."
        )
        if filter_funnel.get("fell_back"):
            print("   Repli automatique applique : labels et bornes locales relaches ;")
            print("   exclusions explicites et urnes autorisees conservees.")
        print()
    if continuity["used"]:
        print("Repli de continuite apres claims/livraisons : la poignee locale")
        print("etait epuisee ; remplacement pris dans le pool global admissible.")
        print("Exclusions explicites, urnes, claims et livraisons restent proteges.")
        print()
    if series_err:
        if (cache_status.get("series") or {}).get("status") == "stale":
            print(f"(saturation FRAICHE NON MESUREE : {series_err} -- "
                  "payload stale explicitement signale et amortissement ancien applique)",
                  file=sys.stderr)
        else:
            print(f"(saturation de zone NON MESUREE : {series_err} -- "
                  "aucun amortissement de serie applique)", file=sys.stderr)
        print()
    else:
        chaudes = [(f, b) for f, b in balance.items()
                   if b["new_notebooks"] >= 3]
        chaudes.sort(key=lambda kv: (-kv[1]["new_notebooks"],
                                     -kv[1]["expansion"]))
        umbrellas = zone_umbrellas(issue_to_family, pool, series)
        if chaudes:
            print("Zones chaudes (14 j) -- parite expansion/consolidation :")
            for f, b in chaudes[:5]:
                exp, con = b["expansion"], b["consolidation"]
                verdict = zone_verdict(b)
                if is_runaway(b):
                    verdict = "EMBALLEMENT"
                parents = sorted((umbrellas.get(f) or {}).items(),
                                 key=lambda kv: -kv[1])
                epic = (" ".join("#{}".format(n) for n, _ in parents[:2])
                        if parents else "(aucun EPIC declare)")
                print("  {:>2d} neufs | {:>2d} expansion / {:>2d} consolidation "
                      "  {:12s} {}".format(
                          b["new_notebooks"], exp, con, verdict, f))
                print("       alimentee par {}".format(epic))
            print("  (un EPIC qui alimente une zone doit produire autant de "
                  "consolidation que d'expansion -- mandat user 2026-08-28)")
            print("  EMBALLEMENT = la zone recoit plus vite qu'elle ne "
                  "consolide. La parite porte sur les grains OUVERTS, elle ne "
                  "voit pas le RYTHME de ce qui est deja tombe : trois remedes "
                  "ouverts ne repondent pas a onze arrivees. Le remede est "
                  "d'ouvrir la consolidation dans l'EPIC nomme -- ou, s'il n'y "
                  "en a aucun, d'en declarer un : une zone chaude sans EPIC "
                  "n'a personne de comptable pour la contrepartie.")
            print()
    print_lane_record(lane_record)
    print_delivery(delivery_sig, args.delivery_boost_max)
    print(f"Pool ouvert : {len(pool)} issues.")
    print(f"Candidats apres admission/filtres : "
          f"{len(by_class['grain'])} grains "
          f"+ {len(by_class['umbrella'])} umbrella "
          f"+ {len(by_class['delivered'])} candidate-delivered")
    if args.admit_reason:
        print(f"!! --admit-reason : garde d'admission passe outre "
              f"({args.admit_reason!r}). A reporter sur l'issue retenue.")
    elif withheld:
        dwell_n = sum(1 for _, c in withheld if c.startswith("DWELL"))
        claim_n = sum(1 for _, c in withheld if c.startswith("CLAIM"))
        delivered_n = sum(1 for _, c in withheld if c.startswith("LIVRAISON"))
        zone_n = len(withheld) - dwell_n - claim_n - delivered_n
        # Les trois causes ne se rangent pas ensemble : dwell et zone
        # reviennent d'elles-memes, un grain tenu par une autre lane revient
        # quand CETTE lane le relache. Les fondre dans "zone sans remede"
        # afficherait "elle revient d'elle-meme" sur le seul cas ou c'est faux.
        parts = [f"{dwell_n} en attente de dwell",
                 f"{zone_n} en zone sans remede"]
        if claim_n:
            parts.append(f"{claim_n} tenue(s) par une autre lane")
        if delivered_n:
            parts.append(f"{delivered_n} deja LIVRE(s)")
        print(f"Retenues hors tirage : {len(withheld)} "
              f"({', '.join(parts)}). "
              "Dwell et zone reviennent d'elles-memes -- aucune n'est refusee "
              "sur le fond.")
        if claim_n:
            print("   Un grain tenu revient quand sa lane pose [RELEASED], ou "
                  "sur arbitrage [OVERRIDE] du coordinateur.")
        if delivered_n:
            print("   Un grain ecarte comme DEJA LIVRE ne revient pas par le")
            print("   tirage : il reste servable par l'urne `delivered` a une")
            print("   lane habilitee (#15069), ou par `--include-delivered`.")
        for it, cause in sorted(withheld, key=lambda kv: -kv[0]["number"])[:3]:
            print(f"   #{it['number']:<7} {cause.split(chr(58))[0]:<18} {it['title'][:46]}")
    # Volet GPU (#22747, revue #22939) : hors du `elif withheld` -- ces
    # grains-la sont SERVIS, pas ecartes, et les fondre dans le decompte
    # des retenues dirait l'inverse de ce qui s'est passe.
    print_gpu_target_unresolved(
        delivered_state.get("gpu_target_unresolved"))
    if backlog.get("triggers"):
        numbers = ", ".join(f"#{r['number']}" for r in backlog["red"])
        print(f"!! --ignore-red : {len(backlog['red'])} PR(s) bloquee(s) de cette lane restent "
              f"a reparer ({numbers}).")
        print("   La justification doit etre ECRITE sur chacune, pas seulement invoquee ici.")
    if args.ignore_wip and backlog.get("wip_triggered"):
        print(f"!! --ignore-wip : {backlog.get('wip_count')} PR(s) ouverte(s) "
              f"(plafond {backlog.get('wip_cap')}) restent au-dessus du plafond.")
        print(f"   Justification ({args.wip_reason!r}) a reporter sur l'issue")
        print("   retenue -- le passage outre ne se prend pas en silence.")
    penalized = ", ".join(args.prev_genre)
    print(f"Lane {args.lane} | graine {seed_src}"
          + (f" | reroll {args.reroll}" if args.reroll else "")
          + (f" | genres de session penalises : {penalized}" if penalized else ""))
    print()
    # #19907 acceptance 2 : une ligne par candidat ecarte pour livraison,
    # AVANT les picks servis -- le tableau ci-dessous reste la vue de
    # tirage, les lignes ECARTE sont la vue d'exclusion.
    print_delivered_resolved_lines(withheld)
    # #19309 : le gel a sa ligne a lui (veto du coordinateur, pas livraison).
    print_frozen_resolved_lines(withheld)
    # #16589 demande 1c (volet pondere, 2026-11-08) : le rapport de sondage
    # -- y compris l'annonce « fin d'urne NON SONDEE » -- se lit AVANT le
    # tableau de tirage, comme sur la voie tapis. Le lecteur doit savoir,
    # en choisissant un candidat servi, lesquels n'ont pas ete verifies ;
    # l'emettre apres le tableau enterait l'information sous les picks.
    print_delivered_signal_report(withheld, delivered_state,
                                  args.include_delivered)
    # #20265 : juxtapose au signal de livraison -- les deux lectures ratees
    # se lisent ensemble, la ou le defaut etait precisement que l'une se
    # taisait.
    print_claim_unread_report((delivered_state or {}).get("claim_unread"),
                              args.lane)
    # #24516 : meme doctrine pour le gel, sur le chemin `delivered` aussi --
    # la sonde de gel y est cablee (elle y produit `frozen_unread`), mais
    # l'echec de lecture n'etait dit par aucun rapport texte.
    print_frozen_unread_report((delivered_state or {}).get("frozen_unread"),
                               args.lane)
    header = (f"{'urne':<10} {'issue':<8} {'age':>5} {'inact':>6} {'vus':>4}  "
              f"{'genre':<16} {'p':>5}  titre")
    print(header)
    print("-" * len(header))
    for p in picks:
        mark = "*" if p["genre"] in CONTENU else " "
        visits_stale = (cache_status.get("visits") or {}).get("status") == "stale"
        vus = (f"~{p.get('visits', 0)}" if visits_stale
               else "n/m" if visits_err else str(p.get("visits", 0)))
        print(f"{p['klass']:<10} #{p['number']:<7} {p['age']:>4}j {p['idle']:>5}j {vus:>4}  "
              f"{p['genre']:<15}{mark} {p['weight']:>5}  {p['title'][:62]}")
        if p["number"] in claims:
            _code, _human = claims[p["number"]]
            print(f"{'':>10} {'':>8} {'':>5} {'':>6} {'':>4}  claim: {_code} ({_human})")
        if p["number"] in delivery:
            note = delivery[p["number"]]
            head, sep, tail = note.partition("-> ")
            print(f"{'':>10} {'':>8} {'':>5} {'':>6} {'':>4}  {head.strip()}")
            if tail:
                print(f"{'':>10} {'':>8} {'':>5} {'':>6} {'':>4}  -> {tail}")
        # Un verdict qui n'est cable a aucune action ne change rien : la zone
        # chaude s'affichait en tete du tirage et le pick d'a cote n'en disait
        # rien. C'est ici que la mesure devient une consigne.
        zb = (balance or {}).get(p.get("family") or "")
        if zb and zb["new_notebooks"] >= 3:
            etat = "EMBALLEMENT" if is_runaway(zb) else "zone chaude"
            pad = f"{'':>10} {'':>8} {'':>5} {'':>6} {'':>4}  "
            print(pad + "{} : {} notebooks neufs / 14 j, {} consolidation "
                        "ouverte(s) pour {} expansion.".format(
                            etat, zb["new_notebooks"], zb["consolidation"],
                            zb["expansion"]))
            if zb["consolidation"] <= zb["expansion"] or is_runaway(zb):
                quoi = ("le SOUS-grain a creer ici est une CONSOLIDATION"
                        if p["klass"] == "umbrella"
                        else "la contrepartie due dans cette zone est une "
                             "CONSOLIDATION")
                print(pad + "-> " + quoi + " (renumeroter un numero eleve en "
                      "lettre d'un numero existant, ou fondre plusieurs "
                      "lettres en un petit nombre), pas une instance de plus.")
        # #16625 : le statut de veine deja ouverte se lit sur la ligne du
        # pick, pas seulement dans les metriques -- le vecteur mesure de la
        # monoculture est le choix hors-tirage (provisions, sweeps), donc le
        # signal doit toucher le lecteur au moment ou il choisit.
        if p.get("parking"):
            pad = f"{'':>10} {'':>8} {'':>5} {'':>6} {'':>4}  "
            print(pad + f"PARKING : {p.get('visits_long', 0)} PRs mergees la "
                        f"citant sur {LONG_VISITS_WINDOW_DAYS} j -- veine deja")
            print(pad + "ouverte, pas un grain delaisse. Une tranche de plus ne solde")
            print(pad + "rien : prendre un sous-grain ailleurs, sauf steer explicite.")
    print_empty_draw_notice(withheld, picks, args.include_delivered)
    print()
    print_unattributed_blocked(backlog)
    if visits_err:
        if (cache_status.get("visits") or {}).get("status") == "stale":
            print(f"!! affluence FRAICHE NON MESUREE ({visits_err}) : la colonne")
            print("   `vus` prefixe les comptes stale par `~`; un amortissement ancien")
            print("   est applique et ne doit pas etre lu comme une mesure fraiche.")
        else:
            print(f"!! affluence NON MESUREE ({visits_err}) : la colonne `vus` affiche")
            print("   `n/m` et le tirage n'a PAS amorti les sujets deja frequentes.")
            print("   Un zero d'absence de mesure n'est pas un zero d'affluence.")
        print()
    if long_visits_err:
        print(f"!! affluence LONGUE NON MESUREE ({long_visits_err}) : la memoire")
        print(f"   30 j n'est pas appliquee -- un parking peut garder un poids")
        print("   plein malgre des semaines de visites. Ne pas lire l'absence de")
        print("   signal PARKING comme une absence de parking.")
        print()
    print("* = genre CONTENU (seul un genre CONTENU en DEEP/MED tient le plancher G-VAR-1).")
    print(f"vus = PRs mergees citant cette issue sur {VISITS_WINDOW_DAYS} j, TOUTES LANES.")
    print(f"vus30 = idem sur {LONG_VISITS_WINDOW_DAYS} j, la MEMOIRE longue (#16625) : un")
    print("       sujet a 0 vu du jour mais 30 PRs/30 j garde son amortissement -- une")
    print("       reprise apres 12 h d'arret de flotte ne lui rend pas son poids plein.")
    print("      Le cap de veine ne voit qu'une lane a la fois : plusieurs lanes")
    print("      restant chacune sous son cap concentrent quand meme la flotte")
    print("      sur un meme sujet. C'est ce que cette colonne amortit.")
    print("inact = jours depuis la derniere activite. Une inactivite haute est le")
    print("        signe d'un sujet delaisse devant ceux du moment : c'est ce que")
    print("        le tirage remonte, et ce que la lane est attendue de conduire.")
    print("umbrella  -> pioche ou cree un SOUS-grain dedans, ne claim pas l'EPIC entier.")
    if delivered_urn_allowed(args.lane):
        print("delivered -> verifie firsthand que la PR livrante satisfait l'acceptance :")
        print("             si oui `gh issue close`, sinon retire le label en disant pourquoi.")
    else:
        print("delivered -> reservee au coordinateur/adjoint (#15069) : une lane worker")
        print("             qui rencontre une candidate-delivered poste [INFO] avec sa")
        print("             preuve et rend la main, sans fermer.")
    print("Avant d'EDITER : python scripts/check_lane_claim.py --lane <machine:workspace> <N>")

    # Persister tous les genres deja vus dans la session, plus celui de la
    # prochaine candidate. Un ecrasement par le seul premier pick recreerait
    # l'echappement guard -> docs -> guard que #14704 ferme.
    if (args.write_state == "candidate"
            and args.csv_state and args.lane and picks):
        chosen = picks[0]
        session_genres = normalize_prev_genres(args.prev_genre)
        session_genres.add(chosen["genre"])
        encoded = "|".join(sorted(session_genres))
        ts_now = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
        write_prev_genre_csv(args.csv_state, args.lane, encoded, ts_now)
        print(f"(CSV d'etat : {args.csv_state} ecrit -- lane={args.lane} "
              f"genres={encoded} @ {ts_now})", file=sys.stderr)
    # #22630 : `fetch_pool` et l'enumeration des PRs ouvertes tournent APRES le
    # flush de `red_backlog` ; sans ce second flush, leurs caches de la passe
    # (pool < 90 s, enumeration < 120 s) seraient perdus a chaque fois et le
    # TTL court ne servirait jamais a rien.
    _flush_repair_snapshot()
    return 0


_main_without_command_deadline = main


def main(argv: list[str] | None = None) -> int:
    """Borne toute la commande avec `--red-budget` (#28114)."""
    budget_parser = argparse.ArgumentParser(add_help=False)
    budget_parser.add_argument("--red-budget", type=float,
                               default=RED_BUDGET_DEFAULT)
    budget_args, _ = budget_parser.parse_known_args(argv)

    previous_command_deadline = _COMMAND_DEADLINE[0]
    previous_belt_deadline = _BELT_DEADLINE[0]
    if budget_args.red_budget > 0:
        candidate = time.monotonic() + budget_args.red_budget
        if (previous_command_deadline is None
                or candidate < previous_command_deadline):
            _COMMAND_DEADLINE[0] = candidate
        if previous_belt_deadline is None or candidate < previous_belt_deadline:
            _BELT_DEADLINE[0] = candidate
    try:
        return _main_without_command_deadline(argv)
    finally:
        _COMMAND_DEADLINE[0] = previous_command_deadline
        _BELT_DEADLINE[0] = previous_belt_deadline


if __name__ == "__main__":
    raise SystemExit(main())
