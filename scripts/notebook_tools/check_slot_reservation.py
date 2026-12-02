#!/usr/bin/env python3
"""Preflight de reservation de slot (#15489, defaut 4).

Origine -- W0 de #5081/#11840, point 4 de #15489 :

    "Un slot peut etre libre sur `main` mais deja reserve par une PR ouverte ou
     une table de mapping publiee."

Le livrable nomme par l'issue -- "registre ou preflight de reservation des slots
contre arbre + cibles de la PR + PR ouvertes" -- est exactement ce fichier.

DEUX TROUS MESURES, ET POURQUOI AUCUN ORGANE NE LES COUVRAIT
------------------------------------------------------------
1. **Deux cibles identiques dans une MEME revision.** Mesure d'execution sur
   l'organe frere `check_duplicate_notebook_index.py` : sa fonction
   `collisions(added, base_files)` compare les ajouts a la BASE, jamais les
   ajouts ENTRE EUX. Deux notebooks neufs au meme index, dans le meme
   repertoire, slot libre sur `main` :

       collisions(["X/04-2-Alpha.ipynb", "X/04-2-Beta.ipynb"],
                  ["X/04-1-Previous.ipynb"])   ->   0 hit

   Le critere d'acceptation de l'issue ("deux cibles proposees identiques dans
   une meme PR sont detectees avant edition") n'etait donc pas couvert.

2. **Le meme slot vise par deux PRs sous des noms DIFFERENTS.**
   `check_pr_path_collisions.py` compare les *chemins* partages entre PRs
   ouvertes. Deux PRs qui visent le meme slot avec des noms differents
   (`04-2-Alpha` et `04-2-Beta`) ne partagent aucun chemin : une collision de
   chemins n'est pas une collision de slot, et cet organe-la reste muet sur ce
   cas par construction -- ce n'est pas un defaut de sa part, c'est une autre
   question.

CE QUE L'ORGANE FAIT, ET CE QU'IL NE FAIT PAS
---------------------------------------------
Il repond a UNE question : « ce slot est-il deja tenu par quelqu'un d'autre ? »,
contre quatre sources, chacune imprimee avec son etat -- une source indisponible
est dite indisponible, jamais silencieuse :

    base        l'arbre de la base (defaut `origin/main`)
    revision    les cibles de la revision examinee, lue en `--no-renames` comme
                le garde d'index : un rename vers un slot est une prise de
                position sur ce slot et doit etre vu comme telle
    open_prs    les PRs ouvertes (`gh`) -- optionnel, et jamais exige en CI
    declared    une table de reservation publiee (`slot_reservations.json`)

Il n'invente **aucun lock** et ne reserve rien : il rend la collision lisible
avant l'edition. Le seul verrou d'arbitrage cross-lane reste
`check_lane_claim.py` -- decision deja actee par #13359 ("Invent NO new claim
lock"), et cet organe ne la rouvre pas.

UNE DIVERGENCE DELIBEREE AVEC L'ORGANE FRERE : LA LIBERATION
------------------------------------------------------------
Le garde d'index ne lit que les AJOUTS. Un renommage `04-2-Ancien ->
04-2-Nouveau` -- le meme slot, retitre -- y ressort donc en collision, mesure
faite :

    collisions(["x/04-2-New-Title.ipynb"], ["x/04-2-Old-Title.ipynb"])  ->  1 hit

Or l'arbre resultant ne porte qu'UN notebook sur le slot 4.2 : le conflit est
avec un fichier que la revision supprime elle-meme. Cet organe-ci lit donc aussi
les suppressions et ne compte pas comme occupant un fichier que la revision
examinee libere. Ce n'est pas une correction du garde d'index -- la question
n'est pas la meme. Lui demande « cet ajout percute-t-il une position ? » ; celui
ici demande « le slot est-il tenu par QUELQU'UN D'AUTRE ? ». Le premier
comportement n'est pas modifie par cette tranche (signal seulement, sujet
separe).

SOURCES : CE QU'UNE PR OUVERTE DIT DE SES SLOTS
-----------------------------------------------
`gh pr list --json files` ne rend que `path`, `additions`, `deletions` -- pas de
`status` ni de `changeType` (mesure faite). Un premier jet en a conclu que
`additions == 0` valait « suppression pure, donc slot LIBERE ». C'est faux, et
la mesure du 2026-09-12 le dit : 54 PRs ouvertes, 101 entrees `.ipynb`, les deux
API croisees (0 desaccord de compteur, 0 entree presente d'un seul cote) --

    status=modified 70 | renamed 27 | added 4 | removed 0

`additions == 0` recouvre donc des etats qui ne sont PAS des suppressions :

  - une **modification qui ne retire que des lignes** (#15729,
    `status=modified`, `(0, 12)`) ;
  - un **rename byte-identique** (`(0, 0)`, #15734) ;
  - un fichier **ajoute vide**.

IMPACT MESURE : **latent, nul sur le pool du 2026-09-12**. La seule entree
vivante a `additions == 0` est #15729, et son nom ne porte AUCUN index
(`index_key("GameTheory-06e-...")` rend `None`) : `slot_of` l'ecartait donc deja
et l'ancien filtre comme le nouveau rendent le meme verdict sur elle. Le defaut
n'a pas brule. Il n'en est pas moins reel : la forme fautive est exactement
celle qu'une tranche de renumeration produit des son PREMIER commit -- un
`git mv` pur d'un `NN-N-Nom.ipynb`, `(0, 0)` -- et c'est la fenetre pendant
laquelle deux lanes peuvent viser le meme slot. Ce correctif ferme la classe ;
il ne repare pas un incendie, et ne doit pas etre presente comme tel.

La justification ecrite de ce filtre -- « sans lui, chaque PR qui renomme
reserverait le slot qu'elle vient de quitter » -- est sans objet : mesure, **0
des 27 renames** publient leur chemin QUITTE dans `files[]` ; un rename n'y
figure que sous son chemin d'arrivee. Le chemin quitte n'est pas dans la liste,
il ne peut donc rien reserver.

Le seul discriminant honnete est `status`, que seul
`gh api repos/.../pulls/<n>/files` expose. Il n'est paye QUE pour les PRs dont
une entree `.ipynb` porte `additions == 0` -- l'ensemble ambigu, soit 1 PR sur
54 le 2026-09-12 -- et jamais en `--offline`. Une PR dont la resolution echoue
voit ses slots RESERVES : sous-reserver en silence etant le seul mode de panne
que cet organe ne rattrape pas, l'echec va dans l'autre sens et se dit.

MESURES SUR L'ARBRE ET LE POOL VIVANTS (2026-09-11)
---------------------------------------------------
Ce que la source `open_prs` trouve, et ce qu'elle ne trouve pas -- ecrit ici
pour que personne ne presente ce trou comme une hemorragie :

- 59 PRs ouvertes lues, **22 slots reserves** par au moins une PR, dont **16 par
  plusieurs**. Les 16 le sont TOUS par des chemins identiques (les paires
  companion #15610 / #15085) -- c'est-a-dire par le cas que
  `check_pr_path_collisions.py` voit deja. **Aucune instance vivante** du cas
  « meme slot, noms differents » : la source est un signal PREVENTIF, pas un
  incendie. La justification mesuree de cette tranche est le trou n.1
  (deux cibles du meme slot dans une revision), pas celui-ci.
- Neutrallite verifiee contre les trois PRs ouvertes qui renumerotent le plus :
  `fix/11840-...` (10 cibles), `renum/15612-...` (17), `fix/14944-...` (8) ->
  **exit 0, zero conflit** sur les trois. La lecture des suppressions est ce qui
  produit ce resultat : sans elle, chacune de ces 35 cibles aurait rougi sur le
  slot qu'elle venait de liberer.

Ce que le smoke test a corrige
------------------------------
Une cible qui porte le nom EXACT d'un fichier deja ecrit par une PR ouverte
etait exemptee comme « rendu alternatif du meme item » (`same_item` compare le
nom delangue, et un chemin identique est evidemment egal a lui-meme). Mesure :
`--target MyIA.AI.Notebooks/GenAI/Texte/01_OpenAI_Intro.ipynb` rendait
`taken_on_base` en passant sous silence #15610 et #15085, qui ecrivent
precisement ce fichier. L'exemption de sibling ne vaut desormais que si le NOM
DIFFERE : un chemin identique est la reservation la plus forte qui soit, jamais
un soi-meme. Le pendant est teste symetriquement (une cible que MA propre
revision porte reste a moi).

TROIS DIAGNOSTICS D'ACCRETION (advisory, #19144)
------------------------------------------------
Le meme organe porte depuis #19144 trois lectures de la regle
`notebook-accretion-numbering.md`, toutes **informatives** : elles ne changent
JAMAIS le code retour (main() ne rend 1 que sur les conflits de slot
pre-existants) et n'empechent aucun merge. Elles rendent lisible, avant
l'arbitrage humain, ce qu'une PR fait a la numerotation d'une branche :

    DEPTH          une lettre d'accretion au-dela du plafond `f` (regle §4 :
                   au-dela, fusionner en notebooks plus lourds, pas etendre)
    NO_BASE        une lettre posee sur un numero qui n'a AUCUN notebook de
                   base (sans lettre) -- la base occupe le slot `a` (regle §2) ;
                   les trois defauts anciens (`GameTheory-03`, `Lean-16`,
                   `Tweety-7`) ne sont signales QUE si cette PR y pose une
                   lettre, jamais au titre de l'etat herite
    PENDING_TABLE  la revision ajoute un notebook (ou edite le README) d'un
                   repertoire dont la table de renommage est publiee et NON
                   appliquee -- source : les entrees `reserved` de la table
                   declaree portant le marqueur `pending_table` (regle §5.5)

**§7 -- les twins ne sont jamais une accretion.** Un `-CSharp` ajoute au slot de
son jumeau Python n'introduit ni lettre ni numero : `same_item` l'ecarte de tout
diagnostic. Un test le prouve en falsifiabilite (cf `test_check_slot_reservation.py`).

**Source indisponible.** La base illisible fait deja remonter `RuntimeError` ->
sortie 2 (cf `main`) : l'accretion est calculee dans le meme bloc `try`, donc elle
ne peut pas « ne rien trouver » la ou elle n'a rien pu lire. Les trois constats se
lisent sur des sources git ; aucun ne depend d'une entree fournie par l'auteur.

UNE SEULE CLE DE SLOT (#21959)
------------------------------
Le module a longtemps porte DEUX cles : `slot_of()` (le verdict par PR) et
`_scan_slot()` (le balayage de `main`). Elles ne voyaient pas le meme depot :
`slot_of()` passe par `index_key()`, qui ne produit d'index que pour un stem
COMMENCANT PAR UN CHIFFRE -- tous les carnets a prefixe de serie
alphabetique (`Z3-19`, `GameTheory-04c`, `ICT-48`, `SL-12b`) sortaient donc
`no_slot`, et deux PRs qui revendiquaient le meme numero de carnet ne se
voyaient qu'au conflit de merge (#20664 contre #20922, sur `Z3-19`).

La cle du module est desormais `_scan_slot()`, pour TOUT le chemin de verdict
(`group_by_slot`, `pr_claims`, `verdict_for`) comme pour le balayage :
`_scan_slot` ne rend plus `None` sur une serie alphabetique, et decompose les
prefixes chiffre-lettres (`3D-01` != `3D-02`) que `index_key` confond sous
`3d`. Pour les prefixes purement chiffres, la cle reste `index_key()` -- la
normalisation du zero-pad (`04-2` = `4.2`) que la table publiee (`declared`)
utilise comme convention.

`slot_of()` reste inchange : c'est l'API historique du module, et les autres
organes qui l'importent doivent continuer a lire la meme cle. Aucun chemin de
verdict de ce module ne l'emploie plus -- la cle unique, c'est `_scan_slot`.

DEUX FAUX REFUS MESURES (dispatch ai-01, 2026-11-16)
----------------------------------------------------
1. **L'artefact de squash** (a). `added_notebooks` lit le diff depuis le
   MERGE-BASE (`base...head`). Une branche empilee dont la mere a ete
   SQUASH-mergee voit donc remonter comme « ajout » un fichier dont le contenu
   exact vit deja sur la base : la PR ne prend aucun numero, et le refuser
   bloquait une pile entiere (mesure : #25027, `Chaines-04` byte-identique a
   origin/main apres le squash de #25025). Un « ajout » dont le blob a la tete
   EGALe celui de la base est maintenant ecarte des cibles en mode revision,
   et dit. Le temoin negatif reste couvert : meme chemin au contenu DIFFERENT
   sur la base = une reecriture, verdict `taken_on_base` conserve. Le mode
   `--target` (preflight AVANT edition) n'est pas touche : y viser le nom exact
   d'un fichier de la base reste une prise, byte-identique ou non -- c'est le
   sens du preflight.

2. **La regle d'anciennete des PR ouvertes** (b). Deux PRs ouvertes qui
   revendiquent le meme numero se bloquaient MUTUELLEMENT : chaque examen
   voyait l'autre comme occupant, aucune ne pouvait merger (mesure : #26585 du
   14/11 contre #26710 du 15/11 sur `02-Advanced/02-11`). Une PR ouverte ne
   reserve desormais son numero que contre une PR STRICTEMENT plus jeune
   qu'elle -- l'ainnee garde la main, la plus jeune cede (c'est elle qui
   renumerote). La cle d'anciennete est le NUMERO de PR : GitHub l'alloue
   sequentiellement a la creation, l'ordre des numeros est donc l'ordre
   d'ouverture, sans appel supplementaire et lisible hors ligne. La reference
   est `--exclude-pr` (la PR examinee) : sans elle, tout claimant reserve,
   comme avant.

TROISIEME FAUX REFUS MESURE (#27576, 2026-11-20)
-------------------------------------------------
3. **La collision preexistante du slot** (c). Une PR qui ajoute le jumeau C#
   d'un carnet deja sur `main` se voyait imputer les AUTRES occupants du slot
   sur la base : App-02 porte `App-02-GraphColoring-CSharp` ET
   `App-02-GraphColoring-Python` en plus du jumeau Python, SL-12b porte
   `SL-12b-PavlovDLS-Reproduction` -- des doubles occupations LIVREES sur
   `main`, AVANT la PR (mesure : #26603 et #26617 approuvees, ecartees en
   `slot-collision-on-merge:taken_on_base`). Quand le jumeau de la cible
   siege deja dans ce slot sur la base (relation `_twin_in_base`, §7), les
   autres occupants de la base forment une collision PREEXISTANTE : etat
   distinct `preexisting_on_base`, NON bloquant, imprime avec ses chemins.
   La PR ajoute un rendu d'un item deja assis, sans introduire ni slot ni
   lettre -- la collision ne lui est pas imputee. Les conflits des autres
   sources (revision, PR ouverte, table declaree) restent bloquants, et un
   item NEUF pose sur un slot occupe reste `taken_on_base`. Resoudre la
   collision heritee (renumeroter `App-02-GraphColoring-*` et
   `SL-12b-PavlovDLS-Reproduction`) est un grain de contenu separe, qui
   demande un argument pedagogique ecrit.

QUATRIEME FAUX REFUS MESURE (#29937, 2026-12-02)
-----------------------------------------------
4. **La serie numerotee sur deux niveaux** (d). Depuis #28393, trente carnets
   Audio portent un prefixe de serie suivi d'un INDICE (`Audio-02-1-...`,
   `Audio-04-13-...`). La cle les rangeait tous sous `<series>-<number>` : les
   onze `Audio-02-N-...-Python` de `02-Advanced` tenaient UN slot, `Audio-02`.
   Chaque paire d'indices distincts etait donc un « doublon » -- #29328, huit
   renommages de titre sans un numero deplace, retenue en
   `duplicate_within_revision` par `merge_ready`, et #28434 de meme sur vingt
   cibles ; `--scan-main` declarait en plus cinq collisions Audio sur `main`
   sans indice dedouble. La lecture attendue est celle du canon
   (`naming_canon`) : le numero de serie est la CATEGORIE, l'indice qui le
   suit est la position du carnet. La cle devient `<categorie>.<indice>`
   (`2.1`), lue par `index_key` : la position du meme carnet ecrit sans
   prefixe (`02-1-...` -> `2.1`), donc poser le prefixe ne deplace pas un
   carnet. Une serie a un seul niveau (`Z3-19`, `SL-12b`) garde sa lecture.
   Limites : un titre qui commence par un nombre dans une serie a un seul
   niveau serait lu comme un second niveau (aucun cas hors d'Audio sur
   `main` a cette date) ; la lettre d'accretion du second niveau
   (`Audio-02-16a`) entre dans la cle, pas dans le constat d'accretion.

Sortie : 0 = tous les slots examines sont libres (ou exempts) ; 1 = au moins un
conflit ; 2 = erreur d'invocation, ou controle de self-test non satisfait (le
detecteur est casse -- distinct d'une collision reelle, qui sort 1).
Le denombrement des cibles et de chaque source est TOUJOURS imprime : « rien
trouve » et « rien regarde » ne doivent jamais partager la meme sortie.

Usage
-----
    # Revision : ce que la branche courante prend comme slots
    python scripts/notebook_tools/check_slot_reservation.py --base origin/main

    # Preflight AVANT edition : ce slot est-il libre ?
    python scripts/notebook_tools/check_slot_reservation.py --target \
        MyIA.AI.Notebooks/GenAI/Audio/04-2-Transcription.ipynb

    # Sans reseau (CI, voie rapide) : sources arbre + revision + declarees
    python scripts/notebook_tools/check_slot_reservation.py --offline

    # Advisory SEUL (check-run dedie, ne redit pas le verdict de slot)
    python scripts/notebook_tools/check_slot_reservation.py --offline --accretion-only

    python scripts/notebook_tools/check_slot_reservation.py --self-test
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

# Grammaire de nom partagee (#5081) : `index_key` normalise le zero-pad et les
# separateurs de niveau (04-2 et 4.2 sont le meme slot), `strip_lang` apparie
# les rendus alternatifs d'un meme item (-Csharp, _en, -Lean) et `parse_name`
# expose le numero ET la lettre d'accretion d'un nom a prefixe de serie
# (`Search-03g` -> number `03`, accr `g`) sans qu'un second motif soit ecrit
# ici. Redefinir un motif rouvrirait le defaut 2 de #15489 : deux lectures du
# meme nom.
_here = str(Path(__file__).resolve().parent)
if _here not in sys.path:
    sys.path.insert(0, _here)
from naming_canon import (  # noqa: E402
    LANG_SUFFIXES,
    _IPYNB_RE,
    index_key,
    parse_name,
    strip_lang,
)

# Reprise bornee sur la pression de fork (#16213) : sous `pytest-xdist -n 4`, le
# spawn de `git` est refuse par intermittence (`EAGAIN`). Meme raison de
# mutualiser que la grammaire de nom ci-dessus -- cinq gardes reecrivaient la
# meme boucle de reprise, mot pour mot.
from fork_retry import run_with_fork_retry  # noqa: E402

DEFAULT_RESERVATIONS = Path(__file__).resolve().parent / "slot_reservations.json"

SOURCE_BASE = "base"
SOURCE_REVISION = "revision"
SOURCE_OPEN_PRS = "open_prs"
SOURCE_OPEN_PRS_REMOVED = "open_prs_removed"
SOURCE_DECLARED = "declared"
SOURCE_ACCRETION = "accretion"

# Precedence du verdict quand plusieurs sources se disputent le meme slot. Du
# plus local au plus lointain : ce que la revision fait a elle-meme d'abord
# (l'agent peut le corriger immediatement), puis ce qui est en vol cette minute,
# puis l'etat statique de la base, puis une declaration publiee -- la plus
# lente a corriger, et celle qui doit le plus rarement gagner.
VERDICT_PRECEDENCE = (
    "duplicate_within_revision",
    "reserved_by_open_pr",
    "taken_on_base",
    "declared_reserved",
)

# #27576 -- collision PREEXISTANTE de la base : NON bloquante. Quand le
# jumeau de la cible siege deja dans le slot sur la base, les autres
# occupants de la base y etaient AVANT la PR ; les imputer a la PR refusait
# des jumeaux legitimes (mesure : #26603 sur App-02, #26617 sur SL-12b,
# approuvees toutes deux). Hors de VERDICT_PRECEDENCE : cet etat ne participe
# jamais au choix de l'etat bloquant -- il est rappele APRES lui dans la
# liste des conflits, jamais confondu avec lui.
STATE_PREEXISTING_ON_BASE = "preexisting_on_base"


def _git(args):
    """Appel git resilient a la pression de fork -- fail-closed a l'epuisement.

    `run_with_fork_retry` remonte la derniere `OSError` une fois ses tentatives
    epuisees, et ce garde la laisse remonter DELIBEREMENT. Un instrument qui n'a
    pas pu mesurer ne doit pas rendre de verdict : ici, une reservation de slot
    silencieusement absente laisserait passer la collision que le garde existe
    pour attraper.
    """
    env = dict(os.environ, MSYS_NO_PATHCONV="1")
    r = run_with_fork_retry(["git"] + args, capture_output=True, text=True,
                            encoding="utf-8", errors="replace", env=env)
    if r.returncode != 0:
        raise RuntimeError("git %s -> %s" % (" ".join(args), (r.stderr or "").strip()[:200]))
    return r.stdout


def _ipynb(lines):
    return [l.strip() for l in lines if l.strip().lower().endswith(".ipynb")]


_KERNEL_SUFFIX_RE = re.compile(r"-(?:python|csharp|lean)$")


def _is_source_ipynb(p: str) -> bool:
    """Le chemin est-il un carnet SOURCE, et non une sortie papermill ?

    Une sortie papermill (`X-output.ipynb`, `X_output.ipynb`) n'est pas un ITEM
    de la serie : c'est le rendu execute d'un carnet source. La definition est
    UNIQUE -- elle sert au balayage `--scan-main` comme au mode revision
    (cibles, occupants de la revision, occupants de la base, PRs ouvertes).
    Sans elle, un `git mv` du carnet ET de sa sortie se lit comme deux prises
    du meme slot -- le faux positif mesure sur #28392 (#28410).

    Le suffixe de noyau peut suivre la marque (`...-output-Python.ipynb`,
    sweep de nomenclature) : la marque n'est alors plus terminale, on retire
    donc le suffixe avant de tester. Variante reprise de #27309 (PR ouverte de
    la lane `myia-po-2023`) : la definition devient ici la definition UNIQUE
    de l'item, et sans elle le mode revision reconnaitrait comme source une
    sortie que `--scan-main` ecarte deja.
    """
    low = p.lower()
    if not low.endswith(".ipynb"):
        return False
    stem = _KERNEL_SUFFIX_RE.sub("", low[: -len(".ipynb")])
    if stem.endswith("_output") or stem.endswith("-output"):
        return False
    return True


def added_notebooks(base, head):
    """Cibles de la revision : ajouts ET renames, vus comme des prises de slot."""
    return _ipynb(_git(["diff", "--no-renames", "--diff-filter=A", "--name-only",
                        "%s...%s" % (base, head)]).splitlines())


def _blob_ids(ref, paths):
    """{chemin: oid de blob} pour `paths` a `ref` -- absents s'ils n'y sont pas."""
    out: dict[str, str] = {}
    if not paths:
        return out
    for line in _git(["ls-tree", ref, "--"] + sorted(paths)).splitlines():
        meta, _, path = line.partition("\t")
        parts = meta.split()
        if len(parts) == 3 and parts[1] == "blob":
            out[path] = parts[2]
    return out


def squash_artifacts(base, head, added):
    """Ajouts dont le blob a la tete EGALe celui de la base (fix a).

    Un « ajout » byte-identique a la base n'est pas une prise de slot : c'est
    l'artefact d'une branche empilee dont la mere a ete squash-mergee -- le
    diff merge-base voit encore le fichier comme ajout, alors que son contenu
    exact vit deja sur la base (mesure : #25027, `Chaines-04` apres le squash
    de #25025). Le temoin negatif reste hors de cette fonction : un meme
    chemin au contenu DIFFERENT sur la base est une REECRITURE, verdict
    `taken_on_base` conserve par l'examen normal.
    """
    if not added:
        return set()
    ids_head = _blob_ids(head, added)
    ids_base = _blob_ids(base, added)
    return {p for p in added
            if ids_head.get(p) is not None and ids_head.get(p) == ids_base.get(p)}


def removed_notebooks(base, head):
    """Slots que la revision LIBERE -- invisibles dans le garde d'index (cf docstring)."""
    return _ipynb(_git(["diff", "--no-renames", "--diff-filter=D", "--name-only",
                        "%s...%s" % (base, head)]).splitlines())


def notebooks_at(ref):
    return _ipynb(_git(["ls-tree", "-r", "--name-only", ref]).splitlines())


def changed_readmes_at(base, head):
    """README de serie AJOUTES ou MODIFIES par la revision (diagnostic PENDING_TABLE).

    Une table de renommage publiee se materialise par des `git mv` ET par la mise
    a jour des liens du README de la serie : le README est donc la seconde moitie
    de l'evenement, et une PR qui ne touche que lui doit sortir le diagnostic
    autant qu'une PR qui ajoute un notebook (cf accretion_findings).
    """
    out = []
    for line in _git(["diff", "--name-only", "--diff-filter=AM",
                      "%s...%s" % (base, head)]).splitlines():
        p = line.strip()
        if split_dir(p)[1].lower() == "readme.md":
            out.append(p)
    return out


def split_dir(path):
    """(repertoire, basename) en separateur POSIX -- les chemins git ne connaissent que '/'."""
    if "/" in path:
        d, b = path.rsplit("/", 1)
        return d, b
    return "", path


def slot_of(path):
    """Slot d'un chemin : (repertoire, index normalise), ou None s'il ne porte pas d'index.

    Cle SUPERFICIELLE, conservee telle quelle : c'est l'API historique du
    module, et un carnet a prefixe de serie alphabetique (`Z3-19`) n'y porte
    aucun index. Le chemin de VERDICT de ce module n'y passe plus -- il lit
    `_scan_slot` (cf #21959 et la section « UNE SEULE CLE DE SLOT »).
    """
    d, b = split_dir(path)
    key = index_key(b)
    if key is None:
        return None
    return (d, key)


def same_item(a, b):
    """Deux rendus du meme item (suffixe de langue seul different) : pas concurrents.

    Regle du canon #5081, telle quelle : elle ne retire qu'UN suffixe de
    langue. Le chemin de verdict lui prefere `_same_item_scan`, qui en retire
    tous -- la forme composee (`-Python_en`) et le noyau en milieu de nom
    (`-CSharp-RDFStar`) sont des faux positifs du canon que le verdict ne peut
    pas se permettre depuis que les series alphabetiques ont un slot.
    """
    return strip_lang(split_dir(a)[1]).lower() == strip_lang(split_dir(b)[1]).lower()


@dataclass(frozen=True)
class Occupant:
    """Un chemin qui tient un slot, et d'ou il vient."""
    path: str
    source: str
    detail: str = ""


def group_by_slot(paths, source, detail=""):
    """{slot: [Occupant, ...]} -- les chemins sans position lisible sont ecartes.

    La cle est `_scan_slot` (cf #21959) : un carnet a prefixe de serie
    alphabetique (`Z3-19`) tient une position, il n'est plus ecarte.
    """
    out: dict[tuple[str, str], list[Occupant]] = {}
    for p in paths:
        slot = _scan_slot(p)
        if slot is None:
            continue
        out.setdefault(slot, []).append(Occupant(p, source, detail))
    return out


def pr_claims(prs, removed=None, examined_pr=None):
    """Slots tenus par les PRs ouvertes.

    `prs` = la charge rendue par ``gh pr list --json number,files``.
    `removed` = ``{numero de PR: {chemins}}``, les chemins REELLEMENT retires --
    la seule chose que `gh pr list --json files` ne sait pas dire (cf docstring).
    `examined_pr` = la PR examinee (en pratique `--exclude-pr`) : une PR ouverte
    ne reserve son numero que contre une PR STRICTEMENT plus jeune qu'elle.

    Anciennete (fix b) : la cle retenue est le NUMERO de PR. GitHub l'alloue
    sequentiellement a la creation, l'ordre des numeros est donc l'ordre
    d'ouverture -- sans appel supplementaire, et lisible hors ligne. Sans cette
    regle, deux PRs ouvertes qui revendiquent le meme numero se bloquaient
    MUTUELLEMENT et aucune des deux ne pouvait merger (mesure : #26585 du
    14/11 contre #26710 du 15/11 sur `02-Advanced/02-11`). Avec elle, l'ainnee
    garde la main et la plus jeune cede -- c'est elle qui renumerote.
    `examined_pr` absent (None) conserve l'ancien comportement : tout claimant
    reserve.

    Une entree n'est donc ecartee que si son chemin figure dans `removed` ou si
    son numero n'est pas STRICTEMENT plus jeune que `examined_pr` (l'egalite
    est l'examinee elle-meme, deja exclue par l'appelant -- la garder en
    reserve serait un auto-blocage).
    `additions == 0` n'est plus un motif d'exclusion : mesure, il recouvre aussi
    la modification qui ne retire que des lignes et le rename byte-identique.
    """
    claims: dict[tuple[str, str], list[Occupant]] = {}
    for pr in prs or []:
        num = pr.get("number")
        if (examined_pr is not None and isinstance(num, int)
                and isinstance(examined_pr, int) and num >= examined_pr):
            continue          # pas strictement plus jeune : ne reserve pas contre elle
        gone = (removed or {}).get(num) or set()
        for f in pr.get("files") or []:
            path = f.get("path") or ""
            if not _is_source_ipynb(path):
                continue          # une sortie papermill ne reserve pas de slot
            if path in gone:
                continue          # suppression PURE : ce slot est libere
            slot = _scan_slot(path)
            if slot is None:
                continue
            claims.setdefault(slot, []).append(Occupant(path, SOURCE_OPEN_PRS, "#%s" % num))
    return claims


def ambiguous_pr_numbers(prs):
    """PRs dont la charge `gh pr list` ne suffit pas a trancher.

    Critere : au moins une entree `.ipynb` a `additions == 0`. Ce sont les seules
    pour lesquelles `status` doit etre lu (`gh api .../files`), et elles sont
    rares -- 1 PR sur 54 au 2026-09-12, la ou `additions > 0` suffit seul.
    """
    out = []
    for pr in prs or []:
        for f in pr.get("files") or []:
            if not (f.get("path") or "").lower().endswith(".ipynb"):
                continue
            if not (f.get("additions") or 0) > 0:
                out.append(pr.get("number"))
                break
    return out


def load_removed_paths(numbers, repo, status):
    """Chemins reellement retires par ces PRs (`status == "removed"`).

    Seul `gh api .../pulls/<n>/files` expose `status`. Une PR dont la lecture
    echoue n'entre PAS dans la carte : ses slots restent donc reserves, ce qui
    est le bon sens d'echec pour un preflight (cf docstring), et l'echec est
    ecrit dans `status` plutot que tu.
    """
    removed: dict[int, set[str]] = {}
    if not numbers:
        status[SOURCE_OPEN_PRS_REMOVED] = {"status": "not_needed", "prs": 0,
                                           "removed": 0, "failed": []}
        return removed
    failed = []
    for num in numbers:
        # `{owner}`/`{repo}` sont resolus par `gh` depuis le depot courant quand
        # aucun `--repo` n'est impose : la meme tolerance que la source PRs.
        path = ("repos/%s/pulls/%d/files?per_page=100" % (repo, num) if repo
                else "repos/{owner}/{repo}/pulls/%d/files?per_page=100" % num)
        try:
            r = subprocess.run(["gh", "api", path, "--paginate", "--jq",
                                '.[] | [.filename, .status] | @tsv'],
                               capture_output=True, text=True, encoding="utf-8",
                               errors="replace")
        except FileNotFoundError:
            failed.append(num)
            continue
        if r.returncode != 0:
            failed.append(num)
            continue
        gone = set()
        for line in (r.stdout or "").splitlines():
            cols = line.split("\t")
            if len(cols) >= 2 and cols[1].strip() == "removed":
                gone.add(cols[0])
        removed[num] = gone
    status[SOURCE_OPEN_PRS_REMOVED] = {
        "status": "ok" if not failed else "partial",
        "prs": len(numbers), "removed": sum(len(v) for v in removed.values()),
        "failed": failed,
    }
    return removed


def declared_claims(doc):
    """Slots declares reserves par une table publiee (`slot_reservations.json`).

    L'index declare est compare SANS EGARD A LA CASSE, des deux cotes : la
    convention de la table est l'index normalise de `naming_canon.index_key`
    (zero-pad resorbe) pour un index numerique, et le nom de serie
    (`GameTheory-04c`) pour une entree qui nomme une serie -- or la position
    d'un carnet de serie conserve la casse de son nom de fichier (`SL-12b`).
    Comparer une entree de table a un slot par egalite STRICTE rendait la
    reservation invisible des que les deux graphies differeient : une table de
    slots declares qui ne declare rien en silence. La forme ECRITE est
    conservee dans le chemin de l'occupant affiche.
    """
    claims: dict[tuple[str, str], list[Occupant]] = {}
    for entry in (doc or {}).get("reserved") or []:
        d = (entry.get("dir") or "").strip("/")
        key = str(entry.get("index") or "").strip()
        if not key:
            continue
        holder = (entry.get("holder") or "").strip() or "sans detenteur nomme"
        note = (entry.get("note") or "").strip()
        detail = "%s%s" % (holder, (" -- %s" % note) if note else "")
        claims.setdefault((d.casefold(), key.casefold()), []).append(
            Occupant("%s/%s" % (d, entry.get("index")), SOURCE_DECLARED, detail))
    return claims


def merge(*maps):
    out: dict[tuple[str, str], list[Occupant]] = {}
    for m in maps:
        for slot, occs in m.items():
            out.setdefault(slot, []).extend(occs)
    return out


def verdict_for(target, occupants, releases):
    """Verdict d'une cible contre l'ensemble des occupants de son slot.

    La cle est `_scan_slot` comme partout ailleurs dans le module (#21959) :
    une cible a prefixe de serie alphabetique a desormais une position, et
    peut donc etre en conflit avec un occupant qui la revendique.

    #27576 -- collision PREEXISTANTE de la base. Quand le jumeau de la cible
    siege deja dans ce slot sur la base (relation `_twin_in_base`, §7), les
    autres occupants de la base y etaient AVANT la PR : leur collision se
    rapporte sous l'etat `preexisting_on_base`, NON bloquant, et n'est pas
    imputee a la PR -- celle-ci ajoute un rendu d'un item deja assis, sans
    introduire ni slot ni lettre. Les conflits des autres sources (revision,
    PR ouverte, table declaree) restent bloquants, et un item NEUF pose sur
    un slot occupe reste `taken_on_base`.
    """
    slot = _scan_slot(target)
    if slot is None:
        return {"target": target, "slot": None, "state": "no_slot",
                "verdict": "ok", "conflicts": []}

    t_base = split_dir(target)[1].lower()
    # Deux lectures : la forme EXACTE d'abord (c'est elle qui porte les
    # occupants de la base et de la revision, dont la cle est la position
    # analysee), puis la forme repliee -- la table declaree est indexee sans
    # egard a la casse, une entree qui ecrit `sl-12b` doit reserver le slot
    # `SL-12b` d'un carnet de serie, et l'inverse aussi.
    occ_list = list(occupants.get(slot, []))
    folded = (slot[0].casefold(), slot[1].casefold())
    if folded != slot:
        occ_list.extend(occupants.get(folded, []))

    def _self_or_released(occ):
        # La cible se reconnait elle-meme UNIQUEMENT parmi les cibles de la
        # revision : en mode revision les deux ensembles sont le meme, et se
        # compter comme occupant de soi-meme ferait rougir chaque ligne. Un
        # occupant de la BASE ou d'une PR OUVERTE qui porte exactement le meme
        # chemin est au contraire la reservation la plus forte qui soit -- il ne
        # doit jamais etre ecarte comme un « soi-meme ».
        if occ.source == SOURCE_REVISION and occ.path == target:
            return True
        return occ.path in releases   # libere par la revision examinee

    def _sibling(occ):
        # Rendu alternatif du meme item (`-Csharp`, `_en`) : legitime, mais
        # SEULEMENT si le nom de fichier differe. Un chemin identique n'est pas
        # un sibling, c'est le meme fichier -- etre passe sous silence ici etait
        # le defaut revele par la mesure sur le pool vivant (target
        # `01_OpenAI_Intro.ipynb` : la PR qui l'ecrit etait exemptee).
        # La regle d'appariement est `_same_item_scan` (tous les suffixes de
        # langue retires + noyau en milieu de nom), pas `same_item` : depuis
        # que les series alphabetiques ont une position (#21959), un jumeau
        # compose (`-Python_en`) deviendrait sinon un faux conflit.
        return (_same_item_scan(occ.path, target)
                and split_dir(occ.path)[1].lower() != t_base)

    # Le jumeau de la cible siege-t-il deja dans CE slot, sur la base ?
    # C'est la condition du #27576 : les autres occupants de la base forment
    # alors une collision heritee d'un etat deja livre, pas une prise de la
    # PR (mesure : #26603 sur App-02, #26617 sur SL-12b). Passage PREALABLE a
    # la boucle de classification : le jumeau peut arriver apres les autres
    # occupants dans la liste, et l'etat de ceux-ci en depend.
    twin_on_base = any(occ.source == SOURCE_BASE
                       and not _self_or_released(occ) and _sibling(occ)
                       for occ in occ_list)

    conflicts = []
    exempt = False
    for occ in occ_list:
        if _self_or_released(occ):
            continue
        if _sibling(occ):
            exempt = True
            continue
        state = {
            SOURCE_REVISION: "duplicate_within_revision",
            SOURCE_OPEN_PRS: "reserved_by_open_pr",
            SOURCE_BASE: "taken_on_base",
            SOURCE_DECLARED: "declared_reserved",
        }[occ.source]
        if state == "taken_on_base" and twin_on_base:
            state = STATE_PREEXISTING_ON_BASE
        conflicts.append({"state": state, "source": occ.source,
                          "path": occ.path, "detail": occ.detail})

    blocking = [c for c in conflicts if c["state"] != STATE_PREEXISTING_ON_BASE]
    slot_str = "%s%s" % (slot[0] + "/" if slot[0] else "", slot[1])
    if not blocking:
        # Un slot tenu par un sibling n'est pas « libre » : la distinction est
        # imprimee, jamais confondue -- c'est la meme discipline que les etats
        # distincts du garde de suffixes. La collision preexistante suit la
        # meme discipline : rapportee avec ses chemins, jamais imputee a la PR
        # qui n'a fait que rejoindre son jumeau.
        if not conflicts:
            return {"target": target, "slot": slot_str,
                    "state": "exempt_sibling" if exempt else "free",
                    "verdict": "ok", "conflicts": []}
        return {"target": target, "slot": slot_str,
                "state": STATE_PREEXISTING_ON_BASE, "verdict": "ok",
                "conflicts": conflicts}

    blocking.sort(key=lambda c: VERDICT_PRECEDENCE.index(c["state"]))
    # Les preexistants restent rappeles APRES les bloquants : le premier de
    # la liste designe la cause du refus (cf merge_ready, motif
    # `slot-collision-on-merge:<etat>`), les suivants informent.
    return {"target": target, "slot": slot_str,
            "state": blocking[0]["state"], "verdict": "conflict",
            "conflicts": blocking + [c for c in conflicts
                                     if c["state"] == STATE_PREEXISTING_ON_BASE]}


def examine(targets, occupants, releases):
    return [verdict_for(t, occupants, releases) for t in targets]


# --------------------------------------------------------------- accretion
#
# Les trois diagnostics d'accretion (#19144). Ils lisent la regle
# `notebook-accretion-numbering.md` sur les notebooks AJOUTES par la revision et
# rendent des **constats**, jamais un verdict : `main` ne lit pas cette liste pour
# son code retour (cf docstring -- un constat mal fonde coute une phrase a
# refuter, un constat tu coute la regle entiere).

ACCRETION_DEPTH = "DEPTH"
ACCRETION_NO_BASE = "NO_BASE"
ACCRETION_PENDING_TABLE = "PENDING_TABLE"

# Plafond de branche de la regle §4. C'est une LETTRE, pas un compte : `03f` est
# la derniere accretion licite de la branche `03`, et la mesure fondatrice est
# exactement `03g` puis `03h` ajoutes a une branche portant deja `03b`..`03f`.
ACCRETION_MAX_LETTER = "f"

# Marqueur d'une entree `declared` annoncant une table de renommage publiee et NON
# appliquee (les deux sources citees par #19144 sont les tables de #16231 pour
# Tweety et de #17802 pour Search). Une telle entree ne porte pas d'`index` : elle
# ne reserve aucun slot, elle declare un ETAT de la serie. C'est pourquoi
# `declared_claims` l'ignore, et pourquoi ce diagnostic la relit pour son compte
# plutot que de lui inventer un index.
PENDING_TABLE_KIND = "pending_table"


def _accretion_of(path):
    """(serie, numero, lettre) d'un chemin a prefixe de serie alphabetique, sinon None.

    Passe par `parse_name` -- la grammaire #5081 partagee. Redefinir `Search-(\\d+)`
    ici ferait deux lectures du meme nom, le defaut 2 de #15489.
    """
    name = parse_name(split_dir(path)[1])
    if not name.series or not name.number:
        return None
    return (name.series, name.number, name.accr)


def _same_render(a, b):
    """Meme repertoire et meme stem delangue : deux rendus du MEME item (§7)."""
    return (split_dir(a)[0] == split_dir(b)[0]
            and strip_lang(split_dir(a)[1]).lower() == strip_lang(split_dir(b)[1]).lower())


def _twin_in_base(path, base_files):
    """Le rendu alternatif de cet item existait DEJA dans la base (§7).

    Exiger la BASE -- et non l'ensemble base+revision -- est ce qui separe deux
    situations que le nom seul confond : « j'ajoute le jumeau C# d'un carnet
    Python existant » (ni lettre ni numero neufs : pas une accretion) et « j'ajoute
    les deux rendus d'un item neuf » (la lettre et le numero sont bel et bien
    introduits par cette PR, et l'exemption les taire tous les deux).
    """
    return any(_same_render(path, b) for b in base_files)


def _has_base(d, series, number, everything):
    """Un notebook sans lettre porte-t-il deja ce numero dans ce repertoire ? (§2)"""
    for o in everything:
        if split_dir(o)[0] != d:
            continue
        info = _accretion_of(o)
        if info and info[0] == series and info[1] == number and info[2] is None:
            return True
    return False


def pending_tables(doc):
    """Repertoires dont une table de renommage est publiee et NON appliquee."""
    out = []
    for entry in (doc or {}).get("reserved") or []:
        if (entry.get("kind") or "").strip().lower() != PENDING_TABLE_KIND:
            continue
        d = (entry.get("dir") or "").strip("/")
        if d:
            out.append((d, (entry.get("note") or "").strip()))
    return out


def _finding(kind, path, detail, slot=None, d=None):
    return {"kind": kind, "path": path, "dir": d if d is not None else split_dir(path)[0],
            "slot": slot, "detail": detail}


def accretion_findings(added, base_files, readmes, doc):
    """Les trois constats d'accretion sur les notebooks ajoutes/renommes (#19144).

    `--no-renames` cote appelant (comme le garde de slot) : un rename arrive donc
    ici comme un ajout, et c'est voulu -- la modification du nom est precisement ce
    que la regle borne.
    """
    base_files = list(base_files or [])
    added = list(added or [])
    everything = base_files + [p for p in added if p not in base_files]
    findings = []

    # PENDING_TABLE -- le seul diagnostic qui porte sur le REPERTOIRE et non sur un
    # slot. Une PR qui n'edite QUE le README d'une serie en renommage doit sortir
    # autant qu'une PR qui y ajoute un carnet : le README est la seconde moitie de
    # l'evenement (les liens qui pointent les noms neufs).
    for d, note in pending_tables(doc):
        touched = [p for p in added + list(readmes or []) if p == d or p.startswith(d + "/")]
        if touched:
            findings.append(_finding(
                ACCRETION_PENDING_TABLE, touched[0], d=d,
                detail=("serie en renommage publie et non applique (%s) : lire la table "
                        "avant d'ajouter un nom ici" % (note or d))))

    # Les constats par carnet, dedoublonnes par ITEM : deux rendus neufs du meme
    # item ne disent pas deux fois la meme chose (`Search-03g-...-Python` et son
    # jumeau `-CSharp` ne font qu'une accretion).
    seen = set()
    for p in added:
        if _twin_in_base(p, base_files):
            continue
        info = _accretion_of(p)
        if info is None:
            continue
        series, number, accr = info
        d = split_dir(p)[0]
        item = (d, strip_lang(split_dir(p)[1]).lower())
        if item in seen:
            continue
        seen.add(item)
        slot = "%s-%s%s" % (series, number, accr or "")

        if accr and accr.lower() > ACCRETION_MAX_LETTER:
            findings.append(_finding(
                ACCRETION_DEPTH, p, slot=slot,
                detail=("lettre `%s` au-dela du plafond `%s` (regle §4) : au-dela, la regle "
                        "demande de FUSIONNER en notebooks plus lourds, pas d'allonger la branche"
                        % (accr, ACCRETION_MAX_LETTER))))

        if accr and not _has_base(d, series, number, everything):
            findings.append(_finding(
                ACCRETION_NO_BASE, p, slot=slot,
                detail=("aucun `%s-%s-*.ipynb` sans lettre dans le repertoire : la base occupe "
                        "le slot `a` (regle §2), une lettre sans base ouvre une branche fantome"
                        % (series, number))))

    return findings


# ---------------------------------------------------------------- scan-main (#20774, tranche 2)

# Une "collision cross-PR sur slot de carnet" deja livree sur `main` est
# exactement ce que la voie rapide --offline ne peut pas voir (la source
# open_prs est vide en fast-lane) et que le merge_ready en ligne detecte
# PR par PR, sans vision d'ensemble. Le scan-main est la troisieme
# garde : il regarde ce que `main` PORTE deja, et liste les numeros
# occupes par deux carnets de sujets differents dans une meme serie,
# en excluant les jumeaux de la regle §7 (`-Python` / `-CSharp` /
# `-Lean` / `-Lean-Python`) et les siblings i18n (`_en`, `-en`).

SCAN_MAIN_KIND_COLLISION = "slot_collision_on_main"
SCAN_MAIN_KIND_EMPTY = "empty"

# La cle de slot du module est `_scan_slot` (cf #21959 et la section
# « UNE SEULE CLE DE SLOT »). Elle est ROBUSTE là ou `slot_of(index_key)`
# est insuffisant, parce qu'elle confond deux cas que la regle d'accretion
# distingue -- (a) deux carnets a des numeros differents dans une serie
# a prefixe chiffre (`3D-01-...` et `3D-02-...` bucket ensemble sous
# `3d`), (b) deux carnets a prefixe alphabetique (`ICT-48-...`) qui ne
# produisent AUCUN index. La cle utilise `parse_name` quand le prefixe
# est une serie, et decompose manuellement le cas chiffre-lettres
# (cf. tests `test_scan_main_...`). Pour un prefixe PUREMENT chiffre,
# elle rend `index_key` -- c'est la normalisation du zero-pad (`04-2` =
# `4.2`) que la table publiee (`declared`) utilise comme convention, et
# que le zero-pad resorbe rend indispensable.
_SCAN_SLOT_RE = re.compile(
    r"^(\d+[A-Za-z]?)[-_.](\d+)([a-z]?)(?:[-_.]|$)"
)

# Jetons noyau qui apparaissent APRES le slot et AVANT le titre
# (`SW-10-RDFStar-CSharp` : slot `SW-10`, kernel `CSharp`, titre
# `RDFStar`). `strip_lang` ne les voit pas parce qu'ils sont en milieu
# de nom, pas en suffixe. Le balayage les retire pour comparer deux
# rendus du meme item. Les jetons correspondent aux suffixes noyau
# reconnus par `KERNEL_LANG_SUFFIXES` ; on les cherche case-insensitive
# pour neutraliser la variabilite observee (CSharp/csharp/CSHARP).
_KERNEL_TOKENS = (
    "lean-python",
    "csharp",
    "python",
    "lean",
)
_KERNEL_TOKEN_RE = re.compile(
    r"^(?P<prefix>.+?)[-_.](?P<kernel>" +
    "|".join(re.escape(k) for k in _KERNEL_TOKENS) +
    r")(?:[-_.](?P<rest>.+))?$",
    re.IGNORECASE,
)


_SUB_ACCRESSION_RE = re.compile(r"^([a-z])-")


def _sub_accretion_suffix(stem: str, name) -> str:
    """Suffixe de cle d'une SOUS-accretion, ou chaine vide.

    Une sous-accretion s'ecrit ``<position>-<lettre>-<titre>``
    (`Complexity-03j-b-Stoquastique-Python`) : la lettre de branche est
    posee APRES un tiret, la ou le canon (`.claude/rules/
    notebook-accretion-numbering.md` §1) colle la lettre au numero
    (`03j`). La grammaire `parse_name` (#5081) lit une seule lettre : le
    `-b` tombe donc dans le titre, et la sous-accretion se retrouve avec
    la cle de sa base.

    Consequence mesuree (#29994) : la base et sa sous-accretion se
    declarent mutuellement concurrentes, et le verdict du fichier
    dependant de la source (fusionne ou ouvert). La sous-accretion etant
    un sous-item, elle porte sa PROPRE position : la lettre de branche
    entre dans la cle.

    La forme reste resserree : une seule lettre, et seulement sur une
    position qui porte deja une lettre d'accretion (`name.accr`). Une
    position nue (`03`) et la numerotation a deux niveaux
    (`Audio-02-1-...`, #29939) gardent leur lecture -- le reste serait
    une convention inventee.
    """
    if name.accr is None or not name.series or not name.number:
        return ""
    prefix = "%s-%s%s" % (name.series, name.number, name.accr)
    if not stem.startswith(prefix + "-"):
        return ""
    m = _SUB_ACCRESSION_RE.match(stem[len(prefix) + 1:])
    return "-" + m.group(1) if m else ""


def _scan_slot(path: str) -> tuple[str, str] | None:
    """Cle (repertoire, position) du module -- la SEULE cle de slot (#21959).

    Pour les fichiers a prefixe de serie alphabetique (`ICT-48-...`,
    `GameTheory-02c-...`, `SL-12b-...`, `Z3-19-...`) la position est
    ``<series>-<number><accr>`` : c'est ce que `parse_name` rend et c'est
    ce que le carnet designe dans sa serie. C'est cette forme qui manquait
    au chemin de verdict -- une serie alphabetique n'a pas d'index, donc
    pas de slot, donc pas de conflit possible.

    Une SOUS-accretion (`Complexity-03j-b-...`) est un sous-item de la
    position qu'elle porte : elle ne prend pas la position de sa base. La
    cle porte donc la lettre de branche en suffixe
    (``Complexity-03j-b``), et la sous-accretion ne concurrence plus sa
    base (#29994).

    Quand le numero de serie est suivi d'un INDEX (`Audio-02-1-...`,
    `Audio-04-13-...`), la serie est numerotee sur deux niveaux --
    categorie.item, la forme que documente `naming_canon`. La position
    est alors celle de l'index, precedee du numero de categorie
    (`2.1`, `4.13`), lue par `index_key` : c'est la position du meme
    carnet ecrit sans prefixe de serie (`02-1-...` -> `2.1`), donc poser
    le prefixe ne deplace pas un carnet, et deux indices distincts d'une
    meme categorie ne se comptent plus ensemble. Une lettre d'accretion
    sur le numero de serie (`SL-12b`) garde la lecture `<series>-<number>`.

    Pour les fichiers a prefixe chiffre ET lettre (`3D-01-...`) on
    decompose en ``<prefix>-<num><accr>`` : `3D-01` et `3D-02` sont
    alors DEUX positions distinctes, ce que `index_key` confond sous
    `3d`.

    Pour un prefixe PUREMENT chiffre (`04-2-...`), la position est celle
    de `index_key` (`4.2`) : c'est la normalisation du zero-pad que la
    table publiee de reservations utilise comme convention, et une suite
    plus longue (`04-2-3`) reste `4.2.3` -- c'est `index_key` qui la
    donne, pas la decomposition.
    """
    d, basename = split_dir(path)
    stem = _IPYNB_RE.sub("", basename)
    name = parse_name(basename)
    if name.series is not None:
        if name.accr is not None:
            base = "%s-%s%s" % (name.series, name.number, name.accr)
            return (d, base + _sub_accretion_suffix(stem, name))
        idx = index_key(name.title)
        if idx is not None:
            # Numerotation sur deux niveaux : le numero de serie est la
            # categorie, l'index qui le suit est la position du carnet.
            return (d, "%d.%s" % (int(name.number), idx))
        return (d, "%s-%s" % (name.series, name.number))
    m = _SCAN_SLOT_RE.match(stem)
    if m and re.search(r"[A-Za-z]", m.group(1)):
        # prefixe chiffre+lettres : la decomposition est la seule lecture qui
        # distingue `3D-01` de `3D-02` (cf. le cas documente dans la zone de
        # fix mesurable). Un prefixe purement chiffre tombe sur `index_key`.
        prefix, num, accr = m.group(1), m.group(2), m.group(3)
        return (d, "%s-%s%s" % (prefix, num, accr))
    idx = index_key(basename)
    if idx is None:
        return None
    return (d, idx)


def _strip_all_lang(stem: str) -> str:
    """Strip iteratif de TOUS les suffixes de langue reconnus.

    `strip_lang` (canon #5081) ne retire qu'UN suffixe par appel, ce qui
    rate les composes du genre `FT-01-...-Python_en` -- un carnet Python
    ET sa version anglaise portent le suffixe `-Python` et `_en`, et un
    seul strip laisse l'autre. Le balayage main doit considerer ces
    paires comme le MEME item, sinon la moitie du depot remonte en
    fausse collision. Local a ce module, parce que c'est un fix de
    comparaison, pas une refonte de la grammaire #5081.
    """
    low = stem.lower()
    while True:
        for suf in LANG_SUFFIXES:
            if low.endswith(suf):
                stem = stem[: -len(suf)]
                low = stem.lower()
                break
        else:
            return stem


def _strip_kernel_middle(stem: str) -> str:
    """Strip un jeton noyau en milieu de nom (apres le slot, avant le titre).

    Pour `SW-10-RDFStar-CSharp` la cle est `SW-10`, le noyau `CSharp`,
    le titre `RDFStar`. La forme canonique « stem == prefix + '-' +
    kernel + '-' + rest » est ce qu'on retrouve dans toutes les series
    a jumeaux noyau (`SW-10/11/13`, `App-14`, `Tweety-03/04`). La
    comparaison retient le `prefix-rest` pour neutraliser la difference
    Python/CSharp. Echec du pattern (le token apres le slot n'est PAS un
    noyau connu, ex. `App-14-ConnectFour-Adversarial-Python`) : on rend le
    stem inchange, et la collision est le SUJET different, pas un
    jumeau a exclure.
    """
    m = _KERNEL_TOKEN_RE.match(stem)
    if not m:
        return stem
    rest = m.group("rest")
    if rest is None:
        return m.group("prefix")
    return "%s-%s" % (m.group("prefix"), rest)


def _same_item_scan(a: str, b: str) -> bool:
    """Meme item, suffixes de langue et de noyau tous retires (cf. §7)."""
    d_a, b_a = split_dir(a)
    d_b, b_b = split_dir(b)
    if d_a != d_b:
        return False
    stem_a = _IPYNB_RE.sub("", b_a)
    stem_b = _IPYNB_RE.sub("", b_b)
    # 1. Lang suffix en fin de nom (composes inclus via strip iteratif).
    sa = _strip_all_lang(stem_a)
    sb = _strip_all_lang(stem_b)
    # 2. Kernel en milieu de nom (apres le slot, avant le titre) :
    #    le strip_lang ne le voit pas, on le retire a la main avant
    #    la comparaison. Echec du pattern (le token n'est pas un noyau
    #    connu) -> inchange, et la collision reste un vrai conflit de
    #    sujet (cas historique : `App-14-ConnectFour-Adversarial-Python` vs
    #    `App-14-ConnectFour-CSharp` avant le renommage #12933 ne
    #    SONT PAS jumeaux ; depuis, le jumeau C# porte
    #    `-Adversarial-CSharp` en suffixe et le stem matche).
    sa = _strip_kernel_middle(sa)
    sb = _strip_kernel_middle(sb)
    return sa.lower() == sb.lower()


def scan_main_collisions(ref: str = "origin/main") -> list[dict]:
    """Liste les numeros occupes par 2+ carnets de sujets differents sur ``ref``.

    Sortie : liste de constats, un par collision. Chaque constat porte la
    serie, le slot, la liste des chemins en collision, et le detail
    minimal pour l'audit. Les jumeaux (meme item sous des suffixes de
    noyau differents : `GameTheory-02c-Twins-Python.ipynb` et son pendant
    `-CSharp`) et les freres i18n (`-en`, `_en`) sont apparies par
    `same_item` et ecartes du verdict -- un meme item sous plusieurs
    rendus n'est pas une collision.

    Implementation : un seul `git ls-tree -r --name-only <ref>` (cout
    borne par la taille de l'arbre, pas par le nombre de collisions), un
    groupement en memoire, et une comparaison pairwise des occupants
    d'un meme slot. Les `_output.ipynb` de papermill sont filtres : ils
    ne sont pas un ITEM de la serie, c'est la sortie d'un carnet source.
    """
    raw = _git(["ls-tree", "-r", "--name-only", ref]).splitlines()
    # Filtre les sorties papermill : `_output.ipynb` (variante underscore)
    # ET `-output.ipynb` (variante par defaut de papermill, tiret). Les
    # deux formes apparaissent dans le depot -- les ignorer toutes les
    # deux sinon le slot de la source parait occupe par sa propre
    # sortie executee. La definition est celle de `_is_source_ipynb`,
    # partagee avec le mode revision (#28410) : une seule definition
    # d'item.
    notebooks = [p.strip() for p in raw if _is_source_ipynb(p)]
    # Bucket par (repertoire, position) : on elimine tout ce qui ne porte
    # pas de position lisible. La cle est `_scan_slot`, pas `slot_of` :
    # la premiere decompose les prefixes chiffre-lettres (`3D-01` /
    # `3D-02`) que la seconde confond, et la seconde ignore les series
    # alphabetiques (`ICT-48`) que la premiere traite.
    buckets: dict[tuple[str, str], list[str]] = {}
    for p in notebooks:
        slot = _scan_slot(p)
        if slot is None:
            continue
        buckets.setdefault(slot, []).append(p)
    findings: list[dict] = []
    for (d, slot), paths in sorted(buckets.items()):
        if len(paths) < 2:
            continue
        # Appariement pairwise : tous les occupants sont des rendus du meme
        # item ? Si oui, pas de collision (jumeau / frere i18n, y compris
        # les composes `-Python_en` que `same_item` peut rater -- cf.
        # `_same_item_scan`).
        first = paths[0]
        if all(_same_item_scan(first, other) for other in paths[1:]):
            continue
        findings.append({
            "kind": SCAN_MAIN_KIND_COLLISION,
            "dir": d,
            "slot": slot,
            "paths": sorted(paths),
            "ref": ref,
            "detail": ("deux carnets (ou plus) au meme slot avec des sujets "
                       "differents : collision cross-PR deja livree sur "
                       "%s" % ref),
        })
    return findings


# ---------------------------------------------------------------- sources

def load_open_pr_claims(limit, repo, exclude_pr, offline, status):
    """Source PR ouvertes. Toute indisponibilite est ECRITE dans `status`."""
    if offline:
        status[SOURCE_OPEN_PRS] = {"status": "unavailable", "reason": "--offline"}
        status[SOURCE_OPEN_PRS_REMOVED] = {"status": "unavailable", "reason": "--offline"}
        return {}
    args = ["pr", "list", "--state", "open", "--limit", str(limit),
            "--json", "number,files"]
    if repo:
        args += ["--repo", repo]
    try:
        r = subprocess.run(["gh"] + args, capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
    except FileNotFoundError:
        status[SOURCE_OPEN_PRS] = {"status": "unavailable", "reason": "gh introuvable"}
        return {}
    if r.returncode != 0:
        status[SOURCE_OPEN_PRS] = {"status": "unavailable",
                                   "reason": (r.stderr or "").strip()[:160] or "gh rc=%d" % r.returncode}
        return {}
    try:
        prs = json.loads(r.stdout or "[]")
    except json.JSONDecodeError:
        status[SOURCE_OPEN_PRS] = {"status": "unavailable", "reason": "reponse gh illisible"}
        return {}
    if exclude_pr:
        prs = [p for p in prs if p.get("number") != exclude_pr]
    status[SOURCE_OPEN_PRS] = {"status": "ok", "prs": len(prs)}
    claims = pr_claims(prs, load_removed_paths(ambiguous_pr_numbers(prs), repo, status),
                       examined_pr=exclude_pr)
    # La regle d'anciennete (fix b) s'ECRIT, elle ne se devine pas : un lecteur
    # du rapport doit voir que les PRs plus jeunes que l'examinee n'ont pas
    # servi de reserve.
    if exclude_pr:
        younger = sum(1 for p in prs
                      if isinstance(p.get("number"), int) and p["number"] > exclude_pr)
        if younger:
            status[SOURCE_OPEN_PRS]["age_rule"] = (
                "%d PR(s) plus jeune(s) que #%d ignoree(s) : une PR ouverte ne "
                "reserve son numero que contre une PR plus jeune qu'elle"
                % (younger, exclude_pr))
    return claims


def read_declared_doc(path, status):
    """Le document publie, ou None -- en ECRIVANT dans `status` pourquoi.

    La table est lue UNE fois et sert deux lecteurs : `declared_claims` (les slots
    reserves) et `accretion_findings` (les series en renommage publie). Deux
    lectures du meme fichier pourraient diverger sur un fichier qui change entre
    les deux, et surtout rendre deux motifs d'indisponibilite differents.
    """
    if path is None or not Path(path).exists():
        status[SOURCE_DECLARED] = {"status": "absent", "path": str(path) if path else ""}
        return None
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as e:
        status[SOURCE_DECLARED] = {"status": "unavailable", "reason": str(e)[:160]}
        return None


def load_declared(doc, status):
    """Slots reserves par la table publiee, a partir du document DEJA lu."""
    claims = declared_claims(doc)
    if status.get(SOURCE_DECLARED, {}).get("status") not in ("absent", "unavailable"):
        status[SOURCE_DECLARED] = {"status": "ok",
                                   "reserved": sum(len(v) for v in claims.values()),
                                   "pending_tables": len(pending_tables(doc))}
    return claims


# ---------------------------------------------------------------- self-test

def _occ(path, source, detail=""):
    return Occupant(path, source, detail)


_SLOT_CASES = [
    ("04-2-Alpha.ipynb", ("", "4.2")),
    ("MyIA.AI.Notebooks/X/04-2-Alpha.ipynb", ("MyIA.AI.Notebooks/X", "4.2")),
    ("4.2-Alpha.ipynb", ("", "4.2")),          # zero-pad et separateur resorbes
    ("MGS-26-Equilibrium.ipynb", None),        # prefixe alphabetique : aucun slot
    ("README-notes.ipynb", None),
]


def _scenario(targets, occupants, releases, want):
    got = [v["state"] for v in examine(targets, occupants, releases)]
    return got == list(want), got


# Chaque cas porte la FORME qui a produit le defaut reel, pas une forme inventee :
# `Search-03g` (la tete de #19109 avant reparation), `Search-12a` (lettre sans
# base, mesure du 04/10), le twin C# de `GT-02c` (negatif §7). Les temoins sont
# rejoues sur l'historique par `scripts/tests/test_check_slot_reservation.py`.
_ACCRETION_CASES = [
    # (label, added, base, readmes, doc, want)
    ("VRAI POSITIF  DEPTH : lettre au-dela de `f`",
     ["s/Search-03g-Neuf.ipynb"],
     ["s/Search-03-A.ipynb", "s/Search-03f-B.ipynb"], [], None,
     ["DEPTH"]),
    ("NEGATIF       DEPTH : `03f` est la derniere lettre licite",
     ["s/Search-03f-B.ipynb"],
     ["s/Search-03-A.ipynb", "s/Search-03e-C.ipynb"], [], None, []),
    ("VRAI POSITIF  NO_BASE : lettre posee sans base dans la serie",
     ["s/Search-12a-Neuf.ipynb"],
     ["s/Search-11-A.ipynb"], [], None, ["NO_BASE"]),
    ("NEGATIF       NO_BASE : la base existe (lettre legitime)",
     ["s/Search-12a-Neuf.ipynb"],
     ["s/Search-12-A.ipynb"], [], None, []),
    ("NEGATIF       §7 twin : le -CSharp d'un Python DEJA dans la base",
     ["g/GT-02c-Twins-Csharp.ipynb"],
     ["g/GT-02c-Twins-Python.ipynb"], [], None, []),
    ("VRAI POSITIF  §7 twins NEUFS : la lettre est bien introduite (UN constat)",
     ["s/Search-03g-Neuf-Python.ipynb", "s/Search-03g-Neuf-CSharp.ipynb"],
     ["s/Search-03-A.ipynb"], [], None, ["DEPTH"]),
    ("VRAI POSITIF  PENDING_TABLE : carnet ajoute dans une serie en renommage",
     ["t/Tweety-09-Neuf.ipynb"], [], [],
     {"reserved": [{"kind": "pending_table", "dir": "t", "note": "#16231"}]},
     ["PENDING_TABLE"]),
    ("VRAI POSITIF  PENDING_TABLE : PR qui n'edite QUE le README de la serie",
     [], [], ["t/README.md"],
     {"reserved": [{"kind": "pending_table", "dir": "t", "note": "#16231"}]},
     ["PENDING_TABLE"]),
    ("NEGATIF       PENDING_TABLE : un `index` reserve n'active PAS le diagnostic",
     ["t/Tweety-09-Neuf.ipynb"], [], [],
     {"reserved": [{"index": "9", "dir": "t", "holder": "lane x"}]}, []),
]


def self_test():
    ko = 0
    print("--- lecture de slot (%d cas) ---" % len(_SLOT_CASES))
    for name, want in _SLOT_CASES:
        got = slot_of(name)
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-46s -> %-28s (attendu %s)"
              % ("OK" if ok else "KO", name, got, want))

    A = "MyIA.AI.Notebooks/X/04-2-Alpha.ipynb"
    B = "MyIA.AI.Notebooks/X/04-2-Beta.ipynb"
    C = "MyIA.AI.Notebooks/X/04-2-Existing.ipynb"
    OD = "MyIA.AI.Notebooks/Other/04-2-Alpha.ipynb"

    scenarios = [
        # --- controles POSITIFS : le signal doit sortir ---
        ("VRAI POSITIF  deux cibles du meme slot dans une revision",
         [A, B], merge(group_by_slot([A, B], SOURCE_REVISION)), set(),
         ["duplicate_within_revision", "duplicate_within_revision"]),
        ("VRAI POSITIF  slot tenu par la base",
         [A], merge(group_by_slot([C], SOURCE_BASE)), set(), ["taken_on_base"]),
        ("VRAI POSITIF  slot reserve par une PR ouverte",
         [A], merge(group_by_slot([], SOURCE_BASE),
                    {("MyIA.AI.Notebooks/X", "4.2"): [_occ(C, SOURCE_OPEN_PRS, "#15600")]}),
         set(), ["reserved_by_open_pr"]),
        ("VRAI POSITIF  slot declare reserve (table publiee)",
         [A], merge({("MyIA.AI.Notebooks/X", "4.2"): [_occ("X/04-2", SOURCE_DECLARED, "lane X")]}),
         set(), ["declared_reserved"]),
        ("VRAI POSITIF  zero-pad divergent = meme slot",
         ["MyIA.AI.Notebooks/X/4.2-Alpha.ipynb"],
         merge(group_by_slot([C], SOURCE_BASE)), set(), ["taken_on_base"]),
        ("VRAI POSITIF  chemin IDENTIQUE tenu par la base",
         [A], merge(group_by_slot([A], SOURCE_BASE)), set(), ["taken_on_base"]),
        ("VRAI POSITIF  chemin IDENTIQUE ecrit par une PR ouverte",
         [A], pr_claims([{"number": 3, "files": [
             {"path": A, "additions": 4, "deletions": 0}]}]), set(), ["reserved_by_open_pr"]),
        # --- controles NEGATIFS : le bruit doit rester dehors ---
        ("NEGATIF       cible deja ajoutee par MA revision (soi-meme)",
         [A], merge(group_by_slot([A], SOURCE_REVISION)), set(), ["free"]),
        ("FAUX POSITIF  sibling de langue -Csharp",
         ["MyIA.AI.Notebooks/X/04-2-Alpha-Csharp.ipynb"],
         merge(group_by_slot([A], SOURCE_BASE)), set(), ["exempt_sibling"]),
        ("FAUX POSITIF  sibling i18n _en",
         ["MyIA.AI.Notebooks/X/04-2-Alpha_en.ipynb"],
         merge(group_by_slot([A], SOURCE_BASE)), set(), ["exempt_sibling"]),
        ("FAUX POSITIF  slot libere par la revision elle-meme (retitle)",
         ["MyIA.AI.Notebooks/X/04-2-New-Title.ipynb"],
         merge(group_by_slot(["MyIA.AI.Notebooks/X/04-2-Old-Title.ipynb"], SOURCE_BASE)),
         {"MyIA.AI.Notebooks/X/04-2-Old-Title.ipynb"}, ["free"]),
        ("FAUX POSITIF  meme index, repertoire different",
         [A], merge(group_by_slot([OD], SOURCE_BASE)), set(), ["free"]),
        ("FAUX POSITIF  lettre d'accretion differente 2.8b vs 2.8c",
         ["m/02-ML/2.8c-Borne.ipynb"],
         merge(group_by_slot(["m/02-ML/2.8b-Theorie.ipynb"], SOURCE_BASE)), set(), ["free"]),
        ("FAUX POSITIF  cible sans position (nom qui ne porte ni serie ni index)",
         ["s/notes-Sans-Position.ipynb"],
         merge(group_by_slot(["s/MGS-26-Equilibrium.ipynb"], SOURCE_BASE)), set(), ["no_slot"]),
        # --- les series a prefixe alphabetique : le trou ferme par #21959 ---
        ("VRAI POSITIF  deux series au meme numero dans une revision",
         ["z/Z3-19-Machine-de-Goedel-Python.ipynb", "z/Z3-19-Optimization-Lexicographic-Python.ipynb"],
         merge(group_by_slot(["z/Z3-19-Machine-de-Goedel-Python.ipynb",
                              "z/Z3-19-Optimization-Lexicographic-Python.ipynb"],
                             SOURCE_REVISION)), set(),
         ["duplicate_within_revision", "duplicate_within_revision"]),
        ("VRAI POSITIF  serie a prefixe alphabetique tenue par la base",
         ["z/Z3-19-Machine-de-Goedel-Python.ipynb"],
         merge(group_by_slot(["z/Z3-19-Optimization-Lexicographic-Python.ipynb"], SOURCE_BASE)),
         set(), ["taken_on_base"]),
        ("VRAI POSITIF  serie a prefixe alphabetique reservee par une PR ouverte",
         ["z/Z3-19-Machine-de-Goedel-Python.ipynb"],
         pr_claims([{"number": 20664, "files": [
             {"path": "z/Z3-19-Optimization-Lexicographic-Python.ipynb",
              "additions": 4, "deletions": 0}]}]), set(), ["reserved_by_open_pr"]),
        ("FAUX POSITIF  deux numeros distincts de la meme serie",
         ["z/Z3-19-Machine-de-Goedel-Python.ipynb"],
         merge(group_by_slot(["z/Z3-20-Autre-Sujet-Python.ipynb"], SOURCE_BASE)), set(), ["free"]),
        ("FAUX POSITIF  3D-01 et 3D-02 ne buckettent pas ensemble",
         ["d/3D-01-NeRF-From-Scratch.ipynb"],
         merge(group_by_slot(["d/3D-02-NeRF-Critic.ipynb"], SOURCE_BASE)), set(), ["free"]),
        ("FAUX POSITIF  jumeau de noyau d'une serie alphabetique : non concurrent",
         ["z/GameTheory-04c-NashExistence-CSharp.ipynb"],
         merge(group_by_slot(["z/GameTheory-04c-NashExistence-Python.ipynb"], SOURCE_BASE)),
         set(), ["exempt_sibling"]),
        # --- les series a numerotation sur deux niveaux : le quatrieme faux refus ---
        # Mesure fondatrice : `GenAI/Audio/02-Advanced` porte onze carnets
        # `Audio-02-N-...-Python` d'indices distincts ; ils tombaient tous dans le
        # creneau `Audio-02`, et la PR #29328 (huit renommages a numero conserve)
        # etait retenue en `duplicate_within_revision` sans aucun doublon.
        ("VRAI POSITIF  deux carnets de la meme categorie au meme index",
         ["a/Audio-02-1-Sujet-A-Python.ipynb", "a/Audio-02-1-Sujet-B-Python.ipynb"],
         merge(group_by_slot(["a/Audio-02-1-Sujet-A-Python.ipynb",
                              "a/Audio-02-1-Sujet-B-Python.ipynb"], SOURCE_REVISION)),
         set(), ["duplicate_within_revision", "duplicate_within_revision"]),
        ("VRAI POSITIF  index d'une categorie tenu par la base",
         ["a/Audio-02-1-Sujet-B-Python.ipynb"],
         merge(group_by_slot(["a/Audio-02-1-Sujet-A-Python.ipynb"], SOURCE_BASE)),
         set(), ["taken_on_base"]),
        ("VRAI POSITIF  index d'une categorie reserve par une PR ouverte",
         ["a/Audio-02-1-Sujet-B-Python.ipynb"],
         pr_claims([{"number": 28434, "files": [
             {"path": "a/Audio-02-1-Sujet-A-Python.ipynb",
              "additions": 4, "deletions": 0}]}]), set(), ["reserved_by_open_pr"]),
        ("VRAI POSITIF  item NEUF sur l'index d'un carnet ecrit sans prefixe",
         ["a/Audio-02-3-Autre-Sujet-Python.ipynb"],
         merge(group_by_slot(["a/02-3-MusicGen-Generation.ipynb"], SOURCE_BASE)),
         set(), ["taken_on_base"]),
        ("FAUX POSITIF  deux indices distincts de la meme categorie (#29328)",
         ["a/Audio-02-7-Generation-Chanson-Complete-Python.ipynb"],
         merge(group_by_slot(["a/Audio-02-1-TTS-Expressif-Controle-Emotion-Python.ipynb",
                              "a/Audio-02-5-Multi-Model-TTS-Gateway-Python.ipynb",
                              "a/Audio-02-6-MIDI-Generation-Python.ipynb",
                              "a/Audio-02-9-Text-to-Song-Multilingue-Python.ipynb"],
                             SOURCE_BASE)), set(), ["free"]),
        ("FAUX POSITIF  prefixe de serie pose sur un carnet : meme position",
         ["a/Audio-02-2-XTTS-Voice-Cloning-Python.ipynb"],
         merge(group_by_slot(["a/02-2-XTTS-Voice-Cloning.ipynb"], SOURCE_BASE)),
         {"a/02-2-XTTS-Voice-Cloning.ipynb"}, ["free"]),
        ("FAUX POSITIF  jumeau i18n d'un carnet a index a deux niveaux",
         ["a/Audio-02-1-Sujet-A-Python_en.ipynb"],
         merge(group_by_slot(["a/Audio-02-1-Sujet-A-Python.ipynb"], SOURCE_BASE)),
         set(), ["exempt_sibling"]),
        ("FAUX POSITIF  lettre d'accretion au second niveau : 2.16a contre 2.16",
         ["a/Audio-02-16a-Variante-Python.ipynb"],
         merge(group_by_slot(["a/Audio-02-16-Sujet-Python.ipynb"], SOURCE_BASE)),
         set(), ["free"]),
        ("NEGATIF       slot reellement libre",
         [A], merge(group_by_slot(["MyIA.AI.Notebooks/X/04-1-Previous.ipynb"], SOURCE_BASE)),
         set(), ["free"]),
        # --- la source PR ouvertes : c'est `status` qui tranche, pas `additions` ---
        # Ce bloc portait auparavant un unique scenario « (0, 12) -> free », en
        # supposant qu'`additions == 0` signifiait « suppression pure ». Ce
        # fixture EST la forme de #15729, mesure vivante : `status=modified`,
        # une edition reelle. Le scenario affirmait donc l'inverse du fait, et
        # couvrait la suppression REELLE par un proxy qui ne la designe pas.
        ("VRAI POSITIF  modification qui ne retire que des lignes RESERVE (#15729)",
         [A], pr_claims([{"number": 1, "files": [
             {"path": C, "additions": 0, "deletions": 12}]}], {1: set()}),
         set(), ["reserved_by_open_pr"]),
        ("VRAI POSITIF  rename byte-identique RESERVE son slot (#15734)",
         [A], pr_claims([{"number": 2, "files": [
             {"path": C, "additions": 0, "deletions": 0}]}], {2: set()}),
         set(), ["reserved_by_open_pr"]),
        ("VRAI POSITIF  statut NON lu (echec) : RESERVE, jamais sous-reserver",
         [A], pr_claims([{"number": 3, "files": [
             {"path": C, "additions": 0, "deletions": 12}]}]),
         set(), ["reserved_by_open_pr"]),
        ("NEGATIF       suppression REELLE (status=removed) ne reserve pas",
         [A], pr_claims([{"number": 4, "files": [
             {"path": C, "additions": 0, "deletions": 12}]}], {4: {C}}),
         set(), ["free"]),
        ("VRAI POSITIF  PR qui ECRIT un notebook reserve son slot",
         [A], pr_claims([{"number": 5, "files": [
             {"path": C, "additions": 8, "deletions": 2}]}], {5: set()}),
         set(), ["reserved_by_open_pr"]),
        # --- anciennete des PR ouvertes (fix b) : l'ainnee garde la main ---
        # Mesure fondatrice : #26585 (ouverte le 14/11) contre #26710 (ouverte
        # le 15/11) sur le meme slot -- chaque examen voyait l'autre comme
        # occupant, aucune des deux ne pouvait merger.
        ("VRAI POSITIF  PR plus ANCIENNE reserve contre l'examinee (b)",
         [A], pr_claims([{"number": 2, "files": [
             {"path": C, "additions": 8, "deletions": 2}]}], {2: set()},
                        examined_pr=5),
         set(), ["reserved_by_open_pr"]),
        ("NEGATIF       PR plus JEUNE ne reserve pas contre l'ainnee (b)",
         [A], pr_claims([{"number": 7, "files": [
             {"path": C, "additions": 8, "deletions": 2}]}], {7: set()},
                        examined_pr=5),
         set(), ["free"]),
        ("VRAI POSITIF  SANS PR examinee, tout claimant reserve (comme avant)",
         [A], pr_claims([{"number": 7, "files": [
             {"path": C, "additions": 8, "deletions": 2}]}], {7: set()}),
         set(), ["reserved_by_open_pr"]),
        ("NEGATIF       la PR examinee elle-meme ne s'auto-reserve pas (b)",
         [A], pr_claims([{"number": 5, "files": [
             {"path": C, "additions": 8, "deletions": 2}]}], {5: set()},
                        examined_pr=5),
         set(), ["free"]),
        # --- collision preexistante de la base (#27576) : jumeau + herite ---
        # Les deux cas REELS mesures : la PR ajoute le jumeau C# d'un item
        # deja assis, et le slot porte sur la base des occupants d'AUTRES
        # sujets (App-02 : deux GraphColoring ; SL-12b : PavlovDLS).
        ("VRAI POSITIF  App-02 : jumeau C# d'un item assis, autres occupants herites",
         ["MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-Statistical-Validity-CSharp.ipynb"],
         merge(group_by_slot(["MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-Statistical-Validity-Python.ipynb",
                              "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-CSharp.ipynb",
                              "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-Python.ipynb"],
                             SOURCE_BASE)),
         set(), [STATE_PREEXISTING_ON_BASE]),
        ("VRAI POSITIF  SL-12b : jumeau C# d'un item assis, autre sujet herite",
         ["MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning/SL-12b-SpectralLogicSynthesis-CSharp.ipynb"],
         merge(group_by_slot(["MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning/SL-12b-PavlovDLS-Reproduction.ipynb",
                              "MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning/SL-12b-SpectralLogicSynthesis.ipynb"],
                             SOURCE_BASE)),
         set(), [STATE_PREEXISTING_ON_BASE]),
        ("VRAI POSITIF  item NEUF sur slot occupe : toujours taken_on_base (#27576)",
         ["MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-NouveauSujet-CSharp.ipynb"],
         merge(group_by_slot(["MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-CSharp.ipynb"],
                             SOURCE_BASE)),
         set(), ["taken_on_base"]),
        ("VRAI POSITIF  jumeau de la base + PR OUVERTE sur le slot : bloquant (#27576)",
         ["MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-Statistical-Validity-CSharp.ipynb"],
         merge(group_by_slot(["MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-Statistical-Validity-Python.ipynb"],
                             SOURCE_BASE),
               {("MyIA.AI.Notebooks/Search/Part3-Cas-pratiques", "App-02"): [
                   _occ("MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-02-GraphColoring-CSharp.ipynb",
                        SOURCE_OPEN_PRS, "#27000")]}),
         set(), ["reserved_by_open_pr"]),
    ]

    print("")
    print("--- verdicts (controles positifs ET negatifs) ---")
    for label, targets, occupants, releases, want in scenarios:
        ok, got = _scenario(targets, occupants, releases, want)
        ko += 0 if ok else 1
        print("  %-4s %-62s -> %s (attendu %s)"
              % ("OK" if ok else "KO", label, got, list(want)))

    print("")
    print("--- ensemble ambigu : quelles PRs exigent une lecture de `status` ---")
    amb_cases = [
        ("entree .ipynb a additions==0 -> ambigue",
         [{"number": 1, "files": [{"path": C, "additions": 0, "deletions": 12}]}], [1]),
        ("toutes les entrees .ipynb ecrites -> non ambigue",
         [{"number": 2, "files": [{"path": C, "additions": 3, "deletions": 1}]}], []),
        ("un .md a additions==0 n'est pas une entree de notebook",
         [{"number": 3, "files": [{"path": "docs/x.md", "additions": 0, "deletions": 4}]}], []),
        ("deux entrees dont une ambigue -> la PR compte UNE fois",
         [{"number": 4, "files": [{"path": C, "additions": 0, "deletions": 4},
                                  {"path": B, "additions": 2, "deletions": 0}]}], [4]),
    ]
    for label, prs, want in amb_cases:
        got = ambiguous_pr_numbers(prs)
        ok = got == want
        ko += 0 if ok else 1
        print("  %-4s %-62s -> %s (attendu %s)"
              % ("OK" if ok else "KO", label, got, want))

    print("")
    print("--- accretion (advisory #19144) : trois constats, positifs ET negatifs ---")
    for label, added, base, readmes, doc, want in _ACCRETION_CASES:
        got = sorted({f["kind"] for f in accretion_findings(
            added, base, readmes, doc)})
        ok = got == sorted(want)
        ko += 0 if ok else 1
        print("  %-4s %-66s -> %s (attendu %s)"
              % ("OK" if ok else "KO", label, got, sorted(want)))

    total = (len(_SLOT_CASES) + len(scenarios) + len(amb_cases)
             + len(_ACCRETION_CASES))
    print("")
    print("%s : %d cas, %d echec(s)" % ("ECHEC" if ko else "SUCCES", total, ko))
    return 2 if ko else 0


# ---------------------------------------------------------------- main

def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Preflight de reservation de slot de notebook (#15489).")
    ap.add_argument("--base", default="origin/main", help="revision de base (defaut: origin/main)")
    ap.add_argument("--head", default="HEAD", help="revision examinee (defaut: HEAD)")
    ap.add_argument("--target", action="append", default=None,
                    help="cible a verifier AVANT edition (repetable) ; par defaut, "
                         "les cibles de la revision sont examinees")
    ap.add_argument("--reservations", default=str(DEFAULT_RESERVATIONS),
                    help="table de reservation publiee (defaut: slot_reservations.json)")
    ap.add_argument("--no-reservations", action="store_true",
                    help="ignorer la table publiee (source declaree vide)")
    ap.add_argument("--offline", action="store_true",
                    help="ne pas interroger les PRs ouvertes (sources arbre + revision + declarees)")
    ap.add_argument("--exclude-pr", type=int, default=None,
                    help="numero de PR a exclure de la source PR ouvertes (la sienne) ; "
                         "sert aussi de reference d'anciennete : une PR ouverte plus "
                         "JEUNE ne reserve pas contre elle (l'ainnee garde la main)")
    ap.add_argument("--limit", type=int, default=500,
                    help="plafond de PRs lues (defaut 500 ; le defaut de gh est 30)")
    ap.add_argument("--repo", default=None, help="override du depot pour gh")
    ap.add_argument("--no-accretion", action="store_true",
                    help="desactiver les trois constats d'accretion (advisory, #19144)")
    ap.add_argument("--accretion-only", action="store_true",
                    help="ne rendre QUE les constats d'accretion (code retour 0) -- "
                         "le mode du check-run advisory, qui ne doit pas redire le "
                         "verdict de slot deja porte par le garde bloquant")
    ap.add_argument("--scan-main", action="store_true",
                    help="mode standalone : liste les collisions de slot DEJA "
                         "LIVREES sur origin/main (cross-PR). Sortie humaine par "
                         "defaut, --json pour la sortie machine. Ne touche ni "
                         "l'arbre de travail ni les PRs ouvertes ; c'est une "
                         "troisieme garde, distincte du verdict de PR (#20774).")
    ap.add_argument("--scan-ref", default="origin/main",
                    help="ref a scanner (defaut: origin/main)")
    ap.add_argument("--json", action="store_true", help="sortie machine")
    ap.add_argument("--self-test", action="store_true", help="controles positifs et negatifs")
    a = ap.parse_args(argv)

    if a.self_test:
        return self_test()

    if a.scan_main:
        try:
            collisions = scan_main_collisions(a.scan_ref)
        except RuntimeError as e:
            print("ERREUR git (--scan-main) : %s" % e, file=sys.stderr)
            return 2
        if a.json:
            print(json.dumps({
                "ref": a.scan_ref,
                "kind": SCAN_MAIN_KIND_COLLISION,
                "count": len(collisions),
                "collisions": collisions,
            }, indent=2, ensure_ascii=False))
            # Mode standalone : le code retour reflete strictement la presence
            # de collisions (1) ou non (0) -- on n'utilise PAS le rc=2 reserve
            # aux erreurs d'arguments, pour qu'un consommateur machine puisse
            # brancher la garde sans risquer de confondre une collision avec
            # un usage invalide.
            return 1 if collisions else 0
        print("scan-main : ref=%s" % a.scan_ref)
        if not collisions:
            print("  aucune collision de slot sur %s" % a.scan_ref)
            return 0
        for c in collisions:
            print("")
            print("  COLLISION  dir=%s  slot=%s" % (c["dir"], c["slot"]))
            for p in c["paths"]:
                print("    - %s" % p)
            print("  %s" % c["detail"])
        return 1

    if a.accretion_only and a.no_accretion:
        print("ERREUR : --accretion-only et --no-accretion s'excluent.",
              file=sys.stderr)
        return 2

    mode = "target" if a.target else "revision"
    status: dict[str, dict] = {}
    try:
        raw_added = added_notebooks(a.base, a.head)
        # Fix (a) : un « ajout » byte-identique a la base est un artefact de
        # squash, pas une prise de slot -- il quitte les cibles AVANT tout
        # verdict. Mode revision SEULEMENT : en mode --target, viser le nom
        # exact d'un fichier de la base reste une prise (preflight avant
        # edition), byte-identique ou non.
        artifacts = sorted(squash_artifacts(a.base, a.head, raw_added))
        # Une sortie papermill n'est pas un ITEM : elle ne prend aucun slot,
        # ni comme cible, ni comme occupant (#28410). Le filtre est celui du
        # balayage `--scan-main` -- une seule definition d'item.
        rev_added = [p for p in raw_added
                     if p not in set(artifacts) and _is_source_ipynb(p)]
        targets = list(a.target) if a.target else rev_added
        releases = set(removed_notebooks(a.base, a.head))
        base_files = [p for p in notebooks_at(a.base) if _is_source_ipynb(p)]
    except RuntimeError as e:
        print("ERREUR git : %s" % e, file=sys.stderr)
        return 2

    # La source `revision` couvre les DEUX modes, et c'est elle qui ferme le trou
    # n.1 : en mode revision les cibles SONT les ajouts, donc deux ajouts du meme
    # slot se voient l'un l'autre (la cible se reconnait elle-meme et s'ecarte,
    # occ.path == target). En mode cible, elle repond a « ma branche prend-elle
    # deja ce slot sous un autre nom ? ».
    rev_occ = group_by_slot(rev_added, SOURCE_REVISION)
    status[SOURCE_REVISION] = {
        "status": "ok",
        "added": len(raw_added),
        "squash_artifacts": len(artifacts),
        "examined": len(targets),
        "released": len(releases),
    }
    status[SOURCE_BASE] = {"status": "ok", "notebooks": len(base_files),
                           "ref": a.base}

    # Une seule lecture de la table publiee, deux lecteurs (slots reserves et
    # series en renommage) : deux lectures pourraient diverger sur un fichier qui
    # change entre les deux.
    declared_doc = read_declared_doc(None if a.no_reservations else a.reservations, status)

    occ = merge(group_by_slot(base_files, SOURCE_BASE), rev_occ,
                load_open_pr_claims(a.limit, a.repo, a.exclude_pr, a.offline, status),
                load_declared(declared_doc, status))

    verdicts = examine(targets, occ, releases)
    conflicts = [v for v in verdicts if v["verdict"] == "conflict"]

    # Fail-closed en mode en ligne : si la source `open_prs` est indisponible
    # alors qu'on a au moins une cible (un carnet vise), la detection de
    # collision cross-PR est incomplete -- on ne peut pas distinguer
    # "aucune collision" de "collision masquee par la panne". Avant #20913-fixes,
    # l'organe continuait son verdict sur sources residuelles (base + revision
    # + declared) et pouvait laisser passer une collision que #20774 etait
    # cense boucher. On rend rc=2 pour ramener le consommateur (merge_ready
    # etape 5bis.bis) en mode `slot-collision-unreadable` -- fail-closed.
    if (not a.offline) and targets and status.get(SOURCE_OPEN_PRS, {}).get("status") == "unavailable":
        if a.json:
            print(json.dumps({
                "base": a.base, "head": a.head, "mode": mode,
                "sources": status,
                "targets_examined": len(targets),
                "states": {s: sum(1 for v in verdicts if v["state"] == s)
                           for s in sorted({v["state"] for v in verdicts})},
                "verdicts": verdicts,
                "conflicts": len(conflicts),
                "accretion": [],
                "accretion_count": 0,
                "unavailable_open_prs": True,
            }, indent=2, ensure_ascii=False))
        else:
            print("open_prs : INDISPONIBLE en mode en ligne avec %d cible(s) -- "
                  "rc=2 fail-closed (collision cross-PR indetectable)"
                  % len(targets), file=sys.stderr)
        return 2

    # Les constats d'accretion sont calcules AVANT le retour anticipe « aucune
    # cible » : une PR qui n'edite que le README d'une serie en renommage n'a
    # aucune cible et doit pourtant sortir son PENDING_TABLE.
    if a.no_accretion:
        accretion = []
    else:
        try:
            readmes = changed_readmes_at(a.base, a.head)
        except RuntimeError:
            readmes = []          # le README est une source de confort, jamais un motif d'echec
        accretion = accretion_findings(rev_added, base_files, readmes, declared_doc)
    status[SOURCE_ACCRETION] = {"status": "disabled" if a.no_accretion else "ok",
                                "count": len(accretion)}

    if a.json:
        print(json.dumps({
            "base": a.base, "head": a.head, "mode": mode,
            "sources": status,
            "targets_examined": len(targets),
            "states": {s: sum(1 for v in verdicts if v["state"] == s)
                       for s in sorted({v["state"] for v in verdicts})},
            "verdicts": verdicts,
            "conflicts": len(conflicts),
            "accretion": accretion,
            "accretion_count": len(accretion),
        }, indent=2, ensure_ascii=False))
        # `--accretion-only` vaut aussi en JSON : le mode advisory ne porte aucun
        # verdict, et un consommateur machine qui lirait un code retour 1 ici
        # croirait a un echec de l'advisory alors qu'il lit un conflit de slot --
        # c'est-a-dire le verdict de l'AUTRE garde.
        if a.accretion_only:
            return 0
        return 1 if conflicts else 0

    # Le denombrement de CHAQUE source est imprime, y compris quand il vaut
    # zero : une source muette et une source absente ne sont pas la meme chose.
    print("sources interrogees :")
    print("  base      : %d notebooks (%s)" % (len(base_files), a.base))
    print("  revision  : %d cible(s) examinee(s), %d liberee(s)"
          % (len(targets), len(releases)))
    if artifacts:
        print("              %d artefact(s) de squash ecarte(s) -- blob identique "
              "a la base, pas une prise de slot : %s"
              % (len(artifacts), ", ".join(artifacts)))
    pr_status = status.get(SOURCE_OPEN_PRS, {})
    if pr_status.get("status") == "ok":
        print("  open_prs  : %d PR(s) ouverte(s)" % pr_status.get("prs", 0))
        if pr_status.get("age_rule"):
            print("    anciennete: %s" % pr_status["age_rule"])
        rem = status.get(SOURCE_OPEN_PRS_REMOVED, {})
        if rem.get("status") == "ok":
            print("    retraits  : %d PR(s) ambigue(s) (additions==0) lue(s), "
                  "%d chemin(s) reellement retire(s)"
                  % (rem.get("prs", 0), rem.get("removed", 0)))
        elif rem.get("status") == "partial":
            print("    retraits  : %d PR(s) NON lue(s) -> leurs slots sont RESERVES "
                  "(sous-reserver serait le sens d'echec non rattrapable)"
                  % len(rem.get("failed") or []))
        else:
            print("    retraits  : %s" % rem.get("status", "?"))
    else:
        print("  open_prs  : INDISPONIBLE (%s)" % pr_status.get("reason", "?"))
    dec_status = status.get(SOURCE_DECLARED, {})
    if dec_status.get("status") == "ok":
        print("  declared  : %d reservation(s) publiee(s), %d serie(s) en renommage"
              % (dec_status.get("reserved", 0), dec_status.get("pending_tables", 0)))
    else:
        print("  declared  : %s" % dec_status.get("status", "?"))

    # Accretion -- imprimee AVANT le retour anticipe « aucune cible » : une PR qui
    # n'edite que le README d'une serie en renommage n'a aucune cible et sort
    # pourtant son PENDING_TABLE.
    print("")
    if a.no_accretion:
        print("accretion : desactivee (--no-accretion)")
    else:
        print("accretion (advisory -- n'affecte AUCUN code retour) :")
        if not accretion:
            print("  aucun constat sur les notebooks ajoutes")
        for f in accretion:
            print("  %-14s %s" % (f["kind"], f["path"]))
            print("      %s" % f["detail"])

    # Le mode advisory du check-run : les constats d'accretion sont le SEUL
    # signal, et ils sont informatifs -- redire ici le verdict de slot deja porte
    # par le garde bloquant produirait deux check-runs qui rougissent ensemble
    # pour une seule cause.
    if a.accretion_only:
        return 0

    if not targets:
        print("")
        print("VERDICT: OK -- aucune cible a verifier (rien a examiner n'est pas "
              "la meme chose que rien a trouver).")
        return 0

    print("")
    # Le jeton d'etat est imprime A COTE de la phrase francaise : une sortie
    # lisible par un humain et une sortie verifiable par un test ne doivent pas
    # diverger (`free` / `libre` designent le meme fait, ecrit une seule fois).
    for v in verdicts:
        mark = {"free": "libre (free)",
                "exempt_sibling": "exempt (exempt_sibling -- rendu alternatif du meme item)",
                "no_slot": "sans slot (no_slot -- aucun index)",
                STATE_PREEXISTING_ON_BASE: "preexistante (preexisting_on_base -- "
                                           "collision heritee de la base, non "
                                           "imputee a la PR)"}.get(
                    v["state"], v["state"].upper())
        print("  %-58s slot=%-10s %s" % (v["target"], v["slot"] or "-", mark))
        for c in v["conflicts"]:
            print("      <- %s : %s %s" % (c["state"], c["path"], c["detail"]))

    if not conflicts:
        print("")
        print("VERDICT: OK -- aucun slot en conflit.")
        return 0

    print("")
    print("VERDICT: CONFLIT DE SLOT (%d cible(s))" % len(conflicts))
    print("")
    print("Un slot designe une position dans une serie, et deux notebooks ne peuvent pas")
    print("l'occuper. Choisir un index libre, OU -- si les deux traitent le meme sujet --")
    print("les reconcilier en un seul avant d'ouvrir la PR. Un slot tenu par une PR ouverte")
    print("n'est pas forcement perdu : lire cette PR avant de conclure, l'arbitrage reste au")
    print("coordinateur (cet organe ne reserve rien et ne bloque personne).")
    return 1


if __name__ == "__main__":
    sys.exit(main())
