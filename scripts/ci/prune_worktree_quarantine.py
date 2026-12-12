#!/usr/bin/env python3
"""La couche de DECISION de la quarantaine des modules de sous-modules
#26364 (tranche T7, second passage).

`scripts/ci/prune_merged_worktrees.py` parle au disque (le gitdir du
worktree, la racine de quarantaine, les marqueurs `.git` des
sous-modules), a git (le compte des objets d un magasin) et au journal.
Ce module ne parle a PERSONNE : il calcule ce que la voie de quarantaine
DECIDE -- le MOTIF du refus, la FORME de l information qui l accompagne,
le VERDICT de la preuve de preservation, la FRONTIERE entre un refus
(une decision, exit 0) et une panne (exit 2) -- a partir de faits recus
en parametre.

Ce qui est decide ici
---------------------
* le VOCABULAIRE des motifs : un motif par ecrit, et les DEUX qui
  portent une panne sont nommes comme tels ;
* la FORME du verdict de chaque issue : ce que l appelant rend quand la
  quarantaine aboutit, quand elle est refusee, et quand elle echoue --
  memes cles, meme ordre, meme presence (un champ absent se lirait
  "non mesure") ;
* la FORME de la preuve de preservation, sous-module par sous-module, et
  le VERDICT qu elle porte ;
* l ESCALADE de la restauration : une restauration ratee remplace le
  refus nominal par le motif FATAL, qui ne porte aucune information ;
* l ORDRE des gardes de la voie, et la raison de chacune.

Ce qui reste dans l organe
--------------------------
Les effets : la lecture du gitdir, la lecture du nombre d objets, le
deplacement du `modules/`, sa restauration, la decontamination des
marqueurs. L organe les enchaine et appelle ici, a chaque point de
decision, pour savoir ce qu il doit rendre.

Un organe propose, il ne fait pas autorite : ce module ne rend AUCUN
code de sortie et ne touche AUCUN fichier.
`prune_merged_worktrees.quarantine_worktree_modules` reste le seul a
parler au disque et a git, et `prune_merged_worktrees.main` le seul a
decider du code de sortie de la passe.
"""
from __future__ import annotations

from typing import Optional

#: Le verdict d une voie de quarantaine : (reussi, motif, informations).
#:
#: Le troisieme element est la charge utile de l issue : `None` quand
#: l issue ne porte aucune mesure, un dictionnaire quand elle en porte.
Verdict = tuple[bool, str, Optional[dict]]


# --- les motifs de la voie --------------------------------------------------
#
# Un motif est ecrit UNE fois. Deux ecritures du meme motif finiraient
# par diverger -- et le lecteur du rapport (JSON) verrait un motif que le
# journal de la tache planifiee ne porte pas.

#: Le gitdir du worktree n a pas pu etre lu : rien n est mesure, rien
#: ne bouge.
MOTIF_GITDIR_UNREADABLE = "gitdir-unreadable"

#: La destination existe deja : on refuse de l ecraser.
MOTIF_DESTINATION_EXISTS = "quarantine-destination-exists"

#: La destination n a pas pu etre creee (detail : l erreur brute).
MOTIF_CREATE_FAILED = "quarantine-create-failed"

#: Le deplacement du `modules/` a echoue (detail : l erreur brute).
MOTIF_MOVE_FAILED = "quarantine-move-failed"

#: La restauration n a pas pu reussir (detail : le motif de l echec).
MOTIF_RESTORE_FAILED = "quarantine-restore-failed"

#: Le `modules/` etait vide : rien n a ete preserve, le geste est annule.
MOTIF_EMPTY_MODULES = "quarantine-empty-modules"

#: Une preuve de preservation n a pas ete tenue (detail : le motif de
#: l echec de la lecture).
MOTIF_UNREADABLE = "quarantine-unreadable"

#: Un marqueur `.git` de sous-module n a pas pu quitter le worktree
#: (detail : le sous-module et la raison).
MOTIF_DECONTAMINATION_FAILED = "decontamination-failed"

#: Les motifs qui portent une PANNE et non un refus : l etat du depot
#: est incoherent, l exploitant doit le voir (exit 2, pas exit 0).
#:
#: La restauration ratee laisse les objets en quarantaine ET le worktree
#: non decontamine : une passe ulterieure, meme sans le drapeau,
#: retirerait le worktree -- et la purge detruirait les seuls objets
#: restants. La decontamination ratee, elle, laisse le marqueur dans le
#: worktree : `git worktree remove` echoue dessus.
#:
#: Cette liste se lit par PREFIXE (le message porte le motif suivi de son
#: detail) : c est ainsi que `prune_worktree_decision` reconnait une
#: panne. Les deux listes doivent dire la MEME chose -- un test le
#: verifie.
MOTIFS_FATAL = (MOTIF_RESTORE_FAILED, MOTIF_DECONTAMINATION_FAILED)


# --- le vocabulaire de la preuve de preservation -----------------------------
#
# Ces motifs sont les RAISONS pour lesquelles une preuve ne peut pas etre
# etablie. Ils sont lus par l appelant dans le motif `quarantine-unreadable`
#: qui les nomme, et ils sont donc ecrits ici comme les autres.

#: Le magasin n a pas de repertoire d objets : rien a relire.
MOTIF_OBJECTS_ABSENT = "objects-absent"

#: Le magasin EMPREINTE ses objets (alternates) : il ne survit pas a un
#: deplacement -- la chaine de resolution pointe ailleurs.
MOTIF_OBJECTS_ALTERNATES = "objects-alternates"

#: La lecture du nombre d objets a echoue (detail : le code de sortie).
MOTIF_COUNT_FAILED = "count-objects-rc"

#: Le magasin est vide, et on ne sait pas s il l etait deja.
MOTIF_OBJECTS_EMPTY = "objects-empty"

#: Le magasin a RETRECI : le deplacement a perdu des objets.
MOTIF_OBJECTS_SHRANK = "objects-shrank"

#: Le magasin etait deja vide AVANT le deplacement : le geste est
#: convergent, rien n est perdu.
MOTIF_ALREADY_EMPTY_BEFORE_MOVE = "already-empty-before-move"


def judge_preservation(before: Optional[int], after: int) -> tuple[bool, str]:
    """Le verdict de PRESERVATION d un magasin d objets, une fois relus.

    `before` est le compte d objets releve AVANT le deplacement, ou None
    quand on n en sait pas ; `after` est le compte relu apres.

    Sans releve (`before` est None), le contrat STRICT tient : un magasin
    vide se refuse, car on ne peut pas distinguer "deja vide" de "vide
    par le deplacement".

    Avec releve, le deplacement est un MOUVEMENT, pas une creation : seul
    un magasin qui a RETRECI est refuse, et un magasin deja vide avant
    le geste est accepte et nomme.
    """
    if before is None:
        if after == 0:
            return False, MOTIF_OBJECTS_EMPTY
        return True, ""
    if after < before:
        return False, MOTIF_OBJECTS_SHRANK
    if before == 0 and after == 0:
        return True, MOTIF_ALREADY_EMPTY_BEFORE_MOVE
    return True, ""


# --- la preuve de preservation ------------------------------------------------


def proof(gitdir: str, readable: bool, reason: str) -> dict:
    """La preuve de preservation d un sous-module.

    `gitdir` est le chemin du gitdir du sous-module, `readable` dit si
    ses objets ont ete relus apres le deplacement, `reason` est le motif
    de l echec (vide quand la preuve tient).

    La forme est FIXE : ces entrees sont le contenu du champ `modules`
    du rapport, et le lecteur doit y retrouver les memes trois champs,
    dans le meme ordre.
    """
    return {"gitdir": gitdir, "readable": readable, "reason": reason}


# --- les formes de l information ------------------------------------------------
#
# Une information porte exactement les champs qu elle mesure : un champ
# absent se lirait "non mesure", et un champ de trop se lirait comme une
# mesure qui n a pas eu lieu.


def payload_already_quarantined(decontaminated: list) -> dict:
    """Les `modules/` sont deja en quarantaine (passe precedente).

    Le chemin de quarantaine n est pas connu ici -- c est la passe
    precedente qui l a nomme -- et `preserved` est vrai parce que les
    objets sont, eux, deja preserves : c est le sens de ce succes.
    """
    return {
        "quarantine": None,
        "modules": [],
        "decontaminated": list(decontaminated),
        "preserved": True,
    }


def payload_empty_modules() -> dict:
    """Le `modules/` etait vide : rien n a ete preserve.

    Le geste est ANNULE (`restored`) : un refus laisse le depot dans
    l etat ou la passe l a trouve.
    """
    return {
        "quarantine": None,
        "modules": [],
        "preserved": False,
        "restored": True,
    }


def payload_unreadable(proofs: list) -> dict:
    """Une preuve de preservation n a pas ete tenue.

    Les preuves deja reussies restent nommees : le lecteur voit jusqu ou
    la preservation tenait. `restored` dit que le `modules/` est revenu
    au worktree.
    """
    return {
        "quarantine": None,
        "modules": list(proofs),
        "preserved": False,
        "restored": True,
    }


def payload_decontamination_failed(quarantine: str, proofs: list) -> dict:
    """Un marqueur `.git` n a pas pu quitter le worktree.

    Les objets sont en quarantaine et y restent : `quarantine` nomme
    l ou ils sont, `preserved` le dit, et la liste des marqueurs
    decontamines est vide parce que rien ne l a ete.
    """
    return {
        "quarantine": quarantine,
        "modules": list(proofs),
        "decontaminated": [],
        "preserved": True,
    }


def payload_quarantined(quarantine: str, proofs: list, decontaminated: list) -> dict:
    """La quarantaine a abouti.

    `quarantine` nomme l ou sont les objets, `modules` porte la preuve
    de preservation sous-module par sous-module, `decontaminated` les
    marqueurs `.git` sortis du worktree.
    """
    return {
        "quarantine": quarantine,
        "modules": list(proofs),
        "decontaminated": list(decontaminated),
        "preserved": True,
    }


# --- les verdicts -------------------------------------------------------------


def gitdir_unreadable() -> Verdict:
    """Le gitdir du worktree est illisible : la voie est refusee."""
    return False, MOTIF_GITDIR_UNREADABLE, None


def root_refused(motif: str) -> Verdict:
    """La racine de quarantaine est refusee, au motif de l organe.

    Le motif vient de l organe (il a fait la lecture) : ce module ne fait
    que dire ce qu on rend d un refus.
    """
    return False, motif, None


def destination_exists() -> Verdict:
    """La destination est deja occupee : on refuse de l ecraser."""
    return False, MOTIF_DESTINATION_EXISTS, None


def create_failed(detail: str) -> Verdict:
    """La destination n a pas pu etre creee."""
    return False, f"{MOTIF_CREATE_FAILED}:{detail}", None


def move_failed(detail: str) -> Verdict:
    """Le deplacement du `modules/` a echoue."""
    return False, f"{MOTIF_MOVE_FAILED}:{detail}", None


def restore_failed(reason: str) -> Verdict:
    """La restauration a echoue : l etat du depot est incoherent.

    C est une PANNE, pas un refus : aucune information n accompagne le
    motif, parce qu il n y a rien a dire de plus que l echec.
    """
    return False, f"{MOTIF_RESTORE_FAILED}:{reason}", None


def after_restore(restored: bool, restore_reason: str, nominal: Verdict) -> Verdict:
    """L issue apres une tentative de restauration du `modules/`.

    La restauration est ce qui rend le depot dans l etat ou la passe
    l a trouve : un refus doit la tenter. Si elle REUSSIT, le refus
    nominal tient tel quel. Si elle ECHOUE, l etat est incoherent --
    les objets sont en quarantaine et le worktree n est pas decontamine
    -- et le refus nominal cede la place au motif FATAL, qui ne porte
    aucune information.
    """
    if not restored:
        return restore_failed(restore_reason)
    return nominal


def dangling_decontamination_failed(message: str) -> Verdict:
    """Un marqueur pendant n a pas pu etre deplace (passe precedente).

    Aucun objet n a bouge dans cette voie -- ils etaient deja en
    quarantaine -- donc l issue ne porte aucune information.
    """
    return False, message, None


def already_quarantined(decontaminated: list) -> Verdict:
    """Les `modules/` sont deja en quarantaine : la voie aboutit.

    Les objets sont preserves (par la passe precedente) et les marqueurs
    pendants ont ete decontamines : c est le sens de ce succes.
    """
    return True, "", payload_already_quarantined(decontaminated)


def empty_modules() -> Verdict:
    """Le `modules/` etait vide : rien n a ete preserve, le geste est annule."""
    return False, MOTIF_EMPTY_MODULES, payload_empty_modules()


def unreadable(reason: str, proofs: list) -> Verdict:
    """Une preuve de preservation n a pas ete tenue."""
    return False, f"{MOTIF_UNREADABLE}:{reason}", payload_unreadable(proofs)


def decontamination_failed(message: str, quarantine: str, proofs: list) -> Verdict:
    """Un marqueur `.git` n a pas pu quitter le worktree.

    Les objets restent en quarantaine (ils y sont preserves) : le motif
    reste celui de l echec, et l information nomme l ou ils sont.
    """
    return False, message, payload_decontamination_failed(quarantine, proofs)


def quarantined(quarantine: str, proofs: list, decontaminated: list) -> Verdict:
    """La quarantaine a abouti : les objets sont la, les marqueurs sortis."""
    return True, "", payload_quarantined(quarantine, proofs, decontaminated)
