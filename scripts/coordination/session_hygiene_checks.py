#!/usr/bin/env python3
"""La couche de CONTRÔLE d'hygiène de session (#26364, tranche T7).

`scripts/coordination/session_hygiene.py` (l'organe) parle au disque, à git
et à l'horloge ; ce module ne parle à PERSONNE. Il reçoit des faits déjà
mesurés (les sorties de git, les ages de fichiers, l'état du verrou de lane)
et rend la FORME des constats.

Ce que ce module décide
-----------------------
* la FORME du constat de branche (`branch_findings`) ;
* la FORME des constats de worktrees (`main_hostage_findings`) ;
* la FORME du constat de vivacité d'un organe planifié
  (`scheduled_organ_findings`) ;
* la FORME des constats du verrou de lane (`lane_lock_findings`) ;
* le VERDICT d'un journal d'organe (`journal_verdict`), dont la vivacité des
  organes planifiés a besoin.

Ce qui reste dans l'organe
--------------------------
Les effets : les appels à git, la lecture du disque, la lecture de l'horloge,
la pose et la reprise du verrou de lane, les codes de sortie.

Un organe propose, il ne fait pas autorité : ce module ne rend AUCUN code de
sortie et n'écrit AUCUN fichier. La flèche est à sens unique : l'organe
importe ce module, ce module n'importe jamais l'organe.

Le module est PUR : aucune lecture de fichier, aucun appel réseau, aucune
écriture, aucun code de sortie, aucune lecture de l'horloge. Ses entrées
sont des textes, des nombres et des structures déjà lues.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

# Les trois niveaux de verdict. Les mêmes noms que ceux de l'organe : la
# constante est partagée, elle ne peut pas diverger d'un côté à l'autre.
RED, AMBER, GREEN = "RED", "AMBER", "GREEN"


@dataclass
class Check:
    """Un constat : un nom, un niveau, ce qui est mesuré, comment le corriger.

    La FORME est ici, pas dans l'organe : l'organe mesure, le module décide
    de la forme du verdict.
    """

    name: str
    level: str
    detail: str
    fix: str = ""
    data: dict = field(default_factory=dict)


# ---------------------------------------------------------------------------
# Le VERDICT d'un journal d'organe
# ---------------------------------------------------------------------------
#
# #19131 : le journal d'un organe porte son propre verdict de fin de tir
# (`=== run end rc=N ===`) et, sur echec de demarrage, la ligne
# `... : impossible de demarrer -- ...` (merge_ready.py:1158, rc 2). Mesurer
# l'AGE d'un journal ne dit rien de son CONTENU : du 2026-10-01 12:09Z au
# 2026-10-04 18:15Z, merge_ready sortait en exit 2 a chaque tir et le controle
# de #17748 affichait « journal ecrit il y a 16 min ». Un journal qui repete un
# echec de demarrage est frais.
_STARTUP_FAILURE = re.compile(r"impossible de demarrer", re.IGNORECASE)
_RUN_END_RC = re.compile(r"run end rc=(\d+)", re.IGNORECASE)
# Vocabulaire d'echec, volontairement borne : il ne sert QU'A qualifier la
# repetition d'une meme ligne de journal d'organe (regime machine, pas prose
# humaine -- l'elargissement d'un filet a mots de prose reste ecarte, #14682).
_JOURNAL_FAILURE_WORDS = re.compile(
    r"impossible|échec|echec|erreur|\berror\b|\bfailed?\b|traceback", re.IGNORECASE)
# Queue de journal relue (lecture bornee) et nombre de tirs identiques qui alertent.
_JOURNAL_TAIL_LINES = 8
_CONSECUTIVE_FAILURES = 2

# #28005 (PR #28006) : pendant une passe, le journal de la tache `merge_ready`
# ecrit un BATTEMENT DE COEUR toutes les 60 s -- la ligne
# `=== passe en cours (elapsed N s) ===` -- pour que l'AGE du journal reste
# frais. Ce battement rend une PASSE BLOQUEE invisible : l'age du journal
# reste sous le seuil alors que l'enfant ne progresse plus, et la ligne de
# battement ne porte aucun vocabulaire d'echec -- `journal_verdict` la
# classait GREEN. Avant ce correctif, une passe figee sortait en ROUGE au
# bout de 60 min ; apres, elle ne sort plus. Le faux positif est corrige en
# echange d'un faux negatif : on lit donc l'AGE que la ligne porte.
#
# La ligne porte une MESURE (`elapsed N s`), pas une intention : c'est le
# seul chiffre qui distingue « passe longue » de « passe figee ».
_HEARTBEAT_ELAPSED = re.compile(r"passe en cours \(elapsed (\d+) s\)", re.IGNORECASE)
#: Au-dela de 2 h, la passe est LONGUE (AMBER) : la limite par defaut de
#: `schtasks /Create /SC MINUTE` est de 72 h, une passe de 4 h est anormale
#: sans etre encore figee.
_PASS_LONG_S = 2 * 3600
#: Au-dela de 6 h, la passe est FIGEE (ROUGE) : le battement continue
#: d'ecrire, donc l'age du journal ne peut plus rien dire.
_PASS_STUCK_S = 6 * 3600

#: Un journal plus vieux que ce nombre d'intervalles = organe muet.
SILENT_INTERVALS = 3


def pass_elapsed_s(line: str) -> int | None:
    """Age d'une passe, en secondes, si la ligne est un battement de coeur.

    `None` si la ligne ne porte pas la mesure (ligne d'un autre organe, ou
    journal sans battement -- l'age du journal suffit alors).
    """
    if not line:
        return None
    m = _HEARTBEAT_ELAPSED.search(line)
    return int(m.group(1)) if m else None


def journal_verdict(lines: list[str]) -> tuple[str, str, int]:
    """(niveau, ligne_lue, tirs_identiques) de la queue d'un journal d'organe.

    RED si la derniere ligne porte une signature d'echec -- `impossible de
    demarrer`, ou un code de sortie non nul que l'organe ecrit lui-meme.
    AMBER si plusieurs tirs consecutifs rendent la MEME ligne d'echec sans
    signature reconnue. Un tir nominal (`rc=0`) ou une ligne isolee sans
    vocabulaire d'echec restent GREEN : la regularite d'un organe sain ne
    doit pas alerter.

    Exception : un BATTEMENT DE COEUR de passe (`elapsed N s`, #28005) est
    lu par son age -- AMBER au-dela de 2 h, ROUGE au-dela de 6 h. Sans cela,
    une passe figee resterait GREEN parce que le battement repare l'age du
    journal (le faux negatif qu'il introduit).
    """
    if not lines:
        return GREEN, "", 0
    last = lines[-1]
    same = 1
    for prev in reversed(lines[:-1]):
        if prev != last:
            break
        same += 1
    elapsed = pass_elapsed_s(last)
    if elapsed is not None:
        if elapsed >= _PASS_STUCK_S:
            return RED, last, same
        if elapsed >= _PASS_LONG_S:
            return AMBER, last, same
    m = _RUN_END_RC.search(last)
    if m and int(m.group(1)) == 0:
        return GREEN, last, same
    if _STARTUP_FAILURE.search(last) or m:
        return RED, last, same
    if same >= _CONSECUTIVE_FAILURES and _JOURNAL_FAILURE_WORDS.search(last):
        return AMBER, last, same
    return GREEN, last, same


def age_min(now: float, mtime: float) -> int:
    """Age en minutes d'une source de vivacite. Entier, jamais negatif."""
    return max(0, int((now - mtime) // 60))


def premiere_ligne(err: str) -> str:
    """Premiere ligne d'un stderr git, bornee : c'est elle qui nomme la panne."""
    return err.splitlines()[0][:160] if err else "(sans message)"


def launcher_repo(texte: str) -> str | None:
    """Le siege (`--repo`) nomme par le lanceur VBS de la tache, ou None.

    Le lanceur est du TEXTE : le module ne le lit pas sur le disque.
    """
    m = re.search(r'--repo\s+([^"\s]+)', texte)
    return m.group(1) if m else None


# ---------------------------------------------------------------------------
# La BRANCHE : sur `main`, ou parkee sans raison
# ---------------------------------------------------------------------------

#: Vrai si l'arbre est sur la branche `main`. Source unique de la condition :
#: l'organe s'en sert pour savoir QUOI mesurer, le module pour le verdict.
#: Les deux lisent la MEME fonction : ils ne peuvent pas diverger.
def est_sur_main(branch: str) -> bool:
    """Vrai si la branche nommee est `main`."""
    return branch == "main"


@dataclass
class BranchMesure:
    """Ce que l'organe a MESURE sur la branche, avant de demander un verdict."""

    branch: str
    behind: int
    rc_touch: int = 0
    touches: list[str] = field(default_factory=list)
    err_touch: str = ""
    rc_stat: int = 0
    err_stat: str = ""
    delivers: str = ""
    has_upstream: bool = False
    unpushed: str = ""


def branch_findings(mesure: BranchMesure) -> list[Check]:
    """Sur quelle branche est l'arbre, et de combien est-il en retard sur origin/main ?

    Une branche de feature n'est pas un defaut EN SOI. Elle le devient quand son
    travail est deja sur main : l'arbre est alors parke sans raison.

    Deux tests naifs echouent ici, et tous deux ont ete mesures sur le cas reel :
      * `merge-base --is-ancestor` : aveugle au squash-merge, qui efface l'ascendance.
      * le diff TROIS-POINTS `origin/main...branche` : apres un squash, la merge-base
        precede la livraison, donc il re-presente comme « ajoute » ce qui est DEJA sur
        main (mesure : 24 insertions annoncees pour zero contenu manquant).
    Le test juste compare les ETATS FINAUX, restreint aux fichiers que la branche
    touche : si le blob de la branche est identique a celui de main partout ou elle a
    ecrit, elle ne livre plus rien.

    Mesure, et non lecture : un diff en ERREUR (origin/main absent, objet corrompu,
    credential) rend une sortie vide comme un diff sans difference. Les confondre
    publierait « parkee sans raison » sur un arbre qu'on n'a pas su mesurer.
    """
    if est_sur_main(mesure.branch):
        if mesure.behind > 0:
            return [
                Check(
                    "branche",
                    AMBER,
                    f"sur main mais {mesure.behind} commits en retard",
                    "git pull --ff-only",
                    {"branch": mesure.branch, "behind": mesure.behind},
                )
            ]
        return [Check("branche", GREEN, "sur main, a jour",
                      data={"branch": mesure.branch})]

    mesure_impossible = ""
    if mesure.rc_touch != 0:
        mesure_impossible = (
            f"git diff --name-only origin/main...{mesure.branch} a echoue "
            f"(rc={mesure.rc_touch}, {premiere_ligne(mesure.err_touch)})"
        )
    elif mesure.touches and mesure.rc_stat != 0:
        mesure_impossible = (
            f"git diff --stat origin/main {mesure.branch} a echoue "
            f"(rc={mesure.rc_stat}, {premiere_ligne(mesure.err_stat)})"
        )

    unpushed = mesure.unpushed
    if mesure_impossible:
        level = AMBER
        why = (
            f"mesure impossible : {mesure_impossible} — le verdict « parke sans "
            "raison » est suspendu : un echec de mesure n'est pas une preuve d'absence"
        )
    else:
        level = RED if (not mesure.delivers and not unpushed) else AMBER
        why = (
            "son contenu est deja integralement sur origin/main (les fichiers qu'elle "
            "touche y portent le meme blob) et rien n'attend d'etre pousse : "
            "l'arbre est parke sans raison"
            if level == RED
            else f"{mesure.behind} commits de retard"
            + (f", {len(unpushed.splitlines())} non pousse(s)" if unpushed and mesure.has_upstream else "")
            + ("" if mesure.has_upstream else ", branche jamais poussee")
        )
    return [
        Check(
            "branche",
            level,
            f"sur '{mesure.branch}' — {why}",
            "git checkout main && git pull --ff-only",
            {
                "branch": mesure.branch,
                "behind": mesure.behind,
                "unpushed": bool(unpushed),
                "mesure_impossible": bool(mesure_impossible),
            },
        )
    ]


# ---------------------------------------------------------------------------
# Les WORKTREES : `main` detenu par un arbre secondaire
# ---------------------------------------------------------------------------

def worktree_entries(raw: str) -> list[tuple[str, str]]:
    """Les worktrees d'un `git worktree list --porcelain` : (chemin, ref).

    Le texte est lu par l'organe ; ici il n'est qu'ANALYSE. La premiere
    entree est l'arbre principal : c'est lui qui heberge le depot commun, et
    c'est dans lui que `git checkout main` doit aboutir (mesure du 2026-11-21,
    issue #27696).
    """
    entries: list[tuple[str, str]] = []
    for line in raw.splitlines():
        if line.startswith("worktree "):
            entries.append((line[len("worktree "):].strip(), ""))
        elif line.strip().startswith("branch ") and entries:
            path, _ref = entries[-1]
            entries[-1] = (path, line.strip()[len("branch "):])
    return entries


def main_hostage_findings(entries: list[tuple[str, str]],
                          principal: str | None) -> list[Check]:
    """``main`` detenu par un worktree qui n'est pas l'arbre principal = ``git checkout main`` echoue en silence.

    `principal` est l'arbre principal, deja resolu par l'organe (la resolution
    touche le disque : elle reste dans l'organe).
    """
    holder = None
    for path, ref in entries[1:]:
        if ref in ("refs/heads/main", "refs/heads/master"):
            holder = path

    count = len(entries)
    checks = []
    if holder:
        checks.append(
            Check(
                "main-otage",
                RED,
                f"'main' est detenu par le worktree secondaire {holder} — un "
                f"`git checkout main` dans l'arbre principal ECHOUE, et son message "
                f"se perd dans le bruit",
                f"lui faire quitter main (git -C {holder} checkout <branche>) ou, "
                f"s'il est propre et inutile, git worktree remove {holder}",
                {"holder": holder, "principal": principal},
            )
        )
    else:
        checks.append(
            Check("main-otage", GREEN, "main n'est detenu par aucun worktree secondaire")
        )

    if count > 40:
        lvl = RED if count > 80 else AMBER
        checks.append(
            Check(
                "worktrees",
                lvl,
                f"{count} worktrees enregistres — inflation. ATTENTION : ce compte ne dit "
                f"PAS qu'il y a quelque chose a purger (mesure du 18/09 : 59 enregistres, "
                f"removable=0, tous legitimement detenus). Seul le script tranche.",
                "python scripts/ci/prune_merged_worktrees.py  (puis --apply)",
                {"count": count},
            )
        )
    else:
        checks.append(Check("worktrees", GREEN, f"{count} worktrees", data={"count": count}))
    return checks


# ---------------------------------------------------------------------------
# Un ORGANE PLANIFIE : la vivacite de ses sources
# ---------------------------------------------------------------------------

@dataclass
class ScheduledOrganMesure:
    """Ce que l'organe a MESURE sur un organe planifie."""

    name: str
    interval: int
    now: float = 0.0
    installe: bool = False
    #: Le siege nomme par le lanceur, normalise (jamais lu par le module).
    siege: str | None = None
    siege_absent: bool = False
    #: L'AUTRE siege connu de l'organe, s'il existe (transition #34120) :
    #: le siege s'est deplace, il n'a pas disparu.
    siege_alternatif: str | None = None
    #: Les sources de vivacite : (libelle, chemin, mtime).
    sources: list[tuple[str, str, float]] = field(default_factory=list)
    #: Le chemin du log de lancement ("" s'il n'y en a pas).
    log: str = ""
    #: La queue du log de lancement, deja lue.
    lignes: list[str] = field(default_factory=list)


def scheduled_organ_findings(mesure: ScheduledOrganMesure) -> list[Check]:
    """Vivacite des organes planifies installes sur CETTE machine (#17748).

    Deux predicats, dans l'ordre ou la panne se produit : le siege que nomme le
    lanceur existe, puis le journal avance. Un organe non installe ici est GREEN :
    ce n'est pas une panne, c'est une autre machine.

    La vivacite se mesure sur la source LA PLUS RECENTE parmi celles que l'organe
    ecrit : son log de lancement ET son journal de travail (cf. ``JOURNAL_TRAVAIL``).
    Un tir long fige le log (sortie bufferisee cote enfant) sans arreter l'organe :
    exiger que le log bouge declare a tort un organe en plein travail.
    """
    label = f"organe-planifie:{mesure.name}"
    if not mesure.installe:
        return [Check(label, GREEN, "non installe sur cette machine")]
    if mesure.siege_absent:
        detail = (
            f"siege {mesure.siege} absent : la tache se declenche et meurt "
            f"avant d'ouvrir son journal"
        )
        if mesure.siege_alternatif:
            detail += (
                f" (l'autre siege connu {mesure.siege_alternatif} existe "
                f"encore : le siege a change, la tache planifiee doit etre "
                f"reinstallee)"
            )
        return [
            Check(
                label,
                RED,
                detail,
                f"git worktree add --detach {mesure.siege} origin/main",
                {
                    "repo": str(mesure.siege),
                    "siege_alternatif": str(mesure.siege_alternatif or ""),
                },
            )
        ]
    if not mesure.sources:
        return [Check(label, AMBER, "installe, mais aucun journal : jamais tourne ?",
                      data={"repo": str(mesure.siege)})]

    # Vivacite = la source LA PLUS RECENTE. L'organe n'est muet que si TOUTES
    # ses sources sont muettes : le log de lancement se fige pendant un tir
    # long (sortie bufferisee cote enfant), le journal de travail, lui,
    # avance a chaque verdict.
    sources = [(libelle, chemin, age_min(mesure.now, mtime))
               for libelle, chemin, mtime in mesure.sources]
    source_label, source_path, age = min(sources, key=lambda s: s[2])
    content_level, last_line, same = journal_verdict(mesure.lignes)
    excerpt = (last_line[:160] + "...") if len(last_line) > 160 else last_line
    # Les deux apports sont conservés : `main` lit desormais la
    # vivacite sur TOUTES les sources (log de lancement + journal de
    # travail), et la branche ajoute la detection d'une passe FIGEE --
    # le battement de coeur ecrit, la passe n'avance plus.
    pass_elapsed = pass_elapsed_s(last_line)
    data = {
        "age_min": age,
        "source": source_label,
        "source_path": str(source_path),
        "log": mesure.log,
        "last_line": last_line,
    }
    query = "schtasks /Query /TN CoursIA\\" + mesure.name + " /V /FO LIST  (Last Result, Task To Run)"
    if age > SILENT_INTERVALS * mesure.interval:
        return [
            Check(
                label,
                RED,
                f"journal muet depuis {age} min sur TOUTES ses sources "
                f"(intervalle nominal {mesure.interval} min)"
                + (f" -- derniere ligne : {excerpt}" if excerpt else ""),
                query,
                data,
            )
        ]
    if content_level == RED and pass_elapsed is not None:
        return [
            Check(
                label,
                RED,
                f"passe figee depuis {pass_elapsed} s ({pass_elapsed // 3600} h) -- "
                f"le battement de coeur continue d'ecrire mais la passe n'avance plus : {excerpt}",
                query,
                data,
            )
        ]
    if content_level == RED:
        repet = f" -- {same} tirs consecutifs identiques" if same >= _CONSECUTIVE_FAILURES else ""
        return [
            Check(label, RED, f"journal frais mais le dernier tir a echoue : {excerpt}{repet}",
                  query, data)
        ]
    if content_level == AMBER and pass_elapsed is not None:
        return [
            Check(
                label,
                AMBER,
                f"passe longue : {pass_elapsed} s ({pass_elapsed // 3600} h) "
                f"depuis le dernier battement de coeur : {excerpt}",
                query,
                data,
            )
        ]
    if content_level == AMBER:
        return [
            Check(label, AMBER, f"journal frais, meme echec repete {same} fois : {excerpt}",
                  query, data)
        ]
    return [
        Check(
            label,
            GREEN,
            f"journal ecrit il y a {age} min (source : {source_label})"
            + (f" -- derniere ligne : {excerpt}" if excerpt else ""),
            data=data,
        )
    ]


# ---------------------------------------------------------------------------
# Le VERROU DE LANE : une session par lane, VISIBLE
# ---------------------------------------------------------------------------
#
# Mesure du 2026-11-14 : sur myia-po-2027:CoursIA, une seconde session de la
# meme lane a pousse un commit sur la branche d'une PR pendant que la premiere
# y travaillait (`check_lane_claim.py` ne peut pas voir ce cas, #14323). Ce
# verrou rend le second processus VISIBLE, au debut du cycle.

#: Ce que l'organe doit ecrire apres le verdict du module.
RIEN = "RIEN"
ECRIRE_ENTREE = "ECRIRE_ENTREE"
REPRENDRE_RESIDUELLE = "REPRENDRE_RESIDUELLE"
#: Reprise d'un verrou dont le porteur a RENDU LA MAIN (passation etablie,
#: #33023) : meme geste que la session residuelle, meme ecriture, meme copie.
REPRENDRE_PASSATION = "REPRENDRE_PASSATION"
#: #33188 : le verrou d'une AUTRE session VIVANTE est une INFORMATION :
#: AMBER, sauvegarde, remplacement, poursuite (jamais un refus d'ecrire).
REPRENDRE_DOUBLE = "REPRENDRE_DOUBLE"


@dataclass
class LaneLockMesure:
    """Ce que l'organe a MESURE sur le verrou de lane."""

    lane: str
    mon_pid: int
    mon_nom: str = ""
    ma_session: str = ""
    #: L'entree du verrou pour CETTE lane (None s'il n'y en a pas).
    entree: dict | None = None
    #: Le vivant mesure sur le PID qui porte l'entree trouvee.
    autre_vivant: bool = False
    autre_creation: float | None = None
    #: Le nom d'image lu dans la table des processus ("" si illisible).
    nom_vivant: str = ""
    #: Le transcript du porteur est-il muet ?
    muette: bool = False
    silence_s: float | None = None
    #: La PASSATION du porteur est-elle etablie ? (#33023) — mesure par
    #: l'organe (module pur `session_hygiene_passation`), decidee ici.
    passation: bool = False
    #: Pourquoi la passation est (ou n'est pas) etablie.
    passation_raison: str = ""
    #: Le nom de la fiche de passation retenue ("" si aucune).
    passation_fiche: str = ""
    reprendre: bool = False
    #: Le verrou existe mais n'a pas pu etre lu.
    verrous_illisible: bool = False
    #: L'heure de creation du processus de CETTE session.
    mon_creation: float | None = None


def pid_reutilise(vivant: bool, creation: float | None, debut_proc) -> bool:
    """Vrai si le PID vit mais que CE processus a demarre a une autre heure.

    Numero reutilise : le PID vit mais CE processus a demarre a une autre
    heure que celui qui a pose le verrou -- le porteur est mort.
    """
    return (vivant and isinstance(creation, float) and isinstance(debut_proc, float)
            and abs(creation - debut_proc) > 1.0)


def noms_differents(nom_vivant: str, nom_porteur: str) -> bool:
    """Vrai si les deux noms d'image lus sont differents : le porteur est mort.

    Second discriminateur, #31193 : le nom d'image. Le verrou porte celui
    du porteur (`proc`), la table des processus lit celui du PID vivant
    meme quand le handle est refuse. Deux noms lus et differents = le
    porteur est mort. Un nom illisible d'un cote ou de l'autre ne prouve
    rien et laisse le ROUGE (fail-closed, regle « insondable n'est pas mort »).
    """
    return bool(nom_vivant) and bool(nom_porteur) and nom_vivant.lower() != nom_porteur.lower()


def porteur_vivant(mesure: LaneLockMesure) -> bool:
    """Vrai si le PORTEUR du verrou est un second processus VIVANT.

    L'organe et le module appellent la MEME fonction : l'un pour savoir s'il
    doit mesurer le transcript du porteur, l'autre pour le verdict. Ils ne
    peuvent pas diverger.
    """
    entree = mesure.entree if isinstance(mesure.entree, dict) else {}
    if not mesure.autre_vivant:
        return False
    if pid_reutilise(mesure.autre_vivant, mesure.autre_creation,
                     entree.get("debut_proc")):
        return False
    if noms_differents(mesure.nom_vivant, str(entree.get("proc") or "")):
        return False
    return True


def lane_lock_non_mesurable(lane: str) -> list[Check]:
    """Aucun processus de session dans la chaine des parents : mesure impossible.

    Fail-closed : sans ancetre de session, on ne sait pas QUI porte la
    lane. Ce n'est pas un vert, et on n'ecrit aucun verrou qui aurait
    l'air valide.
    """
    return [
        Check(
            "session-double",
            AMBER,
            "non mesurable : aucun processus de session (claude/node) dans la chaine "
            "des parents -- le verrou n'est PAS pose et aucune session concurrente "
            "n'a pu etre ecartee",
            "lancer l'organe depuis une session du harnais (claude visible dans la "
            "chaine des parents)",
            {"lane": lane, "mesurable": False},
        )
    ]


def lane_lock_sauvegarde_impossible(lane: str, autre_pid: int, sess_autre: str,
                                    heures: float,
                                    nom: str = "session-residuelle") -> list[Check]:
    """Sauvegarde impossible : rien n'est touche, ET la session CONTINUE.

    #33188 : ce constat n'est pas un refus.
    """
    return [
        Check(
            nom, AMBER,
            f"sauvegarde impossible : le verrou de la lane {lane} reste intact ; "
            f"la session continue (ce constat n'est pas un refus)",
            "retablir l'ecriture dans le dossier du verrou ; ce constat ne "
            "bloque aucune edition et ne supprime aucun cron",
            {"lane": lane, "autre_pid": autre_pid, "session": sess_autre,
             "silence_h": round(heures, 2), "reprise": False,
             "sauvegarde": "echec", "verrou_intact": True, "bloque": False},
        )
    ]


def lane_lock_findings(mesure: LaneLockMesure) -> tuple[list[Check], str]:
    """(constats, action) : le verdict du verrou de lane et ce qu'il faut ecrire.

    L'action dit à l'organe ce qui reste à faire : ne rien ecrire, poser son
    propre entree, ou reprendre le verrou d'une session residuelle.

    Deux sessions d'une meme lane sont indiscernables pour le protocole de
    claim (#14323). Depuis #33188, un doublon VIVANT est un constat **AMBER** :
    la session courante **sauvegarde** le verrou, le **remplace** et
    **continue**. Un doute de role ne fait jamais supprimer un cron. Robuste
    a un PID mort (reprise silencieuse) et, sous Windows, a la reutilisation
    du numero. Les entrees des AUTRES lanes sont preservees.
    """
    lane = mesure.lane
    entree = mesure.entree
    autre = entree.get("pid") if isinstance(entree, dict) else None

    if isinstance(autre, int) and autre > 0 and autre != mesure.mon_pid:
        if porteur_vivant(mesure):
            sess_autre = str(entree.get("session") or "").strip()
            # Le PID compare deja les porteurs ; la session le dit explicitement
            # quand les deux cotes la connaissent (deux sessions, deux IDs).
            double_session = (bool(sess_autre) and bool(mesure.ma_session)
                              and sess_autre != mesure.ma_session)
            nom_autre = f" ({entree.get('proc')})" if entree.get("proc") else ""
            marque = (
                f" -- la session enregistree '{sess_autre}' differe de la mienne "
                f"'{mesure.ma_session}'" if double_session else "")
            # #33023 : une session qui a RENDU LA MAIN laisse un `claude.exe`
            # vivant derriere elle (l'extension VS Code cree un processus par
            # conversation et ne tue pas les anciens). Le ROUGE « une SECONDE
            # session tourne » confondait alors un second pilote et une
            # conversation fermee. Quand la passation est PROUVEE (fiche
            # posterieure a la prise, portant l'ID de session du verrou,
            # aucune ecriture du porteur depuis), le verdict devient AMBER et
            # nomme : ce n'est plus un doublon, c'est une passation.
            # Sans option ecrite, le verrou du porteur reste intact.
            if mesure.passation:
                fiche = mesure.passation_fiche or "(fiche inconnue)"
                if mesure.reprendre:
                    return [
                        Check(
                            "session-passation",
                            AMBER,
                            f"verrou repris sur option explicite : la session "
                            f"'{sess_autre}' du processus {autre} a RENDU LA MAIN "
                            f"(fiche '{fiche}') -- le porteur residuel ne pilote pas "
                            f"la lane ; l'entree precedente est sauvegardee et "
                            f"remplacee par celle de cette session",
                            "publier la preuve de ce geste sur le dashboard de la lane "
                            "(fiche de passation + [HANDOVER] + cron supprime)",
                            {"lane": lane, "autre_pid": autre, "session": sess_autre,
                             "passation": True, "fiche": fiche, "reprise": True},
                        )
                    ], REPRENDRE_PASSATION
                return [
                    Check(
                        "session-passation",
                        AMBER,
                        f"le processus {autre}{nom_autre} (lane {lane}) est VIVANT mais "
                        f"sa session '{sess_autre}' a RENDU LA MAIN : {fiche} -- "
                        f"une session de reprise n'est pas un doublon",
                        "reprendre le verrou sur option explicite "
                        "(--reprendre-verrou) et publier la preuve de la passation sur "
                        "le dashboard de la lane ; ce verdict ne touche a aucun verrou "
                        "et n'arrete aucun processus",
                        {"lane": lane, "autre_pid": autre, "session": sess_autre,
                         "passation": True, "fiche": fiche},
                    )
                ], RIEN
            # #30898 : un processus VIVANT ne prouve pas qu'une session pilote
            # encore la lane. Si le transcript du porteur est muet depuis
            # plus de deux periodes du cron, le verrou designe une session
            # RESIDUELLE : la lane n'est pas pilotee, et le ROUGE « une
            # SECONDE session tourne » n'a pas d'issue. Le verdict devient
            # AMBER, nomme, avec le geste provisoire ECRIT (decision c0276).
            # Le verrou du porteur n'est PAS repris ni supprime : c'est la
            # session qui reprend qui pose le sien, apres preuve.
            if mesure.muette:
                heures = (mesure.silence_s or 0.0) / 3600.0
                if mesure.reprendre:
                    return [
                        Check(
                            "session-residuelle",
                            AMBER,
                            f"verrou repris sur option explicite : la session "
                            f"'{sess_autre}' du processus {autre} est muette depuis "
                            f"{heures:.1f} h (transcript non ecrit) -- le porteur "
                            f"residuel ne pilote pas la lane ; l'entree precedente "
                            f"est sauvegardee et remplacee par celle de cette session",
                            "publier la preuve de ce geste sur le dashboard de la lane "
                            "(transcript muet, un seul cron dans la session qui reprend)",
                            {"lane": lane, "autre_pid": autre, "session": sess_autre,
                             "silence_h": round(heures, 2), "reprise": True},
                        )
                    ], REPRENDRE_RESIDUELLE
                return [
                    Check(
                        "session-residuelle",
                        AMBER,
                        f"le processus {autre}{nom_autre} (lane {lane}, demarre "
                        f"{entree.get('debut') or '?'}) est VIVANT mais sa session "
                        f"'{sess_autre}' est MUETTE depuis {heures:.1f} h (transcript "
                        f"non ecrit) : le verrou designe une conversation VS Code "
                        f"abandonnee, pas un second pilote",
                        "geste provisoire (decision c0276) : prouver l'identite "
                        "(transcript muet sur au moins deux periodes du cron de la "
                        "lane, un seul cron dans la session qui reprend), puis "
                        "reprendre le verrou sur cette session ; ce verdict n'edite "
                        "rien tout seul et ne supprime aucun verrou",
                        {"lane": lane, "autre_pid": autre, "session": sess_autre,
                         "silence_h": round(heures, 2)},
                    )
                ], RIEN
            # #33188 : le verrou d'une autre session est une INFORMATION :
            # AMBER, sauvegarde, remplacement, poursuite. Un doute de role
            # ne fait JAMAIS supprimer un cron.
            return [
                Check(
                    "session-double", AMBER,
                    f"le processus {autre}{nom_autre} (lane {lane}, demarre "
                    f"{entree.get('debut') or '?'}) est VIVANT : une AUTRE session "
                    f"est enregistree sous cette lane{marque} -- information, "
                    f"pas un blocage",
                    "la session courante sauvegarde le verrou (copie "
                    ".bak-<stamp>), le remplace et continue ; le doublon se "
                    "traite par coordination (CronList dans la session qui le "
                    "porte) ; ce constat n'arrete aucune edition et ne "
                    "supprime aucun cron",
                    {"lane": lane, "autre_pid": autre, "session": sess_autre,
                     "prise": True, "bloque": False},
                )
            ], REPRENDRE_DOUBLE
        # Le porteur est mort (PID reuse, ou nom d'image different) : le
        # verrou est repris silencieusement, comme avant.
        raison = ""
        if pid_reutilise(mesure.autre_vivant, mesure.autre_creation,
                         entree.get("debut_proc")):
            raison = " (son numero a ete reutilise par un autre processus)"
        elif noms_differents(mesure.nom_vivant, str(entree.get("proc") or "")):
            raison = (f" (son numero {autre} est porte par {mesure.nom_vivant}, pas par "
                      f"{entree.get('proc') or ''} ; heure de creation illisible)")
        return [
            Check(
                "session-double",
                GREEN,
                f"verrou repris : le processus precedent ({autre}) est mort" + raison,
                data={"lane": lane, "reprise": True},
            )
        ], ECRIRE_ENTREE

    if isinstance(entree, dict) and autre == mesure.mon_pid:
        # Meme numero : verifier que c'est bien le MEME processus (un PID de
        # session recycle par un autre harnais est un porteur mort).
        debut_proc = entree.get("debut_proc")
        recycle = (isinstance(mesure.mon_creation, float) and isinstance(debut_proc, float)
                   and abs(mesure.mon_creation - debut_proc) > 1.0)
        if not recycle:
            return [
                Check(
                    "session-double", GREEN,
                    f"verrou deja pose par ce processus (meme session, pid {mesure.mon_pid}"
                    f"{', ' + mesure.mon_nom if mesure.mon_nom else ''})",
                    data={"lane": lane, "pid": mesure.mon_pid, "proc": mesure.mon_nom})
            ], RIEN
        return [
            Check(
                "session-double", GREEN,
                f"verrou repris : le numero {mesure.mon_pid} a ete reutilise par un autre processus",
                data={"lane": lane, "reprise": True},
            )
        ], ECRIRE_ENTREE

    detail = (f"verrou de lane pose (pid {mesure.mon_pid}"
              f"{', ' + mesure.mon_nom if mesure.mon_nom else ''})")
    if mesure.verrous_illisible:
        detail = f"verrou illisible, remplace -- {detail}"
    return [
        Check("session-double", GREEN, detail,
              data={"lane": lane, "pid": mesure.mon_pid, "proc": mesure.mon_nom})
    ], ECRIRE_ENTREE
