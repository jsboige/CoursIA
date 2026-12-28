#!/usr/bin/env python3
"""Le coeur de decision de la PUBLICATION du registre, en fonctions PURES.

`scripts/coordination/ledger/debt_ledger.py` garde ce qui parle au monde -- le
depot git, le disque, l'horloge. Ce module garde ce qui se DECIDE : le texte
publie (l'ajout seul), le message du commit, les deux invariants que la
publication verifie AVANT de pousser (le PERIMETRE du commit, l'AJOUT
SEUL), la discrimination du refus de poussee (rejouable ou fatal) et la
verification du ref distant apres la poussee.

Chaque fonction ici est une fonction de ses arguments : ni reseau, ni disque,
ni horloge implicite, sans `sys.exit` et sans ecriture. Un test les appelle
sur des donnees enregistrees, une par une.

CE QUE LA PUBLICATION DECIDE NE CHANGE PAS : le commit publie ne touche que
le fichier de la machine, aucune ligne du parent ne disparait, un refus de
CONTENU se rejoue et un refus FATAL ne se rejoue pas, et une poussee qui
atterrit autre chose que le commit fabrique est refusee. Ce module ne pose
aucune politique nouvelle : il nomme les decisions que la commande prenait
deja, pour qu'elles soient testables une par une.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

# ---------------------------------------------------------------------------
# 1. LE TEXTE PUBLIE -- l'ajout seul
# ---------------------------------------------------------------------------


def published_text(base_text: str, lines: Sequence[str]) -> str:
    """Le fichier publie : le texte deja publie, puis les lignes nouvelles.

    L'ajout est SEUL : le texte distant est recopie tel quel, et les lignes
    nouvelles sont appendues dans l'ordre recu. Le texte distant se
    termine par un retour a la ligne -- sans quoi la premiere ligne
    nouvelle serait concatenee a la derniere ligne publiee, et le fichier
    porterait une ligne que personne ne peut lire.
    """
    text = base_text
    if text and not text.endswith("\n"):
        text += "\n"
    return text + "".join(line + "\n" for line in lines)


# ---------------------------------------------------------------------------
# 2. LE WORKTREE -- l'index de la branche, ou un index vide
# ---------------------------------------------------------------------------


def worktree_base(base_sha: str | None) -> str:
    """La revision que le worktree temporaire separe.

    La tete EPINGLEE de la branche quand elle existe ; sinon la HEAD du
    depot principal -- le point de depart d'une branche qui n'a pas encore
    de tete. L'index est alors vide : la branche nee ne porte que les
    fichiers du ledger.
    """
    return base_sha if base_sha is not None else "HEAD"


def index_arguments(base_sha: str | None) -> list[str]:
    """L'index du worktree : l'arbre de la branche, ou un index VIDE.

    L'index est pose SANS extraction : le commit ne peut ni perdre les
    fichiers des autres machines, ni embarquer le contenu du depot
    principal.
    """
    if base_sha is not None:
        return ["read-tree", base_sha]
    return ["read-tree", "--empty"]


# ---------------------------------------------------------------------------
# 3. LE COMMIT -- ce qu'il porte et de quoi il descend
# ---------------------------------------------------------------------------


def commit_message(ledger: str, canonical: str, count: int) -> str:
    """Le message du commit : ce qu'il publie, et depuis quelle machine."""
    return f"{ledger}: publish {count} observation(s) from {canonical}"


def commit_arguments(
    tree: str,
    ledger: str,
    canonical: str,
    count: int,
    base_sha: str | None,
) -> list[str]:
    """Les arguments du commit fabrique en PLUMBING.

    Le parent est choisi EXPLICITEMENT : `base_sha` est la tete EPINGLEE de
    la branche, jamais le ref relu a cet instant -- relire le ref entre la
    fabrication de l'arbre et celle du commit laissait un autre publieur
    deplacer la branche, et le commit recevait pour parent une tete qu'il ne
    portait pas. Sans parent, le commit est une RACINE : le cas de la
    branche nee.
    """
    arguments = ["commit-tree", tree, "-m", commit_message(ledger, canonical, count)]
    if base_sha is not None:
        arguments += ["-p", base_sha]
    return arguments


# ---------------------------------------------------------------------------
# 4. L'INVARIANT DE PERIMETRE -- le commit ne touche que SON fichier
# ---------------------------------------------------------------------------


def touched_paths(diff_output: str) -> list[str]:
    """Les chemins que le commit fabrique touche, dans l'ordre de git."""
    return [line.strip() for line in diff_output.splitlines() if line.strip()]


def scope_violation(touched: Sequence[str], rel: str, sha: str) -> str | None:
    """Le commit touche-t-il SEUL le fichier de la machine ?

    `None` quand le perimetre est respecte ; sinon le motif du refus. Le
    sha est nomme : l'operateur voit OUV est le commit (il peut l'inspecter)
    au lieu d'apprendre qu'une entree a disparu.
    """
    if list(touched) == [rel]:
        return None
    return (
        f"commit {sha} publie sur {list(touched)} au lieu de {rel} seule ; "
        "rien n'a ete pousse, le worktree temporaire a ete supprime"
    )


# ---------------------------------------------------------------------------
# 5. L'INVARIANT D'AJOUT SEUL -- aucune ligne du parent ne disparait
# ---------------------------------------------------------------------------


def wanted_ids(observations: Sequence[Mapping[str, Any]]) -> set[str]:
    """Les identifiants que la publication doit porter sur la branche."""
    return {str(observation["observation_id"]) for observation in observations}


def loss_report(
    parent_ids: Sequence[str],
    new_ids: Sequence[str],
    wanted: Sequence[str],
    sha: str,
    rel: str,
) -> str | None:
    """Le commit fabrique a-t-il perdu une ligne du parent, ou oublie-t-il
    une observation a publier ?

    `None` quand l'ajout seul est respecte ; sinon le motif du refus. La
    mesure porte sur le commit FABRIQUE, pas sur ce qu'on croit avoir lu :
    l'identifiant disparu du parent et l'observation absente du nouveau
    fichier sont nommes ensemble.
    """
    lost = sorted(set(parent_ids) - set(new_ids))
    absent = sorted(set(wanted) - set(new_ids))
    if not lost and not absent:
        return None
    return (
        f"commit {sha} sur {rel} : identifiants du parent perdus "
        f"{lost or '(aucun)'}, observations a publier absentes "
        f"{absent or '(aucune)'} ; rien n'a ete pousse, le spool est intact"
    )


# ---------------------------------------------------------------------------
# 6. LE REFUS DE POUSSEE -- rejouable, ou fatal
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class PushRefusal:
    """Ce que le refus de poussee autorise : un rejeu, ou rien.

    `retryable` dit si l'appelant a droit a UN rejeu. Un refus de CONTENU
    (la tete distante a bouge) se rejoue ; un refus FATAL du transport ou
    des identifiants ne se rejoue JAMAIS : le message « concurrence » et son
    remede « relancer » y sont faux, et la fenetre GPU resterait fermee pour
    une cause qui ne se repare qu'en fournissant des identifiants.
    """

    retryable: bool
    reason: str


def push_refusal(
    returncode: int,
    remote: str,
    branch: str,
    reason: str,
) -> PushRefusal:
    """Le refus de poussee, par son CODE DE SORTIE (jamais par son texte).

    Le texte de stderr est LOCALISE : il distingue « ref absent » de
    « reseau coupe » par une phrase, pas par un code, et un siege
    francophone n'y verrait pas les chaines anglaises. Le code de sortie
    distingue, lui, le refus de contenu du refus fatal.
    """
    if returncode == 1:
        return PushRefusal(retryable=True, reason="")
    return PushRefusal(
        retryable=False,
        reason=(
            f"push {remote}/{branch} echoue (rc={returncode}) : {reason} ; "
            "ce refus n'est PAS une concurrence -- un rejeu ne le reparera "
            "pas. Verifier l'identite git du depot PRIVE (jeton exporte "
            "dans l'environnement du processus) ; rien n'a ete pousse, le "
            "spool est intact"
        ),
    )


# ---------------------------------------------------------------------------
# 7. LA VERIFICATION APRES POUSSEE -- le ref distant porte NOTRE commit
# ---------------------------------------------------------------------------


def remote_sha(ls_remote_output: str) -> str:
    """Le sha que porte le ref distant, tel que `ls-remote` le rend."""
    parts = ls_remote_output.split()
    return parts[0].strip() if parts else ""


def ls_remote_failure(remote: str, reason: str, sha: str) -> str:
    """La verification du ref distant a echoue : le motif du refus.

    La poussee a pu ATTERRIR : le refus le dit, pour que le rejeu soit
    tente -- et pour que le rejeu DRAINE l'observation si elle est deja sur
    la branche.
    """
    return (
        f"ls-remote {remote} : {reason} (poussee vers {sha}) ; "
        "la poussee a pu ATTERRIR : relancer publish --git --emit "
        "-- si l'observation est deja sur la branche, ce second essai "
        "la DRAINE (published=false n'est pas une perte)"
    )


def verification_failure(remote_sha_value: str, sha: str) -> str | None:
    """Le ref distant porte-t-il NOTRE sha ?

    `None` quand la poussee a bien porte le commit fabrique ; sinon le
    motif du refus. Un push « reussi » qui publierait autre chose est un
    echec SILENCIEUX du point de vue de l'etat de la flotte -- il est donc
    refuse ici, explicitement.
    """
    if remote_sha_value == sha:
        return None
    return (
        f"le ref distant porte {remote_sha_value!r} et non {sha!r} "
        "(la poussee a publie autre chose que l'observation) ; "
        "relancer publish --git --emit"
    )


# ---------------------------------------------------------------------------
# 8. LA CIBLE DE POUSSEE -- le sha fabrique, jamais la HEAD
# ---------------------------------------------------------------------------


def push_reference(sha: str, branch: str) -> str:
    """La reference poussee : le SHA FABRIQUE, jamais `HEAD`.

    Le commit fabrique en plumbing ne deplace PAS la HEAD du worktree :
    pousser `HEAD` designerait encore la tete du depot principal, et la
    poussee aurait publie autre chose que ce que l'on vient de fabriquer.
    """
    return f"{sha}:refs/heads/{branch}"
