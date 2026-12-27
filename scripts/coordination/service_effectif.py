"""Le service effectif d'une PR : ce qui fait qu'elle avance une issue.

Canon unique du tapis (#29540, tranche T1). Neuf versions du tirage ont tour a
tour compte comme « service » un commit cite, un claim, une sous-issue creee, un
marqueur `[DELIVERED]` ou une reference de timeline. Le mainteneur a tranche le
2026-11-18 : **« le seul vrai marqueur, c'est la PR »**, et plus precisement une
**PR effective** -- celle qui porte `#N` dans son titre, une reference fermante
(`Closes`/`Fixes`/`Resolves`/`Part of #N`) dans son corps, ou un lien de
fermeture GitHub (`closingIssuesReferences`).

Une simple mention (`voir #12345`, `See #12345`) n'est **jamais** une cible :
elle nomme une issue sans la servir. `See #N` est la forme sure d'une livraison
partielle (`git-workflow.md`) -- celle qui ne ferme pas l'issue -- et la
compter comme un service rajeunirait l'issue sans rien lui avoir livre (cas
limite mesure le 30/11 : 53 des 943 PR fusionnees depuis le 23/11 ; question
G7 de l'analyse, encore ouverte). Les quatre autres lectures du depot
(`belt_queues.pr_issue_refs`, `measure_consolidation_density.issue_refs`,
`tapis_occupation.refs_legitimes`, `tapis_rapide._prs_par_issue`) divergent de
ce canon sur au moins un point ; elles gardent leur sens propre tant que leur
tranche ne les a pas reunies, mais aucune ne definit le service du tapis.

Le module porte l'ecriture ET la lecture du cache des PR effectives
(``{issue: [date de fusion, numero de PR]}``) : deux ecritures faites ailleurs
sur deux definitions d'une cible feraient deux verites.

Propagation fille vers parent : une PR qui avance une fille avance son parent
(mandat du 19/11), et seulement lui. Le parent est **fourni** par l'appelant
(``parents`` : numero de la fille -> parent ou ``None``) : ce module ne lit ni
issue ni reseau, il ne connait que la PR et la table qu'on lui donne. Un parent
absent de la table (fille fermee, parent non ouvert) ne propage rien -- un
inconnu ne vaut pas une avancee.
"""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence

# `#N` du titre : la convention des lanes est `Type(scope,#N): ...`.
TITRE_RE = re.compile(r"#(\d{2,6})\b")
# Reference FERMANTE du corps. `Part of` n'est pas lue par GitHub comme une
# fermeture, mais elle nomme l'issue que la PR sert : le mandat la compte.
# La borne gauche n'est pas `\b` : `\b` tombe apres un tiret, si bien que
# « fail-CLOSED #10958 » (corps des PR #22457, #23722 et #21465, ou il decrit
# le comportement fail-closed de l'issue, pas un service) se lisait comme une
# fermeture et rangeait une avance sur une issue que la PR ne sert pas -- de
# fait, `historique.json` portait `10958 -> [... 23722]`. Un mot-cle colle a un
# tiret est un mot compose, pas la forme fermante.
CORPS_RE = re.compile(
    r"(?i)(?<![\w-])(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?|part\s+of)\b\s*:?\s*#(\d{2,6})\b")


def cibles_de_pr(pr: Mapping) -> set[int]:
    """Les issues qu'une PR vise : `#N` du titre, reference fermante du corps,
    liens de fermeture GitHub. La PR elle-meme n'est jamais sa propre cible."""
    out = {int(m) for m in TITRE_RE.findall(pr.get("title") or "")}
    out |= {int(m) for m in CORPS_RE.findall(pr.get("body") or "")}
    liens = pr.get("closingIssuesReferences") or []
    if isinstance(liens, dict):
        liens = liens.get("nodes") or []
    for nd in liens:
        numero = _numero_lu(nd)
        if numero is not None:
            out.add(numero)
    out.discard(pr.get("number"))
    return out


def _numero_lu(nd: object) -> int | None:
    """Le numero d'un noeud de lien de fermeture, ou ``None``. Un noeud absent,
    sans numero ou illisible n'est pas une cible : le canon ne leve pas sur une
    donnee qu'il ne comprend pas, il ne la compte pas."""
    if not isinstance(nd, dict):
        return None
    numero = nd.get("number")
    if isinstance(numero, bool):
        return None
    if isinstance(numero, int):
        return numero
    if isinstance(numero, str) and numero.isdigit():
        return int(numero)
    return None


def entree_lue(valeur: object) -> Sequence | None:
    """Une entree du cache BIEN FORME, ou ``None``.

    Le cache est ``{issue: [date de fusion, numero de PR]}`` : une sequence de
    deux elements au moins, la date en texte ISO et le numero convertible en
    entier. La doctrine du module -- ne pas lever sur une donnee qu'il ne
    comprend pas -- ne valait que pour ``closingIssuesReferences``
    (``_numero_lu``) ; la revue de la tranche T1 (#29540) a mesure qu'elle
    manquait au cache : une entree ``dict`` a la place d'une liste faisait
    lever ``KeyError: 0`` dans ``noter`` et dans le bilan de couverture.
    ``ecrire_historique`` n'ecrit que des listes, mais ``lire_historique``
    relit un fichier qu'il n'a pas ecrit.

    Une entree illisible se lit donc comme ABSENTE : on ne sait pas ce qu'elle
    dit, ce qui n'est pas la meme chose qu'une entree disant « aucune
    avancee ». L'appelant retombe sur son propre defaut (attente depuis la
    creation), sans exception.
    """
    if isinstance(valeur, (str, bytes)) or not isinstance(valeur, Sequence):
        return None
    if len(valeur) < 2 or not isinstance(valeur[0], str) or not valeur[0]:
        return None
    try:
        int(valeur[1])
    except (TypeError, ValueError):
        return None
    return valeur


def noter(par_issue: dict[int, list], pr: Mapping) -> set[int]:
    """Range une PR dans le cache : pour chaque issue visee, la fusion la plus
    recente gagne. Rend les cibles enregistrees -- vide pour une PR non
    fusionnee, qu'un claim, un marqueur ou une reference ne remplace jamais.
    """
    quand = pr.get("mergedAt")
    if not quand:
        return set()
    cibles = cibles_de_pr(pr)
    for numero in cibles:
        avant = entree_lue(par_issue.get(numero))
        if avant is None or quand > avant[0]:
            par_issue[numero] = [quand, int(pr["number"])]
    return cibles


def derniere_fusion(numero: int, par_issue: Mapping[int, Sequence],
                    parents: Mapping[int, int | None] | None = None
                    ) -> Sequence | None:
    """La derniere fusion qui a avance ``numero`` : la sienne, ou celle d'une
    de ses filles (mandat du 19/11 -- « Si une issue hub recoit dans une issue
    enfant une PR, ca compte egalement »), et seulement elles.

    ``par_issue`` est le cache tenu par :func:`noter`. La propagation monte
    d'UN niveau : une petite-fille n'avance pas son grand-parent -- la parente
    indirecte se lit sur la chaine des filles ouvertes, pas par remontee
    recursive dans un passe inconnu.
    """
    entree = entree_lue(par_issue.get(numero))
    if not parents:
        return entree
    for fille, parent in parents.items():
        if parent != numero:
            continue
        autre = entree_lue(par_issue.get(fille))
        if autre and (not entree or autre[0] > entree[0]):
            entree = autre
    return entree


def attente(issue: Mapping, par_issue: Mapping[int, Sequence],
            parents: Mapping[int, int | None] | None = None
            ) -> tuple[str, int | None]:
    """Depuis quand l'issue attend, et la PR effective qui fixe cette date.

    Sans PR effective -- la sienne ou celle d'une fille -- l'attente part de la
    creation : une issue jamais servie vieillit comme les autres (mandat du
    16/11 : les recentes ne reçoivent pas plus de visites que les anciennes ;
    S2 : aucune bande prioritaire « jamais servie »).
    """
    cree = issue.get("createdAt") or ""
    entree = derniere_fusion(int(issue["number"]), par_issue, parents)
    if entree and entree[0] >= cree:
        return entree[0], int(entree[1])
    return cree, None
