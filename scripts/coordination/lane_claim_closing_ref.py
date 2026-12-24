"""Le verrou `LOCKED (v2)` d'une livraison MERGEE exige une reference de FERMETURE.

Defaut mesure le 23/12/2026 (siege myia-ai-01, issue #24883) : la lane
`myia-po-2026:CoursIA` avait livre la rangee po-2026 du releve par la PR
#33867, MERGEE, dont le body se termine par `See #24883` -- une reference
FAIBLE. L'organe lisait ce MERGE comme une resolution : verdict
`LOCKED (v2)` (« the issue is resolved on main »), et la lane
`myia-po-2025:CoursIA`, seule habilitee a mesurer la rangee qui manque,
restait bloquee sur le meme fichier alors que l'issue est encore OUVERTE.

Regle : une PR mergee ne verrouille l'issue que si son body porte une
reference de fermeture vers elle -- `Closes #N` / `Fixes #N` / `Resolves #N`
(la meme grammaire que `check_lane_claim._STRONG_DELIVERY_REF_RE`, un seul
predicat ici plutot qu'un import circulaire). Une reference faible
(`See #N`, `Part of #N`, `#N` nu, une mention en prose) decrit une TRANCHE
PARTIELLE : a la fusion, le marqueur `[DELIVERED]` libere la lane
(action `"close"`, aucun `locked` pose). C'est la semantique v2 de #22445
(livrer une tranche avec `paths:` ne referme pas l'umbrella), etendue aux
references faibles -- la clause `paths:` n'atteste pas a elle seule une
resolution.

Posture fail-CLOSED (#13336) : un body ILLISIBLE n'est PAS un body sans
reference. Tant qu'on ne l'a pas lu, on ne peut pas affirmer qu'il ne
porte pas `Closes #N` ; liberer le verrou sur cette ignorance rendrait
l'issue prenable alors que la livraison la ferme peut-etre. La lecture du
body est donc obligatoire sur le chemin MERGE, et son echec conserve
`"open_locked"` (comportement d'avant #24883), la cause restant nommee dans
`ev["pr_state_error"]`. Ce qui est fail-OPEN, c'est l'ABSENCE de reference
apres une lecture REUSSIE -- exactement le but du correctif.

Le module ne depend d'aucun module du depot. La lecture du body vit dans
l'organe : meme appel `gh pr view --json state,mergedAt,body` que l'etat
(#24883, seau de lecture #17437, aucun appel en plus) ; le prefetch groupe
et l'instantane versent aussi le body dans `_PR_BODY_CACHE`. Le body arrive
avec l'etat dans le meme appel ; sa reference de fermeture n'est evaluee que
pour une PR MERGEE.
"""
from __future__ import annotations

import re
from typing import Any

#: ``pr_ref`` -> body de la PR ; ``None`` pour une PR dont le body est
#: illisible. La presence de la CLE vaut « la lecture a abouti » : une PR
#: absente de la map est non lue (fail-CLOSED), jamais « body vide ».
PrBodies = dict[int, str | None]

#: Cache de processus des bodies (succes ET echecs), partage avec l'organe :
#: il y verse le prefetch groupe, la lecture unitaire et l'instantane.
_PR_BODY_CACHE: PrBodies = {}

# Verbe de fermeture immediatement devant le numero, meme ligne : forme
# identique a `_STRONG_DELIVERY_REF_RE` de l'organe (cf docstring de module).
CLOSING_REF_RE = re.compile(
    r"(?i)\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)[ \t]+#(\d+)\b"
)


def pr_closes_issue(body: str | None, issue_number: int | None) -> bool:
    """Vrai si le body ferme l'issue `issue_number` par reference forte.

    `None` (body illisible) et un numero d'issue inconnu rendent Faux :
    dans les deux cas, rien ne prouve la fermeture.
    """
    if body is None or not isinstance(issue_number, int):
        return False
    for match in CLOSING_REF_RE.finditer(body):
        if int(match.group(1)) == issue_number:
            return True
    return False


def resolve_merged_delivery(
    ev: Any,
    pr_ref: int,
    issue_number: int | None,
    pr_bodies: PrBodies | None,
) -> str:
    """Action d'un `[DELIVERED]` dont la PR est MERGEE.

    Rend `"open_locked"` si le body ferme l'issue ou s'il n'a pas pu etre
    lu, `"close"` si un body lu ne porte qu'une reference faible. Attache
    `ev["pr_body_read"]` (la lecture a-t-elle abouti) et, le cas echeant,
    `ev["pr_state_error"]` (la cause d'un verrou conserve faute de lecture).
    """
    ev["pr_body_read"] = False
    if pr_bodies is not None:
        if pr_ref not in pr_bodies:
            # Map injectee sans cette PR : lecture IMPOSSIBLE (meme contrat
            # que `pr_states`, fail-CLOSED) -- on ne libere pas le verrou.
            ev["pr_state_error"] = (
                f"body de la PR #{pr_ref} non fourni dans pr_bodies ; "
                "reference de fermeture non mesuree, verrou conserve")
            return "open_locked"
        body = pr_bodies[pr_ref]
    else:
        body = _PR_BODY_CACHE.get(pr_ref)
    if body is None:
        ev["pr_state_error"] = (
            f"body de la PR #{pr_ref} illisible ; verrou conserve "
            "(fail-CLOSED #13336)")
        return "open_locked"
    ev["pr_body_read"] = True
    if pr_closes_issue(body, issue_number):
        return "open_locked"
    # Tranche partielle : reference faible, ou aucune reference a l'issue.
    return "close"
