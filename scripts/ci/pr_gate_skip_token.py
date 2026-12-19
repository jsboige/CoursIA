#!/usr/bin/env python3
"""Detection du marqueur de saut de CI dans le message du commit de tete.

GitHub ne cree **aucun workflow** lorsqu'un commit porte un marqueur de saut
de CI -- et la regle porte sur le **message complet**, sujet *et* corps.

Mesure du 2026-12-17 (PR #32498, issue #32688) : le marqueur cite en clair
dans la **prose du corps** du message de tete a eteint les 16 runs
`pull_request` de la PR (aucun workflow cree, aucun check-run). Apres un
amend du **message seul** -- diff du code identique, `git diff` vide -- les 16
runs sont reapparus au push suivant. La tete precedente de la meme branche,
dont le message ne portait pas le marqueur, avait bien declenche ses 16 runs :
la seule variable etait le message.

Ce module est **pur** : il lit une chaine et rend une reponse. Aucun appel
reseau, aucune lecture de fichier, aucune decision. Les deux organes qui ont
a nommer la cause l'importent :

- `scripts/pr_gate.py` (canary de la regle 8) : le verdict de la plate-forme
  qui n'a rien livre nomme la cause quand elle ESTABLIE par la lecture du
  message ;
- `scripts/ci/pr_gate_missing.py` (diagnostic des causes d'un `PR gate`
  absent) : la cause `skip_ci` est reconnue dans le corps aussi.

Garde-fou : le marqueur reste **autorise sur `main`** (les atterrissages
`... on main [skip ci]` du depot en dependent). Ce module ne juge que le
message d'une tete de PR ; il ne dit rien des messages de `main`.
"""

from __future__ import annotations

# Les marqueurs reconnus par GitHub (documentation Actions) ; la comparaison
# est insensible a la casse.
SKIP_TOKENS: tuple[str, ...] = (
    "[skip ci]",
    "[ci skip]",
    "[no ci]",
    "[skip actions]",
    "[actions skip]",
)

# Positions possibles du marqueur dans le message.
SUBJECT = "sujet"
BODY = "corps"


def split_message(message: str) -> tuple[str, str]:
    """Renvoie ``(sujet, corps)`` -- le corps est tout ce qui suit la 1re ligne.

    Une chaine vide rend ``("", "")`` : aucune position n'est inventee.
    """
    text = message or ""
    lines = text.split("\n")
    subject = lines[0].strip()
    body = "\n".join(lines[1:]).strip()
    return subject, body


def find_skip_token(message: str) -> str | None:
    """Le marqueur present dans le message, ou ``None``.

    Comparaison insensible a la casse : GitHub reconnait ``[SKIP CI]`` comme
    ``[skip ci]``.
    """
    if not message:
        return None
    lowered = message.lower()
    for token in SKIP_TOKENS:
        if token in lowered:
            return token
    return None


def locate_skip_token(message: str) -> tuple[str, str] | None:
    """``(marqueur, position)`` -- position dans {sujet, corps} ; ``None`` si absent.

    Le sujet est teste d'abord : un marqueur dans les deux positions se
    rapporte au sujet (la position la plus visible pour le lecteur).
    """
    token = find_skip_token(message)
    if token is None:
        return None
    subject, body = split_message(message)
    if token in subject.lower():
        return token, SUBJECT
    return token, BODY


def cause_detail(message: str) -> str | None:
    """Phrase de cause -- ``None`` quand le message ne porte aucun marqueur.

    La phrase nomme le marqueur et sa position ; elle ne pretend rien d'autre
    que ce que la lecture etablit.
    """
    found = locate_skip_token(message)
    if found is None:
        return None
    token, position = found
    return (
        f"le message de tete ({position}) porte le marqueur de saut de CI {token} : "
        "GitHub n'a cree aucun workflow pour cette tete"
    )


def verdict_note(message: str) -> str:
    """Phrase a coudre au verdict d'un organe ; chaine vide si la cause n'est pas etablie.

    Le texte reste un **complement** : il ne change ni le code de sortie ni la
    semantique PASS/FAIL de l'organe qui l'appelle.
    """
    detail = cause_detail(message)
    if detail is None:
        return ""
    return (
        " -- CAUSE ETABLIE : "
        + detail
        + " ; le remede est un amend du message (aucun changement de code), "
          "puis un push : les workflows repartent au push suivant."
    )
