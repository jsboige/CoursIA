#!/usr/bin/env python3
"""COUCHE DES CAUSES du detecteur de `PR gate` absent (#32688).

Ce module regroupe la PRESCRIPTION -- nommer la cause mesuree d'un `PR gate`
absent et le remede qui lui correspond -- dans une couche **pure** : elle lit
des DONNEES (les mesures nommees par le contrat du driver) et rend une
decision. Aucun reseau, aucune horloge, aucun disque, aucun journal.

Ce qui reste dans l'organe (`scripts/ci/pr_gate_missing.py`) : la lecture des
PRs, le classement du rollup, l'ecriture des libelles et des commentaires.

La separation suit la meme ligne que les tranches T7 de #26364 pour la porte
de fusion : une couche de decision pure, testee seule, qui ne rend aucun code
de sortie a la ligne de commande.

Cause et remede restent ceux du design-gate #14477 : la prescription est
fonction de la cause MESUREE, jamais un texte unique. #32688 complete la cause
`skip_ci` -- le marqueur de saut de CI agit sur le MESSAGE complet du commit
de tete (sujet **et** corps), mesure du 2026-12-17 sur la PR #32498 : 0 run
`pull_request` cree avec le marqueur cite dans le corps du message, 16 runs
apres un amend du message seul, a diff de code identique.
"""

from __future__ import annotations

# Libelles, marqueurs et textes de remede : pr_gate_missing_texts.py. Un
# module importe ici doit etre liste dans le sparse-checkout du balayage
# horaire (pr-gate-stale-sweep.yml) : oublier cette ligne arrete la jambe
# gate-absent sur un ImportError, lu comme un simple warning.
from pr_gate_missing_texts import (  # noqa: E402
    BOT_LOGINS, REMEDIATION_BOT, REMEDIATION_CONFLICT, REMEDIATION_RETARGET,
    REMEDIATION_SKIP_CI, REMEDIATION_UNKNOWN)

# #32688 : la detection du marqueur de saut de CI -- sujet OU corps du message
# de tete -- est elle-meme pure et vit dans un module voisin.
from pr_gate_skip_token import locate_skip_token  # noqa: E402


def is_bot_author(login: object) -> bool:
    """L'auteur est-il le bot du depot, quelle que soit l'orthographe rendue ?

    Point de comparaison UNIQUE : les deux sites (`classify`, verdict
    `bot_missing`, et `prescribe`, cause `bot`) l'appellent, donc une
    quatrieme orthographe ne peut pas n'en corriger qu'un seul.
    """
    return (login or "") in BOT_LOGINS


def head_subject(pr: dict) -> str:
    """Sujet du commit de tete (champ ``head_subject``, fourni par le driver)."""
    return (pr.get("head_subject") or "").strip()


def head_body(pr: dict) -> str:
    """Corps du commit de tete (champ ``head_body``, fourni par le driver)."""
    return (pr.get("head_body") or "").strip()


def head_message(pr: dict) -> str:
    """Message complet du commit de tete : sujet + corps (#32688).

    GitHub applique le marqueur de saut de CI au MESSAGE complet : un
    marqueur cite dans le corps eteint les workflows de la PR aussi (mesure
    du 2026-12-17, PR #32498). Chercher le sujet seul laissait la cause
    invisible.
    """
    subject = head_subject(pr)
    body = head_body(pr)
    return subject + "\n" + body if body else subject


def prescribe(pr: dict) -> tuple[str, str]:
    """Prescrire le remede par cause -- design-gate #14477.

    Entrees mesurees par le driver (noms du contrat, valeur lue jamais
    supposee : ``mergeable_state``, ``base_changed_at`` (horodatage du dernier
    evenement ``base_ref_changed``, None si jamais), ``last_pr_run_at``
    (horodatage du dernier run ``pull_request`` du workflow PR gate sur la
    tete, None si aucun), ``head_subject``, ``head_body``, ``author_login``).

    Ordre impose par #14477 (le dirty domine : il supprime TOUT run
    ``pull_request``, meme apres re-push -- mesure sur #14220 ; les causes
    suivantes agissent ensuite) :

        conflict  -> ``mergeable_state == "dirty"`` : remede = resoudre le
                     conflit, JAMAIS la re-poussee a vide
        retarget  -> un ``base_ref_changed`` postérieur au dernier run
                     ``pull_request`` : remede = commit vide a arbre identique
        skip_ci   -> marqueur de saut de CI dans le MESSAGE de tete -- sujet
                     (cause #10898) ou corps (#32688)
        bot       -> auteur = bot du depot, quelle que soit l'orthographe
                     rendue (cause #10558 ; multi-orthographe #15758)
        unknown   -> aucune des quatre : nommer les mesures, ne rien prescrire

    Returns:
        ``(cause, detail)`` ou ``detail`` porte les VALEURS lues.
    """
    ms = pr.get("mergeable_state")
    if ms == "dirty":
        return ("conflict", "mergeable_state=dirty (PR en conflit avec main)")
    changed = pr.get("base_changed_at")
    last = pr.get("last_pr_run_at")
    if changed and (not last or changed > last):
        return ("retarget",
                f"base_ref_changed={changed}, dernier run PR gate={last or 'aucun'}")
    skip = locate_skip_token(head_message(pr))
    if skip is not None:
        token, position = skip
        return ("skip_ci",
                f"message de tete ({position}) porte le marqueur de saut de CI "
                f"{token} : {head_message(pr)[:72]!r}")
    if is_bot_author(pr.get("author_login")):
        return ("bot",
                f"auteur {pr.get('author_login')} (bot du depot) -- "
                "push GITHUB_TOKEN sans run")
    return ("unknown",
            f"mergeable_state={ms}, pas de base_ref_changed, message de tete sans "
            f"marqueur de saut de CI, auteur {pr.get('author_login')}")


def remediation_for(cause: str, detail: str) -> str:
    """Texte de remediation pour une cause, valeurs mesurees ajoutees."""
    if cause == "conflict":
        return REMEDIATION_CONFLICT
    if cause == "retarget":
        return REMEDIATION_RETARGET
    if cause == "skip_ci":
        return REMEDIATION_SKIP_CI
    if cause == "bot":
        return REMEDIATION_BOT
    # unknown : le detail nomme les mesures faites (#14477 : "nommer les trois
    # mesures" -- pas de remede au hasard). On y relit les deux valeurs que le
    # texte du remede re-expose ; la forme du detail est garantie par
    # prescribe() et verifiee par les tests.
    ms = next((p.split("=", 1)[1] for p in detail.split(", ") if p.startswith("mergeable_state=")),
              "?")
    author = next((p[len("auteur "):] for p in detail.split(", ") if p.startswith("auteur ")),
                  "?")
    return REMEDIATION_UNKNOWN.format(ms=ms, author=author)
