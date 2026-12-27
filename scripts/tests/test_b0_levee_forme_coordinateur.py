"""Témoin B.0 — la levée du coordinateur exige la FORME, pas une autre autorité.

#32549 (19/12/2026), friction signalée par le coordinateur : après sa levée
par phrase, l'organe rendait encore `exit 1` et disait que `myia-ai-01` n'était
« ni l'auteur de la réserve, ni un compte de levée nommé (coordinateur,
adjoint, persona) ».

Mesure hors réseau (payloads construits, aucun appel) :

- `myia-ai-01` EST dans `LIFT_OVERRIDE_LOGINS` : c'est un compte de levée
  nommé. Ce qui manquait à sa levée était la **forme** — `[OVERRIDE] lane
  <machine:workspace>` en tête de ligne, suivie de la phrase qui nomme
  l'auteur de la réserve (CLAUDE.md §B.0) ;
- le message d'avant fusionnait les deux cas (compte non autorisé d'un côté,
  compte autorisé sans la forme de l'autre) et lisait « je ne peux rien
  faire » là où la voie existe.

Ce que ces tests prouvent :

1. **le VERDICT ne change pas** : une phrase seule ne lève toujours rien ;
2. **le DIAGNOSTIC nomme la forme exigée** quand le compte y a droit ;
3. **le diagnostic d'un compte qui n'y a pas droit reste l'ancien** — la
   distinction ne s'élargit pas à tout le monde ;
4. **la forme `[OVERRIDE] lane` lève** (garde de non-régression) ;
5. **la qualification du cas de #32549** : la réponse `[ACTION]` qui nomme le
   verdict ouvre une réserve et ne lève pas la revue qu'elle répond.

Aucun appel réseau : `analyse()` est pur, on lui passe des payloads
construits.
"""

import importlib.util
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK_PATH = HERE.parent / "check_unaddressed_nits.py"

spec = importlib.util.spec_from_file_location("check_unaddressed_nits", CHECK_PATH)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits"] = mod
spec.loader.exec_module(mod)

MERGED = datetime(2026, 12, 19, 20, 0, tzinfo=timezone.utc)
LAST_COMMIT = {"committedDate": "2026-12-18T10:47:00Z"}

# La revue du coordinateur : c'est elle qui bloque.
REVIEW_CR = {
    "author": {"login": "myia-ai-01"},
    "submittedAt": "2026-12-16T09:00:00Z",
    "state": "CHANGES_REQUESTED",
    "body": "Changes requested : la marge n'est pas figee.",
}

# La reponse point par point de la lane : elle NOME le verdict.
ACTION_REPLY = {
    "author": {"login": "coursia-lane-po-2024[bot]"},
    "createdAt": "2026-12-18T17:35:00Z",
    "body": (
        "[ACTION] lane myia-po-2024:CoursIA-2 — reponse point par point aux "
        "CHANGES_REQUESTED du coordinateur (revues sur `2d5136a`).\n\n"
        "- « la marge n'est pas figee » : corrige en `ddafa9a`."
    ),
}

# La levee du coordinateur, en PHRASE seule : pas de tete `[OVERRIDE] lane`.
COORD_LIFT_PHRASE = {
    "author": {"login": "myia-ai-01"},
    "createdAt": "2026-12-19T13:00:00Z",
    "body": (
        "Je leve la reserve de `coursia-lane-po-2024[bot]` : les points sont "
        "traites a la tete `28cea688fe843`."
    ),
}

# La meme levee, avec la tete exigee par CLAUDE.md §B.0.
COORD_LIFT_OVERRIDE = {
    "author": {"login": "myia-ai-01"},
    "createdAt": "2026-12-19T13:00:00Z",
    "body": (
        "[OVERRIDE] lane myia-ai-01:CoursIA\n\n"
        "Je leve la reserve de `coursia-lane-po-2024[bot]` : les points sont "
        "traites a la tete `28cea688fe843`."
    ),
}

# Une tierce partie, sans aucun droit : le message d'avant doit rester.
# (ni l'adjoint `coursia-lane-po-2025[bot]`, ni le coordinateur : une autre
# lane, dont la levee ne peut rien eteindre.)
TIERCE_LIFT = {
    "author": {"login": "coursia-lane-po-2027[bot]"},
    "createdAt": "2026-12-19T13:00:00Z",
    "body": "Je leve la reserve : les points sont traites.",
}


def run(comments, reviews=None, pr_author="jsboige"):
    data = {
        "number": 0,
        "title": "t",
        "author": {"login": pr_author},
        "comments": list(comments),
        "reviews": reviews if reviews is not None else [],
        "commits": [LAST_COMMIT],
    }
    return mod.analyse(data, [], MERGED)


def _details(res, author):
    """Les textes de refus du diagnostic, pour la reserve de `author`."""
    out = []
    for b in res["blocking"]:
        if b.get("author") != author:
            continue
        for row in b.get("why_alive") or []:
            out.extend(row.get("detail") or [])
    return out


# ---------------------------------------------------------------------------
# 1. la qualification du cas de #32549
# ---------------------------------------------------------------------------

def test_la_reponse_action_qui_nomme_le_verdict_ouvre_une_reserve():
    """Le cas mesure : la reponse point par point ouvre une 2e reserve."""
    res = run([ACTION_REPLY], reviews=[REVIEW_CR])
    auteurs = [b.get("author") for b in res["blocking"]]
    assert "coursia-lane-po-2024[bot]" in auteurs, (
        f"la reponse qui nomme le verdict n'ouvre plus de reserve : {auteurs}")
    assert res["blocked"] is True


def test_cette_reponse_ne_leve_pas_la_revue_qu_elle_repond():
    """« la reponse est elle-meme lue comme une reserve » : le refus est nomme."""
    res = run([ACTION_REPLY], reviews=[REVIEW_CR])
    details = _details(res, "myia-ai-01")
    assert any("réserve" in d and "ne lève rien" in d for d in details), (
        f"le refus EST-RESERVE n'est plus dit : {details}")


# ---------------------------------------------------------------------------
# 2. le VERDICT ne change pas
# ---------------------------------------------------------------------------

def test_la_levee_par_phrase_seule_ne_leve_rien():
    res = run([ACTION_REPLY, COORD_LIFT_PHRASE], reviews=[REVIEW_CR])
    assert res["blocked"] is True


def test_la_forme_override_leve_la_reserve():
    """Garde de non-regression : la voie documentee leve (CLAUDE.md §B.0)."""
    res = run([ACTION_REPLY, COORD_LIFT_OVERRIDE], reviews=[REVIEW_CR])
    assert res["blocked"] is False


# ---------------------------------------------------------------------------
# 3. le DIAGNOSTIC distingue l'autorite de la forme
# ---------------------------------------------------------------------------

def test_le_diagnostic_nomme_la_forme_manquante_pour_un_compte_autorise():
    res = run([ACTION_REPLY, COORD_LIFT_PHRASE], reviews=[REVIEW_CR])
    details = _details(res, "coursia-lane-po-2024[bot]")
    assert any("[OVERRIDE] lane" in d for d in details), (
        f"la forme exigee n'est pas nommee : {details}")
    assert any("compte de levée nommé" in d for d in details), (
        f"l'autorite du compte n'est pas affirmee : {details}")
    assert not any("ni un compte de levée nommé" in d for d in details), (
        f"le message d'avant survit : {details}")


def test_le_diagnostic_d_un_compte_non_autorise_reste_l_ancien():
    """La distinction ne s'elargit pas : un tiers garde le message d'avant."""
    res = run([ACTION_REPLY, TIERCE_LIFT], reviews=[REVIEW_CR])
    details = _details(res, "coursia-lane-po-2024[bot]")
    assert any("ni un compte de levée nommé" in d for d in details), (
        f"le message d'un tiers sans droit a change : {details}")
