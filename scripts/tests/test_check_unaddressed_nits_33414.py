"""Regression #33414 : « j'ai levé ma réserve » est une levée de son auteur.

Cas fondateur : PR #32649, commentaire `jsboige` du 2026-12-20T22:54:22Z —
« Je confirme que j'ai levé ma réserve. » L'organe B.0 le classait
`AUCUNE-LEVEE` : `LIFT_MARKERS` ne connaissait que le présent (« je lève »)
et le passif (« est levée »), pas le passé composé à la première personne.

Remède : la forme « j'ai levé » rejoint `LIFT_MARKERS` (le jeu large lu par
`has_live_lift`) et son miroir `EXPLICIT_LIFT_MARKERS` (#12074), avec les
deux apostrophes — `_unaccent` ne normalise ni l'apostrophe ni la casse.

La négation reste exclue : « Je n'ai pas levé ma réserve » ne contient pas
« j'ai levé » (le « n' » remplace le « j' »), donc aucun hit ; un hit reste
soumis aux gardes génériques de `_live_lift_positions`.

Aucun réseau : `analyse()` est pur, les données sont synthétiques et
reproduisent la forme de #32649 (réserve en voix nue de `jsboige`, PR de
`myia-ai-01`, levée par l'auteur de la réserve).
"""
import importlib.util
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parents[1] / "check_unaddressed_nits.py"
spec = importlib.util.spec_from_file_location("check_unaddressed_nits_33414", SCRIPT)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits_33414"] = mod
spec.loader.exec_module(mod)

#: La réserve de #32649, en voix nue (commentaire `jsboige` du 2026-12-18).
RESERVE_32649 = {
    "author": {"login": "jsboige"},
    "createdAt": "2026-12-18T04:00:00Z",
    "body": ("Concern: le début du nouveau paragraphe \"Avant les coordonnées, "
             "les questions que l'on peut poser\" me semble un peu obscure et "
             "n'a pas la fluidité du reste de la prose. La discussion qu'on en "
             "a eu était plus claire."),
}

#: La levée de l'auteur de la réserve, verbatim (2026-12-20T22:54:22Z).
LEVEE_32649 = {
    "author": {"login": "jsboige"},
    "createdAt": "2026-12-20T22:54:22Z",
    "body": "Je confirme que j'ai levé ma réserve.",
}

COMMITS = [{"oid": "0bde56f7806" + "0" * 29,
            "committedDate": "2026-12-18T05:00:00Z"}]

CUTOFF = datetime(2026, 12, 21, 0, 0, tzinfo=timezone.utc)

AT_LEVEE = "2026-12-20T22:54:22+00:00"


def analyse(comments: list, **extra) -> dict:
    """`analyse()` sur la PR #32649 montée de toutes pièces."""
    data = {
        "number": 32649, "title": "t", "author": {"login": "myia-ai-01"},
        "comments": comments, "reviews": [], "commits": COMMITS,
    }
    data.update(extra)
    return mod.analyse(data, [], CUTOFF)


def _positions(texte: str):
    # `_live_lift_positions` attend une entrée déjà unaccentée — tous ses
    # appelants réels passent `_unaccent(body)` d'abord.
    return mod._live_lift_positions(mod._unaccent(texte))


# --- (a) La phrase mesurée lève la réserve de son auteur ---

def test_la_phrase_mesuree_est_une_levee_vive():
    body = LEVEE_32649["body"]
    assert body == "Je confirme que j'ai levé ma réserve."
    assert mod.has_marker(body, mod.LIFT_MARKERS)
    assert _positions(body)
    assert mod.has_live_lift(body) is True


def test_la_phrase_mesuree_eteint_la_reserve_de_son_auteur():
    # Avant le correctif : `blocked` vrai, la réponse de 22:54:22Z portant
    # `AUCUNE-LEVEE` (« ni marqueur explicite [...] ni forme du jeu large »).
    res = analyse([RESERVE_32649, LEVEE_32649])
    assert res["blocked"] is False
    assert res["blocking"] == []


def test_la_phrase_mesuree_n_est_pas_relue_comme_une_reserve():
    assert mod.classify("jsboige", LEVEE_32649["body"]) is None


def test_sans_la_reponse_la_reserve_reste_bloquante():
    # Contrôle de la paire : la réserve seule bloque, le témoin ne lève rien
    # par lui-même.
    res = analyse([RESERVE_32649])
    assert res["blocked"] is True
    assert res["blocking"][0]["author"] == "jsboige"


# --- (b) Variantes : apostrophe typographique, accents, casse ---

@pytest.mark.parametrize("body", [
    "Je confirme que j'ai levé ma réserve.",   # phrase mesurée
    "Je confirme que j'ai leve ma réserve.",   # sans accent
    "Je confirme que j’ai levé ma réserve.",   # apostrophe typographique
    "Je confirme que j’ai leve ma réserve.",   # les deux
    "J'ai levé ma réserve.",                   # en tête de phrase
    "J’ai levé ma réserve.",
    # accord fautif du participe (« levée ») : lève déjà avant le correctif
    # par le marqueur « levée » ; le nouveau marqueur y mord aussi, par
    # tolérance préfixe à droite (#18336).
    "J'ai levée ma réserve.",
])
def test_variantes_levent(body):
    assert mod.has_live_lift(body) is True, body


def test_apostrophe_typographique_eteint_la_reserve():
    levee = dict(LEVEE_32649, body="Je confirme que j’ai levé ma réserve.")
    assert analyse([RESERVE_32649, levee])["blocked"] is False


# --- (c) La négation ne lève rien ---

@pytest.mark.parametrize("body", [
    "Je n'ai pas levé ma réserve.",
    "Je n’ai pas levé ma réserve.",
    "Je n'ai pas encore levé ma réserve.",
    "Je confirme que je n'ai pas levé ma réserve.",
])
def test_negation_n_ai_pas_leve_ne_leve_rien(body):
    # « n'ai pas levé » ne porte pas « j'ai levé » : aucun hit, donc rien à
    # négationner — `_live_lift_positions` est vide.
    assert not _positions(body), body
    assert mod.has_live_lift(body) is False


def test_negation_en_portee_de_phrase_ne_leve_rien():
    # Ici le hit « j'ai levé » existe ; la négation de portée (#16103, deux
    # mots plus haut dans la phrase) le rejette.
    body = "Je ne confirme pas que j'ai levé ma réserve."
    assert not _positions(body)


def test_la_negation_n_eteint_pas_la_reserve():
    levee = dict(LEVEE_32649, body="Je n'ai pas levé ma réserve.")
    res = analyse([RESERVE_32649, levee])
    assert res["blocked"] is True
    assert [(w["at"], w["failed"])
            for w in res["blocking"][0]["why_alive"]] == [(AT_LEVEE, ["AUCUNE-LEVEE"])]


# --- Miroir EXPLICIT_LIFT_MARKERS (#12074) ---

def test_levee_passee_puis_et_je_merge_n_est_pas_annulee():
    body = "J'ai levé ma réserve et je merge."
    assert mod._lift_cancelled(mod._strip_quoted(body)) is False
    assert mod.classify("jsboige", body) is None


def test_conditionnelle_sans_levee_amont_reste_annulee():
    # Contrôle de la paire (#11201) : le miroir ne rescape que la levée
    # explicite d'un auteur, pas la condition nue.
    body = "Corrige la ligne 19 et je merge."
    assert mod._lift_cancelled(mod._strip_quoted(body)) is True
