"""Tests #29890 — la citation Markdown (`> ...`) retire la portée de rôle.

Cas fondateur : PR #29824. Le mainteneur leve sa reserve (commentaire
7330100622, 2026-12-02T00:04:04Z) en CITANT d'abord la reponse de la lane

    > [ACTION] Redensification poussee en `8cd41304458`, ...

puis en ecrivant, en voix nue, « Je leve ma reserve ».

L'organe lisait le prefixe de role sur la **premiere ligne citee** :
`[ACTION]` devenait un role (#14850), une levee de role ne leve pas une
reserve en voix nue -- et le gate refusait la levee (motif ROLE). La PR,
prete, restait bloquee.

La regle livree est UNIQUE : **un texte cite ne porte ni prefixe de role,
ni phrase de levee.** La premiere ligne non citee porte le prefixe.

Deux temoins exiges par le dispatch :

  1. le cas reel de #29824 -- la levee est RETENUE ;
  2. le miroir -- « Je leve » **seulement dans la citation** ne leve RIEN.

La tolerance de decor (#10906) reste intacte : un bloc cite qui porte un
arbitrage nomme (`[OVERRIDE] lane <machine>`) est un acte pose par celui
qui ecrit, pas une citation.
"""
import importlib.util
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK_PATH = HERE.parent / "check_unaddressed_nits.py"

spec = importlib.util.spec_from_file_location(
    "check_unaddressed_nits_29890", CHECK_PATH)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits_29890"] = mod
spec.loader.exec_module(mod)
why = mod.nit_why_alive


def utc(year: int, month: int, day: int, hour: int, minute: int = 0) -> datetime:
    return datetime(year, month, day, hour, minute, tzinfo=timezone.utc)


def comment(login: str, stamp: str, body: str) -> dict:
    return {"author": {"login": login}, "createdAt": stamp, "body": body}


def run(comments: list, cutoff: datetime, commits: list = None, **kwargs) -> dict:
    data = {
        "number": 29824, "title": "t", "author": {"login": "jsboige"},
        "comments": comments, "reviews": [],
        "commits": commits or COMMITS,
    }
    data.update(kwargs)
    return mod.analyse(data, [], cutoff, **kwargs)


# --- Les corps reels de #29824 ---------------------------------------------------

JOUR_RESERVE = "2026-12-01"
JOUR_LEVEE = "2026-12-02"

#: Comment 7323997112 (jsboige, 2026-12-01T20:04:40Z) — la reserve, en voix nue.
NIT = comment("jsboige", f"{JOUR_RESERVE}T20:04:40Z",
              "Concern: Comme lors de concerns precedents, je constate que pas "
              "mal de richesse a ete perdue lors de ce geste, et il est encore "
              "possible de densifier le contenu pour y mettre la narration de "
              "ce qui est entre dans les series depuis la derniere "
              "reecriture.")

#: Comment 7330100622 (jsboige, 2026-12-02T00:04:04Z) — la levee REELLE : la
#: reponse de la lane en citation, puis la levee en voix nue.
LEVEE_REELLE = comment("jsboige", f"{JOUR_LEVEE}T00:04:04Z", (
    "> [ACTION] Redensification poussee en `8cd41304458`, suite a la reserve du "
    "mainteneur du 01/12 a 20:04Z (richesse perdue, narration de ce qui est "
    "entre dans les series).\n"
    "> \n"
    ">     * ArgumentAnalysis : contexte, domaines d'application, details de "
    "02b, 06c, 07c et du capstone, glossaire, ponts, table des prerequis par "
    "carnet et synthese « Ce que vous avez appris » retablis.\n"
    "> \n"
    ">     * SmartContracts et Tweety : contenu de `main` replace dans la "
    "forme cible, chaque carnet presente depuis ses propres cellules.\n"
    "> \n"
    ">     * Mon outil de comparaison avait un defaut : le filtre "
    "`CATALOG-STATUS` ne se refermait jamais. C'est lui qui a produit le "
    "« sans perte » de la premiere version. Il est corrige, la mesure est "
    "refaite, et le detail est dans le body.\n"
    "> \n"
    "> \n"
    "La reserve reste au mainteneur.\n"
    "\n"
    "Je leve ma reserve"))

#: Le MIROIR : la phrase de levee ne se trouve QUE dans la citation.
LEVEE_MIROIR = comment("jsboige", f"{JOUR_LEVEE}T00:05:00Z", (
    "> Je leve ma reserve\n"
    "> \n"
    "> La reserve reste au mainteneur."))

COMMITS = [{"oid": "8cd41304458" + "0" * 29,
            "committedDate": f"{JOUR_RESERVE}T20:57:00Z"}]

AVANT = utc(2026, 12, 2, 1)


# --- Témoin 1 : le cas réel de #29824 -------------------------------------------


def test_le_cas_reel_leve_la_reserve():
    """Le préfixe de rôle CITÉ ne porte plus la portée : la levée en voix nue
    qui suit la citation lève la réserve en voix nue."""
    res = run([NIT, LEVEE_REELLE], AVANT)
    assert res["blocked"] is False
    assert res["blocking"] == []


def test_le_prefixe_cite_ne_donne_plus_de_portee_de_role():
    """La citation ne confers PAS le rôle : le diagnostic de la réserve ne
    porte plus le motif ROLE (#14850) sur la réponse citée."""
    res = run([NIT, LEVEE_REELLE], AVANT)
    assert res["blocked"] is False
    # Aucune condition ROLE n'est produite pour la levée citée.
    conditions = [
        w["failed"]
        for b in res["blocking"] for w in b["why_alive"]]
    assert not any("ROLE" in c for c in conditions)


def test_sans_la_neutralisation_la_levee_serait_refusee():
    """Le témoin qui prouve la cause : la citation NEUTRALISEE est précisément
    ce qui fait basculer la portée du rôle."""
    levee_citee = LEVEE_REELLE["body"]
    neutralisee = mod._neutralize_blockquotes(levee_citee)
    assert "[ACTION]" not in neutralisee
    assert "Je leve ma reserve" in neutralisee
    # La citation non neutralisee porterait encore le prefixe de role.
    assert mod._ROLE_PREFIX_RE.search(levee_citee) is not None
    assert mod._ROLE_PREFIX_RE.search(neutralisee) is None


# --- Témoin 2 : le miroir --------------------------------------------------------


def test_le_miroir_ne_leve_rien():
    """« Je leve » seulement dans la citation : aucune levée — la réserve
    survit."""
    res = run([NIT, LEVEE_MIROIR], AVANT)
    assert res["blocked"] is True
    assert res["blocking"], "la réserve doit rester vivante"


def test_le_miroir_ne_compte_comme_phrase_de_levee():
    """La phrase de levée citée n'est pas une phrase de levée."""
    assert mod.has_live_lift(mod._strip_quoted(
        mod._neutralize_blockquotes(LEVEE_MIROIR["body"]))) is False
    # ... alors que la même phrase, hors citation, en est une.
    assert mod.has_live_lift("Je leve ma reserve") is True


# --- La tolérance de décor (#10906) reste intacte --------------------------------


def test_un_bloc_quote_portant_un_arbitrage_nomme_est_un_decor():
    """`> [OVERRIDE] lane x` reste un acte POSÉ : le décor ne vide pas la
    levée (#10906, non-regression `test_override_pose_apres_decor_leve`)."""
    corps = ("> [OVERRIDE] lane myia-po-2026:CoursIA\n"
             "> Levee de la reserve Hermes, reportee sur #11058.")
    assert mod._blockquote_is_decor(corps) is True
    assert mod._neutralize_blockquotes(corps) == corps
    assert mod.has_live_lift(mod._strip_quoted(corps)) is True


def test_un_bloc_quote_sans_arbitrage_est_une_citation():
    corps = "> Je leve ma reserve\n> \n> La reserve reste au mainteneur."
    assert mod._blockquote_is_decor(corps) is False
    neutralisee = mod._neutralize_blockquotes(corps)
    assert "Je leve ma reserve" not in neutralisee
    assert len(neutralisee) == len(corps)  # neutralisation en ISO-LONGUEUR
