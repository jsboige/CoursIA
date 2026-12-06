"""Tests #30341/#30346 — un diff colle dans un commentaire n'est pas une phrase.

B.0 lit des MARQUEURS de reserve. Un `[SAV]` qui embarque un correctif verifie
cote emetteur (`<details><summary>Correctif verifie avec git apply --check` puis
un bloc de diff) n'en porte aucun : l'organe le range dans `unevaluated` et rend
`rc=0`. Le coordinateur l'a constate le 2026-12-04 sur les deux `[SAV]` de la
lane `astra:CoursIA` — un diff jamais pousse a la tete, et un verdict vert.

  « je ne fusionne pas une phrase que la sortie commitee contredit »

L'organe ne DECIDE pas si le diff est applicable (ni arbre, ni reseau) : il
signale la FORME, en avertissement seul. Ces tests sont donc ecrits par leurs
FAUX NEGATIFS autant que par leur controle positif : le signal ne vaut que s'il
ne se noie pas dans les mentions en prose et les blocs d'un autre langage.

Aucun appel reseau : `analyse()` est pur.
"""
import contextlib
import importlib.util
import io
import sys
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECK_PATH = HERE.parent / "check_unaddressed_nits.py"

spec = importlib.util.spec_from_file_location(
    "check_unaddressed_nits_diff_payload", CHECK_PATH)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits_diff_payload"] = mod
spec.loader.exec_module(mod)

COMMIT_AT = "2026-12-04T18:00:00Z"
CUTOFF = datetime(2026, 12, 4, 20, 0, tzinfo=timezone.utc)

# Forme mesuree sur les deux `[SAV]` de #30341/#30346 : quatre backticks, info
# -string `diff`, puis `diff --git a/... b/...` des la premiere ligne utile.
SAV = (
    "<details><summary>Correctif verifie avec git apply --check</summary>\n"
    "\n"
    "````diff\n"
    "diff --git a/scripts/ci/nit_rapport.py b/scripts/ci/nit_rapport.py\n"
    "--- a/scripts/ci/nit_rapport.py\n"
    "+++ b/scripts/ci/nit_rapport.py\n"
    "@@ -1,3 +1,3 @@\n"
    "-ancienne ligne\n"
    "+nouvelle ligne\n"
    "````\n"
    "</details>\n"
)

NOTE = ("Relecture du correctif faite cote lane, rien d'autre a signaler sur "
        "cette tete.")


def _c(at, body, login="jsboige"):
    return {"author": {"login": login}, "createdAt": at, "body": body}


def _pr(comments, commit_at=COMMIT_AT):
    return {"number": 30341, "title": "t", "author": {"login": "jsboige"},
            "commits": [{"committedDate": commit_at}],
            "reviews": [], "comments": comments}


def _run(comments):
    return mod.analyse(_pr(comments), [], CUTOFF)


def _files(body):
    return mod.nit_rapport.diff_payload_files(body)


# --------------------------------------------------------------------------
# Controle positif : la forme fondatrice est reconnue.
# --------------------------------------------------------------------------

def test_30341_precondition_the_sav_body_is_genuinely_unclassified():
    """Sans ca, le test positif passerait pour la mauvaise raison.

    C'est le defaut meme : `classify` ne lit pas ce corps comme une reserve.
    """
    assert mod.classify("jsboige", SAV) is None


def test_30341_sav_shaped_comment_raises_the_warning():
    res = _run([_c(COMMIT_AT, SAV)])
    rows = res["diff_payload_warnings"]
    assert len(rows) == 1, "un `[SAV]` porteur de diff doit etre signale"
    assert rows[0]["files"] == ["scripts/ci/nit_rapport.py"]


def test_30341_warning_is_not_a_verdict():
    """Avertissement SEUL : le coordinateur a impose « sans changer le verdict
    rc » — `blocked` et `blocking` restent ceux qu'ils etaient."""
    res = _run([_c(COMMIT_AT, SAV)])
    assert res["blocked"] is False
    assert res["blocking"] == []


def test_30341_ok_line_still_carries_its_unevaluated_reserve():
    """La ligne de verdict continue de dire ce qu'elle ne certifie pas."""
    res = _run([_c(COMMIT_AT, SAV)])
    line = mod._ok_line(30341, res)
    assert line.startswith("OK  PR #30341 — aucun nit non leve")
    assert "1 commentaire(s) NON EVALUE(S)" in line


def test_30341_flagged_comment_is_marked_when_after_the_last_commit():
    """Un diff posterieur au dernier commit ne peut pas avoir ete pousse."""
    res = _run([_c("2026-12-04T19:00:00Z", SAV)])
    assert res["diff_payload_warnings"][0]["after_last_commit"] is True


# --------------------------------------------------------------------------
# Faux negatifs : ce qui ne doit PAS lever l'avertissement.
# --------------------------------------------------------------------------

def test_prose_mention_of_diff_git_is_not_a_payload():
    """« voir diff --git ... » en prose n'est pas un bloc de correctif."""
    body = NOTE + "\n\nVoir diff --git a/x.py b/x.py dans le commit precedent.\n"
    assert _files(body) == []


def test_fence_of_another_language_is_not_a_payload():
    body = NOTE + "\n\n```python\nprint('diff --git a/x b/x')\n```\n"
    assert _files(body) == []


def test_classified_comment_with_a_diff_is_not_reported():
    """Un commentaire EVALUE n'est pas un commentaire non evalue.

    Le diff y est deja lu par un humain comme une reponse ; l'avertissement ne
    vise que ce que l'organe n'a pas su classer.
    """
    concern = "Une seule chose a changer avant merge : le point 2 de la section 3."
    assert mod.classify("jsboige", concern) is not None, "precondition"
    res = _run([_c(COMMIT_AT, concern + "\n\n" + SAV)])
    assert res["unevaluated_total"] == 0
    assert res["diff_payload_warnings"] == []


def test_prose_line_inside_a_fence_disarms_it():
    """Le contrat declare : le bloc compte si sa PREMIERE ligne utile est
    `diff --git `. Un fence qui commence par de la prose n'est pas un diff
    colle — c'est la regle qui empeche le signal de se noyer."""
    body = ("````diff\n"
            "Voici ce que j'appliquerais :\n"
            "diff --git a/x.py b/x.py\n"
            "````\n")
    assert _files(body) == []


# --------------------------------------------------------------------------
# Robustesse du parsing : dedup, fence non referme, tilde.
# --------------------------------------------------------------------------

def test_same_file_twice_is_deduplicated():
    body = ("```diff\n"
            "diff --git a/x.py b/x.py\n"
            "--- a/x.py\n"
            "+++ b/x.py\n"
            "diff --git a/x.py b/x.py\n"
            "```\n")
    assert _files(body) == ["x.py"]


def test_multiple_files_are_all_named():
    body = ("```diff\n"
            "diff --git a/a.py b/a.py\n"
            "diff --git a/b.py b/b.py\n"
            "```\n")
    assert _files(body) == ["a.py", "b.py"]


def test_unterminated_fence_still_counts():
    """Un copier-coller interrompu produit exactement cette forme ; la rendre
    invisible serait un faux negatif dans la seule population qui compte."""
    body = ("````diff\n"
            "diff --git a/x.py b/x.py\n"
            "--- a/x.py\n"
            "+++ b/x.py\n")  # fence jamais referme
    assert _files(body) == ["x.py"]


def test_tilde_fence_is_recognised():
    body = "~~~diff\ndiff --git a/x.py b/x.py\n~~~\n"
    assert _files(body) == ["x.py"]


def test_empty_and_none_bodies_are_safe():
    assert _files("") == []
    assert _files(None) == []


# --------------------------------------------------------------------------
# Le signal couvre TOUS les non evalues, pas seulement ceux affiches.
# --------------------------------------------------------------------------

def test_warning_covers_a_comment_omitted_from_the_display():
    """`to_read` est plafonne (post-dernier-commit + queue de 3). Un diff
    colle dans un commentaire omis doit quand meme etre signale — c'est le
    meme defaut de sous-declaration que #13779, transpose."""
    res = _run([_c("2026-12-04T10:00:00Z", SAV)]
               + [_c("2026-12-04T09:%02d:00Z" % m, NOTE + str(m))
                  for m in (10, 20, 30, 40)]
               + [_c("2026-12-04T19:00:00Z", NOTE)])
    shown = {u["at"] for u in res["unevaluated"]}
    assert "2026-12-04T10:00:00Z" not in shown, (
        "precondition : ce commentaire est omis de l'affichage")
    assert len(res["diff_payload_warnings"]) == 1
    assert res["diff_payload_warnings"][0]["at"] == "2026-12-04T10:00:00Z"


# --------------------------------------------------------------------------
# Impression : le bloc se lit, et se tait quand il n'a rien a dire.
# --------------------------------------------------------------------------

def test_print_warns_once_per_flagged_comment():
    res = _run([_c(COMMIT_AT, SAV)])
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        mod._print_diff_warnings(res)
    out = buf.getvalue()
    assert "A VERIFIER : 1 commentaire(s) NON EVALUE(S)" in out
    assert "scripts/ci/nit_rapport.py" in out
    assert "APPLIQUE" in out, "le bloc doit nommer le geste attendu du lecteur"


def test_print_is_silent_when_nothing_is_flagged():
    res = _run([_c(COMMIT_AT, NOTE)])
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        mod._print_diff_warnings(res)
    assert buf.getvalue() == ""


def test_print_does_not_repeat_the_verdict():
    res = _run([_c(COMMIT_AT, SAV)])
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        mod._print_diff_warnings(res)
    assert "OK  PR" not in buf.getvalue()
