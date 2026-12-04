"""Tests — un `[SAV]` qui joint un diff applicable est ANNOTE, sans bloquer.

Ce que l'organe savait deja : un commentaire non classable tombe dans
`unevaluated` et son compte voyage dans la ligne de verdict (#13779). Ce qu'il
ne savait pas dire : parmi ces commentaires, lesquels n'attendent pas un
arbitrage mais un GESTE.

Mesure fondatrice du 04/12, firsthand : les deux `[SAV]` de la lane
`astra:CoursIA` sur #30341 (commentaire 7405858487, 14 002 caractere) et
#30346 (7405859143, 4 525 caracteres) portent un correctif relu, `git apply
--check`-vert, applicable a la tete publique qu'ils citent -- et non pousse.
Les deux PRs sont vertes (`rc=0`), les deux corps n'ont pas les retours CRLF
de l'UI web donc `classify` rend `None`, et la ligne de verdict ne disait que
« N commentaire(s) NON EVALUE(S) ». Un coordinateur n'avait aucun moyen de
savoir qu'un correctif attendait la.

Les tests sont ecrits par leurs FAUX NEGATIFS et par un temoin negatif dans
chaque direction : `[SAV]` sans diff, diff sans `[SAV]`, diff non ferme. Aucun
appel reseau — `analyse()` est pur.

Provenance des corps : les deux constantes `SAV_30346` et `SAV_30341` sont des
EXTRAITS des commentaires cites, la coupe portant sur le diff (une seule
entete de fichier et une hunk conservees). La structure detectee -- marqueur,
phrase de tete, bloc ````diff ferme, lignes `diff --git` -- n'est pas
modifiee par la coupe.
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
    "check_unaddressed_nits_sav_diff", CHECK_PATH)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_unaddressed_nits_sav_diff"] = mod
spec.loader.exec_module(mod)

COMMIT_AT = "2026-12-04T09:00:00Z"
CUTOFF = datetime(2026, 12, 4, 12, 0, tzinfo=timezone.utc)

# Extraits de #30346 / 7405859143 (lane astra:CoursIA).
SAV_30346 = """[SAV] lane astra:CoursIA — conversation C

La synthese deduisait le sens du pas Adam du signe du gradient courant. Le
code utilise Adam : son pas depend des moments lisses du gradient.

Le correctif ci-dessous est relu et applicable a la tete publique \
`546999361d` de cette PR.

<details><summary>Correctif verifie avec git apply --check</summary>

Enregistrer le diff tel quel, puis appliquer avec `git apply` sur la tete indiquee.

````diff
diff --git a/MyIA.AI.Notebooks/RL/RL-06d-SAC-Depuis-Zero-Python.ipynb b/MyIA.AI.Notebooks/RL/RL-06d-SAC-Depuis-Zero-Python.ipynb
index 8c12818932cd7ac9fc16aeaed2c1559afd262a84..bb2dc78b5bccaa5de1f497a4dc1db509e1ef1167 100644
--- a/MyIA.AI.Notebooks/RL/RL-06d-SAC-Depuis-Zero-Python.ipynb
+++ b/MyIA.AI.Notebooks/RL/RL-06d-SAC-Depuis-Zero-Python.ipynb
@@ -725,9 +725,9 @@
-    "Les probabilites sont detachees pour cette mise a jour.\\n",
+    "Le gradient instantane vaut $H-\\\\bar H$.\\n",
````

</details>"""

# Meme marqueur, aucun correctif joint : la reserve demande une discussion.
SAV_SANS_DIFF = """[SAV] lane astra:CoursIA — conversation D

Le critere 3 n'est pas tenu. Aucun correctif n'est joint : la question porte
sur l'acceptance, pas sur le code."""

# Un diff sans marqueur : une reponse de lane ordinaire, rien a signaler.
DIFF_SANS_SAV = """Reponse de la lane : voici le correctif applique en tete.

````diff
diff --git a/README.md b/README.md
--- a/README.md
+++ b/README.md
@@ -1 +1 @@
-ancien
+nouveau
````"""

# Bloc non ferme : le diff est tronque, donc non applicable.
SAV_FERME_ABSENT = """[SAV] lane astra:CoursIA — conversation E

Correctif applicable a la tete publique `abcdef1234`.

````diff
diff --git a/x.py b/x.py
--- a/x.py
+++ b/x.py
@@ -1 +1 @@
-ancien
+nouveau"""


def _c(at, body, login="jsboige"):
    return {"author": {"login": login}, "createdAt": at, "body": body}


def _pr(comments, commit_at=COMMIT_AT):
    return {"number": 30346, "title": "t", "author": {"login": "jsboige"},
            "commits": [{"committedDate": commit_at}],
            "reviews": [], "comments": comments}


def _run(comments):
    return mod.analyse(_pr(comments), [], CUTOFF)


def test_savdiff_precondition_the_live_sav_body_is_genuinely_unclassified():
    """Sans ca, le test passerait pour la mauvaise raison : un corps classe
    irait dans `blocking`, et l'annotation ne serait jamais atteinte."""
    assert mod.classify("jsboige", SAV_30346) is None
    assert mod.classify("jsboige", SAV_SANS_DIFF) is None


def test_savdiff_hint_names_the_cited_head_and_the_diff():
    hint = mod._sav_diff_hint(SAV_30346)
    assert hint is not None, "un [SAV] avec un bloc diff ferme doit etre vu"
    assert hint["head"] == "546999361d"
    assert hint["files"] == 1
    assert hint["lines"] > 0


def test_savdiff_the_cited_head_is_taken_before_the_fence_not_from_index():
    """`index 8c1281..bb2dc7` porte des hex plus longs que la tete citee :
    les lire donnerait une tete fausse, donc un geste sur le mauvais commit."""
    hint = mod._sav_diff_hint(SAV_30346)
    assert hint["head"] != "8c12818932cd7ac9fc16aeaed2c1559afd262a84"
    assert hint["head"] == "546999361d"


def test_savdiff_negative_witness_sav_without_diff():
    assert mod._sav_diff_hint(SAV_SANS_DIFF) is None


def test_savdiff_negative_witness_diff_without_sav_marker():
    assert mod._sav_diff_hint(DIFF_SANS_SAV) is None


def test_savdiff_negative_witness_unclosed_fence():
    """Un bloc non ferme est tronque : l'annoncer applicable ferait pousser
    un demi-correctif."""
    assert mod._sav_diff_hint(SAV_FERME_ABSENT) is None


def test_savdiff_analyse_attaches_the_hint_to_the_unevaluated_row():
    res = _run([_c("2026-12-04T09:30:00Z", SAV_30346)])
    rows = res["unevaluated"]
    assert len(rows) == 1
    assert rows[0]["sav_diff"]["head"] == "546999361d"
    assert res["unevaluated_total"] == 1


def test_savdiff_the_row_is_unchanged_for_a_sav_without_diff():
    """Le champ n'apparait QUE sur les lignes concernees : la sortie JSON des
    autres lignes reste identique a l'existant."""
    res = _run([_c("2026-12-04T09:30:00Z", SAV_SANS_DIFF)])
    assert "sav_diff" not in res["unevaluated"][0]


def test_savdiff_the_annotation_never_blocks():
    """Avertissement, pas verdict : `blocked` et la ligne `OK` ne changent pas."""
    res = _run([_c("2026-12-04T09:30:00Z", SAV_30346)])
    assert res["blocked"] is False
    assert res["blocking"] == []
    assert mod._ok_line(30346, res).startswith("OK  PR #30346 — aucun nit non leve")


def test_savdiff_print_names_the_joint_diff_and_its_head():
    res = _run([_c("2026-12-04T09:30:00Z", SAV_30346)])
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        mod._print_unevaluated(res)
    out = buf.getvalue()
    assert "[DIFF JOINT]" in out
    assert "546999361d" in out
    assert "git apply" in out


def test_savdiff_print_is_silent_about_diff_for_a_sav_without_one():
    res = _run([_c("2026-12-04T09:30:00Z", SAV_SANS_DIFF)])
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        mod._print_unevaluated(res)
    assert "[DIFF JOINT]" not in buf.getvalue()
