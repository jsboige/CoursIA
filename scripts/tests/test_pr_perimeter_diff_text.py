#!/usr/bin/env python3
"""Le TEXTE DU DIFF de l'organe de perimetre, teste en isolation.

#26364 (tranche T7) : `scripts/check_pr_perimeter.py` lisait la lecture du
diff unifie -- le texte rendu, les degradations de la famille (#14911
plafond du nombre de fichiers, #25085 plafond de taille, #28874 refus de
calculer), le refus d'impression (#22341) et la doctrine du downgrade
transient -- melangee aux appels `gh` et aux effets (journal, codes de
sortie). Cette decision est desormais dans
`scripts/ci/pr_perimeter_diff_text.py` : des fonctions pures, sans reseau
ni disque ni horloge ni journal, dont voici les witnesses.

Les scenarios sont ENREGISTRES, pas inventes : les messages sont ceux que
le garde rendait, mot pour mot, avant l'extraction (#14911, #25085,
#28874, #22341, #17229).

Ce que ces tests prouvent :
  * le TEXTE du diff et les AVERTISSEMENTS sont ceux d'avant l'extraction,
    au caractere pres ;
  * chaque degradation est bornee : une reponse non reconnue reste
    fail-closed ;
  * le refus d'impression ouvre un transport SANS rendu, dans l'ordre
    mesure ;
  * l'ORGANE rend exactement ce que rend le module -- une seule definition,
    deux consommateurs ;
  * le module ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni
    journal -- verifie sur son ARBRE SYNTAXTIQUE.

Run: python -m pytest scripts/tests/test_pr_perimeter_diff_text.py
"""
from __future__ import annotations

import ast
import inspect
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import check_pr_perimeter as cpp  # noqa: E402
import pr_perimeter_diff_text as ppd  # noqa: E402

MODULE = REPO_ROOT / "scripts" / "ci" / "pr_perimeter_diff_text.py"


# --- fixtures ENREGISTREES --------------------------------------------------

#: La lecture NOMINALE : le diff est rendu tel quel, octet pour octet.
DIFF_NOMINAL = "diff --git a/x.py b/x.py\n@@ -1 +1 @@\n-old\n+new\n"

#: Un diff qui porte des AJOUTS, des SUPPRESSIONS et un RENOMMAGE.
DIFF_FICHIERS = (
    "diff --git a/ajoute.py b/ajoute.py\nnew file mode 100644\n"
    "--- /dev/null\n+++ b/ajoute.py\n@@ -0,0 +1,2 @@\n+ligne1\n+ligne2\n"
    "diff --git a/supprime.py b/supprime.py\ndeleted file mode 100644\n"
    "--- a/supprime.py\n+++ /dev/null\n@@ -1,2 +0,0 @@\n-ligne1\n-ligne2\n"
    "diff --git a/avant.py b/apres.py\nsimilarity index 92%\n"
    "rename from avant.py\nrename to apres.py\n"
)

#: Un diff BINAIRE : GitHub n'en rend pas le contenu, seulement l'entete.
DIFF_BINAIRE = (
    "diff --git a/logo.png b/logo.png\n"
    "index 1234567..89abcde 100644\n"
    "Binary files a/logo.png and b/logo.png differ\n"
)

#: Le refus d'IMPRESSION (#22341) : les octets sont lisibles, le RENDEUR
#: refuse de les imprimer.
REFUS_IMPRESSION = (
    "the diff contains terminal escape sequences; pass "
    "--allow-escape-sequences to output it anyway"
)

#: Le plafond du NOMBRE de fichiers (#14911), mesure sur #14940.
PLAFOND_NOMBRE = (
    "gh error: could not find pull request diff: HTTP 406: Sorry, the "
    "diff exceeded the maximum number of files (300). Consider using "
    "'List pull requests files' API or locally cloning the repository "
    "instead."
)

#: Le plafond de TAILLE (#25085), mesure sur #24992 (20 988 lignes).
PLAFOND_TAILLE = (
    "gh error: could not find pull request diff: HTTP 406: "
    "PullRequest.diff too_large "
    "(https://api.github.com/repos/jsboige/CoursIA/pulls/24992)"
)

#: Le refus de CALCULER le diff (#28874), mesure sur #28393 (97 fichiers).
REFUS_CALCUL = (
    "gh error: HTTP 422: Server Error: Sorry, this diff is taking too "
    "long to generate (https://api.github.com/graphql); "
    "PullRequest.diff not_available"
)

#: L'orthographe de TRANSPORT du meme refus : elle nomme le flux qui s'est
#: ferme, pas la panne qui l'a ferme -- le filet ne la reconnait PAS.
REFUS_CALCUL_TRANSPORT = "stream error: stream ID 3; CANCEL; received from peer"

#: Les trois orthographes mesurees du quota d'API (#17229).
QUOTA_MESURES = [
    "gh error: GraphQL: API rate limit already exceeded for site ID installation.",
    "gh: API rate limit exceeded for installation. If you reach out to GitHub Support for help, please.",
    "gh error: GraphQL: API rate limit already exceeded for user ID 3159389.",
]


# --- la lecture principale --------------------------------------------------


def test_un_diff_lisible_est_rendu_tel_quel():
    """La lecture nominale : le texte passe, octet pour octet, et RIEN
    d'autre n'est rendu (ni avertissement, ni erreur, ni repli)."""
    lecture = ppd.decide_diff_text(101, 0, DIFF_NOMINAL, "")
    assert lecture.text == DIFF_NOMINAL
    assert lecture.warnings == []
    assert lecture.error is None
    assert lecture.unmeasurable is None
    assert lecture.fatal is False
    assert lecture.needs_fallback is False


def test_un_diff_vide_est_un_diff_vide_pas_une_lecture_echouee():
    """Un diff lisible et vide reste un texte : il n'est ni une degrade,
    ni un echec (une lecture echouee n'est pas un diff vide)."""
    lecture = ppd.decide_diff_text(101, 0, "", "")
    assert lecture.text == ""
    assert lecture.warnings == []
    assert lecture.fatal is False
    assert lecture.unmeasurable is None


def test_le_plafond_du_nombre_de_fichiers_degrade_en_diff_vide():
    """#14911 : au-dela de 300 fichiers, le diff est indisponible. La
    detection des baseline-moves est CONSULTATIVE : le garde rend un diff
    vide et un avertissement, il ne s'arrete pas."""
    lecture = ppd.decide_diff_text(14940, 1, "", PLAFOND_NOMBRE)
    assert lecture.text == ""
    assert lecture.warnings == [
        "::warning::gh pr diff 14940 indisponible (diff > 300 fichiers) : "
        "detection des baseline-moves retractee a vide ; le perimetre est lu "
        "via /pulls/14940/files pagine (sans ce plafond)."
    ]
    assert lecture.error is None
    assert lecture.fatal is False
    assert lecture.needs_fallback is False


def test_le_plafond_de_taille_degrade_en_diff_vide():
    """#25085 : le jumeau du plafond de nombre de fichiers, sur l'axe de la
    TAILLE. Meme degradation, meme avertissement qui dit ce qui n'a pas ete
    vu."""
    lecture = ppd.decide_diff_text(24992, 1, "", PLAFOND_TAILLE)
    assert lecture.text == ""
    assert lecture.warnings == [
        "::warning::gh pr diff 24992 indisponible (diff au-dela du plafond de "
        "TAILLE de l'API) : detection des baseline-moves retractee a vide ; "
        "le perimetre est lu via /pulls/24992/files pagine (sans ce plafond)."
    ]
    assert lecture.fatal is False


def test_le_refus_de_calculer_degrade_en_diff_vide():
    """#28874 : GitHub decline de calculer le diff. La liste paginee des
    fichiers reste lisible : la degrade est la meme que ses deux soeurs."""
    lecture = ppd.decide_diff_text(28393, 1, "", REFUS_CALCUL)
    assert lecture.text == ""
    assert lecture.warnings == [
        "::warning::gh pr diff 28393 indisponible (GitHub a refuse de "
        "CALCULER le diff) : detection des baseline-moves retractee a vide ; "
        "le perimetre est lu via /pulls/28393/files pagine (la liste des "
        "fichiers reste lisible et sans ce plafond)."
    ]
    assert lecture.fatal is False


def test_le_refus_d_impression_ouvre_un_transport_sans_rendu():
    """#22341 : le diff se lit, c'est le RENDEUR qui refuse de l'imprimer.
    La lecture n'est donc PAS une degrade : elle demande un REPLI."""
    lecture = ppd.decide_diff_text(22341, 1, "", REFUS_IMPRESSION)
    assert lecture.text == ""
    assert lecture.warnings == [
        "::warning::gh pr diff 22341 refuse d'imprimer un diff porte par des "
        "sequences d'echappement ; diff relu par un transport sans rendu."
    ]
    assert lecture.needs_fallback is True
    assert lecture.fatal is False
    assert lecture.error is None


def test_une_echec_non_reconnu_reste_fail_closed():
    """CONTROLE NEGATIF : tout echec non reconnu reste fail-closed. Un garde
    qui degrade sur « quelque chose a echoue » est indiscernable d'un garde
    desarme."""
    lecture = ppd.decide_diff_text(101, 1, "", "gh: authentication failed")
    assert lecture.error == "gh error: gh: authentication failed"
    assert lecture.fatal is True
    assert lecture.unmeasurable is None
    assert lecture.warnings == []
    assert lecture.text is None


def test_le_quota_epuise_rend_le_verdict_unknow_et_non_le_fail_closed():
    """#17229 : un budget d'API epuise est une absence de mesure, pas une
    contradiction de perimetre -- le verdict est UNKNOWN, pas un echec."""
    for stderr in QUOTA_MESURES:
        lecture = ppd.decide_diff_text(17269, 1, "", stderr)
        assert lecture.unmeasurable == (
            "le budget d'API GitHub est epuise pendant la lecture du diff "
            "(aucune mesure effectuee)"
        )
        assert lecture.fatal is False
        assert lecture.error == f"gh error: {stderr.strip()[:400]}"


def test_les_filets_restent_etroits():
    """Les trois degrades se reconnaissent sur des signatures PRECISES : une
    prose qui ressemble au plafond sans etre le plafond reste fail-closed.
    """
    for stderr in (
        "gh error: HTTP 406: Not Acceptable",
        "gh error: HTTP 422: Validation Failed: something else entirely",
        REFUS_CALCUL_TRANSPORT,
        "the diff is quite big, but it was computed",
    ):
        lecture = ppd.decide_diff_text(101, 1, "", stderr)
        assert lecture.fatal is True, stderr
        assert lecture.warnings == [], stderr


def test_le_refus_de_calculer_est_reconnu_mais_pas_son_orthographe_de_transport():
    """Le filet reconnait la signature MESUREE du refus de calcul, et refuse
    l'orthographe de transport : elle nomme le flux qui s'est ferme, pas la
    panne qui l'a ferme, et peut porter n'importe quel autre refus."""
    assert ppd.decide_diff_text(28393, 1, "", REFUS_CALCUL).fatal is False
    assert ppd.decide_diff_text(28393, 1, "", REFUS_CALCUL_TRANSPORT).fatal is True


def test_l_ordre_des_branches_est_un_contrat():
    """Les degradations sont lues AVANT le refus d'impression, et le refus
    d'impression avant l'echec general. Un stderr qui porte plusieurs
    signatures ne doit pas changer de consequences."""
    lecture = ppd.decide_diff_text(101, 1, "", f"{PLAFOND_NOMBRE} {REFUS_IMPRESSION}")
    assert lecture.needs_fallback is False
    assert len(lecture.warnings) == 1
    assert "300 fichiers" in lecture.warnings[0]

    lecture = ppd.decide_diff_text(101, 1, "", f"{REFUS_IMPRESSION} {PLAFOND_TAILLE}")
    assert lecture.needs_fallback is False
    assert "TAILLE" in lecture.warnings[0]


def test_une_lecture_echouee_est_distincte_d_un_diff_vide():
    """Le texte None (lecture echouee) et le texte vide (lecture degradee)
    ne se confondent pas : l'organe les traite differemment."""
    echouee = ppd.decide_diff_text(101, 1, "", "gh: boom")
    degradee = ppd.decide_diff_text(101, 1, "", PLAFOND_TAILLE)
    assert echouee.text is None
    assert degradee.text == ""


# --- les transports sans rendu ---------------------------------------------


def test_les_transports_sans_rendu_sont_dans_l_ordre_mesure():
    """#22341 : le drapeau d'abord (gh recent), puis l'API AVEC drapeau, puis
    l'API SANS drapeau (gh ancien)."""
    transports = ppd.fallback_transports(22341, "jsboige/CoursIA")
    assert transports[0] == ["pr", "diff", "--allow-escape-sequences", "22341"]
    assert transports[1] == [
        "api",
        "repos/jsboige/CoursIA/pulls/22341",
        "-H",
        "Accept: application/vnd.github.v3.diff",
        "--allow-escape-sequences",
    ]
    assert transports[2] == [
        "api",
        "repos/jsboige/CoursIA/pulls/22341",
        "-H",
        "Accept: application/vnd.github.v3.diff",
    ]


def test_sans_depot_connu_le_transport_rest_est_absent():
    """Le depot inconnu ne se devine pas : le transport REST est absent de
    la liste, il n'y a rien a lui demander."""
    assert ppd.fallback_transports(22341, None) == [
        ["pr", "diff", "--allow-escape-sequences", "22341"]
    ]


def test_un_transport_sans_rendu_reussi_rend_son_texte():
    """Reussite : le texte passe, octet pour octet."""
    args = ["pr", "diff", "--allow-escape-sequences", "22341"]
    lecture = ppd.decide_fallback(args, 0, DIFF_FICHIERS, "")
    assert lecture.text == DIFF_FICHIERS
    assert lecture.error is None
    assert lecture.warnings == []


def test_un_transport_sans_rendu_echoue_nomme_son_transport():
    """Echec : la ligne d'erreur nomme le transport -- les trois premiers mots
    de la commande -- et le diagnostic, tronque a 200 caracteres."""
    args = [
        "api",
        "repos/jsboige/CoursIA/pulls/22341",
        "-H",
        "Accept: application/vnd.github.v3.diff",
    ]
    lecture = ppd.decide_fallback(args, 1, "", "unknown flag: --allow-escape-sequences")
    assert lecture.text is None
    assert lecture.error == (
        "gh error (api repos/jsboige/CoursIA/pulls/22341 -H): "
        "unknown flag: --allow-escape-sequences"
    )


def test_le_diagnostic_d_un_transport_est_tronque_a_200_caracteres():
    args = ["pr", "diff", "--allow-escape-sequences", "22341"]
    lecture = ppd.decide_fallback(args, 1, "", "x" * 500)
    assert lecture.error == (
        "gh error (pr diff --allow-escape-sequences): " + "x" * 200
    )


# --- le vocabulaire du downgrade transient ---------------------------------


def test_les_trois_orthographes_du_quota_sont_reconnues():
    """#17229 : les trois orthographes mesurees degradees."""
    for stderr in QUOTA_MESURES:
        assert ppd._is_transient_gh_failure(stderr), stderr


def test_un_echec_non_reconnu_ne_degrade_pas():
    """CONTROLE NEGATIF : un echec NON reconnu ne downgrade pas. Sans ce
    controle, « ne bloque plus » serait indistinguable d'un garde desarme.
    """
    for stderr in (
        "gh: Not Found (HTTP 404)",
        "gh: could not resolve host github.com",
        "gh error: GraphQL: Something went wrong while executing your query.",
        "",
    ):
        assert not ppd._is_transient_gh_failure(stderr), stderr


def test_le_vocabulaire_est_relu_par_l_organe():
    """UNE SEULE definition, deux consommateurs : l'organe ne porte AUCUNE
    copie du vocabulaire de la lecture -- il le RELIT depuis le module pur."""
    assert cpp._is_transient_gh_failure is ppd._is_transient_gh_failure
    assert cpp.pr_perimeter_diff_text is ppd


# --- l'organe rend exactement ce que rend le module -------------------------


def _capturer(monkeypatch, capsys, rc_outcome, fallback=None):
    """Fait tourner `cpp._pr_diff_text` sur une lecture simulee et rend
    (texte, stderr, code de sortie, appels)."""
    appels = []

    def faux_run_gh_rc(args):
        appels.append(list(args))
        if args[:2] == ["pr", "diff"] and "--allow-escape-sequences" in args:
            return fallback if fallback is not None else (1, "", "inconnu")
        return rc_outcome

    monkeypatch.setattr(cpp, "_run_gh_rc", faux_run_gh_rc)
    monkeypatch.setattr(
        cpp, "_run_gh", lambda args: '{"nameWithOwner": "jsboige/CoursIA"}'
    )
    code = 0
    texte = None
    try:
        texte = cpp._pr_diff_text(101)
    except SystemExit as exc:
        code = exc.code
    out, err = capsys.readouterr()
    return texte, out, err, code, appels


def test_l_organe_rend_le_texte_du_module(monkeypatch, capsys):
    """Le cas nominal : l'organe rend exactement ce que le module decide."""
    texte, out, err, code, _ = _capturer(monkeypatch, capsys, (0, DIFF_FICHIERS, ""))
    assert texte == DIFF_FICHIERS
    assert out == ""
    assert err == ""
    assert code == 0


def test_l_organe_journalise_l_avertissement_du_module(monkeypatch, capsys):
    """La degradation : l'avertissement du module est journalise tel quel,
    et le diff rendu est vide."""
    texte, _out, err, code, _ = _capturer(monkeypatch, capsys, (1, "", PLAFOND_TAILLE))
    attendu = ppd.decide_diff_text(101, 1, "", PLAFOND_TAILLE).warnings[0]
    assert texte == ""
    assert err == attendu + "\n"
    assert code == 0


def test_l_organe_reste_fail_closed_sur_un_echec_non_reconnu(monkeypatch, capsys):
    """Un echec non reconnu : l'organe journalise la ligne d'ERREUR du
    module et sort en 2 (fail-closed)."""
    texte, _out, err, code, _ = _capturer(monkeypatch, capsys, (1, "", "gh: boom"))
    attendu = ppd.decide_failed_read("gh: boom")
    assert texte is None
    assert err == f"{attendu.error}\n"
    assert code == 2


def test_l_organe_rend_le_verdict_unknow_quotu_epuise(monkeypatch, capsys):
    """Un quota epuise pendant la lecture du diff : le verdict UNKNOWN, la
    sortie 0, et la ligne d'erreur precede l'annonce de non-mesure."""
    texte, out, err, code, _ = _capturer(monkeypatch, capsys, (1, "", QUOTA_MESURES[0]))
    attendu = ppd.decide_failed_read(QUOTA_MESURES[0])
    assert texte is None
    assert err == f"{attendu.error}\n"
    assert code == 0
    assert "PERIMETRE NON MESURABLE" in out
    assert "budget d'API GitHub est epuise" in out


def test_l_organe_ne_recharge_pas_un_diff_lisible(monkeypatch, capsys):
    """Un diff lisible ne declenche AUCUN repli : une seule lecture."""
    _texte, _out, _err, _code, appels = _capturer(
        monkeypatch, capsys, (0, DIFF_NOMINAL, "")
    )
    assert len(appels) == 1


def test_l_organe_replie_sur_le_transport_sans_rendu(monkeypatch, capsys):
    """Le refus d'impression : l'organe tente les transports SANS rendu,
    dans l'ordre mesure, et rend le texte du premier qui reussit."""
    _texte, _out, _err, _code, appels = _capturer(
        monkeypatch, capsys, (1, "", REFUS_IMPRESSION), fallback=(0, DIFF_BINAIRE, "")
    )
    assert appels[0] == ["pr", "diff", "101"]
    assert appels[1] == ["pr", "diff", "--allow-escape-sequences", "101"]


# --- la purete du module -----------------------------------------------------


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE SYNTAXTIQUE."""
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib", "logging", "io", "tempfile",
    }
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
    }
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"{MODULE.name} n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"{MODULE.name} n'importe pas {noeud.module}"
            )
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"{MODULE.name} n'appelle pas {nom}()"
            )


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme."""
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_pr_perimeter" not in alias.name, (
                    f"{MODULE.name} ne doit pas importer l'organe"
                )
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_pr_perimeter" not in (noeud.module or ""), (
                f"{MODULE.name} ne doit pas importer l'organe"
            )


def test_le_module_n_expose_qu_une_decision():
    """L'API publique du module : quatre decisions et un resultat -- pas une
    API."""
    publiques = [
        nom
        for nom in dir(ppd)
        if not nom.startswith("_") and inspect.isfunction(getattr(ppd, nom))
        and getattr(getattr(ppd, nom), "__module__", "") == ppd.__name__
    ]
    assert publiques == [
        "decide_diff_text", "decide_failed_read", "decide_fallback",
        "fallback_transports",
    ], f"le module n'expose que des decisions, pas une API : {publiques}"
    classes = [
        nom
        for nom in dir(ppd)
        if not nom.startswith("_") and inspect.isclass(getattr(ppd, nom))
        and getattr(getattr(ppd, nom), "__module__", "") == ppd.__name__
    ]
    assert classes == ["DiffReading"], (
        f"le module n'expose qu'un resultat, pas une API : {classes}"
    )


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
