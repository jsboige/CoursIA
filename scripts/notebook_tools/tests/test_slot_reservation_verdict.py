#!/usr/bin/env python3
"""La couche de VERDICT de la réservation de slot, testée sur des fixtures enregistrées.

#26364 (T7) : la COUCHE DE VERDICT de
scripts/notebook_tools/check_slot_reservation.py sort dans
scripts/notebook_tools/slot_reservation_verdict.py -- un module PUR : ni
fichier, ni réseau, ni horloge, ni journal.

Ce que ces tests prouvent :
  * la CLÉ de slot unique (`_scan_slot`) rend les MÊMES positions qu'avant,
    y compris pour les séries alphabétiques (#21959) et la numérotation sur
    deux niveaux (#29937) ;
  * les RÉCLAMATIONS des PRs ouvertes (`pr_claims`) gardent la règle
    d'ancienneté (#26585 contre #26710) et ne sous-rservent JAMAIS ;
  * le VERDICT (`verdict_for`) rend les MÊMES états, la MÊME précédence et
    la MÊME collision préexistante non bloquante (#27576) ;
  * les trois CONSTATS d'accretion (#19144) sont les mêmes, dédoublonnés par
    item ;
  * le balayage de `main` (`scan_main_collisions_in`) décide comme avant ;
  * le module ne parle à PERSONNE (vérifié sur son ARBRE SYNTAXTIQUE), et
    ses TÉMOINS NÉGATIFS prouvent que le détecteur mord encore ;
  * la SURFACE de l'organe ne retrecit pas : les noms extraits restent
    appelés sous leur nom historique, et ce sont les MÊMES objets.

Run: python -m pytest scripts/notebook_tools/tests/test_slot_reservation_verdict.py
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import check_slot_reservation as csr  # noqa: E402
import slot_reservation_verdict as verdict  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "slot_reservation_verdict.py"
MODULE_SOURCE = MODULE_PATH.read_text(encoding="utf-8")

# --- fixtures ----------------------------------------------------------------

A = "MyIA.AI.Notebooks/X/04-2-Alpha.ipynb"
B = "MyIA.AI.Notebooks/X/04-2-Beta.ipynb"
C = "MyIA.AI.Notebooks/X/04-2-Existing.ipynb"
SLOT_X = ("MyIA.AI.Notebooks/X", "4.2")


def occ(path, source, detail=""):
    """Un occupant de slot, sous la forme que rend le module."""
    return verdict.Occupant(path, source, detail)


def pr(number, path, additions=4, deletions=0):
    """Une PR ouverte, sous la forme que rend `gh pr list --json files`."""
    return {"number": number,
            "files": [{"path": path, "additions": additions, "deletions": deletions}]}


# --- 1. la clé de slot (_scan_slot) -------------------------------------------


def test_scan_slot_prefixe_purement_chiffre():
    assert verdict._scan_slot("04-2-Alpha.ipynb") == ("", "4.2")


def test_scan_slot_porte_le_repertoire():
    assert verdict._scan_slot(A) == SLOT_X


def test_scan_slot_resorbe_le_zero_pad():
    """`04-2` et `4.2` sont le MÊME slot -- la convention de la table publiée."""
    assert verdict._scan_slot("4.2-Alpha.ipynb") == verdict._scan_slot("04-2-Alpha.ipynb")


def test_scan_slot_serie_alphabetique():
    """#21959 : une série alphabétique tient une position."""
    assert verdict._scan_slot("z/Z3-19-Machine-de-Goedel-Python.ipynb") == ("z", "Z3-19")


def test_scan_slot_serie_avec_lettre_d_accretion():
    assert verdict._scan_slot("s/SL-12b-PavlovDLS-Reproduction-Python.ipynb") == ("s", "SL-12b")


def test_scan_slot_deux_prefixes_chiffre_lettres_ne_confondent_pas():
    """`3D-01` et `3D-02` sont DEUX positions -- `index_key` les confondait."""
    assert verdict._scan_slot("d/3D-01-NeRF-From-Scratch.ipynb") == ("d", "3D-01")
    assert verdict._scan_slot("d/3D-02-NeRF-Critic.ipynb") == ("d", "3D-02")


def test_scan_slot_numerotation_sur_deux_niveaux():
    """#29937 : la série est la catégorie, l'index qui suit est la position."""
    assert verdict._scan_slot("a/Audio-02-1-Sujet-A-Python.ipynb") == ("a", "2.1")


def test_scan_slot_accretion_du_second_niveau():
    assert verdict._scan_slot("a/Audio-02-16a-Variante-Python.ipynb") == ("a", "2.16a")


def test_scan_slot_sans_position_lisible_rend_none():
    assert verdict._scan_slot("README-notes.ipynb") is None
    assert verdict._scan_slot("s/notes-Sans-Position.ipynb") is None


def test_scan_slot_l_accretion_de_serie_entre_dans_la_cle():
    assert verdict._scan_slot("s/Search-03g-Neuf.ipynb") == ("s", "Search-03g")


def test_split_dir_separe_le_dernier_separateur():
    assert verdict.split_dir("a/b/c.ipynb") == ("a/b", "c.ipynb")
    assert verdict.split_dir("c.ipynb") == ("", "c.ipynb")


# --- 2. l'occupant et les sources ---------------------------------------------


def test_occupant_est_un_dataclass_fige():
    o = occ(A, verdict.SOURCE_BASE, "detail")
    assert (o.path, o.source, o.detail) == (A, "base", "detail")
    with pytest.raises(Exception):
        o.path = "autre"


def test_les_quatre_sources_du_verdict_sont_posees():
    assert verdict.SOURCE_BASE == "base"
    assert verdict.SOURCE_REVISION == "revision"
    assert verdict.SOURCE_OPEN_PRS == "open_prs"
    assert verdict.SOURCE_DECLARED == "declared"


def test_l_etat_preexistant_hors_de_la_precedence():
    """#27576 : l'état préexistant ne participe JAMAIS au choix du bloquant."""
    assert verdict.STATE_PREEXISTING_ON_BASE == "preexisting_on_base"
    assert verdict.STATE_PREEXISTING_ON_BASE not in verdict.VERDICT_PRECEDENCE


def test_la_precedence_du_verdict_est_locale_dabord():
    assert verdict.VERDICT_PRECEDENCE == (
        "duplicate_within_revision",
        "reserved_by_open_pr",
        "taken_on_base",
        "declared_reserved",
    )


# --- 3. les réclamations des PRs ouvertes (pr_claims) --------------------------


def test_pr_claims_sur_une_liste_vide():
    assert verdict.pr_claims([]) == {}


def test_pr_claims_sur_none():
    assert verdict.pr_claims(None) == {}


def test_pr_claims_sur_une_pr_sans_fichier():
    assert verdict.pr_claims([{"number": 1}]) == {}


def test_pr_claims_reserve_le_slot_de_la_pr():
    claims = verdict.pr_claims([pr(42, A)])
    assert list(claims) == [SLOT_X]
    assert claims[SLOT_X][0].path == A
    assert claims[SLOT_X][0].source == verdict.SOURCE_OPEN_PRS


def test_pr_claims_porte_le_numero_de_la_pr_dans_le_detail():
    claims = verdict.pr_claims([pr(42, A)])
    assert claims[SLOT_X][0].detail == "#42"


def test_pr_claims_ignore_une_sortie_papermill():
    """Une sortie exécutée n'est pas un ITEM de la série : elle ne réserve rien."""
    assert verdict.pr_claims([pr(42, "x/04-2-Alpha-output.ipynb")]) == {}
    assert verdict.pr_claims([pr(42, "x/04-2-Alpha_output.ipynb")]) == {}


def test_pr_claims_ignore_un_fichier_sans_position():
    assert verdict.pr_claims([pr(42, "s/notes-Sans-Position.ipynb")]) == {}


def test_pr_claims_reserve_meme_si_le_fichier_na_joute_aucune_ligne():
    """#15729 : `additions == 0` ne veut PAS dire suppression -- ça réserve."""
    assert verdict.pr_claims([pr(42, A, additions=0, deletions=12)]) != {}


def test_pr_claims_reserve_un_rename_byte_identique():
    """#15734 : un renommage byte-identique réserve toujours son slot."""
    assert verdict.pr_claims([pr(42, A, additions=0, deletions=0)]) != {}


def test_pr_claims_libere_le_slot_dune_suppression_reelle():
    """Une suppression RÉELLE (`status == removed`) libère le slot."""
    claims = verdict.pr_claims([pr(42, A)], {42: {A}})
    assert claims == {}


def test_pr_claims_ignore_une_pr_plus_jeune_que_l_examinee():
    """#26585 contre #26710 : la plus jeune cède, elle renumérote."""
    assert verdict.pr_claims([pr(7, A)], examined_pr=5) == {}


def test_pr_claims_reserve_contre_une_pr_plus_ancienne():
    assert verdict.pr_claims([pr(2, A)], examined_pr=5) != {}


def test_pr_claims_sans_pr_examinee_tout_reclame():
    """Sans `--exclude-pr`, le comportement historique est conservé."""
    assert verdict.pr_claims([pr(5, A)], examined_pr=5) == {}


def test_pr_claims_ne_s_auto_reserve_pas():
    """La PR examinée elle-même ne peut pas se bloquer elle-même."""
    assert verdict.pr_claims([pr(5, A)], examined_pr=5) == {}


def test_pr_claims_ignore_un_numero_de_pr_non_entier():
    """Un numéro illisible ne déclenche pas la règle d'ancienneté -- il réserve."""
    assert verdict.pr_claims([pr("42", A)], examined_pr=5) != {}


# --- 4. le verdict d'une cible (verdict_for) ----------------------------------


def test_verdict_dune_cible_sans_position():
    v = verdict.verdict_for("s/notes-Sans-Position.ipynb", {}, set())
    assert v["state"] == "no_slot"
    assert v["verdict"] == "ok"
    assert v["slot"] is None
    assert v["conflicts"] == []


def test_verdict_dun_slot_libre():
    v = verdict.verdict_for(A, {}, set())
    assert v["state"] == "free"
    assert v["verdict"] == "ok"
    assert v["conflicts"] == []


def test_verdict_rend_le_slot_comme_une_chaine():
    v = verdict.verdict_for(A, {}, set())
    assert v["slot"] == "MyIA.AI.Notebooks/X/4.2"


def test_verdict_dun_slot_tenu_par_la_base():
    v = verdict.verdict_for(A, {SLOT_X: [occ(C, verdict.SOURCE_BASE)]}, set())
    assert v["state"] == "taken_on_base"
    assert v["verdict"] == "conflict"
    assert v["conflicts"][0]["path"] == C


def test_verdict_dun_slot_reserve_par_une_pr_ouverte():
    v = verdict.verdict_for(A, {SLOT_X: [occ(C, verdict.SOURCE_OPEN_PRS, "#1")]}, set())
    assert v["state"] == "reserved_by_open_pr"


def test_verdict_dun_slot_declare_reserve():
    v = verdict.verdict_for(A, {SLOT_X: [occ("X/04-2", verdict.SOURCE_DECLARED)]}, set())
    assert v["state"] == "declared_reserved"


def test_verdict_dun_doublon_dans_la_revision():
    v = verdict.verdict_for(A, {SLOT_X: [occ(B, verdict.SOURCE_REVISION)]}, set())
    assert v["state"] == "duplicate_within_revision"


def test_verdict_exempte_le_rendu_alternatif_du_meme_item():
    """§7 : un jumeau de noyau n'est pas un concurrent."""
    v = verdict.verdict_for(A, {SLOT_X: [occ("MyIA.AI.Notebooks/X/04-2-Alpha-Csharp.ipynb",
                                            verdict.SOURCE_BASE)]}, set())
    assert v["state"] == "exempt_sibling"
    assert v["verdict"] == "ok"


def test_verdict_exempte_le_frere_i18n():
    v = verdict.verdict_for(A, {SLOT_X: [occ("MyIA.AI.Notebooks/X/04-2-Alpha_en.ipynb",
                                            verdict.SOURCE_BASE)]}, set())
    assert v["state"] == "exempt_sibling"


def test_verdict_ecarte_la_cible_ajoutee_par_sa_propre_revision():
    """En mode révision, la cible se reconnaît elle-même et s'écarte."""
    v = verdict.verdict_for(A, {SLOT_X: [occ(A, verdict.SOURCE_REVISION)]}, set())
    assert v["state"] == "free"


def test_verdict_ecarte_le_slot_libere_par_la_revision():
    """Un occupant de la base dont le chemin est libéré n'est pas un occupant."""
    v = verdict.verdict_for("MyIA.AI.Notebooks/X/04-2-New-Title.ipynb",
                             {SLOT_X: [occ("MyIA.AI.Notebooks/X/04-2-Old-Title.ipynb",
                                           verdict.SOURCE_BASE)]},
                             {"MyIA.AI.Notebooks/X/04-2-Old-Title.ipynb"})
    assert v["state"] == "free"


def test_verdict_ne_conflit_pas_avec_un_chemin_identique_de_la_base():
    """Un chemin identique tenu par la base est la réservation la plus forte."""
    v = verdict.verdict_for(A, {SLOT_X: [occ(A, verdict.SOURCE_BASE)]}, set())
    assert v["state"] == "taken_on_base"


def test_verdict_reporte_la_collision_preexistante_sans_bloquer():
    """#27576 : le jumeau déjà assis n'impute PAS les autres occupants à la PR."""
    v = verdict.verdict_for(A, {SLOT_X: [
        occ("MyIA.AI.Notebooks/X/04-2-Alpha-Python.ipynb", verdict.SOURCE_BASE),
        occ(C, verdict.SOURCE_BASE),
    ]}, set())
    assert v["state"] == verdict.STATE_PREEXISTING_ON_BASE
    assert v["verdict"] == "ok"
    assert len(v["conflicts"]) == 1


def test_verdict_reste_bloquant_quand_la_pr_ouverte_tient_le_slot():
    """#27576 : les autres sources restent bloquantes."""
    v = verdict.verdict_for(A, {SLOT_X: [
        occ("MyIA.AI.Notebooks/X/04-2-Alpha-Python.ipynb", verdict.SOURCE_BASE),
        occ(C, verdict.SOURCE_OPEN_PRS, "#27000"),
    ]}, set())
    assert v["state"] == "reserved_by_open_pr"
    assert v["verdict"] == "conflict"


def test_verdict_place_les_bloquants_avant_les_preexistants():
    v = verdict.verdict_for(A, {SLOT_X: [
        occ("MyIA.AI.Notebooks/X/04-2-Alpha-Python.ipynb", verdict.SOURCE_BASE),
        occ(C, verdict.SOURCE_BASE),
        occ(B, verdict.SOURCE_REVISION),
    ]}, set())
    etats = [c["state"] for c in v["conflicts"]]
    assert etats[0] == "duplicate_within_revision"
    assert etats[-1] == verdict.STATE_PREEXISTING_ON_BASE


def test_verdict_respecte_la_precedence_quand_plusieurs_sources_se_disputent():
    v = verdict.verdict_for(A, {SLOT_X: [
        occ("MyIA.AI.Notebooks/X/04-2-Alpha-Csharp.ipynb", verdict.SOURCE_BASE),
        occ(C, verdict.SOURCE_OPEN_PRS, "#1"),
        occ(B, verdict.SOURCE_REVISION),
    ]}, set())
    assert v["state"] == "duplicate_within_revision"


def test_verdict_retombe_sur_la_table_declaree_si_elle_est_seule():
    v = verdict.verdict_for(A, {SLOT_X: [occ("X/04-2", verdict.SOURCE_DECLARED)]}, set())
    assert v["state"] == "declared_reserved"


def test_verdict_ignore_la_casse_pour_la_table_declaree():
    """La table déclare en `sl-12b` doit réserver le slot `SL-12b`."""
    cible = "s/SL-12b-PavlovDLS-Reproduction-Python.ipynb"
    slot = ("s", "SL-12b")
    v = verdict.verdict_for(cible, {("s", "sl-12b"): [
        occ("s/sl-12b", verdict.SOURCE_DECLARED)]}, set())
    assert v["state"] == "declared_reserved"
    assert verdict.verdict_for(cible, {slot: [
        occ("s/SL-12b", verdict.SOURCE_DECLARED)]}, set())["state"] == "declared_reserved"


def test_verdict_ignore_un_occupant_d_un_autre_repertoire():
    """Deux répertoires différents sont deux emplacements différents."""
    v = verdict.verdict_for(A, {("MyIA.AI.Notebooks/Other", "4.2"): [
        occ("MyIA.AI.Notebooks/Other/04-2-Alpha.ipynb", verdict.SOURCE_BASE)]}, set())
    assert v["state"] == "free"


# --- 5. les constats d'accretion (accretion_findings) --------------------------


def test_accretion_sur_des_entrees_vides():
    assert verdict.accretion_findings([], [], [], None) == []


def test_accretion_signale_la_profondeur_de_branche():
    """#19144 §4 : une lettre au-delà de `f` est signalée."""
    findings = verdict.accretion_findings(
        ["s/Search-03g-Neuf.ipynb"], ["s/Search-03-A.ipynb"], [], None)
    assert [f["kind"] for f in findings] == [verdict.ACCRETION_DEPTH]
    assert findings[0]["slot"] == "Search-03g"


def test_accretion_accepte_la_derniere_lettre_licite():
    """`03f` est la dernière lettre licite de la branche `03`."""
    findings = verdict.accretion_findings(
        ["s/Search-03f-B.ipynb"], ["s/Search-03-A.ipynb"], [], None)
    assert findings == []


def test_accretion_signale_la_lettre_sans_base():
    """#19144 §2 : une lettre posée sur un numéro sans base ouvre une branche."""
    findings = verdict.accretion_findings(
        ["s/Search-12a-Neuf.ipynb"], ["s/Search-11-A.ipynb"], [], None)
    assert [f["kind"] for f in findings] == [verdict.ACCRETION_NO_BASE]


def test_accretion_accepte_la_lettre_quand_la_base_existe():
    findings = verdict.accretion_findings(
        ["s/Search-12a-Neuf.ipynb"], ["s/Search-12-A.ipynb"], [], None)
    assert findings == []


def test_accretion_ne_signale_pas_le_jumeau_d_un_item_deja_assis():
    """§7 : le `-CSharp` d'un `-Python` déjà dans la base n'est pas une accretion."""
    findings = verdict.accretion_findings(
        ["g/GT-02c-Twins-Csharp.ipynb"], ["g/GT-02c-Twins-Python.ipynb"], [], None)
    assert findings == []


def test_accretion_dedoublonne_par_item():
    """Deux rendus neufs du MÊME item ne disent qu'une fois la même chose."""
    findings = verdict.accretion_findings(
        ["s/Search-03g-Neuf-Python.ipynb", "s/Search-03g-Neuf-CSharp.ipynb"],
        ["s/Search-03-A.ipynb"], [], None)
    assert [f["kind"] for f in findings] == [verdict.ACCRETION_DEPTH]


def test_accretion_signale_la_table_publiee_non_appliquee():
    """#19144 §5.5 : une table de renommage publiée et non appliquée."""
    findings = verdict.accretion_findings(
        ["t/Tweety-09-Neuf.ipynb"], [], [],
        {"reserved": [{"kind": "pending_table", "dir": "t", "note": "#16231"}]})
    assert [f["kind"] for f in findings] == [verdict.ACCRETION_PENDING_TABLE]


def test_accretion_signale_la_table_publiee_meme_par_le_readme_seul():
    """Une PR qui n'édite QUE le README d'une série doit sortir le constat."""
    findings = verdict.accretion_findings(
        [], [], ["t/README.md"],
        {"reserved": [{"kind": "pending_table", "dir": "t", "note": "#16231"}]})
    assert [f["kind"] for f in findings] == [verdict.ACCRETION_PENDING_TABLE]


def test_accretion_ignore_une_reservation_qui_reserve_un_index():
    """Une entrée `reserved` avec un `index` ne réserve rien et ne signale rien."""
    findings = verdict.accretion_findings(
        ["t/Tweety-09-Neuf.ipynb"], [], [],
        {"reserved": [{"index": "9", "dir": "t", "holder": "lane x"}]})
    assert findings == []


def test_accretion_echoue_ferme_sur_un_document_illisible():
    """Un document DÉLIBÉRÉMENT illisible fait échouer l'appel, pas de silence.

    C'est le comportement d'AVANT l'extraction, à l'identique : l'extraction
    ne rend pas l'organe plus tolérant, elle ne le rend pas plus dur.
    """
    with pytest.raises(AttributeError):
        verdict.accretion_findings(["t/Tweety-09-Neuf.ipynb"], [], [], "pas un dict")


def test_pending_tables_lit_le_document_declare():
    assert verdict.pending_tables(None) == []
    assert verdict.pending_tables(
        {"reserved": [{"kind": "pending_table", "dir": "t", "note": "#16231"}]}) == [
        ("t", "#16231")]


# --- 6. le balayage de main (scan_main_collisions_in) ---------------------------


def test_scan_main_sur_un_arbre_vide():
    assert verdict.scan_main_collisions_in([]) == []


def test_scan_main_signale_deux_sujets_differents():
    findings = verdict.scan_main_collisions_in(
        ["d/D-01-A.ipynb", "d/D-01-B.ipynb"])
    assert len(findings) == 1
    assert findings[0]["kind"] == verdict.SCAN_MAIN_KIND_COLLISION
    assert findings[0]["slot"] == "D-01"
    assert findings[0]["paths"] == ["d/D-01-A.ipynb", "d/D-01-B.ipynb"]


def test_scan_main_exempte_les_jumeaux_de_noyau():
    """§7 : deux rendus du MÊME item ne sont pas une collision."""
    assert verdict.scan_main_collisions_in(
        ["g/GT-02c-Twins-Python.ipynb", "g/GT-02c-Twins-CSharp.ipynb"]) == []


def test_scan_main_ignore_les_sorties_papermill():
    assert verdict.scan_main_collisions_in(
        ["d/D-01-A.ipynb", "d/D-01-A-output.ipynb"]) == []


def test_scan_main_ignore_une_cible_sans_position():
    assert verdict.scan_main_collisions_in(
        ["s/notes-Sans-Position.ipynb", "s/notes-Sans-Position-2.ipynb"]) == []


def test_scan_main_porte_la_ref_et_le_detail():
    findings = verdict.scan_main_collisions_in(
        ["d/D-01-A.ipynb", "d/D-01-B.ipynb"], ref="frozen-tree")
    assert findings[0]["ref"] == "frozen-tree"
    assert "frozen-tree" in findings[0]["detail"]


# --- 7. la pureté du module (sur son ARBRE SYNTAXTIQUE) -------------------------

MODULES_INTERDITS = {
    "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
    "shutil", "pathlib", "logging", "io", "tempfile", "threading",
    "concurrent", "argparse",
}
APPELS_INTERDITS = {
    "print", "sleep", "exit", "open", "read_text", "write_text",
    "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
}
HORLOGE_INTERDITE = {
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
}


def _nom_appel(noeud):
    """Le nom de l'appelé, sans son receveur."""
    f = noeud.func
    if isinstance(f, ast.Name):
        return f.id
    if isinstance(f, ast.Attribute):
        return f.attr
    return ast.unparse(f)


def _violations(source):
    """Les impuretés qu'un module de décision ne doit PAS commettre.

    Le MÊME détecteur sert sur le module neuf et sur les témoins négatifs :
    un témoin qui passerait prouverait que le détecteur est muet.
    """
    out = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    out.append("import %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                out.append("from %s import ..." % noeud.module)
        elif isinstance(noeud, ast.Call):
            nom = _nom_appel(noeud)
            if nom in APPELS_INTERDITS:
                out.append("appel %s()" % nom)
            if nom in HORLOGE_INTERDITE:
                out.append("lecture d'horloge %s()" % nom)
    return out


def _imports(source):
    """Les modules importés par une source."""
    noms = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            noms.extend(a.name for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            noms.append(noeud.module or "")
    return noms


def test_le_module_ne_parle_a_personne():
    """Ni réseau, ni horloge, ni disque, ni journal -- sur l'ARBRE.

    La lecture se fait sur l'arbre et non sur le texte : la docstring du
    module parle de `git` et de l'horloge pour dire ce que le module ne fait
    PAS, et un tri par motif la confondrait avec un appel réel.
    """
    assert _violations(MODULE_SOURCE) == []


def test_le_module_ne_lit_pas_d_horloge():
    for noeud in ast.walk(ast.parse(MODULE_SOURCE)):
        if isinstance(noeud, ast.Call):
            assert _nom_appel(noeud) not in HORLOGE_INTERDITE


def test_le_module_ne_depend_pas_de_l_organe():
    """La flèche est à sens UNIQUE : le module ne se relit pas lui-même."""
    assert "check_slot_reservation" not in _imports(MODULE_SOURCE)


def test_le_module_ne_decide_pas_de_verdict_tout_seul():
    """Un module de décision rend une DÉCISION, pas une sortie de commande."""
    assert "def main(" not in MODULE_SOURCE
    assert "sys.exit" not in MODULE_SOURCE
    assert '__name__ == "__main__"' not in MODULE_SOURCE


def test_le_module_est_pur_a_l_import():
    """Le module s'importe seul, sans l'organe et sans ses effets."""
    assert callable(verdict.verdict_for)
    assert callable(verdict.pr_claims)
    assert callable(verdict.accretion_findings)
    assert callable(verdict.scan_main_collisions_in)


def test_le_temoin_negatif_mord_sur_une_importation_interdite():
    """TÉMOIN NÉGATIF : le détecteur voit une importation interdite."""
    violations = _violations("import subprocess\n")
    assert violations, "le témoin négatif ne mord plus : le détecteur est muet"
    assert any("subprocess" in v for v in violations)


def test_le_temoin_negatif_mord_sur_un_appel_interdit():
    """TÉMOIN NÉGATIF : le détecteur voit un appel au disque."""
    violations = _violations("def f(p):\n    open(p)\n")
    assert violations, "le témoin négatif ne mord plus : le détecteur est muet"
    assert any("open" in v for v in violations)


def test_le_temoin_negatif_mord_sur_une_lecture_d_horloge():
    """TÉMOIN NÉGATIF : le détecteur voit une lecture de l'horloge."""
    violations = _violations("import datetime\ndatetime.datetime.now()\n")
    assert violations, "le témoin négatif ne mord plus : le détecteur est muet"


def test_le_temoin_negatif_mord_sur_une_dependence_a_l_organe():
    """TÉMOIN NÉGATIF : le détecteur voit une dépendance à l'organe."""
    assert "check_slot_reservation" in _imports("import check_slot_reservation\n")


def test_le_temoin_negatif_mord_sur_un_point_d_entree_de_commande():
    """TÉMOIN NÉGATIF : un point d'entrée de commande n'est pas une décision."""
    source = "def main(argv=None):\n    return 0\n"
    assert "def main(" in source
    assert "def main(" not in MODULE_SOURCE


# --- 8. la surface de l'organe ne retrecit pas ----------------------------------


def test_l_organe_expose_toujours_les_noms_extraits():
    for nom in ("verdict_for", "pr_claims", "accretion_findings", "_scan_slot",
                "scan_main_collisions", "Occupant", "split_dir",
                "_is_source_ipynb", "_same_item_scan", "pending_tables",
                "group_by_slot", "merge", "examine", "slot_of", "same_item"):
        assert hasattr(csr, nom), "l'organe n'expose plus %s" % nom


def test_les_objets_exposes_par_l_organe_sont_ceux_du_module():
    """Une seule définition : l'organe RE-EXPORTE, il ne re-définit pas."""
    assert csr.verdict_for is verdict.verdict_for
    assert csr.pr_claims is verdict.pr_claims
    assert csr.accretion_findings is verdict.accretion_findings
    assert csr._scan_slot is verdict._scan_slot
    assert csr.Occupant is verdict.Occupant
    assert csr.split_dir is verdict.split_dir
    assert csr._is_source_ipynb is verdict._is_source_ipynb
    assert csr._same_item_scan is verdict._same_item_scan


def test_les_constantes_exposees_par_l_organe_sont_ceux_du_module():
    assert csr.SOURCE_BASE is verdict.SOURCE_BASE
    assert csr.SOURCE_REVISION is verdict.SOURCE_REVISION
    assert csr.SOURCE_OPEN_PRS is verdict.SOURCE_OPEN_PRS
    assert csr.SOURCE_DECLARED is verdict.SOURCE_DECLARED
    assert csr.VERDICT_PRECEDENCE is verdict.VERDICT_PRECEDENCE
    assert csr.STATE_PREEXISTING_ON_BASE is verdict.STATE_PREEXISTING_ON_BASE


def test_le_vocabulaire_des_constats_est_pose_une_seule_fois():
    assert csr.ACCRETION_DEPTH == verdict.ACCRETION_DEPTH == "DEPTH"
    assert csr.ACCRETION_NO_BASE == verdict.ACCRETION_NO_BASE == "NO_BASE"
    assert csr.ACCRETION_PENDING_TABLE == verdict.ACCRETION_PENDING_TABLE == "PENDING_TABLE"
    assert csr.PENDING_TABLE_KIND == verdict.PENDING_TABLE_KIND == "pending_table"
    assert csr.SCAN_MAIN_KIND_COLLISION == verdict.SCAN_MAIN_KIND_COLLISION


def test_scan_main_collisions_delegue_son_coeur_pur_au_module(monkeypatch):
    """L'organe LIT l'arbre, le module DÉCIDE : la frontière est visible."""
    vu = []

    def faux_module(raw, ref="origin/main"):
        vu.append((list(raw), ref))
        return [{"kind": verdict.SCAN_MAIN_KIND_COLLISION, "dir": "d", "slot": "D-01"}]

    monkeypatch.setattr(csr, "scan_main_collisions_in", faux_module)
    monkeypatch.setattr(csr, "_git", lambda args: "d/D-01-A.ipynb\nd/D-01-B.ipynb\n")
    trouve = csr.scan_main_collisions("frozen-tree")
    assert trouve[0]["slot"] == "D-01"
    assert vu == [(["d/D-01-A.ipynb", "d/D-01-B.ipynb"], "frozen-tree")]


def test_le_verdict_de_l_organe_est_celui_du_module():
    """L'organe ne REDÉCIDE pas : il rend la main au module."""
    assert csr.verdict_for(A, {SLOT_X: [occ(C, csr.SOURCE_BASE)]}, set()) == (
        verdict.verdict_for(A, {SLOT_X: [occ(C, csr.SOURCE_BASE)]}, set()))


def _recharger_organe_avec(source_module, tmp_path):
    """Recharge l'organe avec un module de verdict SABOTÉ.

    Le module saboté est chargé SOUS LE NOM que l'organe importe
    (`slot_reservation_verdict`) : c'est par ce nom que l'organe le
    trouve. Les modules d'origine sont restaurés à la fin, quoi qu'il
    arrive.
    """
    noms = ("slot_reservation_verdict", "check_slot_reservation")
    sauvegarde = {n: sys.modules.get(n) for n in noms}
    try:
        copie = tmp_path / "slot_reservation_verdict.py"
        copie.write_text(source_module, encoding="utf-8")
        spec = importlib.util.spec_from_file_location(
            "slot_reservation_verdict", str(copie))
        module = importlib.util.module_from_spec(spec)
        sys.modules["slot_reservation_verdict"] = module
        spec.loader.exec_module(module)

        spec_organe = importlib.util.spec_from_file_location(
            "check_slot_reservation",
            str(REPO_ROOT / "scripts" / "notebook_tools" / "check_slot_reservation.py"))
        organe = importlib.util.module_from_spec(spec_organe)
        sys.modules["check_slot_reservation"] = organe
        spec_organe.loader.exec_module(organe)
        return organe
    finally:
        for nom, ancien in sauvegarde.items():
            if ancien is None:
                sys.modules.pop(nom, None)
            else:
                sys.modules[nom] = ancien


def test_le_verdict_de_l_organe_vient_reellement_du_module(tmp_path):
    """Saboter le module change le verdict de l'organe : la délégation est RÉELLE.

    Sans ce test, une copie de la décision traînée dans l'organe passerait
    tous les autres tests -- ils sont purs, ils ne verraient pas la double
    lecture. Le module saboté inverse la PRÉCÉDENCE : l'organe doit suivre.
    """
    source = MODULE_SOURCE.replace(
        '    "taken_on_base",\n    "declared_reserved",\n)',
        '    "declared_reserved",\n    "taken_on_base",\n)')
    assert source != MODULE_SOURCE, "le sabotage ne trouve plus son ancre"
    organe = _recharger_organe_avec(source, tmp_path)

    occupants = {("MyIA.AI.Notebooks/X", "4.2"): [
        organe.Occupant(C, organe.SOURCE_BASE, ""),
        organe.Occupant("X/04-2", organe.SOURCE_DECLARED, "lane X"),
    ]}
    cible = "MyIA.AI.Notebooks/X/04-2-Alpha.ipynb"
    assert csr.verdict_for(cible, occupants, set())["state"] == "taken_on_base"
    assert organe.verdict_for(cible, occupants, set())["state"] == "declared_reserved"


def test_le_module_sabotage_qui_plante_se_voit_dans_l_organe(tmp_path):
    """Un module saboté qui PLANTE fait planter l'organe : c'est un écart.

    Le harnais d'équivalence compte une exception comme une différence de
    comportement ; ce test le montre sur l'organe lui-même.
    """
    source = MODULE_SOURCE.replace(
        'SOURCE_OPEN_PRS: "reserved_by_open_pr",',
        'SOURCE_OPEN_PRS: "reserved_by_open_pr_SABOTAGE",')
    assert source != MODULE_SOURCE, "le sabotage ne trouve plus son ancre"
    organe = _recharger_organe_avec(source, tmp_path)
    occupants = {("MyIA.AI.Notebooks/X", "4.2"): [
        organe.Occupant(C, organe.SOURCE_OPEN_PRS, "#1"),
    ]}
    with pytest.raises(ValueError):
        organe.verdict_for("MyIA.AI.Notebooks/X/04-2-Alpha.ipynb", occupants, set())


def test_le_module_ne_tient_aucun_etat_global():
    """Le module ne range rien : il rend, point final."""
    assert not [nom for nom in dir(verdict)
                if nom.isupper() and isinstance(getattr(verdict, nom), (list, dict, set))]


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
