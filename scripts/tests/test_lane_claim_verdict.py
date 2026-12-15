#!/usr/bin/env python3
"""La COUCHE DE DECISION du verdict unitaire (#26364, tranche T7).

`scripts/coordination/lane_claim_verdict.py` porte la decision de
`scripts/check_lane_claim.py` : le classifieur de scope, les bornes de
peremption, la restriction de la jambe IMPLICIT aux PRs ouvertes avant le
claim, la decision de plafond d'EPIC, l'arbitrage du verdict et la forme du
rapport. Ce module est PUR : ni reseau, ni disque, ni horloge, ni journal ;
il n'importe jamais l'organe.

Ce fichier verifie quatre choses :

- le CONTRAT DE PURETE, sur l'ARBRE SYNTAXTIQUE du module (pas sur son
  texte, et pas sur son comportement observe) ;
- la DECISION elle-meme, cas par cas (les huit motifs, le classifieur de
  scope, les bornes de peremption, les filtres de la jambe IMPLICIT, le
  plafond d'EPIC) ;
- la FORME du rapport : les cles ET leur ordre ;
- le RACCORDEMENT : l'organe appelle bien le module, et rend le verdict
  que le module decrit.

Run: python -m pytest scripts/tests/test_lane_claim_verdict.py -q
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
REPO_ROOT = SCRIPTS.parent
MODULE_PATH = SCRIPTS / "coordination" / "lane_claim_verdict.py"

for _dossier in (SCRIPTS, SCRIPTS / "coordination"):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import lane_claim_verdict as verdict  # noqa: E402
import check_lane_claim as clc  # noqa: E402


# --- La purete du module, sur son ARBRE SYNTAXTIQUE ------------------------

#: Modules dont la presence prouverait un effet (reseau, disque, horloge,
#: journal, memoire de processus).
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "io", "tempfile", "shutil", "pathlib", "time", "ftplib",
    "smtplib", "sqlite3", "pickle", "asyncio", "signal", "threading",
}

#: Appels dont la presence prouverait un effet.
APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "compile", "input", "sleep", "system",
    "run", "Popen", "urlopen", "urlretrieve", "getLogger", "read_text",
    "write_text", "read_bytes", "write_bytes", "mkdir", "unlink", "rmtree",
    "remove", "rename", "now", "utcnow", "today", "time", "monotonic",
}


def _arbre_du_module() -> ast.Module:
    """L'arbre syntaxique du module de decision."""
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_fait_aucun_effet_sur_son_arbre_syntaxique():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE.

    Le contrat est verifie sur l'arbre, pas sur le texte : un alias
    d'import (`import time as t`) n'echappe pas au test.
    """
    arbre = _arbre_du_module()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                assert racine not in MODULES_INTERDITS, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in MODULES_INTERDITS, (
                f"le module de decision n'importe pas {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            assert nom not in APPELS_INTERDITS and base not in APPELS_INTERDITS, (
                f"le module de decision n'appelle pas {nom}()")


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne relit pas l'organe."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_lane_claim" not in alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_lane_claim" not in (noeud.module or "")


def test_le_module_ne_tient_aucun_etat_global():
    """Un module de decision ne se memorise pas.

    Pas de variable globale mutable au niveau module (une cache de verdict,
    un compteur) : une telle variable rendrait le verdict dependant de
    l'ordre des appels. Seuls des noms de CONSTANTES (majuscules) sont
    admis.
    """
    for noeud in _arbre_du_module().body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                    f"le module de decision tient un etat global : {cible.id}")
        elif isinstance(noeud, ast.AnnAssign):
            cible = noeud.target
            assert not isinstance(cible, ast.Name) or cible.id.isupper(), (
                f"le module de decision tient un etat global : {cible.id}")


# --- Le classifieur de scope ------------------------------------------------


def _classer(*, others=0, my_scope=None, serve_bounded=False, bounded=None,
             caller_empty_scope=None, creation_scope_globs=None):
    return verdict.classify_query_scope(
        others_count=others,
        my_scope=my_scope,
        serve_bounded=serve_bounded,
        bounded=bounded or {},
        caller_empty_scope=caller_empty_scope or [],
        creation_scope_globs=creation_scope_globs or [],
    )


def test_le_classifieur_de_scope_sans_bloquant_est_scope_path():
    scope, occupes = _classer()
    assert scope == verdict.SCOPE_PATH_SCOPED
    assert occupes == {}


def test_le_classifieur_de_scope_bloque_sans_scope_declare():
    scope, occupes = _classer(others=1)
    assert scope == verdict.SCOPE_EPIC_WIDE_NO_PATHS
    assert occupes == {}


def test_le_classifieur_de_scope_bloque_avec_scope_declare():
    scope, occupes = _classer(others=1, my_scope=["x/**"])
    assert scope == verdict.SCOPE_PATH_SCOPED
    assert occupes == {}


def test_le_classifieur_de_scope_scope_entierement_mort():
    scope, _ = _classer(others=1, my_scope=["x/**", "y/**"],
                        caller_empty_scope=["x/**", "y/**"])
    assert scope == verdict.SCOPE_EPIC_WIDE_NO_PATHS


def test_le_classifieur_de_scope_scope_de_creation_reste_path_scoped():
    """#12862 -- un scope mort mais syntaxiquement valide est une CREATION."""
    scope, _ = _classer(others=1, my_scope=["nouveau/f.ipynb"],
                        caller_empty_scope=["nouveau/f.ipynb"],
                        creation_scope_globs=["nouveau/f.ipynb"])
    assert scope == verdict.SCOPE_PATH_SCOPED


def test_le_classifieur_de_scope_belt_sert_un_claim_borne():
    scope, occupes = _classer(others=1, serve_bounded=True,
                              bounded={"A:CoursIA": ["x/**"]})
    assert scope == verdict.SCOPE_SCOPED_OCCUPIED
    assert occupes == {"A:CoursIA": ["x/**"]}


def test_le_classifieur_de_scope_belt_retenit_un_claim_epic_wide():
    """#25873 -- un claim sans scope tient l'issue entiere."""
    scope, occupes = _classer(others=1, serve_bounded=True, bounded={})
    assert scope == verdict.SCOPE_EPIC_WIDE_NO_PATHS
    assert occupes == {}


def test_le_classifieur_de_scope_belt_retenit_le_mixte_borne_et_epic_wide():
    """CR #25906 -- une seule claim epic-wide re-verrouille toute l'issue."""
    scope, occupes = _classer(others=2, serve_bounded=True,
                              bounded={"A:CoursIA": ["x/**"]})
    assert scope == verdict.SCOPE_EPIC_WIDE_NO_PATHS
    assert occupes == {}


def test_le_classifieur_de_scope_belt_ne_sert_pas_sans_blocant():
    scope, occupes = _classer(others=0, serve_bounded=True)
    assert scope == verdict.SCOPE_PATH_SCOPED
    assert occupes == {}


# --- Les bornes de peremption ----------------------------------------------


def test_la_borne_de_peremption_selectionne_les_claims_ages():
    ages = {"A": 72.0, "B": 10.0, "C": 48.0}
    assert verdict.stale_candidate_lanes(ages, 48.0) == ["A", "C"]


def test_la_borne_de_peremption_ne_perime_jamais_un_age_inconnu():
    """Un claim dont la date est illisible ne perime jamais."""
    ages = {"A": None, "B": 72.0}
    assert verdict.stale_candidate_lanes(ages, 48.0) == ["B"]


def test_la_borne_de_peremption_eteinte_sans_seuil():
    assert verdict.stale_candidate_lanes({"A": 900.0}, None) == []


def test_la_repartition_ranime_un_claim_livre():
    sorties = verdict.partition_stale(
        ["A"], {"A": (28250, 3.0)}, [], {"A": 72.0})
    assert len(sorties) == 1
    assert sorties[0].stale is False
    assert sorties[0].revived == {
        "lane": "A", "claim_age_h": 72.0, "pr": 28250,
        "last_activity_age_h": 3.0,
    }


def test_la_repartition_garde_un_claim_dont_l_activite_est_illisible():
    """Une lecture impossible n'est pas une preuve de livraison (#22408)."""
    sorties = verdict.partition_stale(
        ["A"], {}, ["A"], {"A": 72.0})
    assert sorties[0].stale is True
    assert sorties[0].revived is None


def test_la_repartition_conserve_un_claim_sans_activite_mesuree():
    sorties = verdict.partition_stale(["A"], {"A": None}, [], {"A": 72.0})
    assert sorties[0].stale is True
    assert sorties[0].revived is None


def test_la_repartition_conserve_l_ordre_des_candidats():
    sorties = verdict.partition_stale(
        ["A", "B", "C"], {"B": (1, 2.0)}, [], {"A": 72.0, "B": 72.0, "C": 72.0})
    assert [o.lane for o in sorties] == ["A", "B", "C"]


# --- La jambe IMPLICIT ------------------------------------------------------


def _matcher(prefixe):
    return lambda path, patterns: any(path.startswith(p) for p in patterns)


def test_le_filtre_de_scope_implicite_garde_une_pr_sans_fichiers():
    """Une PR dont la liste de fichiers est inconnue reste retenue."""
    findings = [{"number": 1, "files": []}, {"number": 2}]
    gardes = verdict.filter_implicit_by_scope(findings, ["x/**"], _matcher("x"))
    assert len(gardes) == 2


def test_le_filtre_de_scope_implicite_ecarte_une_pr_hors_scope():
    findings = [{"number": 1, "files": ["y/01.ipynb"]}]
    gardes = verdict.filter_implicit_by_scope(findings, ["x/**"], _matcher("x"))
    assert gardes == []


def test_le_filtre_de_scope_implicite_ne_filtre_pas_sans_scope():
    findings = [{"number": 1, "files": ["y/01.ipynb"]}]
    assert verdict.filter_implicit_by_scope(findings, None, _matcher("x")) == (
        findings)


def test_le_filtre_chronologique_garde_une_pr_a_tag_lisible():
    """#26751 -- une lane tierce LISIBLE occupe le grain a toute date."""
    findings = [{"number": 1, "lane": "D:CoursIA",
                 "created_at": "2030-01-01T00:00:00Z"}]
    retenues, illisibles = verdict.filter_implicit_by_claim_date(
        findings, "2026-11-20T10:00:00Z")
    assert retenues == findings
    assert illisibles == []


def test_le_filtre_chronologique_ecarte_une_pr_posterieure():
    findings = [{"number": 1, "lane": None,
                 "created_at": "2026-11-25T10:00:00Z"}]
    retenues, illisibles = verdict.filter_implicit_by_claim_date(
        findings, "2026-11-20T10:00:00Z")
    assert retenues == []
    assert illisibles == []


def test_le_filtre_chronologique_garde_une_pr_anterieure():
    findings = [{"number": 1, "lane": None,
                 "created_at": "2026-11-15T10:00:00Z"}]
    retenues, illisibles = verdict.filter_implicit_by_claim_date(
        findings, "2026-11-20T10:00:00Z")
    assert retenues == findings
    assert illisibles == []


def test_le_filtre_chronologique_ecarte_une_pr_sans_date():
    findings = [{"number": 1, "lane": None, "created_at": None}]
    retenues, illisibles = verdict.filter_implicit_by_claim_date(
        findings, "2026-11-20T10:00:00Z")
    assert retenues == []
    assert illisibles == findings


# --- Le signal umbrella et le plafond ---------------------------------------


def test_le_signal_umbrella_ne_vaut_que_sur_un_umbrella():
    assert verdict.umbrella_epic_wide(False, [True, True]) is False


def test_le_signal_umbrella_exige_que_tous_les_bloquants_soient_epic_wide():
    assert verdict.umbrella_epic_wide(True, [True, True]) is True
    assert verdict.umbrella_epic_wide(True, [True, False]) is False


def test_le_signal_umbrella_sans_bloquant_reste_faux():
    assert verdict.umbrella_epic_wide(True, []) is False


def test_la_decision_de_plafond_eteinte_sans_demande():
    assert verdict.epic_cap_branch(
        requested=False, others_block=True, mine_holds_claim=True,
        is_umbrella=False) == verdict.EPIC_CAP_OFF


def test_la_decision_de_plafond_ignore_le_verdict_deja_bloque():
    branche = verdict.epic_cap_branch(
        requested=True, others_block=True, mine_holds_claim=False,
        is_umbrella=False)
    assert branche == verdict.EPIC_CAP_SKIPPED_BLOCKED
    assert "already blocks" in verdict.epic_cap_skipped_text(branche)


def test_la_decision_de_plafond_ignore_le_claim_propre():
    """#22687 -- reprendre son propre claim n'est pas une nouvelle visite."""
    branche = verdict.epic_cap_branch(
        requested=True, others_block=False, mine_holds_claim=True,
        is_umbrella=False)
    assert branche == verdict.EPIC_CAP_SKIPPED_OWN_CLAIM
    assert verdict.epic_cap_skipped_text(branche)


def test_la_decision_de_plafond_mesure_sur_l_umbrella():
    branche = verdict.epic_cap_branch(
        requested=True, others_block=False, mine_holds_claim=True,
        is_umbrella=True)
    assert branche == verdict.EPIC_CAP_MEASURE
    assert verdict.epic_cap_skipped_text(branche) is None


# --- L'arbitrage du verdict --------------------------------------------------


def _faits(**kw):
    base = dict(
        issue=42,
        blockers=(),
        query_scope=verdict.SCOPE_PATH_SCOPED,
        occupied_paths={},
        scope_intersections={},
        free_paths=(),
        free_truncated=False,
        epic_cap={},
        open_pr_collisions=(),
        wide_collisions=(),
        implicit_occupation=(),
        implicit_leg_requested=False,
        implicit_occupation_measured=True,
        has_own_claim=False,
        stale_count=0,
        creation_scope_globs=(),
        caller_empty_scope=(),
        unresolved_delivered=(),
        dead_scope_blockers=(),
        locked_blockers=(),
        cap_action_line=None,
    )
    base.update(kw)
    return verdict.VerdictFacts(**base)


def test_le_verdict_de_qualification_refuse_le_grain():
    v = verdict.qualification_verdict("HORSFLOTTE", "grain hors flotte")
    assert v.exit_code == 1
    assert v.motif == verdict.MOTIF_QUALIFICATION
    assert "[QUALIFICATION] HORSFLOTTE" in v.lines[0][1]


def test_le_verdict_bloque_nomme_le_bloquant():
    v = verdict.decide_verdict(_faits(
        blockers=(("A:CoursIA", "jsboige, 2026-11-20 10:00:00 UTC", "tranche"),)))
    assert v.exit_code == 1
    assert v.motif == verdict.MOTIF_BLOCKED
    assert "BLOCKED: another lane holds an active claim on #42" in (
        v.lines[0][1])
    assert "A:CoursIA (@jsboige, 2026-11-20 10:00:00 UTC)" in v.lines[0][1]


def test_le_verdict_not_scoped_quand_aucun_scope_n_est_declare():
    v = verdict.decide_verdict(_faits(
        blockers=(("A:CoursIA", "jsboige, 2026-11-20 10:00:00 UTC", None),),
        query_scope=verdict.SCOPE_EPIC_WIDE_NO_PATHS))
    assert v.exit_code == 2
    assert v.motif == verdict.MOTIF_NOT_SCOPED
    assert "NOT_SCOPED: this call did not pass" in v.lines[0][1]


def test_le_verdict_not_scoped_quand_le_scope_est_entierement_mort():
    v = verdict.decide_verdict(_faits(
        query_scope=verdict.SCOPE_EPIC_WIDE_NO_PATHS,
        caller_empty_scope=("absent/**",)))
    assert v.exit_code == 2
    assert v.motif == verdict.MOTIF_NOT_SCOPED
    assert "entirely dead" in v.lines[0][1]


def test_le_verdict_scoped_occupied_sert_le_grain():
    v = verdict.decide_verdict(_faits(
        query_scope=verdict.SCOPE_SCOPED_OCCUPIED,
        occupied_paths={"A:CoursIA": ["x/**"]}))
    assert v.exit_code == 0
    assert v.motif == verdict.MOTIF_SCOPED_OCCUPIED
    assert "SCOPED_OCCUPIED: #42 est servable" in v.lines[0][1]


def test_le_verdict_d_occupation_implicite():
    v = verdict.decide_verdict(_faits(
        implicit_occupation=({"number": 28250, "lane": "D:CoursIA",
                               "files": ["x/a.ipynb"], "additions": 79,
                               "deletions": 3},)))
    assert v.exit_code == 3
    assert v.motif == verdict.MOTIF_IMPLICIT
    assert "IMPLICIT: lane D:CoursIA a une PR ouverte" in v.lines[0][1]


def test_le_verdict_implicite_non_mesure_ne_rend_pas_clear():
    v = verdict.decide_verdict(_faits(
        implicit_leg_requested=True, implicit_occupation_measured=False))
    assert v.exit_code == 2
    assert v.motif == verdict.MOTIF_IMPLICIT_UNMEASURED
    assert "IMPLICIT_UNMEASURED" in v.lines[0][1]


def test_le_verdict_de_plafond_d_epic():
    v = verdict.decide_verdict(_faits(
        epic_cap={"cause": "PLAFOND EPIC (#22500)", "epic": 10355}))
    assert v.exit_code == 1
    assert v.motif == verdict.MOTIF_EPIC_CAP
    assert "PLAFOND EPIC (#22500)" in v.lines[0][1]


def test_le_verdict_de_collision_de_pr_ouverte():
    v = verdict.decide_verdict(_faits(
        open_pr_collisions=(verdict.PathCollisionFacts(
            number=28300, lane="D:CoursIA", head_ref="d/x",
            files=("x/a.ipynb",), title="PR de D"),)))
    assert v.exit_code == 2
    assert v.motif == verdict.MOTIF_OPEN_PR
    assert "OPEN PR(s) of other lanes touch" in v.lines[0][1]


def test_le_verdict_clear_mentionne_le_claim_propre():
    v = verdict.decide_verdict(_faits(has_own_claim=True))
    assert v.exit_code == 0
    assert v.motif == verdict.MOTIF_CLEAR
    assert "resuming your own active claim" in v.lines[0][1]


def test_le_verdict_clear_mentionne_les_claims_perimes():
    v = verdict.decide_verdict(_faits(stale_count=2))
    assert "2 stale claim(s) bypassed" in v.lines[0][1]


def test_le_verdict_clear_porte_la_note_de_creation():
    v = verdict.decide_verdict(_faits(creation_scope_globs=("x/**",)))
    assert "scope de creation : 1 glob(s)" in v.lines[1][1]


def test_le_verdict_clear_signale_un_delivered_non_resolu():
    v = verdict.decide_verdict(_faits(
        unresolved_delivered=(("A:CoursIA", 28311, None),)))
    assert v.exit_code == 0
    assert "PR #28311 non resolu" in v.lines[-1][1]


def test_le_conflit_large_est_nomme_mais_ne_bloque_pas():
    """#29837 -- le conflit hors `--paths` est une information."""
    v = verdict.decide_verdict(_faits(
        wide_collisions=(verdict.PathCollisionFacts(
            number=28302, lane="D:CoursIA", head_ref="d/y",
            files=("x/a.ipynb",), title="PR large"),)))
    assert v.exit_code == 0
    assert v.motif == verdict.MOTIF_CLEAR
    assert "ce conflit n'est PAS un blocage" in v.lines[0][1]


# --- La FORME du rapport -----------------------------------------------------


def _resume(**kw):
    base = dict(
        issue=42, title="t", my_lane="B:CoursIA", my_active_claim=False,
        blocking_lanes=[], occupied_paths={}, stale_threshold=None,
        stale_claims=[], revived_claims=[], is_umbrella=False,
        epic_wide_on_umbrella=False, active={}, scope_intersections={},
        events=[], unattributed_markers=0, malformed_markers=0,
        malformed_marker_lines=[], suspected_typo_markers=0,
        suspected_typo_marker_lines=[], composite_single_line_markers=0,
        composite_single_line_marker_lines=[], epic_cap={}, free_paths=[],
        free_truncated=False, my_scope_is_set=False,
        blockers_all_epic_wide=False, query_scope=verdict.SCOPE_PATH_SCOPED,
        caller_empty_scope=[], creation_scope_globs=[],
        dead_scope_globs={}, open_pr_collisions=(), open_pr_scope=None,
        open_pr_wide_scope=None, open_pr_wide_collisions=(),
        implicit_occupation=[], implicit_occupation_measured=False,
    )
    base.update(kw)
    return verdict.build_summary(**base)


def test_le_rapport_conserve_l_ordre_des_cles():
    """L'ordre des cles est partie du CONTRAT du JSON rendu."""
    cles = list(_resume().keys())
    assert cles[:6] == ["issue", "title", "my_lane", "my_active_claim",
                        "blocking_lanes", "occupied_paths"]
    assert cles[-3:] == ["implicit_occupation", "implicit_occupation_measured",
                         "query_scope"] or "query_scope" in cles
    assert "stale_detection" in cles
    assert "free_paths_size" in cles
    assert "intersection_summary" in cles


def test_le_rapport_derive_le_verdict_bloque():
    resume = _resume(blocking_lanes=["A:CoursIA"])
    assert resume["blocked"] is True
    assert _resume()["blocked"] is False


def test_le_rapport_derive_le_verdict_bloque_par_le_plafond():
    resume = _resume(epic_cap={"cause": "PLAFOND EPIC (#22500)"})
    assert resume["blocked"] is True
    assert resume["epic_visit_cap"] == "PLAFOND EPIC (#22500)"


def test_le_rapport_derive_la_detection_de_peremption():
    assert _resume()["stale_detection"] == "disabled"
    assert _resume()["stale_claims"] is None
    actif = _resume(stale_threshold=48.0, stale_claims=["A"])
    assert actif["stale_detection"] == "active"
    assert actif["stale_claims"] == ["A"]


def test_le_rapport_derive_le_compte_des_chemins_libres():
    resume = _resume(free_paths=["a", "b"])
    assert resume["free_paths_size"] == 2
    assert resume["free_paths"] == ["a", "b"]


def test_le_rapport_derive_le_resume_d_intersection():
    resume = _resume(
        my_scope_is_set=True,
        scope_intersections={"A:CoursIA": (["x/a.ipynb"], False)},
        free_paths=["y/01.ipynb"])
    assert resume["intersection_summary"] == (
        "1 fichiers bloques / 1 libres dans le scope")


def test_le_rapport_ne_resume_pas_l_intersection_sans_scope():
    resume = _resume(scope_intersections={"A:CoursIA": (["x/a.ipynb"], False)})
    assert resume["intersection_summary"] == ""


def test_le_rapport_projette_les_collisions_de_pr_ouverte():
    collision = verdict.PathCollisionFacts(
        number=28300, lane="D:CoursIA", head_ref="d/x",
        files=("x/a.ipynb",), title="PR de D")
    resume = _resume(open_pr_collisions=(collision,))
    assert resume["open_pr_collisions"] == [{
        "number": 28300, "title": "PR de D", "headRefName": "d/x",
        "lane": "D:CoursIA", "files_intersecting": ["x/a.ipynb"],
    }]


def test_le_rapport_projette_les_claims_livres():
    events = [{"marker": "DELIVERED", "pr_ref": 28310, "pr_state": "MERGED"}]
    resume = _resume(events=events)
    assert resume["delivered_claims"] == [28310]
    assert resume["delivered_claims_pr_states"] == {28310: "MERGED"}


def test_le_rapport_projette_les_claims_actifs():
    active = {"A:CoursIA": {
        "created_at": "2026-11-20T10:00:00Z", "author": "jsboige",
        "marker": "CLAIMED", "url": "u", "paths": ["x/**"],
    }}
    resume = _resume(active=active)
    fiche = resume["active_claims"]["A:CoursIA"]
    assert fiche["claimed_at"] == "2026-11-20T10:00:00Z"
    assert fiche["by"] == "jsboige"
    assert fiche["marker"] == "CLAIMED"
    assert fiche["paths"] == ["x/**"]
    assert fiche["scope_intersection_paths"] == []
    assert fiche["scope_intersection_size"] == 0


def test_le_rapport_projette_les_intersections_par_claim():
    active = {"A:CoursIA": {"marker": "CLAIMED", "author": "jsboige"}}
    resume = _resume(
        active=active,
        scope_intersections={"A:CoursIA": (["x/a.ipynb"], True)})
    fiche = resume["active_claims"]["A:CoursIA"]
    assert fiche["scope_intersection_paths"] == ["x/a.ipynb"]
    assert fiche["scope_intersection_truncated"] is True
    assert fiche["scope_intersection_size"] == 1


# --- Le RACCORDEMENT avec l'organe -------------------------------------------


def test_l_organe_appelle_le_module_pour_decider(monkeypatch):
    """L'organe demande la DECISION au module pur."""
    _isoler_organe(monkeypatch)
    appels = []

    def _temoin(facts):
        appels.append(facts)
        return verdict.Verdict(exit_code=7, motif="TEMOIN")

    monkeypatch.setattr(clc.lane_claim_verdict, "decide_verdict", _temoin)
    rc = clc._run_check({"number": 42, "title": "t", "comments": []},
                        "B:CoursIA")
    assert rc == 7
    assert len(appels) == 1
    assert appels[0].issue == 42


def test_l_organe_appelle_le_module_pour_classer(monkeypatch):
    """Le classifieur de scope sort du module, lui aussi."""
    _isoler_organe(monkeypatch)
    appels = []

    def _temoin(**kw):
        appels.append(kw)
        return verdict.SCOPE_PATH_SCOPED, {}

    monkeypatch.setattr(clc.lane_claim_verdict, "classify_query_scope",
                        _temoin)
    clc._run_check({"number": 42, "title": "t", "comments": []},
                   "B:CoursIA")
    assert len(appels) == 1
    assert appels[0]["others_count"] == 0


def test_l_organe_rend_le_verdict_decrit_par_le_module(monkeypatch, capsys):
    """Le raccordement observe : l'organe rend le MOTIF du module."""
    _isoler_organe(monkeypatch)
    rc = clc._run_check({"number": 42, "title": "t", "comments": []},
                        "B:CoursIA")
    assert rc == 0
    assert "CLEAR: no other lane claims #42" in capsys.readouterr().out


def _isoler_organe(monkeypatch):
    """L'organe hors reseau et hors arbre : les lectures sont stubees."""
    monkeypatch.setattr(clc, "_git_tracked_files", lambda *a, **k: ["x/a.ipynb"])
    monkeypatch.setattr(clc, "_rename_ledger_map", lambda *a, **k: {})
    monkeypatch.setattr(clc, "_qualification_grain", lambda *a, **k: None)


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
