#!/usr/bin/env python3
"""La DECISION d'adjacence des variations, testee en pur (#26364, tranche T7).

`scripts/ci/variation_adjacency_decision.py` porte la decision de l'organe
`scripts/ci/variation_adjacency_guard.py` : le verdict d'adjacence G-VAR-3,
la lecture d'un marqueur de derogation, le predecesseur reel dans la sequence
mergee, sa borne de fraicheur et la neutralisation des surfaces de code.
Ce sont des fonctions PURES -- ni disque, ni reseau, ni horloge, ni journal,
ni code de sortie : elles recoivent du texte ou des structures deja lues et
rendent des structures.

Ce que ces tests prouvent :

  * les branches du VERDICT d'adjacence : absence de tag, premier grain,
    genres differents, adjacence LIGHT bloquee sur sequence mesuree,
    adjacence declaree non mesuree, exemption de lane, derogation valide,
    derogation rejetee, exemption MED/DEEP a fichiers disjoints, advisories ;
  * la lecture des COMMENTAIRES : marqueur valide, marqueur malforme,
    marqueur entre backticks, bloc de code, marqueur d'un worker ;
  * le PREDECESSEUR : resolution sur la sequence mergee, candidat le plus
    recent, lane etrangere ignoree, fenetre absente ou vide ;
  * la BORNE de fraicheur `sequence_as_of` ;
  * le module ne parle a PERSONNE : verifie sur son ARBRE SYNTAXIQUE ;
  * l'organe ne REDEFINIT pas une fonction deplacee et reexpose les noms :
    le contrat public ne change pas.

Run: python -m pytest scripts/ci/tests/test_variation_adjacency_decision.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import variation_adjacency_decision as dec  # noqa: E402
import variation_adjacency_guard as vag  # noqa: E402

LANE = "myia-po-2026:CoursIA"
BODY_DOCS = f"Grain: LIGHT/docs -- lane {LANE} -- prev: LIGHT/docs #11134"
BODY_GUARD = f"Grain: LIGHT/guard -- lane {LANE} -- prev: LIGHT/guard #11134"
BODY_DIFF = f"Grain: LIGHT/docs -- lane {LANE} -- prev: MED/notebook-python"
BODY_MED = f"Grain: MED/notebook-lean -- lane {LANE} -- prev: MED/notebook-lean #1200"
BODY_EXEMPT = "Grain: LIGHT/guard -- lane myia-ai-01:CoursIA-2 -- prev: LIGHT/guard #26715"


# --- 1. le verdict : absence, premier grain, genres differents -------------


def test_absence_de_tag_rend_un_verdict_non_adjacent():
    v = dec.check("Some body with no Grain tag at all.")
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["adjacent"] is False
    assert v["genre"] is None


def test_entrees_vides_ne_levent_pas():
    assert dec.check(None)["guard_pass"] is True
    assert dec.check("")["guard_pass"] is True


def test_premier_grain_exempte_de_predecesseur():
    v = dec.check(f"Grain: LIGHT/docs -- lane {LANE} -- prev: none (premier grain)")
    assert v["guard_pass"] is True
    assert v["adjacent"] is False
    assert v["prev_genre"] is None


def test_prev_absent_n_est_pas_un_second_red():
    v = dec.check(f"Grain: LIGHT/docs -- lane {LANE}")
    assert v["guard_pass"] is True
    assert v["adjacent"] is False


def test_genres_differents_ne_sont_pas_adjacents():
    v = dec.check(BODY_DIFF)
    assert v["guard_pass"] is True
    assert v["adjacent"] is False
    assert "genres differ" in v["reason"]


# --- 2. le verdict : l'adjacence LIGHT -------------------------------------


def test_11136_adjacence_light_mesuree_bloque():
    v = dec.check(BODY_DOCS, merged_prev=("docs", 11134))
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert v["adjacent"] is True
    assert v["genre"] == "docs" and v["prev_genre"] == "docs"
    assert v["prev_source"] == "merged-sequence"
    assert v["overridden"] is False
    assert "UN AUTRE genre" in v["reason"]


def test_adjacence_light_declaree_est_non_mesuree_et_advisory():
    v = dec.check(BODY_DOCS)
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["unmeasured"] is True
    assert v["prev_source"] == "declared"


def test_lane_designee_exemptee_sur_sequence_mesuree():
    v = dec.check(BODY_EXEMPT, merged_prev=("guard", 26715))
    assert v["guard_pass"] is True
    assert v["lane_exempt"] is True
    assert v["adjacent"] is True


def test_controle_negatif_lane_non_inscrite_reste_bloquee():
    corps = BODY_EXEMPT.replace("myia-ai-01:CoursIA-2", LANE)
    v = dec.check(corps, merged_prev=("guard", 26715))
    assert v["guard_pass"] is False
    assert v["blocking"] is True
    assert "lane_exempt" not in v


def test_adjacence_med_est_advisory():
    v = dec.check(BODY_MED, merged_prev=("notebook-lean", 1200))
    assert v["guard_pass"] is True
    assert v["blocking"] is False
    assert v["adjacent"] is True
    assert "advisory" in v["reason"]


def test_exemption_med_deep_a_fichiers_disjoints():
    corps = ("Grain: MED/docs -- lane " + LANE
             + " -- prev: MED/docs #1200")
    v = dec.check(corps, merged_prev=("docs", 1200),
                  prev_files={"a.py"}, current_files={"b.py"})
    assert v["guard_pass"] is True
    assert v["exempted"] is True
    assert "14357" in v["reason"]


def test_exemption_refusee_si_les_fichiers_se_recouvrent():
    corps = ("Grain: MED/docs -- lane " + LANE
             + " -- prev: MED/docs #1200")
    v = dec.check(corps, merged_prev=("docs", 1200),
                  prev_files={"a.py"}, current_files={"a.py"})
    assert "exempted" not in v
    assert v["blocking"] is True


# --- 3. la derogation coordinateur dans check ------------------------------


def test_derogation_valide_leve_l_adjacence():
    ov = {"author": "myia-ai-01", "lane": LANE, "next_genre": "test"}
    v = dec.check(BODY_GUARD, merged_prev=("guard", 11675), override=ov)
    assert v["guard_pass"] is True
    assert v["overridden"] is True
    assert v["override_next"] == "test"


def test_derogation_qui_nomme_le_genre_bloque_est_rejetee():
    ov = {"author": "myia-ai-01", "lane": LANE, "next_genre": "guard"}
    v = dec.check(BODY_GUARD, merged_prev=("guard", 11675), override=ov)
    assert v["guard_pass"] is False
    assert v["override_rejected"]["reason"].startswith("next: guard")


def test_derogation_malformee_est_annoncee():
    ov = {"author": "myia-ai-01", "lane": None,
          "malformed": "`next:` manquant (aucun remplacant nomme)"}
    v = dec.check(BODY_GUARD, merged_prev=("guard", 11675), override=ov)
    assert v["guard_pass"] is False
    assert v["override_rejected"]["author"] == "myia-ai-01"


# --- 4. parse_override ------------------------------------------------------


def test_parse_override_absent_rend_none():
    assert dec.parse_override(None) is None
    assert dec.parse_override([]) is None


def test_parse_override_marqueur_coordinateur_valide():
    ov = dec.parse_override([{"author": "myia-ai-01",
                             "body": "[G-VAR-3 OVERRIDE] lane " + LANE
                                     + " -- next: test"}])
    assert ov["author"] == "myia-ai-01"
    assert ov["lane"] == LANE
    assert ov["next_genre"] == "test"


def test_parse_override_marqueur_d_un_worker_est_ignore():
    ov = dec.parse_override([{"author": LANE,
                             "body": "[G-VAR-3 OVERRIDE] lane " + LANE
                                     + " -- next: test"}])
    assert ov is None


def test_parse_override_marqueur_malforme_est_nomme():
    ov = dec.parse_override([{"author": "myia-ai-01",
                             "body": "[G-VAR-3 OVERRIDE] lane " + LANE}])
    assert ov["malformed"] == "`next:` manquant (aucun remplacant nomme)"


def test_parse_override_marqueur_entre_backticks_est_deballe():
    corps = ("`[G-VAR-3 OVERRIDE] lane " + LANE + " -- next: test`")
    ov = dec.parse_override([{"author": "myia-ai-01", "body": corps}])
    assert ov is not None and ov["next_genre"] == "test"


def test_parse_override_marqueur_en_bloc_de_code_est_ignore():
    corps = "```\n[G-VAR-3 OVERRIDE] lane " + LANE + " -- next: test\n```"
    assert dec.parse_override([{"author": "myia-ai-01", "body": corps}]) is None


def test_parse_override_garde_le_dernier_marqueur_valide():
    comments = [
        {"author": "myia-ai-01", "body": "[G-VAR-3 OVERRIDE] lane " + LANE + " -- next: test"},
        {"author": "myia-ai-01", "body": "[G-VAR-3 OVERRIDE] relu dans la discussion"},
    ]
    ov = dec.parse_override(comments)
    assert ov is not None and ov["next_genre"] == "test"


# --- 5. _strip_code_spans ---------------------------------------------------


def test_strip_code_spans_neutralise_les_blocs_et_les_fragments():
    assert dec._strip_code_spans("```py\ncode\n```") == " "
    assert dec._strip_code_spans("voir `x` ici") == "voir   ici"


def test_strip_code_spans_deballe_un_override_complet():
    corps = "`[G-VAR-3 OVERRIDE] lane " + LANE + " -- next: test`"
    assert "[G-VAR-3 OVERRIDE]" in dec._strip_code_spans(corps)


# --- 6. resolve_merged_prev_genre et sequence_as_of ------------------------


def test_resolve_prend_le_merge_le_plus_recent_de_la_lane():
    prs = [
        {"number": 10, "mergedAt": "2026-08-20T08:00:00Z",
         "body": f"Grain: LIGHT/docs -- lane {LANE} -- prev: none (premier grain)"},
        {"number": 12, "mergedAt": "2026-08-20T10:00:00Z",
         "body": f"Grain: MED/guard -- lane {LANE} -- prev: LIGHT/docs #10"},
    ]
    assert dec.resolve_merged_prev_genre(prs, LANE) == ("guard", 12)


def test_resolve_ignore_les_autres_lanes_et_les_corps_sans_tag():
    prs = [
        {"number": 20, "mergedAt": "2026-08-21T10:00:00Z",
         "body": "Grain: LIGHT/docs -- lane myia-po-2027:CoursIA -- prev: none (premier grain)"},
        {"number": 21, "mergedAt": "2026-08-21T11:00:00Z", "body": "sans tag"},
    ]
    assert dec.resolve_merged_prev_genre(prs, LANE) == (None, None)


def test_resolve_fenetre_absente_rend_none():
    assert dec.resolve_merged_prev_genre(None, LANE) == (None, None)
    assert dec.resolve_merged_prev_genre([], LANE) == (None, None)


def test_sequence_as_of_prend_le_max_iso():
    prs = [{"mergedAt": "2026-08-20T08:00:00Z"},
           {"mergedAt": "2026-08-21T09:00:00Z"},
           {"mergedAt": None}]
    assert dec.sequence_as_of(prs) == "2026-08-21T09:00:00Z"
    assert dec.sequence_as_of(None) is None
    assert dec.sequence_as_of([]) is None


# --- 7. le contrat public : l'organe ne redefinit pas ----------------------


FONCTIONS_DEPLACEES = ("check", "parse_override", "resolve_merged_prev_genre",
                       "sequence_as_of", "_strip_code_spans")
ORGANE = REPO_ROOT / "scripts" / "ci" / "variation_adjacency_guard.py"


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    arbre = ast.parse(ORGANE.read_text(encoding="utf-8"))
    definies = {noeud.name for noeud in arbre.body
                if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))}
    assert not (definies & set(FONCTIONS_DEPLACEES)), sorted(definies)


def test_l_organe_reexpose_les_noms_du_module():
    for nom in FONCTIONS_DEPLACEES:
        assert hasattr(vag, nom), nom
        assert getattr(vag, nom) is getattr(dec, nom), nom
    assert vag.COORDINATOR_LOGINS is dec.COORDINATOR_LOGINS
    assert vag.OVERRIDE_EXPECTED_FORM == dec.OVERRIDE_EXPECTED_FORM


def test_l_organe_et_le_module_rendent_le_meme_verdict():
    v_organe = vag.check(BODY_DOCS, merged_prev=("docs", 11134))
    v_module = dec.check(BODY_DOCS, merged_prev=("docs", 11134))
    assert v_organe == v_module


# --- 8. le module ne parle a PERSONNE ---------------------------------------


SOURCE = REPO_ROOT / "scripts" / "ci" / "variation_adjacency_decision.py"


def _arbre() -> ast.AST:
    return ast.parse(SOURCE.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_ni_reseau_ni_disque_ni_processus():
    """Un module de décision pur n'ouvre aucun fichier, ne lance aucun
    processus et ne contacte aucun service. Les seuls imports internes sont
    l'extracteur de Grain tag et la table d'alias, purs eux aussi."""
    modules_interdits = {
        "socket", "urllib", "requests", "http", "ftplib", "smtplib",
        "os", "shutil", "pathlib", "tempfile", "glob",
        "subprocess", "multiprocessing",
        "time", "calendar",
        "logging", "sys",
    }
    autorises = {"__future__", "re", "grain_tag", "variation_light_cap"}
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                assert racine not in modules_interdits, racine
                assert racine in autorises, racine
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, noeud.module
            assert racine in autorises, noeud.module


def test_le_module_ne_lit_jamais_l_horloge():
    horloge = {
        "today", "now", "utcnow", "fromtimestamp", "utcfromtimestamp",
        "time", "monotonic", "perf_counter", "monotonic_ns",
        "perf_counter_ns", "gmtime", "localtime",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Attribute):
            assert noeud.attr not in horloge, noeud.attr


def test_le_module_n_ouvre_aucun_fichier_n_ecrit_rien():
    appels_interdits = {
        "print", "open", "input", "exit", "quit", "eval", "exec",
        "compile", "breakpoint", "__import__",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, nom


def test_le_module_ne_rend_aucun_code_de_sortie():
    for nom in dir(dec):
        if nom.startswith("_"):
            continue
        objet = getattr(dec, nom)
        if callable(objet) and getattr(objet, "__module__", "") == dec.__name__:
            assert not isinstance(objet, type(sys)), nom


def test_le_module_est_deterministe():
    premier = dec.check(BODY_DOCS, merged_prev=("docs", 11134))
    second = dec.check(BODY_DOCS, merged_prev=("docs", 11134))
    assert premier == second


def test_le_module_porte_la_lane_designee_exemptee():
    assert "myia-ai-01:CoursIA-2" in dec.EXEMPT_LANES
    assert "myia-ai-01:CoursIA" not in dec.EXEMPT_LANES

