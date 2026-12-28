"""Tests de la couche de CLASSIFICATION des candidats livres (#26364, T7).

Le module sous test est ``scripts/candidate_delivered_classify.py`` : la partie
PURE de ``scripts/candidate_delivered.py``. Il recoit l'issue, les references
croisees et les evenements de label deja lus, et rend le verdict motive, les
predicats de marqueur et de forme, les lectures de payload, la fenetre
tournante et le rapport des references par titre seul.

Quatre familles de tests vivent ici :

- les tests de PURETE : le module ne lit rien, n'ecrit rien, ne parle a
  personne -- verifie sur son ARBRE SYNTAXTIQUE, pas sur une impression ;
- les tests de PREDICATS et de LECTURES : marqueurs, bot, attestation,
  retraction humaine, pages JSON, evenements de timeline, fenetre ;
- les tests du VERDICT : les branches de ``classify``, de l'epic au candidat ;
- les tests de COUTURE : l'organe re-expose le module et ne redefinit aucune
  fonction deplacee.

Run: python -m pytest scripts/tests/test_candidate_delivered_classify.py
"""
from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
COORD_DIR = SCRIPTS_DIR / "coordination"
MODULE_PATH = SCRIPTS_DIR / "candidate_delivered_classify.py"
ORGAN_PATH = SCRIPTS_DIR / "candidate_delivered.py"

for _dossier in (COORD_DIR, SCRIPTS_DIR):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import candidate_delivered as organe  # noqa: E402
import candidate_delivered_classify as cdc  # noqa: E402

NOMS_DEPLACES = (
    "classify",
    "parse_pages",
    "_parse_cross_ref_events",
    "_parse_label_events",
    "delivery_marker",
    "human_retraction",
    "_rotate_window",
    "title_only_refs",
    "_is_protocol_attestation",
    "closing_marker",
    "_is_bot",
    "is_epic",
    "is_consolidation",
    "has_label",
)


def _arbre_du_module() -> ast.Module:
    """L'arbre syntaxique du module : la source de verite de la purete."""
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Purete : le module ne parle a PERSONNE.
# ---------------------------------------------------------------------------

#: Bibliotheque standard pure admise + les modules de DECISION purs dont la
#: classification partageait deja les predicats dans l'organe.
IMPORTS_AUTORISES = {
    "__future__", "json", "re", "typing",
    "issue_containers", "grain_tag", "released_covers",
    "delivery_grammar", "candidate_delivered_chemins",
}

#: Racines interdites : disque, reseau, horloge, journal, processus, sortie.
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "datetime", "socket", "urllib",
    "requests", "http", "logging", "pathlib", "shutil", "tempfile",
    "threading", "concurrent", "asyncio", "csv", "pickle",
    "io", "builtins",
}

APPELS_INTERDITS = {
    "print", "open", "exit", "quit", "sleep", "system", "run", "Popen",
    "read_text", "write_text", "read_bytes", "write_bytes", "getLogger",
    "now", "today", "utcnow", "monotonic", "perf_counter", "urlopen",
    "json.load", "json.dump",
}

RACINES_ATTRIBUTS_INTERDITES = {
    "os", "sys", "subprocess", "time", "datetime", "pathlib", "logging",
    "shutil", "tempfile", "socket", "urllib", "requests", "http",
    "io", "builtins",
}


def test_le_module_n_importe_que_des_dependances_pures():
    """Aucun import du monde exterieur -- sur l'ARBRE SYNTAXTIQUE."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                assert racine in IMPORTS_AUTORISES, (
                    f"le module de classification importe {alias.name}")
                assert racine not in MODULES_INTERDITS, alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert noeud.level == 0, "le module utilise un import relatif"
            racine = (noeud.module or "").split(".")[0]
            assert racine in IMPORTS_AUTORISES, (
                f"le module de classification importe depuis {noeud.module}")
            assert racine not in MODULES_INTERDITS, noeud.module


def test_le_module_n_importe_jamais_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name != "candidate_delivered", alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert noeud.module != "candidate_delivered", noeud.module


def test_le_module_ne_consulte_aucune_horloge_ni_le_hasard():
    """Ni horloge, ni tirage : la classification d'une issue ne depend que
    des donnees qu'elle recoit."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter",
                "time", "random", "randint", "shuffle", "uuid4",
            }, f"le module de classification lit l'horloge ou le hasard ({nom}())"


def test_le_module_ne_lit_pas_le_disque_n_ecrit_pas_de_sortie():
    """Ni fichier ouvert, ni sortie ecrite, ni processus lance."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in APPELS_INTERDITS, (
                f"le module de classification appelle {nom}()")


def test_le_module_ne_touche_aucune_racine_exterieure():
    """Aucun attribut lu sur une racine qui ouvre sur le monde exterieur."""
    for noeud in ast.walk(_arbre_du_module()):
        if not isinstance(noeud, ast.Attribute):
            continue
        racine = noeud
        while isinstance(racine, ast.Attribute):
            racine = racine.value
        if isinstance(racine, ast.Name):
            assert racine.id not in RACINES_ATTRIBUTS_INTERDITES, (
                f"le module de classification touche {racine.id}.{noeud.attr}")


def test_le_module_n_a_aucun_effet_de_bord_au_chargement():
    """Le corps du module ne contient que : docstring, imports, constantes
    et definitions de fonctions. Aucun appel, boucle, condition ou bloc
    d'exception au chargement."""
    arbre = _arbre_du_module()
    cibles_constantes = {
        "CONSOLIDATION_TAG", "_EPIC_RE", "_CLOSING_MARKER_RE",
        "_RELEASED_HEADER_RE",
    }
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            assert isinstance(noeud.value, ast.Constant) and isinstance(
                noeud.value.value, str), "expression nue au chargement"
        elif isinstance(noeud, (ast.Import, ast.ImportFrom, ast.FunctionDef)):
            continue
        elif isinstance(noeud, ast.Assign):
            noms = [c.id for c in noeud.targets if isinstance(c, ast.Name)]
            assert noms and set(noms) <= cibles_constantes, (
                f"affectation de module inattendue : {noms}")
        else:
            raise AssertionError(
                f"instruction de module inattendue : {type(noeud).__name__}")


# ---------------------------------------------------------------------------
# Predicats de forme et de marqueur.
# ---------------------------------------------------------------------------

def test_is_epic_par_titre_ou_label():
    assert cdc.is_epic("[EPIC] Training", []) is True
    assert cdc.is_epic("defaut", ["EPIC"]) is True
    assert cdc.is_epic("defaut", ["epic"]) is True
    assert cdc.is_epic("Epictetus", []) is False
    assert cdc.is_epic("epicycle", []) is False
    assert cdc.is_epic("", []) is False


def test_is_consolidation_tolere_casse_et_espaces():
    assert cdc.is_consolidation(["consolidation"]) is True
    assert cdc.is_consolidation([" Consolidation "]) is True
    assert cdc.is_consolidation(["bug", "consolidation"]) is True
    assert cdc.is_consolidation(["consolidation-first"]) is False
    assert cdc.is_consolidation([]) is False


def test_closing_marker_reconnait_closes_fixes_resolves():
    for mot in ("Closes", "Fixes", "Resolves"):
        assert cdc.closing_marker(f"Grain -- {mot} #42.", 42) is True, mot
    assert cdc.closing_marker("Grain -- Closes #42.", 43) is False


def test_closing_marker_refuse_les_marqueurs_partiels():
    for mot in ("See", "Part of", "Refs"):
        assert cdc.closing_marker(f"Grain -- {mot} #42.", 42) is False, mot


def test_delivery_marker_reconnait_les_deux_familles():
    for marque in ("See", "Part of", "Refs", "Closes", "Fixes", "Resolves"):
        assert cdc.delivery_marker(f"Grain -- {marque} #42.", 42) is True, marque


def test_delivery_marker_refuse_une_mention_contextuelle():
    assert cdc.delivery_marker("verified by dispatch #42", 42) is False
    assert cdc.delivery_marker("see 42 results", 42) is False
    assert cdc.delivery_marker("See the #42 protocol", 42) is False
    assert cdc.delivery_marker("Grain -- See #4242.", 42) is False
    assert cdc.delivery_marker("Closes `#42`", 42) is False


def test_is_bot_ne_discrimine_que_le_suffixe():
    assert cdc._is_bot("dependabot[bot]") is True
    assert cdc._is_bot("jsboige") is False
    assert cdc._is_bot("") is False
    assert cdc._is_bot(None) is False


def test_is_protocol_attestation_reconnait_les_formes_de_cloture():
    assert cdc._is_protocol_attestation(
        {"body": "[INFO] candidate-delivered -- la main est rendue"}) is True
    assert cdc._is_protocol_attestation(
        {"body": "[DELIVERED] lane myia:CoursIA -- PR #12"}) is True
    assert cdc._is_protocol_attestation(
        {"body": "[RELEASED] lane myia:CoursIA -- acceptance deja couverte"}
    ) is True


def test_is_protocol_attestation_refuse_le_reste():
    assert cdc._is_protocol_attestation(
        {"body": "[CLAIMED] lane myia:CoursIA -- je prends"}) is False
    assert cdc._is_protocol_attestation(
        {"body": "on cite [INFO] candidate-delivered en prose"}) is False
    assert cdc._is_protocol_attestation({"body": ""}) is False
    assert cdc._is_protocol_attestation({}) is False


def test_human_retraction_rend_le_dernier_evenement_humain_si_retrait():
    evenements = [
        {"event": "labeled", "actor": "bot[bot]",
         "created_at": "2026-01-01T00:00:00Z"},
        {"event": "labeled", "actor": "jsboige",
         "created_at": "2026-01-02T00:00:00Z"},
        {"event": "unlabeled", "actor": "jsboige",
         "created_at": "2026-01-03T00:00:00Z"},
    ]
    dernier = cdc.human_retraction(evenements)
    assert dernier is not None and dernier["created_at"] == "2026-01-03T00:00:00Z"


def test_human_retraction_ignore_les_bots_et_rend_none_si_repose():
    assert cdc.human_retraction(None) is None
    assert cdc.human_retraction([
        {"event": "unlabeled", "actor": "bot[bot]",
         "created_at": "2026-01-03T00:00:00Z"}]) is None
    assert cdc.human_retraction([
        {"event": "unlabeled", "actor": "jsboige",
         "created_at": "2026-01-02T00:00:00Z"},
        {"event": "labeled", "actor": "jsboige",
         "created_at": "2026-01-03T00:00:00Z"}]) is None


def test_has_label_lit_les_objets_de_label():
    issue = {"labels": [{"name": "bug"}, {"name": "candidate-delivered"}]}
    assert cdc.has_label(issue, "candidate-delivered") is True
    assert cdc.has_label(issue, "bug") is True
    assert cdc.has_label(issue, "absent") is False
    assert cdc.has_label({}, "candidate-delivered") is False


# ---------------------------------------------------------------------------
# Lectures de payload, fenetre et rapport par titre.
# ---------------------------------------------------------------------------

def test_parse_pages_concatene_les_pages_de_listes():
    texte = "[{\"a\": 1}, {\"a\": 2}][{\"a\": 3}]"
    assert cdc.parse_pages(texte) == [{"a": 1}, {"a": 2}, {"a": 3}]


def test_parse_pages_rend_un_document_seul_tel_quel():
    assert cdc.parse_pages('  {"a": 1}  ') == {"a": 1}


def test_parse_pages_rend_none_sur_vide_ou_illisible():
    assert cdc.parse_pages("") is None
    assert cdc.parse_pages("   ") is None
    assert cdc.parse_pages("pas du json") is None
    assert cdc.parse_pages("[1][2]{]") is None


def test_parse_pages_documents_multiples_non_listes_rend_none():
    assert cdc.parse_pages('{"a": 1}{"b": 2}') is None


def test_parse_cross_ref_events_extrait_pr_mergee_et_ouverte():
    evenements = [
        {"source": {"issue": {
            "number": 10, "state": "closed",
            "pull_request": {"merged_at": "2026-01-02T00:00:00Z"}}}},
        {"source": {"issue": {
            "number": 11, "state": "open", "pull_request": {}}}},
        {"source": {"issue": {"number": 12, "state": "open"}}},
        {"source": {"issue": {}}},
        {"source": {}},
    ]
    refs = cdc._parse_cross_ref_events(evenements)
    assert [r["pr_number"] for r in refs] == [10, 11, 12]
    assert refs[0]["merged_at"] == "2026-01-02T00:00:00Z"
    assert refs[0]["is_pr"] is True
    assert refs[1]["is_pr"] is True and refs[1]["merged_at"] is None
    assert refs[1]["state"] == "open"
    assert refs[2]["is_pr"] is False
    assert all(r["body"] is None for r in refs)


def test_parse_cross_ref_events_supporte_une_liste_vide():
    assert cdc._parse_cross_ref_events([]) == []
    assert cdc._parse_cross_ref_events(None) == []


def test_parse_label_events_filtre_label_et_evenement():
    evenements = [
        {"event": "labeled", "label": {"name": "candidate-delivered"},
         "actor": {"login": "jsboige"}, "created_at": "2026-01-01T00:00:00Z"},
        {"event": "unlabeled", "label": {"name": "autre"},
         "actor": {"login": "jsboige"}, "created_at": "2026-01-02T00:00:00Z"},
        {"event": "commented", "label": {"name": "candidate-delivered"},
         "actor": {"login": "jsboige"}, "created_at": "2026-01-03T00:00:00Z"},
        {"event": "unlabeled", "label": {"name": "candidate-delivered"}},
    ]
    events = cdc._parse_label_events(evenements, "candidate-delivered")
    assert len(events) == 2
    assert events[0] == {
        "event": "labeled", "actor": "jsboige",
        "created_at": "2026-01-01T00:00:00Z"}
    assert events[1] == {"event": "unlabeled", "actor": "", "created_at": ""}


def test_rotate_window_rotation_et_plafond():
    issues = [{"number": n} for n in range(1, 11)]
    assert [i["number"] for i in cdc._rotate_window(issues, 0, 4)] == [1, 2, 3, 4]
    assert [i["number"] for i in cdc._rotate_window(issues, 4, 4)] == [5, 6, 7, 8]
    assert [i["number"] for i in cdc._rotate_window(issues, 8, 4)] == [9, 10, 1, 2]
    assert [i["number"] for i in cdc._rotate_window(issues, 1003, 3)] == [4, 5, 6]
    assert cdc._rotate_window(issues, 3, 0) == issues[3:] + issues[:3]
    assert cdc._rotate_window([], 5, 3) == []


def test_title_only_refs_ne_retient_que_les_pr_mergees_et_ancrees():
    refs = [
        {"pr_number": 1, "merged_at": "2026-01-01T00:00:00Z",
         "title": "fix(slides,#42): corrige"},
        {"pr_number": 2, "merged_at": None,
         "title": "fix(slides,#42): pas mergee"},
        {"pr_number": 3, "merged_at": "2026-01-01T00:00:00Z",
         "title": "fix(slides,#424): autre numero"},
        {"pr_number": 4, "merged_at": "2026-01-01T00:00:00Z",
         "title": "fix(slides): sans reference", "body": "Closes #42"},
    ]
    assert cdc.title_only_refs(refs, 42) == [1]


# ---------------------------------------------------------------------------
# Le verdict : les branches de classify.
# ---------------------------------------------------------------------------

def _issue(title="x", number=42, labels=None,
           created_at="2026-08-01T00:00:00Z", comments=None, body=""):
    return {
        "title": title,
        "number": number,
        "labels": labels or [],
        "created_at": created_at,
        "body": body,
        "comments": comments or [],
    }


def _comment(body, when="2026-08-10T00:00:00Z"):
    return {"created_at": when, "body": body}


def test_classify_epic_par_titre_et_par_label():
    assert cdc.classify(_issue(title="[EPIC] chantier"), [])[0] == "epic"
    assert cdc.classify(_issue(title="defaut", labels=["EPIC"]), [])[0] == "epic"


def test_classify_conteneur_audit_partition():
    issue = _issue(title="[Audit #17073] Serie GameTheory -- partition Hermes",
                   number=17073)
    verdict, why = cdc.classify(issue, [])
    assert verdict == "container"
    assert "container" in why


def test_classify_conteneur_par_liste_de_sous_issues():
    body = "- [ ] #10 premier\n- [ ] #11 second"
    assert cdc.classify(_issue(body=body), [])[0] == "container"


def test_classify_retracted_prime_sur_les_references():
    events = cdc._parse_label_events([
        {"event": "unlabeled", "label": {"name": "candidate-delivered"},
         "actor": {"login": "jsboige"}, "created_at": "2026-08-02T00:00:00Z"},
    ], "candidate-delivered")
    refs = [{"pr_number": 7, "merged_at": "2026-08-01T12:00:00Z",
             "body": "Closes #42."}]
    verdict, why = cdc.classify(_issue(), refs, events)
    assert verdict == "retracted"
    assert "jsboige" in why


def test_classify_attested_par_marqueur_info():
    issue = _issue(comments=[_comment(
        "[INFO] candidate-delivered -- preuve first-hand")])
    verdict, why = cdc.classify(issue, [])
    assert verdict == "attested"
    assert "attestation" in why


def test_classify_attested_par_released_couvrant():
    issue = _issue(comments=[_comment(
        "[RELEASED] lane myia:CoursIA -- acceptance deja couverte")])
    assert cdc.classify(issue, [])[0] == "attested"


def test_classify_attestation_revoquee():
    issue = _issue(comments=[
        _comment("[INFO] candidate-delivered", "2026-08-10T00:00:00Z"),
        _comment("[NOT-DELIVERED] la preuve ne tient pas", "2026-08-11T00:00:00Z"),
    ])
    verdict, why = cdc.classify(issue, [])
    assert verdict == "attestation_revoked"
    assert "retractation" in why


def test_classify_consolidation_ne_rearme_pas_sur_une_tranche_de_lane():
    """Sur une consolidation, `[DELIVERED] lane` est une tranche : elle
    n'arme pas le label, et l'issue retombe sur l'heuristique de references."""
    issue = _issue(labels=["consolidation"], number=42, created_at="2026-08-01T00:00:00Z",
                   comments=[_comment(
                       "[DELIVERED] lane myia:CoursIA -- PR #7",
                       "2026-08-02T00:00:00Z")])
    refs = [{"pr_number": 7, "merged_at": "2026-08-01T12:00:00Z",
             "body": "Closes #42."}]
    assert cdc.classify(issue, refs)[0] == "candidate"
    # La meme tranche sur une issue ordinaire arme le label (forme epic-wide).
    ordinaire = _issue(number=42, created_at="2026-08-01T00:00:00Z",
                       comments=[_comment(
                           "[DELIVERED] lane myia:CoursIA -- PR #7",
                           "2026-08-02T00:00:00Z")])
    assert cdc.classify(ordinaire, refs)[0] == "attested"


def test_classify_in_flight_distingue_declaration_et_mention_contextuelle():
    refs = [{"pr_number": 9, "merged_at": None, "is_pr": True, "state": "open",
             "body": "Grain -- See #42.", "title": ""}]
    verdict, why = cdc.classify(_issue(), refs)
    assert verdict == "in_flight" and "declare this issue" in why

    refs[0]["body"] = "census comment"
    verdict, why = cdc.classify(_issue(), refs)
    assert verdict == "in_flight" and "comments only" in why


def test_classify_in_flight_prime_sur_la_suspicion():
    issue = _issue(comments=[_comment(
        "[INFO] suspicion-livraison -- `scripts/a.py`")])
    refs = [{"pr_number": 9, "merged_at": None, "is_pr": True, "state": "open",
             "body": "See #42"}]
    assert cdc.classify(issue, refs)[0] == "in_flight"


def test_classify_suspicion_route_vers_candidate():
    issue = _issue(comments=[_comment(
        "[INFO] suspicion-livraison -- `scripts/a.py` (M, 2026-11-20)")])
    verdict, why = cdc.classify(issue, [])
    assert verdict == "candidate"
    assert "SUSPICION" in why


def test_classify_no_delivery_sans_pr_mergee():
    refs = [{"pr_number": 1, "merged_at": None, "is_pr": True, "state": "closed"}]
    assert cdc.classify(_issue(), refs)[0] == "no_delivery"


def test_classify_no_delivery_si_mention_contextuelle_seulement():
    refs = [{"pr_number": 1, "merged_at": "2026-08-01T12:00:00Z",
             "body": "verified by dispatch #42"}]
    verdict, why = cdc.classify(_issue(), refs)
    assert verdict == "no_delivery"
    assert "contextually" in why


def test_classify_no_delivery_si_numero_d_issue_absent():
    issue = _issue()
    issue.pop("number")
    refs = [{"pr_number": 1, "merged_at": "2026-08-01T12:00:00Z",
             "body": "Closes #42"}]
    assert cdc.classify(issue, refs)[0] == "no_delivery"


def test_classify_partial_pour_une_tranche_declaree():
    refs = [{"pr_number": 1, "merged_at": "2026-08-01T12:00:00Z",
             "body": "Grain -- See #42."}]
    verdict, why = cdc.classify(_issue(), refs)
    assert verdict == "partial"
    assert "PARTIAL" in why


def test_classify_active_si_commentaire_ordinaire_apres_merge():
    issue = _issue(comments=[_comment("relance apres merge", "2026-08-02T00:00:00Z")])
    refs = [{"pr_number": 1, "merged_at": "2026-08-01T12:00:00Z",
             "body": "Closes #42."}]
    verdict, why = cdc.classify(issue, refs)
    assert verdict == "active"
    assert "active after merge" in why


def test_classify_candidate_si_cloture_et_silence():
    issue = _issue(comments=[_comment("avant merge", "2026-07-01T00:00:00Z")])
    refs = [{"pr_number": 1, "merged_at": "2026-08-01T12:00:00Z",
             "body": "Closes #42."}]
    verdict, why = cdc.classify(issue, refs)
    assert verdict == "candidate"
    assert "no post-merge activity" in why


# ---------------------------------------------------------------------------
# Couture avec l'organe.
# ---------------------------------------------------------------------------

def test_l_organe_reexpose_exactement_les_noms_deplaces():
    for nom in NOMS_DEPLACES:
        assert getattr(organe, nom) is getattr(cdc, nom), nom
    assert organe.CONSOLIDATION_TAG is cdc.CONSOLIDATION_TAG


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Une seule definition par fonction : l'organe importe et re-expose,
    il ne recopie aucune des fonctions deplacees."""
    arbre = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
    definies = {
        noeud.name for noeud in ast.walk(arbre)
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    restant = sorted(definies & set(NOMS_DEPLACES))
    assert not restant, (
        "l'organe redefinit une fonction deplacee dans le module pur : "
        + ", ".join(restant))


def test_le_module_est_importable_seul_sans_l_organe():
    programme = "\n".join([
        "import sys",
        f"sys.path.insert(0, {str(SCRIPTS_DIR)!r})",
        f"sys.path.insert(0, {str(COORD_DIR)!r})",
        "import candidate_delivered_classify as m",
        "assert 'candidate_delivered' not in sys.modules",
        "print(m.is_epic('[EPIC] x', []))",
    ])
    resultat = subprocess.run(
        [sys.executable, "-c", programme],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert resultat.returncode == 0, resultat.stderr
    assert "True" in resultat.stdout, resultat.stdout
