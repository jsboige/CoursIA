"""Tests de `scripts/ci/stale_pr_branch_decision.py` (#26364, tranche T7).

La couche de DECISION de rajeunissement des branches de PR est un module PUR :
il recoit des structures deja lues et rend des structures. Cette suite verifie :

* le COMPORTEMENT des gardes et des formes de resultat, cas par cas ;
* la PURETE du module, sur l'arbre syntaxique : aucun import de disque, de
  reseau, d'horloge, de journalisation ou de code de sortie ;
* l'ABSENCE de redefinition dans l'organe `update_stale_pr_branches.py` : les
  noms deplaces sont importes et re-exposes, jamais redefinis.
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

ICI = Path(__file__).resolve().parent
SCRIPTS_CI = ICI.parent
MODULE = SCRIPTS_CI / "stale_pr_branch_decision.py"
ORGANE = SCRIPTS_CI / "update_stale_pr_branches.py"

sys.path.insert(0, str(SCRIPTS_CI))

import stale_pr_branch_decision as decision  # noqa: E402

#: Les fonctions et le type extraits : l'organe doit les re-exposer tous.
NOMS_DEPLACES = (
    "Verdict",
    "base_kind",
    "valid_ledger_record",
    "ledger_key",
    "record_in_flight",
    "classify_metadata",
    "classify",
    "build_result",
    "blank_result",
    "error_result",
    "cap_reached_result",
    "cap_reason",
    "dedupe",
)

#: Les seuls imports autorises dans le module de decision pur.
IMPORTS_AUTORISES = {"__future__", "dataclasses", "math", "re", "typing"}


def _snapshot(**surcharges):
    """Une photographie de PR valide, telle que l'organe la lit en production."""
    snapshot = {
        "number": 16546,
        "state": "OPEN",
        "isCrossRepository": False,
        "isDraft": False,
        "baseRefName": "main",
        "headRefName": "feature/x",
        "headRefOid": "a" * 40,
        "mergeable": "MERGEABLE",
        "mergeStateStatus": "CLEAN",
        "behind_by": 11,
        "url": "https://github.com/jsboige/CoursIA/pull/16546",
    }
    snapshot.update(surcharges)
    return snapshot


# --- comportement : gardes de metadonnees --------------------------------
def test_metadata_pr_fermee_est_un_skip_nomme():
    verdict = decision.classify_metadata(_snapshot(state="MERGED"), measured=None)
    assert verdict == decision.Verdict(
        decision.ACTION_SKIP, "NOT_OPEN", f"state=MERGED : seules les PR OPEN portent une branche a rafraichir"
    )


def test_metadata_fork_est_un_refuse():
    verdict = decision.classify_metadata(_snapshot(isCrossRepository=True), measured=None)
    assert verdict is not None
    assert verdict.action == decision.ACTION_REFUSE
    assert verdict.code == "FORK"


def test_metadata_brouillon_est_un_skip():
    verdict = decision.classify_metadata(_snapshot(isDraft=True), measured=None)
    assert verdict is not None
    assert verdict.action == decision.ACTION_SKIP
    assert verdict.code == "DRAFT"


def test_metadata_base_changee_entre_les_deux_lectures_est_un_refuse():
    avant = _snapshot(baseRefName="main")
    apres = _snapshot(baseRefName="feature/base")
    verdict = decision.classify_metadata(apres, measured=avant)
    assert verdict is not None
    assert verdict.action == decision.ACTION_REFUSE
    assert verdict.code == "BASE_CHANGED"
    assert "main -> feature/base" in verdict.reason


def test_metadata_tete_changee_entre_les_deux_lectures_est_un_refuse():
    avant = _snapshot(headRefOid="a" * 40)
    apres = _snapshot(headRefOid="b" * 40)
    verdict = decision.classify_metadata(apres, measured=avant)
    assert verdict is not None
    assert verdict.action == decision.ACTION_REFUSE
    assert verdict.code == "HEAD_CHANGED"


def test_metadata_conflit_mergeable_est_un_refuse():
    verdict = decision.classify_metadata(_snapshot(mergeable="CONFLICTING"), measured=None)
    assert verdict is not None
    assert verdict.action == decision.ACTION_REFUSE
    assert verdict.code == "CONFLICTING"


def test_metadata_mergeable_inconnu_est_un_skip_reessayable():
    verdict = decision.classify_metadata(_snapshot(mergeable="UNKNOWN"), measured=None)
    assert verdict is not None
    assert verdict.action == decision.ACTION_SKIP
    assert verdict.code == "MERGEABLE_UNKNOWN"


def test_metadata_merge_state_dirty_est_un_refuse():
    verdict = decision.classify_metadata(_snapshot(mergeStateStatus="DIRTY"), measured=None)
    assert verdict is not None
    assert verdict.action == decision.ACTION_REFUSE
    assert verdict.code == "CONFLICTING"


def test_metadata_merge_state_unknown_est_un_skip_fail_closed():
    verdict = decision.classify_metadata(_snapshot(mergeStateStatus="UNKNOWN"), measured=None)
    assert verdict is not None
    assert verdict.action == decision.ACTION_SKIP
    assert verdict.code == "MERGE_STATE_UNKNOWN"


def test_metadata_clean_et_en_retard_laisse_continuer():
    assert decision.classify_metadata(_snapshot(mergeStateStatus="CLEAN"), measured=None) is None


def test_metadata_behind_ignore_merge_state_behind():
    """`BEHIND` n'est pas un refus ni un skip : le retard se lit dans behind_by."""
    assert decision.classify_metadata(_snapshot(mergeStateStatus="BEHIND"), measured=None) is None


# --- comportement : decision complete ------------------------------------
def test_classify_renvoie_la_garde_de_metadonnees_sans_la_modifier():
    verdict = decision.classify(
        _snapshot(isDraft=True), measured=None, applied=0, max_updates=3
    )
    assert verdict.action == decision.ACTION_SKIP
    assert verdict.code == "DRAFT"


def test_classify_retard_illisible_est_un_skip_nomme():
    verdict = decision.classify(
        _snapshot(behind_by=None, behind_error="GhError: boom"),
        measured=None, applied=0, max_updates=3,
    )
    assert verdict.action == decision.ACTION_SKIP
    assert verdict.code == "BEHIND_UNKNOWN"
    assert "GhError: boom" in verdict.reason


def test_classify_retard_absent_sans_erreur_nomme_quand_meme():
    verdict = decision.classify(
        _snapshot(behind_by=None), measured=None, applied=0, max_updates=3
    )
    assert verdict.code == "BEHIND_UNKNOWN"
    assert "behind_by absent" in verdict.reason


@pytest.mark.parametrize("behind", [0, -1])
def test_classify_sans_retard_est_un_skip_up_to_date(behind):
    verdict = decision.classify(
        _snapshot(behind_by=behind), measured=None, applied=0, max_updates=3
    )
    assert verdict.action == decision.ACTION_SKIP
    assert verdict.code == "UP_TO_DATE"


def test_classify_plafond_atteint_est_un_skip():
    verdict = decision.classify(
        _snapshot(behind_by=11), measured=None, applied=3, max_updates=3
    )
    assert verdict.action == decision.ACTION_SKIP
    assert verdict.code == "CAP_REACHED"
    assert verdict.reason == decision.cap_reason(3)


def test_classify_plafond_zero_ne_borne_pas():
    verdict = decision.classify(
        _snapshot(behind_by=11), measured=None, applied=99, max_updates=0
    )
    assert verdict.action == decision.ACTION_UPDATE
    assert verdict.code == "OK"


def test_classify_branche_en_retard_sans_conflit_est_un_update():
    verdict = decision.classify(
        _snapshot(behind_by=11), measured=None, applied=0, max_updates=3
    )
    assert verdict == decision.Verdict(
        decision.ACTION_UPDATE,
        "OK",
        "branche en retard de 11 commit(s) sur sa base, sans conflit",
    )


def test_classify_propage_la_derive_toctou():
    avant = _snapshot(headRefOid="a" * 40)
    apres = _snapshot(headRefOid="b" * 40, behind_by=11)
    verdict = decision.classify(apres, measured=avant, applied=0, max_updates=3)
    assert verdict.action == decision.ACTION_REFUSE
    assert verdict.code == "HEAD_CHANGED"


# --- comportement : formes de resultat -----------------------------------
def test_build_result_sans_mise_a_jour():
    snapshot = _snapshot()
    verdict = decision.Verdict(decision.ACTION_SKIP, "UP_TO_DATE", "a jour")
    result = decision.build_result(7, snapshot, verdict, updated=False)
    assert result == {
        "pr": 7,
        "action": "SKIP",
        "code": "UP_TO_DATE",
        "reason": "a jour",
        "base": "main",
        "base_kind": "main",
        "stacked": False,
        "base_source": "pr.baseRefName",
        "rebase": False,
        "previous_head": "a" * 40,
        "head_ref": "feature/x",
        "mergeable": "MERGEABLE",
        "merge_state_status": "CLEAN",
        "behind_by": 11,
        "url": "https://github.com/jsboige/CoursIA/pull/16546",
        "updated": False,
        "freshness": None,
        "refresh_required": False,
        "invalidated": [],
        "warnings": [],
    }


def test_build_result_apres_mise_a_jour_marque_la_peremption():
    snapshot = _snapshot(baseRefName="feature/base")
    verdict = decision.Verdict(decision.ACTION_UPDATE, "OK", "en retard")
    result = decision.build_result(8, snapshot, verdict, updated=True, warnings=["w"])
    assert result["base_kind"] == "stacked"
    assert result["stacked"] is True
    assert result["updated"] is True
    assert result["freshness"] == "STALE"
    assert result["refresh_required"] is True
    assert result["invalidated"] == ["checks", "reviews", "dossier"]
    assert result["warnings"] == ["w"]


def test_build_result_invalidated_est_une_copie():
    result = decision.build_result(
        9, _snapshot(), decision.Verdict("UPDATE", "OK", ""), updated=True
    )
    result["invalidated"].append("autre")
    assert decision.UPDATED_INVALIDATES == ["checks", "reviews", "dossier"]


def test_blank_result_est_le_squelette_commun():
    result = decision.blank_result(12)
    assert result["pr"] == 12
    assert result["action"] == "SKIP"
    assert result["code"] == ""
    assert result["freshness"] is None
    assert result["invalidated"] == []
    assert result["warnings"] == []


def test_error_result_porte_le_type_et_le_message():
    result = decision.error_result(13, ValueError("boum"))
    assert result["pr"] == 13
    assert result["action"] == "REFUSE"
    assert result["code"] == "ERROR"
    assert result["reason"] == "ValueError: boum"
    assert result["base"] is None


def test_error_result_conserve_les_warnings():
    result = decision.error_result(14, RuntimeError("x"), warnings=["avertissement"])
    assert result["warnings"] == ["avertissement"]


def test_cap_reached_result_est_un_skip_avec_le_motif_du_plafond():
    result = decision.cap_reached_result(15, 3)
    assert result["pr"] == 15
    assert result["action"] == "SKIP"
    assert result["code"] == "CAP_REACHED"
    assert result["reason"] == decision.cap_reason(3)


# --- comportement : nature de base, cle, deduplication -------------------
@pytest.mark.parametrize(
    ("base", "attendu"),
    [("main", "main"), ("master", "main"), ("feature/base", "stacked"), (None, "stacked"), ("", "stacked")],
)
def test_base_kind(base, attendu):
    assert decision.base_kind(base) == attendu


def test_ledger_key():
    assert decision.ledger_key("jsboige/CoursIA", 42) == "jsboige/CoursIA#42"


def test_dedupe_conserve_l_ordre_de_premiere_apparition():
    assert decision.dedupe([3, 1, 3, 2, 1]) == [3, 1, 2]


def test_dedupe_liste_vide():
    assert decision.dedupe([]) == []


# --- comportement : registre en vol --------------------------------------
@pytest.mark.parametrize(
    ("record", "attendu"),
    [
        ({"previous_head": "a" * 40, "started_at": 1}, True),
        ({"previous_head": "a" * 64, "started_at": 1.5}, True),
        ({"previous_head": "A" * 40, "started_at": 1}, False),
        ({"previous_head": "a" * 39, "started_at": 1}, False),
        ({"previous_head": "g" * 40, "started_at": 1}, False),
        ({"previous_head": None, "started_at": 1}, False),
        ({"previous_head": "a" * 40}, False),
        ({"previous_head": "a" * 40, "started_at": True}, False),
        ({"previous_head": "a" * 40, "started_at": "1"}, False),
        ({"previous_head": "a" * 40, "started_at": float("nan")}, False),
        ({"previous_head": "a" * 40, "started_at": float("inf")}, False),
        ({"previous_head": "a" * 40, "started_at": 2, "extra": "ok"}, True),
        ("pas un objet", False),
        (None, False),
    ],
)
def test_valid_ledger_record(record, attendu):
    assert decision.valid_ledger_record(record) is attendu


def test_record_in_flight_meme_tete_dans_la_fenetre():
    record = {"previous_head": "a" * 40, "started_at": 100.0}
    assert decision.record_in_flight(record, head="a" * 40, now=150.0, ttl=900) is True


def test_record_in_flight_ttl_epuise_ne_bloque_plus():
    record = {"previous_head": "a" * 40, "started_at": 100.0}
    assert decision.record_in_flight(record, head="a" * 40, now=1000.0, ttl=900) is False


def test_record_in_flight_tete_differente_ne_bloque_plus():
    record = {"previous_head": "a" * 40, "started_at": 100.0}
    assert decision.record_in_flight(record, head="b" * 40, now=150.0, ttl=900) is False


def test_record_in_flight_bord_exact_du_ttl_est_perime():
    record = {"previous_head": "a" * 40, "started_at": 100.0}
    assert decision.record_in_flight(record, head="a" * 40, now=1000.0, ttl=900) is False


# --- purete : controle sur l'arbre syntaxique ----------------------------
def _arbre(chemin: Path) -> ast.Module:
    return ast.parse(chemin.read_text(encoding="utf-8"))


def test_le_module_n_importe_que_des_modules_purs():
    arbre = _arbre(MODULE)
    modules = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            modules.update(alias.name for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            assert noeud.level == 0, "aucun import relatif"
            modules.add(noeud.module or "")
    assert modules <= IMPORTS_AUTORISES, f"imports impurs : {sorted(modules - IMPORTS_AUTORISES)}"


def test_le_module_n_appelle_aucune_entree_sortie_ni_horloge_ni_hasard():
    arbre = _arbre(MODULE)
    interdits = {
        "open", "print", "input", "eval", "exec", "compile", "__import__",
        "exit", "quit", "help",
    }
    interdits_modules = {
        "os", "sys", "subprocess", "time", "datetime", "logging", "socket",
        "urllib", "requests", "pathlib", "tempfile", "json", "random",
        "shutil", "fcntl", "msvcrt",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Name) and noeud.id in interdits_modules:
            pytest.fail(f"nom impur utilise : {noeud.id} (ligne {noeud.lineno})")
        if isinstance(noeud, ast.Attribute) and isinstance(noeud.value, ast.Name):
            if noeud.value.id in interdits_modules:
                pytest.fail(
                    f"attribut impur : {noeud.value.id}.{noeud.attr} (ligne {noeud.lineno})"
                )
        if isinstance(noeud, ast.Call):
            if isinstance(noeud.func, ast.Name) and noeud.func.id in interdits:
                pytest.fail(f"appel interdit : {noeud.func.id} (ligne {noeud.lineno})")


def test_le_module_n_importe_pas_l_organe_ni_un_voisin():
    arbre = _arbre(MODULE)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "update_stale_pr_branches" not in alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert "update_stale_pr_branches" not in (noeud.module or "")


# --- organe : noms exposes, aucune redefinition --------------------------
def _charger_organe():
    nom = "update_stale_pr_branches_pour_test_decision"
    spec = importlib.util.spec_from_file_location(nom, ORGANE)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[nom] = module
    spec.loader.exec_module(module)
    return module


def test_l_organe_re_expose_tous_les_noms_deplaces():
    organe = _charger_organe()
    for nom in NOMS_DEPLACES:
        assert hasattr(organe, nom), f"l'organe n'expose plus `{nom}`"
        assert getattr(organe, nom) is getattr(decision, nom), (
            f"`{nom}` dans l'organe n'est pas l'objet du module de decision"
        )


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    arbre = _arbre(ORGANE)
    redefinis = []
    for noeud in arbre.body:
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if noeud.name in NOMS_DEPLACES:
                redefinis.append((noeud.name, noeud.lineno))
    assert not redefinis, f"l'organe redefinit des noms deplaces : {redefinis}"


def test_l_organe_ne_reaffecte_aucune_fonction_deplacee():
    """Seule la re-exposition `nom = decision.nom` est admise : toute autre
    affectation d'un nom deplace serait une reimplementation locale."""
    arbre = _arbre(ORGANE)
    reaffectes = []
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            valeurs = [noeud.value]
            cibles = [c.id for c in noeud.targets if isinstance(c, ast.Name)]
        elif isinstance(noeud, ast.AnnAssign) and isinstance(noeud.target, ast.Name):
            valeurs = [noeud.value]
            cibles = [noeud.target.id]
        else:
            continue
        for cible in cibles:
            if cible not in NOMS_DEPLACES:
                continue
            valeur = valeurs[0]
            re_exposition = (
                isinstance(valeur, ast.Attribute)
                and isinstance(valeur.value, ast.Name)
                and valeur.value.id == "decision"
                and valeur.attr == cible
            )
            if not re_exposition:
                reaffectes.append((cible, noeud.lineno))
    assert not reaffectes, f"l'organe reaffecte des noms deplaces : {reaffectes}"


def test_l_organe_ne_porte_plus_les_imports_devenus_inutiles():
    arbre = _arbre(ORGANE)
    importes = set()
    for noeud in arbre.body:
        if isinstance(noeud, ast.Import):
            importes.update(alias.name for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            importes.add(noeud.module or "")
    assert "math" not in importes
    assert "re" not in importes
    assert "dataclasses" not in importes
