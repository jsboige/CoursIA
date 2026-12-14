"""Tests de la couche de DECISION de la VALIDATION d'un dossier d'adjoint.

Le module sous test est ``scripts/ci/adjoint_prevalidation_dossier.py`` : la
PARTIE PURE de ``validate_dossier``, extraite de l'organe
``scripts/check_adjoint_prevalidation.py`` (tranche T7 de #26364). La decision
est ce qui decide si UN dossier -- pose par une lane TIERCE -- atteste
valablement l'etat VIVANT d'une PR : la coherence du dossier seul, la
contradiction de la claim ``checks:``, la base non-``main``, le portage de
lane, l'empreinte des surfaces, la staleness des compteurs et de la tete, et
le nom de chaque refus. La lecture (reseau, fils) et l'horloge restent dans
l'organe.

Trois familles de tests vivent ici :

- les tests ISOLES pinnent la decision sur des collaborateurs MAQUETTES :
  chaque branche (READY, base etrangere, claim contredite, auto-attestation,
  surfaces divergentes, compte perime, draft, fil non resolu, diff vide) est
  exercee seule, sans organe ni reseau ;
- les tests de COHERENCE pinnent le contrat du dossier seul ;
- les tests INTEGRES pinnent la couture : l'organe rend exactement ce que le
  module rend, les collaborateurs sont resolus au moment de l'appel, les
  symboles de l'organe sont RELUS depuis le module (une seule definition) et
  le module ne parle a PERSONNE (verifie sur son ARBRE SYNTAXTIQUE).

Run: python -m pytest scripts/tests/test_adjoint_prevalidation_dossier.py
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
ORGAN_PATH = SCRIPTS_DIR / "check_adjoint_prevalidation.py"
MODULE_PATH = SCRIPTS_DIR / "ci" / "adjoint_prevalidation_dossier.py"
CLASSIFY_PATH = SCRIPTS_DIR / "ci" / "adjoint_prevalidation_classify.py"

# Le module pur est charge comme l'organe le charge : une seule instance, un
# seul espace de branchement.
if str(SCRIPTS_DIR / "ci") not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR / "ci"))

import adjoint_prevalidation_dossier as apd  # noqa: E402

_spec = importlib.util.spec_from_file_location(
    "check_adjoint_prevalidation_dossier_organ", ORGAN_PATH
)
mod = importlib.util.module_from_spec(_spec)
sys.modules[_spec.name] = mod
_spec.loader.exec_module(mod)

HEAD = "0123456789abcdef0123456789abcdef01234567"
EMPREINTE = "a" * 64
EMPREINTE_18637 = "b" * 64
#: La lane qui PORTE la PR : elle differe de la lane du dossier, sinon toute
#: nomination serait une auto-attestation.
PORTEUSE = "myia-po-2026:CoursIA"
#: La lane qui emet le dossier.
EMETTRICE = "myia-po-2025:CoursIA-2"


def _snapshot(**champs) -> dict:
    """Un instantane minimal : la decision ne lit que ces champs."""
    base = {
        "number": 123,
        "body": f"Grain: MED/harnais -- lane {PORTEUSE} -- prev: MED",
        "headRefOid": HEAD,
        "state": "OPEN",
        "title": "PR title",
        "isDraft": False,
        "baseRefName": "main",
        "baseLiveness": "live",
        "comments": [],
        "reviews": [],
        "threads": [{"isResolved": True}],
        "checkRuns": [
            {
                "id": 1,
                "name": "PR gate",
                "status": "completed",
                "conclusion": "success",
                "started_at": "2026-09-20T10:00:00Z",
                "output": {"title": "PR gate -- all green"},
            }
        ],
        "changedFiles": 3,
        "additions": 42,
        "deletions": 7,
    }
    base.update(champs)
    return base


def _champs(**champs: str) -> dict:
    """Les champs d'un dossier READY, coherent et atteste."""
    base = {
        "schema": "1",
        "lane": EMETTRICE,
        "pr": "123",
        "head": HEAD,
        "complete": "true",
        "body": "read",
        "comments-reviewed": "1",
        "reviews-reviewed": "0",
        "threads-reviewed": "1",
        "threads-unresolved": "0",
        "surfaces-sha256": EMPREINTE,
        "diff-files": "3",
        "diff-additions": "42",
        "diff-deletions": "7",
        "checks": "latest-wins-green",
        "b0": "clear",
        "scope": "pass",
        "domain": "pass",
        "verdict": "READY",
        "organ": "check_adjoint_prevalidation.py",
        "organ-command": (
            "python scripts/check_adjoint_prevalidation.py --derive-verdict 123"
        ),
        "organ-rc": "0",
    }
    base.update(champs)
    return base


def _dossier(**champs: str) -> apd.Dossier:
    """Un dossier maquette, au comment 1 (le compte atteste)."""
    return apd.Dossier(_champs(**champs), 1, "jsboige", "2026-09-20T10:00:00Z")


def _collaborateurs(**overrides) -> apd.Collaborators:
    """Des collaborateurs MAQUETTES : la decision est exercee seule."""
    defauts = dict(
        surfaces_fingerprint=lambda snapshot, limit, after: EMPREINTE,
        pre18637_surfaces_fingerprint=(
            lambda snapshot, limit, after: EMPREINTE_18637
        ),
        first_divergent_surface=(
            lambda snapshot, limit, after: "comments=1, reviews=0"
        ),
        attested_reviews=lambda snapshot, after: [],
        accepted_dossier_authors=frozenset({"jsboige"}),
        app_login_prefix="coursia-lane-",
        app_dossier_lanes=("ai-01",),
    )
    defauts.update(overrides)
    return apd.Collaborators(**defauts)


def _decider(snapshot=None, *, dossier=None, **collaborateurs) -> list[str]:
    """La decision de la validation, seule, sans l'organe."""
    return apd.validate_dossier(
        _dossier() if dossier is None else dossier,
        _snapshot() if snapshot is None else snapshot,
        collaborators=_collaborateurs(**collaborateurs),
    )


# ---------------------------------------------------------------------------
# La purete du module.
# ---------------------------------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni disque, ni journal, ni pool de fils -- sur l'ARBRE
    SYNTAXTIQUE."""
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent", "asyncio", "http",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    "le module de decision n'importe pas %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                "le module de decision n'importe pas %s" % noeud.module)


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il ne fait que trier des donnees
    recues."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, "le module de decision ne lit pas l'horloge (%s())" % nom


def test_le_module_ne_lit_pas_le_disque_n_ecrit_pas_de_sortie():
    """Ni fichier ouvert, ni sortie ecrite : le module ne parle a PERSONNE."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                "le module de decision n'appelle pas %s()" % nom)


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne se relit pas lui-meme : la fleche est a sens unique."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_adjoint_prevalidation" not in alias.name, (
                    "le module de decision ne doit pas importer l'organe")
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_adjoint_prevalidation" not in (noeud.module or ""), (
                "le module de decision ne doit pas importer l'organe")


def test_le_module_n_importe_que_la_bibliotheque_standard_et_un_module_pur():
    """Le module n'a qu'une seule dependance dans le depot -- et elle est
    PURE : le vocabulaire des verdicts y vit, et ce module ne parle a
    personne non plus."""
    racines = set()
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            racines.update(a.name.split(".")[0] for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            if noeud.level == 0 and noeud.module:
                racines.add(noeud.module.split(".")[0])
    assert racines <= {
        "__future__", "dataclasses", "re", "typing",
        "adjoint_prevalidation_classify",
    }, racines

    dependance = ast.parse(CLASSIFY_PATH.read_text(encoding="utf-8"))
    pures = set()
    for noeud in ast.walk(dependance):
        if isinstance(noeud, ast.Import):
            pures.update(a.name.split(".")[0] for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            if noeud.level == 0 and noeud.module:
                pures.add(noeud.module.split(".")[0])
    assert pures <= {"__future__", "dataclasses", "datetime", "typing"}, pures


# ---------------------------------------------------------------------------
# La decision : chaque branche, seule.
# ---------------------------------------------------------------------------


def test_un_dossier_ready_coherent_ne_declenche_aucun_refus():
    assert _decider() == []


def test_une_base_non_main_est_refusee():
    erreurs = _decider(_snapshot(baseRefName="feature", baseLiveness="unreadable"))
    assert len(erreurs) == 1
    assert "baseRefName must be 'main'" in erreurs[0]


def test_une_base_vivante_nomme_le_cas_attendre():
    erreurs = _decider(_snapshot(baseRefName="feature", baseLiveness="live"))
    assert erreurs[0].startswith("base-live-not-main:feature")


def test_une_base_morte_nomme_le_cas_recibler():
    erreurs = _decider(_snapshot(baseRefName="feature", baseLiveness="gone"))
    assert erreurs[0].startswith("base-gone:feature")


def test_une_base_illisible_nome_aucun_etat_qu_it_n_a_pas_lu():
    """Fail-closed : le refus generique reste quand la mesure est
    inexploitable."""
    erreurs = _decider(
        _snapshot(baseRefName="feature", baseLiveness="unreadable"))
    assert erreurs[0].startswith("baseRefName must be 'main'")


def test_une_claim_checks_contredite_est_refusee():
    snapshot = _snapshot(checkRuns=[{
        "id": 1,
        "name": "PR gate",
        "status": "completed",
        "conclusion": "failure",
        "started_at": "2026-09-20T10:00:00Z",
    }])
    erreurs = _decider(snapshot)
    assert any(
        "checks claim 'latest-wins-green' is contradicted by live check" in e
        for e in erreurs
    ), erreurs


def test_un_check_requis_absent_contredit_la_claim():
    """#18579 : un check requis sans run conclu est une contradiction."""
    erreurs = _decider(_snapshot(checkRuns=[]))
    assert any(
        "absence of required check 'PR gate' on the head" in e for e in erreurs
    ), erreurs


def test_un_blocked_sans_champ_bloquant_est_refuse():
    """#17887 : un BLOCKED qui ne nomme rien ne peut pas porter une
    raison."""
    dossier = _dossier(verdict="BLOCKED", checks="latest-wins-green")
    erreurs = _decider(dossier=dossier)
    assert any("BLOCKED names no blocking field" in e for e in erreurs), erreurs


def test_un_blocked_qui_nomme_un_champ_bloquant_passe():
    dossier = _dossier(verdict="BLOCKED", checks="rouge")
    erreurs = _decider(dossier=dossier)
    assert not any("BLOCKED names no blocking field" in e for e in erreurs)


def test_une_lane_non_qualifiante_est_refusee():
    erreurs = _decider(dossier=_dossier(lane="inconnue:CoursIA"))
    assert any(
        "lane must be one of the qualifying cluster lanes" in e for e in erreurs
    ), erreurs


def test_l_auto_attestation_est_refusee():
    """La lane qui porte la PR ne peut pas s'auto-attester."""
    dossier = _dossier(lane=PORTEUSE)
    erreurs = _decider(dossier=dossier)
    assert any("self-prevalidation refused" in e for e in erreurs), erreurs


def test_un_corps_sans_tag_lisible_est_refuse():
    snapshot = _snapshot(body="PR body sans tag")
    erreurs = _decider(snapshot)
    assert any(
        "carrying lane cannot be established" in e for e in erreurs
    ), erreurs


def test_une_pr_hors_flotte_ne_demande_pas_de_tiers():
    """#17791 : une session de maintenance ne porte aucune lane de la
    flotte -- la regle du tiers n'a personne a comparer."""
    snapshot = _snapshot(
        headRefName="claude/maintenance",
        body=f"Grain: MED/harnais -- lane {PORTEUSE}\n\nHors flotte",
    )
    erreurs = _decider(snapshot, dossier=_dossier(lane=PORTEUSE))
    assert not any("self-prevalidation refused" in e for e in erreurs), erreurs


def test_un_auteur_non_accepte_est_refuse():
    """#17437 : l'ensemble des auteurs acceptes est partage avec les gates
    voisins -- une copie divergerait au premier changement de lane."""
    dossier = apd.Dossier(_champs(), 1, "inconnu", "2026-09-20T10:00:00Z")
    erreurs = _decider(dossier=dossier)
    assert any(
        "is not an accepted dossier author" in e for e in erreurs
    ), erreurs


def test_une_tete_non_sha_est_refusee():
    erreurs = _decider(dossier=_dossier(head="abcd"))
    assert any(
        "head must be a full lowercase 40-character SHA" in e for e in erreurs
    ), erreurs


def test_une_empreinte_non_sha256_est_refusee():
    erreurs = _decider(dossier=_dossier(**{"surfaces-sha256": "abc"}))
    assert any(
        "surfaces-sha256 must be a lowercase SHA-256" in e for e in erreurs
    ), erreurs


def test_des_surfaces_divergentes_sont_refusees():
    """#16931 : le refus nomme la surface divergente."""
    erreurs = _decider(dossier=_dossier(**{"surfaces-sha256": "c" * 64}))
    assert any(
        "discussion surfaces changed or were not fully attested" in e
        for e in erreurs
    ), erreurs


def test_un_compte_perime_est_refuse():
    snapshot = _snapshot(changedFiles=4)
    erreurs = _decider(snapshot)
    assert any(
        "diff-files is stale: dossier=3, live=4" in e for e in erreurs
    ), erreurs


def test_une_tete_perimee_est_refusee():
    snapshot = _snapshot(headRefOid="f" * 40)
    erreurs = _decider(snapshot)
    assert any(
        f"head is stale: dossier={HEAD}, live={'f' * 40}" in e for e in erreurs
    ), erreurs


def test_une_pr_fermee_est_refusee():
    erreurs = _decider(_snapshot(state="MERGED"))
    assert any("pull request state must be OPEN" in e for e in erreurs), erreurs


def test_une_branche_draft_est_refusee():
    erreurs = _decider(_snapshot(isDraft=True))
    assert any("draft pull request cannot be READY" in e for e in erreurs)


def test_un_fil_non_resolu_est_refuse():
    erreurs = _decider(
        _snapshot(threads=[{"isResolved": False}]),
        dossier=_dossier(**{"threads-unresolved": "1"}),
    )
    assert any("READY requires zero unresolved threads" in e for e in erreurs)


def test_un_compte_de_fils_perime_est_refuse():
    """Le compte atteste qui ne correspond plus au vif est un refus.
    """
    erreurs = _decider(_snapshot(threads=[{"isResolved": False}]))
    assert any(
        "threads-unresolved is stale: dossier=0, live=1" in e for e in erreurs
    ), erreurs


def test_un_diff_vide_est_refuse():
    """Un READY sur un diff vide est une contradiction avec soi-meme."""
    erreurs = _decider(_snapshot(changedFiles=0))
    assert any(
        "READY requires a non-empty diff: 0 files changed" in e for e in erreurs
    ), erreurs


def test_un_blocked_ne_demande_pas_de_tete_vive():
    """Seul un READY est refute : un BLOCKED atteste la NON-mergeabilite."""
    dossier = _dossier(verdict="BLOCKED", checks="rouge")
    erreurs = _decider(
        _snapshot(isDraft=True, changedFiles=0, state="MERGED"),
        dossier=dossier,
    )
    assert not any("cannot be READY" in e for e in erreurs), erreurs
    assert not any("READY requires" in e for e in erreurs), erreurs


# ---------------------------------------------------------------------------
# Le contrat du dossier seul.
# ---------------------------------------------------------------------------


def test_le_schema_doit_valoir_1():
    erreurs = apd.dossier_self_consistency_errors(
        {"schema": "2", "complete": "true", "body": "read", "verdict": "BLOCKED"}
    )
    assert erreurs == ["schema must be '1'"]


def test_le_verdict_doit_etre_canonique():
    erreurs = apd.dossier_self_consistency_errors({"verdict": "PEUT-ETRE"})
    assert any("verdict must be one of" in e for e in erreurs), erreurs


def test_un_ready_demande_les_quatre_champs_de_merite():
    erreurs = apd.dossier_self_consistency_errors({"verdict": "READY"})
    assert any("checks must be 'latest-wins-green'" in e for e in erreurs)
    assert any("b0 must be 'clear'" in e for e in erreurs)
    assert any("scope must be 'pass'" in e for e in erreurs)


def test_un_ready_demande_le_domaine():
    erreurs = apd.dossier_self_consistency_errors(
        {"verdict": "READY", "domain": "peut-etre"}
    )
    assert any("domain must be 'pass' or 'not-applicable'" in e for e in erreurs)


def test_un_ready_demande_la_provenance():
    """#18933 : un READY doit etre le rendu d'un organe."""
    erreurs = apd.dossier_self_consistency_errors({"verdict": "READY"})
    assert any(
        "organ is required when verdict is READY" in e for e in erreurs
    ), erreurs
    assert any(
        "organ-command is required when verdict is READY" in e for e in erreurs
    ), erreurs
    assert any(
        "organ-rc is required when verdict is READY" in e for e in erreurs
    ), erreurs


def test_un_ready_demande_le_nom_de_l_organe():
    erreurs = apd.dossier_self_consistency_errors(
        {"verdict": "READY", "organ": "un_autre_organe.py"}
    )
    assert any(
        "organ must be 'check_adjoint_prevalidation.py'" in e for e in erreurs
    ), erreurs


def test_un_ready_demande_la_commande_de_l_organe():
    erreurs = apd.dossier_self_consistency_errors(
        {
            "verdict": "READY",
            "organ-command": "python scripts/check_adjoint_prevalidation.py "
            "--derive-verdict 999",
        },
        123,
    )
    assert any("organ-command must invoke" in e for e in erreurs), erreurs


def test_un_ready_demande_le_rc_de_l_organe():
    erreurs = apd.dossier_self_consistency_errors(
        {"verdict": "READY", "organ-rc": "3"}
    )
    assert any("organ-rc must be '0'" in e for e in erreurs), erreurs


def test_un_blocked_ne_demande_pas_la_provenance():
    """Un BLOCKED honnete porte sa raison en prose : pas de provenance
    exigee -- mais les champs de base, si."""
    erreurs = apd.dossier_self_consistency_errors(
        {"schema": "1", "complete": "true", "body": "read", "verdict": "BLOCKED"}
    )
    assert erreurs == []


def test_la_commande_de_l_organe_est_verifiee_seulement_si_elle_est_liee():
    """Un dossier non lie a une cible n'est pas devine : le controle est
    saute, pas suppose."""
    erreurs = apd.dossier_self_consistency_errors(
        {"verdict": "READY", "organ-command": "peut-importe-quoi"}, None
    )
    assert not any("organ-command must invoke" in e for e in erreurs)


# ---------------------------------------------------------------------------
# La couture : l'organe, le module, et ce qui n'existe qu'en un seul endroit.
# ---------------------------------------------------------------------------


def _snapshot_reelle() -> dict:
    """Un instantane REEL : le dossier y est pose par la lane tierce."""
    snapshot = _snapshot()
    snapshot["comments"] = [{"author": {"login": "jsboige"}, "body": "commentaire"}]
    snapshot["comments"].append({
        "author": {"login": "jsboige"},
        "body": _corps_dossier(snapshot),
    })
    return snapshot


def _corps_dossier(snapshot: dict) -> str:
    """Le corps d'un dossier atteste, avec l'empreinte des surfaces lue."""
    champs = _champs(**{
        "surfaces-sha256": mod.surfaces_fingerprint(snapshot),
        "comments-reviewed": "1",
        "reviews-reviewed": "0",
    })
    return "\n".join([mod.START] + [
        "%s: %s" % (cle, valeur) for cle, valeur in champs.items()] + [mod.END])


def _dossier_reel(snapshot: dict) -> apd.Dossier:
    dossier, _ = mod.parse_dossier(
        _corps_dossier(snapshot), 1, "jsboige", "2026-09-20T10:00:00Z"
    )
    assert dossier is not None
    return dossier


def _collaborateurs_de_l_organe() -> apd.Collaborators:
    """Les collaborateurs de l'organe, lus tels que l'organe les resout."""
    return apd.Collaborators(
        surfaces_fingerprint=mod.surfaces_fingerprint,
        pre18637_surfaces_fingerprint=mod.pre18637_surfaces_fingerprint,
        first_divergent_surface=mod._first_divergent_surface,
        attested_reviews=mod._attested_reviews,
        accepted_dossier_authors=mod.gh_identity.ACCEPTED_DOSSIER_AUTHORS,
        app_login_prefix=mod.gh_identity.APP_LOGIN_PREFIX,
        app_dossier_lanes=mod.gh_identity.APP_DOSSIER_LANES,
    )


def test_l_organe_rend_ce_que_le_module_rend():
    """Sur un instantane REEL, l'organe et le module rendent la meme liste
    de refus, dans le meme ordre."""
    snapshot = _snapshot_reelle()
    dossier = _dossier_reel(snapshot)
    assert mod.validate_dossier(dossier, snapshot) == apd.validate_dossier(
        dossier,
        snapshot,
        collaborators=_collaborateurs_de_l_organe(),
    )


def test_l_organe_resout_les_collaborateurs_au_moment_de_l_appel(monkeypatch):
    """Un collaborateur remplace sur l'organe atteint la decision : la
    resolution se fait AU MOMENT DE L'APPEL, pas a l'import."""
    snapshot = _snapshot_reelle()
    dossier = _dossier_reel(snapshot)
    monkeypatch.setattr(mod, "surfaces_fingerprint", lambda *_a: "d" * 64)
    erreurs = mod.validate_dossier(dossier, snapshot)
    assert any(
        "discussion surfaces changed or were not fully attested" in e
        for e in erreurs
    ), erreurs


def test_les_symboles_de_l_organe_sont_relus_depuis_le_module():
    """Une seule definition, deux consommateurs : l'organe ne recopie rien."""
    assert mod.Dossier is apd.Dossier
    assert mod.blocking_fields is apd.blocking_fields
    assert mod.check_claim_contradictions is apd.check_claim_contradictions
    assert mod.latest_wins_check_runs is apd.latest_wins_check_runs
    assert mod.dossier_self_consistency_errors is (
        apd.dossier_self_consistency_errors
    )
    assert mod.base_ref_error is apd.base_ref_error
    assert mod.carrying_lane is apd.carrying_lane
    assert mod.is_out_of_fleet is apd.is_out_of_fleet
    assert mod.QUALIFYING_LANES is apd.QUALIFYING_LANES
    assert mod.GRAIN_LANE_RE is apd.GRAIN_LANE_RE
    assert mod.ORGAN_NAME == apd.ORGAN_NAME
    assert mod.CANONICAL_BASE == apd.CANONICAL_BASE
    assert mod.INTEGER_FIELDS is apd.INTEGER_FIELDS


def test_le_vocabulaire_des_verdicts_a_une_seule_source():
    """Le gate, la file et ce module nomment la meme chose : une source, pas
    deux."""
    assert mod.VERDICT_READY == apd.VERDICT_READY
    assert mod.VERDICT_BLOCKED == apd.VERDICT_BLOCKED
    assert apd.CANONICAL_VERDICTS == (apd.VERDICT_READY, apd.VERDICT_BLOCKED)


def test_le_module_ne_depend_pas_de_l_organe_a_l_execution():
    """Le module se suffit : la decision est prise sans l'organe."""
    assert apd.validate_dossier.__module__ == apd.__name__
    assert "check_adjoint_prevalidation" not in apd.__name__


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
