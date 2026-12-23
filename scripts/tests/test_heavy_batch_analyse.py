"""Analyse et sélection du lot lourd -- module pur (#26364, tranche T7).

La suite vérifie trois choses :

1. le COMPORTEMENT du module `heavy_batch_analyse` : créneaux, fiches de PR,
   sélection du lot, porte du coordinateur, verdict de bissection, résumé et
   rendu ;
2. la PURETÉ, sur l'arbre syntaxique : aucune lecture de fichier, aucun appel
   réseau, aucune horloge, aucune journalisation, aucun `print`, aucun code
   de sortie -- avec un TÉMOIN NÉGATIF qui prouve que le contrôle mord ;
3. le COUPLAGE : l'organe `heavy_batch` réexporte les noms déplacés, ne les
   redéfinit pas, et garde leur identité.
"""
from __future__ import annotations

import ast
import sys
from datetime import datetime, timezone
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import heavy_batch  # noqa: E402
import heavy_batch_analyse as analyse  # noqa: E402

MODULE_PATH = CI_DIR / "heavy_batch_analyse.py"
ORGANE_PATH = CI_DIR / "heavy_batch.py"
ARBRE = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))

#: Les fonctions et la classe sortis de l'organe vers le module.
NOMS_DEPLACES = (
    "Slot",
    "active_slot",
    "build_entry",
    "select_batch",
    "coordinator_approval",
    "pr_dispatched_autorise",
    "summarize",
    "_parse_iso",
    "bisect_verdict",
    "pr_number_from_subject",
    "_render_slot",
    "_render_batch",
    "_render_summary",
)

#: Les constantes réexportées (l'organe garde les mêmes valeurs).
CONSTANTES_PARTAGEES = (
    "COORDINATOR_LOGIN",
    "SLOTS",
    "BISECT_GOOD",
    "BISECT_BAD",
    "BISECT_SKIP",
    "UNMEASURABLE_MARKERS",
)

BIBLIOTHEQUES_PURES = {"__future__", "re", "datetime", "typing",
                       "pool_review_verdicts"}

APPELS_INTERDITS = {"open", "print", "input", "exec", "eval", "compile",
                    "__import__", "breakpoint", "globals", "locals", "vars",
                    "help", "exit", "quit"}

RACINES_INTERDITES = {"os", "sys", "subprocess", "socket", "time", "random",
                      "logging", "urllib", "requests", "httpx", "pathlib",
                      "shutil", "tempfile", "io", "asyncio", "threading",
                      "multiprocessing", "pickle", "sqlite3", "platform",
                      "getpass", "webbrowser", "ssl", "secrets", "uuid",
                      "importlib", "json"}

#: Lectures d'horloge. `fromisoformat` et `replace` n'y sont PAS : lire un
#: horodatage déjà reçu ou poser un fuseau est une opération pure.
HORLOGE = {"now", "today", "utcnow", "fromtimestamp", "time", "monotonic",
           "perf_counter", "gmtime", "localtime"}


# ---------------------------------------------------------------------------
# La pureté, sur l'arbre syntaxique (avec témoin négatif)
# ---------------------------------------------------------------------------

def _fautes_de_purete(arbre: ast.AST) -> list[str]:
    """La liste des fautes de pureté d'un arbre syntaxique.

    Extraite pour porter le TÉMOIN NÉGATIF : le même contrôle doit trouver
    des fautes dans un code saboté, sans quoi il ne prouve rien.
    """
    fautes: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in BIBLIOTHEQUES_PURES:
                    fautes.append(f"import interdit {racine} ligne {noeud.lineno}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if not noeud.module or noeud.level:
                fautes.append(f"import relatif interdit ligne {noeud.lineno}")
            elif racine not in BIBLIOTHEQUES_PURES:
                fautes.append(f"import interdit {racine} ligne {noeud.lineno}")
        if isinstance(noeud, ast.Call):
            fonction = noeud.func
            if isinstance(fonction, ast.Name) and fonction.id in APPELS_INTERDITS:
                fautes.append(f"appel interdit {fonction.id} ligne {noeud.lineno}")
            if isinstance(fonction, ast.Attribute) and fonction.attr in HORLOGE:
                fautes.append(f"lecture d'horloge {fonction.attr} ligne {noeud.lineno}")
        if isinstance(noeud, ast.Attribute):
            if isinstance(noeud.value, ast.Name) and noeud.value.id in RACINES_INTERDITES:
                fautes.append(
                    f"racine interdite {noeud.value.id}.{noeud.attr} ligne {noeud.lineno}")
        if isinstance(noeud, ast.Name) and isinstance(noeud.ctx, ast.Load):
            if noeud.id in RACINES_INTERDITES:
                fautes.append(f"nom interdit {noeud.id} ligne {noeud.lineno}")
        if isinstance(noeud, ast.Name) and noeud.id in {"SystemExit"}:
            fautes.append(f"code de sortie {noeud.id} ligne {noeud.lineno}")
    return fautes


def test_le_module_n_importe_que_des_bibliotheques_pures() -> None:
    assert _fautes_de_purete(ARBRE) == []
    importes = set()
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            importes.update(alias.name.split(".")[0] for alias in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            importes.add((noeud.module or "").split(".")[0])
    assert "heavy_batch" not in importes, "le module pur ne doit pas importer l'organe"


def test_le_module_ne_contient_aucun_print_ni_aucun_code_de_sortie() -> None:
    interdits = {"print", "SystemExit", "exit"}
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Name):
            assert noeud.id not in interdits, f"ligne {noeud.lineno}"
        if isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name):
            assert noeud.func.id != "print", f"ligne {noeud.lineno}"


def test_le_controle_de_purete_mord_sur_un_temoin_negatif() -> None:
    """TÉMOIN NÉGATIF : un code saboté doit produire des fautes.

    Sans ce témoin, un contrôle debranché (qui ne trouve jamais rien) se
    presenterait comme un module pur.
    """
    sabotage = ast.parse(
        "import os, subprocess\n"
        "from datetime import datetime\n"
        "def fuir():\n"
        "    open('secret.txt').read()\n"
        "    print(datetime.now())\n"
        "    subprocess.run(['gh', 'api'])\n"
        "    raise SystemExit(1)\n"
    )
    fautes = _fautes_de_purete(sabotage)
    assert fautes, "le témoin négatif doit faire rougir le contrôle de pureté"
    assert any("open" in faute for faute in fautes)
    assert any("now" in faute for faute in fautes)
    assert any("print" in faute for faute in fautes)
    assert any("SystemExit" in faute for faute in fautes)


# ---------------------------------------------------------------------------
# Comportement du module
# ---------------------------------------------------------------------------

def _entry(number: int, **kwargs) -> dict:
    base = {
        "number": number,
        "title": f"PR {number}",
        "created_at": f"2026-11-0{number}T00:00:00Z",
        "head_sha": f"sha-{number}",
        "fork": False,
        "approved_by_coordinator": True,
        "verdict": "LGTM",
        "merge_state_status": "CLEAN",
    }
    base.update(kwargs)
    return base


def _node(**kwargs) -> dict:
    base = {
        "number": 8,
        "title": "une PR",
        "createdAt": "2026-11-01T00:00:00Z",
        "headRefOid": "sha-8",
        "isCrossRepository": False,
        "mergeStateStatus": "CLEAN",
        "reviews": [],
        "comments": [],
    }
    base.update(kwargs)
    return base


def test_le_creneau_actif_suit_les_quatre_fenetres() -> None:
    for heure, nom in ((5, "creneau-1"), (11, "creneau-2"), (18, "creneau-3"),
                       (23, "creneau-4"), (2, "creneau-4")):
        slot = analyse.active_slot(datetime(2026, 11, 9, heure, 0, tzinfo=timezone.utc))
        assert slot is not None and slot.name == nom
    assert len(analyse.SLOTS) == 4
    assert analyse.SLOTS[-1].deadline_minutes == 24 * 60
    assert analyse.SLOTS[0].as_dict() == {
        "nom": "creneau-1", "debut_utc": "04:30", "echeance_utc": "10:00"}


def test_build_entry_lit_le_verdict_dans_les_corps_et_la_tete_exacte() -> None:
    node = _node(
        comments=[{"author": {"login": "jsboige"}, "body": "VERDICT: LGTM",
                   "createdAt": "2026-11-02T00:00:00Z"}],
        isCrossRepository=True,
    )
    entry = analyse.build_entry(node)
    assert entry["verdict"] == "LGTM"
    assert entry["approved_by_coordinator"] is False
    assert entry["fork"] is True
    assert entry["head_sha"] == "sha-8"
    # une APPROVE du coordinateur sur la tete exacte est reconnue
    approuve = _node(
        reviews=[{"author": {"login": "myia-ai-01"}, "state": "APPROVED",
                  "commit_id": "sha-8", "submittedAt": "2026-11-02T00:00:00Z"}],
        isCrossRepository=True,
    )
    assert analyse.build_entry(approuve)["approved_by_coordinator"] is True
    # l'approbation ne vaut que pour la tete couverte
    autre = analyse.build_entry(dict(approuve, headRefOid="sha-8-bis"))
    assert autre["approved_by_coordinator"] is False


def test_build_entry_accepte_les_valeurs_calculees() -> None:
    entry = analyse.build_entry(
        _node(), verdict="CONCERNS", approved_by_coordinator=True)
    assert entry["verdict"] == "CONCERNS"
    assert entry["approved_by_coordinator"] is True


def test_select_batch_nomme_les_exclusions_et_ordonne_par_anciennete() -> None:
    entries = [
        _entry(3, created_at="2026-11-03T00:00:00Z"),
        _entry(1, created_at="2026-11-01T00:00:00Z"),
        _entry(2, created_at="2026-11-02T00:00:00Z",
               fork=True, approved_by_coordinator=False),
        _entry(4, created_at="2026-11-04T00:00:00Z",
               approved_by_coordinator=False, verdict="SANS-REVIEW"),
    ]
    selected, excluded = analyse.select_batch(entries, 0)
    assert [e["number"] for e in selected] == [1, 3]
    motifs = {e["number"]: e["motif"] for e in excluded}
    assert "fork" in motifs[2] and "APPROVE" in motifs[2]
    assert "APPROVE" in motifs[4] and "SANS-REVIEW" in motifs[4]
    # max_prs <= 0 ne plafonne pas ; un plafond positif coupe apres selection
    selected, excluded = analyse.select_batch(entries, 1)
    assert [e["number"] for e in selected] == [1]
    assert any("lot plein" in e["motif"] for e in excluded)


def test_pr_dispatched_autorise_garde_le_fork() -> None:
    autorise, motif = analyse.pr_dispatched_autorise(
        {"fork": True, "approved_by_coordinator": False})
    assert autorise is False and "fork" in motif
    assert analyse.pr_dispatched_autorise(
        {"fork": True, "approved_by_coordinator": True}) == (True, "")
    assert analyse.pr_dispatched_autorise(
        {"fork": False, "approved_by_coordinator": False}) == (True, "")


def test_coordinator_approval_est_latest_wins_et_fail_closed() -> None:
    tete = "sha-8"
    approuve = {"user": {"login": "myia-ai-01"}, "state": "APPROVED", "commit_id": tete}
    change = {"user": {"login": "myia-ai-01"}, "state": "CHANGES_REQUESTED", "commit_id": tete}
    autre = {"user": {"login": "hermes"}, "state": "APPROVED", "commit_id": tete}
    assert analyse.coordinator_approval([approuve], tete) is True
    assert analyse.coordinator_approval([approuve, change], tete) is False
    assert analyse.coordinator_approval([change, approuve], tete) is True
    assert analyse.coordinator_approval([autre], tete) is False
    assert analyse.coordinator_approval([{"user": {"login": "myia-ai-01"},
                                          "state": "APPROVED"}], tete) is False
    assert analyse.coordinator_approval([approuve], None) is False
    assert analyse.coordinator_approval({"pas": "une liste"}, tete) is False


def test_summarize_mesure_la_duree_et_le_creneau_de_debut() -> None:
    results = {
        "started_at": "2026-11-09T04:30:00+00:00",
        "finished_at": "2026-11-09T09:00:00+00:00",
        "prs": [{"number": 1, "statut": "vert"}, {"number": 2, "statut": "rouge"}],
    }
    payload = analyse.summarize(
        results, datetime(2026, 11, 9, 11, 5, tzinfo=timezone.utc))
    assert payload["creneau"]["nom"] == "creneau-1"
    assert payload["duree_lot_s"] == 16200
    assert payload["fin_avant_echeance"] is True
    assert payload["prs_concernes"] == 2 and payload["prs_rouges"] == 1
    # le dernier creneau admet un fin apres minuit sans deborder
    results["started_at"] = "2026-11-09T21:30:00+00:00"
    results["finished_at"] = "2026-11-10T01:00:00+00:00"
    payload = analyse.summarize(
        results, datetime(2026, 11, 10, 1, 5, tzinfo=timezone.utc))
    assert payload["creneau"]["nom"] == "creneau-4"
    assert payload["fin_avant_echeance"] is False
    # sans debut, l'echeance est indeterminee
    payload = analyse.summarize(
        {"prs": [], "finished_at": "2026-11-09T11:00:00+00:00"},
        datetime(2026, 11, 9, 11, 5, tzinfo=timezone.utc))
    assert payload["duree_lot_s"] is None and payload["fin_avant_echeance"] is None


def test_summarize_reprend_l_arbre_et_le_coupable() -> None:
    results = {
        "started_at": "2026-11-09T04:30:00+00:00",
        "finished_at": "2026-11-09T05:00:00+00:00",
        "prs": [],
        "integration": {
            "statut": "rouge",
            "arbre": {"prs_integrees": [1, 2], "conflits": [{"pr": 3}]},
            "bissection": {"statut": "bissection-effectuee", "pr_coupable": 2},
        },
    }
    payload = analyse.summarize(
        results, datetime(2026, 11, 9, 5, 5, tzinfo=timezone.utc))
    arbre = payload["arbre_integration"]
    assert arbre == {
        "statut": "rouge", "prs_integrees": [1, 2], "conflits": [{"pr": 3}],
        "pr_coupable": 2, "bissection": "bissection-effectuee"}


def test_parse_iso_suppose_utc_sans_fuseau() -> None:
    assert analyse._parse_iso("2026-11-09T04:30:00").tzinfo == timezone.utc
    assert (analyse._parse_iso("2026-11-09T05:30:00+01:00")
            .astimezone(timezone.utc).hour == 4)


def test_bisect_verdict_traduit_vert_rouge_et_indetermine() -> None:
    assert analyse.bisect_verdict(0, "") == analyse.BISECT_GOOD
    assert analyse.bisect_verdict(1, "FAILED tests/x.py") == analyse.BISECT_BAD
    assert analyse.bisect_verdict(1, "ModuleNotFoundError: numpy") == analyse.BISECT_SKIP
    assert analyse.bisect_verdict(124, "delai depasse") == analyse.BISECT_SKIP
    assert analyse.bisect_verdict(1, "ImportError while importing x") == analyse.BISECT_SKIP


def test_pr_number_from_subject_lit_la_marque_du_lot() -> None:
    assert analyse.pr_number_from_subject("lot: PR #42") == 42
    assert analyse.pr_number_from_subject("lot: PR #7 (suite)") == 7
    assert analyse.pr_number_from_subject("Commit initial") is None
    assert analyse.pr_number_from_subject(None) is None


def test_les_rendus_sont_purs_et_stables() -> None:
    slot_payload = {
        "maintenant_utc": "2026-11-09T05:00:00+00:00",
        "creneau": {"nom": "creneau-1", "debut_utc": "04:30", "echeance_utc": "10:00"},
        "creneaux": [{"nom": "creneau-1", "debut_utc": "04:30",
                      "echeance_utc": "10:00"}],
    }
    assert analyse._render_slot(slot_payload) == (
        "maintenant (UTC) : 2026-11-09T05:00:00+00:00\n"
        "creneau actif : creneau-1 (04:30 -> 10:00)\n"
        "  - creneau-1 : 04:30 -> 10:00\n")
    assert "aucun" in analyse._render_slot(
        {"maintenant_utc": "x", "creneau": None, "creneaux": []})
    batch = {
        "pool_inspecte": 2,
        "selectionnees": [{"number": 1, "title": "T" * 70, "fork": True, "verdict": "LGTM"}],
        "exclues": [{"number": 2, "motif": "lot plein (taille maximale atteinte)"}],
    }
    rendu = analyse._render_batch(batch)
    assert "PRs inspectees : **2**" in rendu
    assert "| #1 | " + "T" * 60 + " | oui | LGTM |" in rendu
    assert "### Exclues" in rendu and "#2 — lot plein" in rendu
    resume = analyse._render_summary({
        "creneau": {"nom": "creneau-1", "debut_utc": "04:30", "echeance_utc": "10:00"},
        "duree_lot_s": None, "fin_avant_echeance": False,
        "prs_concernes": 3, "prs_rouges": 1,
        "arbre_integration": {"statut": "rouge", "prs_integrees": [1, 2],
                              "conflits": [{"pr": 3}], "bissection": "bissection-effectuee",
                              "pr_coupable": 2},
    })
    assert "inconnue" in resume and "non" in resume
    assert "conflits : #3" in resume and "**PR coupable : #2**" in resume


# ---------------------------------------------------------------------------
# Le couplage : l'organe réexporte sans redéfinir
# ---------------------------------------------------------------------------

def test_l_organe_reexpose_les_noms_du_module_sans_les_redefinir() -> None:
    arbre_organe = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    redefinis = [
        noeud.name for noeud in ast.walk(arbre_organe)
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        and noeud.name in NOMS_DEPLACES
    ]
    assert not redefinis, (
        "l'organe redefinit une fonction deplacee dans le module : "
        + ", ".join(sorted(redefinis)))
    classes = [
        noeud.name for noeud in arbre_organe.body if isinstance(noeud, ast.ClassDef)
    ]
    assert "Slot" not in classes, (
        "l'organe redefinit Slot : l'identite de la classe serait perdue")
    for nom in NOMS_DEPLACES:
        assert hasattr(heavy_batch, nom), nom
        assert getattr(heavy_batch, nom) is getattr(analyse, nom), nom
    for nom in CONSTANTES_PARTAGEES:
        assert hasattr(heavy_batch, nom), nom
        assert getattr(heavy_batch, nom) is getattr(analyse, nom), nom


def test_l_organe_appelle_le_coeur_pur_de_la_porte_et_de_la_bissection() -> None:
    """L'organe garde le gh/git et ses appels, mais sa decision vient du module."""
    source = ORGANE_PATH.read_text(encoding="utf-8")
    assert "return coordinator_approval(reviews, head_sha)" in source
    assert "return bisect_verdict(rc, output)" in source
