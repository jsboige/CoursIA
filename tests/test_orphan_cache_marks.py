#!/usr/bin/env python3
"""test_orphan_cache_marks.py -- la couche de MARQUAGE des caches orphelins (#26364, T7).

Deux familles de tests :
* le COMPORTEMENT du module pur scripts/ci/orphan_cache_marks.py sur des
  entrees realistes (lecture d'un step setup-python, deduplication, supersession,
  orphelinage par scope et par demande) ;
* les GARDES de l'extraction : purete du module lue sur l'arbre syntaxique, et
  refus d'une redefinition des fonctions deplacees dans l'organe.

Les tests sont purement CPU : aucun reseau, aucun disque, aucune horloge.
"""
from __future__ import annotations

import ast
import datetime as _dt
import inspect
import os
import sys
import unittest

_HERE = os.path.dirname(os.path.abspath(__file__))
_REPO = os.path.dirname(_HERE)
sys.path.insert(0, os.path.join(_REPO, "scripts", "ci"))

import evict_orphan_caches as eoc  # noqa: E402
import orphan_cache_marks as ocm  # noqa: E402

MODULE = os.path.join(_REPO, "scripts", "ci", "orphan_cache_marks.py")
ORGANE = os.path.join(_REPO, "scripts", "ci", "evict_orphan_caches.py")

# Les seize fonctions pures deplacees dans le module.
DEPLACEES = (
    "_mark_duplicate_keys", "_parse_step", "_mark_unrequested_keys",
    "_mark_superseded_traps", "_demand_from_workflow_text",
    "_mark_superseded_prefix_families", "_mark_orphan_branch_caches",
    "_mark_superseded", "_spec_covers", "_pick_last_witness",
    "_pr_branches_from_payload", "_swept_too_recently", "_next_link",
    "_pr_number_from_ref", "_parse_iso", "_strip_quotes",
)

DATE = "2026-12-14T10:00:00Z"
TARD = "2026-12-14T11:00:00Z"
TOT = "2026-12-14T09:00:00Z"


def _record(key, ref="refs/heads/main", quand=TARD, **extra):
    rec = {
        "id": 1,
        "key": key,
        "ref": ref,
        "size_bytes": 1000,
        "created_at": quand,
        "last_accessed_at": quand,
        "verdict": "KEEP",
        "reason": "provisoire",
    }
    rec.update(extra)
    return rec


class TestLecturesPures(unittest.TestCase):
    """Les petites lectures : date ISO, quotes, lien next, numero de PR."""

    def test_parse_iso_accepte_Z_et_decalage(self):
        self.assertEqual(
            ocm._parse_iso("2026-12-14T10:00:00Z"),
            _dt.datetime(2026, 12, 14, 10, 0, tzinfo=_dt.timezone.utc),
        )
        self.assertEqual(
            ocm._parse_iso("2026-12-14T11:00:00+01:00"),
            _dt.datetime(2026, 12, 14, 10, 0, tzinfo=_dt.timezone.utc),
        )

    def test_strip_quotes(self):
        self.assertEqual(ocm._strip_quotes("  'pip'  "), "pip")
        self.assertEqual(ocm._strip_quotes('"3.12"'), "3.12")
        self.assertEqual(ocm._strip_quotes("pip"), "pip")
        self.assertEqual(ocm._strip_quotes("'"), "'")
        self.assertEqual(ocm._strip_quotes(""), "")

    def test_next_link(self):
        entete = '<https://api.github.com/x?page=2>; rel="next", <https://api.github.com/x?page=9>; rel="last"'
        self.assertEqual(ocm._next_link(entete), "https://api.github.com/x?page=2")
        self.assertIsNone(ocm._next_link('<https://api.github.com/x?page=1>; rel="prev"'))
        self.assertIsNone(ocm._next_link(None))
        self.assertIsNone(ocm._next_link(""))

    def test_pr_number_from_ref(self):
        self.assertEqual(ocm._pr_number_from_ref("refs/pull/31987/merge"), 31987)
        self.assertEqual(ocm._pr_number_from_ref("refs/pull/12/head"), 12)
        self.assertIsNone(ocm._pr_number_from_ref("refs/heads/main"))
        self.assertIsNone(ocm._pr_number_from_ref(""))
        self.assertIsNone(ocm._pr_number_from_ref(None))


class TestSpecEtDemande(unittest.TestCase):
    """Le predicat de couverture d'une spec et la lecture des workflows."""

    def test_spec_covers(self):
        self.assertTrue(ocm._spec_covers("3.12", "3.12.14"))
        self.assertTrue(ocm._spec_covers("3.12.14", "3.12.14"))
        self.assertTrue(ocm._spec_covers("3.x", "3.12.14"))
        self.assertTrue(ocm._spec_covers("3", "3.12.14"))
        self.assertTrue(ocm._spec_covers("${{ matrix.python }}", "3.12.14"))
        self.assertTrue(ocm._spec_covers("", "3.12.14"))
        self.assertFalse(ocm._spec_covers("3.11", "3.12.14"))
        self.assertFalse(ocm._spec_covers("3.12.13", "3.12.14"))
        self.assertFalse(ocm._spec_covers("3.12.14.1", "3.12.14"))

    def test_parse_step_avec_et_sans_with(self):
        step = ocm._parse_step(
            "uses: actions/setup-python@v5",
            ["    with:", "      python-version: '3.12'", "      cache: 'pip'"],
        )
        self.assertEqual(step["uses"], "actions/setup-python@v5")
        self.assertEqual(step["python-version"], "'3.12'")
        self.assertEqual(step["cache"], "'pip'")
        self.assertEqual(ocm._parse_step("", []), {})
        self.assertEqual(ocm._parse_step("run: echo hello", []), {"run": "echo hello"})

    def test_demand_from_workflow_text(self):
        texte = """jobs:
  build:
    steps:
      - uses: actions/checkout@v4
      - name: Python
        uses: actions/setup-python@v5
        with:
          python-version: "3.12"
          cache: 'pip'
      - name: Python sans cache
        uses: actions/setup-python@v5
        with:
          python-version: "3.11"
      - uses: actions/setup-python@v5
        with:
          python-version: ${{ matrix.python }}
          cache: pip
"""
        self.assertEqual(
            ocm._demand_from_workflow_text(texte),
            [
                {"pm": "pip", "version": "3.12"},
                {"pm": "pip", "version": "${{ matrix.python }}"},
            ],
        )
        self.assertEqual(ocm._demand_from_workflow_text(""), [])


class TestTemoinEtPorte(unittest.TestCase):
    """Le temoin du dernier balayage et la porte de frequence."""

    def test_pick_last_witness(self):
        artefacts = [
            {"expired": False, "created_at": "2026-12-14T09:00:00Z"},
            {"expired": False, "created_at": "2026-12-14T11:00:00Z"},
            {"expired": True, "created_at": "2026-12-14T12:00:00Z"},
            {"expired": False, "updated_at": "2026-12-14T10:00:00Z"},
            {"expired": False, "created_at": "illisible"},
            {"expired": False},
        ]
        self.assertEqual(ocm._pick_last_witness(artefacts), TARD)
        self.assertEqual(ocm._pick_last_witness([]), "")

    def test_swept_too_recently(self):
        maintenant = _dt.datetime(2026, 12, 14, 11, 0, tzinfo=_dt.timezone.utc)
        self.assertTrue(ocm._swept_too_recently(TARD, maintenant, 60))
        self.assertFalse(ocm._swept_too_recently(TOT, maintenant, 60))
        self.assertFalse(ocm._swept_too_recently(None, maintenant, 60))
        self.assertFalse(ocm._swept_too_recently("", maintenant, 60))
        self.assertFalse(ocm._swept_too_recently(TARD, maintenant, 0))
        self.assertFalse(ocm._swept_too_recently(TARD, maintenant, -1))


class TestSupersession(unittest.TestCase):
    """Les regles de supersession : overlays, TRAP, familles par prefixe."""

    def test_mark_superseded_garde_les_plus_recentes(self):
        records = [
            _record("k1", famille="fam"), _record("k2", famille="fam"),
            _record("k3", famille="fam"),
        ]
        records[0]["family"] = records[1]["family"] = records[2]["family"] = "fam"
        records[0]["created_at"] = TOT
        records[1]["created_at"] = DATE
        records[2]["created_at"] = TARD
        ocm._mark_superseded(records, 2)
        self.assertEqual(records[2]["verdict"], "KEEP")
        self.assertEqual(records[1]["verdict"], "KEEP")
        self.assertEqual(records[0]["verdict"], "EVICT")
        self.assertEqual(records[0]["reason"], "superseded_beyond_latest_2")

    def test_mark_superseded_zero_desactive(self):
        r = _record("k", TOT)
        r["family"] = "fam"
        ocm._mark_superseded([r], 0)
        self.assertEqual(r["verdict"], "KEEP")

    def test_mark_superseded_epargne_les_refus(self):
        r = _record("k", TOT, verdict="REFUSE")
        r["family"] = "fam"
        ocm._mark_superseded([r], 1)
        self.assertEqual(r["verdict"], "REFUSE")

    def test_mark_superseded_traps_branche_par_defaut(self):
        main = _record("t1", ref="refs/heads/main", quand=TOT)
        recent = _record("t2", ref="refs/heads/main", quand=TARD)
        pr = _record("t3", ref="refs/pull/5/merge", quand=DATE)
        for r in (main, recent, pr):
            r["trap_family"] = "1-2.27.3-javascript"
        ocm._mark_superseded_traps([main, recent, pr], "main", 1)
        self.assertEqual(recent["verdict"], "KEEP")
        self.assertEqual(main["verdict"], "EVICT")
        self.assertEqual(main["reason"], "trap_superseded_by_newer")
        self.assertEqual(pr["verdict"], "KEEP")
        self.assertEqual(pr["trap_kept"], "not_default_branch")

    def test_mark_superseded_prefix_families_par_scope(self):
        main_vieille = _record("quarto-site-1-" + "a" * 40, ref="refs/heads/main", quand=TOT)
        main_recente = _record("quarto-site-1-" + "b" * 40, ref="refs/heads/main", quand=TARD)
        pr = _record("quarto-site-1-" + "c" * 40, ref="refs/pull/7/merge", quand=DATE)
        ocm._mark_superseded_prefix_families([main_vieille, main_recente, pr], 1)
        self.assertEqual(main_recente["verdict"], "KEEP")
        self.assertEqual(main_vieille["verdict"], "EVICT")
        self.assertEqual(main_vieille["reason"], "prefix_superseded_by_newer")
        self.assertEqual(pr["verdict"], "KEEP")
        self.assertEqual(pr["prefix_family"], "quarto-site-1")


class TestDeduplicationEtOrphelins(unittest.TestCase):
    """La deduplication des cles content-addressees et l'orphelinage."""

    def _groupe(self):
        cle = "setup-python-Linux-x64-24.04-Ubuntu-python-3.12.14-pip-" + "a" * 64
        return [
            _record(cle, ref="refs/pull/10/merge", quand=TARD, dedupe_key=cle),
            _record(cle, ref="refs/pull/10/merge", quand=DATE, dedupe_key=cle),
            _record(cle, ref="refs/heads/feature", quand=TOT, dedupe_key=cle),
            _record(cle, ref="refs/heads/main", quand=TOT, dedupe_key=cle),
        ]

    def test_mark_duplicate_keys_pr_fermee_perd_ses_copies(self):
        records = self._groupe()
        ocm._mark_duplicate_keys(records, "main", open_prs=set())
        self.assertEqual(records[2]["verdict"], "KEEP")
        self.assertEqual(records[3]["verdict"], "KEEP")
        self.assertEqual(records[3]["dedupe_kept"], "default_branch")
        self.assertEqual(records[0]["verdict"], "EVICT")
        self.assertEqual(records[1]["verdict"], "EVICT")

    def test_mark_duplicate_keys_pr_ouverte_conservee(self):
        records = self._groupe()
        ocm._mark_duplicate_keys(records, "main", open_prs={10})
        self.assertEqual(records[2]["verdict"], "KEEP")
        self.assertEqual(records[0]["dedupe_kept"], "pr_open")
        self.assertEqual(records[1]["dedupe_kept"], "pr_open")
        self.assertEqual(records[3]["dedupe_kept"], "default_branch")

    def test_mark_duplicate_keys_liste_inconnue_fail_closed(self):
        records = self._groupe()
        ocm._mark_duplicate_keys(records, "main", open_prs=None)
        self.assertEqual(records[0]["dedupe_kept"], "open_prs_unknown")
        self.assertEqual(records[1]["dedupe_kept"], "open_prs_unknown")
        self.assertEqual(records[2]["verdict"], "KEEP")
        self.assertEqual(records[3]["dedupe_kept"], "default_branch")

    def test_mark_orphan_branch_caches(self):
        mort = _record("k-mort", ref="refs/heads/vieille-pr")
        vif = _record("k-vif", ref="refs/heads/main")
        pr = _record("k-pr", ref="refs/pull/3/merge")
        ocm._mark_orphan_branch_caches([mort, vif, pr], "main", {"vieille-pr"})
        self.assertEqual(mort["verdict"], "EVICT")
        self.assertEqual(mort["reason"], "pr_branch_closed")
        self.assertEqual(vif["verdict"], "KEEP")
        self.assertEqual(pr["verdict"], "KEEP")

    def test_mark_orphan_branch_caches_sans_liste(self):
        mort = _record("k-mort", ref="refs/heads/vieille-pr")
        ocm._mark_orphan_branch_caches([mort], "main", None)
        self.assertEqual(mort["verdict"], "KEEP")

    def test_pr_branches_from_payload_ignore_les_forks(self):
        prs = [
            {"head": {"ref": "branche-a", "repo": {"fork": False}}},
            {"head": {"ref": "fork-b", "repo": {"fork": True}}},
            {"head": {"ref": "branche-c"}},
            {"head": {}},
            {},
        ]
        self.assertEqual(ocm._pr_branches_from_payload(prs), {"branche-a", "branche-c"})
        self.assertEqual(ocm._pr_branches_from_payload(None), set())


class TestDemandeEtGenerations(unittest.TestCase):
    """L'orphelinage par demande et les generations d'une spec flottante."""

    def _cle(self, version="3.12.14", pm="pip"):
        return "setup-python-Linux-x64-24.04-Ubuntu-python-%s-%s-%s" % (
            version, pm, "b" * 64)

    def test_mark_unrequested_keys(self):
        demandee = _record(self._cle("3.12.14"))
        vieille = _record(self._cle("3.10.13"))
        ocm._mark_unrequested_keys(
            [demandee, vieille], [{"pm": "pip", "version": "3.12"}])
        self.assertEqual(demandee["verdict"], "KEEP")
        self.assertEqual(demandee["reason"], "requested_by_main")
        self.assertEqual(demandee["declared_by"], "3.12")
        self.assertEqual(demandee["setup_python_version"], "3.12.14")
        self.assertEqual(vieille["verdict"], "EVICT")
        self.assertEqual(vieille["reason"], "unrequested_by_main_workflows")

    def test_mark_unrequested_keys_demande_inconnue(self):
        r = _record(self._cle("3.12.14"))
        ocm._mark_unrequested_keys([r], None)
        self.assertEqual(r["verdict"], "KEEP")
        self.assertEqual(r["reason"], "unrequested_check_failed")

    def test_mark_floating_generations(self):
        maintenant = _dt.datetime(2026, 12, 14, 11, 0, tzinfo=_dt.timezone.utc)
        flottante = _record(
            self._cle("3.11.17"), last_accessed_at="2026-12-01T00:00:00Z",
            reason="requested_by_main", declared_by="3.11",
            setup_python_version="3.11.17")
        exacte = _record(
            self._cle("3.11.18"), last_accessed_at="2026-12-01T00:00:00Z",
            reason="requested_by_main", declared_by="3.11.18",
            setup_python_version="3.11.18")
        ailleurs = _record(
            self._cle("3.11.16"), ref="refs/pull/4/merge",
            last_accessed_at="2026-12-01T00:00:00Z",
            reason="requested_by_main", declared_by="3.11",
            setup_python_version="3.11.16")
        ocm.mark_floating_generations(
            [flottante, exacte, ailleurs], "main", 168, maintenant)
        self.assertEqual(flottante["verdict"], "EVICT")
        self.assertEqual(flottante["reason"], "floating_generation_idle_168h")
        self.assertEqual(exacte["verdict"], "KEEP")
        self.assertEqual(ailleurs["verdict"], "KEEP")

    def test_mark_floating_generations_desactive_a_zero(self):
        maintenant = _dt.datetime(2026, 12, 14, 11, 0, tzinfo=_dt.timezone.utc)
        r = _record(
            self._cle("3.11.17"), last_accessed_at="2026-12-01T00:00:00Z",
            reason="requested_by_main", declared_by="3.11",
            setup_python_version="3.11.17")
        ocm.mark_floating_generations([r], "main", 0, maintenant)
        self.assertEqual(r["verdict"], "KEEP")


class TestGardesExtraction(unittest.TestCase):
    """Les gardes mecaniques : purete du module, noms exposes, non-redefinition."""

    def test_le_module_est_pur_sur_l_arbre_syntaxique(self):
        source = open(MODULE, encoding="utf-8").read()
        arbre = ast.parse(source)
        modules_interdits = {
            "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
            "shutil", "pathlib", "logging", "http", "json", "tempfile",
        }
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    racine = alias.name.split(".")[0]
                    self.assertNotIn(racine, modules_interdits, alias.name)
            elif isinstance(noeud, ast.ImportFrom):
                racine = (noeud.module or "").split(".")[0]
                self.assertNotIn(racine, modules_interdits, str(noeud.module))
        appels_interdits = {
            "print", "open", "input", "exit", "sleep", "read_text",
            "write_text", "system", "popen",
        }
        attributs_interdits = {
            "now", "utcnow", "today", "time", "monotonic", "perf_counter",
        }
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                self.assertNotIn(nom, appels_interdits, nom)
                if isinstance(noeud.func, ast.Attribute):
                    self.assertNotIn(noeud.func.attr, attributs_interdits, nom)

    def test_l_organe_expose_les_noms_deplaces(self):
        for nom in DEPLACEES:
            self.assertTrue(hasattr(ocm, nom), nom)
            self.assertTrue(hasattr(eoc, nom), nom)
            self.assertIs(getattr(eoc, nom), getattr(ocm, nom), nom)
        for nom in ("PR_REF_RE", "QUARTO_SITE_RE", "SETUP_PYTHON_RE"):
            self.assertIs(getattr(eoc, nom), getattr(ocm, nom), nom)

    def test_l_organe_ne_redefinit_aucune_fonction_deplacee(self):
        source = open(ORGANE, encoding="utf-8").read()
        arbre = ast.parse(source)
        definies = {
            noeud.name for noeud in ast.walk(arbre)
            if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
        }
        for nom in DEPLACEES:
            self.assertNotIn(nom, definies, "l'organe redefinit " + nom)
        # La fonction impure restee dans l'organe garde son nom et delegue.
        self.assertIn("_mark_floating_generations", definies)
        self.assertNotIn("_mark_floating_generations", DEPLACEES)

    def test_les_fonctions_deplacees_gardent_leur_signature(self):
        attendus = {
            "_mark_superseded": ["records", "keep_latest"],
            "_mark_superseded_traps": ["records", "main_branch", "keep"],
            "_mark_duplicate_keys": ["records", "main_branch", "open_prs"],
            "_mark_superseded_prefix_families": ["records", "keep"],
            "_mark_orphan_branch_caches": ["records", "main_branch", "dead_branches"],
            "_mark_unrequested_keys": ["records", "demand"],
            "_swept_too_recently": [
                "last_success_at", "now", "min_interval_minutes"],
        }
        for nom, params in attendus.items():
            fonction = getattr(ocm, nom)
            self.assertEqual(list(inspect.signature(fonction).parameters), params, nom)
        self.assertEqual(
            list(inspect.signature(ocm.mark_floating_generations).parameters),
            ["records", "main_branch", "idle_hours", "now"],
        )


if __name__ == "__main__":  # pragma: no cover
    unittest.main()
