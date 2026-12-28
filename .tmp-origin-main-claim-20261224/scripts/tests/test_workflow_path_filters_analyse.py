"""Tests du module pur d'analyse des filtres de chemins (#26364, tranche T7).

`scripts/notebook_tools/workflow_path_filters_analyse.py` est la COUCHE
D'ANALYSE de l'organe `scripts/notebook_tools/audit_workflow_path_filters.py` :
elle recoit du texte ou des structures deja lues et rend des structures. Le
module ne parle a PERSONNE -- ni disque, ni reseau, ni horloge, ni journal, ni
code de sortie ; un test le verifie sur son ARBRE SYNTAXIQUE, avec son temoin
negatif.

Les series suivantes pinnent le contrat du module : lecture du bloc `on:`,
extraction de `paths:` / `paths-ignore:`, filtre de branche cible, balayage
des etapes checkout, verdict d'hygiene de checkout, classification, detection
des regressions, verdict du controle positif ; puis le CONTRAT avec l'organe --
les noms extraits restent accessibles et l'organe ne les redefinit pas.
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

TOOLS_DIR = Path(__file__).resolve().parent.parent / "notebook_tools"
REPO_ROOT = Path(__file__).resolve().parents[2]
MODULE_PATH = TOOLS_DIR / "workflow_path_filters_analyse.py"
ORGANE_PATH = TOOLS_DIR / "audit_workflow_path_filters.py"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import audit_workflow_path_filters as awp  # noqa: E402
import workflow_path_filters_analyse as wfa  # noqa: E402


# ---------------------------------------------------------------------------
# 0. Les noms extraits (mesures du brief)
# ---------------------------------------------------------------------------
FONCTIONS_DEPLACEES = (
    "check_regression",
    "_scan_checkout_steps",
    "_checkout_hygiene_fields",
    "_pr_target_filter_excludes_main",
    "_parse_on_key",
    "_parse_paths",
    "_classify_unfiltered",
    "_checkout_hygiene_positive_control_verdict",
)

TABLES_DEPLACEES = (
    "REQUIRED_UNFILTERED_WORKFLOWS",
    "EXEMPT_DOCUMENTED",
    "CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS",
)

#: Les fonctions qui RESTENT dans l'organe : elles lisent des fichiers, ecrivent
#: des rapports ou rendent des codes de sortie -- jamais dans le module pur.
FONCTIONS_RESTANTES = (
    "audit_workflows",
    "_synthetic_checkout_workflows_dir",
    "_checkout_hygiene_positive_control",
    "write_markdown",
    "main",
)


# ---------------------------------------------------------------------------
# 1. La PURETE du module, sur son ARBRE SYNTAXIQUE
# ---------------------------------------------------------------------------
IMPORTS_AUTORISES = {"__future__", "typing"}

RACINES_INTERDITES = {
    "os", "sys", "time", "datetime", "subprocess", "socket", "urllib",
    "requests", "shutil", "pathlib", "logging", "random", "importlib",
    "http", "tempfile", "pickle", "sqlite3", "glob", "io", "builtins",
}

APPELS_INTERDITS = {
    "open", "print", "exit", "quit", "eval", "exec", "compile", "input",
    "__import__", "system", "popen", "urlopen", "sleep", "now", "utcnow",
    "today", "remove", "rmdir", "getLogger", "breakpoint",
}

METHODES_INTERDITES = {
    "read_text", "read_bytes", "write_text", "write_bytes", "mkdir",
    "unlink", "touch", "rmdir",
}


def _source_module() -> str:
    """Le SOURCE du module, lu sur le disque."""
    return MODULE_PATH.read_text(encoding="utf-8")


def _violations(source: str) -> list[str]:
    """Les fautes de PURETE d'un source de module (liste vide si pur).

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la docstring
    du module parle de fichier, de reseau et d'horloge pour dire ce que le
    module ne fait PAS, et une recherche par motif confondrait la
    documentation avec un effet reel.
    """
    arbre = ast.parse(source)
    fautes: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in IMPORTS_AUTORISES:
                    fautes.append("import " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("from " + str(noeud.module))
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            racine = nom.split(".")[0]
            if racine in RACINES_INTERDITES:
                fautes.append("appel " + nom)
            elif nom in APPELS_INTERDITS:
                fautes.append("appel " + nom)
            elif (racine not in IMPORTS_AUTORISES
                  and nom.split(".")[-1] in METHODES_INTERDITES):
                fautes.append("methode " + nom)
    # Aucun effet de bord AU NIVEAU MODULE : le corps ne porte que des
    # definitions, des imports, des affectations et sa docstring.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append("effet au niveau module (ligne %d)" % noeud.lineno)
        elif not isinstance(noeud, (ast.Import, ast.ImportFrom, ast.Assign,
                                    ast.AnnAssign, ast.FunctionDef,
                                    ast.AsyncFunctionDef, ast.ClassDef)):
            fautes.append("noeud inattendu au niveau module (ligne %d)"
                          % noeud.lineno)
    return fautes


def test_le_module_ne_viole_pas_la_purete():
    """Le module d'analyse ne fait AUCUN effet : ni lecture, ni ecriture,
    ni reseau, ni horloge, ni journal, ni code de sortie."""
    fautes = _violations(_source_module())
    assert fautes == [], "le module n'est pas pur : " + ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """La fleche est a sens unique : l'organe importe le module, jamais
    l'inverse -- ce serait une boucle."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] != "audit_workflow_path_filters", (
                    "le module importe l'organe : " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine != "audit_workflow_path_filters", (
                "le module importe l'organe : " + str(noeud.module))


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorite : aucun appel a sys.exit ni
    a lever SystemExit dans le source."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {"sys.exit", "exit", "quit"}, (
                "le module rend un code de sortie : " + nom)
        if isinstance(noeud, ast.Raise):
            assert not (isinstance(noeud.exc, ast.Name)
                        and noeud.exc.id == "SystemExit"), (
                "le module leve SystemExit")


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur doit voir une faute quand il y en a une.

    Sans ce temoin, le test de purete ne distingue pas "aucune faute" d'un
    detecteur aveugle.
    """
    source = (
        "import subprocess\n"
        "import pathlib\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    print('bonjour')\n"
        "    subprocess.run([])\n"
        "    return pathlib.Path('y').read_text()\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert "import subprocess" in fautes, fautes
    assert "import pathlib" in fautes, fautes
    assert "appel open" in fautes, fautes
    assert "appel print" in fautes, fautes
    assert "appel subprocess.run" in fautes, fautes
    assert any("read_text" in faute for faute in fautes), fautes
    assert any(f.startswith("effet au niveau module") for f in fautes), fautes


# ---------------------------------------------------------------------------
# 2. Le CONTRAT avec l'organe
# ---------------------------------------------------------------------------
def test_l_organe_expose_les_noms_extraits():
    """L'organe re-expose ses noms : comportement observable inchange."""
    for nom in FONCTIONS_DEPLACEES:
        assert hasattr(awp, nom), "l'organe n'expose plus " + nom
        assert getattr(awp, nom) is getattr(wfa, nom), (
            nom + " n'est plus la fonction du module pur")


def test_l_organe_expose_les_tables_du_module():
    """Les tables restent accessibles sur l'organe (tests existants et
    appelants historiques) et ne sont qu'UNE copie, celle du module."""
    for nom in TABLES_DEPLACEES:
        assert getattr(awp, nom) is getattr(wfa, nom), (
            nom + " n'est plus la table du module pur")


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Si l'organe redefinit une fonction deplacee, les deux copies peuvent
    diverger en silence : le test doit echouer."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {
        noeud.name for noeud in arbre.body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    redefinies = sorted(definies & set(FONCTIONS_DEPLACEES))
    assert redefinies == [], (
        "l'organe redefinit des fonctions deplacees dans le module pur : "
        + ", ".join(redefinies))


def test_le_module_ne_redefinit_pas_les_fonctions_restantes():
    """Contre-temoin du contrat : les fonctions qui restent dans l'organe
    (lecture/ecriture, CLI) ne vivent PAS dans le module."""
    for nom in FONCTIONS_RESTANTES:
        assert not hasattr(wfa, nom), "le module pur porte " + nom


# ---------------------------------------------------------------------------
# 3. _parse_on_key : le quirk PyYAML 'on' = True
# ---------------------------------------------------------------------------
class TestParseOnKey:
    def test_cle_booleenne_true(self):
        bloc = {"pull_request": {"paths": ["**.py"]}}
        assert wfa._parse_on_key({True: bloc}) == bloc

    def test_cle_chaine_on(self):
        bloc = {"pull_request": {"branches": ["main"]}}
        assert wfa._parse_on_key({"on": bloc}) == bloc

    def test_valeur_non_dict_rend_none(self):
        assert wfa._parse_on_key({True: ["pull_request"]}) is None
        assert wfa._parse_on_key({"on": "push"}) is None

    def test_cle_absente_rend_none(self):
        assert wfa._parse_on_key({"name": "x"}) is None
        assert wfa._parse_on_key({}) is None


# ---------------------------------------------------------------------------
# 4. _parse_paths : paths et paths-ignore
# ---------------------------------------------------------------------------
class TestParsePaths:
    def test_paths_liste(self):
        assert wfa._parse_paths({"paths": ["**.py", "scripts/**"]}) == [
            "**.py", "scripts/**"]

    def test_paths_chaine_seule(self):
        assert wfa._parse_paths({"paths": "scripts/**"}) == ["scripts/**"]

    def test_paths_ignore_prefixe_point_exclamation(self):
        assert wfa._parse_paths({"paths-ignore": ["**.md"]}) == ["!**.md"]

    def test_paths_ignore_chaine_seule(self):
        assert wfa._parse_paths({"paths-ignore": "**.lock"}) == ["!**.lock"]

    def test_paths_puis_paths_ignore_dans_l_ordre(self):
        assert wfa._parse_paths(
            {"paths": ["a/**"], "paths-ignore": ["b/**", "c/**"]}
        ) == ["a/**", "!b/**", "!c/**"]

    def test_absence_de_filtre_rend_liste_vide(self):
        assert wfa._parse_paths({}) == []
        assert wfa._parse_paths(None) == []
        assert wfa._parse_paths(["paths"]) == []
        assert wfa._parse_paths("paths") == []


# ---------------------------------------------------------------------------
# 5. _pr_target_filter_excludes_main : le filtre par la base
# ---------------------------------------------------------------------------
class TestPrTargetFilter:
    def test_branches_ignore_qui_contient_main(self):
        assert wfa._pr_target_filter_excludes_main(
            {"branches-ignore": ["main"]}) is True

    def test_branches_ignore_sans_main(self):
        assert wfa._pr_target_filter_excludes_main(
            {"branches-ignore": ["develop"]}) is False

    def test_branches_sans_main(self):
        assert wfa._pr_target_filter_excludes_main(
            {"branches": ["feature/**"]}) is True

    def test_branches_avec_main(self):
        assert wfa._pr_target_filter_excludes_main(
            {"branches": ["main", "feature/**"]}) is False

    def test_branches_vide_ne_filtre_rien(self):
        assert wfa._pr_target_filter_excludes_main({"branches": []}) is False

    def test_config_non_dict(self):
        assert wfa._pr_target_filter_excludes_main(None) is False
        assert wfa._pr_target_filter_excludes_main([]) is False
        assert wfa._pr_target_filter_excludes_main("main") is False

    def test_paths_seul(self):
        assert wfa._pr_target_filter_excludes_main(
            {"paths": ["scripts/**"]}) is False


# ---------------------------------------------------------------------------
# 6. _scan_checkout_steps : les etapes actions/checkout
# ---------------------------------------------------------------------------
class TestScanCheckoutSteps:
    def test_aucun_job(self):
        assert wfa._scan_checkout_steps({}) == (False, False, False)

    def test_job_sans_checkout(self):
        jobs = {"test": {"steps": [{"uses": "actions/setup-python@v5"}]}}
        assert wfa._scan_checkout_steps(jobs) == (False, False, False)

    def test_checkout_fetch_depth_zero(self):
        jobs = {"build": {"steps": [
            {"uses": "actions/checkout@v4", "with": {"fetch-depth": 0}}]}}
        assert wfa._scan_checkout_steps(jobs) == (True, True, False)

    def test_checkout_fetch_depth_zero_chaine(self):
        jobs = {"build": {"steps": [
            {"uses": "actions/checkout@v4", "with": {"fetch-depth": "0"}}]}}
        assert wfa._scan_checkout_steps(jobs) == (True, True, False)

    def test_checkout_blob_none(self):
        jobs = {"build": {"steps": [
            {"uses": "actions/checkout@v4",
             "with": {"fetch-depth": 0, "filter": "blob:none"}}]}}
        assert wfa._scan_checkout_steps(jobs) == (True, True, True)

    def test_checkout_depth_un_hors_scope(self):
        jobs = {"build": {"steps": [
            {"uses": "actions/checkout@v4", "with": {"fetch-depth": 1}}]}}
        assert wfa._scan_checkout_steps(jobs) == (True, False, False)

    def test_checkout_sans_bloc_with(self):
        jobs = {"build": {"steps": [{"uses": "actions/checkout@v4"}]}}
        assert wfa._scan_checkout_steps(jobs) == (True, False, False)

    def test_jobs_et_etapes_non_dict_ignores(self):
        jobs = {"a": "pas-un-job", "b": {"steps": ["pas-une-etape"]}}
        assert wfa._scan_checkout_steps(jobs) == (False, False, False)

    def test_plusieurs_jobs_cumulent(self):
        jobs = {
            "a": {"steps": [{"uses": "actions/checkout@v4",
                             "with": {"fetch-depth": 0}}]},
            "b": {"steps": [{"uses": "actions/checkout@v4",
                             "with": {"fetch-depth": 0,
                                      "filter": "blob:none"}}]},
        }
        assert wfa._scan_checkout_steps(jobs) == (True, True, True)

    def test_uses_checkout_sans_version(self):
        jobs = {"build": {"steps": [
            {"uses": "actions/checkout", "with": {"fetch-depth": 0}}]}}
        assert wfa._scan_checkout_steps(jobs) == (True, True, False)


# ---------------------------------------------------------------------------
# 7. _checkout_hygiene_fields : le verdict d'hygiene de checkout
# ---------------------------------------------------------------------------
class TestCheckoutHygieneFields:
    def test_sans_trigger_pr(self):
        assert wfa._checkout_hygiene_fields("push.yml", False, True, False) == {
            "checkout_hygiene_nonconforming": False,
            "checkout_hygiene_reason": "no_pr_trigger",
        }

    def test_pr_sans_fetch_depth_zero(self):
        assert wfa._checkout_hygiene_fields("depth1.yml", True, False, False) == {
            "checkout_hygiene_nonconforming": False,
            "checkout_hygiene_reason": "no_fetch_depth_zero",
        }

    def test_conforme_blob_none(self):
        assert wfa._checkout_hygiene_fields("good.yml", True, True, True) == {
            "checkout_hygiene_nonconforming": False,
            "checkout_hygiene_reason": "conforming_blob_none",
        }

    def test_non_conforme_clone_complet(self):
        assert wfa._checkout_hygiene_fields("bad.yml", True, True, False) == {
            "checkout_hygiene_nonconforming": True,
            "checkout_hygiene_reason": "nonconforming_full_clone",
        }

    def test_exclusion_parametree(self):
        verdict = wfa._checkout_hygiene_fields(
            "bad.yml", True, True, False, {"bad.yml"})
        assert verdict == {
            "checkout_hygiene_nonconforming": False,
            "checkout_hygiene_reason": "excluded_full_history",
        }

    def test_exclusion_par_defaut_est_vide(self):
        assert wfa.CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS == set()


# ---------------------------------------------------------------------------
# 8. _classify_unfiltered : required, exemption documentee, eligible
# ---------------------------------------------------------------------------
class TestClassifyUnfiltered:
    def test_gate_requis(self):
        assert wfa._classify_unfiltered("pr-gate.yml") == "required"
        assert wfa._classify_unfiltered("secret-scan.yml") == "required"

    def test_exemption_documentee(self):
        assert wfa._classify_unfiltered(
            "mirror-state-pr-advisory.yml") == "exempt_documented"

    def test_workflow_quelconque_est_eligible(self):
        assert wfa._classify_unfiltered("nouveau.yml") == "optional"

    def test_tables_parametrees(self):
        assert wfa._classify_unfiltered(
            "x.yml", {"x.yml"}, {}) == "required"
        assert wfa._classify_unfiltered(
            "x.yml", set(), {"x.yml": "#1"}) == "exempt_documented"
        assert wfa._classify_unfiltered(
            "x.yml", {"y.yml"}, {"z.yml": "#1"}) == "optional"

    def test_tables_du_module(self):
        assert "secret-scan.yml" in wfa.REQUIRED_UNFILTERED_WORKFLOWS
        assert wfa.EXEMPT_DOCUMENTED["mirror-state-pr-advisory.yml"] == "#26459/#26465"


# ---------------------------------------------------------------------------
# 9. check_regression : les regressions entre deux audits
# ---------------------------------------------------------------------------
def _wf(name, *, pr=True, has_filter=False, classification="optional"):
    """Une entree de workflow telle que audit_workflows la produit."""
    return {
        "name": name,
        "has_pr_trigger": pr,
        "has_filter": has_filter,
        "classification": classification,
    }


def _audit(*workflows):
    return {"workflows": list(workflows)}


class TestCheckRegression:
    def test_workflow_eligible_apparu(self):
        current = _audit(_wf("nouveau.yml"))
        previous = _audit(_wf("ancien.yml", has_filter=True, classification="filtered"))
        assert wfa.check_regression(current, previous) == [{
            "name": "nouveau.yml",
            "reason": "newly_added_unfiltered_eligible",
            "explanation": (
                "nouveau.yml apparu depuis l'audit precedent sans paths, "
                "sans filtre-par-la-base, ni required, ni exemption "
                "documentee"
            ),
        }]

    def test_filtre_retire(self):
        current = _audit(_wf("filtre.yml"))
        previous = _audit(_wf("filtre.yml", has_filter=True,
                              classification="optional"))
        regressions = wfa.check_regression(current, previous)
        assert len(regressions) == 1
        assert regressions[0]["reason"] == "filter_removed"
        assert "filtre.yml" in regressions[0]["name"]

    def test_audit_identique_sans_regression(self):
        audit = _audit(_wf("a.yml", has_filter=True, classification="filtered"),
                       _wf("b.yml"))
        assert wfa.check_regression(audit, audit) == []

    def test_workflow_non_pr_ignore(self):
        current = _audit(_wf("cron.yml", pr=False, classification="no_pr_trigger"))
        previous = _audit()
        assert wfa.check_regression(current, previous) == []

    def test_classes_non_eligibles_ignorees(self):
        current = _audit(
            _wf("req.yml", classification="required"),
            _wf("exempt.yml", classification="exempt_documented"),
            _wf("cible.yml", classification="target_filtered"),
        )
        assert wfa.check_regression(current, _audit()) == []

    def test_filtre_deja_present_dans_l_audit_precedent(self):
        current = _audit(_wf("a.yml", has_filter=True, classification="filtered"))
        previous = _audit(_wf("a.yml", has_filter=True, classification="filtered"))
        assert wfa.check_regression(current, previous) == []

    def test_plusieurs_regressions_dans_l_ordre(self):
        current = _audit(_wf("un.yml"), _wf("deux.yml"))
        regressions = wfa.check_regression(current, _audit())
        assert [r["name"] for r in regressions] == ["un.yml", "deux.yml"]
        assert all(r["reason"] == "newly_added_unfiltered_eligible"
                   for r in regressions)

    def test_schema_pre_consolidation_leve_value_error(self):
        with pytest.raises(ValueError, match="schema"):
            wfa.check_regression(_audit(), {"rows": [], "workflows_total": 160})

    def test_schema_json_corrompu_leve_value_error(self):
        with pytest.raises(ValueError, match="workflows"):
            wfa.check_regression(_audit(), {"workflows": {}})


# ---------------------------------------------------------------------------
# 10. _checkout_hygiene_positive_control_verdict : le controle positif
# ---------------------------------------------------------------------------
class TestControlePositifVerdict:
    def test_detecte_exactement_l_attendu(self):
        workflows = [
            {"name": "bad-clone.yml", "checkout_hygiene_nonconforming": True},
            {"name": "good-clone.yml", "checkout_hygiene_nonconforming": False},
            {"name": "bad-target.yml", "checkout_hygiene_nonconforming": True},
        ]
        verdict = wfa._checkout_hygiene_positive_control_verdict(
            workflows, {"bad-clone.yml", "bad-target.yml"})
        assert verdict == {
            "ran": True,
            "expected": ["bad-clone.yml", "bad-target.yml"],
            "detected": ["bad-clone.yml", "bad-target.yml"],
            "ok": True,
        }

    def test_detecte_insuffisant_rend_ok_faux(self):
        verdict = wfa._checkout_hygiene_positive_control_verdict(
            [{"name": "bad-clone.yml", "checkout_hygiene_nonconforming": True}],
            {"bad-clone.yml", "bad-target.yml"})
        assert verdict["ok"] is False
        assert verdict["detected"] == ["bad-clone.yml"]

    def test_detecte_en_trop_rend_ok_faux(self):
        workflows = [
            {"name": "bad-clone.yml", "checkout_hygiene_nonconforming": True},
            {"name": "bad-target.yml", "checkout_hygiene_nonconforming": True},
            {"name": "good-clone.yml", "checkout_hygiene_nonconforming": True},
        ]
        verdict = wfa._checkout_hygiene_positive_control_verdict(
            workflows, {"bad-clone.yml", "bad-target.yml"})
        assert verdict["ok"] is False
        assert "good-clone.yml" in verdict["detected"]

    def test_aucun_workflow(self):
        verdict = wfa._checkout_hygiene_positive_control_verdict([], set())
        assert verdict == {"ran": True, "expected": [], "detected": [], "ok": True}


# ---------------------------------------------------------------------------
# 11. La frontiere organe / module : l'organe delegue et transmet ses tables
# ---------------------------------------------------------------------------
def test_l_organe_transmet_ses_tables_courantes(monkeypatch, tmp_path):
    """Une substitution sur l'organe (monkeypatch.setattr) gouverne encore le
    verdict : l'organe passe SA liaison a la fonction pure du module."""
    wf_dir = tmp_path / "workflows"
    wf_dir.mkdir()
    (wf_dir / "nouveau.yml").write_text(
        "name: Nouveau\non:\n  pull_request:\n    branches: [main]\n"
        "jobs:\n  j:\n    steps:\n      - run: echo ok\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(
        awp, "REQUIRED_UNFILTERED_WORKFLOWS",
        awp.REQUIRED_UNFILTERED_WORKFLOWS | {"nouveau.yml"})
    audit = awp.audit_workflows(wf_dir)
    assert audit["workflows"][0]["classification"] == "required"


def test_l_organe_transmet_sa_liste_d_exclusion(monkeypatch, tmp_path):
    """La liste d'exclusion substituee sur l'organe gouverne encore le verdict
    d'hygiene de checkout."""
    wf_dir = tmp_path / "workflows"
    wf_dir.mkdir()
    (wf_dir / "bad.yml").write_text(
        "name: Bad\non:\n  pull_request:\n    branches: [main]\n"
        "jobs:\n  j:\n    steps:\n      - uses: actions/checkout@v4\n"
        "        with:\n          fetch-depth: 0\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(
        awp, "CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS",
        awp.CHECKOUT_HYGIENE_FULL_HISTORY_WORKFLOWS | {"bad.yml"})
    audit = awp.audit_workflows(wf_dir)
    entree = audit["workflows"][0]
    assert entree["checkout_hygiene_nonconforming"] is False
    assert entree["checkout_hygiene_reason"] == "excluded_full_history"
