"""Tests du module pur d'analyse des métadonnées de coût (#26364, tranche T7).

Le module `scripts/audit/cost_metadata_analyse.py` est la COUCHE D'ANALYSE de
l'organe `scripts/audit/check_cost_metadata.py` : il reçoit du texte ou des
structures déjà lues et rend des structures. Il ne parle à PERSONNE — ni
disque, ni réseau, ni horloge, ni journal, ni code de sortie ; un test le
vérifie sur son ARBRE SYNTAXIQUE, avec son témoin négatif.

Les séries suivantes épinglent le contrat du module : filtre des lignes
commentées, parseur de frontmatter, quatre détecteurs, les neuf litmus de
`analyse_notebook` (dont la garde `free_alternative` par prédicat),
l'agrégation de flotte et le rapport humain, puis le CONTRAT avec l'organe —
les noms extraits restent accessibles et l'organe ne les redéfinit pas.
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

AUDIT_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = Path(__file__).resolve().parents[3]
MODULE_PATH = AUDIT_DIR / "cost_metadata_analyse.py"
ORGANE_PATH = AUDIT_DIR / "check_cost_metadata.py"

if str(AUDIT_DIR) not in sys.path:
    sys.path.insert(0, str(AUDIT_DIR))

import cost_metadata_analyse as cma  # noqa: E402


def _organe():
    """Importe l'organe : sa lecture des fichiers dépend de nbformat."""
    import check_cost_metadata
    return check_cost_metadata


# ---------------------------------------------------------------------------
# 0. Les noms extraits (mesures du brief)
# ---------------------------------------------------------------------------
FONCTIONS_DEPLACEES = (
    "strip_commented_lines",
    "parse_cost_frontmatter",
    "detect_gpu_usage",
    "detect_api_usage",
    "detect_token_usage",
    "detect_quantbook_usage",
    "format_fleet_report",
)

#: Points d'entrée purs confiés au module par les deux adaptateurs de l'organe
#: (`check_notebook` et `aggregate_fleet`), qui restent, eux, dans l'organe.
FONCTIONS_PURES_NOUVELLES = (
    "analyse_notebook",
    "aggregate_observations",
)

TABLES_DEPLACEES = (
    "GPU_PATTERNS",
    "API_PATTERNS",
    "TOKEN_PATTERNS",
    "_TRIPLE_QUOTED_RE",
)

#: Fonctions qui restent dans l'organe : elles lisent le disque ou décident
#: d'un code de sortie, donc elles ne vivent pas dans le module pur.
FONCTIONS_RESTANTES = (
    "check_notebook",
    "aggregate_fleet",
    "_iter_fleet",
    "main",
    "_emit",
    "_run_fleet",
)


# ---------------------------------------------------------------------------
# 1. La PURETÉ du module, sur son ARBRE SYNTAXIQUE
# ---------------------------------------------------------------------------
IMPORTS_AUTORISES = {"__future__", "re", "collections", "yaml"}

RACINES_INTERDITES = {
    "os", "sys", "time", "datetime", "subprocess", "socket", "urllib",
    "requests", "shutil", "pathlib", "logging", "random", "importlib",
    "http", "tempfile", "pickle", "sqlite3", "glob", "io",
}

APPELS_INTERDITS = {
    "open", "print", "exit", "quit", "eval", "exec", "compile", "input",
    "__import__", "system", "popen", "urlopen", "sleep", "now", "utcnow",
    "today", "remove", "rmdir", "getLogger", "breakpoint",
}

METHODES_INTERDITES = {
    "read_text", "read_bytes", "write_text", "write_bytes", "mkdir",
    "unlink", "touch", "rmdir", "exists", "is_file", "is_dir", "glob",
    "rglob", "iterdir", "resolve",
}


def _source_module() -> str:
    """Le SOURCE du module, lu sur le disque par le test (pas par lui)."""
    return MODULE_PATH.read_text(encoding="utf-8")


def _violations(source: str) -> list[str]:
    """Les fautes de PURETÉ d'un source de module (liste vide si pur).

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la docstring
    du module parle de fichier, de réseau et d'horloge pour dire ce qu'il ne
    fait PAS, et une recherche par motif confondrait la documentation avec un
    effet réel.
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
    """Ni lecture, ni écriture, ni réseau, ni horloge, ni journal, ni sortie."""
    fautes = _violations(_source_module())
    assert fautes == [], "le module n'est pas pur : " + ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """La flèche est à sens unique : l'organe importe le module, jamais l'inverse."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] != "check_cost_metadata", (
                    "le module importe l'organe : " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine != "check_cost_metadata", (
                "le module importe l'organe : " + str(noeud.module))


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorité : ni sys.exit ni SystemExit."""
    arbre = ast.parse(_source_module())
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {"sys.exit", "exit", "quit"}, (
                "le module rend un code de sortie : " + nom)
        if isinstance(noeud, ast.Raise):
            assert not (isinstance(noeud.exc, ast.Name)
                        and noeud.exc.id == "SystemExit"), (
                "le module lève SystemExit")


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.

    Sans ce témoin, le test de pureté ne distingue pas « une seule occurrence »
    d'un « détecteur aveugle ».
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
        "def c(p):\n"
        "    return p.exists()\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert "import subprocess" in fautes, fautes
    assert "import pathlib" in fautes, fautes
    assert "appel open" in fautes, fautes
    assert "appel print" in fautes, fautes
    assert "appel subprocess.run" in fautes, fautes
    assert any("read_text" in faute for faute in fautes), fautes
    assert any("exists" in faute for faute in fautes), fautes
    assert any(f.startswith("effet au niveau module") for f in fautes), fautes


# ---------------------------------------------------------------------------
# 2. Le CONTRAT avec l'organe
# ---------------------------------------------------------------------------
def test_l_organe_expose_les_noms_extraits():
    """L'organe ré-expose ses noms : comportement observable inchangé."""
    organe = _organe()
    for nom in FONCTIONS_DEPLACEES + FONCTIONS_PURES_NOUVELLES:
        assert hasattr(organe, nom), "l'organe n'expose plus " + nom
        assert getattr(organe, nom) is getattr(cma, nom), (
            nom + " n'est plus la fonction du module pur")


def test_l_organe_expose_les_tables_du_module():
    """Les tables restent accessibles sur l'organe, et ne sont qu'UNE copie."""
    organe = _organe()
    for nom in TABLES_DEPLACEES:
        assert getattr(organe, nom) is getattr(cma, nom), (
            nom + " n'est plus la table du module pur")


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Si l'organe redéfinit une fonction déplacée, deux copies peuvent
    diverger en silence : le test doit échouer."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {
        noeud.name for noeud in arbre.body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef))
    }
    redefinies = sorted(
        definies & set(FONCTIONS_DEPLACEES + FONCTIONS_PURES_NOUVELLES))
    assert redefinies == [], (
        "l'organe redéfinit des fonctions du module pur : " + ", ".join(redefinies))


def test_le_module_ne_redefinit_pas_les_fonctions_restantes():
    """Contre-témoin du contrat : la mesure (lecture/CLI) reste dans l'organe."""
    for nom in FONCTIONS_RESTANTES:
        assert not hasattr(cma, nom), "le module pur porte " + nom


# ---------------------------------------------------------------------------
# 3. strip_commented_lines
# ---------------------------------------------------------------------------
def test_strip_commented_lines_retire_les_commentaires():
    source = "# openai.ChatCompletion\nx = 1\n   # claude-3\n"
    assert cma.strip_commented_lines(source) == "x = 1"


def test_strip_commented_lines_retire_les_triple_quoted():
    source = 'doc = """Gemini 2.0 / Claude 3.5"""\nx = 1\n'
    filtre = cma.strip_commented_lines(source)
    assert "Gemini" not in filtre
    assert "x = 1" in filtre


def test_strip_commented_lines_garde_les_litteraux_simples():
    """Les litteraux simple/double-quoted restent : un appel API y passe souvent."""
    source = 'client = OpenAI(model="gpt-4o")\n'
    assert cma.strip_commented_lines(source) == 'client = OpenAI(model="gpt-4o")'


# ---------------------------------------------------------------------------
# 4. parse_cost_frontmatter
# ---------------------------------------------------------------------------
def test_parse_cost_frontmatter_lit_un_bloc_yaml():
    cellule = "---\ncost:\n  api_provider: openai\n  api_usd_est: 0.5\n---\n\n# Titre\n"
    assert cma.parse_cost_frontmatter(cellule) == {
        "cost": {"api_provider": "openai", "api_usd_est": 0.5}}


def test_parse_cost_frontmatter_sans_bloc_rend_vide():
    assert cma.parse_cost_frontmatter("# Titre\n\ntexte") == {}


def test_parse_cost_frontmatter_yaml_invalide_rend_vide():
    assert cma.parse_cost_frontmatter("---\ncost: [1, 2\n---\n") == {}


# ---------------------------------------------------------------------------
# 5. detect_gpu_usage / detect_api_usage / detect_token_usage / QuantBook
# ---------------------------------------------------------------------------
def test_detect_gpu_usage_signaux_reels():
    for code in ("model.cuda()", 'model.to("cuda")',
                 "torch.cuda.synchronize()", "torch.cuda.empty_cache()",
                 "x = tensorflow.gpu.device",
                 'with tf.device("/gpu:0"):\n    pass'):
        assert cma.detect_gpu_usage(code) is True, code


def test_detect_gpu_usage_sondes_benignes():
    for code in ("torch.cuda.is_available()", "torch.cuda.get_device_name(0)",
                 "torch.cuda.device_count()", "torch.cuda.current_device()",
                 "x = torch.FloatTensor([1.0])"):
        assert cma.detect_gpu_usage(code) is False, code


def test_detect_api_usage_cloud_reel():
    assert cma.detect_api_usage("from openai import OpenAI") == ["openai"]
    assert cma.detect_api_usage("from anthropic import Anthropic") == ["anthropic"]
    assert cma.detect_api_usage("import mistralai") == ["mistral"]
    assert cma.detect_api_usage("import google.generativeai as genai") == ["google"]
    assert cma.detect_api_usage("replicate.run('x')") == ["replicate"]
    assert cma.detect_api_usage("huggingface_hub.InferenceClient()") == [
        "hf_inference_api"]


def test_detect_api_usage_mots_nus_ne_signalent_rien():
    code = 'LLM("Claude")\nprint("Gemini")\n'
    assert cma.detect_api_usage(code) == []


def test_detect_api_usage_ignore_les_commentaires():
    code = "# from openai import OpenAI\n# claude-3-5-sonnet\n"
    assert cma.detect_api_usage(code) == []


def test_detect_api_usage_ordre_des_providers():
    code = "from openai import OpenAI\nimport mistralai\nreplicate.run('x')"
    assert cma.detect_api_usage(code) == ["openai", "mistral", "replicate"]


def test_detect_token_usage_tokens_reconnus():
    assert cma.detect_token_usage("os.getenv('HF_TOKEN')") == ["hf"]
    assert cma.detect_token_usage("os.getenv('OPENAI_API_KEY')") == ["openai"]
    assert cma.detect_token_usage("os.getenv('ANTHROPIC_API_KEY')") == ["anthropic"]
    assert cma.detect_token_usage("os.getenv('QC_USER')") == ["qc"]
    assert cma.detect_token_usage("os.getenv('COMFYUI_URL')") == ["comfyui"]


def test_detect_token_usage_commentaire_ignore():
    assert cma.detect_token_usage("# os.getenv('HF_TOKEN')\n") == []


def test_detect_quantbook_usage():
    assert cma.detect_quantbook_usage("qb = QuantBook()") is True
    assert cma.detect_quantbook_usage("self.QuantBook()") is True
    assert cma.detect_quantbook_usage("qb = AddEquity('SPY')") is False


# ---------------------------------------------------------------------------
# 6. analyse_notebook — les neuf litmus sur un carnet déjà lu
# ---------------------------------------------------------------------------
def _cellule_code(source: str, execution_count=None, tags=None) -> dict:
    cellule = {
        "cell_type": "code",
        "source": source,
        "execution_count": execution_count,
        "metadata": {},
        "outputs": [],
    }
    if tags:
        cellule["metadata"]["tags"] = list(tags)
    return cellule


def _cellule_markdown(source: str) -> dict:
    return {"cell_type": "markdown", "source": source, "metadata": {}}


def _carnet(cellules, cost=None) -> dict:
    metadata = {}
    if cost is not None:
        metadata["cost"] = cost
    return {"metadata": metadata, "cells": list(cellules)}


def _absent(*parts) -> bool:
    return False


def _analyse(cellules, cost=None, existe=None, label="nb.ipynb") -> dict:
    return cma.analyse_notebook(_carnet(cellules, cost), label, existe or _absent)


def _patterns(resultat: dict) -> list[str]:
    return [f["pattern"] for f in resultat["findings"]]


def test_le_resultat_garde_l_ordre_des_cles():
    res = _analyse([_cellule_code("x = 1")], {"validator": "manual"})
    assert list(res) == [
        "notebook", "cost_meta_found", "cost_source", "cost_meta",
        "uses_gpu", "api_used", "tokens_required", "uses_quantbook",
        "findings",
    ]
    assert res["notebook"] == "nb.ipynb"


def test_cost_meta_canonique_depuis_metadata():
    res = _analyse([_cellule_code("x = 1")], {"api_provider": "openai"})
    assert res["cost_meta_found"] is True
    assert res["cost_source"] == "metadata"
    assert res["cost_meta"]["api_provider"] == "openai"


def test_cost_meta_legacy_depuis_cellule_markdown():
    legacy = "---\ncost:\n  api_provider: openai\n  api_usd_est: 0.5\n---\n\n# Titre\n"
    res = _analyse([_cellule_markdown(legacy), _cellule_code("x = 1")])
    assert res["cost_meta_found"] is True
    assert res["cost_source"] == "markdown_cell"
    assert res["cost_meta"]["api_provider"] == "openai"


def test_cost_meta_absent_rend_un_verdict_vide():
    res = _analyse([_cellule_code("x = 1")])
    assert res["cost_meta_found"] is False
    assert res["cost_source"] is None
    assert res["findings"] == []


def test_litmus1_gpu_utilise_non_declare():
    res = _analyse([_cellule_code("import torch\nmodel.cuda()")],
                   {"gpu_required": False})
    assert _patterns(res) == ["gpu_used_but_not_declared"]
    assert res["uses_gpu"] is True


def test_litmus1_gpu_declare_pas_de_finding():
    res = _analyse([_cellule_code("import torch\nmodel.cuda()")],
                   {"gpu_required": True, "validator": "sk_visual"})
    assert "gpu_used_but_not_declared" not in _patterns(res)


def test_litmus2_api_payante_a_cout_zero():
    res = _analyse([_cellule_code("from openai import OpenAI\nOpenAI()")],
                   {"api_usd_est": 0.0, "api_provider": "none"})
    finding = res["findings"][0]
    assert finding["pattern"] == "api_used_but_cost_zero"
    assert finding["severity"] == "CRITICAL"
    assert res["api_used"] == ["openai"]


def test_litmus2_fournisseur_local_supprime_le_faux_positif():
    for provider in ("local", "hf", "huggingface", "ollama"):
        res = _analyse([_cellule_code("from openai import OpenAI")],
                       {"api_usd_est": 0.0, "api_provider": provider})
        assert "api_used_but_cost_zero" not in _patterns(res), provider


def test_litmus2_mots_nus_ne_declenchent_pas():
    code = 'gemini_node = 1\nclass LLM: pass\nclaude = LLM("Claude")\n'
    res = _analyse([_cellule_code(code)],
                   {"api_usd_est": 0.0, "api_provider": "none"})
    assert res["api_used"] == []
    assert "api_used_but_cost_zero" not in _patterns(res)


def test_litmus3_token_sans_compte_externe():
    res = _analyse([_cellule_code("import os\nos.getenv('HF_TOKEN')")],
                   {"external_account": "none"})
    assert _patterns(res) == ["token_required_but_no_account"]
    assert res["tokens_required"] == ["hf"]


def test_litmus3_token_avec_compte_externe_ok():
    res = _analyse([_cellule_code("import os\nos.getenv('HF_TOKEN')")],
                   {"external_account": "hf"})
    assert "token_required_but_no_account" not in _patterns(res)


def test_litmus4_alternative_absente_signalee():
    res = _analyse([_cellule_code("x = 1")],
                   {"free_alternative": "GenAI/Texte/absent.ipynb"})
    assert _patterns(res) == ["free_alternative_missing"]


def test_litmus4_alternative_interroge_les_deux_bases():
    appels = []

    def existe(*parts):
        appels.append(parts)
        return False

    cma.analyse_notebook(
        _carnet([_cellule_code("x = 1")],
                {"free_alternative": "GenAI/Texte/Texte-10-Inference-LLM-Locale-Python.ipynb"}),
        "nb.ipynb", existe)
    assert appels == [
        ("GenAI/Texte/Texte-10-Inference-LLM-Locale-Python.ipynb",),
        ("MyIA.AI.Notebooks", "GenAI/Texte/Texte-10-Inference-LLM-Locale-Python.ipynb"),
    ]


def test_litmus4_alternative_resolue_par_la_seconde_base():
    def existe(*parts):
        return parts == ("MyIA.AI.Notebooks", "GenAI/Texte/Texte-10-Inference-LLM-Locale-Python.ipynb")

    res = _analyse([_cellule_code("x = 1")],
                   {"free_alternative": "GenAI/Texte/Texte-10-Inference-LLM-Locale-Python.ipynb"},
                   existe=existe)
    assert "free_alternative_missing" not in _patterns(res)


def test_litmus4_sentinels_supprimes():
    for sentinel in ("self", "none", "null", "n/a", "N/A"):
        res = _analyse([_cellule_code("x = 1")], {"free_alternative": sentinel})
        assert _patterns(res) == [], sentinel


def test_litmus4_service_payant_refuse():
    res = _analyse([_cellule_code("x = 1")], {"free_alternative": "openai"})
    assert _patterns(res) == ["free_alternative_is_paid_service"]


def test_litmus4_valeur_irresoluble():
    res = _analyse([_cellule_code("x = 1")], {"free_alternative": "bientot"})
    assert _patterns(res) == ["free_alternative_unresolvable"]


def test_litmus5_quantbook_sans_qc_cloud():
    res = _analyse([_cellule_code("qb = QuantBook()")],
                   {"validator": "manual", "qcc_tokens_est": 800})
    assert _patterns(res) == ["qc_notebook_no_validator"]
    assert res["uses_quantbook"] is True


def test_litmus5_quantbook_avec_qc_cloud_et_estimation():
    res = _analyse([_cellule_code("qb = QuantBook()")],
                   {"validator": "qc_cloud", "qcc_tokens_est": 800})
    assert res["findings"] == []


def test_litmus6_gpu_sans_validator_visuel():
    res = _analyse([_cellule_code("x = 1")],
                   {"gpu_required": True, "validator": "manual"})
    assert _patterns(res) == ["gpu_no_visual_validator"]


def test_litmus6_gpu_avec_sk_visual_ou_papermill():
    for validator in ("sk_visual", "papermill"):
        res = _analyse([_cellule_code("x = 1")],
                       {"gpu_required": True, "validator": validator})
        assert "gpu_no_visual_validator" not in _patterns(res), validator


def test_litmus7_quantbook_sans_estimation_qcc():
    res = _analyse([_cellule_code("qb = QuantBook()")],
                   {"validator": "qc_cloud"})
    assert _patterns(res) == ["qc_notebook_no_qcc_estimate"]


def test_litmus8_ventilation_absente_ok():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 0.0, "api_provider": "none"})
    assert res["findings"] == []


def test_litmus8_ventilation_juste_ok():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 0.42,
                    "api_cost_breakdown": {"openai": 0.30, "anthropic": 0.12}})
    assert res["findings"] == []


def test_litmus8_ventilation_fausse_signalee():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 0.50,
                    "api_cost_breakdown": {"openai": 0.30, "anthropic": 0.12}})
    assert _patterns(res) == ["api_cost_breakdown_sum_mismatch"]


def test_litmus8_tolerance_d_un_cent():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 0.30,
                    "api_cost_breakdown": {"openai": 0.10, "anthropic": 0.20}})
    assert res["findings"] == []


def test_litmus8_ventilation_mal_formee():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 0.42, "api_cost_breakdown": "openai+anthropic"})
    assert _patterns(res) == ["api_cost_breakdown_malformed"]


def test_litmus8_valeurs_non_numeriques():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 0.42,
                    "api_cost_breakdown": {"openai": 0.30, "anthropic": "douze"}})
    assert _patterns(res) == ["api_cost_breakdown_non_numeric"]


def test_litmus8_total_non_numerique():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_cost_breakdown": {"openai": 0.30}})
    assert _patterns(res) == ["api_usd_est_not_numeric"]


def test_litmus8_booleen_rejete_avant_sommation():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 1.0, "api_cost_breakdown": {"openai": True}})
    assert _patterns(res) == ["api_cost_breakdown_non_numeric"]


def test_litmus8_entier_accepte():
    res = _analyse([_cellule_code("x = 1")],
                   {"api_usd_est": 1.0, "api_cost_breakdown": {"openai": 1}})
    assert res["findings"] == []


def test_litmus9_papermill_avec_cellule_non_executee():
    res = _analyse([_cellule_code("x = 1", 1),
                    _cellule_code("y = 2", None)],
                   {"validator": "papermill",
                    "metadata_written": "2026-07-23T01:30Z"})
    assert _patterns(res) == ["validator_asserts_execution_but_cells_unexecuted"]
    detail = res["findings"][0]["detail"]
    assert "(index 1)" in detail
    assert "2026-07-23T01:30Z" in detail


def test_litmus9_toutes_cellules_executees_ok():
    res = _analyse([_cellule_code("x = 1", 1), _cellule_code("y = 2", 2)],
                   {"validator": "papermill"})
    assert res["findings"] == []


def test_litmus9_cellule_vide_et_tag_skip_exemptes():
    res = _analyse([_cellule_code("x = 1", 1),
                    _cellule_code("   \n", None),
                    _cellule_code("reference_only()", None,
                                  tags=["skip-execution"])],
                   {"validator": "papermill"})
    assert res["findings"] == []


def test_litmus9_validators_exempts_ne_claim_pas_une_execution():
    for validator in ("manual", "qc_cloud"):
        res = _analyse([_cellule_code("x = 1", None)],
                       {"validator": validator, "qcc_tokens_est": 400})
        assert "validator_asserts_execution_but_cells_unexecuted" not in _patterns(res), (
            validator)


def test_litmus9_dotnet_et_sk_visual_affirment_une_execution():
    for validator, cost in (("dotnet-interactive", {}),
                            ("sk_visual", {"gpu_required": True})):
        res = _analyse([_cellule_code("x = 1", None)],
                       dict(cost, validator=validator))
        assert "validator_asserts_execution_but_cells_unexecuted" in _patterns(res), (
            validator)


def test_litmus9_six_cellules_borne_le_detail():
    cellules = [_cellule_code("x = %d" % i, 1 if i == 0 else None)
                for i in range(7)]
    res = _analyse(cellules, {"validator": "papermill"})
    detail = res["findings"][0]["detail"]
    assert "(index 1, 2, 3, 4, 5, +1)" in detail


# ---------------------------------------------------------------------------
# 7. aggregate_observations et format_fleet_report
# ---------------------------------------------------------------------------
def _resultat(validator="manual", patterns=()) -> dict:
    return {
        "cost_meta": {"validator": validator} if validator else {},
        "findings": [{"pattern": p, "detail": "d", "severity": "MAJOR"}
                     for p in patterns],
    }


def test_aggregate_observations_compte_patterns_et_validators():
    agg = cma.aggregate_observations([
        ("a.ipynb", _resultat("papermill", ["gpu_used_but_not_declared"]), None),
        ("sub/b.ipynb", _resultat("manual", ["gpu_used_but_not_declared"]), None),
        ("clean.ipynb", _resultat("manual"), None),
    ])
    assert agg["scanned"] == 3
    assert agg["errors"] == []
    assert agg["patterns"] == {"gpu_used_but_not_declared": 2}
    assert agg["validators"] == {"manual": 2, "papermill": 1}
    assert [e["notebook"] for e in agg["notebooks"]] == ["a.ipynb", "sub/b.ipynb"]


def test_aggregate_observations_erreur_visible_non_fatale():
    agg = cma.aggregate_observations([
        ("broken.ipynb", None, ValueError("pas du json")),
        ("good.ipynb", _resultat("manual"), None),
    ])
    assert agg["scanned"] == 1
    assert agg["errors"] == [
        {"notebook": "broken.ipynb", "error": "ValueError: pas du json"}]


def test_aggregate_observations_flotte_vide():
    assert cma.aggregate_observations([]) == {
        "scanned": 0, "errors": [], "validators": {},
        "patterns": {}, "notebooks": []}


def test_format_fleet_report_porte_les_comptes_et_les_coupables():
    agg = cma.aggregate_observations([
        ("a.ipynb", _resultat("papermill", ["gpu_used_but_not_declared"]), None),
        ("clean.ipynb", _resultat("manual"), None),
    ])
    rapport = cma.format_fleet_report(agg)
    assert "Notebooks scannes        : 2" in rapport
    assert "Findings                 : 1" in rapport
    assert "gpu_used_but_not_declared" in rapport
    assert "papermill" in rapport
    assert "a.ipynb" in rapport
    assert "clean.ipynb" not in rapport


def test_format_fleet_report_flotte_vide_s_annonce():
    rapport = cma.format_fleet_report(cma.aggregate_observations([]))
    assert "Notebooks scannes        : 0" in rapport
    assert "(aucun)" in rapport
    assert "--- erreurs de lecture ---" not in rapport


def test_format_fleet_report_erreurs_visibles():
    agg = cma.aggregate_observations([
        ("broken.ipynb", None, RuntimeError("boom")),
    ])
    rapport = cma.format_fleet_report(agg)
    assert "--- erreurs de lecture ---" in rapport
    assert "broken.ipynb: RuntimeError: boom" in rapport
    assert "Erreurs de lecture       : 1" in rapport
