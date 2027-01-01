"""Tests du module pur de rédaction des chemins machine (#26364, tranche T7).

Le module `machine_paths_redact.py` porte la DÉCISION de la rédaction : il
reçoit du texte ou des structures déjà lues et rend des structures. Il ne
parle à PERSONNE — ni disque, ni réseau, ni horloge, ni journal, aucun
print, aucun code de sortie. L'organe `strip_machine_paths.py` garde l'état
(`ACTIVE_CATEGORIES`), la lecture des carnets et l'écriture, et re-expose
les noms extraits : le comportement observable est inchangé.
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
TOOLS_DIR = REPO_ROOT / "scripts" / "notebook_tools"
sys.path.insert(0, str(TOOLS_DIR))

import machine_paths_redact as mpr  # noqa: E402
from environnement import strip_machine_paths as smp  # noqa: E402

MODULE_PATH = TOOLS_DIR / "machine_paths_redact.py"
ORGANE_PATH = TOOLS_DIR / "environnement" / "strip_machine_paths.py"

# --- Les lignes réalistes : une par famille de fuite observée ---------------
PIP_LINE = (
    r"C:\Users\jsboi\AppData\Roaming\Python\Python313\site-packages\triton"
    r"\windows_utils.py:433: UserWarning: Failed to find CUDA."
)
IPYKERNEL_LINE = (
    r"C:\Users\jsboi\AppData\Local\Temp\ipykernel_30104\1234.py:10:"
    r" DeprecationWarning: x"
)
CONDA_LINE = (
    r"C:\Users\jsboi\.conda\envs\mcp\lib\site-packages\torch\nn\utils"
    r"\x.py:3: UserWarning: y"
)
HF_LINE = r"C:\Users\jsboi\.cache\huggingface\hub\models: UserWarning: z"
PYTHON_LINE = (
    r"C:\Users\jsboi\AppData\Local\Programs\Python\Python313\python.exe"
)
MINICONDA_LINE = (
    r"C:\Users\jsboi\miniconda3\envs\mcp\lib\python3.10\site-packages"
    r"\torch\x.py:2: UserWarning: w"
)
WINDOWSAPPS_LINE = (
    r"C:\Users\jsboi\AppData\Local\Microsoft\WindowsApps"
    r"\PythonSoftwareFoundation.Python.3.13_qbz\python.exe"
)
OTHER_LINE = r"C:\Users\jsboi\AppData\Local\Temp\test_audio.mp3"
NUGET_DISPLAY_LINE = (
    "Loading extensions from `C:\\Users\\jsboi\\.nuget\\packages\\"
    "skiasharp\\2.88.9\\interactive-extensions\\dotnet\\"
    "SkiaSharp.DotNet.Interactive.dll`"
)
NUGET_STREAM_LINE = (
    'Failed to load kernel extension "KernelExtension" from assembly '
    "C:\\Users\\jsboi\\.nuget\\packages\\xplot.plotly.interactive\\"
    "4.1.0\\lib\\net7.0\\XPlot.Plotly.Interactive.dll"
)
TILDE_DISPLAY_LINE = (
    "Loading extensions from `~\\.nuget\\packages\\skiasharp\\2.88.9\\"
    "interactive-extensions\\dotnet\\SkiaSharp.DotNet.Interactive.dll`"
)
UNIX_HOME_LINE = (
    "Loading extensions from `/home/worker/.nuget/packages/skia/2.88.9/"
    "interactive-extensions/dotnet/Skia.dll`"
)
DOUBLE_BS_LINE = (
    r"C:\\Users\\jsboi\\AppData\\Roaming\\Python\\Python313"
    r"\\site-packages\\triton\\windows_utils.py:433: UserWarning: Failed"
)
CUSTOM_BANNER = (
    "Loading extensions from `/root/custom-cache/mypkg/2.88.6/"
    "interactive-extensions/dotnet/MyExt.dll`" + chr(10)
)
PROSE_NOTE = "Wrote output to C:\\Users\\jsboi\\Documents\\report.txt"


# --- La reconnaissance des fuites -------------------------------------------

def test_les_neuf_categories_sont_reconnues():
    """Chaque jeton de la table a sa ligne réaliste qui est une fuite."""
    for ligne in (PIP_LINE, IPYKERNEL_LINE, CONDA_LINE, HF_LINE, PYTHON_LINE,
                  MINICONDA_LINE, WINDOWSAPPS_LINE, OTHER_LINE,
                  NUGET_DISPLAY_LINE, NUGET_STREAM_LINE):
        assert mpr.has_leak(ligne) is True, ligne


def test_un_nom_sans_contexte_de_cache_n_est_pas_une_fuite():
    """Le marqueur Utilisateur seul ne suffit pas : il faut un jeton."""
    assert mpr.has_leak(PROSE_NOTE) is False


def test_la_variante_tilde_reste_intacte():
    """Le placeholder ~ ne porte aucun nom : ce n'est pas une fuite."""
    assert mpr.has_leak(TILDE_DISPLAY_LINE) is False


def test_un_chemin_relatif_n_est_pas_une_fuite():
    assert mpr.has_leak("Loading extensions from `./local-build/MyExt.dll`") is False


def test_un_chemin_unix_home_est_une_fuite():
    assert mpr.has_leak(UNIX_HOME_LINE) is True


def test_une_chaine_vide_ou_non_texte_n_est_pas_une_fuite():
    assert mpr.has_leak("") is False
    assert mpr.has_leak(None) is False
    assert mpr.has_leak(["C:\\Users\\jsboi\\.nuget\\x"]) is False


def test_la_banniere_complete_est_reconnue_et_les_quasi_bannieres_non():
    """Ancrée aux deux bouts : ni préfixe, ni suffixe, ni autre extension."""
    assert mpr.is_nuget_extension_banner(CUSTOM_BANNER) is True
    assert mpr.has_leak(CUSTOM_BANNER) is True
    for quasi in (
        "scientific result" + chr(10) + CUSTOM_BANNER,
        CUSTOM_BANNER + "scientific result",
        CUSTOM_BANNER.replace("/interactive-extensions/", "/lib/"),
        CUSTOM_BANNER.replace("/2.88.6/", "/latest/"),
        CUSTOM_BANNER.replace(".dll`", ".pdb`"),
        "Loading extensions from `~/custom/mypkg/2.88.6/"
        "interactive-extensions/dotnet/MyExt.dll`",
    ):
        assert mpr.is_nuget_extension_banner(quasi) is False, quasi
        assert mpr.has_leak(quasi) is False, quasi


def test_le_filtre_de_categories_restreint_la_detection():
    """active_categories est passé en argument : le module ne lit aucun état."""
    assert mpr.has_leak(IPYKERNEL_LINE, {"pip"}) is False
    assert mpr.has_leak(PIP_LINE, {"pip"}) is True
    assert mpr.has_leak(CUSTOM_BANNER, {"pip"}) is False
    assert mpr.has_leak(CUSTOM_BANNER, {"nuget"}) is True
    assert mpr.has_leak(PIP_LINE, {"unknown-runtime-xyz"}) is False
    assert mpr.has_leak(NUGET_DISPLAY_LINE, {"nuget", "pip"}) is True


def test_active_tokens_rend_les_jetons_demandes():
    assert mpr.active_tokens(None) == list(mpr.MACHINE_PATH_TOKENS)
    assert mpr.active_tokens({"pip"}) == [("pip", "AppData\\Roaming\\Python")]
    assert mpr.active_tokens({"nuget", "pip"}) == list(mpr.MACHINE_PATH_TOKENS[:2])
    assert mpr.active_tokens({"pas-une-categorie"}) == []
    assert mpr.active_tokens(None) is not mpr.MACHINE_PATH_TOKENS


def test_le_classement_des_libelles_suit_l_ordre_de_priorite():
    """ipykernel (plus spécifique) passe devant other (Temp générique)."""
    assert mpr.first_matching_label(PIP_LINE) == "pip"
    assert mpr.first_matching_label(IPYKERNEL_LINE) == "ipykernel"
    assert mpr.first_matching_label(CONDA_LINE) == "conda"
    assert mpr.first_matching_label(HF_LINE) == "hf"
    assert mpr.first_matching_label(PYTHON_LINE) == "python"
    assert mpr.first_matching_label(MINICONDA_LINE) == "miniconda"
    assert mpr.first_matching_label(WINDOWSAPPS_LINE) == "windowsapps"
    assert mpr.first_matching_label(OTHER_LINE) == "other"
    assert mpr.first_matching_label(CUSTOM_BANNER) == "nuget"
    assert mpr.first_matching_label("texte anodin") == ""
    assert mpr.first_matching_label(None) == ""


def test_la_banniere_est_classee_nuget_seulement_si_la_categorie_est_active():
    assert mpr.first_matching_label(CUSTOM_BANNER, {"nuget"}) == "nuget"
    assert mpr.first_matching_label(CUSTOM_BANNER, {"pip"}) == ""


def test_le_classement_des_jetons_lit_toute_la_table():
    """Le filtre ne restreint que la bannière ; le balayage des jetons reste
    global (comportement d'origine, préservé à l'identique)."""
    assert mpr.first_matching_label(IPYKERNEL_LINE, {"pip"}) == "ipykernel"


# --- La normalisation --------------------------------------------------------

def test_normalize_bs_reduit_les_backslash_doubles():
    assert mpr.normalize_bs(DOUBLE_BS_LINE) ==         DOUBLE_BS_LINE.replace("\\\\", "\\")
    assert mpr.normalize_bs(PIP_LINE) == PIP_LINE
    assert mpr.normalize_bs(None) is None
    assert mpr.normalize_bs("") == ""


def test_normalize_runtime_pids_stabilise_le_pid_ipykernel():
    assert mpr.normalize_runtime_pids("ipykernel_30104") == "ipykernel_<pid>"
    assert mpr.normalize_runtime_pids(IPYKERNEL_LINE).find("ipykernel_<pid>") != -1
    assert "30104" not in mpr.normalize_runtime_pids(IPYKERNEL_LINE)
    assert mpr.normalize_runtime_pids("version 3.10.2 pid=99") ==         "version 3.10.2 pid=99"
    assert mpr.normalize_runtime_pids(None) is None


# --- La rédaction d'une ligne ------------------------------------------------

def test_redact_line_remplace_le_prefixe_et_garde_la_queue_pedagogique():
    attendu = (
        r"<USER_PATH>\AppData\Roaming\Python\Python313\site-packages\triton"
        r"\windows_utils.py:433: UserWarning: Failed to find CUDA."
    )
    assert mpr.redact_line(PIP_LINE) == attendu


def test_redact_line_par_categorie():
    cas = [
        (IPYKERNEL_LINE,
         "<USER_PATH>\\AppData\\Local\\Temp\\ipykernel_<pid>\\1234.py:10:"
         " DeprecationWarning: x"),
        (CONDA_LINE,
         "<USER_PATH>\\.conda\\envs\\mcp\\lib\\site-packages\\torch\\nn"
         "\\utils\\x.py:3: UserWarning: y"),
        (HF_LINE,
         "<USER_PATH>\\.cache\\huggingface\\hub\\models: UserWarning: z"),
        (PYTHON_LINE,
         "<USER_PATH>\\AppData\\Local\\Programs\\Python\\Python313"
         "\\python.exe"),
        (MINICONDA_LINE,
         "<USER_PATH>\\miniconda3\\envs\\mcp\\lib\\python3.10"
         "\\site-packages\\torch\\x.py:2: UserWarning: w"),
        (WINDOWSAPPS_LINE,
         "<USER_PATH>\\AppData\\Local\\Microsoft\\WindowsApps"
         "\\PythonSoftwareFoundation.Python.3.13_qbz\\python.exe"),
        (OTHER_LINE,
         "<USER_PATH>\\AppData\\Local\\Temp\\test_audio.mp3"),
    ]
    for entree, attendu in cas:
        assert mpr.redact_line(entree) == attendu, entree
        assert "jsboi" not in mpr.redact_line(entree), entree


def test_redact_line_chemin_unix_home():
    sortie = mpr.redact_line(UNIX_HOME_LINE)
    assert "worker" not in sortie
    assert sortie.startswith("Loading extensions from `<USER_PATH>")
    assert sortie.endswith("Skia.dll`")


def test_redact_line_scrube_les_occurrences_multiples():
    ligne = (
        "Python at C:\\Users\\jsboi\\AppData\\Roaming\\Python\\Python313"
        "\\x.py and cache C:\\Users\\jsboi\\.cache\\huggingface\\hub"
    )
    sortie = mpr.redact_line(ligne)
    assert "jsboi" not in sortie
    assert sortie.count("<USER_PATH>") == 2


def test_redact_line_sur_backslash_doubles():
    assert "jsboi" not in mpr.redact_line(DOUBLE_BS_LINE)
    assert mpr.redact_line(DOUBLE_BS_LINE).startswith("<USER_PATH>\\AppData")


def test_redact_line_est_idempotente():
    une = mpr.redact_line(PIP_LINE)
    assert mpr.redact_line(une) == une


def test_redact_line_sans_marqueur_ou_non_texte_ne_change_rien():
    assert mpr.redact_line("texte anodin") == "texte anodin"
    assert mpr.redact_line("") == ""
    assert mpr.redact_line(None) is None


# --- Les valeurs de champ et les sorties -------------------------------------

def test_field_value_lit_les_trois_cles_et_rien_d_autre():
    sortie = {"data": {"text/plain": ["a"], "text/html": ["b"]}, "text": "c"}
    assert mpr.field_value(sortie, "text/plain") == ["a"]
    assert mpr.field_value(sortie, "text/html") == ["b"]
    assert mpr.field_value(sortie, "text") == "c"
    assert mpr.field_value(sortie, "inconnue") is None
    assert mpr.field_value({"data": "pas-un-dict"}, "text/plain") is None
    assert mpr.field_value({}, "text/plain") is None


def test_output_has_leak_liste_et_chaine():
    assert mpr.output_has_leak([NUGET_DISPLAY_LINE]) is True
    assert mpr.output_has_leak(NUGET_STREAM_LINE) is True
    assert mpr.output_has_leak(["ligne ordinaire"]) is False
    assert mpr.output_has_leak(None) is False
    assert mpr.output_has_leak([IPYKERNEL_LINE], {"pip"}) is False


# --- Les bornes structurelles d'une liste JSON -------------------------------

def _carnet_brut():
    return json.dumps({"cells": [
        {"cell_type": "code", "metadata": {"text/plain": ["leurre"]},
         "outputs": [
             {"output_type": "stream", "name": "stderr", "text": [PIP_LINE]},
             {"output_type": "display_data",
              "data": {"text/plain": ["a ] b", PIP_LINE]}}]},
        {"cell_type": "code",
         "outputs": [{"output_type": "display_data",
                      "data": {"text/plain": [PIP_LINE]}}]},
    ]})


def test_find_data_list_bounds_equilibre_les_crochets_hors_chaine():
    """Le balayage est lexical : il voit aussi la liste leurre en métadonnées,
    et c'est hit_value_spans qui restreint ensuite aux champs des hits."""
    brut = _carnet_brut()
    blocs = mpr.find_data_list_bounds(brut, "text/plain")
    assert len(blocs) == 3
    corps = [brut[debut:fin] for debut, fin in blocs]
    assert any("a ] b" in bloc for bloc in corps)
    assert any("leurre" in bloc for bloc in corps)
    for debut, fin in blocs:
        assert debut < fin
    assert mpr.find_data_list_bounds(brut, "text/html") == []


def test_hit_value_spans_ne_voit_que_les_champs_des_hits():
    brut = _carnet_brut()
    hits = [(0, 0, "text"), (0, 1, "text/plain")]
    spans = mpr.hit_value_spans(brut, hits)
    assert len(spans) == 2
    valeurs = [json.loads(brut[debut:fin]) for debut, fin in spans]
    assert len(valeurs) == 2
    assert [PIP_LINE] in valeurs
    assert ["a ] b", PIP_LINE] in valeurs
    # Le leurre en métadonnées n'est jamais une cible d'écriture.
    for debut, fin in spans:
        assert "leurre" not in brut[debut:fin]


# --- La stratégie de rédaction -----------------------------------------------

def test_redact_drop_strategy_drop_pour_nuget_et_redact_pour_le_reste():
    assert mpr.redact_drop_strategy(CUSTOM_BANNER, "nuget") == (None, "drop")
    assert mpr.redact_drop_strategy(NUGET_STREAM_LINE, "nuget") == (None, "drop")
    sortie, strategie = mpr.redact_drop_strategy(PIP_LINE, "pip")
    assert strategie == "redact"
    assert sortie == mpr.redact_line(PIP_LINE)


# --- La PURETÉ du module (vérifiée sur son ARBRE SYNTAXTIQUE) ---------------
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib", "glob",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "Popen", "sleep", "read_text",
    "write_text", "read_bytes", "write_bytes", "resolve", "exists",
    "is_file", "is_dir", "mkdir", "unlink", "rmdir", "rename", "replace",
    "iterdir", "rglob", "glob", "stat", "now", "today", "utcnow",
    "monotonic", "perf_counter", "time", "getLogger", "urlopen", "request",
    "evaluate", "send", "apply", "sub", "write",
}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Global):
            fautes.append(f"etat global (ligne {noeud.lineno})")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    permis = (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
              ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            constante = (isinstance(noeud.value, ast.Constant)
                         and isinstance(noeud.value.value, str))
            if not constante:
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(noeud, permis):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni réseau, ni horloge, ni disque, ni journal -- sur l'ARBRE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_que_json_et_re():
    """La liste blanche des imports : deux bibliothèques pures, pas plus."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    importes = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            importes |= {a.name.split(".")[0] for a in noeud.names}
        elif isinstance(noeud, ast.ImportFrom):
            importes.add((noeud.module or "").split(".")[0])
    assert importes == {"json", "re"}, importes


def test_le_module_n_importe_jamais_l_organe():
    """L'organe dépend du module, jamais l'inverse (pas de cycle)."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "strip_machine_paths" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "strip_machine_paths" not in (noeud.module or "")


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une."""
    fautes = _violations(
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    for attendu in ("import subprocess", "appel open()", "acces subprocess.run",
                    "effet au niveau module (ligne 7)"):
        assert attendu in fautes


def test_le_module_est_deterministe_et_sans_etat():
    """Mêmes entrées, mêmes sorties : le module ne tire rien du sien."""
    assert mpr.redact_line(PIP_LINE) == mpr.redact_line(PIP_LINE)
    assert mpr.has_leak(IPYKERNEL_LINE) == mpr.has_leak(IPYKERNEL_LINE)
    premier = mpr.active_tokens(None)
    premier.append(("x", "y"))
    assert mpr.active_tokens(None) == list(mpr.MACHINE_PATH_TOKENS)


# --- Le CONTRAT avec l'organe ------------------------------------------------
NOMS_DEPLACES = {
    "_normalize_bs": "normalize_bs",
    "_normalize_runtime_pids": "normalize_runtime_pids",
    "_is_nuget_extension_banner": "is_nuget_extension_banner",
    "_active_tokens": "active_tokens",
    "_has_leak": "has_leak",
    "_redact_line": "redact_line",
    "_field_value": "field_value",
    "_output_has_leak": "output_has_leak",
    "_first_matching_label": "first_matching_label",
    "_find_data_list_bounds": "find_data_list_bounds",
    "_hit_value_spans": "hit_value_spans",
    "_redact_drop_strategy": "redact_drop_strategy",
}

# Les quatre fonctions qui dépendent du filtre de catégories : l'organe en
# garde une fine délégation qui lui passe ACTIVE_CATEGORIES.
FONCTIONS_ETAT = {"_active_tokens", "_has_leak", "_output_has_leak",
                  "_first_matching_label"}


def _redefinitions(source: str) -> list[str]:
    """Les noms déplacés que l'organe redéfinit autrement que par délégation."""
    arbre = ast.parse(source)
    fautes: list[str] = []
    for noeud in arbre.body:
        if isinstance(noeud, ast.Assign):
            for cible in noeud.targets:
                if isinstance(cible, ast.Name) and cible.id in NOMS_DEPLACES:
                    fautes.append(cible.id)
            continue
        if not isinstance(noeud, ast.FunctionDef):
            continue
        if noeud.name not in NOMS_DEPLACES:
            continue
        corps = list(noeud.body)
        if (corps and isinstance(corps[0], ast.Expr)
                and isinstance(corps[0].value, ast.Constant)
                and isinstance(corps[0].value.value, str)):
            corps = corps[1:]
        delegue = False
        if len(corps) == 1 and isinstance(corps[0], ast.Return):
            valeur = corps[0].value
            if isinstance(valeur, ast.Call) and isinstance(valeur.func, ast.Attribute):
                cible = valeur.func
                if (isinstance(cible.value, ast.Name)
                        and cible.value.id == "_redact"
                        and cible.attr == NOMS_DEPLACES[noeud.name]):
                    delegue = True
        if not (delegue and noeud.name in FONCTIONS_ETAT):
            fautes.append(noeud.name)
    return fautes


def test_l_organe_expose_les_noms_extraits():
    """Les douze noms visés restent accessibles depuis l'organe."""
    for nom in NOMS_DEPLACES:
        assert hasattr(smp, nom), nom


def test_l_organe_partage_les_objets_du_module_hors_etat():
    """Huit noms sont les MÊMES objets que dans le module : pas de doublon."""
    for nom, nom_module in NOMS_DEPLACES.items():
        if nom in FONCTIONS_ETAT:
            continue
        assert getattr(smp, nom) is getattr(mpr, nom_module), nom


def test_l_organe_ne_redefinit_plus_les_fonctions_deplacees():
    """ANTI-DRIFT : l'organe ne porte plus de copie des fonctions déplacées."""
    fautes = _redefinitions(ORGANE_PATH.read_text(encoding="utf-8"))
    assert not fautes, (
        "l'organe redéfinit encore des fonctions déplacées : %s"
        % ", ".join(sorted(fautes)))


def test_le_detecteur_de_redefinition_mord():
    """TÉMOIN NÉGATIF : une copie inline est vue, une délégation ne l'est pas."""
    copie = "def _redact_line(text):\n    return text\n"
    assert _redefinitions(copie) == ["_redact_line"]
    état = ("def _has_leak(text):\n"
            "    return _redact.has_leak(text, ACTIVE_CATEGORIES)\n")
    assert _redefinitions(état) == []
    delegation_interdite = ("def _normalize_bs(text):\n"
                            "    return _redact.normalize_bs(text)\n")
    assert _redefinitions(delegation_interdite) == ["_normalize_bs"]
    alias = "_redact_line = lambda text: text\n"
    assert _redefinitions(alias) == ["_redact_line"]


def test_l_organe_delegue_le_filtre_de_categories():
    """L'adaptateur de l'organe lit ACTIVE_CATEGORIES au moment de l'appel."""
    sauve = smp.ACTIVE_CATEGORIES
    try:
        smp.ACTIVE_CATEGORIES = {"pip"}
        assert smp._has_leak(PIP_LINE) is True
        assert smp._has_leak(IPYKERNEL_LINE) is False
        assert smp._first_matching_label(CUSTOM_BANNER) == ""
        assert smp._output_has_leak([IPYKERNEL_LINE]) is False
        assert [label for label, _ in smp._active_tokens()] == ["pip"]
    finally:
        smp.ACTIVE_CATEGORIES = sauve
    assert smp._has_leak(IPYKERNEL_LINE) is True
