#!/usr/bin/env python3
"""La couche de CLASSIFICATION des noms de carnets, testee sur fixtures.

#26364 (T7) : la fonction `build_inventory` de
`scripts/notebook_tools/inventory_notebook_names.py` melangeait deux choses --
ce qui LIT le depot (la liste des carnets, le contenu de chaque carnet, lus
dans la revision mesuree) et ce qui se DECIDE (la classe d'un carnet, la
raison qui la fonde, son index, son zero-pad, la famille de son noyau).

La deuxieme moitie est desormais dans
`scripts/notebook_tools/inventory_names_classify.py` : un module PUR, dont
voici les witnesses.

Ce que ces tests prouvent :
  * les CLASSES et les RAISONS sont celles de la doctrine (#15488, #29039) :
    chaque raison nomme la cause de SA classe, et le code de la raison
    appartient a la classe rendue ;
  * la GRAMMAIRE est celle du canon partage (`naming_canon.py`) : l'index, le
    zero-pad, la lettre d'accretion et le suffixe de langue se lisent
    exactement comme avant la scission ;
  * les TABLES publiees (familles de noyaux, codes de raison) sont
    RE-EXPOSEES par l'organe sous leurs noms historiques : une seule
    definition, jamais deux ;
  * le module ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni
    git, ni journal (verifie sur son ARBRE SYNTAXTIQUE), et il n'importe
    JAMAIS l'organe (la fleche est a sens unique) ;
  * l'organe APPELLE le module : la decision ne se decide pas a deux
    endroits.

Run: python -m pytest scripts/tests/test_inventory_names_classify.py
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.notebook_tools import inventory_names_classify as inc  # noqa: E402
from scripts.notebook_tools import inventory_notebook_names as inv  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "inventory_names_classify.py"
ORGANE_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "inventory_notebook_names.py"


# --- 1. les decisions (fixtures enregistrees) -------------------------------
#
# Les cas sont ceux que l'inventaire mesure sur le depot : un nom, son index,
# le noyau lu, le suffixe, le zero-pad et le fait que le blob a ete lu.
# Chaque cas porte la classe attendue ET la raison attendue -- la raison
# nomme la cause, pas une paraphrase de la classe.

#: (chemin, stem, idx, kernel, suffixe, zero_pad, kernel_lu)
#: -> (classe, raison)
#:
#: Les fixtures gardent des stems SANS prefixe de serie : la grammaire lit
#: l'index en TETE de nom, et une serie a prefixe sans lettre d'accretion
#: rend `None` (base implicite, #20316). Renommer ces fixtures avec le canon
#: `Texte-NN-...` changerait ce qu'elles mesurent -- elles epinglent le
#: parseur, pas les noms du depot. Les noms `*_Fixture_SelfTest` sont
#: SYNTHETIQUES : jamais presents dans le depot, donc un deplacement de
#: carnets ne peut pas les perimer.
CAS = [
    # -- nom canonique, noyau connu -------------------------------------
    ("MyIA.AI.Notebooks/GenAI/Texte/01_Fixture_SelfTest.ipynb",
     "01_Fixture_SelfTest", "1", "python3", "", True, True,
     (inc.CLASSIF_CONFORME, "zero-pad: index a un chiffre zero-pade (01)")),
    ("MyIA.AI.Notebooks/GenAI/Texte/22_Fixture_SelfTest.ipynb",
     "22_Fixture_SelfTest", "22", "python3", "", None, True,
     (inc.CLASSIF_CONFORME,
      "nom-canonique: index 22, noyau connu (python)")),
    # -- index a un chiffre SANS zero-pad : la dette de renommage --------
    ("MyIA.AI.Notebooks/GenAI/Texte/1_Fixture_SelfTest.ipynb",
     "1_Fixture_SelfTest", "1", "python3", "", False, True,
     (inc.CLASSIF_RENAME,
      "sans-zero-pad: index a un chiffre sans zero-pad (1), cible canonique 01")),
    # -- base implicite : pas d'index, mais noyau connu ------------------
    ("MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/"
     "Argumentation-08b-Executor-Python.ipynb",
     "Argumentation-08b-Executor-Python", None, "coursia-py313-argu", "-python",
     None, True,
     (inc.CLASSIF_CONFORME, "base-implicite: pas d'index, noyau connu (python)")),
    # -- base implicite, noyau NON VERIFIE : la distinction compte -------
    ("MyIA.AI.Notebooks/GenAI/Texte/Foo.ipynb",
     "Foo", None, None, "", None, None,
     (inc.CLASSIF_AMBIGU,
      "noyau-non-verifie: nom sans index ; noyau ni lu ni connu")),
    # -- blob lu, carnet SANS kernelspec : la raison le dit --------------
    ("MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-38-SLens-SelfLocation-Python.ipynb",
     "ICT-38-SLens-SelfLocation-Python", None, None, "-python", None, True,
     (inc.CLASSIF_AMBIGU,
      "noyau-absent: nom sans index ; metadata.kernelspec absent ou "
      "illisible dans le carnet (blob lu)")),
    # -- blob NON lu : encore une cause distincte ------------------------
    ("MyIA.AI.Notebooks/GenAI/Texte/Foo.ipynb",
     "Foo", None, None, "", None, False,
     (inc.CLASSIF_AMBIGU,
      "noyau-non-lu: nom sans index ; blob non lu dans la revision mesuree")),
    # -- noyau lu et INCONNU : le signal de #15488, conserve --------------
    ("MyIA.AI.Notebooks/Search/Search-08-JumpPointSearch-Python.ipynb",
     "Search-08-JumpPointSearch-Python", None, "noyau-fantome-xyz", "-python",
     None, True,
     (inc.CLASSIF_AMBIGU,
      "noyau-inconnu: nom sans index et noyau `noyau-fantome-xyz` absent "
      "de la table des familles")),
    ("MyIA.AI.Notebooks/Search/22_Evaluating_Generated_Text.ipynb",
     "22_Evaluating_Generated_Text", "22", "kernel-inconnu-xyz", "", None, True,
     (inc.CLASSIF_AMBIGU,
      "noyau-inconnu: nom canonique, noyau `kernel-inconnu-xyz` absent de la "
      "table des familles")),
    # -- suffixe RECONNU ET noyau inconnu : la raison nomme la vraie
    #    cause (`-rust` est un suffixe de la nomenclature : ce n'est pas lui
    #    qui pose question)
    ("MyIA.AI.Notebooks/GenAI/Texte/3.1-Retropropagation-Rust.ipynb",
     "3.1-Retropropagation-Rust", "3.1", "noyau-fantome-xyz", "-rust", None, True,
     (inc.CLASSIF_AMBIGU,
      "noyau-inconnu: nom canonique, noyau `noyau-fantome-xyz` absent de la "
      "table des familles")),
    # -- suffixe HORS nomenclature ET noyau inconnu : la conjonction ---------
    ("MyIA.AI.Notebooks/GenAI/Texte/3.1-Retropropagation-Scala.ipynb",
     "3.1-Retropropagation-Scala", "3.1", "noyau-fantome-xyz", "-scala", None, True,
     (inc.CLASSIF_AMBIGU,
      "suffixe-inconnu: suffixe `-scala` non reconnu et noyau "
      "`noyau-fantome-xyz` inconnu")),
    # -- zero-pad INDECIS : ni lu, ni refute -----------------------------
    ("MyIA.AI.Notebooks/GenAI/Texte/1_OpenAI_Intro.ipynb",
     "1_OpenAI_Intro", "1", "python3", "", None, True,
     (inc.CLASSIF_AMBIGU,
      "zero-pad-indecis: index a un chiffre (1) dont le zero-pad ne se lit pas")),
    # -- exceptions de chemin : jamais absorbees dans « non conforme » ----
    ("MyIA.AI.Notebooks/QuantConnect/projects/01-Foo.ipynb",
     "01-Foo", "1", "python3", "", True, True,
     (inc.CLASSIF_EXCEPTION,
      "plateforme: chemin sous QuantConnect/projects")),
    ("docker-configurations/notebook-runner/witness/witness-rust.ipynb",
     "witness-rust", None, "rust", "", None, True,
     (inc.CLASSIF_EXCEPTION,
      "temoin: carnet temoin du notebook-runner "
      "(docker-configurations/notebook-runner/witness), hors corpus pedagogique")),
    ("foundry-lib/lib/foo.ipynb",
     "foo", None, "python3", "", None, True,
     (inc.CLASSIF_EXCEPTION, "vendored: chemin sous foundry-lib")),
    ("docs/archive/2026-07-11-foo.ipynb",
     "2026-07-11-foo", None, "python3", "", None, True,
     (inc.CLASSIF_EXCEPTION, "externe: chemin sous docs/archive")),
]


@pytest.mark.parametrize("cas", CAS, ids=[c[0] for c in CAS])
def test_la_decision_et_sa_raison_sont_celles_de_la_doctrine(cas):
    """Classe ET raison : la raison nomme la cause de SA classe."""
    chemin, stem, idx, kernel, suffixe, zero_pad, kernel_lu, attendu = cas
    classe, raison = inc.classify_ex(chemin, stem, idx, kernel, suffixe,
                                     zero_pad, kernel_lu)
    assert (classe, raison) == attendu
    # Le code de la raison (le mot avant `:`) est admis pour CETTE classe.
    code = raison.partition(":")[0]
    assert code in inc.REASON_CODES[classe], (
        "raison %r hors code admis pour la classe %s" % (raison, classe))
    assert raison.isascii(), "la raison est en ASCII : %r" % raison
    assert ": " in raison, "la raison nomme sa cause : %r" % raison


@pytest.mark.parametrize("cas", CAS, ids=[c[0] for c in CAS])
def test_classify_rend_la_meme_classe_que_classify_ex(cas):
    """`_classify` rend la classe seule ; elle ne derive pas de la raison.

    C'est la signature que lit `scripts/ci/creation_budget.py` : elle doit
    rester stable, sinon la garde voisine change de verdict.
    """
    chemin, stem, idx, kernel, suffixe, zero_pad, kernel_lu, _ = cas
    assert inc.classify(chemin, stem, idx, kernel, suffixe, zero_pad) == \
        inc.classify_ex(chemin, stem, idx, kernel, suffixe, zero_pad,
                        kernel_lu)[0]


def test_la_somme_des_quatre_classes_vaut_le_denominateur():
    """Aucune absorption silencieuse : les quatre classes se partagent
    tous les carnets."""
    chemins = [c[0] for c in CAS]
    specs = {c[0]: c[3] for c in CAS}
    lus = set(chemins)
    compte, entrees = inc.build_entries(chemins, specs, lus)
    assert sum(compte.values()) == len(entrees) == len(chemins)
    assert set(compte) == {inc.CLASSIF_CONFORME, inc.CLASSIF_RENAME,
                           inc.CLASSIF_EXCEPTION, inc.CLASSIF_AMBIGU}


def test_une_entree_porte_sa_classe_sa_raison_et_son_index():
    """L'entree d'inventaire porte tout ce que l'inventaire publie."""
    chemin = "MyIA.AI.Notebooks/GenAI/Texte/01_Fixture_SelfTest.ipynb"
    _, entrees = inc.build_entries([chemin], {chemin: "python3"}, {chemin})
    assert len(entrees) == 1
    entree = entrees[0]
    assert entree["path"] == chemin
    assert entree["filename"] == "01_Fixture_SelfTest.ipynb"
    assert entree["stem"] == "MyIA.AI.Notebooks/GenAI/Texte/01_Fixture_SelfTest"
    assert entree["index"] == "1"
    assert entree["kernelspec"] == "python3"
    assert entree["kernel_family"] == "python"
    assert entree["kernel_lu"] is True
    assert entree["zero_padded"] is True
    assert entree["lang_suffix"] == ""
    assert entree["classification"] == inc.CLASSIF_CONFORME
    assert entree["reason"].startswith("zero-pad:")
    assert entree["family"] == "GenAI"
    assert entree["subseries"] == "Texte"


def test_un_blob_non_lu_est_signe_dans_l_entree():
    """Le fait que le blob a ete lu est PUBLIE : il distingue deux causes
    d'`ambigu` qui se ressemblent."""
    chemin = "MyIA.AI.Notebooks/GenAI/Texte/Foo.ipynb"
    _, entrees = inc.build_entries([chemin], {chemin: None}, set())
    assert entrees[0]["kernel_lu"] is False
    assert entrees[0]["reason"].startswith("noyau-non-lu:")


# --- 2. les tables publiees -------------------------------------------------


def test_le_prefixe_le_plus_long_gagne():
    """#29039 — l'appariement se fait par prefixe le plus long.

    `leandojo-v2` est un noyau PYTHON (language_info lue dans son carnet
    porteur) malgre un nom qui commence par `lean` ; `javascript` l'emporte
    sur `java`.
    """
    assert inc.kernel_family("leandojo-v2") == "python"
    assert inc.kernel_family("lean4-wsl-conway") == "lean"
    assert inc.kernel_family("javascript") == "javascript"
    assert inc.kernel_family("java") == "java"
    assert inc.kernel_family("python3-lean") == "python"
    assert inc.kernel_family("dotnet-interactive") == "csharp"
    assert inc.kernel_family(".net-csharp") == "csharp"
    assert inc.kernel_family(".net-fsharp") == "fsharp"
    assert inc.kernel_family("rust") == "rust"
    # Noyaux d'environnement declares apres la mesure du 24/12 (#5081) :
    # `language_info.name` lu dans les carnets porteurs, nom publie dans
    # docs/reference/kernels-runtime.md.
    assert inc.kernel_family("acestep") == "python"
    assert inc.kernel_family("clipspy-31476") == "python"
    assert inc.kernel_family("coursia-maf") == "python"


def test_un_noyau_hors_table_est_inconnu():
    """La table ne s'elargit pas par sympathie : un nom qui n'est nulle
    part dans le depot reste inconnu, et `None` aussi."""
    assert inc.kernel_family("noyau-fantome-xyz") is None
    assert inc.kernel_known("noyau-fantome-xyz") is False
    assert inc.kernel_known(None) is False
    assert inc.kernel_known("") is False
    assert inc.kernel_known("coursia-py313") is True


def test_la_table_des_noyaux_locaux_cite_une_source_publiee():
    """Chaque noyau d'environnement declare porte la SOURCE qui le publie.

    Le controle est PUR : la source est un chemin publie, pas une lecture de
    disque -- le module de decision ne touche pas au depot.
    """
    assert inc.KERNEL_LOCAL, "table des noyaux locaux vide"
    for nom, famille, source in inc.KERNEL_LOCAL:
        assert nom and famille and source, (
            "noyau %s : nom, famille et source sont obligatoires" % nom)
        assert source.endswith(('.md', '.json')), (
            "source %s : un document publie, pas un chemin arbitraire" % source)
        assert inc.kernel_family(nom) == famille, (
            "famille mesuree != famille declaree pour %s" % nom)


def test_le_code_de_raison_admis_va_avec_sa_classe():
    """Les codes de raison sont ceux de #29039 : chaque cause est nommee."""
    assert inc.REASON_CODES[inc.CLASSIF_EXCEPTION] == (
        "plateforme", "temoin", "vendored", "externe")
    assert inc.REASON_CODES[inc.CLASSIF_CONFORME] == (
        "base-implicite", "zero-pad", "nom-canonique")
    assert inc.REASON_CODES[inc.CLASSIF_RENAME] == ("sans-zero-pad",)
    assert inc.REASON_CODES[inc.CLASSIF_AMBIGU] == (
        "noyau-absent", "noyau-non-lu", "noyau-non-verifie", "noyau-inconnu",
        "suffixe-inconnu", "zero-pad-indecis")


# --- 3. la grammaire, relue telle quelle ------------------------------------


def test_l_index_le_zero_pad_et_le_suffixe_se_lisent_comme_avant():
    """La grammaire est celle du canon partage : le module ne la redefinit
    pas, il la lit."""
    assert inc.index_zero_padded("01_Fixture_SelfTest") is True
    assert inc.index_zero_padded("1_Fixture_SelfTest") is False
    assert inc.index_zero_padded("OpenAI_Intro") is None
    # La lettre d'accretion fait partie de l'index (#24678).
    assert inc.index_zero_padded("03b_Typed_Decisions_System1") is True
    # `3d-01` est un prefixe de serie mixte, pas un index (#22059).
    assert inc.index_zero_padded("3d-01-Some-Notebook") is None
    assert inc.suffix("01_Fixture_SelfTest-Python") == "-python"
    assert inc.suffix("07-Shapley_en") == "_en"
    assert inc.suffix("01_Fixture_SelfTest") == ""
    # L'index d'accretion d'une serie a prefixe (#20316).
    assert inc.accr_index("SC-7b-ERC20-Companion") == ("7b", False)
    assert inc.accr_index("ChoixSocial-01b-Lean-SocialChoice") == ("1b", True)
    assert inc.accr_index("CSP-1-Fundamentals") == (None, None)


def test_le_kernelspec_se_lit_dans_les_octets_deja_lus():
    """La lecture du kernelspec est PURE : elle part des octets du carnet,
    jamais du disque."""
    carnet = json.dumps({"cells": [], "nbformat": 4, "nbformat_minor": 5,
                         "metadata": {"kernelspec": {"name": "python3"}}})
    assert inc.kernelspec_bytes(carnet.encode("utf-8")) == "python3"
    # Un carnet sans kernelspec (revision d'archives).
    vide = json.dumps({"cells": [], "metadata": {}, "nbformat": 4})
    assert inc.kernelspec_bytes(vide.encode("utf-8")) is None
    # Un contenu illisible n'est pas une erreur : il n'y a pas de noyau.
    assert inc.kernelspec_bytes(b"pas du json") is None
    assert inc.kernelspec_bytes(None) is None
    assert inc.kernelspec_bytes(b"") is None


# --- 4. la purete du module -------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni git, ni journal -- sur l'ARBRE
    SYNTAXTIQUE.

    La lecture se fait sur l'arbre et non sur le texte : la docstring du
    module parle de reseau et d'horloge pour dire ce que le module ne fait
    PAS, et un tri par motif la confondrait avec un appel reel.
    """
    modules_interdits = {
        "time", "subprocess", "urllib", "urllib3", "requests", "socket",
        "os", "sys", "shutil", "pathlib", "logging", "io", "tempfile",
        "threading", "concurrent", "argparse", "datetime", "random", "http",
        "ftplib", "csv", "sqlite3", "ssl", "smtplib", "webbrowser", "glob",
        "importlib", "ctypes", "asyncio", "multiprocessing", "zipfile",
        "tarfile", "select", "pty",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    "le module de classification n'importe pas %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                "le module de classification n'importe pas %s" % noeud.module)


def test_le_module_n_appelle_ni_le_journal_ni_le_disque():
    """Aucun `print`, aucune `open`, aucun `sleep` : le module se teste
    hors ligne, sur des fixtures enregistrees."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
        "input", "eval", "exec", "compile", "__import__", "remove", "rmdir",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                "le module de classification n'appelle pas %s()" % nom)


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il ne fait que decider sur des
    donnees recues."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, "le module de classification ne lit pas l'horloge (%s())" % nom


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme.

    Un module de decision qui importerait l'organe formerait un cycle :
    l'organe importerait le module, qui importerait l'organe.
    """
    interdits = ("inventory_notebook_names",
                 "scripts.notebook_tools.inventory_notebook_names")
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            noms = [alias.name for alias in noeud.names]
        elif isinstance(noeud, ast.ImportFrom):
            noms = [noeud.module or ""]
        else:
            continue
        for nom in noms:
            assert nom not in interdits, (
                "le module de classification ne doit pas importer l'organe "
                "(%s)" % nom)


def test_le_module_ne_decide_pas_de_verdict_tout_seul():
    """Un module de decision ne rend AUCUN code de sortie a la ligne de
    commande : il rend des decisions, l'organe les applique."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "def main(" not in source
    assert "sys.exit" not in source
    assert "__main__" not in source


def test_le_module_n_importe_que_la_grammatique_du_canon():
    """Le module n'importe que la grammaire du canon partage.

    Ni le systeme, ni le reseau, ni l'horloge, ni le disque : la lecture du
    depot est a l'organe, la decision est ici. La liste est une LISTE
    blanche : un import de plus serait refuse, pas tolere.
    """
    importes = set()
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                importes.add(alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            importes.add(noeud.module or "")
    assert importes <= {"__future__", "json", "re",
                      "scripts.notebook_tools.naming_canon"}, (
        "imports hors nomenclature : %s" % sorted(importes))


# --- 5. le vocabulaire et la fleche ------------------------------------------


def test_le_vocabulaire_vit_dans_le_module_et_l_organe_le_re_expose():
    """Une seule definition, jamais deux : l'organe re-expose les memes
    noms, et les gardes voisines les relisent toujours."""
    assert inv._CLASSIF_CONFORME == inc.CLASSIF_CONFORME == "conforme"
    assert inv._CLASSIF_RENAME == inc.CLASSIF_RENAME == "rename_proposed"
    assert inv._CLASSIF_EXCEPTION == inc.CLASSIF_EXCEPTION == "exception"
    assert inv._CLASSIF_AMBIGU == inc.CLASSIF_AMBIGU == "ambigu"
    assert inv._REASON_CODES == inc.REASON_CODES
    assert inv._KERNEL_LOCAL == inc.KERNEL_LOCAL
    assert inv._KERNEL_FAMILIES == inc.KERNEL_FAMILIES
    assert inv._KERNEL_SOURCES == inc.KERNEL_SOURCES
    # Les MEMES objets : l'organe n'a pas de copie, il a un alias.
    assert inv._classify is inc.classify
    assert inv._classify_ex is inc.classify_ex
    assert inv._suffix is inc.suffix
    assert inv._index_zero_padded is inc.index_zero_padded
    assert inv._kernel_family is inc.kernel_family
    assert inv._kernel_known is inc.kernel_known


def test_l_organe_appelle_le_module_pour_la_decision():
    """La decision ne se decide pas a deux endroits : l'organe appelle le
    module, et le module ne connait que des observations."""
    source = ORGANE_PATH.read_text(encoding="utf-8")
    assert "inventory_names_classify" in source
    assert "_build_entries(paths, specs, lus)" in source
    # La decision elle-meme n'est PLUS dans l'organe.
    assert "def _classify_ex(" not in source
    assert "def _classify(" not in source
    assert "def _index_zero_padded(" not in source
    assert "_KERNEL_LOCAL = (" not in source
    assert "_REASON_CODES = {" not in source


def test_l_organe_garde_la_lecture_et_l_ecriture():
    """L'organe n'a pas maigri par abandon : il garde ce qui lit et ce qui
    ecrit -- la mesure, l'identite de l'instrument et la sortie."""
    source = ORGANE_PATH.read_text(encoding="utf-8")
    assert "def build_inventory(" in source
    assert "def _kernelspecs_lus_at(" in source
    assert "def notebooks_at(" in source
    assert "def _instrument_identity(" in source
    assert "def _fmt_human(" in source
    assert "def main(" in source
    assert "git cat-file" in source


def test_le_module_est_plus_petit_que_l_organe_et_ne_le_contient_pas():
    """La decision est sortie ; la lecture peut grandir dans l'organe."""
    lignes_organe = len(ORGANE_PATH.read_text(encoding="utf-8").splitlines())
    lignes_module = len(MODULE_PATH.read_text(encoding="utf-8").splitlines())
    assert lignes_module < lignes_organe, (
        "le module de decision (%d lignes) n'est plus petit que l'organe (%d)"
        % (lignes_module, lignes_organe))
    assert lignes_module < 800, (
        "le module neuf depasse le plafond des scripts neufs (%d lignes)"
        % lignes_module)


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
