#!/usr/bin/env python3
"""Tests de la couche de DECISION de l'analyse d'un carnet (#26364, T7).

`scripts/ci/catalog_analyze.py` porte ce qui se DECIDE dans
`analyze_notebook` : le chemin du carnet (serie, sous-serie, niveaux), les
exigences (detection par mots-cles et reaffirmations par serie), le statut,
les trois axes de maturite (editorial, reproductibilite, revue scientifique)
et leur agregat, les couts (duree estimee, cout d'execution, cout de
production) et l'assemblage de l'entree publiee.

Ce module ne parle a PERSONNE -- ni disque, ni reseau, ni horloge, ni journal
-- et ses tests le montrent sur l'ARBRE SYNTAXTIQUE.

Ce que ces tests prouvent : le module ne parle a personne (imports et appels
interdits) ; il ne depend pas de l'organe ; l'organe APPELLE le module -- il
ne decide plus sur place -- et garde les effets (il lit le carnet, il lit les
registres, il ecrit) ; les symboles deplaces sont RELUS depuis le module (une
seule definition, deux consommateurs) ; le chemin, le statut, les axes, les
couts et l'entree sont rendus comme avant l'extraction.

Run: python -m pytest scripts/tests/test_catalog_analyze.py
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import catalog_analyze as ca  # noqa: E402
import generate_catalog as gc  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "catalog_analyze.py"
ORGAN_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "generate_catalog.py"


# --- les carnets de test ----------------------------------------------------


def _nb(cells, metadata=None):
    """Un carnet minimal, comme ceux que le generateur analyse."""
    return {"cells": cells, "metadata": metadata or {}}


def _md(source):
    """Une cellule markdown."""
    return {"cell_type": "markdown", "source": [source + "\n"], "outputs": []}


def _code(source, outputs=None, execution_count=1):
    """Une cellule code."""
    return {
        "cell_type": "code",
        "source": [source + "\n"],
        "outputs": outputs or [],
        "execution_count": execution_count,
    }


def _stream(text="ok"):
    """Une sortie de flux (preuve d'execution)."""
    return {"output_type": "stream", "name": "stdout", "text": text}


def _error(ename="ValueError"):
    """Une sortie d'erreur."""
    return {"output_type": "error", "ename": ename, "evalue": "boom", "traceback": []}


def _facts(notebook=None, **kw):
    """Les faits mesures par l'organe, pour un carnet donne.

    Par defaut : un carnet de cours minimal (titre + une cellule executee),
    place dans une serie, sans historique git ni registre.
    """
    if notebook is None:
        notebook = _nb([_md("# Titre"), _code("x = 1", [_stream()])])
    cells = notebook.get("cells", [])
    code_cells = [c for c in cells if c["cell_type"] == "code"]
    base = {
        "notebook": notebook,
        "code_cells": code_cells,
        "effective_cells": code_cells,
        # Les exigences et le statut sont des FAITS mesures par l'organe de
        # generation (#29415) : le module ne les decide plus.
        "requirements": _reqs(),
        "status": "READY",
        "rel_path": "Serie/Sous/nb.ipynb",
        "rel_parts": ("Serie", "Sous", "nb.ipynb"),
        "stem": "nb",
        "is_research": False,
        "technology": "Python",
        "git_entry": {},
        "qualification": None,
        "scientific_review_curated": {},
        "production_signed": False,
        "pedagogical_role": "",
        "capability_contracts": [],
        "timed_cell_seconds": (),
        "creation_span_days": None,
        "owner_map": {"Serie": "po-2025"},
    }
    base.update(kw)
    return ca.NotebookFacts(**base)


# --- Identité du carnet ----------------------------------------------------


def test_catalogue_conserve_id_apres_deplacement(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(gc, "NOTEBOOKS_DIR", tmp_path)
    ident = "nb-0123456789"
    notebook = _nb([_md("# Titre")], metadata={"coursia": {"id": ident}})
    path = tmp_path / "Serie" / "original.ipynb"
    path.parent.mkdir()
    path.write_text(json.dumps(notebook), encoding="utf-8")
    original = gc.analyze_notebook(path, pedagogical=True, git_meta={})

    new_path = tmp_path / "Autre" / "renomme.ipynb"
    new_path.parent.mkdir()
    path.rename(new_path)
    moved = gc.analyze_notebook(new_path, pedagogical=True, git_meta={})

    assert original is not None and moved is not None
    assert original["path"] == "Serie/original.ipynb"
    assert moved["path"] == "Autre/renomme.ipynb"
    assert original["id"] == moved["id"] == ident


@pytest.mark.parametrize("metadata", [
    {},
    {"coursia": {"issue": 30906}},
    {"coursia": "nb-0123456789"},
    {"coursia": {"id": 123}},
    {"coursia": {"id": "nb-0123456789\n"}},
    {"coursia": {"id": "nb-012345678X"}},
])
def test_catalogue_ne_publie_pas_d_id_absent_ou_invalide(metadata: dict) -> None:
    entry = ca.build_entry(_facts(_nb([_md("# Titre")], metadata=metadata)))
    assert entry["id"] is None


# --- 1. le module ne parle a personne -------------------------------------


def _imports_de_premier_niveau(src):
    """Les imports du module, lus par AST : la frontiere se voit sur le code."""
    trouve = []
    for node in ast.parse(src).body:
        if isinstance(node, ast.Import):
            trouve.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            trouve.append(node.module or "")
    return trouve


def _appels(src):
    """Les NOMMES d'appels du module, lus par AST (dernier segment)."""
    trouve = []
    for node in ast.walk(ast.parse(src)):
        if isinstance(node, ast.Call):
            trouve.append(ast.unparse(node.func).split(".")[-1])
    return trouve


def test_le_module_ne_parle_a_ni_reseau_ni_horloge_ni_journal():
    """Un module de decision pur n'importe ni le reseau, ni l'horloge, ni le
    systeme de fichiers, ni le journal : c'est ce qui permet de le tester
    hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
    docstring du module parle de disque et d'horloge pour dire ce que le
    module ne fait PAS, et un tri par motif la confondrait avec un appel
    reel.
    """
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    modules_interdits = {
        "time", "subprocess", "socket", "datetime", "os", "sys", "shutil",
        "pathlib", "logging", "requests", "http", "ftplib", "smtplib",
        "asyncio", "multiprocessing", "tempfile", "glob", "io", "csv",
        "urllib", "random", "secrets",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            assert module.split(".")[0] not in modules_interdits, (
                f"le module de decision n'importe pas {module}"
            )


def test_le_module_n_appelle_personne():
    """Le module ne fait AUCUN appel exterieur : ni ecriture, ni lecture, ni
    impression, ni sous-processus.

    Le nomrie porte sur le DERNIER segment du nom appele : un appel
    `open(...)` cache derriere un attribut (`os.open`) ne passe pas.
    """
    src = MODULE_PATH.read_text(encoding="utf-8")
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "run", "Popen", "system", "exists",
        "iterdir", "glob", "mkdir", "unlink", "stat", "is_file", "is_dir",
        "remove", "rmdir", "getcwd", "environ", "urlopen", "now", "today",
    }
    for nom in _appels(src):
        assert nom not in appels_interdits, f"le module de decision appelle {nom}()"


def test_le_module_ne_tient_aucun_etat_global_mutable():
    """Un etat global mutable rendrait le module dependent de l'ordre de ses
    appels : deux rendus successifs ne rendraient pas la meme chose.

    Les tables du module (mots-cles, categories forensiques, seuils) sont des
    CONSTANTES : des frozensets et des lectures seules, jamais des dicts que
    l'on pourrait modifier en cours de route.
    """
    mutables = [
        nom for nom, valeur in vars(ca).items()
        if not nom.startswith("__") and isinstance(valeur, (dict, list, set))
    ]
    assert mutables == [], f"le module tient un etat global mutable : {mutables}"


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne doit JAMAIS importer l'organe : la dependance va dans un
    seul sens, sinon les deux modules se@importent et aucun n'est pur."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert not alias.name.startswith("generate_catalog"), alias.name
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            assert not module.startswith("generate_catalog"), module


def test_les_detecteurs_voient_un_hote_de_trop():
    """Temoin NEGATIF : les deux detecteurs doivent VOIR un hote de trop.

    Sans ce temoin, un detecteur qui ne verrait rien passerait ses tests
    sans rien controler.
    """
    temoin = "import subprocess\nimport socket\n"
    assert _imports_de_premier_niveau(temoin) == ["subprocess", "socket"]
    assert "open" in _appels("open('x')\n")
    assert "print" in _appels("print('y')\n")


# --- 2. l'organe delegue, et garde les effets ------------------------------


def test_l_organe_appelle_le_module_de_decision():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe decide encore sur place -- il rapporterait
    alors des lignes differentes de celles que le module produit.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import catalog_analyze as catalog_analysis" in source
    for appel in (
        "catalog_analysis.build_entry(",
        "catalog_analysis.classify_execution_cost(",
        "catalog_analysis.classify_creation_cost(",
        "catalog_analysis.NotebookFacts(",
        # Le statut vient de l'ORGANE de la demonstrabilite (#29415) : l'organe
        # de generation l'appelle, il ne decide pas seul.
        "catalog_health.demonstrability(",
    ):
        assert appel in source, appel


def test_l_organe_ne_decide_plus_sur_place():
    """Les decisions extraites ne sont PLUS dans l'organe : sans cela la
    copie pourrait diverger de l'original, et le cliquet de taille
    (`scripts/ci/script_size_ceilings.d/`) ne bornerait plus rien."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    arbre = ast.parse(source)
    appeles = {
        ast.unparse(noeud.func).split(".")[-1]
        for noeud in ast.walk(arbre) if isinstance(noeud, ast.Call)
    }
    # ``aggregate_maturity`` n'est PAS dans la liste : la promotion
    # editorial (`_apply_editorial_review_promotion`) le RELIT dans le module
    # pour recomputer le label d'une entree promue. C'est une consommation, pas
    # une copie : la definition est celle du module.
    # ``series_requirements`` n'y est plus non plus (#29415) : l'organe MESURE
    # les exigences (detection puis reaffirmation par le repertoire) pour les
    # donner a l'organe de la demonstrabilite -- une CONSOMMATION de la
    # fonction du module, une seule definition, pas une copie.
    for nom in (
        "classify_editorial",
        "classify_reproducibility",
        "classify_scientific_review",
        "estimate_duration",
        "notebook_paths",
    ):
        assert nom not in appeles, f"l'organe decide encore : {nom}"
    for trace in (
        'requirements["requires_cloud"] = True',
        'requirements["requires_wsl"] = True',
        "measure_execution_cost(code_cells, requirements)",
        "classify_creation_cost(gm)",
        '"sous_serie_path": sous_serie_path',
        '"executable_locally": (',
    ):
        assert trace not in source, f"l'organe decide encore : {trace}"


def test_l_organe_garde_les_effets():
    """Ce qui parle au monde reste dans l'organe : le module pur ne lit
    aucun fichier, n'ecrit aucun fichier, n'imprime aucune ligne."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for trace in (
        "read_text(encoding=",
        "_load_scientific_review_registry()",
        "_production_scope()",
        "_load_pedagogical_roles_registry()",
        "contracts_for_entry(",
        "qualification_for(",
        "technology_for(",
        "write_bytes(",
        "print(",
    ):
        assert trace in source, trace


def test_les_symboles_deplaces_sont_relu_depuis_le_module():
    """UNE SEULE definition : le corps du symbole est celui du module.

    Les symboles deplaces sont importes par l'organe -- ils ne sont pas
    reecrits. Deux consommateurs les lisent : l'organe et cette suite.
    """
    for nom in (
        "aggregate_maturity",
        "check_errors",
        "classify_editorial",
        "classify_reproducibility",
        "classify_scientific_review",
        "code_source_sha",
        "detect_kernel",
        "detect_requirements",
        "estimate_duration",
        "extract_title",
        "has_markdown_intro_conclusion",
        "sanitize_title",
    ):
        assert getattr(gc, nom) is getattr(ca, nom), nom


def test_l_organe_garde_la_mesure_des_durees():
    """Les horodatages sont DECODES par l'organe : le module ne lit pas
    l'heure, il classe les durees qu'on lui donne.

    C'est ce qui permet au module pur de passer le controle de purete : pas
    de `datetime`, pas d'horloge.
    """
    assert gc.timed_cell_seconds([]) == []
    cellule = {
        "cell_type": "code",
        "metadata": {"execution": {
            "iopub.execute_input": "2026-01-02T03:04:05Z",
            "shell.execute_reply": "2026-01-02T03:04:15Z",
        }},
    }
    assert gc.timed_cell_seconds([cellule]) == [10.0]
    assert ca.classify_execution_cost([10.0], 1, {})["class"] == "LIGHT"


# --- 3. LE CHEMIN ---------------------------------------------------------


def test_le_chemin_donne_la_serie_et_la_sous_serie():
    """La serie est le premier segment ; la sous-serie le second, mais SEULEMENT
    quand le carnet est au moins a trois niveaux (#4910)."""
    assert ca.notebook_paths(("Serie", "Sous", "nb.ipynb")) == {
        "serie": "Serie",
        "sous_serie": "Sous",
        "sous_serie_path": "Sous",
        "sous_serie_levels": ["Sous"],
    }


def test_le_chemin_ne_confond_pas_le_niveau_de_racine():
    """Un carnet a la racine de sa serie n'a pas de sous-serie (le bucket
    'Racine' du rendu)."""
    assert ca.notebook_paths(("Sudoku", "nb.ipynb"))["sous_serie"] == ""
    assert ca.notebook_paths(("Sudoku", "nb.ipynb"))["sous_serie_path"] == ""


def test_le_chemin_porte_la_profondeur_reelle():
    """L'arbre synthetique de profondeur 3 : la sous-serie reste le PREMIER
    segment, le chemin complet porte tous les niveaux (#24994)."""
    chemins = ca.notebook_paths(("TestSerie", "A", "B", "C", "nb.ipynb"))
    assert chemins["sous_serie"] == "A"
    assert chemins["sous_serie_path"] == "A/B/C"
    assert chemins["sous_serie_levels"] == ["A", "B", "C"]


def test_un_chemin_vide_donne_une_serie_vide():
    """Sans partie, pas de serie : le catalogue range le carnet en 'racine'."""
    chemins = ca.notebook_paths(())
    assert chemins["serie"] == ""
    assert chemins["sous_serie"] == ""
    assert chemins["sous_serie_levels"] == []


# --- 4. LES EXIGENCES -----------------------------------------------------


def test_les_exigences_sont_detectees_par_mots_cles():
    """Un carnet qui parle d'openai ou de cuda declare sa dependance."""
    assert ca.detect_requirements(_nb([_code("import openai")]))["requires_api"]
    assert ca.detect_requirements(_nb([_code("torch.cuda()")]))["requires_gpu"]
    assert ca.detect_requirements(_nb([_code("x = 1")])) == {
        "requires_api": False,
        "requires_gpu": False,
        "requires_cloud": False,
        "requires_wsl": False,
    }


def test_la_serie_quantconnect_exige_le_cloud():
    """La reaffirmation par repertoire est plus forte que la detection : un
    carnet QuantConnect est un carnet cloud, meme sans le dire."""
    out = ca.series_requirements(
        {"requires_api": False, "requires_gpu": False,
         "requires_cloud": False, "requires_wsl": False},
        "QuantConnect", ("QuantConnect", "nb.ipynb"))
    assert out["requires_cloud"] is True


def test_la_serie_lean_exige_le_wsl():
    """Un carnet Lean de la serie SymbolicAI exige WSL -- le repertoire, pas
    les mots-cles, tranche."""
    out = ca.series_requirements(
        {"requires_api": False, "requires_gpu": False,
         "requires_cloud": False, "requires_wsl": False},
        "SymbolicAI", ("SymbolicAI", "Lean", "nb.ipynb"))
    assert out["requires_wsl"] is True
    hors_lean = ca.series_requirements(
        {"requires_api": False, "requires_gpu": False,
         "requires_cloud": False, "requires_wsl": False},
        "SymbolicAI", ("SymbolicAI", "Prolog", "nb.ipynb"))
    assert hors_lean["requires_wsl"] is False


def test_les_exigences_ne_modifient_pas_le_dict_recu():
    """Le module ne mute pas ce qu'on lui donne : il rend un autre dict."""
    donne = {"requires_api": False, "requires_gpu": False,
             "requires_cloud": False, "requires_wsl": False}
    ca.series_requirements(donne, "QuantConnect", ("QuantConnect", "nb.ipynb"))
    assert donne["requires_cloud"] is False


# --- 5. LE STATUT ---------------------------------------------------------


def _reqs(**kw):
    base = {"requires_api": False, "requires_gpu": False,
            "requires_cloud": False, "requires_wsl": False}
    base.update(kw)
    return base


def test_le_module_ne_decide_plus_le_statut():
    """Le statut n'est plus decide ici (#29415) : c'est l'ORGANE qui tranche,
    et son verdict arrive en FAIT. Sans cela, deux regles cohabitent -- le
    module decide seul, l'organe a cote -- et la subdivision peut diverger
    de l'une a l'autre."""
    assert not hasattr(ca, "decide_status")


def test_le_statut_descend_et_remonte_avec_le_verdict():
    """Le statut publie est celui que l'organe a rendu, et le ledger n'est pas
    a sens unique : le carnet descend quand l'organe le demote, il remonte
    quand l'organe le declare sain."""
    sain = ca.build_entry(_facts(status="READY"))
    demote = ca.build_entry(_facts(status="DEMO"))
    assert sain["status"] == "READY"
    assert demote["status"] == "DEMO"


def test_les_exigences_viennent_du_site_d_appel():
    """Les exigences sont mesurees par l'organe (detection + reaffirmation par
    repertoire) et transmises en fait : le module ne les redetecte pas."""
    entree = ca.build_entry(_facts(requirements=_reqs(requires_gpu=True)))
    assert entree["requires_gpu"] is True


# --- 6. LES TROIS AXES -----------------------------------------------------


def test_un_modele_est_un_template():
    """Le nom du fichier tranche : un gabarit est TEMPLATE, quoi qu'il
    contienne."""
    assert ca.classify_editorial(_nb([_md("# T")]), [], is_template=True) == "TEMPLATE"


def test_un_titre_placeholder_donne_draft():
    """Une premiere cellule markdown qui dit TODO : le carnet n'est pas
    relu."""
    assert ca.classify_editorial(_nb([_md("# TODO"), _code("x=1")]), []) == "DRAFT"


def test_une_cellule_sans_sortie_ne_compte_pas_comme_exemple():
    """L'editorial ALPHA exige un EXEMPLE : une cellule sans sortie n'en est
    pas un."""
    carnet = _nb([_md("# Introduction"), _md("## Synthese"), _code("x = 1")])
    assert ca.classify_editorial(carnet, []) == "DRAFT"


def test_le_titre_et_le_noyau_viennent_du_carnet():
    """Le noyau se lit dans les metadonnees, le titre dans le premier
    heading."""
    carnet = _nb([_md("# Mon **titre**"), _code("x=1")],
                 metadata={"kernelspec": {"display_name": "Python 3"}})
    assert ca.extract_title(carnet) == "Mon titre"
    assert ca.detect_kernel(carnet) == "Python 3"


def test_la_reproductibilite_suit_la_categorie_forensique():
    """La categorie du forensic scan donne l'axe ; sans attestation, pas de
    REPRODUCED (#14814)."""
    assert ca.classify_reproducibility(None) == "UNTESTED"
    assert ca.classify_reproducibility("C_NEVER_EXECUTED") == "UNTESTED"
    assert ca.classify_reproducibility("A_ALL_EXEC_OK") == "EXECUTED"
    assert ca.classify_reproducibility("REFERENCE") == "UNTESTED"


def test_la_reproductibilite_exige_le_sha_coherent():
    """REPRODUCED exige l'attestation : le sha d'execution doit coincider avec
    le sha de tete, et la date d'execution doit exister."""
    assert ca.classify_reproducibility(
        "A_ALL_EXEC_OK", last_success_sha="abcdef1234",
        head_sha="abcdef1234", executed_at="2026-01-02T03:04:05Z") == "REPRODUCED"
    assert ca.classify_reproducibility(
        "A_ALL_EXEC_OK", last_success_sha="abcdef1234",
        head_sha="9999999999", executed_at="2026-01-02T03:04:05Z") == "EXECUTED"
    assert ca.classify_reproducibility(
        "A_ALL_EXEC_OK", last_success_sha="abcdef1234",
        head_sha="abcdef1234") == "EXECUTED"


def test_la_revue_scientifique_vaut_unassessed_par_defaut():
    """Sans registre, l'axe vaut UNASSESSED : ce n'est pas un mauvais score,
    c'est l'absence de jugement."""
    assert ca.classify_scientific_review({})["grade"] == "UNASSESSED"


def test_le_registre_eleve_la_confiance():
    """Le registre ecrit la confiance ; le module ne la devine pas."""
    assert ca.classify_scientific_review({}, confidence="established")["grade"] == "ESTABLISHED"
    assert ca.classify_scientific_review({}, confidence="RESEARCH")["grade"] == "RESEARCH"
    assert ca.classify_scientific_review({}, confidence="bidon")["grade"] == "UNASSESSED"


def test_l_appreciation_perime_quand_le_code_bouge():
    """L'appreciation porte sur le CODE : si le code change, la grade est
    conservee mais `stale` passe a True (#14831)."""
    carnet = _nb([_code("x = 1")])
    sha = ca.code_source_sha(carnet)
    assert ca.classify_scientific_review(
        carnet, confidence="established", reviewed_code_sha=sha)["stale"] is False
    perime = ca.classify_scientific_review(
        carnet, confidence="established", reviewed_code_sha="0" * 64)
    assert perime["stale"] is True
    assert perime["grade"] == "ESTABLISHED"


def test_le_noyau_code_est_independant_du_markdown():
    """L'ancre de la retrogradation ignore le markdown et les sorties."""
    a = _nb([_md("# Titre"), _code("x = 1")])
    b = _nb([_md("# Autre titre"), _code("x = 1")])
    assert ca.code_source_sha(a) == ca.code_source_sha(b)


def test_les_maturites_agregent_les_axes():
    """L'agregat retro-compatible : le modele gagne, la signature PRODUCTION
    l'emporte, sinon les axes se combinent."""
    assert ca.aggregate_maturity("BETA", "EXECUTED", "ESTABLISHED") == "BETA"
    assert ca.aggregate_maturity("ALPHA", "STATIC_OK", "UNASSESSED") == "ALPHA"
    assert ca.aggregate_maturity("DRAFT", "UNTESTED", "UNASSESSED") == "DRAFT"
    assert ca.aggregate_maturity(
        "BETA", "EXECUTED", "ESTABLISHED", is_template=True) == "TEMPLATE"


def test_production_ne_vient_que_du_tampon():
    """PRODUCTION n'est pas derive : seul le tampon du responsable
    pedagogique le produit."""
    assert ca.aggregate_maturity(
        "DRAFT", "UNTESTED", "UNASSESSED", production_signed=True) == "PRODUCTION"
    assert ca.aggregate_maturity("DRAFT", "UNTESTED", "UNASSESSED") == "DRAFT"


# --- 7. LES COUTS ---------------------------------------------------------


def test_un_carnet_sans_cellule_n_a_pas_de_cout_connu():
    """Sans cellule de code, la couverture est NONE et la classe UNKNOWN."""
    out = ca.classify_execution_cost([], 0, _reqs())
    assert out["coverage"] == "NONE"
    assert out["class"] == "UNKNOWN"
    assert out["wall_seconds"] is None


def test_une_absence_de_mesure_n_est_pas_une_mesure_a_zero():
    """Un carnet qu'on n'a pas pu chronometrer ne rend pas LIGHT : l'absence
    de mesure ne prouve pas que le carnet est bon marche."""
    out = ca.classify_execution_cost([], 3, _reqs())
    assert out["coverage"] == "NONE"
    assert out["class"] == "UNKNOWN"
    assert out["cells_code"] == 3


def test_la_couverture_suit_les_cellules_chronometrees():
    """Une partie seulement des cellules mesurees : la couverture PARTIAL le
    dit, et la classe suit le total mesure."""
    assert ca.classify_execution_cost([4.0], 3, _reqs())["coverage"] == "PARTIAL"
    assert ca.classify_execution_cost([4.0] * 3, 3, _reqs())["coverage"] == "FULL"
    assert ca.classify_execution_cost([4.0] * 3, 3, _reqs())["class"] == "LIGHT"


def test_les_dependances_externes_sont_nommees():
    """Le cout d'execution nomme ce qui sort de la machine."""
    out = ca.classify_execution_cost([4.0], 1, _reqs(requires_api=True, requires_wsl=True))
    assert out["external"] == ["api", "wsl"]


def test_le_cout_de_creation_sans_histoire_est_inconnu():
    """Sans historique, la classe ne nait pas."""
    assert ca.classify_creation_cost(None)["class"] == "UNKNOWN"
    assert ca.classify_creation_cost(None)["history"] == "ABSENT"
    assert ca.classify_creation_cost({})["history"] == "ABSENT"


def test_un_historique_coupe_ne_produit_pas_de_classe():
    """Sur un clone coupe, la fenetre n'est pas l'age du carnet : la classe
    reste UNKNOWN et la date de premiere revision est tuee."""
    out = ca.classify_creation_cost(
        {"revisions": 9, "authors": 2, "history_truncated": True,
         "first_commit": "2026-01-01", "last_validation": "2026-02-01"},
        span_days=lambda: 31)
    assert out["class"] == "UNKNOWN"
    assert out["history"] == "TRUNCATED"
    assert out["first_commit"] == ""
    assert out["span_days"] is None


def test_un_renommage_non_resolu_ne_produit_pas_de_classe():
    """L'histoire sous un nom ancien n'est pas fermee : la classe ne nait pas
    non plus."""
    out = ca.classify_creation_cost(
        {"revisions": 9, "history_truncated": False,
         "history_unresolved_rename": True})
    assert out["history"] == "UNRESOLVED_RENAME"
    assert out["class"] == "UNKNOWN"


def test_un_historique_complet_donne_la_classe_et_l_ecart():
    """Avec l'historique complet, la classe suit le nombre de revisions et
    l'ecart mesure est rendu."""
    out = ca.classify_creation_cost(
        {"revisions": 2, "authors": 2, "history_truncated": False,
         "first_commit": "2026-01-01", "last_validation": "2026-02-01"},
        span_days=lambda: 31)
    assert out["class"] == "LIGHT"
    assert out["history"] == "COMPLETE"
    assert out["span_days"] == 31


def test_la_mesure_de_l_ecart_n_est_demandee_que_sur_un_historique_complet():
    """L'ORDRE d'evaluation d'avant l'extraction : la MESURE de l'ecart arrive
    par un APPELABLE et n'est demandee QUE si l'historique est COMPLETE -- un
    historique absent, coupe ou non resolu ne decode aucune date."""
    demandes: list[int] = []

    def _mesure() -> int | None:
        demandes.append(1)
        return 31

    sans_classe = ({"revisions": 0}, {"revisions": 9},
                   {"revisions": 9, "history_truncated": False,
                    "history_unresolved_rename": True})
    for gm in sans_classe:
        assert ca.classify_creation_cost(gm, span_days=_mesure)["span_days"] is None
    assert demandes == []
    complet = {"revisions": 2, "history_truncated": False}
    assert ca.classify_creation_cost(complet, span_days=_mesure)["span_days"] == 31
    assert demandes == [1]


def test_la_duree_estimee_suit_le_noyau_et_les_exigences():
    """Un noyau .NET ou une dependance GPU allonge la duree estimee."""
    assert ca.estimate_duration(0, "python", {}) == "5min"
    assert ca.estimate_duration(1, "python", {}) == "15min"
    assert ca.estimate_duration(10, ".NET (C#)", {}) == "45min"
    assert ca.estimate_duration(10, "python", {"requires_gpu": True}) == "45min"


# --- 8. L'ENTREE PUBLIEE --------------------------------------------------


def test_l_entree_garde_l_ordre_des_cles():
    """L'ordre des cles est FIXE : le catalogue publie est compare au
    caractere pres d'une generation a l'autre."""
    entree = ca.build_entry(_facts())
    assert list(entree) == [
        "path", "id", "title", "serie", "sous_serie", "sous_serie_path",
        "sous_serie_levels", "kernel", "technology", "status", "difficulte",
        "recherche", "qualification_justification", "pedagogical_role",
        "maturity", "editorial", "reproducibility", "scientific_review",
        "scientific_review_stale", "scientific_review_detail",
        "production_signed", "last_success_sha", "executed_at",
        "forensic_category", "duree_estimee", "resource_cost",
        "capability_contracts", "owner_logique", "last_validation",
        "last_validator", "issue_pr_associee", "cells_total", "cells_code",
        "cells_markdown", "cells_with_outputs", "cells_without_outputs",
        "requires_api", "requires_gpu", "requires_cloud", "requires_wsl",
        "executable_locally",
    ]


def test_l_entree_decrit_le_carnet():
    """Le chemin, la serie, le noyau et les comptes viennent des faits."""
    entree = ca.build_entry(_facts())
    assert entree["path"] == "Serie/Sous/nb.ipynb"
    assert entree["serie"] == "Serie"
    assert entree["sous_serie"] == "Sous"
    assert entree["cells_total"] == 2
    assert entree["cells_code"] == 1
    assert entree["cells_markdown"] == 1
    assert entree["cells_with_outputs"] == 1
    assert entree["cells_without_outputs"] == 0
    assert entree["owner_logique"] == "po-2025"


def test_le_titre_retombe_sur_le_nom_du_fichier():
    """Sans titre lisible, le catalogue garde le nom du carnet."""
    entree = ca.build_entry(_facts(notebook=_nb([_code("x = 1")])))
    assert entree["title"] == "nb"


def test_l_entree_rend_le_role_et_la_qualification():
    """Le role pedagogique et la qualification viennent des registres : le
    module ne les invente pas."""
    entree = ca.build_entry(_facts(
        pedagogical_role="worked_solution",
        qualification={"difficulte": "D2", "recherche": "R1",
                       "justification": "parce que"}))
    assert entree["pedagogical_role"] == "worked_solution"
    assert entree["difficulte"] == "D2"
    assert entree["recherche"] == "R1"
    assert entree["qualification_justification"] == "parce que"


def test_l_entree_rend_le_cout_et_l_executabilite():
    """Le cout et le fait 'executable localement' sont decides sur les
    memes faits."""
    entree = ca.build_entry(_facts(
        timed_cell_seconds=(4.0,), creation_span_days=lambda: 12,
        git_entry={"revisions": 3, "history_truncated": False,
                   "first_commit": "2026-01-01", "last_validation": "2026-01-13"}))
    assert entree["resource_cost"]["schema"] == 1
    assert entree["resource_cost"]["execution"]["coverage"] == "FULL"
    assert entree["resource_cost"]["creation"]["class"] == "MODERATE"
    assert entree["executable_locally"] is True


def test_une_exigence_externe_rend_le_carnet_non_executable_localement():
    """Un carnet qui depend d'une API n'est pas executable en local.

    Les exigences sont un FAIT mesure par l'organe de generation (#29415) : le
    module les recoit, il ne les redetecte pas -- la detection par mots-cles
    et la reaffirmation par repertoire restent dans `catalog_analyze`.
    """
    carnet = _nb([_code("import openai", [_stream()])])
    entree = ca.build_entry(_facts(notebook=carnet, requirements=_reqs(requires_api=True)))
    assert entree["requires_api"] is True
    assert entree["executable_locally"] is False


def test_le_tampon_de_production_promou_une_entree():
    """Le tampon decide de PRODUCTION : le module ne le deduit pas."""
    entree = ca.build_entry(_facts(production_signed=True))
    assert entree["production_signed"] is True
    assert entree["maturity"] == "PRODUCTION"


# --- 9. L'ORGANE AU BOUT DE LA CHAINE ------------------------------------


def test_l_organe_rend_la_meme_entree_que_le_module(tmp_path, monkeypatch):
    """L'organe ne fait qu'ALIMENTER le module : sur les memes faits, son
    entree est celle que le module construit."""
    racine = tmp_path / "MyIA.AI.Notebooks"
    carnet = racine / "Serie" / "Sous" / "nb.ipynb"
    carnet.parent.mkdir(parents=True)
    carnet.write_text(
        __import__("json").dumps(
            _nb([_md("# Titre"), _code("x = 1", [_stream()])],
                metadata={"kernelspec": {"display_name": "Python 3"}})),
        encoding="utf-8")
    monkeypatch.setattr(gc, "NOTEBOOKS_DIR", racine)
    entree = gc.analyze_notebook(carnet, pedagogical=True, git_meta={})
    assert entree is not None
    assert entree["path"] == "Serie/Sous/nb.ipynb"
    assert entree["serie"] == "Serie"
    assert entree["sous_serie"] == "Sous"
    assert entree["kernel"] == "Python 3"
    assert entree["technology"] == gc.technology_for(
        _nb([_md("# Titre"), _code("x = 1", [_stream()])],
            metadata={"kernelspec": {"display_name": "Python 3"}}))
    assert entree["status"] == "READY"


def test_l_organe_rend_none_pour_un_carnet_illisible(tmp_path, monkeypatch):
    """Un JSON illisible ne produit pas d'entree : c'est l'organe qui lit le
    disque, donc c'est lui qui peut echouer."""
    racine = tmp_path / "MyIA.AI.Notebooks"
    carnet = racine / "Serie" / "casse.ipynb"
    carnet.parent.mkdir(parents=True)
    carnet.write_text("{pas du json", encoding="utf-8")
    monkeypatch.setattr(gc, "NOTEBOOKS_DIR", racine)
    assert gc.analyze_notebook(carnet, pedagogical=True, git_meta={}) is None
