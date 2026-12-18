#!/usr/bin/env python3
"""Tests de la couche de CLASSIFICATION des carnets (#26364, tranche T7).

``scripts/notebook_tools/catalog_maturity.py`` porte ce qui se DECIDE quand un
carnet entre dans le catalogue : les cellules de code qui COMPTENT, les
marqueurs d'exercice, le niveau de MATURITE, la lecture du tampon de
PRODUCTION et la signature d'un carnet.

Ce module ne parle a PERSONNE -- ni disque, ni reseau, ni horloge, ni journal
-- et ses tests le montrent sur l'ARBRE SYNTAXTIQUE.

Ce que ces tests prouvent :

* le module ne parle a personne (imports et appels interdits) ;
* le module ne tient aucun etat global mutable ;
* le module ne depend pas de l'organe ;
* l'organe APPELLE le module -- il ne decide plus sur place -- et garde les
  effets (il lit le carnet, il lit le document de production, il avertit) ;
* les symboles deplaces sont RELUS depuis le module (une seule definition,
  deux consommateurs) ;
* les verdicts sont rendus comme avant l'extraction.

Run: python -m pytest scripts/tests/test_catalog_maturity.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import catalog_maturity as cmat  # noqa: E402
import generate_catalog as gc  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "catalog_maturity.py"
ORGAN_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "generate_catalog.py"


# --- les carnets de test ----------------------------------------------------


def _nb(cells):
    """Un carnet minimal, comme ceux que le generateur analyse."""
    return {"cells": cells, "metadata": {}}


def _md(source):
    """Une cellule markdown."""
    return {"cell_type": "markdown", "source": [source + "\n"], "outputs": []}


def _code(source, outputs=None, tags=None):
    """Une cellule code."""
    return {
        "cell_type": "code",
        "source": [source + "\n"],
        "outputs": outputs if outputs is not None else [],
        "execution_count": 1,
        "metadata": {"tags": list(tags)} if tags else {},
    }


def _sortie():
    """Une sortie de flux : la preuve que la cellule a ete executee."""
    return {"output_type": "stream", "name": "stdout", "text": "ok"}


#: Un carnet complet : introduction, conclusion, code execute, deux cellules
#: markdown de plus. Il est PRODUCTION avant l'extraction, il doit l'etre
#: encore.
_CARNET_PRODUCTION = _nb([
    _md("## Introduction"),
    _md("On part d'un modele simple."),
    _code("modele = 1", outputs=[_sortie()]),
    _code("print(modele)", outputs=[_sortie()]),
    _md("## Conclusion"),
    _md("Le modele tient."),
])


# --- 1. le module ne parle a personne ---------------------------------------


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
        "urllib", "random", "secrets", "json",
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
    ``open(...)`` cache derriere un attribut (``os.open``) ne passe pas.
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

    Les tables du module (les appels qui affichent, les marqueurs d'exercice,
    les verdicts reconnus) sont des CONSTANTES : des frozensets et des tuples,
    jamais des dicts que l'on pourrait modifier en cours de route.
    """
    mutables = [
        nom for nom, valeur in vars(cmat).items()
        if not nom.startswith("__") and isinstance(valeur, (dict, list, set))
    ]
    assert mutables == [], f"le module tient un etat global mutable : {mutables}"


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne doit JAMAIS importer l'organe : la dependance va dans un
    seul sens, sinon les deux modules s'importent et aucun n'est pur.
    """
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


def test_l_organe_appelle_le_module_de_classification():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe decide encore sur place -- il rapporterait
    alors des lignes differentes de celles que le module produit.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import catalog_maturity" in source
    for appel in (
        "catalog_maturity.decide_maturity(",
        "catalog_maturity.effective_code_cells(",
        "catalog_maturity.production_is_signed(",
        "catalog_maturity.parse_production_scope(",
    ):
        assert appel in source, appel


def test_l_organe_delegue_la_maturite_au_module(monkeypatch):
    """Temoin COMPORTEMENTAL de la delegation : le module decide, l'organe
    mesure et transmet.

    L'organe passe au module ce qu'il mesure (l'introduction, la conclusion) et
    le module rend le verdict. Sans ce test, une copie de la decision dans
    l'organe passerait tous les autres tests.
    """
    recu = {}

    def faux(**kw):
        recu.update(kw)
        return "BETA"

    monkeypatch.setattr(cmat, "decide_maturity", faux)
    assert gc.classify_maturity(_CARNET_PRODUCTION, [], "python") == "BETA"
    assert recu["kernel"] == "python"
    assert recu["is_template"] is False
    assert recu["requires_cloud"] is False
    assert recu["has_intro"] is True
    assert recu["has_conclusion"] is True


def test_l_organe_ne_decide_plus_sur_place():
    """Les decisions extraites ne sont PLUS dans l'organe : sans cela la
    copie pourrait diverger de l'original, et le cliquet de taille
    (``scripts/ci/script_size_ceilings.d/``) ne bornerait plus rien.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for trace in (
        "def count_todos",
        "def _is_exercise_stub",
        "def _is_outputless_by_design",
        "def _is_papermill_injected",
        "def _is_comment_only_cell",
        "def _effective_code_cells",
        "def production_is_signed",
        "nearly_all_outputs",
        "all_have_outputs",
        "todo_count",
        "_PRODUCTION_YES",
        "_SCOPE_STRATE_RE",
        "_SCOPE_GROUP_RE",
        "_SCOPE_ITEM_RE",
        "_OUTPUT_FUNCS",
    ):
        assert trace not in source, f"l'organe decide encore : {trace}"


def test_l_organe_garde_les_effets():
    """Ce qui parle au monde reste dans l'organe : le module pur ne lit
    aucun fichier, n'ecrit aucun fichier, n'imprime aucune ligne.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for trace in (
        "path.exists()",
        "path.read_text(encoding=",
        "print(",
        "_production_scope()",
    ):
        assert trace in source, trace


def test_les_symboles_deplaces_sont_relu_depuis_le_module():
    """UNE SEULE definition : le corps du symbole est celui du module.

    Les symboles deplaces sont importes par l'organe -- ils ne sont pas
    reecrits. Deux consommateurs les lisent : l'organe et cette suite.
    """
    for nom in (
        "_is_papermill_injected",
        "_is_comment_only_cell",
        "_is_outputless_by_design",
        "_is_exercise_stub",
        "_effective_code_cells",
        "count_todos",
        "production_is_signed",
    ):
        assert getattr(gc, nom) is getattr(cmat, nom.lstrip("_")), nom


# --- 3. LA MATURITE ---------------------------------------------------------


def test_un_carnet_complet_est_production():
    code = [c for c in _CARNET_PRODUCTION["cells"] if c["cell_type"] == "code"]
    assert gc.classify_maturity(_CARNET_PRODUCTION, code, "python") == "PRODUCTION"


def test_un_carnet_sans_conclusion_reste_beta():
    cells = [
        c for c in _CARNET_PRODUCTION["cells"]
        if c["source"][0].strip() != "## Conclusion"
    ]
    code = [c for c in cells if c["cell_type"] == "code"]
    assert gc.classify_maturity(_nb(cells), code, "python") == "BETA"


def test_un_carnet_sans_sortie_est_draft():
    cells = [_md("## Introduction"), _code('print("x")'), _md("## Conclusion")]
    code = [c for c in cells if c["cell_type"] == "code"]
    assert gc.classify_maturity(_nb(cells), code, "python") == "DRAFT"


def test_un_carnet_sans_markdown_est_draft():
    cells = [_code("modele = 1", outputs=[_sortie()])]
    assert gc.classify_maturity(_nb(cells), cells, "python") == "DRAFT"


def test_un_carnet_a_plus_de_dix_todo_est_draft():
    cells = [_md("## Introduction"), _md("## Conclusion")]
    cells.append(_code('print("debut")', outputs=[_sortie()]))
    cells += [_code('print("toto")  # TODO %d' % i) for i in range(11)]
    code = [c for c in cells if c["cell_type"] == "code"]
    assert gc.classify_maturity(_nb(cells), code, "python") == "DRAFT"


def test_un_carnet_a_cinq_todo_est_alpha():
    cells = [_md("## Introduction"), _md("## Conclusion")]
    cells.append(_code('print("debut")', outputs=[_sortie()]))
    cells += [_code('print("toto")  # TODO %d' % i) for i in range(5)]
    code = [c for c in cells if c["cell_type"] == "code"]
    assert gc.classify_maturity(_nb(cells), code, "python") == "ALPHA"


def test_un_gabarit_est_template():
    """Le gabarit est TEMPLATE quoi qu'il contienne."""
    assert gc.classify_maturity(_nb([]), [], "python", is_template=True) == "TEMPLATE"


def test_un_gabarit_a_cellule_mal_formee_est_template():
    """Un gabarit reste TEMPLATE meme quand une cellule est malformee.

    La DECISION (gabarit ou pas) passe AVANT la MESURE : la detection de
    l'introduction et de la conclusion lit `cell["cell_type"]`, elle leve
    donc sur une cellule malformee la ou le gabarit doit rendre TEMPLATE.
    """
    cells = [
        {"cell_type": "markdown", "source": ["## Introduction"]},
        {"source": ["print('x')"]},              # cellule SANS `cell_type`
        {"cell_type": "code", "source": None},   # `source` nul
        {"cell_type": "markdown", "source": ["## Conclusion"]},
    ]
    assert gc.classify_maturity(_nb(cells), [], "python", is_template=True) == "TEMPLATE"


def test_la_mesure_leve_bien_sur_une_cellule_malformee():
    """Le temoin de la reserve : la MESURE, seule, leve sur une cellule
    malformee -- c'est ce que la DECISION doit court-circuiter."""
    cells = [{"source": ["print('x')"]}]
    with pytest.raises(KeyError):
        gc.has_markdown_intro_conclusion(cells)


def test_un_carnet_cloud_sans_sortie_ne_penalise_pas():
    """Les carnets QC Cloud exigent le cloud : l'absence de sortie locale ne
    doit pas les faire descendre en DRAFT.
    """
    cells = [_md("## Introduction"), _code('print("x")'), _md("## Conclusion")]
    code = [c for c in cells if c["cell_type"] == "code"]
    assert gc.classify_maturity(_nb(cells), code, "python", requires_cloud=True) == "PRODUCTION"


def test_un_noyau_inconnu_empêche_production():
    code = [c for c in _CARNET_PRODUCTION["cells"] if c["cell_type"] == "code"]
    assert gc.classify_maturity(_CARNET_PRODUCTION, code, "unknown") == "BETA"


# --- 4. LES CELLULES QUI COMPTENT ------------------------------------------


def test_les_amorces_d_exercice_ne_comptent_pas():
    """Une amorce C.1 (pass, return None, print("Exercice"), var = None) est
    pedagogiquement complete : elle ne doit ni compter comme cellule, ni
    compter comme TODO.
    """
    for source in (
        "pass  # TODO: a completer",
        "# TODO etudiant\npass",
        "# Etape: assemblez le systeme\npass  # Etape: a faire",
        "# Indice: voir l'exemple precedent\npass  # Remplacer",
        "resultat = None  # TODO",
        'print("Exercice a completer")  # TODO',
    ):
        cell = _code(source)
        assert cmat.is_exercise_stub(cell) is True, source
        assert cmat.effective_code_cells([cell]) == [], source
        assert cmat.count_todos(_nb([cell])) == 0, source


def test_une_amorce_csharp_est_reconnue():
    """Les carnets .NET Interactive marquent l'exercice en ``// TODO`` et
    laissent ``return null;`` en place.
    """
    cell = _code("    return null;  // TODO etudiant")
    assert cmat.is_exercise_stub(cell) is True
    assert cmat.effective_code_cells([cell]) == []


def test_une_cellule_de_travail_inacheve_nest_pas_une_amorce():
    """Une cellule qui fait du travail ET porte un TODO n'est pas une amorce :
    c'est du travail inacheve, et elle compte.
    """
    cell = _code('print(compute())  # TODO')
    assert cmat.is_exercise_stub(cell) is False
    assert len(cmat.effective_code_cells([cell])) == 1
    assert cmat.count_todos(_nb([cell])) == 1


def test_les_parametres_papermill_ne_comptent_pas():
    cell = _code("alpha = 1", tags=["injected-parameters"])
    assert cmat.is_papermill_injected(cell) is True
    assert cmat.effective_code_cells([cell]) == []


def test_les_cellules_sans_sortie_par_design_ne_comptent_pas():
    """Une affectation, une definition, un import ou un commentaire n'affichent
    rien : ils ne doivent pas peser sur la maturite.
    """
    for source in ("x = 42", "def foo():\n    pass", "import numpy", "# un commentaire"):
        cell = _code(source)
        assert cmat.is_outputless_by_design(cell) is True, source
        assert cmat.effective_code_cells([cell]) == [], source


def test_un_print_compte_comme_une_cellule():
    cell = _code("print('bonjour')")
    assert cmat.is_outputless_by_design(cell) is False
    assert len(cmat.effective_code_cells([cell])) == 1


def test_le_compte_des_todo_ignore_les_cellules_executees():
    """Un TODO dans une cellule executee est un exercice resolu, pas un travail
    inacheve.
    """
    executee = _code('print("x")  # TODO', outputs=[_sortie()])
    assert cmat.count_todos(_nb([executee])) == 0
    assert cmat.count_todos(_nb([executee]), exclude_executed=False) == 1


# --- 5. LE TAMPON DE PRODUCTION --------------------------------------------

_DOC = """# Perimetre

## La passe par serie

| Serie | Cours | Tete de serie | N proposes | Verdict |
|-------|-------|---------------|------------|---------|
| Alpha | Cours A | `A-01-Tete.ipynb` | 2 | {verdict_a} |
| Beta | Cours B | `B-01-Tete.ipynb` | 2 | {verdict_b} |

## Strate A -- proposes pour signature (4)

<!-- MyIA.AI.Notebooks/Alpha -->

- [{tick_a1}] `MyIA.AI.Notebooks/Alpha/A-01-Tete.ipynb`
- [ ] `MyIA.AI.Notebooks/Alpha/sub/A-02-Autre.ipynb`

<!-- MyIA.AI.Notebooks/Beta -->

- [ ] `MyIA.AI.Notebooks/Beta/B-01-Tete.ipynb`
- [ ] `MyIA.AI.Notebooks/Beta/B-02-Autre.ipynb`

## Strate B -- hors proposition v1 (1)

<!-- MyIA.AI.Notebooks/Gamma -->

- [ ] `MyIA.AI.Notebooks/Gamma/G-01.ipynb`
"""


def _scope(verdict_a="", verdict_b="", tick_a1=" "):
    """Le tampon de production, lu dans un texte deja lu."""
    return cmat.parse_production_scope(
        _DOC.format(verdict_a=verdict_a, verdict_b=verdict_b, tick_a1=tick_a1)
    )


def test_une_colonne_vide_ne_signe_rien():
    """Fail-CLOSED : tant que le responsable pedagogique n'a pas repondu, rien
    n'est signe.
    """
    scope = _scope()
    assert scope["signed"] == set()
    assert scope["unresolved"] == []
    assert cmat.production_is_signed(scope, "MyIA.AI.Notebooks/Alpha/A-01-Tete.ipynb") is False


def test_un_oui_signe_la_serie():
    scope = _scope(verdict_a="oui")
    assert scope["signed"] == {
        "MyIA.AI.Notebooks/Alpha/A-01-Tete.ipynb",
        "MyIA.AI.Notebooks/Alpha/sub/A-02-Autre.ipynb",
    }
    assert cmat.production_is_signed(scope, "MyIA.AI.Notebooks/Alpha/A-01-Tete.ipynb") is True
    assert cmat.production_is_signed(scope, "MyIA.AI.Notebooks/Beta/B-01-Tete.ipynb") is False


def test_un_verdict_non_reconnu_ne_signe_rien():
    for bidon in ("a voir", "peut-etre", "?", "non", "TODO"):
        assert _scope(verdict_a=bidon)["signed"] == set(), bidon


def test_oui_sauf_exclut_le_carnet_nomme():
    """Une exclusion nommee l'emporte sur la signature de sa serie : l'inverse
    transformerait une reserve en approbation.
    """
    scope = _scope(verdict_a="oui sauf `A-02-Autre.ipynb`")
    assert scope["signed"] == {"MyIA.AI.Notebooks/Alpha/A-01-Tete.ipynb"}


def test_une_ligne_qui_ne_resout_rien_est_avertie(capsys, monkeypatch):
    """L'EFFET reste dans l'organe : une ligne de decision qui ne resout rien
    est AVERTIE sur stderr.

    Une ligne qui signe zero carnet sans le dire est indiscernable d'une ligne
    non repondue : l'avertissement est ce qui distingue les deux.
    """
    monkeypatch.setattr(
        gc,
        "_load_production_scope",
        lambda *a, **k: {
            "signed": set(),
            "unresolved": [
                "Alpha -- tete de serie 'A-01-Tete.ipynb' resout 0 groupe(s) de strate A"
            ],
        },
    )
    monkeypatch.setattr(gc, "_PRODUCTION_SCOPE_CACHE", {})
    scope = gc._production_scope()
    capture = capsys.readouterr()
    assert "WARN production-scope" in capture.err
    assert len(scope["unresolved"]) == 1


def test_une_tete_de_serie_introuvable_est_rendue_pas_tue():
    doc = _DOC.format(verdict_a="oui", verdict_b="", tick_a1=" ").replace(
        "`A-01-Tete.ipynb`", "`A-1-Tete.ipynb`"
    )
    scope = cmat.parse_production_scope(doc)
    assert scope["signed"] == set()
    assert len(scope["unresolved"]) == 1
    assert "Alpha" in scope["unresolved"][0]


def test_la_strate_b_n_est_jamais_signee():
    scope = _scope(verdict_a="oui", verdict_b="oui")
    assert not any("Gamma" in p for p in scope["signed"])


def test_une_case_cochee_signe_ce_carnet_seul():
    scope = _scope(tick_a1="x")
    assert scope["signed"] == {"MyIA.AI.Notebooks/Alpha/A-01-Tete.ipynb"}


def test_un_homonyme_d_une_autre_serie_n_est_pas_signe():
    """Se rabattre sur le basename signerait les homonymes -- et les series de
    ce depot en regorgent.
    """
    scope = _scope(verdict_a="oui")
    assert cmat.production_is_signed(scope, "MyIA.AI.Notebooks/Autre/A-01-Tete.ipynb") is False


def test_les_separateurs_windows_sont_normalises():
    scope = _scope(verdict_a="oui")
    assert cmat.production_is_signed(scope, "MyIA.AI.Notebooks\\Alpha\\A-01-Tete.ipynb") is True


def test_l_organe_lit_le_document_et_passe_le_texte(tmp_path):
    """Ce qui parle au monde reste dans l'organe : c'est lui qui LIT le
    document de production ; le module ne fait que lire le TEXTE qu'on lui
    donne.
    """
    doc = tmp_path / "production-scope.md"
    doc.write_text(
        _DOC.format(verdict_a="oui", verdict_b="", tick_a1=" "), encoding="utf-8"
    )
    scope = gc._load_production_scope(doc)
    assert scope["signed"] == {
        "MyIA.AI.Notebooks/Alpha/A-01-Tete.ipynb",
        "MyIA.AI.Notebooks/Alpha/sub/A-02-Autre.ipynb",
    }
    assert scope["unresolved"] == []


def test_un_document_absent_ne_signe_rien(tmp_path):
    """Fail-CLOSED : le document absent ne leve pas et ne signe rien."""
    scope = gc._load_production_scope(tmp_path / "inexistant.md")
    assert scope["signed"] == set()
    assert scope["unresolved"] == []
