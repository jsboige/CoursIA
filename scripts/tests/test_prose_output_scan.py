"""Tests de la couche de lecture pure `prose_output_scan.py` (#26364, T7).

Le module est la partie PURE de l'organe
`scripts/notebook_tools/check_prose_output_numbers.py` : il recoit un carnet
deja charge et rend les nombres, les citations et les spans gouvernes. Ces
tests eprouvent le module SEUL -- ni git, ni disque, ni kernel -- et
verifient aussitot que le module ne fait aucun effet de bord : ni lecture, ni
ecriture, ni reseau, ni horloge, ni journal.

Les scenarios reprennent les classes mesurees du stock (cas fondateur ICT-38,
HTML riche .NET Interactive, bloc invisible, arXiv nu, DOI nu, span gouverne,
valeur declaree, largeur derivee) : la coupe ne doit changer aucun verdict.
"""
from __future__ import annotations

import ast
import sys
from decimal import Decimal
from pathlib import Path

_MODULE_DIR = Path(__file__).resolve().parents[1] / "notebook_tools"
if str(_MODULE_DIR) not in sys.path:
    sys.path.insert(0, str(_MODULE_DIR))

import prose_output_scan as scan  # noqa: E402

_MODULE_PATH = _MODULE_DIR / "prose_output_scan.py"


def _d(raw: str) -> Decimal:
    return Decimal(raw.replace(",", "."))


def _nb(md_cells, outputs=(), html_outputs=()):
    """Carnet jouet : cellules markdown puis cellules code aux sorties donnees."""
    cellules = [{"cell_type": "markdown", "source": [c]} for c in md_cells]
    for sortie in outputs:
        cellules.append({
            "cell_type": "code",
            "source": ["x = 1"],
            "outputs": [{"output_type": "stream", "text": [sortie]}],
        })
    for html in html_outputs:
        cellules.append({
            "cell_type": "code",
            "source": ["x = 1"],
            "outputs": [{
                "output_type": "display_data",
                "data": {"text/html": [html]},
            }],
        })
    return {"cells": cellules}


def _valeurs(nb) -> list[str]:
    return [f.value for f in scan.analyze_notebook(nb, "t.ipynb").findings]


# --- Nombres : extraction et normalisation ------------------------------------


def test_extract_numbers_lit_les_decimales_fr_et_en():
    tokens = scan.extract_numbers("exactitude 0,2109 puis 0.2109")
    assert [t.raw for t in tokens] == ["0,2109", "0.2109"]
    assert all(t.value == _d("0.2109") for t in tokens)
    assert all(t.decimals == 4 for t in tokens)


def test_espace_ordinaire_nest_pas_un_separateur_de_milliers():
    """« F1 0.217 » (ICT-35, mesure) : deux tokens, pas 10.217."""
    tokens = scan.extract_numbers("F1 0.217")
    assert [t.value for t in tokens] == [_d("1"), _d("0.217")]


def test_la_famille_insecable_est_un_separateur_de_milliers():
    """NBSP, fine et fine insecable : « 1 234,567 » donne 1234.567."""
    for espace in ("\u00a0", "\u202f", "\u2009", "\u2006"):
        tokens = scan.extract_numbers("1" + espace + "234,567")
        assert [t.value for t in tokens] == [_d("1234.567")], espace


def test_le_signe_moins_typographique_est_normalise():
    tokens = scan.extract_numbers("\u22120.002")
    assert [t.value for t in tokens] == [_d("-0.002")]


# --- Cote sorties -------------------------------------------------------------


def test_output_numbers_lit_le_stream():
    nb = _nb([], ["suivi du donneur : 0.0859"])
    assert [t.value for t in scan.output_numbers(nb)] == [_d("0.0859")]


def test_output_numbers_lit_le_text_plain_d_un_execute_result():
    nb = {
        "cells": [{
            "cell_type": "code",
            "source": ["loss"],
            "outputs": [{
                "output_type": "execute_result",
                "data": {"text/plain": ["tensor(0.3210)"]},
            }],
        }]
    }
    assert [t.value for t in scan.output_numbers(nb)] == [_d("0.3210")]


def test_output_numbers_lit_le_text_markdown():
    """display(Markdown(...)) : la mesure vit dans text/markdown (App-18)."""
    nb = {
        "cells": [{
            "cell_type": "code",
            "source": ["display(Markdown(...))"],
            "outputs": [{
                "output_type": "display_data",
                "data": {
                    "text/markdown": ["best = **0.758**"],
                    "text/plain": ["<IPython.core.display.Markdown object>"],
                },
            }],
        }]
    }
    assert [t.value for t in scan.output_numbers(nb)] == [_d("0.758")]


def test_output_numbers_depouille_le_html_riche():
    """Tables .NET Interactive : la valeur vit dans le texte des balises."""
    nb = _nb([], [], ['<table><tr><td><pre>0.8785</pre></td></tr></table>'])
    assert [t.value for t in scan.output_numbers(nb)] == [_d("0.8785")]


def test_output_numbers_retire_les_blocs_invisibles():
    """Un nombre qui ne vit QUE dans un <style>/<script> n'est pas rendu."""
    nb = _nb([], [], [
        '<style>.dial { value: 0.912 }</style>'
        '<table><tr><td><pre>0.8785</pre></td></tr></table>',
    ])
    valeurs = [t.value for t in scan.output_numbers(nb)]
    assert _d("0.8785") in valeurs
    assert _d("0.912") not in valeurs


def test_output_numbers_ignore_les_cellules_markdown():
    nb = {
        "cells": [
            {"cell_type": "markdown", "source": ["## Lecture : 0.0742"]},
            {"cell_type": "code", "source": ["x"], "outputs": []},
        ]
    }
    assert scan.output_numbers(nb) == []


# --- Correspondance numerique -------------------------------------------------


def test_citation_matches_egalite_exacte():
    assert scan.citation_matches(
        scan.NumToken(_d("0.2109"), 4, "0.2109"),
        scan.extract_numbers("sham : 0.2109"),
    )


def test_citation_matches_arrondi_et_troncature():
    """« 0.0859 » matche une sortie plus precise 0.0859375."""
    assert scan.citation_matches(
        scan.NumToken(_d("0.0859"), 4, "0.0859"),
        scan.extract_numbers("follow_donor : 0.0859375"),
    )
    """« 0.0546 » est la troncature de 0.0546875, pas son arrondi."""
    assert scan.citation_matches(
        scan.NumToken(_d("0.0546"), 4, "0.0546"),
        scan.extract_numbers("random_target : 0.0546875"),
    )


def test_citation_matches_refuse_le_sens_inverse():
    """« 1.99923 » vs « 1.9992 » : refuse, l'extension de prefixe masquerait
    le defaut fondateur (0.1953 matchait par prefixe 0.195 d'une autre
    quantite)."""
    assert not scan.citation_matches(
        scan.NumToken(_d("1.99923"), 5, "1.99923"),
        scan.extract_numbers("ratio : 1.9992"),
    )
    assert not scan.citation_matches(
        scan.NumToken(_d("0.0742"), 4, "0.0742"),
        scan.extract_numbers("x : 0.0859"),
    )


def test_citation_matches_magnitude_et_signe():
    """« ±0.002 » correspond a la sortie signee « +-0.002 » (2.11-Regul.)."""
    pool = scan.extract_numbers("elasticnet suit lasso a +-0.002 pres")
    assert scan.citation_matches(
        scan.NumToken(_d("0.002"), 3, "0.002"), pool, magnitude=True)
    assert not scan.citation_matches(
        scan.NumToken(_d("0.003"), 3, "0.003"), pool, magnitude=True)
    assert not scan.citation_matches(
        scan.NumToken(_d("0.002"), 3, "0.002"), pool)


# --- Perimetre : cellules de lecture ------------------------------------------


def test_lecture_cells_reconnait_l_entete_de_lecture():
    nb = {
        "cells": [
            {"cell_type": "markdown", "source": ["## Enonce"]},
            {"cell_type": "markdown", "source": ["## Lecture du resultat"]},
            {"cell_type": "code", "source": ["x"], "outputs": []},
        ]
    }
    assert scan.lecture_cells(nb) == {1}


def test_lecture_cells_inclut_la_continuation_sans_entete():
    nb = {
        "cells": [
            {"cell_type": "markdown", "source": ["## Lecture"]},
            {"cell_type": "markdown", "source": ["continuation"]},
        ]
    }
    assert scan.lecture_cells(nb) == {0, 1}


def test_lecture_cells_ferme_le_bloc_a_la_section_suivante():
    nb = {
        "cells": [
            {"cell_type": "markdown", "source": ["## Lecture"]},
            {"cell_type": "markdown", "source": ["### Ce que ca veut dire"]},
            {"cell_type": "markdown", "source": ["## Exercices"]},
        ]
    }
    assert scan.lecture_cells(nb) == {0, 1}


def test_lecture_cells_ignore_les_cellules_code():
    nb = {
        "cells": [
            {"cell_type": "markdown", "source": ["## Lecture"]},
            {"cell_type": "code", "source": ["x"], "outputs": []},
        ]
    }
    assert scan.lecture_cells(nb) == {0}


# --- Spans gouvernes ----------------------------------------------------------


def test_quoted_governed_spans_ne_couvre_que_le_nombre_gouverne():
    """« l'article rapporte 0.0742, notre run rend 0.0859 » : le span porte
    0.0742, PAS la ligne entiere (sonde Hermes #27233, faux negatif 1)."""
    ligne = "l'article rapporte 0.0742, notre run rend 0.0859"
    spans = scan._quoted_governed_spans(ligne)
    assert len(spans) == 1
    debut, fin = spans[0]
    assert ligne[debut:fin] == "0.0742"


def test_quoted_governed_spans_ne_cible_rien_sans_mot_cle():
    assert scan._quoted_governed_spans("notre run rend 0.0859") == []


# --- Analyse complete ---------------------------------------------------------


def test_cas_fondateur_ict38_tire():
    """La prose cite 0.0742/0.1953, la sortie committee rend 0.0859/0.2109."""
    nb = _nb(
        ["## Lecture -- resultat : 0.0742 contre 0.1953"],
        ["suivi du donneur : 0.0859\nsham : 0.2109"],
    )
    assert sorted(_valeurs(nb)) == ["0.0742", "0.1953"]


def test_postfix_ict38_est_silencieux():
    """Meme cellule re-alignee sur la sortie committee : zero finding."""
    nb = _nb(
        ["## Lecture -- resultat : 0.0859 contre 0.2109"],
        ["suivi du donneur : 0.0859\nsham : 0.2109"],
    )
    assert _valeurs(nb) == []


def test_analyze_notebook_compte_les_citations_verifiees():
    """Sonde Hermes #27233 : le mot-cle bibliographique n'exempte QUE le
    nombre qu'il gouverne -- la reprise de 0.0742 comme « notre lecture »
    reste verifiee, comptee et signalee."""
    nb = _nb(
        ["## Lecture : l'article rapporte 0.0742, notre run rend 0.0859 "
         "et 0.0742 reste notre lecture"],
        ["suivi du donneur : 0.0859"],
    )
    resultat = scan.analyze_notebook(nb, "t.ipynb")
    assert resultat.citations_checked == 2
    assert [f.value for f in resultat.findings] == ["0.0742"]


def test_analyze_notebook_rend_le_plus_proche_en_sortie():
    nb = _nb(["## Lecture : 0.0742"], ["suivi du donneur : 0.0859"])
    finding = scan.analyze_notebook(nb, "t.ipynb").findings[0]
    assert finding.nearest == "0.0859"
    assert finding.file == "t.ipynb"
    assert finding.cell_index == 0
    assert finding.line_no == 0


def test_les_exemptions_restent_appliquees():
    """Backticks, liens, DOI nu, arXiv nu, annees et derivee fractionnaire."""
    cas = [
        # backticks : identifiant de code, pas une mesure
        (["## Conclusion : le seuil \u00600.7500\u0060 interne"], ["x : 0.2109"]),
        # annees et compteurs
        (["## Bilan : depuis 2019, 47 carnets, exactitude 0.9999"], ["acc: 0.9999"]),
        # derivee fractionnaire inline
        (["## Lecture : colle a 0.0547 (1/16 = 0.0625)"], ["random_target : 0.0547"]),
        # arXiv nu : identifiant, pas une mesure
        (["## A retenir : Ataraxos (arXiv 2511.07312)"], ["F1 : 0.4872"]),
        # DOI nu : identifiant, pas une mesure
        (["## A retenir : DOI 10.1111/j.1540-6261.1952.tb01525.x"], ["sharpe: 0.3201"]),
    ]
    for md_cells, sorties in cas:
        assert _valeurs(_nb(md_cells, sorties)) == [], md_cells


def test_une_mesure_voisine_d_un_identifiant_reste_signalee():
    """L'identifiant est exempt, la mesure voisine ne l'est pas."""
    nb = _nb(
        ["## A retenir : Ataraxos (arXiv 2511.07312) tient un F1 de 0.5556"],
        ["F1 : 0.4872"],
    )
    assert _valeurs(nb) == ["0.5556"]


def test_la_largeur_derivee_de_deux_bornes_reste_signalee():
    """Classe 2 (#28523) : 0.810 = 0.588 - (-0.222), les bornes sont sorties,
    la largeur nulle part."""
    nb = _nb(
        ["## Lecture 5 : largeur 0.810 pour l'intervalle [-0.222, 0.588]"],
        ["borne basse : -0.222\nborne haute : 0.588"],
    )
    assert _valeurs(nb) == ["0.810"]


def test_le_html_riche_ancre_la_citation():
    nb = _nb(
        ["### Lecture : R2 de 0,878 a 0,894 d'un fold a l'autre"],
        [],
        ['<table><tr><td><pre>0.8785</pre></td></tr>'
         '<tr><td><pre>0.8944</pre></td></tr></table>'],
    )
    assert _valeurs(nb) == []


# --- Purete du module ---------------------------------------------------------


def _imports_du_module() -> set[str]:
    arbre = ast.parse(_MODULE_PATH.read_text(encoding="utf-8"))
    modules: set[str] = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                modules.add(alias.name.split(".")[0])
        elif isinstance(noeud, ast.ImportFrom) and noeud.level == 0 and noeud.module:
            modules.add(noeud.module.split(".")[0])
    return modules


def test_le_module_ne_fait_aucun_effet_de_bord():
    """Ni reseau, ni disque, ni horloge, ni journal : le module lit ce qu'on
    lui donne et rend des nombres."""
    interdits = {
        "os", "io", "pathlib", "shutil", "tempfile", "subprocess", "socket",
        "urllib", "http", "requests", "time", "datetime", "random", "logging",
        "pickle", "sqlite3", "csv",
    }
    assert not (_imports_du_module() & interdits)


def test_le_module_nouvre_aucun_fichier_n_imet_aucune_sortie():
    """Pas d'appel a open() ni a print() : la couche rend des valeurs, elle
    n'ecrit rien et ne parle pas."""
    arbre = ast.parse(_MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = getattr(noeud.func, "id", None)
            assert nom not in {"open", "print"}, nom


def test_les_fonctions_de_lecture_sont_bien_reexportees_par_l_organe():
    """La surface publique de l'organe ne bouge pas : le module de lecture
    sort de l'organe, ses noms restent importables depuis l'organe."""
    sys.path.insert(0, str(_MODULE_DIR))
    import check_prose_output_numbers as organe

    for nom in (
        "analyze_notebook",
        "citation_matches",
        "extract_numbers",
        "lecture_cells",
        "output_numbers",
        "NumToken",
        "Finding",
        "NotebookResult",
    ):
        assert hasattr(organe, nom), nom
    assert organe.analyze_notebook is scan.analyze_notebook
