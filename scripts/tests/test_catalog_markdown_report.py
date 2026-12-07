#!/usr/bin/env python3
"""Tests de la couche de RENDU de la page de catalogue (#26364, T7).

`scripts/ci/catalog_markdown_report.py` porte ce qui se REND dans la page
Markdown du catalogue : l'ordre des entrees, des series et des
sous-series, les compteurs publies, l'echappement Markdown, l'encodage du
lien et la mention `(missing)`. Ce module ne parle a PERSONNE -- ni
disque, ni reseau, ni horloge, ni journal -- et ses tests le montrent sur
l'ARBRE SYNTAXTIQUE.

Ce que ces tests prouvent :
  * le module ne parle a personne (imports et appels interdits) ;
  * l'organe APPELLE le module -- il ne se rend plus sur place ;
  * l'ordre de la page est deterministe, stable et independant de
    l'appelant ;
  * les caracteres sensibles sont echappes et le lien est encode ;
  * une cible absente reste visible et signalee ;
  * les compteurs publies sont ceux des entrees recues.

Run: python -m pytest scripts/tests/test_catalog_markdown_report.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import catalog_markdown_report as cmr  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "catalog_markdown_report.py"
ORGAN_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "generate_catalog.py"

NOTEBOOKS = "MyIA.AI.Notebooks"
SERIES = ("GenAI", "Search", "ML")


def _entree(path: str, **kw) -> dict:
    """Une entree de catalogue, complete comme celles que l'organe produit."""
    e = {
        "path": path,
        "title": path.rsplit("/", 1)[-1].replace(".ipynb", ""),
        "serie": path.split("/")[0] if "/" in path else "",
        "sous_serie": path.split("/")[1] if path.count("/") > 1 else "",
        "kernel": "Python 3",
        "technology": "Python",
        "status": "READY",
        "maturity": "BETA",
        "duree_estimee": "15min",
        "owner_logique": "po-2023",
        "difficulte": "D2",
        "recherche": "R2",
        "requires_api": False,
        "requires_gpu": False,
        "requires_cloud": False,
        "requires_wsl": False,
        "executable_locally": True,
    }
    e.update(kw)
    return e


def _rendre(
    entrees,
    presents=(),
    series_order=SERIES,
    technology_lines=(),
) -> str:
    """La page rendue par le module pur, pour ces entrees et ces cibles."""
    return cmr.render_markdown_report(
        entrees,
        technology_lines=list(technology_lines),
        existing_links={f"{NOTEBOOKS}/{p}" for p in presents},
        series_order=list(series_order),
        notebooks_dir_name=NOTEBOOKS,
    )


# --- 1. le module ne parle a personne ---------------------------------------


def test_le_module_de_rendu_ne_parle_a_ni_reseau_ni_horloge_ni_journal():
    """Un module de rendu pur n'importe ni le reseau, ni l'horloge, ni le
    systeme de fichiers, et n'appelle ni le journal ni la sortie : c'est ce
    qui permet de le tester hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
    docstring du module parle de disque et d'horloge pour dire ce que le
    module ne fait PAS, et un tri par motif la confondrait avec un appel
    reel.

    Seule exception, explicite : `urllib.parse`, l'encodeur d'URL. Il
    encode une chaine, il n'ouvre aucune connexion -- c'est
    `urllib.request` qui serait interdit.
    """
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    modules_interdits = {
        "time", "subprocess", "socket", "datetime", "os", "sys", "shutil",
        "pathlib", "logging", "requests", "http", "ftplib", "smtplib",
        "asyncio", "multiprocessing", "tempfile", "glob", "io", "csv",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de rendu n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            if module.split(".")[0] == "urllib":
                assert module == "urllib.parse", (
                    f"le module de rendu n'importe que urllib.parse, pas {module}"
                )
            else:
                assert module.split(".")[0] not in modules_interdits, (
                    f"le module de rendu n'importe pas {module}"
                )
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "run", "Popen", "system", "exists",
        "iterdir", "glob", "mkdir", "unlink", "stat", "is_file", "is_dir",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de rendu n'appelle pas {nom}()"
            )


def test_le_module_de_rendu_ne_tient_aucun_etat_global_mutable():
    """Un etat global mutable rendrait le module dependent de l'ordre de ses
    appels : deux rendus successifs ne rendraient pas la meme chose."""
    mutables = [
        nom for nom, valeur in vars(cmr).items()
        if not nom.startswith("__") and isinstance(valeur, (dict, list, set))
    ]
    assert mutables == [], f"le module tient un etat global mutable : {mutables}"


def test_l_organe_appelle_le_module_de_rendu():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe rend encore la page sur place -- il
    rapporterait alors une page differente de celle que le module produit.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import catalog_markdown_report as catalog_md" in source
    assert "catalog_md.render_markdown_report(" in source


def test_l_organe_ne_rend_plus_la_page_lui_meme():
    """Les decisions extraites ne sont PLUS dans l'organe : sans cela la
    copie pourrait diverger de l'original, et le cliquet de taille
    (`scripts/ci/script_size_ceilings.json`) ne bornerait plus rien."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for nom in (
        "_md_escape_cell", "_md_href", "_serie_buckets", "_serie_order",
        "truncate_at_word",
    ):
        assert f"def {nom}" not in source, f"l'organe definit encore {nom}"


def test_l_organe_garde_la_consultation_du_disque():
    """Ce qui parle au disque reste dans l'organe : le module pur ne
    regarde pas si la cible d'un lien existe, il recoit la liste des
    cibles presentes."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "catalog_md.notebook_rel_link(" in source
    assert ".exists()" in source


# --- 2. l'echappement des cellules ------------------------------------------


def test_le_barre_verticale_est_echappee():
    """La barre verticale casserait la cellule du tableau."""
    assert cmr.md_escape_cell("a | b") == "a \\| b"


def test_le_backtick_est_echappe():
    assert cmr.md_escape_cell("a `b`") == "a \\`b\\`"


def test_les_crochets_sont_echappes():
    assert cmr.md_escape_cell("a [b] c") == "a \\[b\\] c"


def test_la_contre_oblique_est_echappee_avant_les_autres():
    """La contre-oblique est echappee EN PREMIER : sinon elle contrefait
    les autres echappements."""
    assert cmr.md_escape_cell("a\\|b") == "a\\\\\\|b"


def test_une_cellule_sans_caractere_sensible_reste_intacte():
    assert cmr.md_escape_cell("Duree estimee : 15min") == "Duree estimee : 15min"


# --- 3. l'encodage du lien ----------------------------------------------------


def test_le_lien_percent_encode_espaces_et_accents():
    """Un espace dans l'URL casse le lien a la premiere espace : le chemin
    est encode."""
    assert cmr.md_href("Search/Nb été (fr).ipynb") == (
        "Search/Nb%20%C3%A9t%C3%A9%20%28fr%29.ipynb"
    )


def test_le_ampersand_reste_litteral():
    """`&` est un sous-delimiteur legal ; Quarto ne decode pas `%26`, et
    l'encoder a casse les liens `Data&Features` au rendu (#15490)."""
    assert cmr.md_href("ML/Data&Features.ipynb") == "ML/Data&Features.ipynb"
    assert "%26" not in cmr.md_href("ML/Data&Features.ipynb")


def test_la_barre_oblique_reste_litterale():
    assert cmr.md_href("ML/ML.Net/nb.ipynb") == "ML/ML.Net/nb.ipynb"


# --- 4. la troncature ---------------------------------------------------------


def test_un_titre_court_reste_intact():
    assert cmr.truncate_at_word("Titre court", 50) == "Titre court"


def test_un_titre_long_est_coupe_sur_un_mot():
    texte = "a " * 40
    coupe = cmr.truncate_at_word(texte, 50)
    assert coupe.endswith("…")
    assert len(coupe) <= 51
    assert not coupe[:-1].endswith(" ")


def test_un_mot_sans_ESPACE_est_coupe_au_caractere():
    assert cmr.truncate_at_word("M" * 70, 50) == "M" * 50 + "…"


# --- 5. l'ordre de la page ----------------------------------------------------


def test_les_entrees_sont_triees_par_chemin():
    entrees = [_entree("ML/nb-c.ipynb"), _entree("ML/nb-a.ipynb")]
    page = _rendre(entrees)
    assert page.index("nb-a.ipynb") < page.index("nb-c.ipynb")


def test_le_tri_est_stable():
    """Deux entrees de meme chemin gardent l'ordre de l'appelant : c'est le
    tri qui est stable, pas un ordre cache."""
    entrees = [
        _entree("ML/nb-a.ipynb", title="premier"),
        _entree("ML/nb-a.ipynb", title="second"),
    ]
    page = _rendre(entrees)
    assert page.index("premier") < page.index("second")


def test_une_entree_sans_chemin_vient_en_premier():
    entrees = [_entree("ML/nb-a.ipynb"), _entree("", serie="ML")]
    page = _rendre(entrees)
    assert page.index("*(missing)*") < page.index("nb-a.ipynb")


def test_les_series_publiees_viennent_en_premier():
    entrees = [_entree("ZebraSerie/nb-z.ipynb"), _entree("Search/nb-s.ipynb")]
    page = _rendre(entrees, series_order=("Search",))
    assert page.index("### Search") < page.index("### ZebraSerie")


def test_une_serie_absente_de_l_ordre_reste_rendue():
    """Une serie hors de l'ordre de publication ne doit pas disparaitre de
    la page (#15490) : elle passe apres les series publiees."""
    entrees = [_entree("ZebraSerie/nb-z.ipynb")]
    page = _rendre(entrees, series_order=("Search",))
    assert "### ZebraSerie (1 notebooks)" in page


def test_les_buckets_portent_le_chemin_complet():
    """Le bucket est le chemin COMPLET de sous-serie : chaque niveau de
    l'arbre reste visible jusqu'au carnet (#24994)."""
    entrees = [_entree("TestSerie/A/B/C/nb.ipynb", serie="TestSerie",
                       sous_serie_path="A/B/C")]
    page = _rendre(entrees, series_order=("TestSerie",))
    assert "#### A/B/C (1)" in page
    assert "#### A (" not in page


def test_le_bucket_racine_vient_en_premier():
    entrees = [
        _entree("Search/Part1/nb-a.ipynb", sous_serie="Part1"),
        _entree("Search/nb-root.ipynb"),
    ]
    page = _rendre(entrees)
    assert page.index("#### Racine (1)") < page.index("#### Part1 (1)")


def test_les_buckets_sont_classes_sans_tenir_compte_de_la_casse():
    entrees = [
        _entree("Search/b/nb.ipynb", sous_serie="b"),
        _entree("Search/A/nb.ipynb", sous_serie="A"),
    ]
    page = _rendre(entrees)
    assert page.index("#### A (1)") < page.index("#### b (1)")


# --- 6. le nom du carnet ------------------------------------------------------


def test_le_nom_du_carnet_est_le_dernier_composant():
    assert cmr.notebook_basename("Search/Part1/nb-a.ipynb") == "nb-a.ipynb"


def test_un_composant_point_ne_compte_pas():
    """La regle est celle de `pathlib` : un composant `.` ne porte pas de
    nom de fichier."""
    assert cmr.notebook_basename("Search/./nb-a.ipynb") == "nb-a.ipynb"
    assert cmr.notebook_basename("Search/Part1/") == "Part1"


# --- 7. le lien et la cible manquante -----------------------------------------


def test_le_lien_est_presque_si_la_cible_existe():
    page = _rendre([_entree("ML/nb-a.ipynb")], presents=("ML/nb-a.ipynb",))
    assert (
        "[nb-a.ipynb](MyIA.AI.Notebooks/ML/nb-a.ipynb)" in page
    )
    assert "*(missing)*" not in page


def test_une_cible_absente_rend_le_nom_avec_la_mention_manquante():
    """Un lien vers une cible absente casserait la page rendue : le nom
    reste visible et l'absence est signalee."""
    page = _rendre([_entree("ML/ghost.ipynb")])
    assert "ghost.ipynb *(missing)*" in page
    assert "](MyIA.AI.Notebooks/ML/ghost.ipynb)" not in page


def test_une_entree_sans_chemin_rend_la_mention_manquante():
    page = _rendre([_entree("", serie="ML")])
    assert "*(missing)*" in page


def test_le_prefixe_du_lien_vient_du_dossier_des_carnets():
    """Les chemins d'entree sont relatifs au dossier des carnets, l'artefact
    Markdown vit a la racine du depot : le lien porte le prefixe."""
    lien = cmr.notebook_rel_link("ML/nb-a.ipynb", NOTEBOOKS)
    assert lien == "MyIA.AI.Notebooks/ML/nb-a.ipynb"


def test_une_entree_sans_chemin_n_a_pas_de_lien():
    assert cmr.notebook_rel_link("", NOTEBOOKS) == ""


# --- 8. les compteurs publies -------------------------------------------------


def test_les_statuts_sont_comptes_et_publies():
    entrees = [
        _entree("ML/nb-a.ipynb", status="READY"),
        _entree("ML/nb-b.ipynb", status="NO_CODE"),
        _entree("ML/nb-c.ipynb", status="SOME_FUTURE_STATUS"),
    ]
    page = _rendre(entrees)
    assert "- **READY**: 1" in page
    assert "- **NO_CODE**: 1" in page
    # Une valeur future ne disparait pas dans une liste fermee.
    assert "- **SOME_FUTURE_STATUS**: 1" in page


def test_les_maturites_sont_comptes_et_publies():
    entrees = [
        _entree("ML/nb-a.ipynb", maturity="DRAFT"),
        _entree("ML/nb-b.ipynb", maturity="FINAL"),
    ]
    page = _rendre(entrees)
    assert "- **DRAFT**: 1" in page
    assert "- **FINAL**: 1" in page


def test_une_entree_sans_maturite_porte_le_repli():
    """Le repli est `UNKNOWN`, comme avant l'extraction."""
    entrees = [_entree("ML/nb-a.ipynb")]
    del entrees[0]["maturity"]
    page = _rendre(entrees)
    assert "- **UNKNOWN**: 1" in page


def test_les_exigences_sont_comptees():
    entrees = [
        _entree("ML/nb-a.ipynb", requires_api=True),
        _entree("ML/nb-b.ipynb", requires_gpu=True),
        _entree("ML/nb-c.ipynb", requires_cloud=True),
        _entree("ML/nb-d.ipynb", requires_wsl=True),
        _entree("ML/nb-e.ipynb", executable_locally=False),
    ]
    page = _rendre(entrees)
    assert "- **API**: 1 notebooks" in page
    assert "- **GPU**: 1 notebooks" in page
    assert "- **Cloud**: 1 notebooks" in page
    assert "- **WSL**: 1 notebooks" in page
    assert "- **Local**: 4 notebooks" in page


def test_le_catalogue_vide_rend_la_page():
    """Un catalogue vide rend une page lisible, pas une page cassee."""
    page = _rendre([])
    assert "Total notebooks: 0" in page
    assert "| **TOTAL** | | **0** |" in page


def test_les_sommes_du_tableau_agregat_reconcilient_le_total():
    """Chaque ligne du tableau agrege est un bucket disjoint : leur somme
    vaut le total general."""
    import re as _re

    entrees = [
        _entree("Search/Part1/nb-a.ipynb", sous_serie="Part1"),
        _entree("Search/nb-root.ipynb"),
        _entree("ML/nb-c.ipynb", status="NO_CODE"),
        _entree("ML/nb-d.ipynb", status="BROKEN"),
    ]
    page = _rendre(entrees)
    lignes = _re.findall(r"^\| (\S.+) \| (\S.+) \| (\d+) \|$", page, _re.M)
    assert lignes, "le tableau agrege manque"
    assert sum(int(n) for _, _, n in lignes) == len(entrees) == 4
    assert "| **TOTAL** | | **4** |" in page


def test_les_lignes_de_technologie_recoivent_leur_place():
    """La section « Technology Summary » est rendue par un autre module pur :
    le module de rendu decide de sa PLACE, pas de son contenu."""
    page = _rendre(
        [_entree("ML/nb-a.ipynb")],
        technology_lines=["", "## Technology Summary", "", "- **Python**: 1"],
    )
    assert "## Technology Summary" in page
    assert page.index("## Status Summary") < page.index("## Technology Summary")
    assert page.index("## Technology Summary") < page.index("## Maturity Summary")


def test_la_page_ne_contient_pas_d_horodatage():
    """Deux generations au meme SHA sont identiques : aucun horodatage ne
    doit survivre dans la page."""
    entrees = [_entree("ML/nb-a.ipynb")]
    assert _rendre(entrees) == _rendre(entrees)
    assert "Generated:" not in _rendre(entrees)


def test_la_page_d_un_carnet_est_fixe():
    """La page d'un carnet unique, au caractere pres : c'est l'ancre du
    contrat de rendu."""
    entrees = [_entree(
        "Search/Part1-Foundations/nb-a.ipynb",
        title="Fondations de la recherche",
        serie="Search",
        sous_serie="Part1-Foundations",
        owner_logique="po-2025",
    )]
    attendu = (
        "---\n"
        "pagetitle: \"CoursIA Notebook Catalog\"\n"
        "---\n"
        "\n"
        "<style>\n"
        "/* Wide catalog tables scroll inside the page -- never widen the page (#15490). */\n"
        "#quarto-document-content table { display: block; overflow-x: auto; }\n"
        "</style>\n"
        "\n"
        "# CoursIA Notebook Catalog\n"
        "\n"
        "Total notebooks: 1\n"
        "\n"
        "## Status Summary\n"
        "\n"
        "- **READY**: 1\n"
        "- **TOTAL**: 1\n"
        "\n"
        "## Technology Summary\n"
        "\n"
        "- **Python**: 1\n"
        "- **TOTAL**: 1\n"
        "\n"
        "## Maturity Summary\n"
        "\n"
        "- **BETA**: 1\n"
        "- **TOTAL**: 1\n"
        "\n"
        "## Series / Sub-series Totals\n"
        "\n"
        "| Series | Sub-series | Notebooks |\n"
        "|--------|-----------|-----------|\n"
        "| Search | Part1-Foundations | 1 |\n"
        "| **TOTAL** | | **1** |\n"
        "\n"
        "## By Series\n"
        "\n"
        "### Search (1 notebooks) — READY:1 | BETA:1\n"
        "\n"
        "#### Part1-Foundations (1)\n"
        "\n"
        "| # | Notebook | Title | Kernel | Status | Maturity | Difficulté | Recherche "
        "| Duration | Owner |\n"
        "|---|----------|-------|--------|--------|----------|------------|----------|----------"
        "|-------|\n"
        "| 1 | [nb-a.ipynb](MyIA.AI.Notebooks/Search/Part1-Foundations/nb-a.ipynb) "
        "| Fondations de la recherche | Python 3 | READY | BETA | D2 | R2 | 15min "
        "| po-2025 |\n"
        "\n"
        "\n"
        "## Requirements\n"
        "\n"
        "- **API**: 0 notebooks\n"
        "- **GPU**: 0 notebooks\n"
        "- **Cloud**: 0 notebooks\n"
        "- **WSL**: 0 notebooks\n"
        "- **Local**: 1 notebooks"
    )
    page = _rendre(
        entrees,
        presents=("Search/Part1-Foundations/nb-a.ipynb",),
        technology_lines=[
            "", "## Technology Summary", "", "- **Python**: 1", "- **TOTAL**: 1",
        ],
    )
    assert page == attendu


# --- 9. le contrat d'erreur ---------------------------------------------------


def test_une_entree_sans_statut_fait_echouer_la_page():
    """`status` est un champ OBLIGATOIRE : son absence fait echouer la page,
    des deux cotes. L'extraction ne peut pas rendre la page plus tolérante
    qu'avant."""
    with pytest.raises(KeyError):
        _rendre([{"path": "ML/nb-a.ipynb", "title": "t", "serie": "ML",
                   "kernel": "k"}])


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
