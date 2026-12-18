"""Tests du garde d'accord intervalle declare <-> intervalle affiche (#15592).

L'instance fondatrice est le defaut de #15156 : `hdi_prob=0.89` remplace par
`ci_prob=0.89` **sans `ci_kind`**, sans re-execution -- la source redescend
donc au defaut de la bibliotheque (`eti`) tandis que la sortie committée garde
des colonnes `hdi89_*`. Le test `test_instance_fondatrice_est_attrapee`
reconstruit cet etat, il ne le decrit pas.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "notebook_tools"))

from check_interval_kind_consistency import (  # noqa: E402
    DEBT,
    examine,
    declared_kinds,
    main,
    output_kinds,
    unproven_summary_hdi,
)


def _out(*cols: str) -> dict:
    """Sortie de cellule portant des noms de colonnes, comme un `az.summary`."""
    hdr = " ".join(cols)
    return {"output_type": "execute_result",
            "data": {"text/plain": [hdr + "\n0 1.0 2.0"]}}


def _nb(tmp: Path, cells: list[dict], name: str = "Nb.ipynb") -> Path:
    p = tmp / name
    p.write_text(json.dumps({"cells": cells, "nbformat": 4, "nbformat_minor": 5}),
                 encoding="utf-8")
    return p


def _code(src: str, *cols: str) -> dict:
    cell = {"cell_type": "code", "source": src.splitlines(keepends=True),
            "metadata": {}, "execution_count": 1, "outputs": []}
    if cols:
        cell["outputs"] = [_out(*cols)]
    return cell


# --- lecture des deux cotes -------------------------------------------------

def test_declared_kinds_lit_ci_kind_hdi():
    assert declared_kinds('az.summary(t, ci_prob=0.89, ci_kind="hdi")') == {"hdi"}


def test_declared_kinds_lit_le_legacy_hdi_prob():
    assert declared_kinds("az.summary(t, hdi_prob=0.89)") == {"hdi"}


def test_declared_kinds_ne_devine_rien_sans_declaration():
    """`ci_prob=` seul ne demande RIEN d'explicite : c'est le defaut de la
    bibliotheque qui tranche, et il est encode ailleurs."""
    assert declared_kinds("az.summary(t, ci_prob=0.89)") == set()
    assert declared_kinds("az.summary(t, var_names=['theta'])") == set()


def test_output_kinds_lit_les_colonnes():
    assert output_kinds(_code("x", "hdi89_lb", "hdi89_ub")) == {"hdi"}
    assert output_kinds(_code("x", "eti89_lb", "eti94_ub")) == {"eti"}
    assert output_kinds(_code("x", "mean", "sd")) == set()


# --- l'invariant -----------------------------------------------------------

def test_instance_fondatrice_est_attrapee(tmp_path: Path):
    """Reconstruit l'etat d'APRES #15156 et AVANT correctif : source sans
    `ci_kind` (donc `eti` par defaut), sortie committée restee en `hdi`."""
    nb = _nb(tmp_path, [
        _code('az.summary(trace_rho, var_names=["rho"], ci_prob=0.89)',
              "hdi89_lb", "hdi89_ub")])
    issues, counts = examine(nb)
    assert len(issues) == 1
    assert issues[0]["expected"] == "eti"
    assert issues[0]["shown"] == ["hdi"]
    assert issues[0]["basis"] == "library-default"
    assert counts["default"] == 1


def test_desaccord_inverse_source_hdi_sortie_eti(tmp_path: Path):
    nb = _nb(tmp_path, [
        _code('az.summary(t, ci_kind="hdi")', "eti89_lb", "eti89_ub")])
    issues, _ = examine(nb)
    assert len(issues) == 1
    assert issues[0]["expected"] == "hdi"
    assert issues[0]["basis"] == "explicit"


def test_accord_explicite_passe(tmp_path: Path):
    nb = _nb(tmp_path, [
        _code('az.summary(t, ci_prob=0.89, ci_kind="hdi")',
              "hdi89_lb", "hdi89_ub")])
    assert examine(nb) == ([], {"cells": 1, "explicit": 1, "default": 0,
                                "ambiguous": 0})


def test_accord_par_defaut_passe(tmp_path: Path):
    """Le cas le plus frequent du depot (16 des 18 cellules) : aucun argument
    d'intervalle, sortie `eti` -- le defaut de la bibliotheque, coherent."""
    nb = _nb(tmp_path, [_code("az.summary(t)", "eti89_lb", "eti89_ub")])
    issues, counts = examine(nb)
    assert issues == [] and counts["default"] == 1


def test_defaut_eti_avec_sortie_hdi_rougit(tmp_path: Path):
    nb = _nb(tmp_path, [_code("az.summary(t)", "hdi89_lb", "hdi89_ub")])
    issues, _ = examine(nb)
    assert len(issues) == 1 and issues[0]["expected"] == "eti"


# --- lecture par fonction a HDI (#31207) -----------------------------------
#
# Sous arviz_stats 1.1.0, `az.summary(..., ci_kind="hdi")` rend des quantiles a
# queues egales sous un nom de HDI : la forme honnete est `az.hdi`, dont le nom
# de fonction dit le type rendu. La lecture est monotone -- elle n'exige rien de
# plus et ne condamne aucune cellule qui passait par la lecture par defaut.

@pytest.mark.parametrize("appel", ["az.hdi(t, prob=0.89)", "az.hdi(t, 0.89)"])
def test_az_hdi_avec_colonnes_hdi_passe_en_explicite(tmp_path: Path, appel: str):
    nb = _nb(tmp_path, [
        _code(appel, "hdi89_lb", "hdi89_ub")])
    assert examine(nb) == ([], {"cells": 1, "explicit": 1, "default": 0,
                                "ambiguous": 0})


def test_az_hdi_avec_sortie_eti_garde_la_lecture_par_defaut(tmp_path: Path):
    """Frontiere de la lecture par fonction : elle exige une colonne HDI en
    sortie. Un HDI calcule a cote de colonnes ETI affichees ne condamne rien --
    la lecture par fonction ne peut rougir aucune cellule."""
    nb = _nb(tmp_path, [
        _code("az.hdi(t, prob=0.89)", "eti89_lb", "eti89_ub")])
    assert examine(nb) == ([], {"cells": 1, "explicit": 0, "default": 1,
                                "ambiguous": 0})


def test_az_hdi_sans_colonne_d_intervalle_n_est_pas_examinee(tmp_path: Path):
    """`az.hdi` rend un Dataset sans colonne `hdi<N>_(lb|ub)` : la cellule reste
    hors du denombrement, exactement comme avant."""
    nb = _nb(tmp_path, [_code("az.hdi(t, prob=0.89)")])
    assert examine(nb) == ([], {"cells": 0, "explicit": 0, "default": 0,
                                "ambiguous": 0})


def test_az_hdi_a_cote_d_un_resume_par_defaut_ne_rougit_pas(tmp_path: Path):
    """Motif courant : un resume par defaut (colonnes ETI) et un HDI calcule par
    `az.hdi` dans la meme cellule. La lecture par fonction exige une colonne HDI
    en sortie ; sans elle, la cellule garde la lecture par defaut, verte."""
    nb = _nb(tmp_path, [
        _code("az.summary(t)\naz.hdi(u, prob=0.89)", "eti89_lb", "eti89_ub")])
    issues, counts = examine(nb)
    assert issues == []
    assert counts == {"cells": 1, "explicit": 0, "default": 1, "ambiguous": 0}


def test_resume_par_defaut_et_hdi_independant_ne_valident_pas_colonne_hdi(tmp_path: Path):
    nb = _nb(tmp_path, [
        _code("az.summary(t)\naz.hdi(u, prob=0.89)", "hdi89_lb", "hdi89_ub")])
    issues, counts = examine(nb)
    assert len(issues) == 1
    assert issues[0]["expected"] == "eti"
    assert issues[0]["basis"] == "library-default"
    assert counts["default"] == 1


def test_az_hdi_a_cote_d_une_declaration_nommee_ne_prend_pas_la_main(
        tmp_path: Path):
    """Une cellule qui nomme son type garde cette declaration : la lecture par
    fonction ne s'applique qu'a une source qui n'en nomme aucun."""
    nb = _nb(tmp_path, [
        _code('az.summary(t, ci_kind="eti")\naz.hdi(u, prob=0.89)', "eti89_lb")])
    issues, counts = examine(nb)
    assert issues == []
    assert counts["explicit"] == 1 and counts["ambiguous"] == 0


def test_cellule_mixte_est_ecartee_pas_jugee(tmp_path: Path):
    """Une cellule qui demande explicitement les DEUX types est ambigue par
    construction : elle est denombrée, jamais condamnee."""
    nb = _nb(tmp_path, [
        _code('az.summary(t, ci_kind="hdi")\naz.plot_dist(t, ci_kind="eti")',
              "eti89_lb")])
    issues, counts = examine(nb)
    assert issues == []
    assert counts["ambiguous"] == 1 and counts["cells"] == 1


def test_cellule_sans_colonne_d_intervalle_est_ignoree(tmp_path: Path):
    nb = _nb(tmp_path, [_code('az.summary(t, ci_kind="hdi")', "mean", "sd")])
    issues, counts = examine(nb)
    assert issues == [] and counts["cells"] == 0


def test_notebook_illisible_ne_fait_pas_tomber_le_garde(tmp_path: Path):
    bad = tmp_path / "bad.ipynb"
    bad.write_text("{ pas du json", encoding="utf-8")
    issues, counts = examine(bad)
    assert issues == [] and counts.get("unreadable") == 1


# --- CLI -------------------------------------------------------------------

def test_main_arbre_sans_colonne_rend_0(tmp_path: Path, capsys):
    _nb(tmp_path, [_code("print(1)", "mean")])
    assert main(["--root", str(tmp_path)]) == 0
    assert "rien a verifier" in capsys.readouterr().out


def test_main_rougit_et_nomme_la_cellule(tmp_path: Path, capsys):
    _nb(tmp_path, [_code('az.summary(t, ci_prob=0.89)', "hdi89_lb")])
    assert main(["--root", str(tmp_path)]) == 1
    out = capsys.readouterr().out
    assert "cellule 0" in out and "ETI" in out and "HDI" in out


def test_json_shape(tmp_path: Path, capsys):
    _nb(tmp_path, [_code('az.summary(t, ci_prob=0.89)', "hdi89_lb")])
    assert main(["--root", str(tmp_path), "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["totals"]["cells"] == 1
    assert payload["issues"][0]["expected"] == "eti"


# --- verrou de baseline ----------------------------------------------------
#
# La portee du garde est l'arbre ENTIER et il est bloquant : ce n'est legitime
# que si la baseline est verte. Ces deux tests verrouillent la baseline sur les
# deux seuls notebooks du depot qui declarent explicitement un HDI. Si l'un
# d'eux rederive, le garde rougit -- et ce test dit lequel.

REAL = Path(__file__).resolve().parents[2] / "MyIA.AI.Notebooks" / "Probas"


@pytest.mark.parametrize("rel", [
    "DecisionTheory/DecPyMC/DecPyMC-02-Utility-Money-Python.ipynb",
    "DecisionTheory/Actuariat/Actuariat-03-Actuarial-Credibility-Python.ipynb",
])
def test_baseline_hdi_reelle_est_coherente(rel: str):
    nb = REAL / rel
    if not nb.exists():
        pytest.skip("notebook absent de cet arbre")
    issues, counts = examine(nb)
    assert issues == [], issues
    assert counts["explicit"] >= 1, (
        "le notebook ne declare plus de HDI explicite -- le verrou de "
        "baseline ne teste plus rien")


# --- provenance des valeurs : la version, pas le nom de colonne (#31207) ----
#
# Sous arviz_stats 1.1.0, `az.summary(..., ci_kind="hdi")` calcule un
# intervalle a queues egales et le NOMME `hdi<N>` : la source et la sortie
# s'accordent sur le nom alors que le contenu est faux. Le seul temoin lisible
# dans un notebook commite est la version imprimee par une de ses cellules.

def _version(v: str) -> dict:
    """Cellule qui imprime la version d'arviz, comme les carnets PyMC."""
    return _code("print(arviz.__version__)", "ArviZ version : " + v)


def _doc(nb: Path) -> dict:
    return json.loads(nb.read_text(encoding="utf-8"))


def test_instance_fondatrice_valeur_non_prouvee(tmp_path: Path):
    """Reconstruit l'etat d'Actuariat-03 cellule 13, il ne le decrit pas :
    `az.summary` demande un HDI, la sortie le nomme `hdi94_*`, et le notebook
    n'imprime nulle part la version qui a produit ces colonnes."""
    nb = _nb(tmp_path, [
        _code('az.summary(trace_theta, var_names=["theta"], ci_prob=0.94,\n'
              '           ci_kind="hdi")',
              "mean", "sd", "hdi94_lb", "hdi94_ub")])
    hits = unproven_summary_hdi(_doc(nb), "Nb.ipynb")
    assert len(hits) == 1
    assert hits[0]["cell"] == 0
    assert hits[0]["versions"] == []


@pytest.mark.parametrize("v", ["1.3.0", "1.4.2"])
def test_version_saine_imprimee_prouve_la_sortie(tmp_path: Path, v: str):
    nb = _nb(tmp_path, [
        _code("az.summary(t, ci_kind=\"hdi\")", "hdi89_lb", "hdi89_ub"),
        _version(v)])
    assert unproven_summary_hdi(_doc(nb), "Nb.ipynb") == []


def test_version_defaillante_imprimee_ne_prouve_rien(tmp_path: Path):
    """1.1.0 imprimee est un temoin -- mais un temoin contre le notebook."""
    nb = _nb(tmp_path, [
        _code("az.summary(t, ci_kind=\"hdi\")", "hdi89_lb", "hdi89_ub"),
        _version("1.1.0")])
    hits = unproven_summary_hdi(_doc(nb), "Nb.ipynb")
    assert len(hits) == 1 and hits[0]["versions"] == [(1, 1, 0)]


def test_la_version_la_plus_haute_tranche(tmp_path: Path):
    """Un notebook qui imprime les deux a ete re-execute au moins une fois
    sous la version saine : le temoin le plus haut suffit."""
    nb = _nb(tmp_path, [
        _code("az.summary(t, ci_kind=\"hdi\")", "hdi89_lb", "hdi89_ub"),
        _version("1.1.0"), _version("1.3.0")])
    assert unproven_summary_hdi(_doc(nb), "Nb.ipynb") == []


def test_hdi_par_az_hdi_n_est_pas_concerne(tmp_path: Path):
    """`az.hdi` rend un HDI par construction, quelle que soit la version : la
    regle ne vise que `az.summary`, seul chemin defaillant."""
    nb = _nb(tmp_path, [
        _code("az.hdi(t, prob=0.89)", "hdi89_lb", "hdi89_ub")])
    assert unproven_summary_hdi(_doc(nb), "Nb.ipynb") == []


def test_resume_sans_ci_kind_n_est_pas_concerne(tmp_path: Path):
    """Un resume qui n'annonce pas de HDI ne ment pas sur ce point : le
    premier controle le juge deja (sortie `eti` par defaut)."""
    nb = _nb(tmp_path, [_code("az.summary(t)", "eti89_lb", "eti89_ub")])
    assert unproven_summary_hdi(_doc(nb), "Nb.ipynb") == []


def test_cellule_qui_calcule_aussi_az_hdi_est_ecartee(tmp_path: Path):
    """Les colonnes ne sont alors plus attribuables au resume : le garde ne
    juge que ce qu'il peut attribuer."""
    nb = _nb(tmp_path, [
        _code('az.summary(t, ci_kind="hdi")\naz.hdi(u, prob=0.9)',
              "hdi89_lb", "hdi89_ub")])
    assert unproven_summary_hdi(_doc(nb), "Nb.ipynb") == []


# --- la dette nommee : comptee, jamais tue --------------------------------

def _summary_hdi_nb(tmp: Path, name: str = "Nb.ipynb") -> Path:
    return _nb(tmp, [_code("az.summary(t, ci_kind=\"hdi\")",
                           "hdi89_lb", "hdi89_ub")], name=name)


def test_une_dette_nommee_ne_rougit_pas_le_garde(tmp_path: Path,
                                                 monkeypatch, capsys):
    """C'est la condition du mode bloquant : la seule cellule fautive connue
    est declaree, donc `main` reste vert -- et elle est AFFICHEE, pas tue."""
    nb = _summary_hdi_nb(tmp_path)
    monkeypatch.setitem(DEBT, (nb.as_posix(), 0), "#31207 -- test")
    assert main(["--root", str(tmp_path)]) == 0
    out = capsys.readouterr().out
    assert "DETTE" in out and "#31207" in out


def test_une_dette_absente_rougit(tmp_path: Path):
    _summary_hdi_nb(tmp_path)
    assert main(["--root", str(tmp_path)]) == 1


def test_dette_perimee_est_signalee_sans_echouer(tmp_path: Path,
                                                 monkeypatch, capsys):
    """Une dette dont la cellule a ete corrigee est un nettoyage, pas une
    porte : le garde le dit et n'echoue pas."""
    _nb(tmp_path, [_code("az.summary(t)", "eti89_lb", "eti89_ub")])
    monkeypatch.setitem(DEBT, ("disparu.ipynb", 3), "#31207 -- test")
    assert main(["--root", str(tmp_path)]) == 0
    assert "PERIMEE" in capsys.readouterr().out


def test_json_expose_la_dette_et_la_peremption(tmp_path: Path,
                                               monkeypatch, capsys):
    _summary_hdi_nb(tmp_path)
    monkeypatch.setitem(DEBT, ("disparu.ipynb", 3), "#31207 -- test")
    assert main(["--root", str(tmp_path), "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["totals"]["hdi_summary"] == 1
    assert payload["issues"][0]["rule"] == "hdi-non-prouve"
    # On verifie l'appartenance, pas l'egalite de la liste : `DEBT` peut porter
    # d'autres dettes, perimees dans cet arbre temporaire.
    assert ["disparu.ipynb", 3] in payload["stale_debt"]


def test_resume_hdi_non_prouve_affiche_la_remede_de_la_regle(tmp_path: Path,
                                                              capsys):
    """Le remede imprime est celui qui tient sous `arviz_stats` 1.1.0 (#31207) :
    nommer `eti` ce que rend le resume, et calculer le HDI cite par `az.hdi`."""
    _summary_hdi_nb(tmp_path)
    assert main(["--root", str(tmp_path)]) == 1
    out = capsys.readouterr().out
    assert "cellule 0" in out
    assert "Demander \"eti\" a `az.summary`" in out and "az.hdi" in out

# --- verrou : la dette d'Actuariat-03 est payee ------------------------------

ACTUARIAT_03 = (REAL / "DecisionTheory" / "Actuariat"
                / "Actuariat-03-Actuarial-Credibility-Python.ipynb")


def test_actuariat_03_ne_porte_plus_de_resume_hdi_sans_preuve():
    """Jusqu'a sa correction (#31207), la cellule 13 d'Actuariat-03 demandait un
    HDI a `az.summary` sous arviz_stats 1.1.0 : la dette nommee la couvrait, et
    ce verrou exigeait qu'elle y corresponde. Elle demande depuis "eti". Le
    verrou est inverse : un resume HDI sans preuve qui reapparait dans ce carnet
    est NU -- il ne doit plus trouver de dette a son nom."""
    if not ACTUARIAT_03.exists():
        pytest.skip("notebook absent de cet arbre")
    shown = ACTUARIAT_03.relative_to(REAL.parents[1]).as_posix()
    assert unproven_summary_hdi(_doc(ACTUARIAT_03), shown) == []
    assert not [k for k in DEBT if k[0] == shown]

