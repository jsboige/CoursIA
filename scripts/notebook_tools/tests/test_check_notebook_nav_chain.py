"""Tests for scripts/notebook_tools/check_notebook_nav_chain.py — nav-chain reachability guard.

Why this test file exists
-------------------------
`check_notebook_navlinks.py` verifie que chaque cible de lien **existe** (404).
Il ne verifie pas que la chaine de navigation **atteint** chaque notebook : les
deux proprietes divergent exactement sur un notebook **insere** dont les voisins
pointent encore l'un vers l'autre. `12b` n'a alors aucun lien entrant, tous les
liens resolvent, le garde 404 est vert, et le notebook est inatteignable. C'est
la classe qui a laisse passer `QC-Py-12b`/`QC-Py-23c` (#17093), et qui est
**vivante** ailleurs dans le depot (`Sudoku-12b`, mesure du 2026-09-21).

Sept clusters :
  1. TestLooksNav — les TROIS portees du marqueur (lien / ligne / cellule) et
     les NON-aretes volontaires (prose, « voir aussi », parite de jumeaux).
     Chaque cas porte la mesure qui l'a fait adopter (cf le module).
  2. TestNavEdges — extraction : .ipynb seuls, cible existante seule, dedup,
     markdown seulement.
  3. TestBuildGraph — inbound/outbound/series + arete hors du set ignoree.
  4. TestAnalyse — les quatre jugements : chaine saine, notebook insere (la
     classe fondeuse), ilot detache, chaine bouclee, dossier non navigable.
  5. TestBaselineIO — ecriture/lecture deterministe, absent, JSON corrompu.
  6. TestMainModes — exit codes, --check NEW, --baseline.
  7. TestSeriesFilterRegression — l'epingle du bug « Path compare a une chaine »,
     qui rendait `--family` **silencieusement vide** (0 serie jugee, rc=0).
  8. TestSeriesChain — le mode « chaine d'une serie » : la DIRECTION du
     parcours (item 5 de #20381). Controle positif (chaine conforme = silence),
     marche sans barre, « precedent » qui saute une marche, « suivant » qui
     vise ailleurs, jumeau qui n'est pas une marche, mention de prose qui
     n'est pas une arete, tableau ambigu, codes de sortie.
"""
import json
import sys
from pathlib import Path

import pytest

# import du module sous test (depuis le dossier parent)
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_notebook_nav_chain as cnc  # noqa: E402


def _nb(cells):
    """Notebook synthetique minimal (type, source) par cellule."""
    return {
        "cells": [{"cell_type": t, "source": s, "metadata": {}} for (t, s) in cells],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }


def _write(path: Path, cells):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(_nb(cells)), encoding="utf-8")
    return path


@pytest.fixture(autouse=True)
def _isolate_baseline(tmp_path, monkeypatch):
    """REPO_ROOT et BASELINE_PATH rediriges : jamais le depot reel en test.

    `_rel()` lit `REPO_ROOT` au moment de l'appel, donc le monkeypatch suffit et
    permet des chemins synthetiques sous tmp_path.
    """
    monkeypatch.setattr(cnc, "REPO_ROOT", tmp_path)
    # NOTEBOOKS_ROOT est calcule a l'import : `--family` fait un
    # `relative_to(NOTEBOOKS_ROOT)` sur les chemins du tmp_path, donc le
    # rederiger aussi, sinon ValueError au lieu d'un test.
    monkeypatch.setattr(cnc, "NOTEBOOKS_ROOT", tmp_path / "MyIA.AI.Notebooks")
    monkeypatch.setattr(cnc, "BASELINE_PATH", tmp_path / "baseline.json")
    # La provenance (#22121) interroge git depuis REPO_ROOT : le faux depot de
    # tmp_path n'en est pas un, donc toute commande echoue et `--baseline`
    # refuserait d'ecrire (rc=3). Ce fichier suppose un depot en regle ; les cas
    # de refus sont couverts par
    # scripts/tests/test_notebook_tools_check_notebook_nav_chain.py.
    sha = "0" * 40

    def _fake_git_output(*args):
        if args in (("rev-parse", "HEAD"), ("rev-parse", "origin/main")):
            return sha
        if args == ("rev-parse", "--abbrev-ref", "HEAD"):
            return "main"
        if args == ("status", "--porcelain"):
            return ""
        if args and args[0] == "rev-list":
            return "0"
        return None

    monkeypatch.setattr(cnc, "_git_output", _fake_git_output)
    return tmp_path


# ---------------------------------------------------------------- 1. portees

class TestLooksNav:
    """Les trois portees, et les non-aretes. Chaque cas vient d'une mesure."""

    def test_keyword_in_link_text(self):
        # Cas majoritaire : [Suivant >>](13-foo.ipynb)
        assert cnc._looks_nav("Suivant >>", "13-foo.ipynb", "x", False)

    def test_keyword_in_link_text_accented(self):
        assert cnc._looks_nav("Précédent", "12-foo.ipynb", "", False)

    def test_arrow_in_link_text(self):
        # MGS-07c : `[← MGS-7b LandscapeMultidim](...) · [MGS-8 ... →](...)`
        assert cnc._looks_nav("← MGS-7b LandscapeMultidim", "x.ipynb", "", False)
        assert cnc._looks_nav("MGS-8 LandscapeExplorer →", "y.ipynb", "", False)

    def test_marker_on_the_LINE_outside_the_link(self):
        # MGS-10 : `**Série MGS** | Précédent : [MGS-9 - Relief Everest](...)`
        # Le mot est hors du lien, et le texte du lien est le TITRE du voisin.
        line = "**Série MetaGeneticSharp** | Précédent : [MGS-9 - Relief Everest](MGS-09-x.ipynb) | [↑ Série MGS](README.md)"
        assert cnc._looks_nav("MGS-9 - Relief Everest", "MGS-09-x.ipynb", line, False)

    def test_marker_in_the_CELL_not_the_line(self):
        # Sudoku-06 : le bloc est une TABLE sous un titre, donc marqueur et liens
        # sont sur DEUX lignes. Portee ligne = faux orphelin mesure.
        assert cnc._looks_nav("Sudoku-05-PSO", "Sudoku-05-PSO-CSharp.ipynb", "table row", True)

    def test_prose_filename_in_backticks_is_not_an_edge(self):
        # GameTheory-24b : `Suite du banc toy \`GameTheory-18c-Humour-Banc-Python.ipynb\``
        assert not cnc._looks_nav("GameTheory-18c-Humour-Banc-Python.ipynb",
                                  "GameTheory-18c-Humour-Banc-Python.ipynb",
                                  "Suite du banc toy `GameTheory-18c-Humour-Banc-Python.ipynb`", False)

    def test_see_also_bullet_is_not_an_edge(self):
        # GameTheory-15 : liste « voir aussi » titree.
        line = "- [GameTheory-16 (Choix social / Mechanism Design)](GameTheory-16-MechanismDesign-CSharp.ipynb) : agregation"
        assert not cnc._looks_nav("GameTheory-16 (Choix social / Mechanism Design)",
                                  "GameTheory-16-MechanismDesign-CSharp.ipynb", line, False)

    def test_twin_parity_link_is_not_an_edge(self):
        # Search-03c : `| ↔ Python | [Search-03c — LDS (Python)](...) |` — parite
        # de jumeaux, pas chaine de navigation.
        line = "| ↔ Python | [Search-03c — LDS (Python)](../../../MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03c-LimitedDiscrepancySearch-Python.ipynb) | jumeau |"
        assert not cnc._looks_nav("Search-03c — LDS (Python)",
                                  "../../../MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch/Search-03c-LimitedDiscrepancySearch-Python.ipynb", line, False)

    def test_weak_words_are_not_line_markers(self):
        # `index`/`prec`/`préc` sont exclus du scan de LIGNE (trop frequents en
        # prose) meme s'ils restent valides dans le texte du lien.
        assert not cnc._looks_nav("X", "x.ipynb", "l'index de la liste", False)
        assert not cnc._looks_nav("X", "x.ipynb", "plus precisement", False)


# ------------------------------------------------------------- 2. extraction

class TestNavEdges:
    def test_extracts_only_ipynb_targets(self, tmp_path):
        a = _write(tmp_path / "s" / "a.ipynb", [("markdown", "[Suivant](b.ipynb)\n[Index](R.md)")])
        _write(tmp_path / "s" / "b.ipynb", [("markdown", "x")])
        _write(tmp_path / "s" / "R.md", [("markdown", "x")])
        assert cnc.nav_edges(a) == [(tmp_path / "s" / "b.ipynb").resolve()]

    def test_missing_target_is_not_a_node(self, tmp_path):
        # Un 404 est le metier de check_notebook_navlinks.py, pas une arete.
        a = _write(tmp_path / "s" / "a.ipynb", [("markdown", "[Suivant](absent.ipynb)")])
        assert cnc.nav_edges(a) == []

    def test_code_cells_are_ignored(self, tmp_path):
        a = _write(tmp_path / "s" / "a.ipynb", [("code", "[Suivant](b.ipynb)")])
        _write(tmp_path / "s" / "b.ipynb", [("markdown", "x")])
        assert cnc.nav_edges(a) == []

    def test_dedup_and_source_as_string(self, tmp_path):
        a = _write(tmp_path / "s" / "a.ipynb",
                   [("markdown", "[Suivant](b.ipynb) [Suivant](b.ipynb)")])
        _write(tmp_path / "s" / "b.ipynb", [("markdown", "x")])
        assert len(cnc.nav_edges(a)) == 1

    def test_unreadable_notebook_yields_no_edge(self, tmp_path):
        p = tmp_path / "s" / "bad.ipynb"
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("{ not json", encoding="utf-8")
        assert cnc.nav_edges(p) == []


# ---------------------------------------------------------------- 3. graphe

class TestBuildGraph:
    def test_inbound_outbound_and_series(self, tmp_path):
        a = _write(tmp_path / "s" / "a.ipynb", [("markdown", "[Suivant](b.ipynb)")])
        b = _write(tmp_path / "s" / "b.ipynb", [("markdown", "rien")])
        inbound, outbound, series = cnc.build_graph([a, b])
        assert outbound[a] == [b.resolve()]
        assert inbound[b.resolve()] == {a.resolve()}
        assert a.resolve() not in inbound
        assert len(series[a.parent]) == 2

    def test_edge_outside_the_node_set_is_ignored(self, tmp_path):
        a = _write(tmp_path / "s" / "a.ipynb", [("markdown", "[Suivant](b.ipynb)")])
        _write(tmp_path / "s" / "b.ipynb", [("markdown", "x")])
        inbound, outbound, _ = cnc.build_graph([a])  # b hors du set
        assert outbound[a] == []
        assert inbound == {}


# --------------------------------------------------------------- 4. analyse

def _chain(tmp_path, ids, links):
    """Cree une serie : `ids` = noms, `links` = {src: [dst, ...]}."""
    base = tmp_path / "MyIA.AI.Notebooks" / "Serie"
    paths = {}
    for i in ids:
        cells = [("markdown", "\n".join(f"[Suivant]({d}.ipynb)" for d in links.get(i, [])))]
        paths[i] = _write(base / f"{i}.ipynb", cells)
    return base, paths


class TestAnalyse:
    def test_healthy_single_entry_chain(self, tmp_path):
        # 01 -> 02 -> 03 : une seule entree, tout atteignable -> aucun finding.
        _, p = _chain(tmp_path, ["01", "02", "03"], {"01": ["02"], "02": ["03"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        assert r["findings"] == []
        assert r["series"][0]["entries"] == ["MyIA.AI.Notebooks/Serie/01.ipynb"]
        assert r["series"][0]["entry_predecessors"] == []

    def test_inserted_notebook_is_flagged(self, tmp_path):
        # LA CLASSE FONDATRICE (#17093 / QC-Py-12b) : 02b insere entre 02 et 03,
        # mais 02 pointe encore 03 et 03 pointe encore 02 -> 02b sans lien entrant.
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        flagged = [f["notebook"] for f in r["findings"] if f["kind"] == "orphan_entry"]
        assert "MyIA.AI.Notebooks/Serie/02b.ipynb" in flagged
        assert r["series"][0]["entry_predecessors"] == []
        assert "MyIA.AI.Notebooks/Serie/01.ipynb" in flagged  # 2 entrees -> les deux

    def test_inserted_notebook_absent_once_linked_in(self, tmp_path):
        # L'ETAT CIBLE (le fix de #17277) : 02 -> 02b -> 03. Plus aucun finding.
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["02b"], "02b": ["03"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        assert cnc.analyse(inbound, outbound, series)["findings"] == []

    def test_detached_island_head_is_an_orphan_entry(self, tmp_path):
        # 01 -> 02, et 07 -> 08 : 07 est une 2e entree (rien ne mene a lui).
        # 08, lui, est ATTEIGNABLE depuis l'entree 07 : il ne doit PAS etre
        # classe `unreachable`. Seule la tete de l'ilot est orpheline.
        _, p = _chain(tmp_path, ["01", "02", "07", "08"], {"01": ["02"], "07": ["08"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        kinds = {(f["kind"], f["notebook"].split("/")[-1]) for f in r["findings"]}
        assert ("orphan_entry", "07.ipynb") in kinds
        assert not any(k == "unreachable" for k, _ in kinds)

    def test_detached_mutual_cycle_stays_red_as_independent_chain(self, tmp_path):
        # 01 -> 02, et un cycle detache 07 <-> 08 : les deux ont un lien entrant
        # (donc aucune entree), et aucune entree ne les atteint.
        # #17625 : une composante mutualisee est JUGE navigable depuis son
        # depart (07 et 08 ne sont plus « unreachable »), mais la deconnection
        # reste RAPPORTEE -- un ilot oublie et la forme QC-Py sont isomorphes
        # vus des liens, le garde ne peut pas les departager : il signale.
        _, p = _chain(tmp_path, ["01", "02", "07", "08"],
                      {"01": ["02"], "07": ["08"], "08": ["07"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        kinds = {(f["kind"], f["notebook"].split("/")[-1]) for f in r["findings"]}
        assert ("independent_chain", "Serie") in kinds  # jamais silencieux
        assert not any(k == "unreachable" for k, _ in kinds)
        assert not any(k == "orphan_entry" for k, _ in kinds)

    def test_mutual_arc_with_side_entries_qcpy_shape(self, tmp_path):
        # LA FORME FONDATRICE de l'angle mort (#17625, QC-Py) : arc principal
        # mutualise 01<->02<->03 (01 recoit le Precedent de 02 -> plus une
        # « entree ») + deux entrees laterales sans lien entrant. Avant le fix :
        # les 3 de l'arc etaient « unreachable ». Apres : l'arc est couvert par
        # son depart de chaine ; restent les entrees laterales (orphan_entry,
        # signal reel) et la deconnection (independent_chain).
        _, p = _chain(tmp_path, ["C1", "D1", "01", "02", "03"],
                      {"01": ["02"], "02": ["01", "03"], "03": ["02"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        kinds = {(f["kind"], f["notebook"].split("/")[-1]) for f in r["findings"]}
        assert not any(k == "unreachable" for k, _ in kinds)  # l'arc est couvert
        assert ("independent_chain", "Serie") in kinds
        assert ("orphan_entry", "C1.ipynb") in kinds
        assert ("orphan_entry", "D1.ipynb") in kinds

    def test_mutual_subchain_hanging_off_entry_is_quiet(self, tmp_path):
        # Sous-chaine mutualisee RATTACHEE a la chaine principale : 01 -> 02,
        # 02 <-> 03. Le depart de chaine 03 est atteint depuis l'entree 01 ->
        # ni unreachable ni independent_chain : serie saine.
        _, p = _chain(tmp_path, ["01", "02", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        assert r["findings"] == []
        assert r["series"][0]["chain_starts"] == 1  # 03, rattache -> silencieux

    def test_wrapped_chain_is_judged_not_excluded(self, tmp_path):
        # 01 -> 02 -> 03 -> 01 : AUCUNE entree. Convention legitime (le « suivant »
        # du dernier pointe le premier) : la serie est jugee, pas ecartee.
        _, p = _chain(tmp_path, ["01", "02", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["01"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        assert r["findings"] == []
        assert len(r["wrapped"]) == 1
        assert r["series"][0]["wrapped"] is True
        assert r["series"][0]["entry_predecessors"] == []

    def test_directory_without_internal_edge_is_not_judged(self, tmp_path):
        # Dossier de recherche : aucun lien de nav interne -> hors scope, COMPTE.
        _, p = _chain(tmp_path, ["r1", "r2"], {})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        assert r["findings"] == []
        assert r["not_judged"][0]["reason"] == "no_internal_nav_edge"

    def test_single_notebook_series_is_not_judged(self, tmp_path):
        _, p = _chain(tmp_path, ["solo"], {})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        assert r["findings"] == []
        assert r["not_judged"][0]["reason"] == "series_single_notebook"

    def test_findings_are_sorted_for_baseline_stability(self, tmp_path):
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        f = cnc.analyse(inbound, outbound, series)["findings"]
        assert f == sorted(f, key=lambda x: (x["kind"], x["notebook"]))


# ------------------------------- 4b. vue intra-serie du statut d'entree (#19076)

def _serie(tmp_path, name, ids, links):
    """Comme `_chain`, mais la serie porte un NOM choisi : indispensable pour
    poser deux series distinctes dans le meme graphe (le cas fondateur est un
    lien INTER-series)."""
    base = tmp_path / "MyIA.AI.Notebooks" / name
    paths = {}
    for i in ids:
        # Une cible nue (`02`) recoit `.ipynb` ; une cible deja nommee
        # (`../Serie/07.ipynb`) est prise telle quelle -- c'est ce qui permet le
        # lien INTER-series du cas fondateur.
        targets = [d if d.endswith(".ipynb") else f"{d}.ipynb"
                   for d in links.get(i, [])]
        cells = [("markdown", "\n".join(f"[Suivant]({d})" for d in targets))]
        paths[i] = _write(base / f"{i}.ipynb", cells)
    return base, paths


class TestExternallyAnchored:
    """Option (a) de l'arbitrage #19076 (coordinateur, 2026-10-11,
    c.6114582529) : le statut d'entree se perd seulement par un lien entrant
    INTRA-serie. Un lien venu d'une AUTRE serie (ancre externe, cas fondateur
    07-Aspire) ne reclasse PLUS le carnet `unreachable` -- il reste ENTREE de
    sa serie. La reachability reste globale.

    Ces tests pinent les deux moities du comportement, parce qu'une seule
    des deux serait un demi-fix :
      - le VERDICT (option a) : le carnet ancre de l'exterieur reste
        `orphan_entry` quand sa serie a plusieurs entrees, jamais
        `unreachable` -- le reclassement de l'option b (PR #19075) est
        abandonne ;
      - la DIVERGENCE reste rapportee (`externally_anchored` + ses sources) :
        l'ancre externe est une information de lecture, pas un classement.
    """

    SERIE = "MyIA.AI.Notebooks/Serie"
    AUTRE = "MyIA.AI.Notebooks/Autre"

    def _report(self, tmp_path, external_link):
        """Serie {01 -> 02, 07} ; `external_link` ajoute Autre/Ext-1 -> Serie/07."""
        _, p = _serie(tmp_path, "Serie", ["01", "02", "07"], {"01": ["02"]})
        nodes = list(p.values())
        if external_link:
            _, q = _serie(tmp_path, "Autre", ["Ext-1"],
                          {"Ext-1": ["../Serie/07.ipynb"]})
            nodes += list(q.values())
        inbound, outbound, series = cnc.build_graph(nodes)
        r = cnc.analyse(inbound, outbound, series)
        return next(s for s in r["series"] if s["series"] == self.SERIE), r["findings"]

    def test_without_external_link_07_is_an_orphan_entry(self, tmp_path):
        # Etat AVANT : 01 -> 02, et 07 sans aucun lien entrant.
        rec, findings = self._report(tmp_path, external_link=False)
        kinds = {(f["kind"], f["notebook"]) for f in findings}
        assert ("orphan_entry", f"{self.SERIE}/07.ipynb") in kinds
        assert not any(k == "unreachable" for k, _ in kinds)
        assert rec["externally_anchored"] == []

    def test_founder_shape_keeps_entry_and_reports_the_anchor(self, tmp_path):
        # Option (a) (#19076, c.6114582529) : le lien inter-series ne fait
        # PLUS perdre a 07 son statut d'entree. Il reste `orphan_entry`
        # (la serie a plusieurs entrees : 01 et 07), jamais `unreachable`.
        rec, findings = self._report(tmp_path, external_link=True)
        kinds = {(f["kind"], f["notebook"]) for f in findings}
        assert not any(k == "unreachable" for k, _ in kinds), (
            "une ancre externe ne reclasse plus un carnet unreachable "
            "(option a de l'arbitrage #19076)"
        )
        assert ("orphan_entry", f"{self.SERIE}/07.ipynb") in kinds
        assert ("orphan_entry", f"{self.SERIE}/01.ipynb") in kinds
        # ...et l'ancre externe reste nommee, avec sa source.
        assert rec["externally_anchored"] == [{
            "notebook": f"{self.SERIE}/07.ipynb",
            "sources": [f"{self.AUTRE}/Ext-1.ipynb"],
        }]

    def test_intra_series_inbound_disqualifies_from_the_view(self, tmp_path):
        # 02 recoit un lien INTRA-serie (01) ET un lien externe : il n'est pas
        # « entree de sa serie privee de ce statut », il est simplement atteint.
        _, p = _serie(tmp_path, "Serie", ["01", "02", "03"], {"01": ["02"], "02": ["03"]})
        _, q = _serie(tmp_path, "Autre", ["Ext-1"], {"Ext-1": ["../Serie/02.ipynb"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()) + list(q.values()))
        r = cnc.analyse(inbound, outbound, series)
        rec = next(s for s in r["series"] if s["series"] == self.SERIE)
        assert rec["externally_anchored"] == []

    def test_the_view_never_reaches_findings_or_baseline_keys(self, tmp_path):
        # Garde structurelle : si `externally_anchored` fuyait dans `findings`,
        # le depot entier prendrait d'un coup un NEW finding par carnet ancre
        # de l'exterieur, et le baseline passerait de « connu » a « a realigner »
        # a chaque lien INTER-series nouveau. Le champ est un RAPPORT, pas un
        # verdict : c'est la propriete que ce test tient.
        rec, findings = self._report(tmp_path, external_link=True)
        assert rec["externally_anchored"], "controle positif : la vue doit etre non vide ici"
        assert not any("externally_anchored" in f for f in findings)
        keys = cnc._finding_keys({"findings": findings})
        assert not any(k[0] == "externally_anchored" for k in keys)


# -------------------------------------------------------------- 5. baseline

class TestBaselineIO:
    def test_write_then_load_roundtrip(self, tmp_path):
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        cnc._write_baseline(r)
        assert cnc._load_baseline() == cnc._finding_keys(r)

    def test_write_is_deterministic(self, tmp_path):
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        inbound, outbound, series = cnc.build_graph(list(p.values()))
        r = cnc.analyse(inbound, outbound, series)
        cnc._write_baseline(r)
        first = json.loads(cnc.BASELINE_PATH.read_text(encoding="utf-8"))
        cnc._write_baseline(r)
        second = json.loads(cnc.BASELINE_PATH.read_text(encoding="utf-8"))
        # La provenance (#22121) porte `written_at`, seule valeur qui ne peut pas
        # etre reproduite : deux ecritures separees par une seconde different par
        # ce champ et par lui seul. Le reste est byte-identique.
        assert isinstance(first["provenance"].pop("written_at"), str)
        assert isinstance(second["provenance"].pop("written_at"), str)
        assert first == second

    def test_missing_baseline_is_empty(self):
        assert cnc._load_baseline() == set()

    def test_corrupted_baseline_is_empty(self):
        cnc.BASELINE_PATH.parent.mkdir(parents=True, exist_ok=True)
        cnc.BASELINE_PATH.write_text("{ pas du json", encoding="utf-8")
        assert cnc._load_baseline() == set()


# ------------------------------------------------------------------ 6. main

class TestMainModes:
    def _patch_iter(self, monkeypatch, paths):
        monkeypatch.setattr(cnc, "_iter_notebooks", lambda *a, **k: list(paths))

    def test_exit_1_on_findings_exit_0_when_healthy(self, tmp_path, monkeypatch):
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        self._patch_iter(monkeypatch, p.values())
        assert cnc.main([]) == 1
        _, p2 = _chain(tmp_path / "h", ["01", "02"], {"01": ["02"]})
        self._patch_iter(monkeypatch, p2.values())
        assert cnc.main(["--quiet"]) == 0

    def test_check_flags_only_new_findings(self, tmp_path, monkeypatch):
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        self._patch_iter(monkeypatch, p.values())
        assert cnc.main(["--baseline", "--quiet"]) == 0
        assert cnc.main(["--check", "--quiet"]) == 0
        # on casse une arete de plus -> un finding NEW
        _write(tmp_path / "MyIA.AI.Notebooks" / "Serie" / "04.ipynb",
               [("markdown", "rien")])
        self._patch_iter(monkeypatch, list(p.values()) +
                         [tmp_path / "MyIA.AI.Notebooks" / "Serie" / "04.ipynb"])
        assert cnc.main(["--check", "--quiet"]) == 1

    def test_unknown_notebook_is_exit_2(self, tmp_path, monkeypatch):
        self._patch_iter(monkeypatch, [])
        assert cnc.main([str(tmp_path / "nope.ipynb")]) == 2

    @pytest.mark.parametrize("barre", [
        "Précédente : [Deux](02.ipynb)", "[Previous: Two](02.ipynb)",
        "PREV. [Two](02.ipynb)", "[← Deux](02.ipynb)",
    ])
    def test_unique_entry_with_predecessor_is_advisory(self, tmp_path, monkeypatch, capsys, barre):
        directory, paths = _chain(tmp_path, ["01", "02", "03"], {"01": ["02"], "02": ["01"]})
        other = _write(directory.parent / "Autre" / "04.ipynb", [])
        self._patch_iter(monkeypatch, [*paths.values(), other])
        _write(paths["03"], [("markdown", f"{barre}\n{barre}\n"
                                          "[Voir aussi](01.ipynb)\n"
                                          "[Précédent](../Autre/04.ipynb)")])
        assert cnc.main(["--json"]) == 0
        report = json.loads(capsys.readouterr().out)
        entry = "MyIA.AI.Notebooks/Serie/03.ipynb"
        previous = "MyIA.AI.Notebooks/Serie/02.ipynb"
        assert report["series"][0]["entries"] == [entry]
        assert report["series"][0]["entry_predecessors"] == [previous]
        assert report["total_findings"] == 0
        assert cnc.main([]) == 0
        assert any(entry in line and previous in line for line in capsys.readouterr().out.splitlines())
        assert cnc.main(["--check", "--quiet"]) == 0

    @pytest.mark.parametrize("reference", [
        "[Voir aussi](02.ipynb)", "[Version C#](02.ipynb)", "[Précédent](../Autre/04.ipynb)",
        "[Preview the example](02.ipynb)", "Preview: [Two](02.ipynb)",
        "[Previously measured result](02.ipynb)",
    ])
    def test_unique_entry_requires_a_directional_internal_link(self, tmp_path, reference):
        directory, paths = _chain(tmp_path, ["01", "02", "03"], {"01": ["02"], "02": ["01"]})
        other = _write(directory.parent / "Autre" / "04.ipynb", [])
        _write(paths["03"], [("markdown", reference)])
        report = cnc.analyse(*cnc.build_graph([*paths.values(), other]))
        assert report["series"][0]["entries"] == ["MyIA.AI.Notebooks/Serie/03.ipynb"]
        assert report["series"][0]["entry_predecessors"] == []

    def test_json_output_shape(self, tmp_path, monkeypatch, capsys):
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        self._patch_iter(monkeypatch, p.values())
        cnc.main(["--json"])
        out = json.loads(capsys.readouterr().out)
        assert out["total_findings"] == len(out["findings"]) > 0
        assert set(out) >= {"findings", "wrapped", "not_judged", "series", "scanned"}


# ------------------------------------------------- 7. epingle de regression

class TestSeriesFilterRegression:
    """Le filtre de serie comparait des `Path` a des chaines repo-relatives.

    Consequence mesuree : `--family Sudoku` rendait « 0 serie jugee », **rc=0** —
    un vert silencieux, le pire des verts, sur un rapport vide. Pin : le filtre
    doit selectionner la serie ET le rapport doit rester non vide.
    """

    def test_family_filter_selects_the_series(self, tmp_path, monkeypatch):
        _, p = _chain(tmp_path, ["01", "02", "02b", "03"],
                      {"01": ["02"], "02": ["03"], "03": ["02"]})
        monkeypatch.setattr(cnc, "_iter_notebooks", lambda *a, **k: list(p.values()))
        out = json.loads(_capture(cnc.main, ["--family", "Serie", "--json"]))
        assert out["total_findings"] > 0
        assert len(out["series"]) == 1

    def test_unknown_family_is_exit_2(self, tmp_path, monkeypatch):
        _, p = _chain(tmp_path, ["01", "02"], {"01": ["02"]})
        monkeypatch.setattr(cnc, "_iter_notebooks", lambda *a, **k: list(p.values()))
        assert cnc.main(["--family", "Inexistante", "--quiet"]) == 2


def _capture(fn, argv):
    """Capture stdout de `fn(argv)` (les tests de filtre en ont besoin)."""
    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        fn(argv)
    return buf.getvalue()


# ------------------------------------------------------- 8. chaine de serie

def _barre(prev=None, nxt=None, index=True):
    """Barre de navigation canonique : `<< A | Index | B >>`."""
    parts = []
    if prev:
        parts.append(f"[<< {prev}]({prev}.ipynb)")
    if index:
        parts.append("[Index](README.md)")
    if nxt:
        parts.append(f"[{nxt} >>]({nxt}.ipynb)")
    return "**Navigation** : " + " | ".join(parts)


def _serie_chaine(tmp_path, noms, barres=None, tables=None, cellules=None):
    """Serie synthetique + son README (qui declare l'ordre de lecture).

    `noms`   : noms des marches, dans l'ordre de lecture.
    `barres` : {nom: texte de la cellule} ; defaut = barre canonique.
    `tables` : [(caption, [lignes de tableau])] ; defaut = une table « Parcours ».
    `cellules`: {nom: [cellules]} qui REMPLACENT la cellule de nav (defaut 1).
    """
    d = tmp_path / "MyIA.AI.Notebooks" / "Serie"
    d.mkdir(parents=True, exist_ok=True)
    for i, nom in enumerate(noms):
        prev = noms[i - 1] if i > 0 else None
        nxt = noms[i + 1] if i + 1 < len(noms) else None
        if nom in (barres or {}):
            cells = [("markdown", barres[nom])]
        elif nom in (cellules or {}):
            cells = cellules[nom]
        else:
            cells = [("markdown", f"# {nom}\n\n{_barre(prev, nxt)}\n")]
        _write(d / f"{nom}.ipynb", cells)
    if tables is None:
        tables = [("Parcours",
                   [f"| {i + 1:02d} | [{n}]({n}.ipynb) | contenu |" for i, n in enumerate(noms)])]
    body = ["# Serie", ""]
    for caption, lines in tables:
        body += [f"## {caption}", "", "| # | Carnet | Contenu |", "|---|---|---|"]
        body += lines
        body.append("")
    readme = d / "README.md"
    readme.write_text("\n".join(body), encoding="utf-8")
    return d, readme


class TestSeriesChain:
    """Mode « chaine d'une serie » : la DIRECTION du parcours (item 5 de #20381).

    Le garde 404 et le graphe d'atteignable ne disent pas si une barre pointe
    vers l'avant ou vers l'arriere de l'escalier : c'est la classe de la
    reserve NanoClaw sur #20374 (six carnets de l'escalier Dynamics sans
    barre, un carnet dont le « precedent » sautait une marche). Chaque cas
    porte la classe qu'il ferme.
    """

    def test_chaine_conforme_aucun_finding(self, tmp_path):
        """Controle positif : une barre canonique sur chaque marche = silence."""
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02", "S-03"])
        report, rc, errors = cnc.run_series_chain([str(readme)])
        assert errors == []
        assert rc == 0
        assert report["findings"] == []
        assert len(report["chains"][0]["steps"]) == 3

    def test_table_depuis_un_sous_dossier(self, tmp_path):
        dossier, readme = _serie_chaine(tmp_path, ["S-01", "S-02"])
        enfant = dossier / "examens"
        enfant.mkdir()
        table = (
            "| Étape | Carnets |\n|---|---|\n"
            "| 1 | [Premier](../S-01.ipynb) · [Jumeau](../S-01-CSharp.ipynb) |\n"
            "| 2 | [Second](../S-02.ipynb) |\n"
        )
        index = enfant / readme.name
        index.write_text(table, encoding="utf-8")
        report, rc, errors = cnc.run_series_chain([str(index)])
        assert errors == []
        assert rc == 0
        assert report["findings"] == []
        steps = cnc.readme_steps(index, {"rows": table.splitlines()[2:]})
        assert [step["notebook"] for step in steps] == [dossier / "S-01.ipynb", dossier / "S-02.ipynb"]
        assert steps[0]["twins"] == [dossier / "S-01-CSharp.ipynb"]

        (dossier / "S-02.ipynb").unlink()
        report, rc, _ = cnc.run_series_chain([str(index)])
        assert rc == 1
        assert [item["kind"] for item in report["findings"]] == ["chain_step_missing"]

    def test_marche_sans_barre(self, tmp_path):
        """La classe fondatrice : une marche sans aucune barre."""
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02", "S-03"],
                           barres={"S-02": "Aucun lien de navigation ici."})
        report, rc, _ = cnc.run_series_chain([str(readme)])
        assert rc == 1
        kinds = sorted(f["kind"] for f in report["findings"])
        assert kinds == ["chain_no_next", "chain_no_prev"]
        # le finding nomme la marche ET la direction attendue
        no_prev = next(f for f in report["findings"] if f["kind"] == "chain_no_prev")
        assert no_prev["notebook"].endswith("S-02.ipynb")
        assert no_prev["expected"].endswith("S-01.ipynb")

    def test_precedent_qui_saute_une_marche(self, tmp_path):
        """Le « precedent » de S-03 vise S-01 : la marche S-02 est sautee."""
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02", "S-03"],
                           barres={"S-03": _barre(prev="S-01")})
        report, rc, _ = cnc.run_series_chain([str(readme)])
        assert rc == 1
        assert [f["kind"] for f in report["findings"]] == ["chain_prev_wrong"]
        assert report["findings"][0]["found"] == [
            "MyIA.AI.Notebooks/Serie/S-01.ipynb"]

    def test_suivant_qui_pointe_ailleurs(self, tmp_path):
        """Le « suivant » de S-02 vise une marche qui n'est pas la suivante."""
        d, readme = _serie_chaine(tmp_path, ["S-01", "S-02", "S-03"])
        _write(d / "S-04.ipynb", [("markdown", "# S-04\n\nhors chaine\n")])
        _write(d / "S-02.ipynb", [("markdown", f"# S-02\n\n{_barre('S-01', 'S-04')}\n")])
        report, rc, _ = cnc.run_series_chain([str(readme)])
        assert rc == 1
        assert [f["kind"] for f in report["findings"]] == ["chain_next_wrong"]

    def test_le_jumeau_n_est_pas_une_marche(self, tmp_path):
        """Le C# d'une marche Python n'est pas une marche (convention README)."""
        tables = [("Parcours", [
            "| 01 | [S-01](S-01.ipynb) · [jumeau C#](S-01-CSharp.ipynb) | contenu |",
            "| 02 | [S-02](S-02.ipynb) | contenu |",
        ])]
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02"], tables=tables)
        report, rc, _ = cnc.run_series_chain([str(readme)])
        assert rc == 0, report["findings"]
        assert len(report["chains"][0]["steps"]) == 2

    def test_une_mention_en_prose_n_est_pas_une_arete(self, tmp_path):
        """Un lien de prose ne sauve pas un « precedent » manquant."""
        cellules = {"S-02": [
            ("markdown", "# S-02\n\nVoir [S-01](S-01.ipynb) pour le point de depart.\n")]}
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02", "S-03"], cellules=cellules)
        report, rc, _ = cnc.run_series_chain([str(readme)])
        assert rc == 1
        assert "chain_no_prev" in [f["kind"] for f in report["findings"]]

    def test_mot_de_direction_porte_par_la_ligne(self, tmp_path):
        """`Precedent : [X](...)` : le mot est sur la ligne, hors du lien."""
        cellules = {"S-02": [
            ("markdown", "# S-02\n\n**Navigation**\n\nPrecedent : [S-01](S-01.ipynb)\n")]}
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02", "S-03"], cellules=cellules)
        report, _, _ = cnc.run_series_chain([str(readme)])
        # le « precedent » est reconnu, le « suivant » manque : un seul finding
        assert [f["kind"] for f in report["findings"]] == ["chain_no_next"]

    def test_tableau_ambigu_refuse_sans_selecteur(self, tmp_path):
        """Deux tableaux de carnets : le selecteur est obligatoire, on ne devine pas."""
        tables = [("Catalogue", ["| 01 | [S-01](S-01.ipynb) | x |",
                                  "| 02 | [S-02](S-02.ipynb) | x |"]),
                  ("Parcours", ["| 01 | [S-01](S-01.ipynb) | x |",
                                "| 02 | [S-02](S-02.ipynb) | x |"])]
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02"], tables=tables)
        _, rc, errors = cnc.run_series_chain([str(readme)])
        assert rc == 2
        assert errors and "--chain-table" in errors[0]

    def test_selecteur_de_tableau(self, tmp_path):
        """`--chain-table` designe le tableau qui declare l'ordre."""
        tables = [("Catalogue", ["| 01 | [S-01](S-01.ipynb) | x |",
                                  "| 02 | [S-02](S-02.ipynb) | x |",
                                  "| 03 | [S-03](S-03.ipynb) | x |"]),
                  ("Parcours", ["| 01 | [S-01](S-01.ipynb) | x |",
                                "| 02 | [S-02](S-02.ipynb) | x |"])]
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02", "S-03"], tables=tables)
        report, rc, errors = cnc.run_series_chain([str(readme)], "Parcours")
        assert errors == []
        assert rc == 0, report["findings"]
        assert len(report["chains"][0]["steps"]) == 2

    def test_readme_introuvable_est_une_erreur(self, tmp_path):
        _, rc, errors = cnc.run_series_chain([str(tmp_path / "absent.md")])
        assert rc == 2
        assert "introuvable" in errors[0]

    def test_cli_codes_de_sortie(self, tmp_path):
        """rc=0 conforme, rc=1 findings, rc=2 usage invalide."""
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02"])
        assert cnc.main(["--series-chain", str(readme), "--quiet"]) == 0
        _write(tmp_path / "MyIA.AI.Notebooks" / "Serie" / "S-02.ipynb",
               [("markdown", "# S-02\n\naucune barre\n")])
        assert cnc.main(["--series-chain", str(readme), "--quiet"]) == 1
        assert cnc.main(["--series-chain", str(tmp_path / "absent.md"), "--quiet"]) == 2

    def test_sortie_json_expose_la_chaine_lue(self, tmp_path):
        """Le JSON publie l'ordre lu : un resultat doit etre auditable."""
        _, readme = _serie_chaine(tmp_path, ["S-01", "S-02"])
        out = json.loads(_capture(cnc.main, ["--series-chain", str(readme), "--json"]))
        assert out["chains"][0]["readme"].endswith("README.md")
        assert len(out["chains"][0]["steps"]) == 2
        assert out["findings"] == []
