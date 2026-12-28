#!/usr/bin/env python3
"""Tests du module pur de decision du budget de creation (#26364, tranche T7).

La couche de DECISION de `scripts/ci/creation_budget.py` vit desormais dans
`scripts/ci/creation_budget_decision.py`, un module neuf et pur : il recoit
des textes et des structures DEJA lues et rend des structures. Cette suite
verrouille trois choses :

  1. le COMPORTEMENT du module, sur les cas reels du 2026-10-28 (les memes
     issues mesurees que la suite de l'organe) ;
  2. sa PURETE, lue sur son ARBRE SYNTAXIQUE : ni disque, ni reseau, ni
     horloge, ni journal, ni code de sortie, aucun effet au niveau module ;
  3. le CONTRAT avec l'organe : les noms extraits restent exposes dans son
     espace de noms, partagent les MEMES objets que le module, et l'organe ne
     redefinit plus les fonctions deplacees. Seule exception documentee :
     `veto_creation`, dont l'organe garde un ADAPTATEUR d'une ligne qui lit
     l'armement (`VETO_ACTIF`) avant de deleguer le noyau pur.

Le module est seul juge ici : les fixtures construisent des catalogues et des
issues en memoire, aucun acces reseau ni disque (hors le registre de
renommages temporaire du contrat de lecture).
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

DOSSIER_CI = Path(__file__).resolve().parents[1]
if str(DOSSIER_CI) not in sys.path:
    sys.path.insert(0, str(DOSSIER_CI))

import creation_budget as cb  # noqa: E402
import creation_budget_decision as decision  # noqa: E402

MODULE_PATH = DOSSIER_CI / "creation_budget_decision.py"
ORGANE_PATH = DOSSIER_CI / "creation_budget.py"

# Les vingt et une fonctions visees par la tranche T7. Vingt sont pures et
# vivent entierement dans le module ; la vingt-et-unieme, `veto_creation`,
# a son noyau pur dans le module et son adaptateur d'armement dans l'organe.
NOMS_PURS = (
    "classify_grain",
    "classify_delivery",
    "creation_proposals",
    "derive_budget",
    "rank_exists",
    "absent_notebooks",
    "build_children_index",
    "_renamed_targets",
    "parent_refs",
    "series_and_rank",
    "_exists_in_catalog",
    "over_budget",
    "_series_candidates",
    "children_of",
    "_series_of",
    "is_umbrella",
    "labels_of",
    "_norm",
    "_tokens",
    "has_consolidation_label",
)
NOMS_DEPLACES = NOMS_PURS + ("veto_creation",)


# --- catalogue et issues de test ---------------------------------------------

CATALOG_PATHS = [
    "MyIA.AI.Notebooks/NLP/01-Introduction-Python.ipynb",
    "MyIA.AI.Notebooks/NLP/02-Ngrammes-Python.ipynb",
    "MyIA.AI.Notebooks/NLP/06-BM25-Python.ipynb",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/20b-groupes-abeliens.ipynb",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/28-mobius-inversion.ipynb",
    "MyIA.AI.Notebooks/GameTheory/GameTheory-11b-Jeux-Iteres-Python.ipynb",
    "MyIA.AI.Notebooks/Search/Part1-Foundations/03-Informed-Python.ipynb",
    "MyIA.AI.Notebooks/Archive/07-ancien-carnet.ipynb",
]


class CatalogueMinimal:
    """Un catalogue reduit aux seuls attributs que la decision lit.

    Il ne porte NI `from_repo` NI lecture de registre : c'est la preuve que
    le module ne demande au catalogue que des structures deja lues.

    `ledger` n'est pose que si l'appelant le demande : un catalogue sans
    `ledger` vaut registre absent, sans exception.
    """

    def __init__(self, paths, ledger=None):
        self.paths = list(paths)
        self.root = None
        self.known = bool(self.paths)
        stems = {p.rsplit("/", 1)[-1][:-6] for p in self.paths
                 if p.endswith(".ipynb")}
        self.norm_stems = {decision._norm(s): s for s in stems}
        self.series: dict[str, set[str]] = {}
        for p in self.paths:
            if not p.endswith(".ipynb"):
                continue
            for d in p.split("/")[:-1]:
                self.series.setdefault(decision._norm(d), set()).add(d)
        if ledger is not None:
            self.ledger = tuple(ledger)


@pytest.fixture
def catalog():
    return cb.NotebookCatalog(CATALOG_PATHS)


@pytest.fixture
def minimal():
    return CatalogueMinimal(CATALOG_PATHS)


def issue(number=1, title="", body="", labels=None, parent=None):
    return {"number": number, "title": title, "body": body,
            "labels": labels or [], "parent": parent}


# --- normalisation et etiquettes ---------------------------------------------

def test_norm_retire_toute_ponctuation():
    assert decision._norm("ML-07_Recommendation.ipynb") == "ml07recommendationipynb"
    assert decision._norm("Serre 100") == "serre100"
    assert decision._norm("") == ""
    assert decision._norm(None) == ""


def test_tokens_ne_garde_que_les_mots_de_deux_caracteres_et_plus():
    assert decision._tokens("Z3 Linq2Z3 : serie") == ["Z3", "Linq2Z3", "serie"]
    assert decision._tokens("a b") == []
    assert decision._tokens("") == []


def test_labels_of_normalise_les_etiquettes():
    item = issue(labels=[{"name": "Epic"}, "CONSOLIDATION", {"name": "CI"}])
    assert decision.labels_of(item) == ["epic", "consolidation", "ci"]
    assert decision.labels_of({"title": "sans etiquette"}) == []


def test_is_umbrella_par_etiquette_ou_par_titre():
    assert decision.is_umbrella(issue(labels=[{"name": "epic"}])) is True
    assert decision.is_umbrella(issue(labels=["Umbrella"])) is True
    assert decision.is_umbrella(issue(labels=["ombrelle"])) is True
    assert decision.is_umbrella(issue(title="[EPIC] Serie Physique numerique")) is True
    assert decision.is_umbrella(issue(title="  EPIC sans crochet")) is True
    assert decision.is_umbrella(issue(title="NLP — carnet 07")) is False


def test_has_consolidation_label():
    assert decision.has_consolidation_label(issue(labels=[{"name": "consolidation"}])) is True
    assert decision.has_consolidation_label(issue(labels=["consolidation"])) is True
    assert decision.has_consolidation_label(issue(labels=["epic"])) is False


# --- relations parent -> filles ----------------------------------------------

def test_parent_refs_lit_les_trois_surfaces():
    assert decision.parent_refs(issue(body="Part of #100")) == {100}
    assert decision.parent_refs(issue(title="[#200] sous-grain de l'EPIC")) == {200}
    assert decision.parent_refs(issue(title="Feat(ci,#23174): tranche")) == {23174}
    assert decision.parent_refs(issue(title="sans renvoi", body="rien")) == set()


def test_parent_refs_ecarte_le_numero_propre():
    assert decision.parent_refs(issue(number=300, title="Feat(ci,#300): soi-meme")) == set()


def test_children_of_lit_le_champ_parent_et_les_renvois():
    parent = issue(number=10, title="[EPIC] Conteneur")
    par_champ = issue(number=11, title="x", parent=10)
    par_titre = issue(number=12, title="[#10] sous-grain")
    par_corps = issue(number=13, body="Part of #10")
    etranger = issue(number=14, title="y", parent=99)
    filles = decision.children_of(parent, [parent, par_champ, par_titre, par_corps, etranger])
    assert [it["number"] for it in filles] == [11, 12, 13]


def test_build_children_index_compte_les_deux_sources_une_fois():
    parent = issue(number=10, title="[EPIC] Conteneur")
    fille = issue(number=11, title="[#10] sous-grain", parent=10)
    index = decision.build_children_index([parent, fille])
    assert [it["number"] for it in index[10]] == [11]
    assert index.get(11, []) == []
    # une issue sans numero ne fabrique pas de cle None
    assert None not in decision.build_children_index([issue(number=None, title="x")])


def test_build_children_index_ignore_une_issue_sans_numero():
    index = decision.build_children_index(
        [issue(number=None, title="[#5] orpheline")])
    assert index == {}


# --- series et rangs ---------------------------------------------------------

def test_series_candidates_essaie_mots_paires_et_prefixe():
    assert decision._series_candidates("Serre 100") == ["Serre", "Serre 100"]
    assert decision._series_candidates("Z3 Linq2Z3") == [
        "Z3", "Linq2Z3", "Z3Linq2Z3", "Z3 Linq2Z3"]


def test_series_of_rend_le_premier_jeton_connu(minimal):
    assert decision._series_of(minimal, ["inconnu", "NLP"]) == "NLP"
    assert decision._series_of(minimal, ["inconnu"]) is None


def test_series_and_rank_lit_un_rang_de_carnet(minimal):
    serie, rank = decision.series_and_rank(
        "Serre 100 — carnet 28 : inversion de Mobius", minimal)
    assert rank == "28"
    assert serie is not None and decision._norm(serie) == "serre100"
    assert decision.series_and_rank("aucun rang nomme", minimal) == (None, None)


def test_series_and_rank_lit_un_prefixe_de_serie(minimal):
    serie, rank = decision.series_and_rank(
        "Search-03g : la memoire n'est jamais mesuree", minimal)
    assert rank == "03g"
    assert decision._norm(serie) == "search"


def test_rank_exists_true_false_et_inconnu(minimal):
    assert decision.rank_exists(minimal, "Serre100", "28") is True
    assert decision.rank_exists(minimal, "Serre100", "99") is False
    assert decision.rank_exists(minimal, "Serie-Inconnue", "07") is None
    assert decision.rank_exists(minimal, None, "07") is None


def test_rank_exists_verifie_aussi_le_prefixe_du_nom(minimal):
    assert decision.rank_exists(minimal, "GameTheory", "11b") is True
    assert decision.rank_exists(minimal, "NLP", "06") is True
    assert decision.rank_exists(minimal, "NLP", "28") is False


# --- existant, renommages, absents -------------------------------------------

def test_exists_in_catalog_exact_approximatif_et_absent(minimal):
    assert decision._exists_in_catalog(
        "MyIA.AI.Notebooks/NLP/02-Ngrammes-Python.ipynb", minimal) is True
    assert decision._exists_in_catalog(
        "MyIA.AI.Notebooks/NLP/02-Ngrammes.ipynb", minimal) is True
    assert decision._exists_in_catalog(
        "MyIA.AI.Notebooks/NLP/99-Inexistant.ipynb", minimal) is False
    assert decision._exists_in_catalog("MyIA.AI.Notebooks/NLP/.ipynb", minimal) is False


def test_renamed_targets_par_chemin_exact_ou_par_nom_seul():
    table = (
        ("MyIA.AI.Notebooks/ML/ML.Net/ML-7-Recommendation-Fictive-Python.ipynb",
         "MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb"),
        ("Autre/Dossier/Serre-6-Ancien.ipynb", "Autre/Dossier/Serre-06-Ancien.ipynb"),
    )
    assert decision._renamed_targets(
        "MyIA.AI.Notebooks/ML/ML.Net/ML-7-Recommendation-Fictive-Python.ipynb", table
    ) == ["MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb"]
    # le nom de fichier seul suffit, meme avec un dossier different
    assert decision._renamed_targets(
        "ailleurs/Serre-6-Ancien.ipynb", table
    ) == ["Autre/Dossier/Serre-06-Ancien.ipynb"]
    assert decision._renamed_targets("sans-extension", table) == []
    assert decision._renamed_targets("x/inconnu.ipynb", table) == []


def test_absent_notebooks_recoit_la_table_en_parametre():
    """La table est REÇUE : sans lecture de catalogue, le noyau resout."""
    cite = "MyIA.AI.Notebooks/ML/ML.Net/ML-7-Recommendation-Fictive-Python.ipynb"
    nouveau = "MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb"
    catalogue = CatalogueMinimal([nouveau])
    table = ((cite, nouveau),)
    assert decision.absent_notebooks(cite, catalogue) == [cite]
    assert decision.absent_notebooks(cite, catalogue, table) == []
    assert decision.absent_notebooks(cite, catalogue, ()) == [cite]


def test_absent_notebooks_lit_la_table_du_catalogue_a_defaut():
    cite = "MyIA.AI.Notebooks/ML/ML.Net/ML-7-Recommendation-Fictive-Python.ipynb"
    nouveau = "MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb"
    catalogue = CatalogueMinimal([nouveau], ledger=((cite, nouveau),))
    assert decision.absent_notebooks(cite, catalogue) == []


def test_absent_notebooks_suit_une_chaine_de_renommages():
    a = "MyIA.AI.Notebooks/ML/ML.Net/ML-6-Ancien.ipynb"
    b = "MyIA.AI.Notebooks/ML/ML.Net/ML-7-Intermediaire.ipynb"
    c = "MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb"
    catalogue = CatalogueMinimal([c])
    table = ((a, b), (b, c))
    assert decision.absent_notebooks(a, catalogue, table) == []


def test_absent_notebooks_supporte_un_cycle_de_renommages():
    a = "x/A.ipynb"
    b = "x/B.ipynb"
    catalogue = CatalogueMinimal(["x/C.ipynb"])
    table = ((a, b), (b, a))
    assert decision.absent_notebooks(a, catalogue, table) == [a]


def test_absent_notebooks_exige_un_chemin_et_trie_sans_doublon(minimal):
    texte = "99-Seul.ipynb\nMyIA.AI.Notebooks/NLP/99-B.ipynb\n" \
            "MyIA.AI.Notebooks/NLP/99-B.ipynb\nMyIA.AI.Notebooks/NLP/98-A.ipynb"
    assert decision.absent_notebooks(texte, minimal) == [
        "MyIA.AI.Notebooks/NLP/98-A.ipynb",
        "MyIA.AI.Notebooks/NLP/99-B.ipynb",
    ]
    assert decision.absent_notebooks("", minimal) == []


# --- la livraison ------------------------------------------------------------

def test_rang_deja_livre_vient_existant(catalog):
    verdict, why = decision.classify_delivery(
        issue(title="Serre 100 — carnet 28 : inversion de Mobius"), catalog)
    assert verdict == decision.DELIVERY_EXISTING
    assert "28" in why


def test_rang_absent_vient_neuf(catalog):
    verdict, why = decision.classify_delivery(
        issue(title="NLP — carnet 07 : classification de texte Naive Bayes"), catalog)
    assert verdict == decision.DELIVERY_NEW
    assert "07" in why


def test_rang_a_serie_inconnue_ne_dit_rien(catalog):
    verdict, _ = decision.classify_delivery(
        issue(title="Serie-Inconnue -- carnet 07 : x"), catalog)
    assert verdict == decision.DELIVERY_UNKNOWN


def test_fichier_cite_absent_vient_neuf(catalog):
    verdict, why = decision.classify_delivery(
        issue(title="Add(nlp,#22704): carnet 08 — word2vec from scratch",
              body="Livrable : `MyIA.AI.Notebooks/NLP/NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb`"),
        catalog)
    assert verdict == decision.DELIVERY_NEW
    assert "NLP-08-Word2Vec-CBOW-SkipGram-Python.ipynb" in why


def test_fichier_cite_absent_sans_intention_de_creation_nest_pas_saute(catalog):
    verdict, _ = decision.classify_delivery(
        issue(title="claudish: la cle cliente du proxy n'a aucun organe de propagation",
              body="Voir `MyIA.AI.Notebooks/GameTheory/Dynamics/Dynamics-10-Joueur-LLM.ipynb`"),
        catalog)
    assert verdict != decision.DELIVERY_NEW


def test_fichier_cite_avec_suffixe_vient_existant(catalog):
    verdict, _ = decision.classify_delivery(
        issue(body="Le carnet `MyIA.AI.Notebooks/NLP/02-Ngrammes.ipynb` est vise."),
        catalog)
    assert verdict != decision.DELIVERY_NEW


def test_audit_qui_cite_un_carnet_absent_nest_pas_saute(catalog):
    verdict, _ = decision.classify_delivery(
        issue(title="[Audit #17073] Serie Infer — partition Hermes",
              body="`MyIA.AI.Notebooks/Probas/Infer/Infer-1-Setup.ipynb` est cite."),
        catalog)
    assert verdict == decision.DELIVERY_EXISTING


def test_phrase_de_creation_sans_rang_vient_neuf(catalog):
    verdict, why = decision.classify_delivery(
        issue(title="[GenAI/Texte] Decisions typees « systeme 1 »",
              body="Livrable : un carnet neuf de distillation."), catalog)
    assert verdict == decision.DELIVERY_NEW
    assert "declare" in why


def test_le_depot_prime_sur_une_prose_perimee(catalog):
    verdict, why = decision.classify_delivery(
        issue(title="Serre 100 — carnet 28 : inversion de Mobius",
              body="Slot: palier 28 — premier numero libre de la serie."), catalog)
    assert verdict == decision.DELIVERY_EXISTING
    assert "28" in why


def test_une_quantite_en_prose_nest_pas_un_rang(catalog):
    verdict, why = decision.classify_delivery(
        issue(title="[Distillation] trefle (#19590) : l'« ancrage theorique "
                    "Milnor » est absent du PDF archive, et le PDF a ete "
                    "archive 11 jours apres la PR"), catalog)
    assert verdict == decision.DELIVERY_UNKNOWN
    assert "livrable non nomme" in why


def test_catalogue_inconnu_rend_indetermine():
    catalogue = CatalogueMinimal([])
    verdict, why = decision.classify_delivery(
        issue(title="NLP — carnet 07 : classification"), catalogue)
    assert verdict == decision.DELIVERY_UNKNOWN
    assert "indisponible" in why


# --- le grain de creation ----------------------------------------------------

def test_un_grain_neuf_est_un_grain_de_creation(catalog):
    verdict, _ = decision.classify_grain(
        issue(title="NLP — carnet 07 : classification de texte"), catalog, [])
    assert verdict == decision.VERDICT_CREATION


def test_un_grain_de_reparation_nest_jamais_un_grain_de_creation(catalog):
    verdict, why = decision.classify_grain(
        issue(title="Fix(lean,#18408): aligner la prose de ANALYSE-04"), catalog, [])
    assert verdict == decision.VERDICT_REPAIR
    assert "jamais ecarte" in why


def test_umbrella_sans_fille_nest_ecartee(catalog):
    verdict, why = decision.classify_grain(
        issue(number=900, title="[EPIC] Serie Physique numerique — distillations"),
        catalog, [])
    assert verdict == decision.VERDICT_NEUTRAL
    assert "sans fille" in why


def test_umbrella_a_fille_de_reparation_nest_jamais_ecarte(catalog):
    fille = issue(number=901, title="Fix(lean,#18408): corriger la prose", parent=900)
    epic = issue(number=900, title="[EPIC] Serie Physique numerique — distillations")
    verdict, why = decision.classify_grain(epic, catalog, [epic, fille])
    assert verdict == decision.VERDICT_REPAIR
    assert "reparation" in why


def test_umbrella_a_filles_toutes_creatrices_est_un_grain_de_creation(catalog):
    fille1 = issue(number=901, title="NLP — carnet 07 : classification", parent=900)
    fille2 = issue(number=902, title="NLP — carnet 08 : regression logistique", parent=900)
    epic = issue(number=900, title="[EPIC] Serie NLP — extensions")
    verdict, why = decision.classify_grain(epic, catalog, [epic, fille1, fille2])
    assert verdict == decision.VERDICT_CREATION
    assert "2 fille(s) de creation" in why


def test_un_grain_consolidation_nest_jamais_ecarte(catalog):
    grain = issue(number=23175, labels=["consolidation"],
                  title="Registre anti-entropie : les issues qui gardent le depot digerable",
                  body="Le registre suit les carnets et leur derivance.")
    verdict, why = decision.classify_grain(grain, catalog, [grain])
    assert verdict == decision.VERDICT_NEUTRAL
    assert "consolidation" in why


def test_un_cycle_de_rattachement_ne_boucle_pas(catalog):
    a = issue(number=1, title="[EPIC] Conteneur A")
    b = issue(number=2, title="[EPIC] Conteneur B")
    a["parent"] = 2
    b["parent"] = 1
    verdict, _ = decision.classify_grain(a, catalog, [a, b])
    assert verdict in (decision.VERDICT_CREATION, decision.VERDICT_REPAIR,
                       decision.VERDICT_NEUTRAL)


def test_classify_grain_utilise_l_index_fourni(catalog):
    fille = issue(number=901, title="NLP — carnet 07 : classification", parent=900)
    epic = issue(number=900, title="[EPIC] Serie NLP — extensions")
    pool = [epic, fille]
    index = decision.build_children_index(pool)
    verdict, why = decision.classify_grain(epic, catalog, pool, index)
    assert verdict == decision.VERDICT_CREATION
    assert "1 fille(s) de creation" in why


# --- propositions et budget --------------------------------------------------

def test_les_propositions_distinguent_proposition_et_porte(catalog):
    epic = issue(number=900, title="[EPIC] Serie NLP — extensions")
    fille = issue(number=901, title="Fix(lean,#18408): corriger la prose", parent=900)
    pool = [epic, fille]
    propositions = decision.creation_proposals(pool, catalog)
    assert [it["number"] for it in propositions] == [900]
    assert decision.classify_grain(epic, catalog, pool)[0] == decision.VERDICT_REPAIR


def test_un_epic_consolidation_ne_propose_pas_de_creation(catalog):
    epic = issue(number=900, title="[EPIC] Serie NLP — extensions",
                 labels=["epic", "consolidation"])
    fille = issue(number=901, title="NLP — carnet 07 : classification", parent=900)
    pool = [epic, fille]
    propositions = [it["number"] for it in decision.creation_proposals(pool, catalog)]
    assert 900 not in propositions
    assert decision.classify_grain(epic, catalog, pool)[0] != decision.VERDICT_CREATION


def test_le_budget_se_derive_de_la_part_de_creation(catalog):
    pool = [
        issue(number=10, title="NLP — carnet 07 : classification de texte"),
        issue(number=11, title="Fix(lean,#18408): aligner la prose de ANALYSE-04"),
        issue(number=12, title="NLP — carnet 08 : regression logistique"),
    ]
    budget, preuve = decision.derive_budget(pool, 100, catalog)
    assert preuve["pool_ouvert"] == 3
    assert preuve["propositions_creation"] == 2
    assert preuve["portes_creation"] == 2
    assert preuve["part_creation"] == pytest.approx(2 / 3, abs=1e-3)
    assert preuve["budget_brut"] == 67
    assert budget == 67
    assert preuve["plancher_applique"] is False


def test_le_budget_garde_un_plancher_de_un(catalog):
    pool = [issue(number=10, title="NLP — carnet 07 : classification")]
    budget, preuve = decision.derive_budget(pool, 0, catalog)
    assert budget == 1
    assert preuve["budget_brut"] == 0
    assert preuve["plancher_applique"] is True


def test_derive_budget_sur_un_pool_vide(catalog):
    budget, preuve = decision.derive_budget([], 100, catalog)
    assert budget == 1
    assert preuve["pool_ouvert"] == 0
    assert preuve["part_creation"] == 0.0


def test_over_budget_fail_open_sur_etat_absent_ou_mal_forme():
    assert decision.over_budget(None)[0] is False
    assert decision.over_budget({})[0] is False
    assert decision.over_budget({"carnets_neufs_demarres": "beaucoup"})[0] is False
    assert decision.over_budget({"carnets_neufs_demarres": 3})[0] is False


def test_over_budget_depassement_strict():
    trop, why = decision.over_budget({"carnets_neufs_demarres": 125, "budget": 50})
    assert trop is True
    assert "125" in why and "50" in why
    trop, why = decision.over_budget({"carnets_neufs_demarres": 40, "budget": 50})
    assert trop is False
    assert "40" in why and "50" in why
    # egalite = pas de depassement (le regime ralentit, il n'arrete pas)
    assert decision.over_budget({"carnets_neufs_demarres": 50, "budget": 50})[0] is False


# --- le noyau du veto --------------------------------------------------------

def test_le_noyau_du_veto_respecte_l_armement():
    assert decision.veto_creation(441, False) is False
    assert decision.veto_creation(10000, False) is False


def test_le_noyau_du_veto_compare_au_seuil():
    assert decision.veto_creation(441, True) is True
    assert decision.veto_creation(400, True) is True
    assert decision.veto_creation(399, True) is False
    assert decision.veto_creation(441, True, 500) is False
    assert decision.veto_creation("beaucoup", True) is False


# --- la purete du module (lue sur son ARBRE SYNTAXIQUE) ----------------------

MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib", "datetime",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "replace", "iterdir", "rglob", "glob", "stat",
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "getLogger", "urlopen", "request", "info", "warning", "debug",
}


def _violations(source: str) -> list[str]:
    """Les fautes de purete d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    fautes.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append(f"import {noeud.module}")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append(f"appel {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append(f"acces {noeud.value.id}.{noeud.attr}")
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des definitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append(f"effet au niveau module (ligne {noeud.lineno})")
        elif not isinstance(
            noeud,
            (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
             ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            fautes.append(f"noeud inattendu au niveau module (ligne {noeud.lineno})")
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal -- sur l'ARBRE SYNTAXTIQUE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name != "creation_budget", alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert (noeud.module or "") != "creation_budget", noeud.module


def test_le_module_ne_rend_aucun_code_de_sortie():
    for nom in dir(decision):
        if nom.startswith("_"):
            continue
        objet = getattr(decision, nom)
        if callable(objet) and not isinstance(objet, type):
            assert getattr(objet, "__module__", "") == "creation_budget_decision", nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur doit voir une faute quand il y en a une."""
    source = (
        "import subprocess\n"
        "import logging\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "    logging.info('x')\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert "import subprocess" in fautes
    assert "import logging" in fautes
    assert "appel open()" in fautes
    assert "acces logging.info" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 9)" in fautes


def test_le_module_est_deterministe(minimal):
    pool = [issue(number=10, title="NLP — carnet 07 : classification de texte"),
            issue(number=11, title="Fix(lean,#18408): aligner la prose")]
    premier = decision.derive_budget(pool, 50, minimal)
    second = decision.derive_budget(pool, 50, minimal)
    assert premier == second


# --- le contrat avec l'organe ------------------------------------------------

def test_l_organe_expose_les_noms_extraits():
    for nom in NOMS_DEPLACES:
        assert hasattr(cb, nom), nom


def test_l_organe_partage_les_objets_du_module():
    """L'organe et le module partagent les MEMES objets : pas de doublon."""
    for nom in NOMS_PURS:
        assert getattr(cb, nom) is getattr(decision, nom), nom
    assert cb.EXPANSION_VETO_THRESHOLD == decision.EXPANSION_VETO_THRESHOLD
    assert cb.VERDICT_CREATION == decision.VERDICT_CREATION
    assert cb.DELIVERY_NEW == decision.DELIVERY_NEW


def test_l_organe_ne_redefinit_plus_les_fonctions_deplacees():
    """ANTI-DRIFT : l'organe ne doit plus porter de copie des fonctions.

    Une copie inline se deriverait du module sans qu'aucun test ne le voie ;
    le source de l'organe ne doit donc plus definir ces noms.
    """
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body if isinstance(n, ast.FunctionDef)}
    doublons = sorted(nom for nom in NOMS_PURS if nom in definies)
    assert not doublons, (
        "encore defini(s) dans l'organe : %s -- copie inline du module"
        % ", ".join(doublons))


def test_le_veto_de_l_organe_n_est_qu_un_adaptateur_d_armement():
    """SEULE exception : `veto_creation` garde dans l'organe l'ADAPTATEUR qui
    lit l'armement (`VETO_ACTIF`), et delegue le noyau pur au module.

    Si quelqu'un y recopie la logique du noyau, ce test le dit.
    """
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    noeuds = [n for n in arbre.body
              if isinstance(n, ast.FunctionDef) and n.name == "veto_creation"]
    assert len(noeuds) == 1
    corps = list(noeuds[0].body)
    if (corps and isinstance(corps[0], ast.Expr)
            and isinstance(corps[0].value, ast.Constant)
            and isinstance(corps[0].value.value, str)):
        corps = corps[1:]
    assert len(corps) == 1 and isinstance(corps[0], ast.Return), (
        "l'adaptateur de veto doit tenir en un seul return")
    appel = corps[0].value
    assert isinstance(appel, ast.Call)
    assert ast.unparse(appel.func) == "decision.veto_creation"
    noms = {n.id for n in ast.walk(noeuds[0]) if isinstance(n, ast.Name)}
    assert "VETO_ACTIF" in noms, "l'adaptateur doit lire l'armement de l'organe"


def test_le_veto_de_l_organe_lit_son_armement(monkeypatch):
    monkeypatch.setattr(cb, "VETO_ACTIF", True)
    assert cb.veto_creation(441) is True
    assert cb.veto_creation(399) is False
    monkeypatch.setattr(cb, "VETO_ACTIF", False)
    assert cb.veto_creation(441) is False


_LEDGER = (
    "ancien\tnouveau\tdate\tlane\n"
    "MyIA.AI.Notebooks/ML/ML.Net/ML-7-Recommendation-Fictive-Python.ipynb\t"
    "MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb\t"
    "2026-10-10\tmyia-po-2023:CoursIA-2\n"
)
_CARNETS_RENOMMES = [
    "MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb",
]


def test_le_catalogue_de_l_organe_porte_la_table_des_renommages(tmp_path):
    """La LECTURE du registre reste dans l'organe : le catalogue la porte."""
    registre = tmp_path / "docs" / "reference" / "rename-ledger.tsv"
    registre.parent.mkdir(parents=True, exist_ok=True)
    registre.write_text(_LEDGER, encoding="utf-8")
    catalogue = cb.NotebookCatalog(_CARNETS_RENOMMES, root=str(tmp_path))
    assert catalogue.ledger == ((
        "MyIA.AI.Notebooks/ML/ML.Net/ML-7-Recommendation-Fictive-Python.ipynb",
        "MyIA.AI.Notebooks/ML/ML.Net/ML-07-Recommendation-Fictive-Python.ipynb",
    ),)
    assert cb.NotebookCatalog(_CARNETS_RENOMMES).ledger == ()


def test_absent_notebooks_de_l_organe_resout_par_la_propriete_du_catalogue(
        monkeypatch, tmp_path):
    """Le nom renomme existe : la resolution passe par la table du catalogue.
    Sans table (lecture neutralisee), le meme nom redevient absent."""
    registre = tmp_path / "docs" / "reference" / "rename-ledger.tsv"
    registre.parent.mkdir(parents=True, exist_ok=True)
    registre.write_text(_LEDGER, encoding="utf-8")
    catalogue = cb.NotebookCatalog(_CARNETS_RENOMMES, root=str(tmp_path))
    cite = "MyIA.AI.Notebooks/ML/ML.Net/ML-7-Recommendation-Fictive-Python.ipynb"
    assert cb.absent_notebooks(cite, catalogue) == []
    monkeypatch.setattr(cb, "_rename_ledger", lambda root: ())
    assert cb.absent_notebooks(cite, catalogue) == [cite]
