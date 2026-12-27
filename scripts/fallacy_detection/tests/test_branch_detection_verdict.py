#!/usr/bin/env python3
"""Tests du module pur de verdict de la detection de branche (#26364, tranche T7).

scripts/fallacy_detection/branch_detection_verdict.py est la COUCHE DE VERDICT de
l'organe scripts/fallacy_detection/baseline_branch_detection.py : elle recoit des
textes et des structures DEJA lues et rend des structures. Ce module ne parle a
personne -- ni disque, ni reseau, ni horloge, ni journal, ni print, ni SystemExit,
ni sys.exit : ses refus levent `Refus`, et l'organe les convertit en `SystemExit`
a sa frontiere. Un test le verifie sur son ARBRE SYNTAXTIQUE, avec son temoin negatif.

Le module importe random uniquement pour la baseline aleatoire, qui tire son
generateur d'une graine textuelle (graine, tirage, pli) : aucun tirage ne lit
l'horloge ni l'etat global du module, et deux appels identiques rendent le meme
resultat (teste plus bas).
"""

from __future__ import annotations

import ast
import sys
from collections import Counter
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
DOSSIER = REPO_ROOT / "scripts" / "fallacy_detection"
sys.path.insert(0, str(DOSSIER))

import baseline_branch_detection as bbd  # noqa: E402
import branch_detection_verdict as bdv  # noqa: E402

MODULE_PATH = DOSSIER / "branch_detection_verdict.py"
ORGANE_PATH = DOSSIER / "baseline_branch_detection.py"

NOMS_DEPLACES = (
    "render_report", "make_rules_predictor", "macro_f1", "evaluate",
    "require_measurable", "grouped_folds", "stratified_folds", "macro_f1_reference",
    "evaluate_whole", "node_pk_of", "predictor_random", "quantile", "detect_schema",
    "predictor_majority", "predictor_lexical", "idf_over_families", "tokenize",
)


# --- Les briques de lecture en memoire ---------------------------------------------


def test_tokenize_minuscules_accents_et_chiffres():
    assert bdv.tokenize("Appel a l'autorite 12, BAISER ?") == [
        "appel", "a", "l", "autorite", "12", "baiser"]
    assert bdv.tokenize("") == []


def test_detect_schema_reconnait_les_deux_taxonomies_et_refuse_le_reste():
    schema = bdv.detect_schema(["PK", "Famille", "nom_vulgarisé", "desc_fr"])
    assert schema["family"] == "Famille" and schema["key"] == "PK"
    # Le BOM en tete de premiere colonne ne empeche pas la reconnaissance.
    schema_v = bdv.detect_schema(["family_fr", "title_fr", "description_fr", "pk"])
    assert schema_v["family"] == "family_fr" and schema_v["key"] == "pk"
    with pytest.raises(bdv.Refus) as excinfo:
        bdv.detect_schema(["a", "b"])
    assert "schema inconnu" in str(excinfo.value)


def test_node_pk_of_priorite_au_corpus_puis_aux_chiffres():
    assert bdv.node_pk_of("F798", {"F798": " 798 "}) == "798"
    assert bdv.node_pk_of("F798") == "798"
    assert bdv.node_pk_of("V12") == "12"
    assert bdv.node_pk_of("sans-cle") == ""


# --- Les plis : le protocole ---------------------------------------------------------


def _items(groupes):
    return [{"text": f"t{i}", "label": label, "group": group}
            for i, (label, group) in enumerate(groupes)]


def test_plis_groupes_ne_separent_jamais_un_scenario():
    items = _items([("A", "s1"), ("A", "s1"), ("B", "s2"), ("B", "s2"), ("A", "s3"), ("B", "s4")])
    folds = bdv.grouped_folds(items, 2)
    assert sorted(i for fold in folds for i in fold) == list(range(len(items)))
    appartient: dict[str, set[int]] = {}
    for numero, fold in enumerate(folds):
        for index in fold:
            appartient.setdefault(items[index]["group"], set()).add(numero)
    for group, numeros in appartient.items():
        assert len(numeros) == 1, f"le scenario {group} est scinde sur {sorted(numeros)}"


def test_plis_groupes_deterministes_et_equilibres():
    items = _items([("A", f"s{i}") for i in range(9)] + [("B", f"t{i}") for i in range(3)])
    premier = bdv.grouped_folds(items, 3)
    second = bdv.grouped_folds(items, 3)
    assert premier == second
    tailles = sorted(len(fold) for fold in premier)
    assert tailles == [4, 4, 4]


def test_plis_naifs_stratifies_par_etiquette():
    items = _items([("A", f"s{i}") for i in range(6)] + [("B", f"t{i}") for i in range(6)])
    folds = bdv.stratified_folds(items, 3)
    assert sorted(i for fold in folds for i in fold) == list(range(len(items)))
    for fold in folds:
        labels = Counter(items[i]["label"] for i in fold)
        assert labels == Counter({"A": 2, "B": 2})


def test_plis_refusent_moins_de_deux_plis():
    items = _items([("A", "s1")])
    for fonction in (bdv.grouped_folds, bdv.stratified_folds):
        with pytest.raises(bdv.Refus) as excinfo:
            fonction(items, 1)
        assert "Nombre de plis invalide" in str(excinfo.value)


# --- Le refus du niveau non mesurable -------------------------------------------------


def test_require_measurable_refuse_en_nommant_le_deficit():
    support = Counter({f"noeud-{i}": 1 for i in range(280)})
    with pytest.raises(bdv.Refus) as excinfo:
        bdv.require_measurable(support, "node")
    message = str(excinfo.value)
    assert "non mesurable" in message and "280 etiquettes" in message
    assert "support minimal 1" in message and "noeud-0 (1)" in message


def test_require_measurable_accepte_au_plancher():
    assert bdv.require_measurable(Counter({"A": 20, "B": 2}), "branch") is None
    with pytest.raises(bdv.Refus):
        bdv.require_measurable(Counter({"A": 20, "B": 1}), "branch")


# --- Les mesures ---------------------------------------------------------------------


def test_macro_f1_calcul_a_la_main():
    score, par_etiquette = bdv.macro_f1(["a", "a", "b", "b"], ["a", "b", "b", "b"])
    assert par_etiquette["a"] == pytest.approx(2 / 3)
    assert par_etiquette["b"] == pytest.approx(0.8)
    assert score == pytest.approx(11 / 15)


def test_macro_f1_etiquette_inventee_dilue():
    score, par_etiquette = bdv.macro_f1(["a", "a"], ["a", "z"])
    assert par_etiquette["z"] == 0.0
    assert score == pytest.approx(1 / 3)


def test_macro_f1_sans_label_refuse():
    with pytest.raises(bdv.Refus):
        bdv.macro_f1([], [])
    with pytest.raises(bdv.Refus):
        bdv.macro_f1_reference([], [])


def test_macro_f1_equivalent_au_temoin_au_bit_pres():
    vrais = [f"L{i % 7}" for i in range(120)]
    predits = [f"L{(i * 3) % 11}" for i in range(120)]
    assert bdv.macro_f1(vrais, predits) == bdv.macro_f1_reference(vrais, predits)


def test_evaluate_rapporte_la_couverture_des_etiquettes():
    items = _items([("A", "s1"), ("A", "s2"), ("B", "s3"), ("B", "s4")])

    def predicteur(train, test, _fold):
        return ["A"] * len(test)

    rapport = bdv.evaluate(predicteur, items, [[0, 1], [2, 3]])
    assert rapport["labels_total"] == 2
    assert rapport["macro_f1_mean"] is not None
    assert all(f["n_test"] == 2 for f in rapport["folds"])
    assert rapport["folds"][0]["macro_f1"] == 1.0

    vide = bdv.evaluate(predicteur, items, [[0, 1], []])
    assert vide["folds"][1]["macro_f1"] is None
    assert vide["folds"][1]["labels_unseen_in_train"] is None


def test_evaluate_whole_exactitude_et_etiquettes_jamais_predites():
    items = [{"text": "alpha alpha", "label": "A"},
             {"text": "beta", "label": "B"}]
    resultat = bdv.evaluate_whole(lambda texte: "A", items)
    assert resultat["n"] == 2
    assert resultat["accuracy"] == 0.5
    assert resultat["labels_never_predicted"] == ["B"]
    assert resultat["worst_labels"]


def test_quantile_interpolation_lineaire():
    valeurs = [0.0, 10.0, 20.0, 30.0]
    assert bdv.quantile(valeurs, 0.0) == 0.0
    assert bdv.quantile(valeurs, 1.0) == 30.0
    assert bdv.quantile(valeurs, 0.5) == 15.0
    assert bdv.quantile(valeurs, 0.25) == pytest.approx(7.5)
    with pytest.raises(bdv.Refus):
        bdv.quantile([], 0.5)


# --- Les baselines -------------------------------------------------------------------


def test_predictor_majority_ex_aequo_alphabetique():
    items = [{"text": "x", "label": "b"}, {"text": "y", "label": "a"}]
    assert bdv.predictor_majority(items, items, 0) == ["a", "a"]
    with pytest.raises(bdv.Refus):
        bdv.predictor_majority([], items, 0)


def test_predictor_random_reproductible_par_graine_et_pli():
    train = [{"text": "x", "label": "A"}, {"text": "x", "label": "B"}]
    test = [{"text": "y", "label": "A"}] * 20
    premier = bdv.predictor_random(7, 2, 0)(train, test, 0)
    second = bdv.predictor_random(7, 2, 0)(train, test, 0)
    autre = bdv.predictor_random(8, 2, 0)(train, test, 0)
    assert premier == second
    assert premier != autre
    assert set(premier) <= {"A", "B"}
    with pytest.raises(bdv.Refus):
        bdv.predictor_random(1, 1, 0)([], test, 0)


def test_predictor_lexical_separe_deux_vocabulaires_disjoints():
    train = [{"text": "alpha beta", "label": "A"}, {"text": "alpha beta alpha", "label": "A"}]
    test = [{"text": "gamma delta", "label": "B"}, {"text": "alpha beta", "label": "A"}]
    predictions = bdv.predictor_lexical(train, test, 0)
    assert predictions == ["A", "A"]


def test_tfidf_centroids_predict_indexe_equivalent_a_la_reference():
    centroids = {"A": {0: 0.6, 1: 0.2}, "B": {0: 0.1, 2: 0.9}, "C": {1: 0.3}}
    index = bdv.TfidfCentroids.index(centroids)
    for vecteur in ({0: 1.0}, {1: 1.0}, {2: 1.0}, {0: 0.5, 1: 0.5}, {}):
        assert (bdv.TfidfCentroids.predict_indexed(vecteur, centroids, index)
                == bdv.TfidfCentroids.predict(vecteur, centroids))
    with pytest.raises(bdv.Refus):
        bdv.TfidfCentroids.predict({0: 1.0}, {})
    with pytest.raises(bdv.Refus):
        bdv.TfidfCentroids.predict_indexed({0: 1.0}, {}, {})


def test_idf_over_families_penalise_le_jeton_partage():
    lexicon = {"A": {"commun", "rare"}, "B": {"commun", "autre"}, "C": {"commun"}}
    poids = bdv.idf_over_families(lexicon)
    assert poids["rare"] > poids["commun"]
    assert poids["autre"] > poids["commun"]
    assert poids["rare"] == pytest.approx(poids["autre"])


def test_make_rules_predictor_couverture_ponderee_et_ordre_des_etiquettes():
    lexicon = {"A": {"alpha", "beta"}, "B": {"beta", "gamma"}}
    poids = {"alpha": 2.0, "beta": 1.0, "gamma": 1.0}
    predict = bdv.make_rules_predictor(lexicon, poids, ["A", "B"])
    assert predict("alpha") == "A"
    assert predict("gamma") == "B"
    # Ex aequo sur beta : la premiere etiquette dans l'ordre donne gagne.
    assert predict("beta") == "A"
    assert predict("rien du tout") == "A"
    predict_inverse = bdv.make_rules_predictor(lexicon, poids, ["B", "A"])
    assert predict_inverse("beta") == "B"
    vide = bdv.make_rules_predictor({}, {}, [])
    with pytest.raises(bdv.Refus):
        vide("alpha")


# --- Le rendu du rapport -------------------------------------------------------------


def _rapport_synthetique() -> dict:
    return {
        "corpus": {"path": "corpus.jsonl", "sha256": "0" * 64},
        "level": "branch",
        "structure": {"rows": 40, "labels": 14, "support_min": 2, "support_max": 4,
                      "groups": 25, "group_max_reuse": 3,
                      "node_labels": 28, "node_support_max": 1},
        "node_level": {"measurable": False, "labels": 28, "support_max": 1, "floor": 2},
        "lexicon": {"taxonomies": ["taxo.csv"], "families": {
            "Grande famille": {"nodes": 30, "tokens": 1816},
            "Moyenne": {"nodes": 10, "tokens": 500},
            "Petite famille": {"nodes": 3, "tokens": 146},
        }},
        "baselines": {
            "majority_grouped": {"n": 40, "macro_f1_mean": 0.05, "macro_f1_std": 0.01},
            "random_grouped": {"draws": 200, "macro_f1_mean": 0.0628,
                               "macro_f1_p2_5": 0.0371, "macro_f1_p97_5": 0.0919},
            "lexical_centroid_grouped": {"macro_f1_mean": 0.2198, "macro_f1_std": 0.02},
            "lexical_centroid_naive": {"macro_f1_mean": 0.2291, "macro_f1_std": 0.02},
            "rules_full": {"n": 40, "macro_f1": 0.0328, "accuracy": 0.075,
                           "labels_never_predicted": ["Argument pertinent"],
                           "worst_labels": ["Argument pertinent"]},
        },
        "leakage": {"grouped_mean": 0.2198, "naive_mean": 0.2291, "gap": 0.0093},
    }


def test_render_report_table_et_prose_suivent_les_valeurs():
    table = bdv.render_report(_rapport_synthetique())
    assert table.splitlines()[0] == "# Baselines de la Phase 3 — niveau « branche »"
    assert "| Majoritaire |" in table
    assert "0.0093" in table and "Ecart de fuite mesure" in table
    assert "non mesurable" in table
    assert "Grande famille" in table and "1816 jetons" in table
    assert "inferieure a l'aleatoire" in table


def test_render_report_inverse_le_verdict_et_le_niveau_noeud():
    rapport = _rapport_synthetique()
    rapport["baselines"]["rules_full"]["macro_f1"] = 0.5
    rapport["node_level"] = {"measurable": True, "labels": 10, "support_max": 2, "floor": 2}
    rapport["level"] = "node"
    table = bdv.render_report(rapport)
    assert "superieure a l'aleatoire" in table
    assert "inferieure a l'aleatoire" not in table
    assert "**mesurable**" in table
    assert table.splitlines()[0].endswith("« nœud »")


# --- La PURETE du module (verifiee sur son ARBRE SYNTAXTIQUE) ------------------------

MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests", "pathlib",
    "shutil", "logging", "io", "tempfile", "threading", "concurrent", "importlib",
    "pickle", "http", "ftplib", "sqlite3", "glob",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "SystemExit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "Popen", "sleep", "read_text",
    "write_text", "read_bytes", "write_bytes", "exists", "is_file", "is_dir",
    "mkdir", "unlink", "rmdir", "rename", "replace", "iterdir", "rglob", "glob",
    "stat", "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "getLogger", "urlopen",
}


def _violations(source: str) -> list[str]:
    """Les fautes de purete d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    fautes.append("import " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                fautes.append("import " + noeud.module)
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS or nom.endswith(".exit"):
                fautes.append("appel " + nom + "()")
        elif isinstance(noeud, ast.Raise) and noeud.exc is not None:
            cible = ast.unparse(noeud.exc)
            if cible in ("SystemExit", "exit") or cible.endswith(".exit"):
                fautes.append("refus " + cible)
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces " + noeud.value.id + "." + noeud.attr)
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


def test_le_module_est_pur_sur_son_arbre_syntaxique():
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : " + ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "baseline_branch_detection" not in alias.name
        if isinstance(noeud, ast.ImportFrom):
            assert "baseline_branch_detection" not in (noeud.module or "")


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Le module ne termine aucun processus : ni SystemExit, ni sys.exit.

    Ses refus levent `Refus`, une exception ordinaire portant le message ; l'organe
    la convertit en SystemExit a sa frontiere, pour que le comportement observable
    reste identique. Le module ne porte donc aucun code de sortie.
    """
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not any("SystemExit" in faute or ".exit" in faute for faute in fautes)
    assert not issubclass(bdv.Refus, SystemExit)
    with pytest.raises(bdv.Refus) as excinfo:
        bdv.quantile([], 1.0)
    assert "serie vide" in str(excinfo.value)


def test_le_module_ne_garde_aucun_etat_entre_deux_appels():
    items = _items([("A", "s1"), ("B", "s2")])
    assert bdv.grouped_folds(items, 2) == bdv.grouped_folds(items, 2)
    assert bdv.tokenize("alpha beta") == bdv.tokenize("alpha beta")


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur doit voir une faute quand il y en a une."""
    fautes = _violations(
        "import subprocess" + chr(10)
        + "def a():" + chr(10)
        + "    with open('x') as f:" + chr(10)
        + "        return f.read()" + chr(10)
        + "def b():" + chr(10)
        + "    subprocess.run([])" + chr(10)
        + "def c():" + chr(10)
        + "    sys.exit(2)" + chr(10)
        + "    raise SystemExit('refus')" + chr(10)
        + "print('au niveau module')" + chr(10)
    )
    for attendu in ("import subprocess", "appel open()", "acces subprocess.run",
                    "appel sys.exit()", "appel SystemExit()",
                    "effet au niveau module (ligne 10)"):
        assert attendu in fautes


# --- Le CONTRAT avec l'organe --------------------------------------------------------


def test_l_organe_expose_les_noms_extraits_et_les_memes_objets():
    """Les constantes restent les memes objets ; les fonctions sont enveloppees.

    L'enveloppe de l'organe convertit `Refus` en `SystemExit` : elle n'est donc plus
    l'objet du module, mais elle l'enveloppe (`__wrapped__`) sous le meme nom.
    """
    for nom in ("TOKEN_RE", "MIN_EXAMPLES_PER_LABEL", "TAXONOMY_SCHEMAS"):
        assert hasattr(bbd, nom), nom
        assert hasattr(bdv, nom), nom
        assert getattr(bbd, nom) is getattr(bdv, nom), nom
    for nom in NOMS_DEPLACES:
        assert hasattr(bbd, nom), nom
        assert hasattr(bdv, nom), nom
        assert bbd.__dict__[nom].__wrapped__ is getattr(bdv, nom), nom
    assert hasattr(bbd, "TfidfCentroids") and hasattr(bdv, "TfidfCentroids")
    assert issubclass(bbd.TfidfCentroids, bdv.TfidfCentroids)


def test_l_organe_ne_redefinit_plus_les_fonctions_deplacees():
    """ANTI-DRIFT : l'organe ne doit plus porter de copie des fonctions."""
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body
                if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))}
    for nom in NOMS_DEPLACES + ("TfidfCentroids",):
        assert nom not in definies, (
            f"{nom} est encore defini dans l'organe : c'est une copie inline, "
            "elle se deriverait du module")


def test_l_organe_garde_les_effets_et_les_reexporte():
    arbre = ast.parse(ORGANE_PATH.read_text(encoding="utf-8"))
    definies = {n.name for n in arbre.body if isinstance(n, ast.FunctionDef)}
    for nom in ("sha256_of", "load_corpus", "read_taxonomy", "load_lexicon",
                "load_node_lexicon", "run", "main"):
        assert nom in definies, nom
    assert bbd.sha256_of.__module__ == "baseline_branch_detection"
    assert bbd.grouped_folds.__module__ == "branch_detection_verdict"


def test_l_organe_convertit_refus_en_systemexit_au_message_identique():
    """Tout appelant de l'organe voit le meme SystemExit qu'avant l'extraction.

    Le controle porte sur des fonctions REEXPORTEES appelees directement (pas
    seulement via `main`) : refus de plis, refus du niveau non mesurable, predicteur
    retourne qui refuse, et methodes de classe. Le message doit etre identique au
    caractere pres, et l'exception vue de l'exterieur un SystemExit.
    """
    items = [{"text": "x", "label": "A", "group": "s"}]
    cas = [
        lambda m: m.quantile([], 0.5),
        lambda m: m.grouped_folds(items, 1),
        lambda m: m.stratified_folds(items, 1),
        lambda m: m.require_measurable(Counter({"A": 1}), "branch"),
        lambda m: m.detect_schema(["a", "b"]),
        lambda m: m.macro_f1([], []),
        lambda m: m.macro_f1_reference([], []),
        lambda m: m.predictor_majority([], items, 0),
        lambda m: m.predictor_random(1, 1, 0)([], items, 0),
        lambda m: m.make_rules_predictor({}, {}, [])("texte"),
        lambda m: m.TfidfCentroids.predict({0: 1.0}, {}),
        lambda m: m.TfidfCentroids.predict_indexed({0: 1.0}, {}, {}),
    ]
    for cas_fn in cas:
        with pytest.raises(bdv.Refus) as direct:
            cas_fn(bdv)
        with pytest.raises(SystemExit) as organe:
            cas_fn(bbd)
        assert str(organe.value) == str(direct.value)
        assert not isinstance(organe.value, bdv.Refus)
    assert bbd.Refus is bdv.Refus
