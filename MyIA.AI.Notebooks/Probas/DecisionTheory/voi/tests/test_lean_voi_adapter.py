# Tests de l'adaptateur exact JSON -> Lean (items 5 et 6 de #22374).
#
# Trois familles :
#   1. conversion exacte et valeurs du banc (controle discriminant + negatif) ;
#   2. refus explicites (poids invalide, normalisation, cle manquante) ;
#   3. parite avec le module Lean committe : le bloc genere et les nombres des
#      theoremes doivent coincider avec la sortie courante de l'adaptateur.

import copy
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

import pytest

VOI = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(VOI))
from lean_voi_adapter import (  # noqa: E402
    AdapterError,
    BLOCK_BEGIN,
    BLOCK_END,
    bench_instances,
    build_instance,
    emit_block,
    emit_lean,
    evaluate,
    load_problem,
)

LEAN_MODULE = (
    VOI.parents[2] / "GameTheory" / "lean_game_defs_ext" / "Bayesian" / "VoiBench.lean"
)


def problem(name):
    return load_problem(VOI / "problems" / name)


# --- 1. conversion exacte -------------------------------------------------


def test_petrolier_conversion_exacte():
    inst = build_instance(problem("forage-petrolier.json"))
    # prior x vraisemblance, ramene a des entiers : 0.3*0.9 = 27/100, etc.
    assert inst.p == ((27, 3), (14, 56))
    assert inst.u == ((1500000, 200000), (-500000, 200000))
    assert (inst.scale_p, inst.scale_u) == (100, 1)
    assert inst.value_scale == 100
    assert inst.cost == 60000 * 100


def test_petrolier_valeurs_exactes():
    values = evaluate(build_instance(problem("forage-petrolier.json")))
    assert values["eu_no_info"] == 200000
    assert values["evsi_raw"] == 253000
    assert values["evsi_net"] == 193000
    assert values["evpi"] == 390000
    assert values["factored"] is None, "le forage informatif n'est pas factorise"


def test_non_informatif_est_factorise_et_de_gain_nul():
    inst = build_instance(problem("forage-non-informatif.json"))
    values = evaluate(inst)
    assert inst.factored == ((3, 7), (1, 1))
    assert values["evsi_raw"] == 0
    assert values["evsi_net"] == Fraction(-60000)
    # meme decision sans test que le probleme informatif : vendre
    assert values["eu_no_info"] == 200000


def test_aucune_valeur_lean_n_est_une_fraction():
    for inst in bench_instances():
        values = evaluate(inst)
        for key, value in values.items():
            if key.startswith("lean_") and isinstance(value, (int, Fraction)):
                assert isinstance(value, int), f"{key} doit etre entier"


def test_masse_totale_vaut_exactement_un():
    for inst in bench_instances():
        # somme des poids joints = Lp * 1, exactement, sans tolerance
        assert sum(sum(row) for row in inst.p) == inst.scale_p


# --- 1 bis. cardinalite dans le Lean produit (#35246) ----------------------


def _probleme_synthetique(n_actions, n_signals):
    """Contrat minimal valide : priors 1/2, vraisemblance (3/4, 1/4) puis
    (1/4, 3/4), les signaux supplementaires impossibles (masse nulle)."""
    states = ["s0", "s1"]
    actions = [f"a{i}" for i in range(n_actions)]
    signals = [f"x{i}" for i in range(n_signals)]
    likelihood = {
        signals[0]: {"s0": Fraction(3, 4), "s1": Fraction(1, 4)},
        signals[1]: {"s0": Fraction(1, 4), "s1": Fraction(3, 4)},
    }
    for signal in signals[2:]:
        likelihood[signal] = {"s0": 0, "s1": 0}
    return {
        "problem": f"synth-{n_actions}-{n_signals}",
        "states": states,
        "actions": actions,
        "signals": signals,
        "priors": {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
        "utilities": {
            action: {"s0": i, "s1": n_actions - 1 - i} for i, action in enumerate(actions)
        },
        "likelihood": likelihood,
        "test_cost": 0,
    }


def _dimensions_emises(inst):
    texte = emit_lean(inst)
    return {
        cle: int(re.search(rf"^\s*{cle} := (\d+)$", texte, re.MULTILINE).group(1))
        for cle in ("nS", "nA", "nX")
    }


@pytest.mark.parametrize("n_actions", [1, 2, 3, 7])
@pytest.mark.parametrize("n_signals", [2, 3])
def test_cardinalite_lean_emise(n_actions, n_signals):
    # `nS` est un compte, `nA` et `nX` des indices maximaux (Fin (n + 1)) :
    # la convention de InformationNoisy.lean, ligne 78-84.
    inst = build_instance(_probleme_synthetique(n_actions, n_signals))
    assert _dimensions_emises(inst) == {
        "nS": 2,
        "nA": n_actions - 1,
        "nX": n_signals - 1,
    }


def test_cardinalite_des_instances_du_banc():
    # les deux instances commitees ont deux actions et deux signaux :
    # `nA := 1`, `nX := 1` (l'ancien code emettait `nA := 2`, soit 3 actions).
    for inst in bench_instances():
        assert _dimensions_emises(inst) == {"nS": 2, "nA": 1, "nX": 1}


def test_valeur_non_entere_rendue_exacte():
    # priors 3/10 et 7/10, utilites 0, 1, 2 : aucune valeur reelle n'est
    # entiere, et c'est un probleme valide. Calcul a part, a la main :
    # joints (3/20, 7/20) par signal, Lp = 20, Lu = 1.
    #   priorMass = (6, 14) ; eu_no_info = max(14, 34) = 34 -> 34/20 = 17/10
    #   par signal : max(7, 17) = 17, deux signaux -> 34 -> 17/10
    #   parfait : 6*1 + 14*2 = 34 -> 17/10 ; evsi = evpi = 0
    spec = {
        "problem": "non-entier",
        "states": ["s0", "s1"],
        "actions": ["a0", "a1"],
        "signals": ["x0", "x1"],
        "priors": {"s0": Fraction(3, 10), "s1": Fraction(7, 10)},
        "utilities": {"a0": {"s0": 0, "s1": 1}, "a1": {"s0": 1, "s1": 2}},
        "likelihood": {
            "x0": {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
            "x1": {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
        },
        "test_cost": 0,
    }
    values = evaluate(build_instance(spec))
    assert values["eu_no_info"] == Fraction(17, 10)
    assert values["value_signal"] == Fraction(17, 10)
    assert values["value_perfect"] == Fraction(17, 10)
    assert values["evsi_raw"] == 0
    assert values["evpi"] == 0
    assert values["lean_eu_no_info"] == 34
    assert isinstance(values["eu_no_info"], Fraction)


# --- 2. refus explicites ---------------------------------------------------


def _mutate(name, path, value):
    spec = copy.deepcopy(problem(name))
    node = spec
    for key in path[:-1]:
        node = node[key]
    node[path[-1]] = value
    return spec


@pytest.mark.parametrize(
    "name,path,value,motif",
    [
        ("forage-petrolier.json", ("priors", "petrole"), Fraction(1, 2), "priors != 1"),
        ("forage-petrolier.json", ("priors", "petrole"), Fraction(-1, 10), "prior negatif"),
        (
            "forage-petrolier.json",
            ("likelihood", "positif", "petrole"),
            Fraction(1, 2),
            "vraisemblance != 1",
        ),
        (
            "forage-petrolier.json",
            ("likelihood", "positif", "petrole"),
            Fraction(-1, 10),
            "vraisemblance negative",
        ),
        ("forage-petrolier.json", ("test_cost",), Fraction(-1), "cout negatif"),
        ("forage-petrolier.json", ("test_cost",), "60000", "valeur non numerique"),
    ],
)
def test_refus_explicites(name, path, value, motif):
    spec = _mutate(name, path, value)
    with pytest.raises(AdapterError):
        build_instance(spec)


def test_refus_cle_manquante():
    spec = copy.deepcopy(problem("forage-petrolier.json"))
    del spec["likelihood"]
    with pytest.raises(AdapterError, match="likelihood"):
        build_instance(spec)


def test_refus_utilite_manquante_pour_un_etat():
    spec = copy.deepcopy(problem("forage-petrolier.json"))
    del spec["utilities"]["forer"]["pas_petrole"]
    with pytest.raises(AdapterError, match="utilite manquante"):
        build_instance(spec)


def test_signal_impossible_contribue_zero_et_reste_factorise():
    # signal "positif" de masse nulle : legal (ce n'est pas un poids invalide),
    # sa colonne jointe est nulle et sa contribution vaut exactement zero.
    spec = copy.deepcopy(problem("forage-non-informatif.json"))
    spec["likelihood"] = {
        "positif": {"petrole": 0, "pas_petrole": 0},
        "negatif": {"petrole": 1, "pas_petrole": 1},
    }
    inst = build_instance(spec)
    assert inst.p == ((0, 3), (0, 7))
    assert inst.factored == ((3, 7), (0, 1))
    assert evaluate(inst)["evsi_raw"] == 0


def test_corruption_de_la_table_divergence_de_la_reference():
    # Une corruption infime doit changer la valeur, jamais etre blanchie par un
    # arrondi : la conversion est exacte, donc 0.01 de vraisemblance se voit.
    spec = _mutate(
        "forage-petrolier.json", ("likelihood", "positif", "petrole"), Fraction(89, 100)
    )
    # la colonne ne somme plus a 1 : refus explicite plutot qu'acceptation muette
    with pytest.raises(AdapterError, match="ne somme pas exactement a 1"):
        build_instance(spec)


def test_corruption_normalisee_change_la_valeur():
    # corruption qui reste normalisee : 0.9/0.1 -> 0.89/0.11 cote petrole
    spec = copy.deepcopy(problem("forage-petrolier.json"))
    spec["likelihood"]["positif"]["petrole"] = Fraction(89, 100)
    spec["likelihood"]["negatif"]["petrole"] = Fraction(11, 100)
    values = evaluate(build_instance(spec))
    assert values["evsi_raw"] != 253000
    assert values["evsi_raw"] < 253000


# --- 3. parite avec le module Lean committe --------------------------------


def test_le_module_lean_existe():
    assert LEAN_MODULE.is_file(), f"module Lean absent : {LEAN_MODULE}"


def test_bloc_genere_identique_au_module_committe():
    texte = LEAN_MODULE.read_text(encoding="utf-8")
    debut = texte.index(BLOCK_BEGIN)
    fin = texte.index(BLOCK_END) + len(BLOCK_END)
    attendu = emit_block(bench_instances())
    assert texte[debut:fin].strip() == attendu.strip(), (
        "le bloc d'instances du module Lean diverge de l'adaptateur : "
        "regenerer avec `python lean_voi_adapter.py problems/*.json --emit`"
    )


@pytest.mark.parametrize(
    "theoreme,attendu",
    [
        ("valueNoisyNoInfo benchForagePetrolier", "20000000"),
        ("valueNoisySignal benchForagePetrolier", "45300000"),
        ("valueNoisyPerfect benchForagePetrolier", "59000000"),
        ("evsiRaw benchForagePetrolier", "25300000"),
        ("evsiNet benchForagePetrolier 6000000", "19300000"),
        ("valueNoisyPerfect benchForageNonInformatif", "11800000"),
        ("evsiNet benchForageNonInformatif 1200000", "-1200000"),
    ],
)
def test_nombres_des_theoremes_lean_coincident_avec_l_adaptateur(theoreme, attendu):
    texte = LEAN_MODULE.read_text(encoding="utf-8")
    assert f"{theoreme} = {attendu}" in texte, (
        f"le module Lean n'annonce pas `{theoreme} = {attendu}`"
    )


def test_le_module_lean_certifie_le_zero_par_le_theoreme():
    # la preuve du zero doit invoquer le critere d'Evans, pas seulement `decide`
    texte = LEAN_MODULE.read_text(encoding="utf-8")
    assert "valueNoisySignal_eq_valueNoisyNoInfo_of_factored" in texte
    assert "Factored benchForageNonInformatif" in texte


def test_les_deux_moteurs_du_banc_confirment_la_valeur_exacte():
    comparaison = json.loads((VOI / "comparison.json").read_text(encoding="utf-8"))
    tolerance = comparaison["tolerance"]["utility_abs"]
    exact = evaluate(build_instance(problem("forage-petrolier.json")))["evsi_raw"]
    # On compare la valeur MACHINE du moteur, pas la chaine d'affichage : la
    # ligne `rows` porte un rendu arrondi au centime ("253000.00"), et
    # l'assertion sur cette chaine certifierait le formateur, pas le moteur
    # (reserve de la revue structurelle du 25/10).
    sorties = comparaison["problems"]["forage-petrolier"]["outputs"]
    infer_net = sorties["infer_net"]["evsi_brute"]
    pymc = sorties["pymc"]["evsi_brute"]
    # L'ecart d'Infer.NET est du bruit de flottant (6e-11 sur la valeur
    # brute) ; 1e-6 laisse le bruit visible sans tolérer une derive.
    assert abs(infer_net - float(exact)) <= 1e-6, (
        f"Infer.NET doit rendre la valeur exacte, ecart {infer_net - float(exact)}"
    )
    assert abs(pymc - float(exact)) <= tolerance, "PyMC doit rester dans la tolerance"
    # La ligne `rows` reste ce qu'elle est : un rendu humain, coherent avec
    # la valeur machine.
    lignes = {
        row["field"]: row
        for row in comparaison["problems"]["forage-petrolier"]["rows"]
    }
    assert float(lignes["evsi_brute"]["infer_net"]) == round(float(exact), 2)
