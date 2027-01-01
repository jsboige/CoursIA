"""Tests de l'organe de localisation de l'operation compilee (#31209).

Le module est charge par chemin : `scripts/research/` n'est pas sur le
`sys.path` du depot, et l'organe doit rester importable sans PyTensor
(les imports de la pile lourde sont faits dans le processus de sondage).
"""

import importlib.util
from pathlib import Path

import pytest


REPO_ROOT = Path(__file__).resolve().parents[2]
MODULE_PATH = REPO_ROOT / "scripts" / "research" / "pytensor_op_localisation.py"


def _load_module():
    spec = importlib.util.spec_from_file_location("pytensor_op_localisation", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


op_localisation = _load_module()


def _state(nodes, logp):
    """Construit un etat de sondage minimal (forme du JSON ecrit par `probe`)."""
    return {"nodes": nodes, "logp": logp}


def _node(index, op, values, inputs=()):
    return {
        "index": index,
        "op": op,
        "inputs": list(inputs),
        "input_indices": [],
        "values": list(values),
    }


def test_compare_states_nomme_la_source_et_les_consommateurs():
    cold = _state(
        [
            _node(0, "Composite{source}", ["0x1.0p+0", "0x1.0p+0"]),
            _node(1, "Composite{consommateur}", ["0x1.0p+0", "0x1.0p+0"], ["Composite{source}"]),
        ],
        ["0x1.0p+0", "0x1.0p+0"],
    )
    warm = _state(
        [
            _node(0, "Composite{source}", ["0x1.0000000000001p+0", "0x1.0p+0"]),
            _node(
                1,
                "Composite{consommateur}",
                ["0x1.0000000000001p+0", "0x1.0p+0"],
                ["Composite{source}"],
            ),
        ],
        ["0x1.0000000000001p+0", "0x1.0p+0"],
    )
    comparaison = op_localisation.compare_states(cold, warm)
    assert comparaison["graph_signatures_identical"] is True
    assert comparaison["n_nodes_differing"] == 2
    # La source est le noeud dont AUCUNE entree ne differe ; l'autre herite.
    assert [node["index"] for node in comparaison["source_nodes"]] == [0]
    assert [node["index"] for node in comparaison["consumer_nodes"]] == [1]
    assert comparaison["n_logp_differing"] == 1
    assert comparaison["max_ulp_logp"] == 1.0


def test_compare_states_appaire_par_signature_et_non_par_indice():
    """L'ordre des noeuds varie d'un processus a l'autre : l'appariement est
    structurel. Un appariement par indice comparerait des noeuds sans
    rapport et designerait une source fausse."""
    cold = _state(
        [
            _node(0, "Composite{source}", ["0x1.0p+0"]),
            _node(1, "Composite{consommateur}", ["0x1.0p+0"], ["Composite{source}"]),
        ],
        ["0x1.0p+0"],
    )
    warm = _state(
        [
            _node(0, "Composite{consommateur}", ["0x1.0000000000001p+0"], ["Composite{source}"]),
            _node(1, "Composite{source}", ["0x1.0000000000001p+0"]),
        ],
        ["0x1.0000000000001p+0"],
    )
    comparaison = op_localisation.compare_states(cold, warm)
    assert comparaison["graph_signatures_identical"] is True
    assert comparaison["node_order_identical"] is False
    assert comparaison["n_nodes_differing"] == 2
    assert [node["op"] for node in comparaison["source_nodes"]] == ["Composite{source}"]
    assert [node["op"] for node in comparaison["consumer_nodes"]] == ["Composite{consommateur}"]


def test_compare_states_sans_ecart_ne_designe_aucune_source():
    cold = _state([_node(0, "Composite{identique}", ["0x1.0p+0"])], ["0x1.0p+0"])
    warm = _state([_node(0, "Composite{identique}", ["0x1.0p+0"])], ["0x1.0p+0"])
    comparaison = op_localisation.compare_states(cold, warm)
    assert comparaison["n_nodes_differing"] == 0
    assert comparaison["source_nodes"] == []
    assert comparaison["n_logp_differing"] == 0
    assert comparaison["max_ulp_logp"] == 0.0


def test_compare_states_signale_un_graphe_different():
    cold = _state([_node(0, "Composite{a}", ["0x1.0p+0"])], ["0x1.0p+0"])
    warm = _state([_node(0, "Composite{b}", ["0x1.0p+0"])], ["0x1.0p+0"])
    comparaison = op_localisation.compare_states(cold, warm)
    assert comparaison["graph_signatures_identical"] is False


def test_hex_ulp_mesure_la_distance_representable():
    assert op_localisation.hex_ulp("0x1.0p+0", "0x1.0p+0") == 0.0
    assert op_localisation.hex_ulp("0x1.0p+0", "0x1.0000000000001p+0") == 1.0
    assert op_localisation.hex_ulp("0x1.0p+0", "0x1.0000000000002p+0") == 2.0
    # `0x1.0p+1` vaut 2.0 : l'ecart est de 2**52 ulp, pas de 2.
    assert op_localisation.hex_ulp("0x1.0p+0", "0x1.0p+1") == float(2**52)


def test_scrub_machine_paths_retire_les_chemins_de_machine():
    texte = '{"flags": "base_compiledir=D:/machine/essai/default"}'
    scrube = op_localisation.scrub_machine_paths(texte, Path("D:/machine/essai"))
    assert "D:/machine" not in scrube
    assert "{OUT_DIR}" in scrube


def test_le_scrub_eface_la_forme_brute_du_chemin():
    """La forme brute est celle que porte l'agregat, pas la forme resolue.

    Sous Linux, `resolve()` d'un chemin Windows le prefixe par le repertoire
    courant : la forme resolue ne matche jamais la forme brute du JSON.
    """
    texte = '{"compiledir": "D:/machine/essai/default"}'
    scrube = op_localisation.scrub_machine_paths(texte, Path("D:/machine/essai"))
    assert scrube == '{"compiledir": "{OUT_DIR}/default"}'


def test_une_aiguille_sans_racine_ne_corrompt_pas_le_json():
    """Un dossier de travail sans racine ne remplace pas un mot partout."""
    texte = '{"note": "essai.reussi"}'
    scrube = op_localisation.scrub_machine_paths(texte, Path("essai"))
    assert scrube == texte


def test_assert_no_machine_path_refuse_un_chemin_absolu():
    with pytest.raises(SystemExit):
        op_localisation.assert_no_machine_path('{"p": "C:/Users/quelquun/x"}')
    op_localisation.assert_no_machine_path('{"p": "{OUT_DIR}/default"}')


def test_cache_inventory_est_relatif_au_dossier(tmp_path):
    (tmp_path / "numba").mkdir()
    (tmp_path / "numba" / "a.nbc").write_bytes(b"a")
    (tmp_path / "numba" / "b.nbi").write_bytes(b"bb")
    inventaire = op_localisation.cache_inventory(tmp_path)
    assert inventaire["n_files"] == 2
    assert all(
        not entry["path"].startswith(("/", "\\")) and ":" not in entry["path"]
        for entry in inventaire["files"]
    )
    # Le digest depend du contenu relatif, pas du chemin de la machine.
    autre = tmp_path.parent / "autre-cache"
    autre.mkdir()
    (autre / "numba").mkdir()
    (autre / "numba" / "a.nbc").write_bytes(b"a")
    (autre / "numba" / "b.nbi").write_bytes(b"bb")
    assert op_localisation.cache_inventory(autre)["digest"] == inventaire["digest"]
