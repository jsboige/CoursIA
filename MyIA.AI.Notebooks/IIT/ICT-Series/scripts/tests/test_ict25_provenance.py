"""Test de la provenance de la carte GPU dans le bloc d'environnement ICT-25.

Ce que ce test prouve
---------------------
  1. `selecteur_visible` rend le **premier** jeton de `CUDA_VISIBLE_DEVICES` :
     le runtime CUDA expose les jetons dans l'ordre qu'il les recoit, donc
     le premier est l'ordinal 0 -- la carte employee par le processus.
  2. Une designation par **identite** designe la carte qui porte cet
     identite ; le bloc `cuda` enregistre alors l'identite, le bus, le
     pilote, le nom et la capacite de calcul de **cette** carte.
  3. **Témoin négatif** : un identite que la machine ne porte pas donne
     « absent » partout -- jamais le nom ni la capacite d'une autre carte.
     C'est le défaut d'origine : `nvidia-smi` partait sans `-i` et la
     premiere ligne lue etait celle de la carte 0, si bien que le releve
     attribuait au pilote le nom et la capacite d'une autre carte.
  4. Un **ordinal hors bornes** ne designe aucune carte : « absent », pas la
     carte 0. Cas mesure le 2026-12-29 sur cette machine : deux cartes
     saines, `CUDA_VISIBLE_DEVICES=2` -> le runtime CUDA n'en voyait
     **aucune**, alors que l'ancien code lisait `nvidia-smi -i 2` et
     reportait les grandeurs d'une carte que le processus n'a pas vue.
  5. Symetrique du precedent, sous `CUDA_DEVICE_ORDER=PCI_BUS_ID` l'ordinal
     est le **rang par bus PCI parmi les cartes saines**, pas l'index
     nvidia-smi : `CUDA_VISIBLE_DEVICES=1` designe ici la carte de bus
     `72:00.0`, alors que l'index nvidia-smi 1 est la carte PERDUE.
  6. Sous un autre ordre d'enumeration, l'ordinal est l'index nvidia-smi.
  7. **Controle anti-vacuit** : le meme chemin de code, avec un identite
     present, produit une carte non absente -- les temoins « absent »
     ci-dessus ne passent pas par un chemin toujours-absent.

Le test n'a **aucune dependance lourde** (ni torch, ni transformers) et ne
touche pas au GPU : la lecture de la liste des cartes est remplacee par le
jeu des **deux cartes saines reellement mesurees** le 2026-12-29 sur cette
machine. La carte PERDUE (index nvidia-smi 1, bus 02:00.0) en est absente :
c'est exactement ce que rend la liste `nvidia-smi` sans `-i`, qui repond
(code 0) malgre la carte perdue. Il est executable par pytest et
directement (`python test_ict25_provenance.py`).
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS = HERE.parent
sys.path.insert(0, str(SCRIPTS))

import pytest  # noqa: E402

import ict25_records  # noqa: E402
from ict25_records import (  # noqa: E402
    carte_designee,
    environment_block,
    selecteur_visible,
)

#: Les deux cartes SAINES de la machine, mesurees le 2026-12-29
#: (`nvidia-smi --query-gpu=index,pci.bus_id,uuid,name,compute_cap,
#: driver_version`) : index, bus PCI, identite, nom, capacite et pilote
#: reels. La carte PERDUE (index nvidia-smi 1, bus 02:00.0) n'apparait pas
#: dans la liste que rend `nvidia-smi` sans `-i` : elle est donc absente du
#: jeu, comme elle l'est pour la commande reelle.
CARTE_BUS_01 = {
    "index": "0",
    "bus_id": "00000000:01:00.0",
    "uuid": "GPU-4100579c-0723-9ba3-0123-e9e439ec1636",
    "driver": "621.47",
    "name": "NVIDIA GeForce RTX 4090",
    "compute_cap": "8.9",
}
CARTE_BUS_72 = {
    "index": "2",
    "bus_id": "00000000:72:00.0",
    "uuid": "GPU-b2d7d542-280b-79f8-2d92-56e57409784d",
    "driver": "621.47",
    "name": "NVIDIA GeForce RTX 4090",
    "compute_cap": "8.9",
}
CARTES_SAINES = [CARTE_BUS_01, CARTE_BUS_72]

#: Un identite que la machine ne porte pas.
IDENTITE_ABSENTE = "GPU-00000000-0000-0000-0000-000000000000"


@pytest.fixture
def deux_cartes_saines(monkeypatch):
    """Remplace la lecture de `nvidia-smi` par le jeu des cartes saines."""
    monkeypatch.setattr(ict25_records, "_cartes_cuda",
                        lambda: [dict(c) for c in CARTES_SAINES])
    return CARTES_SAINES


def test_le_premier_jeton_designe_la_carte_du_processus():
    assert selecteur_visible("2") == "2"
    assert selecteur_visible("0,1") == "0"
    assert selecteur_visible(" 1 , 0") == "1"
    assert selecteur_visible(CARTE_BUS_72["uuid"]) == CARTE_BUS_72["uuid"]
    assert selecteur_visible("") is None
    assert selecteur_visible(" , ") is None


def test_une_identite_designe_la_carte_qui_la_porte(deux_cartes_saines):
    carte, base = carte_designee(CARTE_BUS_72["uuid"], "PCI_BUS_ID")
    assert base == "identite"
    assert carte is not None
    assert carte["uuid"] == CARTE_BUS_72["uuid"]
    assert carte["bus_id"] == "00000000:72:00.0"
    assert carte["compute_cap"] == "8.9"


def test_une_identite_inconnue_ne_designe_aucune_carte(deux_cartes_saines):
    carte, base = carte_designee(IDENTITE_ABSENTE, "PCI_BUS_ID")
    assert carte is None
    assert base == "absente"


def test_un_ordinal_hors_bornes_ne_designe_aucune_carte(deux_cartes_saines):
    # Deux cartes saines : l'ordinal 2 du runtime CUDA n'en designe aucune.
    carte, base = carte_designee("2", "PCI_BUS_ID")
    assert carte is None
    assert base == "absente"


def test_sous_pci_bus_id_l_ordinal_est_le_rang_par_bus(deux_cartes_saines):
    # Les deux cartes saines se rangent par bus : 01:00.0 puis 72:00.0.
    # L'ordinal 1 designe donc la carte de bus 72:00.0, dont l'index
    # nvidia-smi est 2 -- l'index nvidia-smi 1 est la carte PERDUE.
    carte, base = carte_designee("1", "PCI_BUS_ID")
    assert base == "ordinal-cuda-pci-bus"
    assert carte is not None
    assert carte["uuid"] == CARTE_BUS_72["uuid"]


def test_sous_un_autre_ordre_l_ordinal_est_l_index_nvidia_smi(monkeypatch):
    # Jeu a trois cartes : les deux ordres divergent (l'index nvidia-smi 0
    # est la carte de bus 72:00.0, le rang par bus 0 est la carte de bus
    # 01:00.0).
    cartes = [
        {"index": "0", "bus_id": "00000000:72:00.0",
         "uuid": "GPU-aaaaaaaa-0000-0000-0000-000000000000",
         "driver": "560.94", "name": "A", "compute_cap": "8.9"},
        {"index": "1", "bus_id": "00000000:01:00.0",
         "uuid": "GPU-bbbbbbbb-0000-0000-0000-000000000000",
         "driver": "560.94", "name": "B", "compute_cap": "8.6"},
    ]
    monkeypatch.setattr(ict25_records, "_cartes_cuda", lambda: list(cartes))
    par_bus, base_bus = carte_designee("0", "PCI_BUS_ID")
    par_index, base_index = carte_designee("0", "FASTEST_FIRST")
    assert base_bus == "ordinal-cuda-pci-bus"
    assert base_index == "index-nvidia-smi"
    assert par_bus["uuid"] == "GPU-bbbbbbbb-0000-0000-0000-000000000000"
    assert par_index["uuid"] == "GPU-aaaaaaaa-0000-0000-0000-000000000000"


def test_le_bloc_cuda_enregistre_la_carte_mesuree(deux_cartes_saines,
                                                  monkeypatch):
    monkeypatch.setenv("CUDA_VISIBLE_DEVICES", CARTE_BUS_72["uuid"])
    monkeypatch.setenv("CUDA_DEVICE_ORDER", "PCI_BUS_ID")
    cuda = environment_block(packages=(), pilot_files=())["cuda"]
    assert cuda["uuid"] == CARTE_BUS_72["uuid"]
    assert cuda["bus_id"] == "00000000:72:00.0"
    assert cuda["driver"] == "621.47"
    assert cuda["device_name"] == "NVIDIA GeForce RTX 4090"
    assert cuda["compute_capability"] == "8.9"
    assert cuda["resolution"] == "identite"
    assert cuda["selector"] == CARTE_BUS_72["uuid"]


def test_le_bloc_cuda_ne_reporte_rien_d_une_carte_absente(deux_cartes_saines,
                                                            monkeypatch):
    monkeypatch.setenv("CUDA_VISIBLE_DEVICES", IDENTITE_ABSENTE)
    monkeypatch.setenv("CUDA_DEVICE_ORDER", "PCI_BUS_ID")
    cuda = environment_block(packages=(), pilot_files=())["cuda"]
    assert cuda["uuid"] == "absent"
    assert cuda["bus_id"] == "absent"
    assert cuda["driver"] == "absent"
    assert cuda["device_name"] == "absent"
    assert cuda["compute_capability"] == "absent"
    assert cuda["resolution"] == "absente"


def test_un_ordinal_hors_bornes_ne_reporte_pas_une_autre_carte(
        deux_cartes_saines, monkeypatch):
    # L'ancien code lisait `nvidia-smi -i 2` et reportait les grandeurs de
    # la carte d'index nvidia-smi 2 -- carte que le processus ne voyait
    # pas, l'ordinal 2 du runtime CUDA n'en designant aucune.
    monkeypatch.setenv("CUDA_VISIBLE_DEVICES", "2")
    monkeypatch.setenv("CUDA_DEVICE_ORDER", "PCI_BUS_ID")
    cuda = environment_block(packages=(), pilot_files=())["cuda"]
    assert cuda["device_name"] == "absent"
    assert cuda["compute_capability"] == "absent"
    assert cuda["uuid"] == "absent"
    assert cuda["resolution"] == "absente"


def test_le_bloc_cuda_designe_le_rang_par_bus_et_non_l_index_nvidia_smi(
        deux_cartes_saines, monkeypatch):
    # L'index nvidia-smi 1 est la carte PERDUE : `nvidia-smi -i 1` ne
    # repondait pas (code 6). Le runtime CUDA, lui, voyait la carte de bus
    # 72:00.0 sous l'ordinal 1. L'ancien code rendait donc « absent » pour
    # un run qui utilisait une carte ; le nouveau rend la carte vue.
    monkeypatch.setenv("CUDA_VISIBLE_DEVICES", "1")
    monkeypatch.setenv("CUDA_DEVICE_ORDER", "PCI_BUS_ID")
    cuda = environment_block(packages=(), pilot_files=())["cuda"]
    assert cuda["uuid"] == CARTE_BUS_72["uuid"]
    assert cuda["bus_id"] == "00000000:72:00.0"
    assert cuda["resolution"] == "ordinal-cuda-pci-bus"


def test_controle_anti_vacuit_le_meme_chemin_donne_une_carte(
        deux_cartes_saines, monkeypatch):
    # Les temoins « absent » ci-dessus ne doivent pas provenir d'un chemin
    # toujours absent : le meme code, avec un selecteur present, donne une
    # carte mesuree.
    monkeypatch.setenv("CUDA_VISIBLE_DEVICES", CARTE_BUS_01["uuid"])
    monkeypatch.setenv("CUDA_DEVICE_ORDER", "PCI_BUS_ID")
    cuda = environment_block(packages=(), pilot_files=())["cuda"]
    assert cuda["uuid"] == CARTE_BUS_01["uuid"]
    assert cuda["device_name"] == "NVIDIA GeForce RTX 4090"
    assert cuda["compute_capability"] == "8.9"


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-v"]))
