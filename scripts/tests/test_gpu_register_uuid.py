"""Temoin : l'admission GPU designe la CARTE, pas son emplacement.

L'organe `scripts/ci/gpu_register.py` publiait une commande de lancement
formee d'un **index** (`CUDA_VISIBLE_DEVICES=2`). L'index ne designe pas une
carte : il designe un **emplacement**, dans une enumeration qui n'est pas
celle du runtime CUDA.

Mesure du 2026-12-29 sur cette machine (env `coursia-ml-training`, torch
2.11.0+cu126, `CUDA_DEVICE_ORDER=PCI_BUS_ID`) :

    CUDA_VISIBLE_DEVICES=2                       -> 0 device
    CUDA_VISIBLE_DEVICES=1                       -> 1 device (b2d7d542)
    CUDA_VISIBLE_DEVICES=GPU-b2d7d542-...        -> 1 device (b2d7d542)
    CUDA_VISIBLE_DEVICES=GPU-00000000-0000-...   -> 0 device (temoin negatif)

Les deux enumerations divergent parce que le GPU 1 est PERDU : `nvidia-smi`
lui garde un emplacement, le runtime CUDA ne le voit pas et renumerote les
autres. La commande publiee rendait donc **zeros devices** -- et elle
l'aurait fait pour une carte echangee : un echange physique inverse l'index
et l'identite.

Ce fichier temoigne la correction. Il **echoue avant** elle :

- `mesurer` ne prenait pas d'identite (TypeError) ;
- le registre ne publiait ni identite ni commande par identite ;
- la CLI ne knew pas `--gpu-uuid` (argparse, pas le refus de l'organe).

Et il **passe apres**. Le temoin negatif (un identite absente est refuse,
sans repli sur un index) est accompagne de son **controle anti-vacuite** :
le meme chemin, avec un identite presente, produit un registre -- sans lui,
un refus pourrait n'etre qu'un harnais casse.
"""
import importlib.util
import subprocess
import sys
import types
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
CI_DIR = HERE.parent / "ci"
MODULE_PATH = CI_DIR / "gpu_register.py"

if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))


def _load_module():
    spec = importlib.util.spec_from_file_location(
        "gpu_register_witness_uuid", MODULE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


mod = _load_module()

GIB = 2 ** 30

#: Les deux cartes de la machine au 2026-12-29, avec l'emplacement
#: nvidia-smi de chacune. L'index CUDA de la carte `b2d7d542` est 1 (le
#: GPU 1 est perdu, le runtime renumerote), son index nvidia-smi est 2.
CARTE_BONNE = {
    "uuid": "GPU-b2d7d542-280b-79f8-2d92-56e57409784d",
    "index": 2,
    "used": 20656,
    "total": 24564,
    "bus": "00000000:72:00.0",
    "util": 98,
}
CARTE_AUTRE = {
    "uuid": "GPU-4100579c-0723-9ba3-0123-e9e439ec1636",
    "index": 0,
    "used": 21793,
    "total": 24564,
    "bus": "00000000:01:00.0",
    "util": 99,
}


def simuler_machine(monkeypatch, cartes, uuid_liste=None):
    """Remplace `subprocess` de l'organe par une maquette de machine.

    `cartes` est la liste des devices visibles (dictionnaires `uuid`,
    `index`, `used`, `total`, `bus`, `util`). `uuid_liste` permet de rendre
    une AUTRE liste a la lecture des identites : c'est ainsi qu'on simule un
    echange de carte entre la resolution et la mesure.

    Rend la liste des commandes emises.
    """
    appels: list[list[str]] = []

    def run(argv: list[str], **_kwargs) -> subprocess.CompletedProcess:
        appels.append(list(argv))
        assert argv[0] == "nvidia-smi"
        if "pmon" in argv:
            return subprocess.CompletedProcess(argv, 0, "# aucun processus\n", "")
        requete = next((arg for arg in argv
                        if arg.startswith("--query-gpu=")), None)
        assert requete is not None, f"lecture nvidia-smi non simulee : {argv}"
        champs = requete.split("=", 1)[1].split(",")
        if champs == ["uuid", "index"]:
            source = uuid_liste if uuid_liste is not None else cartes
            lignes = "\n".join(f"{c['uuid']}, {c['index']}" for c in source)
            return subprocess.CompletedProcess(argv, 0, lignes + "\n", "")
        identifiant = next((arg for arg in argv
                            if arg.startswith("--id=")), None)
        assert identifiant is not None, f"device non demande : {argv}"
        index = int(identifiant.split("=", 1)[1])
        carte = next((c for c in cartes if c["index"] == index), None)
        if carte is None:
            return subprocess.CompletedProcess(argv, 9, "", "device absent\n")
        valeurs = {
            "memory.used": str(carte["used"]),
            "memory.total": str(carte["total"]),
            "pci.bus_id": carte["bus"],
            "utilization.gpu": str(carte["util"]),
            "uuid": carte.get("uuid", ""),
        }
        ligne = ", ".join(valeurs[champ] for champ in champs) + "\n"
        return subprocess.CompletedProcess(argv, 0, ligne, "")

    monkeypatch.setattr(mod, "subprocess", types.SimpleNamespace(run=run))
    monkeypatch.setattr(mod, "lire_paire",
                        lambda: mod.Pair(280 * GIB, 383 * GIB))
    monkeypatch.setattr(mod, "lire_disque", lambda chemin="D:/": 101.2)
    return appels


# --------------------------------------------------------------------------
# Le registre : la carte est designee par son identite
# --------------------------------------------------------------------------
def test_le_registre_designe_la_carte_par_son_identite(monkeypatch):
    """La commande publiee nomme l'identite de la carte mesuree."""
    simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE])
    mesure = mod.mesurer(2)
    texte = mod.render(mesure)
    assert CARTE_BONNE["uuid"] in texte
    assert f"CUDA_VISIBLE_DEVICES={CARTE_BONNE['uuid']}" in texte


def test_le_registre_ne_publie_plus_de_commande_par_emplacement(monkeypatch):
    """Le temoin NEGATIF de la correction.

    La commande par index est celle qui rendait zero device : sa presence
    dans le registre est le defaut, son absence l'invariant.
    """
    simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE])
    texte = mod.render(mod.mesurer(2))
    assert "CUDA_VISIBLE_DEVICES=2" not in texte
    assert "CUDA_DEVICE_ORDER=PCI_BUS_ID" in texte


def test_le_json_publie_l_identite_et_la_commande(monkeypatch, capsys):
    """La forme JSON est l'entree des autres organes : elle porte l'identite."""
    simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE])
    assert mod.main(["--json"]) == 0
    import json
    charge = json.loads(capsys.readouterr().out)
    assert charge["gpu_uuid"] == CARTE_BONNE["uuid"]
    assert charge["gpu_env"].endswith(CARTE_BONNE["uuid"])


# --------------------------------------------------------------------------
# L'admission par identite : la carte ou elle se trouve
# --------------------------------------------------------------------------
def test_l_admission_par_identite_measure_la_carte_ou_elle_se_trouve(monkeypatch):
    """Le temoin DU DEFAUT : apres un echange, l'index change, l'identite non.

    La bonne carte est ici a l'emplacement nvidia-smi 1 (echange simule) :
    une admission par index la mesurerait par un autre chemin, une admission
    par identite la trouve.
    """
    carte = dict(CARTE_BONNE, index=1)
    simuler_machine(monkeypatch, [CARTE_AUTRE, carte])
    mesure = mod.mesurer(gpu_uuid=CARTE_BONNE["uuid"])
    assert mesure.gpu_index == 1
    assert mesure.gpu_uuid == CARTE_BONNE["uuid"]


def test_un_identite_absente_de_la_machine_est_refusee_sans_repli(monkeypatch):
    """Le temoin NEGATIF de l'admission : pas de repli sur un index.

    Un identite absente ne doit pas devenir « le GPU 2 » : la regie
    lancerait alors sur une autre carte que celle demandee.
    """
    simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE])
    with pytest.raises(RuntimeError) as echec:
        mod.mesurer(gpu_uuid="GPU-00000000-0000-0000-0000-000000000000")
    message = str(echec.value)
    assert "GPU-00000000-0000-0000-0000-000000000000" in message
    assert "absente" in message
    # Le refus nomme les identites VUES : sans cela, l'operateur ne sait pas
    # quelle carte la machine porte reellement.
    assert CARTE_BONNE["uuid"] in message


def test_l_admission_par_identite_refuse_si_la_carte_a_change(monkeypatch):
    """L'echange survenu ENTRE la resolution et la mesure est un refus.

    C'est la course que l'echange du 2026-12-30 rend possible : la carte
    demandee a ete mesuree, mais ce n'est plus elle.
    """
    simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE],
                    uuid_liste=[CARTE_AUTRE, dict(CARTE_BONNE, index=0)])
    with pytest.raises(RuntimeError) as echec:
        mod.mesurer(gpu_uuid=CARTE_BONNE["uuid"])
    assert CARTE_BONNE["uuid"] in str(echec.value)


def test_la_cli_refusee_publie_un_refus_et_non_un_registre(monkeypatch, capsys):
    """La CLI refuse en ecrivant `REFUS` sur la sortie d'erreur, sans registre.

    Un registre produit malgre un refus serait pire que le refus : il
    publierait une admission.
    """
    simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE])
    code = mod.main(["--gpu-uuid", "GPU-00000000-0000-0000-0000-000000000000"])
    capture = capsys.readouterr()
    assert code == 2
    assert "REFUS" in capture.err
    assert "Registre GPU" not in capture.out


def test_la_cli_refuse_un_uuid_vide_sans_repli_sur_index(monkeypatch, capsys):
    """Un UUID fourni mais vide ne peut pas se rabattre sur l'index par defaut."""
    appels = simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE])
    code = mod.main(["--gpu-uuid", ""])
    capture = capsys.readouterr()
    assert code == 2
    assert "REFUS" in capture.err
    assert "Registre GPU" not in capture.out
    # Seule la resolution d'identite est faite; aucun GPU n'est mesure par index.
    assert len(appels) == 1
    assert "--query-gpu=uuid,index" in appels[0]


# --------------------------------------------------------------------------
# Le controle anti-vacuite : le refus vient de l'identite, pas du harnais
# --------------------------------------------------------------------------
def test_le_meme_chemin_avec_un_identite_presente_produit_un_registre(
        monkeypatch, capsys):
    """Le CONTROLE du temoin negatif.

    Sans lui, le refus de l'identite absente ne prouverait rien : il
    pourrait venir d'un harnais casse (une maquette qui repond mal, une
    lecture qui echoue) et non de la regle. Ici, le meme chemin, avec un
    identite presente, produit bien un registre.
    """
    simuler_machine(monkeypatch, [CARTE_AUTRE, CARTE_BONNE])
    assert mod.main(["--gpu-uuid", CARTE_BONNE["uuid"]]) == 0
    capture = capsys.readouterr()
    assert "Registre GPU" in capture.out
    assert f"CUDA_VISIBLE_DEVICES={CARTE_BONNE['uuid']}" in capture.out


def test_l_identite_illisible_leve_plutot_que_d_etre_publiee_vide(monkeypatch):
    """Une lecture qui ne rend pas l'identite est un echec, pas une carte
    sans nom : le registre ne doit pas pouvoir designer un emplacement en
    silence."""
    carte = {key: valeur for key, valeur in CARTE_BONNE.items()
             if key != "uuid"}
    simuler_machine(monkeypatch, [carte])
    with pytest.raises(RuntimeError) as echec:
        mod.mesurer(2)
    assert "identite" in str(echec.value)


def test_sans_identite_le_registre_le_declaire_et_signale_l_emplacement(
        monkeypatch):
    """Le registre qui n'a pas d'identite le dit, et dit que sa commande
    designe un emplacement.

    Le repli sur la forme par index est tolere -- il vaut mieux un index
    nomme comme tel qu'une commande muette -- mais il ne doit jamais se
    presenter comme la designation d'une carte.
    """
    mesure = mod.Measure(
        pair=mod.Pair(280 * GIB, 383 * GIB),
        gpu_index=2,
        gpu_used_mib=40,
        gpu_total_mib=24564,
        gpu_bus_id="00000000:72:00.0",
        gpu_compute_processes=0,
        gpu_util_pct=0,
        disk_free_gib=101.2,
        timestamp_utc="2026-12-29T01:25Z",
    )
    texte = mod.render(mesure)
    assert "identite non lue" in texte
    assert "emplacement" in texte
    assert "CUDA_VISIBLE_DEVICES=2" in texte


def test_un_registre_au_format_ancien_n_echappe_pas_au_controle(monkeypatch):
    """Le controle de l'etat ne doit pas s'appliquer en silence.

    La ligne du device porte desormais l'identite ; une ligne au format
    ancien n'est plus lisible par le controle de coherence. Un registre qui
    s'echappe au controle n'est pas un registre valide : il doit le dire,
    plutot que de passer pour controle.
    """
    ancien = (
        "Registre GPU — lane `myia-ai-01:CoursIA-2` — 2026-12-20T04:32Z\n\n"
        "**GPU 2 (le mien) : reserve mais inactif.** 40 Mio sur 24 564 Mio "
        "utilises (0,2 %), utilisation du device : **0 %**, processus de calcul "
        "(type `C`) sur ce device : aucun (bus `00000000:72:00.0`).\n\n"
        "- charge de commit de l'hote : `Win32_PerfFormattedData_PerfOS_Memory` "
        "= **280,0 Go / 383,0 Go = 73,1 %**, soit une **marge de 103,0 Go**.\n"
    )
    ecarts = mod.divergences(ancien)
    assert any("ligne du device" in ecart for ecart in ecarts)
    # La paire, elle, est coherente : l'ecart ne vient pas d'elle.
    assert not any("pourcentage" in ecart for ecart in ecarts)
