"""Temoin du registre GPU de la lane : `scripts/ci/gpu_register.py`.

L'organe rend le registre de la regie du GPU 2 (perimetre propre de
`myia-ai-01:CoursIA-2`) et **controle** un registre redige. Le defaut qu'il
traite est mesure : deux posts du 2026-12-20 ont quote la RAM **physique**
(80,6 % puis 84,0 %) au lieu de la charge de **commit** (71,5 % a la meme
minute), et un autre a publie 71,1 Go de marge pour une paire qui en donnait
109,4 Go.

Le temoin verifie trois choses :

- la **coherence structurelle** : le pourcentage et la marge sont DERIVES de
  la meme paire, il n'existe aucun chemin pour fournir une marge etrangere ;
- le **controle** : un registre qui cite une autre grandeur, ou une marge
  venue d'une autre paire, est refuse ;
- la **lecture** : la phrase sur le plafond de sante suit la paire, et un
  echec de nvidia-smi leve -- il n'est jamais publie comme une liste de
  processus vide ("reserve mais inactif").

Le temoin recalcule **lui-meme** les pourcentages et les marges a partir des
nombres publies : il ne fait pas confiance au controleur de l'organe (le
produit ne verifie pas le produit).

Run: python -m pytest scripts/tests/test_gpu_register.py -q
"""
from __future__ import annotations

import dataclasses
import importlib.util
import re
import subprocess
import sys
import types
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
CI_DIR = SCRIPTS_DIR / "ci"
MODULE_PATH = CI_DIR / "gpu_register.py"

if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))


def _load_module():
    spec = importlib.util.spec_from_file_location("gpu_register_witness", MODULE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


mod = _load_module()

GIB = 2 ** 30

#: Les parseurs du temoin -- **independants** de ceux de l'organe.
PAIR_RE = re.compile(
    r"(\d+(?:[.,]\d+)?)\s*Go\s*/\s*(\d+(?:[.,]\d+)?)\s*Go\s*=\s*(\d+(?:[.,]\d+)?)\s*%")
MARGIN_RE = re.compile(r"marge de\s*(\d+(?:[.,]\d+)?)\s*Go", re.IGNORECASE)
GPU_RE = re.compile(r"([\d\s]+?)\s*Mio sur\s*([\d\s]+?)\s*Mio")


def nombre(mot: str) -> float:
    return float(mot.replace(",", ".").replace(" ", ""))


def paire_publiee(texte: str) -> tuple[float, float, float]:
    trouve = PAIR_RE.search(texte)
    assert trouve is not None, "le registre ne publie pas de paire"
    return nombre(trouve.group(1)), nombre(trouve.group(2)), nombre(trouve.group(3))


def marge_publiee(texte: str) -> float:
    trouve = MARGIN_RE.search(texte)
    assert trouve is not None, "le registre ne publie pas de marge"
    return nombre(trouve.group(1))


def mesure_fictive(**kwargs) -> object:
    """Une mesure complete, sans lecture reelle.

    Le champ `gpu_util_pct` n'est fourni que si l'organe le declare : le
    temoin doit alors s'exercer sur les DEUX versions de l'organe (avant /
    apres le correctif), et un champ inconnu ferait tomber en cascade des
    temoins qui ne concernent pas le defaut vise.
    """
    defauts = dict(
        pair=mod.Pair(280 * GIB, 383 * GIB, channel="reference"),
        gpu_index=2, gpu_uuid="GPU-b2d7d542-280b-79f8-2d92-56e57409784d",
        gpu_used_mib=40,
        gpu_total_mib=24564,
        gpu_bus_id="00000000:72:00.0",
        gpu_compute_processes=0,
        disk_free_gib=101.2,
        timestamp_utc="2026-12-20T10:43Z",
        lane="myia-ai-01:CoursIA-2",
    )
    defauts.update(kwargs)
    if "gpu_util_pct" not in defauts:
        if any(f.name == "gpu_util_pct" for f in dataclasses.fields(mod.Measure)):
            defauts["gpu_util_pct"] = 0
    if "gpu_dda_clients" not in defauts:
        if any(f.name == "gpu_dda_clients" for f in dataclasses.fields(mod.Measure)):
            defauts["gpu_dda_clients"] = 0
    return mod.Measure(**defauts)


# --------------------------------------------------------------------------
# La paire : une seule source pour le pourcentage ET la marge
# --------------------------------------------------------------------------
def test_un_plafond_nul_est_refuse():
    try:
        mod.Pair(10, 0)
    except ValueError as exc:
        assert "plafond" in str(exc)
    else:
        raise AssertionError("un plafond nul doit etre refuse")


def test_un_engagement_negatif_est_refuse():
    try:
        mod.Pair(-1, 100)
    except ValueError as exc:
        assert "negatif" in str(exc)
    else:
        raise AssertionError("un engagement negatif doit etre refuse")


def test_un_engagement_au_dela_du_plafond_est_refuse():
    """Une marge negative est une marge fausse : le couple est incoherent."""
    try:
        mod.Pair(200, 100)
    except ValueError as exc:
        assert "marge" in str(exc)
    else:
        raise AssertionError("un engagement au-dela du plafond doit etre refuse")


def test_la_marge_est_derivee_elle_ne_se_fournit_pas():
    """Aucun champ de la paire ne permet de porter une marge etrangere."""
    champs = {champ.name for champ in dataclasses.fields(mod.Pair)}
    assert champs == {"committed_bytes", "limit_bytes", "channel"}
    assert "margin" not in champs and "marge" not in champs


def test_le_pourcentage_decoule_du_couple():
    paire = mod.Pair(280 * GIB, 383 * GIB)
    assert paire.pct == round(100.0 * 280 / 383, 1)
    assert paire.margin_bytes == 103 * GIB
    assert abs(paire.committed_gib + paire.margin_gib - paire.limit_gib) < 1e-9


def test_le_plafond_de_sante_est_une_propriete_de_la_paire():
    assert mod.Pair(80 * GIB, 100 * GIB).sous_le_plafond is True
    assert mod.Pair(91 * GIB, 100 * GIB).sous_le_plafond is False


def test_une_vram_totale_nulle_est_refusee():
    mesure = mesure_fictive(gpu_total_mib=0)
    try:
        _ = mesure.gpu_used_pct
    except ValueError as exc:
        assert "VRAM" in str(exc)
    else:
        raise AssertionError("un total VRAM nul doit etre refuse")


# --------------------------------------------------------------------------
# Le rendu : ce qui est publie doit etre coherent
# --------------------------------------------------------------------------
def test_le_registre_publie_le_couple_le_pourcentage_et_la_marge():
    texte = mod.render(mesure_fictive())
    engagement, plafond, pct = paire_publiee(texte)
    marge = marge_publiee(texte)
    assert engagement == 280.0 and plafond == 383.0
    assert abs(pct - 100.0 * engagement / plafond) < 0.05
    assert abs(marge - (plafond - engagement)) < 0.05


def test_le_registre_publie_une_paire_unique():
    """Un registre qui publie deux couples se controle mal : il doit n'en
    publier qu'un, sinon le lecteur ne sait pas quelle paire governe."""
    texte = mod.render(mesure_fictive())
    assert len(PAIR_RE.findall(texte)) == 1
    assert len(MARGIN_RE.findall(texte)) == 1


def test_le_registre_nomme_l_instrument_et_le_canal():
    texte = mod.render(mesure_fictive())
    assert "CommittedBytes" in texte and "CommitLimit" in texte
    assert "canal reference" in texte
    assert "canal secours" in mod.render(
        mesure_fictive(pair=mod.Pair(280 * GIB, 383 * GIB, channel="secours")))


def test_le_registre_porte_la_garde_de_commande_du_gpu():
    """La garde nomme la CARTE, pas son emplacement (mesure du 29/12)."""
    texte = mod.render(mesure_fictive())
    assert "CUDA_DEVICE_ORDER=PCI_BUS_ID" in texte
    assert "CUDA_VISIBLE_DEVICES=GPU-b2d7d542-280b-79f8-2d92-56e57409784d" in texte


def test_le_registre_porte_l_etat_du_gpu_et_le_disque():
    texte = mod.render(mesure_fictive())
    trouve = GPU_RE.search(texte)
    assert trouve is not None
    assert nombre(trouve.group(1)) == 40
    assert nombre(trouve.group(2)) == 24564
    assert "101,2 Go libres" in texte


def test_un_device_tenu_par_des_clients_dda_seul_n_est_pas_occupe_via_la_cli(
        monkeypatch, capsys):
    """#34178 -- le temoin du defaut, mesure a l'instant.

    Les quatre clients du GPU 2 (mesures sur la machine le 24/12 08:35Z)
    sont des clients d'affichage : le pilote WDDM les rend `C+G`. L'organe
    d'avant les comptait comme des jobs de calcul et declarait le device
    « en usage » -- le device libre, refuse a l'admission. Sur la version
    corrigee, le device est « reserve mais inactif », et les clients sont
    nommes comme tels.
    """
    _mesure_simulee(monkeypatch, processus=None,
                    champs={**CHAMPS_GPU, "memory.used": "196",
                            "utilization.gpu": "0"})
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert "en usage" not in capture.out
    assert "reserve mais inactif" in capture.out
    assert "client(s) d'affichage (type `C+G`" in capture.out


def test_un_device_tenu_par_des_clients_dda_seul_n_est_pas_occupe():
    """Le meme verdict, lu sur la mesure -- sans passer par la CLI.

    L'etat vient de l'occupation, pas de la reponse de la CLI.
    """
    mesure = mesure_fictive(gpu_compute_processes=0, gpu_dda_clients=3,
                            gpu_util_pct=0, gpu_used_mib=196)
    assert mesure.device_occupe is False
    texte = mod.render(mesure)
    assert "en usage" not in texte
    assert "reserve mais inactif" in texte
    assert "client(s) d'affichage (type `C+G`" in texte


def test_un_job_de_calcul_reste_un_device_occupe():
    """La contre-mesure : le correctif ne doit pas rendre le registre aveugle.

    Un vrai job de calcul est rendu `C` par le pilote : il est compte, et le
    device reste « en usage ».
    """
    mesure = mesure_fictive(gpu_compute_processes=1, gpu_dda_clients=3,
                            gpu_util_pct=0)
    assert mesure.device_occupe is True
    assert "en usage" in mod.render(mesure)


def test_le_registre_porte_son_horodatage_utc():
    texte = mod.render(mesure_fictive())
    assert "2026-12-20T10:43Z" in texte


def test_le_registre_ne_publie_pas_de_pourcentage_de_ram_physique():
    """Le ratio de RAM physique (dwMemoryLoad) n'est pas la charge de commit.

    Le registre nomme la grandeur ; il ne doit jamais laisser croire que le
    ratio de RAM physique est la grandeur de decision.
    """
    texte = mod.render(mesure_fictive())
    assert "dwMemoryLoad" not in texte
    assert "RAM physique" not in texte


def test_le_registre_dit_le_plafond_depasse_pour_une_charge_qui_le_depasse():
    """Defaut releve sur la PR #33180 : le rendu disait TOUJOURS que le plafond
    de sante n'etait pas approche -- meme pour une paire engagee a 91 % d'un
    plafond a 90 %.

    Le temoin est independant de la propriete de l'organe : il recalcule la
    part engagee depuis les octets et la compare au seuil du mandat (90 %).
    """
    engagement, plafond = 91 * GIB, 100 * GIB
    part_engagee = round(100.0 * engagement / plafond, 1)
    assert mod.CEILING_PCT == 90.0
    assert part_engagee >= 90.0
    texte = mod.render(mesure_fictive(pair=mod.Pair(engagement, plafond)))
    assert "n'est pas approche" not in texte
    assert "est atteint ou depasse" in texte
    # Une seule paire, une seule marge : le controle accepte ce registre.
    assert len(PAIR_RE.findall(texte)) == 1
    assert len(MARGIN_RE.findall(texte)) == 1
    assert mod.divergences(texte) == []


def test_la_fronte_du_plafond_appartient_au_cote_atteint():
    """Sous le plafond, la phrase du regime sain ; a 90,0 % exactement, le
    plafond est dit atteint -- "sous 90 %" est strict, et la phrase aussi."""
    sous = mod.render(mesure_fictive(pair=mod.Pair(89 * GIB, 100 * GIB)))
    assert "n'est pas approche" in sous
    assert "est atteint ou depasse" not in sous
    frontiere = mod.render(mesure_fictive(pair=mod.Pair(90 * GIB, 100 * GIB)))
    assert "est atteint ou depasse" in frontiere
    assert "n'est pas approche" not in frontiere


# --------------------------------------------------------------------------
# Le controle d'un registre redige -- les recidives mesurees du 20/12
# --------------------------------------------------------------------------
def test_un_registre_coherent_est_accepte():
    texte = mod.render(mesure_fictive())
    assert mod.divergences(texte) == []


def test_un_pourcentage_issu_d_une_autre_grandeur_est_refuse():
    """Recidive du 20/12 : 84,0 % (RAM physique) publie pour une paire qui
    rend 73,2 % (charge de commit)."""
    texte = mod.render(mesure_fictive())
    texte = PAIR_RE.sub(
        lambda m: f"{m.group(1)} Go / {m.group(2)} Go = 84,0 %", texte, count=1)
    ecarts = mod.divergences(texte)
    assert ecarts and "pourcentage" in ecarts[0]


def test_une_marge_venue_d_une_autre_paire_est_refusee():
    """Recidive du 20/12 : 71,1 Go de marge publiees pour une paire qui en
    donnait 109,4 Go."""
    texte = mod.render(mesure_fictive()).replace("marge de 103,0 Go",
                                                 "marge de 71,1 Go")
    ecarts = mod.divergences(texte)
    assert ecarts and "marge" in ecarts[0]


def test_un_registre_sans_paire_est_refuse():
    ecarts = mod.divergences("Registre GPU — la machine est calme.")
    assert ecarts and "paire" in ecarts[0]


def test_un_registre_sans_marge_est_refuse():
    texte = mod.render(mesure_fictive())
    sans_marge = texte.replace("marge de 103,0 Go", "marge disponible")
    ecarts = mod.divergences(sans_marge)
    assert ecarts and "marge" in ecarts[0]


def test_une_paire_incoherente_est_refusee():
    texte = mod.render(mesure_fictive()).replace("280,0 Go / 383,0 Go",
                                                 "400,0 Go / 383,0 Go")
    ecarts = mod.divergences(texte)
    assert ecarts and "negative" in " ".join(ecarts)


def test_le_separateur_decimal_anglais_est_accepte():
    texte = mod.render(mesure_fictive()).replace("280,0 Go", "280.0 Go")
    texte = texte.replace("383,0 Go", "383.0 Go").replace("73,2 %", "73.2 %")
    texte = texte.replace("marge de 103,0 Go", "marge de 103.0 Go")
    assert mod.divergences(texte) == []


def test_le_registre_reel_du_20_12_aurait_ete_refuse():
    """Le post qui citait la RAM physique au lieu de la charge de commit."""
    reel = (
        "Registre GPU — lane `myia-ai-01:CoursIA-2` — 2026-12-20T04:32Z\n\n"
        "- charge de commit de l'hote : `Win32_PerfFormattedData_PerfOS_Memory`"
        " -> CommittedBytes / CommitLimit = **274,1 Go / 383,5 Go = 80,6 %**, "
        "soit une **marge de 109,4 Go**.\n"
    )
    ecarts = mod.divergences(reel)
    assert ecarts and "pourcentage" in ecarts[0]


# --------------------------------------------------------------------------
# La lecture du GPU : un echec de la liste des processus n'est pas une liste vide
# --------------------------------------------------------------------------
#: Panne type de nvidia-smi : elle l'annonce sur stderr ou sur stdout selon la
#: plate-forme.
PANNE = "NVIDIA-SMI has failed because it couldn't communicate with the NVIDIA driver\n"

#: Les grandeurs lues sur le device, par nom de champ nvidia-smi. La maquette
#: repond **dans l'ordre demande** : une version de l'organe qui demande
#: moins de champs recoit moins de colonnes, une version qui en demande plus
#: en recoit plus. C'est ce qui rend le temoin discriminant sur les DEUX
#: versions de l'organe (avant / apres le correctif).
CHAMPS_GPU = {
    "memory.used": "40", "memory.total": "24564",
    "pci.bus_id": "00000000:72:00.0", "utilization.gpu": "0",
    "uuid": "GPU-b2d7d542-280b-79f8-2d92-56e57409784d",
}


def _ligne_gpu(champs: dict[str, str], demande: str) -> str:
    """La ligne CSV du device, dans l'ordre exact des champs demandes."""
    noms = demande.split("=", 1)[1].split(",")
    manquants = [nom for nom in noms if nom not in champs]
    assert not manquants, f"champ nvidia-smi non simule : {manquants}"
    return ", ".join(champs[nom] for nom in noms) + "\n"


#: Les processus du GPU 2, **mesures sur la machine le 24/12 08:35Z** :
#: quatre clients d'affichage, rendus `C+G` par le pilote WDDM
#: (`ShellHost.exe`, `msedge.exe` x2, `Docker Desktop.exe`). La maquette
#: repond avec le **type** que le pilote attribue a chaque processus :
#: c'est ce type, et non la memoire, qui separe un job de calcul d'un
#: client d'affichage.
CLIENTS_DDA = (
    ("2", "8452", "C+G", "ShellHost.exe"),
    ("2", "52928", "C+G", "msedge.exe"),
    ("2", "64492", "C+G", "msedge.exe"),
    ("2", "76076", "C+G", "Docker Desktop.exe"),
)

#: Un device melange, **mesure dans le meme echantillon** : un VRAI job de
#: calcul (`C`), un client d'affichage (`C+G`), et un processus d'un AUTRE
#: device (qui ne compte pas).
CLIENTS_MIXTES = (
    ("2", "27604", "C", "python.exe"),
    ("2", "5678", "C+G", "msedge.exe"),
    ("0", "9101", "C+G", "explorer.exe"),
)


def _pmon(clients: tuple[tuple[str, str, str, str], ...]) -> str:
    """Le tableau `nvidia-smi pmon` : index du device, pid, type, commande."""
    lignes = [
        "# gpu         pid   type     sm    mem    enc    dec    jpg    ofa    command",
        "# Idx           #    C/G      %      %      %      %      %      %    name",
    ]
    for idx, pid, type_processus, commande in clients:
        lignes.append(f"{idx:>5} {pid:>9} {type_processus:>4}"
                      "      -      -      -      -      -      -"
                      f"    {commande}")
    return "\n".join(lignes) + "\n"


def simuler_nvidia(monkeypatch, gpu: tuple[int, str, str] | None = None,
                   processus: tuple[int, str, str] | None = (0, "", ""),
                   champs: dict[str, str] | None = None,
                   clients: tuple[tuple[str, str, str, str], ...] = CLIENTS_DDA
                   ) -> list[list[str]]:
    """Remplace `subprocess` de l'organe par une maquette a deux reponses.

    `processus` est le (code de sortie, stdout, stderr) de la lecture `pmon`
    -- la liste des **types** de processus ; `None` veut dire que la reponse
    est **derivee des clients mesures** (`clients`). `gpu` force une
    reponse brute (code, stdout, stderr) -- c'est la voie des pannes
    simulees. Sans `gpu`, la reponse du device est **derivee des champs
    demandes** : la maquette ne peut pas servir une grandeur que l'organe
    n'a pas demandee.

    Rend la liste des commandes emises ; une commande non simulee echoue le
    test au lieu de sortir.
    """
    appels: list[list[str]] = []

    def run(argv: list[str], **_kwargs) -> subprocess.CompletedProcess:
        appels.append(list(argv))
        assert argv[0] == "nvidia-smi"
        if "pmon" in argv:
            if processus is None:
                code, sortie, erreurs = 0, _pmon(clients), ""
            else:
                code, sortie, erreurs = processus
        elif any(arg.startswith("--query-gpu=") for arg in argv):
            if gpu is not None:
                code, sortie, erreurs = gpu
            else:
                demande = next(arg for arg in argv
                                if arg.startswith("--query-gpu="))
                code, sortie, erreurs = 0, _ligne_gpu(champs or CHAMPS_GPU,
                                                       demande), ""
        else:
            raise AssertionError(f"lecture nvidia-smi non simulee : {argv}")
        return subprocess.CompletedProcess(argv, code, sortie, erreurs)

    monkeypatch.setattr(mod, "subprocess", types.SimpleNamespace(run=run))
    return appels


def _mesure_simulee(monkeypatch, processus: tuple[int, str, str] | None = (0, "", ""),
                    champs: dict[str, str] | None = None,
                    clients: tuple[tuple[str, str, str], ...] = CLIENTS_DDA
                    ) -> None:
    """Toutes les lectures simulees ; `processus` est la seconde lecture."""
    monkeypatch.setattr(mod, "lire_paire",
                        lambda: mod.Pair(280 * GIB, 383 * GIB))
    monkeypatch.setattr(mod, "lire_disque", lambda chemin="D:/": 101.2)
    simuler_nvidia(monkeypatch, processus=processus, champs=champs,
                   clients=clients)


def test_une_liste_de_processus_vide_reussie_donne_zero_processus(monkeypatch):
    """Code de sortie nul et rien sur la sortie standard (ou une ligne vide,
    la forme de Windows) : la liste est VIDE, le GPU est reserve mais inactif.

    Le temoin lit les cinq premieres valeurs de la lecture : la version
    d'apres en rend une sixieme (les clients d'affichage), la version
    d'avant non.
    """
    for sortie in ("", "\r\n"):
        appels = simuler_nvidia(monkeypatch,
                                processus=(0, sortie, ""))
        assert tuple(mod.lire_gpu(2)[:5]) == (40, 24564, "00000000:72:00.0",
                                              0, 0)
        # Le zero vient d'une lecture EMISE, pas d'un chemin qui la saute.
        assert "pmon" in appels[-1]


def test_seuls_les_processus_du_device_demande_sont_comptes(monkeypatch, capsys):
    """Le device filtre, sur les DEUX versions de l'organe.

    `pmon` attribue chaque processus a un device **par son index** : une
    ligne d'un autre device ne compte pas. Le temoin verifie le FILTRAGE,
    pas le compte exact -- le compte exact est verifie par le temoin
    suivant, qui ne vaut que sur la version corrigee.
    """
    _mesure_simulee(monkeypatch, processus=None, clients=CLIENTS_MIXTES)
    assert mod.main([]) == 0
    assert "en usage" in capsys.readouterr().out


def test_la_lecture_separe_le_job_de_calcul_du_client_dda(monkeypatch):
    """#34178 -- un job de calcul compte comme job, un client comme client.

    C'est le temoin du defaut, mecanique : l'organe d'avant comptait les
    clients d'affichage comme des jobs (le compte de processus etait 4 sur
    le GPU 2 au repos, mesure du 23/12) et declarait le device « en
    usage ».
    """
    _mesure_simulee(monkeypatch, processus=None, clients=CLIENTS_MIXTES)
    mesure = mod.mesurer(2)
    assert mesure.gpu_compute_processes == 1
    assert mesure.gpu_dda_clients == 1


def test_un_client_dda_seul_ne_compte_pas_comme_un_job_de_calcul(monkeypatch):
    """Le cas mesure sur la machine le 24/12 08:35Z : quatre clients, `C+G`.

    Un device tenu par des clients d'affichage laits n'a aucun job de
    calcul : le compte de processus vaut zero, et le registre ne peut pas
    dire « en usage ».
    """
    _mesure_simulee(monkeypatch, processus=(0, (
        "    2       8452   C+G      -      -      -      -      -      -    ShellHost.exe\n"
        "    2      52928   C+G      -      -      -      -      -      -    msedge.exe\n"
        "    2      64492   C+G      -      -      -      -      -      -    msedge.exe\n"), ""))
    mesure = mod.mesurer(2)
    assert mesure.gpu_compute_processes == 0
    assert mesure.gpu_dda_clients == 3


def test_un_job_de_calcul_reel_compte_comme_un_job_de_calcul(monkeypatch):
    """Le temoin discriminant, mesure sur la machine le 24/12 08:35Z.

    Un job torch reel (type `C` dans `pmon`) a 0 % d'utilisation
    instantanee : seul le TYPE le distingue d'un client d'affichage. Sous
    `--query-compute-apps`, il rendait `[N/A]` comme les clients -- la
    memoire ne separait rien. C'est ce job qui rend le device « en usage ».
    """
    _mesure_simulee(monkeypatch, processus=(0, (
        "    2      27604   C      -      -      -      -      -      -    python.exe\n"
        "    2       8452   C+G      -      -      -      -      -      -    ShellHost.exe\n"), ""))
    mesure = mod.mesurer(2)
    assert mesure.gpu_compute_processes == 1
    assert mesure.gpu_dda_clients == 1
    assert mesure.device_occupe is True
    assert "en usage" in mod.render(mesure)


def test_un_type_de_processus_inconnu_est_compte_comme_un_job(monkeypatch):
    """Fail-CLOSED : un type que le temoin ne sait pas classer ne vaut pas
    un feu vert. Il est compte comme un job -- le device est declare
    occupe, jamais libre par defaut."""
    _mesure_simulee(monkeypatch, processus=(0, (
        "    2      27604   M      -      -      -      -      -      -    python.exe\n"), ""))
    mesure = mod.mesurer(2)
    assert mesure.gpu_compute_processes == 1
    assert mesure.gpu_dda_clients == 0
    assert mesure.device_occupe is True


def test_un_echec_de_la_liste_des_processus_leve_et_ne_donne_pas_zero(monkeypatch):
    """Defaut releve sur la PR #33180 : la seconde lecture ignorait le code de
    sortie. Un echec a sortie standard vide publiait "0 processus" -- un GPU
    "reserve mais inactif" que personne n'avait mesure.

    nvidia-smi annonce sa panne sur stderr ou sur stdout selon la plate-forme :
    les deux formes doivent lever, et nommer le code de sortie.
    """
    for sortie, erreurs in (("", PANNE), (PANNE, "")):
        simuler_nvidia(monkeypatch, processus=(9, sortie, erreurs))
        with pytest.raises(RuntimeError) as echec:
            mod.lire_gpu(2)
        message = str(echec.value)
        assert "processus" in message and "code 9" in message
        assert "NVIDIA-SMI has failed" in message


def test_un_echec_de_la_lecture_du_gpu_leve_son_code(monkeypatch):
    """La premiere lecture porte aussi sur son code de sortie."""
    simuler_nvidia(monkeypatch, gpu=(9, "", "panne du pilote\n"),
                   processus=(0, "", ""))
    with pytest.raises(RuntimeError) as echec:
        mod.lire_gpu(2)
    message = str(echec.value)
    assert "GPU 2 illisible" in message and "code 9" in message


def test_une_lecture_du_gpu_vide_reussie_est_refusee(monkeypatch):
    """Un code de sortie nul sans aucune ligne reste illisible."""
    simuler_nvidia(monkeypatch, gpu=(0, "", ""), processus=(0, "", ""))
    with pytest.raises(RuntimeError) as echec:
        mod.lire_gpu(2)
    assert "ne rend rien" in str(echec.value)


def test_la_cli_refuse_un_registre_dont_la_liste_des_processus_echoue(
        monkeypatch, capsys):
    """Le symptome publie : un registre "reserve mais inactif" alors que la
    liste des processus n'a pas ete lue. La CLI refuse et n'imprime rien."""
    _mesure_simulee(monkeypatch, processus=(9, "", "panne du pilote\n"))
    code = mod.main([])
    capture = capsys.readouterr()
    assert code == 2
    assert capture.err.startswith("REFUS")
    assert capture.out == ""


def test_la_cli_rend_reserve_mais_inactif_pour_une_liste_vide_reussie(
        monkeypatch, capsys):
    """La liste vide LUE est le seul chemin vers "reserve mais inactif"."""
    _mesure_simulee(monkeypatch, processus=(0, "", ""))
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert capture.err == ""
    assert "reserve mais inactif" in capture.out
    assert "processus de calcul (type `C`) sur ce device : aucun" in capture.out


# --------------------------------------------------------------------------
# L'etat du device : fonde sur une grandeur ATTRIBUABLE par device
# --------------------------------------------------------------------------
def test_un_device_sans_processus_mais_occupe_n_est_pas_publie_inactif(
        monkeypatch, capsys):
    """Defaut releve sur la machine le 2026-12-21.

    `nvidia-smi --query-compute-apps` n'est PAS attribuable par device sur
    cet hote : il liste des processus **Windows** avec `used_memory=[N/A]`,
    tous portes par le bus du GPU 0, et le vrai occupant du GPU 2 y est
    invisible. Le compte de processus vaut donc ZERO pour un device charge.
    (`pmon`, qui attribue par index de device, remplace cette lecture depuis
    #34178 -- mais l'**utilisation** reste le fondement de l'etat, et c'est
    elle que ce temoin verifie.)

    L'ancien organe concluait de ce compte "reserve mais inactif" -- soit
    une invitation a lancer un job sur un GPU occupe a 92 %.

    Le temoin passe par la CLI : il s'exerce a l'identique sur les DEUX
    versions de l'organe. Il n'appelle pas la propriete interne : il lit ce
    que le registre PUBLIE.
    """
    _mesure_simulee(monkeypatch, processus=(0, "", ""),
                    champs={**CHAMPS_GPU, "utilization.gpu": "92"})
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert capture.err == ""
    assert "reserve mais inactif" not in capture.out
    assert "en usage" in capture.out
    # L'utilisation publiee est la PREUVE de l'etat : elle doit etre presente.
    assert "utilisation du device : **92 %**" in capture.out


def test_un_device_vraiment_inactif_est_publie_inactif(monkeypatch, capsys):
    """Le controle de la phrase : un device a 0 % d'utilisation et sans
    processus attribue reste "reserve mais inactif"."""
    _mesure_simulee(monkeypatch, processus=(0, "", ""),
                    champs={**CHAMPS_GPU, "utilization.gpu": "0"})
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert "reserve mais inactif" in capture.out
    assert "en usage" not in capture.out


def test_un_device_avec_des_processus_attribues_est_en_usage_meme_sans_utilisation(
        monkeypatch, capsys):
    """Le complement aussi : un processus de calcul attribue au device est une
    occupation, meme si l'utilisation instantanee vaut 0 %.

    La liste melange un job de calcul (type `C`) et un client d'affichage
    (#34178) : le device reste occupe, et le temoin reste vert sur les DEUX
    versions de l'organe.
    """
    _mesure_simulee(monkeypatch, processus=None, clients=CLIENTS_MIXTES,
                    champs={**CHAMPS_GPU, "utilization.gpu": "0"})
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert "en usage" in capture.out
    assert "reserve mais inactif" not in capture.out


def test_le_registre_ne_se_contredit_pas(monkeypatch, capsys):
    """L'etat et le compte de processus ne peuvent pas se contredire.

    Le registre ne doit pas dire "en usage" ET "aucun processus" : la
    premiere phrase est fondee sur l'utilisation, la seconde sur une
    attribution par bus qui n'est pas fiable partout. La seconde est donc
    etiquetee par ce qu'elle mesure REELLEMENT (attribues a ce bus), et la
    premiere porte la preuve (l'utilisation).
    """
    _mesure_simulee(monkeypatch, processus=(0, "", ""),
                    champs={**CHAMPS_GPU, "utilization.gpu": "92"})
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert "en usage" in capture.out
    # L'etiquette dit ce qui est mesure : des processus de CALCUL (type `C`)
    # sur ce device.
    assert "processus de calcul (type `C`) sur ce device : aucun" in capture.out
    # Et elle ne pretend pas que le device n'a aucun processus de calcul.
    assert "processus de calcul sur ce device" not in capture.out
    # La preuve de l'etat est presente.
    assert "utilisation du device : **92 %**" in capture.out


def test_l_utilisation_est_lue_sur_le_device_demande(monkeypatch):
    """La lecture porte `--id=` : l'occupation est lue PAR device.

    Le temoin verifie la commande emise, pas la valeur rendue : il prouve
    que la grandeur est lue sur le device demande.
    """
    appels = simuler_nvidia(monkeypatch, processus=(0, "", ""))
    mod.lire_gpu(2)
    requete = next(arg for arg in appels[0] if arg.startswith("--query-gpu="))
    assert "--id=2" in appels[0]
    assert "utilization.gpu" in requete


def test_une_utilisation_non_numerique_leve_au_lieu_d_etre_publiee(monkeypatch):
    """Fail-CLOSED : une occupation illisible ne doit pas produire un
    registre qui dirait "inactif"."""
    simuler_nvidia(monkeypatch, gpu=(0, "5151, 24564, 00000000:72:00.0, N/A\n", ""),
                   processus=(0, "", ""))
    with pytest.raises(RuntimeError) as echec:
        mod.lire_gpu(2)
    assert "utilisation" in str(echec.value)


def test_une_memoire_tenue_sans_calcul_n_est_pas_publiee_inactive(
        monkeypatch, capsys):
    """Cas mesure sur cette machine le 2026-12-21.

    Un modele resident mais au repos (chargement, attente) rend 0 %
    d'utilisation TOUT EN tenant sa memoire : le conteneur
    `vllm-muse15-test` rendait 16 578 Mio pour 0 % d'utilisation, a
    l'instant exact de la mesure.

    Publier "reserve mais inactif" dans ce cas inviterait a lancer un job
    sur un device dont la memoire est deja prise -- l'admission se juge sur
    la marge restante, et la marge ici est nulle.
    """
    _mesure_simulee(monkeypatch, processus=(0, "", ""),
                    champs={**CHAMPS_GPU, "utilization.gpu": "0",
                            "memory.used": "16578"})
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert "reserve mais inactif" not in capture.out
    assert "memoire tenue par un tiers" in capture.out


def test_un_device_au_repos_est_publie_inactif(monkeypatch, capsys):
    """Le repos mesure (25 et 40 Mio sur deux lectures) reste "inactif"."""
    _mesure_simulee(monkeypatch, processus=(0, "", ""),
                    champs={**CHAMPS_GPU, "utilization.gpu": "0",
                            "memory.used": "40"})
    assert mod.main([]) == 0
    capture = capsys.readouterr()
    assert "reserve mais inactif" in capture.out
    assert "memoire tenue par un tiers" not in capture.out


def test_un_registre_redige_qui_se_contredit_est_refuse():
    """Le controle du texte : un registre qui se dit inactif en publiant une
    occupation est refuse. C'est le meme defaut que la paire -- le controle
    compare le texte a lui-meme."""
    texte = mod.render(mesure_fictive(gpu_util_pct=92))
    # Le registre coherent est accepte.
    assert mod.divergences(texte) == []
    # Un registre qui se dit inactif en publiant 92 % est refuse.
    trompeur = texte.replace("en usage", "reserve mais inactif")
    ecarts = mod.divergences(trompeur)
    assert ecarts and "utilisation" in " ".join(ecarts)


def test_un_registre_redige_qui_dit_inactif_avec_de_la_memoire_tenue_est_refuse():
    texte = mod.render(mesure_fictive(gpu_used_mib=16578))
    assert "memoire tenue par un tiers" in texte
    trompeur = texte.replace("memoire tenue par un tiers, aucun calcul a l instant",
                             "reserve mais inactif")
    ecarts = mod.divergences(trompeur)
    assert ecarts and "memoire tenue" in " ".join(ecarts)


def test_un_contexte_qui_cite_un_etat_faux_ne_fait_pas_rejeter_le_registre():
    """Le controle porte sur la LIGNE du device, pas sur le texte entier.

    Un registre peut citer l'ancien etat fausse ("l organe le publishait
    comme 'reserve mais inactif'") pour expliquer une correction : la
    citation ne doit pas faire rejeter un registre coherent.
    """
    texte = mod.render(mesure_fictive(gpu_util_pct=92))
    contexte = ("\n\n**Ce qui change.** L ancien organe le publishait comme "
                "`reserve mais inactif` -- un etat faux.\n")
    assert mod.divergences(texte + contexte) == []


def test_une_lecture_sans_le_champ_d_utilisation_leve(monkeypatch):
    """Un nvidia-smi qui ne rend pas le champ d'occupation ne permet pas de
    conclure : l'organe leve au lieu de publier un etat invente."""
    simuler_nvidia(monkeypatch, gpu=(0, "5151, 24564, 00000000:72:00.0\n", ""),
                   processus=(0, "", ""))
    with pytest.raises(RuntimeError) as echec:
        mod.lire_gpu(2)
    assert "occupation" in str(echec.value)
