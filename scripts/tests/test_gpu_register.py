"""Temoin du registre GPU de la lane : `scripts/ci/gpu_register.py`.

L'organe rend le registre de la regie du GPU 2 (perimetre propre de
`myia-ai-01:CoursIA-2`) et **controle** un registre redige. Le defaut qu'il
traite est mesure : deux posts du 2026-12-20 ont quote la RAM **physique**
(80,6 % puis 84,0 %) au lieu de la charge de **commit** (71,5 % a la meme
minute), et un autre a publie 71,1 Go de marge pour une paire qui en donnait
109,4 Go.

Le temoin verifie deux choses :

- la **coherence structurelle** : le pourcentage et la marge sont DERIVES de
  la meme paire, il n'existe aucun chemin pour fournir une marge etrangere ;
- le **controle** : un registre qui cite une autre grandeur, ou une marge
  venue d'une autre paire, est refuse.

Le temoin recalcule **lui-meme** les pourcentages et les marges a partir des
nombres publies : il ne fait pas confiance au controleur de l'organe (le
produit ne verifie pas le produit).

Run: python -m pytest scripts/tests/test_gpu_register.py -q
"""
from __future__ import annotations

import dataclasses
import importlib.util
import re
import sys
from pathlib import Path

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
    """Une mesure complete, sans lecture reelle."""
    defauts = dict(
        pair=mod.Pair(280 * GIB, 383 * GIB, channel="reference"),
        gpu_index=2,
        gpu_used_mib=5151,
        gpu_total_mib=24564,
        gpu_bus_id="00000000:72:00.0",
        gpu_compute_processes=0,
        disk_free_gib=101.2,
        timestamp_utc="2026-12-20T10:43Z",
        lane="myia-ai-01:CoursIA-2",
    )
    defauts.update(kwargs)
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
    texte = mod.render(mesure_fictive())
    assert "CUDA_DEVICE_ORDER=PCI_BUS_ID" in texte
    assert "CUDA_VISIBLE_DEVICES=2" in texte


def test_le_registre_porte_l_etat_du_gpu_et_le_disque():
    texte = mod.render(mesure_fictive())
    trouve = GPU_RE.search(texte)
    assert trouve is not None
    assert nombre(trouve.group(1)) == 5151
    assert nombre(trouve.group(2)) == 24564
    assert "101,2 Go libres" in texte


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
