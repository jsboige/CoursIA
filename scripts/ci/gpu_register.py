#!/usr/bin/env python3
"""Registre GPU de la lane : mesure, rendu et controle de coherence.

Perimetre propre de `myia-ai-01:CoursIA-2` (regisseur du GPU 2) : a chaque
cycle, la lane publie sur `#1454` une raison datee de l'etat du GPU 2 et de
l'admission d'un lancement.

Le registre etait ecrit a la main : la charge etait recopiee d'une mesure
brute et la marge recalculee de tete. Deux posts du 2026-12-20 ont quote la
RAM **physique** (80,6 % puis 84,0 % -- le `dwMemoryLoad`) au lieu de la
charge de **commit** (71,5 % a la meme minute) ; un autre a publie 71,1 Go de
marge pour une paire qui en donnait 109,4 Go. Un pourcentage juste peut
cacher une marge fausse : les deux viennent de la MEME paire.

Cet organe rend le registre **depuis la mesure** :

- la paire (engagement, plafond) est lue **une fois**, par la sonde de
  reference de l'organe `scripts/ci/run_guarded.py` ;
- le pourcentage et la marge sont **derives** de cette paire -- ils ne sont
  jamais fournis separement, donc ils ne peuvent pas diverger ;
- le registre nomme l'instrument **et le canal** (reference ou secours : les
  deux canaux ne lisent pas forcement le meme denominateur) ;
- l'**etat du device** est derive de l'**utilisation** du device
  (`utilization.gpu`, mesure PAR device) -- pas du compte de processus de
  calcul ;
- `--check` verifie qu'un registre **redige** est coherent avec la paire
  qu'il publie : le pourcentage se deduit du couple, la marge en est le
  complement. C'est la preuve qu'un texte cite une autre grandeur.

Le defaut de l'etat du device, releve sur cette machine le 2026-12-21 :
`nvidia-smi --query-compute-apps` n'y est **pas attribuable par device**. Il
liste des processus **Windows** (`explorer.exe`, `CrossDeviceResume.exe`) avec
`used_memory=[N/A]`, tous portes par le bus `00000000:01:00.0` -- le GPU 0 --
alors que le vrai occupant du GPU 2 (bus `00000000:72:00.0`) y est
**invisible**. Compter les processus attribues a un bus ne prouve donc rien :
sur ce GPU 2 a 92 % d'utilisation, la liste renvoyait "0 processus", et le
registre concluait "reserve mais inactif" -- soit une invitation a lancer un
job sur un device occupe. L'**utilisation** est lue sur le device demande
(`--id=`) : elle est attribuable par construction, et c'est elle qui fonde
l'etat publie.

Le second defaut, releve sur cette machine le 2026-12-24 (#34178) : la
liste des processus ne distingue pas un **job de calcul** d'un **client
d'affichage**. Sous Windows, le pilote WDDM rend `[N/A]` pour la memoire de
TOUT le monde -- le job torch et les clients DirectX pareillement -- et le
compte de processus declarait alors le device « en usage » pendant qu'il
etait libre (ou « inactif » pendant qu'un job tournait). La lecture porte
donc sur le **type** que le pilote attribue au processus
(`nvidia-smi pmon` : `C` pour un job, `C+G` pour un client d'affichage),
mesure dans un meme echantillon sur cette machine.

Le troisieme defaut, releve sur cette machine le 2026-12-29 : la garde
publiee designait la carte par son **index**, et l'index ne designe pas une
carte. Deux enumerations distinctes coexistent -- celle de `nvidia-smi`, qui
garde l'emplacement d'une carte PERDUE, et celle du runtime CUDA, qui ne voit
que les cartes saines -- et elles ne coincident pas. Mesure du 2026-12-29
(env `coursia-ml-training`, torch 2.11.0+cu126, `CUDA_DEVICE_ORDER=PCI_BUS_ID`) :

    CUDA_VISIBLE_DEVICES=2                       -> 0 device
    CUDA_VISIBLE_DEVICES=1                       -> 1 device (b2d7d542)
    CUDA_VISIBLE_DEVICES=GPU-b2d7d542-...        -> 1 device (b2d7d542)
    CUDA_VISIBLE_DEVICES=GPU-00000000-0000-...   -> 0 device (temoin negatif)

La garde publiee rendait donc **zeros devices** sur cette machine. Elle
designe desormais la carte par son **identite** (UUID), qui survit a un
echange physique de cartes -- l'index, lui, suit l'emplacement. Une
admission peut aussi etre demandee par identite (`--gpu-uuid`) : la carte
est alors mesuree ou elle se trouve, quel que soit son index, et un UUID
absent de la machine est **refuse** plutot que remplace par un index.

Usage :
    python scripts/ci/gpu_register.py                 # rend le registre
    python scripts/ci/gpu_register.py --json          # rend la mesure
    python scripts/ci/gpu_register.py --check fichier # controle un registre
    python scripts/ci/gpu_register.py --gpu-uuid GPU-... # admission par identite
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

GIB = 2 ** 30
MIB = 2 ** 20

#: Plafond de sante de la charge de commit : le seuil est un PLAFOND, pas le
#: regime nominal (mandat user du 2026-10-29 : 85 % etait le regime nominal).
CEILING_PCT = 90.0

#: Instrument nomme dans le registre : la grandeur de decision est la charge
#: de **commit**, jamais le ratio de RAM physique.
INSTRUMENT = "Win32_PerfFormattedData_PerfOS_Memory (CommittedBytes / CommitLimit)"

#: L'ordre d'enumeration du runtime CUDA : les devices sont ordonnes par bus
#: PCI. `CUDA_VISIBLE_DEVICES` designe ensuite un device par son INDEX CUDA.
CUDA_DEVICE_ORDER = "CUDA_DEVICE_ORDER=PCI_BUS_ID"

#: La forme historique de la garde, par INDEX. Elle est **fausse** sur cette
#: machine : mesure du 2026-12-29 (env `coursia-ml-training`, torch
#: 2.11.0+cu126), `CUDA_VISIBLE_DEVICES=2` rend **0 device**, alors que
#: `CUDA_VISIBLE_DEVICES=1` et `CUDA_VISIBLE_DEVICES=GPU-b2d7d542-...` en
#: rendent 1 chacun. Les deux enumerations ne coincident pas : `nvidia-smi`
#: garde l'emplacement d'une carte PERDUE (le GPU 1, bus `02:00.0`), le
#: runtime CUDA ne voit que les cartes saines et renumerote de 0.
GPU_ENV_PAR_INDEX = "CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=2"

#: La forme **par identite** : elle designe la carte, pas son emplacement,
#: et elle survit a un echange physique de cartes.
GPU_ENV_PAR_IDENTITE = "CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES={uuid}"

#: Seuil de memoire **tenue** par un tiers, au-dela duquel le device n'est pas
#: disponible meme si aucun calcul n'y tourne a l'instant. Mesure sur cette
#: machine : un GPU 2 au repos rend 25 et 40 Mio (deux lectures) ; un modele
#: resident (test Muse Glimmer 30B) en rend 16 578 Mio. Le seuil est donc
#: pose 25 fois au-dessus du repos mesure, et tres en dessous de toute
#: occupation reelle.
MEMOIRE_REPOSEE_MIN_MIB = 1024

CI_DIR = Path(__file__).resolve().parent


# --------------------------------------------------------------------------
# La paire -- l'unique source du pourcentage ET de la marge
# --------------------------------------------------------------------------
@dataclass(frozen=True)
class Pair:
    """La paire (engagement, plafond) de la charge de commit.

    Le pourcentage et la marge sont des **proprietes derivees** : il n'existe
    aucun chemin par lequel on puisse fournir une marge qui ne serait pas le
    complement de la paire publiee.
    """

    committed_bytes: int
    limit_bytes: int
    channel: str = "reference"

    def __post_init__(self) -> None:
        if self.limit_bytes <= 0:
            raise ValueError(
                f"plafond de commit illisible ou nul : {self.limit_bytes}")
        if self.committed_bytes < 0:
            raise ValueError(
                f"engagement de commit negatif : {self.committed_bytes}")
        if self.committed_bytes > self.limit_bytes:
            raise ValueError(
                "engagement de commit au-dela du plafond : la marge serait "
                f"negative ({self.committed_bytes} > {self.limit_bytes})")

    @property
    def margin_bytes(self) -> int:
        """Marge restante : le complement de la meme paire."""
        return self.limit_bytes - self.committed_bytes

    @property
    def pct(self) -> float:
        """Part du plafond deja engagee, en pourcentage (une decimale)."""
        return round(100.0 * self.committed_bytes / self.limit_bytes, 1)

    @property
    def committed_gib(self) -> float:
        return self.committed_bytes / GIB

    @property
    def limit_gib(self) -> float:
        return self.limit_bytes / GIB

    @property
    def margin_gib(self) -> float:
        return self.margin_bytes / GIB

    @property
    def sous_le_plafond(self) -> bool:
        return self.pct < CEILING_PCT


@dataclass(frozen=True)
class Measure:
    """Tout ce que le registre publie, mesure a l'instant."""

    pair: Pair
    gpu_index: int
    gpu_used_mib: int
    gpu_total_mib: int
    gpu_bus_id: str
    gpu_compute_processes: int
    gpu_util_pct: int
    disk_free_gib: float
    timestamp_utc: str
    # #34178 : ce champ porte une valeur par defaut, pour qu'un appelant qui
    # construit une `Measure` sans lui (test_gpu_stage_proof.py) ne casse
    # pas : le champ est nouveau, il ne doit pas casser les appelants.
    gpu_dda_clients: int = 0
    lane: str = "myia-ai-01:CoursIA-2"
    #: L'IDENTITE de la carte mesuree (UUID NVIDIA). C'est elle qui designe
    #: la carte : l'index designe un emplacement, et les deux enumerations
    #: (nvidia-smi, runtime CUDA) ne coincident pas -- une carte perdue garde
    #: son emplacement nvidia-smi. Le champ est vide quand nvidia-smi n'a pas
    #: rendu d'identite : le registre le dit alors explicitement.
    gpu_uuid: str = ""

    @property
    def identite_lue(self) -> bool:
        """L'identite de la carte a-t-elle ete lue ?

        Sans elle, la commande publiee ne peut designer qu'un emplacement :
        le registre le declare plutot que de presenter une commande par index
        comme si elle designait la carte.
        """
        return bool(self.gpu_uuid)

    @property
    def gpu_used_pct(self) -> float:
        if self.gpu_total_mib <= 0:
            raise ValueError("total VRAM illisible : la part publiee serait fausse")
        return round(100.0 * self.gpu_used_mib / self.gpu_total_mib, 1)

    @property
    def device_occupe(self) -> bool:
        """Le device est-il en usage ?

        L'etat est fonde sur l'**utilisation**, qui est lue PAR device :
        c'est la seule des deux grandeurs que nvidia-smi attribue au device
        demande sur toutes les plateformes. Le compte de processus n'est qu'un
        complement : sur un hote dont la liste de processus n'est pas
        attribuable par device (processus du systeme listes avec
        `used_memory=[N/A]`), il vaut zero pour un device charge.

        #34178 : ce compte ne vaut que s'il compte des JOBS. Sur Windows, un
        client DDA (Edge, Docker Desktop, ShellHost...) ouvre un contexte sur
        le bus sans contexte de calcul : le pilote WDDM le rend `C+G` dans
        `nvidia-smi pmon`, et `[N/A]` dans `--query-compute-apps`. Un device
        tenu par ces clients seuls, a 0 % d'utilisation, etait declare
        « en usage » -- le defaut inverse de celui que la regie du GPU
        cherche a eviter. La lecture separe donc les deux par le **type**
        que le pilote attribue au processus : `C` est un job de calcul, un
        type qui porte `G` est un client d'affichage. Les clients sont
        comptes a part, dans `gpu_dda_clients`.
        """
        return self.gpu_util_pct > 0 or self.gpu_compute_processes > 0

    @property
    def memoire_tenue(self) -> bool:
        """Une memoire est-elle tenue par un tiers sur ce device ?

        L'**utilisation** est un instant : un modele resident mais au repos
        (chargement, attente) rend 0 % d'utilisation tout en tenant sa
        memoire. Publier "inactif" dans ce cas inviterait a lancer un job sur
        un device dont la memoire est deja prise. La memoire tenue est donc
        une occupation a part entiere.
        """
        return self.gpu_used_mib >= MEMOIRE_REPOSEE_MIN_MIB


# --------------------------------------------------------------------------
# Le rendu
# --------------------------------------------------------------------------
def _fr(value: float, decimals: int = 1) -> str:
    """Nombre a la francaise (separateur decimal virgule)."""
    return f"{value:.{decimals}f}".replace(".", ",")


def _entier(value: int) -> str:
    """Entier avec un separateur de milliers lisible (5 151)."""
    return f"{value:,}".replace(",", " ")


def render(measure: Measure, contexte: str = "") -> str:
    """Rend le registre, en un seul tenant et depuis la mesure.

    Le texte rendu est complet : qui, quand, quelle grandeur, quelle marge,
    quel etat du GPU, quelles gardes. Rien n'y est laisse a la main.
    """
    pair = measure.pair
    gpu_pct = measure.gpu_used_pct
    processus = ("aucun" if measure.gpu_compute_processes == 0
                 else str(measure.gpu_compute_processes))
    # #34178 -- les clients d'affichage sont publies a part : ils sont la,
    # ils ne calculent pas, et le dire evite de croire a un device occupe.
    clients = ("" if measure.gpu_dda_clients == 0 else
               f" ; {measure.gpu_dda_clients} client(s) d'affichage (type `C+G`, "
               "sans contexte de calcul)")
    # L'etat du device est derive de l'UTILISATION (attribuable par device),
    # pas du seul compte de processus : sur un hote dont la liste de processus
    # n'est pas attribuable, ce compte vaut zero pour un device charge.
    # La MEMOIRE tenue compte aussi : un modele resident mais au repos rend
    # 0 % d'utilisation tout en occupant le device.
    if measure.device_occupe:
        etat = "en usage"
    elif measure.memoire_tenue:
        etat = "memoire tenue par un tiers, aucun calcul a l instant"
    else:
        etat = "reserve mais inactif"
    # Le plafond de sante est un PLAFOND : la phrase dit lequel des deux cotes
    # la paire occupe, depuis la propriete de la paire. Le meme texte pour les
    # deux cotes publiait "n'est pas approche" pour une charge qui le
    # depassait.
    etat_plafond = ("n'est pas approche" if pair.sous_le_plafond else
                    "est atteint ou depasse : la garde de charge n'est pas "
                    "satisfaite, aucun lancement n'est admis")
    # La carte est designee par son IDENTITE quand elle est connue : l'index
    # designe un emplacement, et les deux enumerations (nvidia-smi, runtime
    # CUDA) divergent des qu'une carte est PERDUE -- nvidia-smi lui garde un
    # emplacement, le runtime CUDA ne la voit pas et renumerote les autres.
    if measure.identite_lue:
        designation = f"carte `{measure.gpu_uuid}`"
        commande = GPU_ENV_PAR_IDENTITE.format(uuid=measure.gpu_uuid)
        note_commande = (
            "la carte est designee par son **identite** : elle survit a un "
            "echange physique de cartes, la ou l'index ne suit que "
            "l'emplacement. La commande porte sur la commande elle-meme.")
    else:
        designation = "identite non lue"
        commande = GPU_ENV_PAR_INDEX
        note_commande = (
            "**ATTENTION : l'identite de la carte n'a pas pu etre lue** ; "
            "cette commande designe un **emplacement**, pas une carte, et les "
            "enumerations nvidia-smi et CUDA divergent des qu'une carte est "
            "perdue. La commande porte sur la commande elle-meme.")
    lignes = [
        f"Registre GPU — lane `{measure.lane}` — {measure.timestamp_utc}",
        "",
        f"**GPU {measure.gpu_index} (nvidia-smi), {designation} : {etat}.** "
        f"{_entier(measure.gpu_used_mib)} Mio sur {_entier(measure.gpu_total_mib)} Mio utilises "
        f"({_fr(gpu_pct)} %), utilisation du device : **{measure.gpu_util_pct} %**, "
        f"processus de calcul (type `C`) sur ce device : {processus} "
        f"(bus `{measure.gpu_bus_id}`){clients}.",
        "",
        "**Admission d'un lancement — les deux gardes :**",
        "",
        f"- charge de commit de l'hote : `{INSTRUMENT}` "
        f"(canal {pair.channel}) = **{_fr(pair.committed_gib)} Go / "
        f"{_fr(pair.limit_gib)} Go = {_fr(pair.pct)} %**, soit une **marge de "
        f"{_fr(pair.margin_gib)} Go**. La meme paire est publiee ici et la marge "
        f"est calculee dessus ; le plafond de sante ({_fr(CEILING_PCT, 0)} %) "
        f"{etat_plafond}.",
        f"- commande : `{commande}` — {note_commande}",
        "",
        f"Disque de travail : **{_fr(measure.disk_free_gib)} Go libres**.",
    ]
    if contexte:
        lignes += ["", contexte]
    lignes += ["", f"-- lane `{measure.lane}`"]
    return "\n".join(lignes)


# --------------------------------------------------------------------------
# Le controle d'un registre redige
# --------------------------------------------------------------------------
_PAIR_RE = re.compile(
    r"(\d+(?:[.,]\d+)?)\s*Go\s*/\s*(\d+(?:[.,]\d+)?)\s*Go\s*=\s*(\d+(?:[.,]\d+)?)\s*%")
_MARGIN_RE = re.compile(r"marge de\s*(\d+(?:[.,]\d+)?)\s*Go", re.IGNORECASE)
_PCT_RE = re.compile(r"(\d+(?:[.,]\d+)?)\s*%")
_VRAM_RE = re.compile(r"([\d\s]+?)\s*Mio sur\s*([\d\s]+?)\s*Mio utilises")
_UTIL_RE = re.compile(r"utilisation du device\s*:\s*\*\*(\d+)\s*%\*\*")
#: La ligne du device : `**GPU <index> (nvidia-smi), <designation> : <etat>.**`.
#: Le groupe 1 porte la designation (la carte, ou `identite non lue`), le
#: groupe 2 l'etat publie -- c'est lui que le controle de coherence
#: confronte aux grandeurs que le registre publie. La designation est
#: OBLIGATOIRE : une ligne qui ne nomme pas la carte n'est pas lisible par
#: le controle, et se signale comme telle au lieu de passer pour controlee.
_LIGNE_GPU_RE = re.compile(
    r"\*\*GPU \d+ \([^)]*\), ([^:]+) : (.+?)\.\*\*[^\n]*")


def _nombre(mot: str) -> float:
    """Lit un nombre a la francaise ou a l'anglaise."""
    return float(mot.replace(",", "."))


def divergences(texte: str, tolerance: float = 0.2) -> list[str]:
    """Ecarts entre le registre redige et la coherence de ses propres grandeurs.

    Trois verifications, toutes deux internes au texte :

    1. le **pourcentage** publie doit se deduire du couple publie ;
    2. la **marge** publiee doit etre le complement de ce meme couple ;
    3. l'**etat du device** publie doit etre coherent avec l'utilisation et
       la memoire tenue qu'il publie lui-meme.

    Un registre qui cite une autre grandeur (le ratio de RAM physique, une
    mesure d'un autre instant) echoue au moins l'une des deux premieres ; un
    registre qui se dit inactif en publient une occupation echoue la
    troisieme.
    """
    ecarts: list[str] = []
    paire = _PAIR_RE.search(texte)
    if not paire:
        return ["le registre ne publie pas de paire (engagement / plafond = "
                "pourcentage) : rien a controler"]
    engagement, plafond, pct_publie = (_nombre(paire.group(1)),
                                       _nombre(paire.group(2)),
                                       _nombre(paire.group(3)))
    if plafond <= 0:
        return ["le registre publie un plafond nul ou negatif"]
    if engagement > plafond:
        ecarts.append(
            f"la paire publiee est incoherente : {engagement} Go engages pour "
            f"{plafond} Go de plafond (marge negative)")
    pct_attendu = 100.0 * engagement / plafond
    if abs(pct_attendu - pct_publie) > tolerance:
        ecarts.append(
            f"le pourcentage publie ({_fr(pct_publie)} %) ne se deduit pas du "
            f"couple publie ({_fr(engagement)} Go / {_fr(plafond)} Go rend "
            f"{_fr(pct_attendu)} %) : une autre grandeur est citee")
    marge_attendue = plafond - engagement
    trouve = _MARGIN_RE.search(texte)
    if not trouve:
        ecarts.append("le registre ne publie pas de marge : elle est "
                      "indispensable a l'admission")
    else:
        marge_publiee = _nombre(trouve.group(1))
        if abs(marge_attendue - marge_publiee) > tolerance:
            ecarts.append(
                f"la marge publiee ({_fr(marge_publiee)} Go) n'est pas le "
                f"complement de la paire publiee ("
                f"{_fr(plafond)} - {_fr(engagement)} = {_fr(marge_attendue)} Go)")
    ecarts.extend(_ecarts_etat_gpu(texte))
    return ecarts


def _ecarts_etat_gpu(texte: str) -> list[str]:
    """L'etat du device publie est-il coherent avec les grandeurs publiees ?

    Un registre qui se dit "reserve mais inactif" alors qu'il publie une
    utilisation non nulle, ou une memoire tenue au-dela du seuil, se
    contredit : il invite a lancer un job sur un device occupe. C'est le meme
    defaut que la paire -- le controle compare le texte a lui-meme.

    Le controle porte sur la **ligne du device** (l etat et ses grandeurs),
    pas sur le texte entier : un contexte peut citer l ancien etat fausse
    sans que le registre s en contredise.
    """
    ecarts: list[str] = []
    ligne = _LIGNE_GPU_RE.search(texte)
    if ligne is None:
        # Une ligne de device presente mais illisible n'est pas un registre
        # sans device : c'est un registre dont l'etat n'est PAS controle. Le
        # signaler evite qu'un controle qui ne peut pas s'appliquer se
        # presente comme un controle passe.
        if "**GPU " in texte:
            ecarts.append(
                "la ligne du device n'est pas lisible (format inattendu) : "
                "l'etat du device n'est pas controle -- un registre qui "
                "s'echappe au controle n'est pas un registre valide")
        return ecarts
    ligne_gpu = ligne.group(0)
    if "reserve mais inactif" not in ligne.group(2):
        return ecarts
    util = _UTIL_RE.search(ligne_gpu)
    if util is not None and int(util.group(1)) > 0:
        ecarts.append(
            f"le registre se dit 'reserve mais inactif' alors qu'il publie "
            f"une utilisation de {util.group(1)} % : les deux se contredisent")
    vram = _VRAM_RE.search(ligne_gpu)
    if vram is not None:
        used = float(vram.group(1).replace(" ", "").replace(",", "."))
        if used >= MEMOIRE_REPOSEE_MIN_MIB:
            ecarts.append(
                f"le registre se dit 'reserve mais inactif' alors qu'il "
                f"publie {_entier(int(used))} Mio de memoire tenue "
                f"(seuil : {_entier(MEMOIRE_REPOSEE_MIN_MIB)} Mio) : un "
                f"modele resident sans calcul occupe deja le device")
    return ecarts


# --------------------------------------------------------------------------
# Les lectures
# --------------------------------------------------------------------------
def _run_guarded():
    """Importe l'organe de reference `scripts/ci/run_guarded.py`."""
    if str(CI_DIR) not in sys.path:
        sys.path.insert(0, str(CI_DIR))
    import run_guarded  # noqa: PLC0415 - import tardif, chemin ajoute ci-dessus
    return run_guarded


def lire_paire() -> Pair:
    """Lit la paire (engagement, plafond) **une fois**, et nomme le canal.

    La sonde de reference est le compteur de performance
    `Win32_PerfFormattedData_PerfOS_Memory` ; le canal de secours lit les
    memes grandeurs par une autre API du meme noyau. Le canal est nomme dans
    le registre : les deux ne lisent pas forcement le meme denominateur, et un
    registre qui ne dit pas lequel il a lu ne peut pas etre relu.

    Une lecture illisible **leve** : pas de registre sans mesure.
    """
    module = _run_guarded()
    try:
        reference = module._probe_perf_counter_commit()
    except AttributeError:
        reference = None
    if reference is not None:
        _pct, committed, limit = reference
        return Pair(int(committed), int(limit), channel="reference")
    secours = getattr(module, "_commit_charge_global_memory", None)
    if secours is None:
        raise RuntimeError("l'organe de reference ne sait plus lire la charge")
    lecture = secours()
    if lecture is None:
        raise RuntimeError(
            "charge de commit illisible sur les deux canaux : aucun registre "
            "n'est produit (fail-CLOSED)")
    _pct, committed, limit = lecture
    return Pair(int(committed), int(limit), channel="secours")


def lire_gpu(index: int) -> tuple[int, int, str, int, int, int, str]:
    """(memoire utilisee Mio, total Mio, bus id, processus de calcul, util %,
    clients d'affichage, identite de la carte).

    Chaque lecture nvidia-smi porte sur son **code de sortie** : un echec
    leve. La seule sortie standard ne distingue pas une liste de processus
    VIDE (zero processus de calcul) d'une lecture qui a echoue sans rien
    ecrire -- la seconde publiait "0 processus" pour un GPU que personne
    n'avait mesure.

    L'**identite** de la carte est lue dans la meme echantillon que le
    reste : elle est ce qui designe la carte, l'index n'etant qu'un
    emplacement (et les deux enumerations divergent des qu'une carte est
    perdue).

    L'**utilisation** est lue sur le device demande (`--id=`), dans la meme
    lecture que la memoire : c'est la grandeur **attribuable par device**.
    Elle est lue AVEC le code de sortie : un champ illisible fait echouer la
    commande, donc un device dont l'occupation est inconnue **leve** au lieu
    d'etre publie "inactif".

    La liste des processus reste lue, en **complement** : elle compte les
    processus que nvidia-smi rattache au device demande -- par `pmon`, qui
    attribue chaque processus a un device **et** donne son type. Elle ne
    peut pas conclure seule a l'inactivite (voir le module : sur certains
    hotes, elle vaut zero pour un device charge).
    """
    def _nvidia(args: list[str], lecture: str) -> str:
        proc = subprocess.run(["nvidia-smi", *args], capture_output=True,
                              text=True, encoding="utf-8", errors="replace")
        if proc.returncode != 0:
            message = (f"{lecture} : nvidia-smi a echoue "
                       f"(code {proc.returncode})")
            detail = (proc.stderr or proc.stdout or "").strip()
            if detail:
                message += f" : {detail}"
            raise RuntimeError(message)
        return proc.stdout or ""

    champs = _nvidia([
        f"--id={index}",
        "--query-gpu=memory.used,memory.total,pci.bus_id,utilization.gpu,uuid",
        "--format=csv,noheader,nounits"],
        f"GPU {index} illisible").strip().splitlines()
    if not champs:
        raise RuntimeError(f"GPU {index} illisible : nvidia-smi ne rend rien")
    colonnes = [part.strip() for part in champs[0].split(",")]
    if len(colonnes) < 4:
        raise RuntimeError(
            f"GPU {index} illisible : l'occupation du device n'est pas lue "
            "(nvidia-smi n'a pas rendu le champ d'utilisation)")
    used, total, bus, util = colonnes[:4]
    try:
        util_pct = int(float(util))
    except ValueError as exc:
        raise RuntimeError(
            f"GPU {index} illisible : utilisation non numerique ({util!r})"
        ) from exc
    # L'identite vient APRES l'occupation : une reponse courte se diagnose
    # sur la grandeur qui decide de l'admission, pas sur celle qui la nomme.
    if len(colonnes) < 5 or not colonnes[4]:
        raise RuntimeError(
            f"GPU {index} illisible : l'identite de la carte n'est pas lue "
            "(nvidia-smi n'a pas rendu le champ d'identite) -- la commande "
            "publiee ne pourrait designer qu'un emplacement")
    uuid = colonnes[4]
    # #34178 : le discriminant est le TYPE que le pilote attribue au
    # processus, pas la memoire qu'il lui rend. Sur WDDM, `--query-compute-
    # apps` rend `[N/A]` pour TOUT le monde -- clients d'affichage ET job de
    # calcul : la memoire ne separe rien (mesure du 24/12 08:35Z : le job
    # torch et les quatre clients du GPU 2 rendent tous `[N/A]`).
    # `nvidia-smi pmon` rend, lui, le type : `C` pour un job de calcul,
    # `C+G` pour un client d'affichage. La lecture se fait donc sur `pmon`,
    # qui attribue en outre chaque processus a un **device** (par index),
    # alors que `--query-compute-apps` n'est pas attribuable par device.
    lignes = _nvidia(["pmon", "-c", "1"],
                     f"liste des processus du GPU {index} illisible").strip()
    processus, clients_dda = _types_pmon(lignes, index)
    return int(used), int(total), bus, processus, util_pct, clients_dda, uuid


def resoudre_index_par_uuid(gpu_uuid: str) -> int:
    """L'index nvidia-smi de la carte portant cet identite.

    L'identite est l'autorite : la carte se mesure **ou elle se trouve**,
    quel que soit son index du moment -- l'index suit l'emplacement, l'identite
    suit la carte, et un echange physique de cartes les inverse.

    Un identite absente de la machine est un **refus**, jamais un repli sur un
    index : la regie ne lance pas sur une autre carte que celle demandee
    (une carte PERDUE n'est d'ailleurs plus listee par nvidia-smi -- c'est
    le cas le plus frequent de cet absent).
    """
    proc = subprocess.run(
        ["nvidia-smi", "--query-gpu=uuid,index",
         "--format=csv,noheader,nounits"],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()
        raise RuntimeError(
            "nvidia-smi a echoue (code "
            f"{proc.returncode}) : les identites de cartes sont illisibles"
            + (f" : {detail}" if detail else ""))
    connues: dict[str, str] = {}
    for ligne in (proc.stdout or "").splitlines():
        ligne = ligne.strip()
        if not ligne:
            continue
        parts = [part.strip() for part in ligne.split(",")]
        if len(parts) >= 2:
            connues[parts[0]] = parts[1]
    if gpu_uuid not in connues:
        vues = ", ".join(sorted(connues)) if connues else "aucune"
        raise RuntimeError(
            f"carte {gpu_uuid} absente de la machine -- identites vues : "
            f"{vues} ; aucun lancement n'est admis (aucun repli sur un "
            "index : l'index ne designe pas une carte)")
    try:
        return int(connues[gpu_uuid])
    except ValueError as exc:
        raise RuntimeError(
            f"index de la carte {gpu_uuid} illisible "
            f"({connues[gpu_uuid]!r})") from exc


def _types_pmon(lignes: str, index: int) -> tuple[int, int]:
    """(jobs de calcul, clients d'affichage) sur le device `index`.

    `nvidia-smi pmon -c 1` rend une ligne par processus : index du device,
    pid, **type**, puis les compteurs d'activite. Le type est le
    discriminant mesure : `C` est un job de calcul ; un type qui porte `G`
    est un client d'affichage (DirectX), qui ouvre un contexte sur le bus
    sans contexte de calcul.

    Mesure du 24/12 08:35Z sur cette machine, dans le MEME echantillon :
    quatre clients du GPU 2 en `C+G` (ShellHost, msedge x2, Docker
    Desktop) et le job de calcul torch en `C` -- discriminant net.

    Un type inconnu est compte comme un **job** : l'incertitude est
    resolue du cote prudent (le device est declare occupe), jamais du cote
    favorable. De meme, un processus que `pmon` ne nomme pas du tout n'est
    pas compte comme un client d'affichage.
    """
    calcul = 0
    clients = 0
    for ligne in lignes.splitlines():
        ligne = ligne.strip()
        if not ligne or ligne.startswith("#"):
            continue
        champs = ligne.split()
        if len(champs) < 3:
            continue
        idx, pid, type_processus = champs[0], champs[1], champs[2]
        if pid == "-" or idx != str(index):
            continue
        if "G" in type_processus:
            clients += 1
        else:
            calcul += 1
    return calcul, clients


def _work_disk(volume: str | None = None) -> str:
    """Volume de travail : l'argument s'il est donne, sinon COURSIA_WORK_DISK."""
    designe = volume or os.environ.get("COURSIA_WORK_DISK")
    if not designe:
        raise RuntimeError("COURSIA_WORK_DISK n'est pas définie : indiquez le "
                           "volume de travail mesuré (ex. /).")
    return designe


def lire_disque(chemin: str | None = None) -> float:
    """Espace libre du disque de travail, en Go."""
    return shutil.disk_usage(_work_disk(chemin)).free / GIB


def mesurer(gpu_index: int = 2, disque: str | None = None,
            gpu_uuid: str | None = None) -> Measure:
    """Mesure l'instant : paire, GPU, disque.

    La carte est designee soit par son **index** (`gpu_index`), soit par son
    **identite** (`gpu_uuid`). L'identite l'emporte : elle designe la carte,
    l'index un emplacement, et les deux enumerations divergent des qu'une
    carte est perdue.

    Une carte demandee par identite qui n'est plus la carte mesuree est un
    **refus** : l'echange physique a eu lieu entre la resolution et la
    mesure, et l'admission doit s'arreter la.
    """
    if gpu_uuid is not None:
        gpu_index = resoudre_index_par_uuid(gpu_uuid)
    pair = lire_paire()
    used, total, bus, processus, util, clients_dda, uuid = lire_gpu(gpu_index)
    if gpu_uuid is not None and uuid != gpu_uuid:
        raise RuntimeError(
            f"la carte mesuree ({uuid}) n'est pas la carte demandee "
            f"({gpu_uuid}) : l'identite a change entre la resolution et la "
            "mesure -- aucun lancement n'est admis")
    return Measure(
        pair=pair,
        gpu_index=gpu_index,
        gpu_used_mib=used,
        gpu_total_mib=total,
        gpu_bus_id=bus,
        gpu_compute_processes=processus,
        gpu_dda_clients=clients_dda,
        gpu_util_pct=util,
        disk_free_gib=lire_disque(disque),
        timestamp_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ"),
        gpu_uuid=uuid,
    )


# --------------------------------------------------------------------------
# La CLI
# --------------------------------------------------------------------------
def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Registre GPU : rendu et controle de coherence.")
    parser.add_argument("--gpu-index", type=int, default=2,
                        help="index du device (2 = le GPU de la lane)")
    parser.add_argument("--gpu-uuid", default=None, metavar="UUID",
                        help="identite de la carte a mesurer : elle est "
                             "designee par sa carte, pas par son index ; un "
                             "identite absente de la machine est refusee")
    parser.add_argument("--disque", default=None,
                        help="disque de travail (defaut : COURSIA_WORK_DISK)")
    parser.add_argument("--json", action="store_true",
                        help="rend la mesure en JSON au lieu du registre")
    parser.add_argument("--check", metavar="FICHIER",
                        help="controle la coherence d'un registre redige")
    parser.add_argument("--contexte", default="",
                        help="ligne de contexte (ce que la lane a produit)")
    args = parser.parse_args(argv)

    if args.check:
        texte = Path(args.check).read_text(encoding="utf-8")
        ecarts = divergences(texte)
        if ecarts:
            for ecart in ecarts:
                print(f"ECART : {ecart}")
            return 1
        print("OK : le registre publie est coherent avec sa propre paire.")
        return 0

    try:
        mesure = mesurer(args.gpu_index, args.disque, args.gpu_uuid)
    except (RuntimeError, OSError, ValueError) as exc:
        print(f"REFUS : {exc}", file=sys.stderr)
        return 2

    if args.json:
        commande = (GPU_ENV_PAR_IDENTITE.format(uuid=mesure.gpu_uuid)
                    if mesure.identite_lue else GPU_ENV_PAR_INDEX)
        print(json.dumps({
            "timestamp_utc": mesure.timestamp_utc,
            "lane": mesure.lane,
            "instrument": INSTRUMENT,
            "canal": mesure.pair.channel,
            "committed_bytes": mesure.pair.committed_bytes,
            "limit_bytes": mesure.pair.limit_bytes,
            "pct": mesure.pair.pct,
            "margin_bytes": mesure.pair.margin_bytes,
            "margin_gib": round(mesure.pair.margin_gib, 3),
            "gpu_index": mesure.gpu_index,
            "gpu_uuid": mesure.gpu_uuid,
            "gpu_env": commande,
            "gpu_used_mib": mesure.gpu_used_mib,
            "gpu_total_mib": mesure.gpu_total_mib,
            "gpu_bus_id": mesure.gpu_bus_id,
            "gpu_compute_processes": mesure.gpu_compute_processes,
            "gpu_dda_clients": mesure.gpu_dda_clients,
            "gpu_util_pct": mesure.gpu_util_pct,
            "disk_free_gib": round(mesure.disk_free_gib, 1),
        }, ensure_ascii=False, indent=2))
        return 0

    print(render(mesure, contexte=args.contexte))
    return 0


if __name__ == "__main__":
    sys.exit(main())
