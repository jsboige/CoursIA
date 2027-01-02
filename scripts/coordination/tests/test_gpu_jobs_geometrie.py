"""Le registre des jobs GPU ne doit pas declarer un besoin sous la mesure.

Un job declare dans `scripts/coordination/gpu_jobs.json` est lu par la porte
de RAM de l'hote (`scripts/ci/check_memory_headroom.ps1`) : le besoin
declaré est compare a la RAM **libre** mesuree au moment du plan. Une
declaration inferieure au besoin reel n'est pas neutre -- elle laisse le
plan admettre un job qui ne tient pas, sur la seule foi d'un nombre ecrit a
la main dans un registre.

Ce que ces temoins prouvent, sur la geometrie mesuree du bras GRPO 9B
(Qwen3.5-9B) le 2027-01-02 sur la carte 2 de `myia-ai-01` :

- le besoin de RAM declare par chaque job 9B est **au-dessus** du pic
  resident mesure (36,8 Gio) plus la marge d'usage (4,0 Gio) ;
- le besoin de VRAM declare est au-dessus du pic mesure sur la carte
  (24 066 Mio sur 24 564 Mio) ;
- la commande portee par le job declenche **la geometrie mesuree**
  (budget de completion, micro-batch, accumulation) et pas une autre ;
- la duree declaree couvre la projection mesuree (temps du pas le plus lent
  mesure x 100 pas), et pas une estimation de plan ;
- la geometrie mesuree **porte un signal** : un pas avec `grad_norm` non
  nul et des completions terminees naturellement (`mean_terminated_length`
  non nul). C'est ce qui refute « le 9B ne termine jamais ».

Ces cinq points ont **echoue** sur le registre d'avant : le besoin RAM
valait 20,0 Gio (sous le pic resident mesure), la commande portait la
geometrie qui produisait un OOM CUDA mesure deux fois le 30/12, et la
duree declaree reprenait un cout de plan et non la mesure.
L'agregat `geometrie_9b_mesures.json` est la source des valeurs mesurees ;
il est falsifiable (chaque grandeur porte sa provenance).
"""
from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[3]
REGISTRE = RACINE / "scripts" / "coordination" / "gpu_jobs.json"
AGREGAT = (
    RACINE
    / "MyIA.AI.Notebooks"
    / "QuantConnect"
    / "ML-Training-Pipeline"
    / "scripts"
    / "results"
    / "m19_minicpm5_grpo"
    / "geometrie_9b_mesures.json"
)

#: Prefixe des ids de job du bras 9B dans le registre.
PREFIXE_9B = "grpo-qwen35-9b-seed-"


def _charges() -> list[dict]:
    """Les entrees du registre des jobs GPU."""
    registre = json.loads(REGISTRE.read_text(encoding="utf-8"))
    return registre["jobs"]


def _jobs_9b() -> list[dict]:
    """Les jobs du bras 9B (les quatre graines du second backbone)."""
    return [j for j in _charges() if j.get("id", "").startswith(PREFIXE_9B)]


def _agregat() -> dict:
    """L'agregat des mesures de la geometrie 9B."""
    return json.loads(AGREGAT.read_text(encoding="utf-8"))


def test_les_jobs_9b_sont_present_et_complets():
    """Le registre expose bien les quatre graines du bras 9B.

    Temoin de presence : un registre vide ou ampute rendrait les temoins
    suivants silencieusement verts (une boucle sur zero element ne teste
    rien).
    """
    jobs = _jobs_9b()
    assert len(jobs) == 4, f"attendu 4 jobs 9B, trouve {len(jobs)}"
    for job in jobs:
        assert job.get("cmd"), f"job {job['id']} : commande absente"
        assert job.get("issue"), f"job {job['id']} : issue absente"
        assert job.get("actor"), f"job {job['id']} : acteur absent"


def test_les_jobs_9b_declarent_un_besoin_de_ram_au_dessus_du_pic_mesure():
    """Le besoin RAM declare doit couvrir le pic resident mesure.

    Temoin negatif : le registre d'avant declarait 20,0 Gio pour un job dont
    le pic resident mesure est de 36,788 Gio -- la porte de RAM de l'hote
    aurait compare 20,0 Gio a la RAM libre et declare le job admissible.
    """
    mesures = _agregat()["mesures"]
    borne = mesures["rss_pic_gib"] + _agregat()["marge_ram_gib"]
    for job in _jobs_9b():
        declare = float(job["ram_gib"])
        assert declare >= borne, (
            f"job {job['id']} : besoin RAM declare {declare} Gio < pic resident "
            f"mesure {mesures['rss_pic_gib']} Gio + marge "
            f"{_agregat()['marge_ram_gib']} Gio = {borne} Gio"
        )


def test_les_jobs_9b_declarent_un_besoin_vram_au_dessus_du_pic_mesure():
    """Le besoin VRAM declare doit couvrir le pic mesure sur la carte.

    Temoin de controle : ce point etait deja vert avant la correction (le
    registre declarait 23,6 Gio pour un pic mesure de 23,50 Gio). Il sert
    de temoin positif : les quatre jobs 9B sont bien lus, et l'echec d'un
    autre temoin ne vient pas d'un registre illisible.
    """
    mesures = _agregat()["mesures"]
    borne = mesures["vram_pic_mib"] / 1024.0
    for job in _jobs_9b():
        declare = float(job["vram_gib"])
        assert declare >= borne, (
            f"job {job['id']} : besoin VRAM declare {declare} Gio < pic mesure "
            f"{mesures['vram_pic_mib']} Mio = {borne:.3f} Gio"
        )


def test_la_commande_des_jobs_9b_porte_la_geometrie_measuree():
    """La commande doit declencher la geometrie mesuree, et pas une autre.

    Temoin negatif : le registre d'avant portait `--per-device-batch 4
    --grad-accum 8`, une geometrie qui produit un OOM CUDA mesure deux
    fois le 30/12 ; la geometrie mesuree le 02/01 est micro-batch 2 et
    accumulation 16.
    """
    geometrie = _agregat()["geometrie"]
    for job in _jobs_9b():
        cmd = job["cmd"]
        trouve = {
            nom: int(valeur)
            for nom, valeur in re.findall(
                r"--(max-completion|per-device-batch|grad-accum) (\d+)", cmd
            )
        }
        for cle, attendu in (
            ("max-completion", geometrie["budget_completion_tokens"]),
            ("per-device-batch", geometrie["micro_batch"]),
            ("grad-accum", geometrie["grad_accum"]),
        ):
            assert trouve.get(cle) == attendu, (
                f"job {job['id']} : --{cle} {trouve.get(cle)} dans la commande, "
                f"geometrie mesuree {attendu} (commande : {cmd})"
            )


def test_la_duree_declaree_couvre_la_projection_measuree():
    """La duree declaree doit couvrir le temps de pas mesure.

    Temoin negatif : le registre d'avant declarait 1060 minutes, une
    estimation de plan ; le pas qui porte un gradient dure 2618 s, soit
    4 363 minutes pour 100 pas avant meme la marge.

    La borne retenue est la projection **du pas le plus lent observe**
    (2618 s), pas la moyenne : le pas 1 (1316 s) ne fait aucun backward
    (son gradient est nul par construction), il ne peut donc pas
    representer le regime d'un run qui apprend.
    """
    projection = _agregat()["projection_100_pas_minutes_max"]
    for job in _jobs_9b():
        declare = int(job["est_minutes"])
        assert declare >= projection, (
            f"job {job['id']} : duree declaree {declare} min < projection "
            f"mesuree {projection} min"
        )


def test_l_agregat_enregistre_un_signal_reel():
    """La geometrie mesuree doit porter un gradient, pas seulement une perte vide.

    Temoin de fond : le pas 1 est mort par construction (toutes les
    completions tronquees -> `grad_norm` 0), mais le pas 2 porte
    `grad_norm` 0,957 et des completions **terminees naturellement**
    (`mean_terminated_length` 953). C'est ce qui distingue « budget trop
    court » de « le modele ne termine jamais » : le 9B emet bien un EOS, a
    953 tokens en moyenne.

    L'absence d'artefact du run (tue par le plancher machine de la garde)
    ne doit pas faire disparaitre cette preuve : elle est portee par
    l'agregat.
    """
    signal = _agregat()["signal"]
    assert signal, "agregat : aucun pas enregistre"
    avec_gradient = [s for s in signal if float(s.get("grad_norm", 0)) > 0]
    assert avec_gradient, (
        "aucun pas ne porte de gradient : la geometrie mesuree ne produit "
        "aucun signal"
    )
    termines = [
        s for s in avec_gradient if float(s.get("mean_terminated_length", 0)) > 0
    ]
    assert termines, (
        "aucune completion ne se termine naturellement : le modele n'émet "
        "pas d'EOS dans le budget de completion"
    )


def test_l_agregat_des_mesures_porte_sa_provenance():
    """Un agregat sans provenance n'est pas falsifiable.

    Chaque grandeur mesuree doit dire comment elle a ete relevee : un
    agregat de nombres sans source ne peut etre ni verifie ni refute.
    """
    agregat = _agregat()
    provenance = agregat["provenance"]
    assert provenance.get("mesures"), "provenance : mesures absentes"
    for cle in ("vram", "rss", "commit", "duree"):
        assert provenance["mesures"].get(cle), f"provenance : source « {cle} » absente"
    assert agregat["mesure_le"].endswith("Z"), (
        "l'horodatage de mesure doit etre en UTC explicite"
    )
