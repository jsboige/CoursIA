#!/usr/bin/env python3
"""La preuve des trois etages de la ventilation GPU -- et son temoin.

#33460 : le mecanisme a trois etages (gate du ledger -> observation `held`
pre-run -> observation `released`) est **code** dans `scripts/ci/run_guarded.py`,
mais rien ne prouvait qu'un run donne etait passe par les trois etages, dans
l'ordre. Un run lance par un script a la main (le cas mesure : la campagne
#15293 du 2026-12-23) occupe le device sans que le registre le dise : le
ledger portait encore `released` du 2026-12-22 pendant que la carte 2 etait
occupee.

Ce fichier est le temoin de l'organe `scripts/ci/gpu_stage_proof.py` :

* un journal complet produit une preuve **complete** et un code de sortie 0 ;
* un journal sans etage, un journal dont les etages sont **hors ordre**, un
  journal qui porte un **refus** du lanceur, produisent une preuve INCOMPLETE
  et un code de sortie 1 -- l'organe n'est pas un tampon ;
* un registre qui contredit sa propre paire est signale (le controle est
  celui de `gpu_register.divergences`, le meme que `--check`).

Aucun test de ce fichier ne parle au reseau ni au GPU : le journal est un
texte, la preuve est une fonction pure.
"""
from __future__ import annotations

import sys
from pathlib import Path
from types import SimpleNamespace

RACINE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(RACINE / "ci"))

import gpu_stage_proof as gsp  # noqa: E402

JOURNAL_COMPLET = """\
[12:00:00] run_guarded : plafond processus 48.0 GiB, plancher machine 4.0 GiB
[12:00:01] admission GPU : verdict OK_TO_RUN pour myia-ai-01#gpu2 -- demarrage autorise
[12:00:02] gpu-reservation : held ecrit pour myia-ai-01#gpu2 (debut 2026-12-23T12:00:02.000000Z) AVANT le lancement -- la reservation existe avant le premier appel CUDA
[12:00:03] gpu-reservation : held PUBLIE sur ops/gpu-ledger -- la flotte voit la reservation (push 1234abcd)
[12:10:00] gpu-reservation : released ecrit pour myia-ai-01#gpu2 (sortie normale) -- hold du 2026-12-23T12:00:02.000000Z ferme a 2026-12-23T12:10:00.000000Z
[12:10:01] termine rc=0 en 601 s -- sous les deux plafonds
"""

JOURNAL_SANS_HELD = """\
[12:00:00] run_guarded : plafond processus 48.0 GiB, plancher machine 4.0 GiB
[12:00:01] admission GPU : verdict OK_TO_RUN pour myia-ai-01#gpu2 -- demarrage autorise
[12:10:00] gpu-reservation : released ecrit pour myia-ai-01#gpu2 (sortie normale)
[12:10:01] termine rc=0 en 601 s -- sous les deux plafonds
"""

JOURNAL_HORS_ORDRE = """\
[12:00:00] gpu-reservation : released ecrit pour myia-ai-01#gpu2 (sortie normale)
[12:00:01] admission GPU : verdict OK_TO_RUN pour myia-ai-01#gpu2 -- demarrage autorise
[12:00:02] gpu-reservation : held ecrit pour myia-ai-01#gpu2 (debut 2026-12-23T12:00:02.000000Z) AVANT le lancement
[12:10:01] termine rc=0 en 601 s -- sous les deux plafonds
"""

JOURNAL_REFUSE = """\
[12:00:00] REFUS : gate gpu-reservation verdict HOLD pour myia-ai-01#gpu2 (held par une autre lane) -- rien n'est lance.
[12:00:01] termine rc=5 en 0 s
"""

#: Un registre coherent : la marge est le complement de la paire publiee.
REGISTRE_COHERENT = """\
Registre GPU — lane `myia-ai-01:CoursIA-2` — 2026-12-23T12:10:00Z

**GPU 2 (nvidia-smi), carte `GPU-b2d7d542-280b-79f8-2d92-56e57409784d` : en usage.** 10 012 Mio sur 24 564 Mio utilises (40,8 %), utilisation du device : **20 %**, processus de calcul (type `C`) sur ce device : 1 (bus `00000000:72:00.0`).

**Admission d'un lancement — les deux gardes :**

- charge de commit de l'hote : `Win32_PerfFormattedData_PerfOS_Memory (CommittedBytes / CommitLimit)` (canal reference) = **320,0 Go / 383,8 Go = 83,4 %**, soit une **marge de 63,8 Go**.
- commande : `CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=GPU-b2d7d542-280b-79f8-2d92-56e57409784d` — la carte est designee par son identite.
"""

#: Le meme registre, avec une marge recopiee d'une autre grandeur.
REGISTRE_INCOHERENT = REGISTRE_COHERENT.replace(
    "marge de 63,8 Go", "marge de 109,4 Go")


def test_journal_complet_donne_une_preuve_complete():
    preuve = gsp.prouver(JOURNAL_COMPLET)
    assert preuve.complet
    assert preuve.ordre_ok
    assert preuve.publie
    assert [e.num for e in preuve.etages] == [1, 2, 3]
    assert all(e.present for e in preuve.etages)


def test_un_etage_manquant_rend_la_preuve_incomplete():
    preuve = gsp.prouver(JOURNAL_SANS_HELD)
    assert not preuve.complet
    assert preuve.etages[1].present is False
    assert any("etage 2" in ecart for ecart in preuve.ecarts())


def test_des_etages_hors_ordre_rendent_la_preuve_incomplete():
    preuve = gsp.prouver(JOURNAL_HORS_ORDRE)
    assert all(e.present for e in preuve.etages)
    assert not preuve.ordre_ok
    assert not preuve.complet


def test_un_refus_du_lanceur_invalide_la_preuve():
    preuve = gsp.prouver(JOURNAL_REFUSE)
    assert not preuve.complet
    assert preuve.refus
    assert any("refuse" in ecart for ecart in preuve.ecarts())


def test_un_journal_vide_ne_prouve_rien():
    preuve = gsp.prouver("")
    assert not preuve.complet
    assert len(preuve.ecarts()) == 3


def test_un_registre_coherent_est_accepte():
    preuve = gsp.prouver(JOURNAL_COMPLET, REGISTRE_COHERENT)
    assert preuve.registre_liste
    assert preuve.registre_ok
    assert preuve.complet


def test_un_registre_incoherent_est_signale():
    preuve = gsp.prouver(JOURNAL_COMPLET, REGISTRE_INCOHERENT)
    assert preuve.registre_liste
    assert not preuve.registre_ok
    assert preuve.registre_ecarts


def test_le_code_de_sortie_refuse_un_organe_incomplet(tmp_path, capsys):
    journal = tmp_path / "run.log"
    journal.write_text(JOURNAL_SANS_HELD, encoding="utf-8")
    assert gsp.main(["--journal", str(journal)]) == 1
    sortie = capsys.readouterr().out
    assert "VERDICT : la preuve n'est pas complete." in sortie


def test_le_code_de_sortie_accepte_une_preuve_complete(tmp_path, capsys):
    journal = tmp_path / "run.log"
    journal.write_text(JOURNAL_COMPLET, encoding="utf-8")
    registre = tmp_path / "registre.md"
    registre.write_text(REGISTRE_COHERENT, encoding="utf-8")
    assert gsp.main(["--journal", str(journal), "--registre", str(registre)]) == 0
    sortie = capsys.readouterr().out
    assert "VERDICT : le run est passe par les trois etages" in sortie


def test_un_journal_illisible_est_une_erreur_d_usage(tmp_path):
    assert gsp.main(["--journal", str(tmp_path / "absent.log")]) == 2


def test_le_lanceur_ecrit_le_registre_produit_par_l_organe(tmp_path, monkeypatch):
    """Le registre d'un run garde est RENDU par l'organe de mesure."""
    sys.path.insert(0, str(RACINE / "ci"))
    import gpu_register
    import run_guarded

    mesure = gpu_register.Measure(
        pair=gpu_register.Pair(committed_bytes=100 * gpu_register.GIB,
                               limit_bytes=200 * gpu_register.GIB),
        gpu_index=2, gpu_used_mib=1000, gpu_total_mib=24564,
        gpu_bus_id="00000000:72:00.0", gpu_compute_processes=1,
        gpu_util_pct=10, disk_free_gib=100.0,
        timestamp_utc="2026-12-23T12:10:00Z")
    monkeypatch.setattr(gpu_register, "mesurer", lambda index: mesure)

    registre = tmp_path / "registre.md"
    args = SimpleNamespace(gpu_register=str(registre))
    gpu_res = {"entity": "myia-ai-01#gpu2", "workload": "sonde-test"}
    assert run_guarded._write_gpu_register(gpu_res, args, None)
    texte = registre.read_text(encoding="utf-8")
    assert "Registre GPU" in texte
    assert "sonde-test" in texte
    # Le registre produit est relisible par l'organe lui-meme.
    assert gpu_register.divergences(texte) == []


def test_le_lanceur_n_ecrit_pas_de_registre_sans_device(tmp_path):
    sys.path.insert(0, str(RACINE / "ci"))
    import run_guarded

    args = SimpleNamespace(gpu_register=str(tmp_path / "registre.md"))
    assert not run_guarded._write_gpu_register(None, args, None)
    assert not (tmp_path / "registre.md").exists()


def test_le_lanceur_signale_un_device_illisible(tmp_path):
    sys.path.insert(0, str(RACINE / "ci"))
    import run_guarded

    class Journal:
        """Le journal du lanceur est un flux : `_say` y ecrit une ligne."""

        def __init__(self):
            self.lignes: list[str] = []

        def write(self, texte: str) -> None:
            self.lignes.append(texte.rstrip("\n"))

        def flush(self) -> None:
            return None

    args = SimpleNamespace(gpu_register=str(tmp_path / "registre.md"))
    gpu_res = {"entity": "myia-ai-01#gpuX", "workload": "sonde-test"}
    journal = Journal()
    assert not run_guarded._write_gpu_register(gpu_res, args, journal)
    assert any("device illisible" in ligne for ligne in journal.lignes)
