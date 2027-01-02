"""Tests de l'enveloppe de commit derivee (bras 9B de la campagne GRPO).

Le temoin porte sur deux proprietes :

1. la **composition** du snapshot se lit dans les en-tetes `safetensors`,
   sans charger un seul octet de poids -- c'est ce qui permet de calculer
   l'enveloppe sur une machine qui n'a pas la carte ;
2. le **mapping copy-on-write** est une composante a part entiere de
   l'enveloppe : c'est lui qui a fait echouer le chargement 9B sous un
   plafond de 32 Gio, alors que le RSS ne montrait que 0,485 Gio.

Le test echoue sur `main` : le module `estimate_commit_envelope` n'y existe
pas (ImportError a la collection).
"""
from __future__ import annotations

import json
import struct
import subprocess
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

import estimate_commit_envelope as organ  # noqa: E402


def _ecrire_safetensors(chemin: Path, tenseurs: dict) -> None:
    """Ecrit un `.safetensors` minimal mais valide (en-tete + donnees)."""
    offset = 0
    entete = {}
    donnees = bytearray()
    for nom, (forme, dtype, taille) in tenseurs.items():
        entete[nom] = {
            "dtype": dtype,
            "shape": forme,
            "data_offsets": [offset, offset + taille],
        }
        offset += taille
        donnees.extend(b"\x00" * taille)
    brut = json.dumps(entete).encode("utf-8")
    with open(chemin, "wb") as fh:
        fh.write(struct.pack("<Q", len(brut)))
        fh.write(brut)
        fh.write(bytes(donnees))


def _snapshot(tmp_path: Path) -> Path:
    """Snapshot synthetique a l'echelle : 4 tenseurs de 8 MiB en BF16.

    L'echelle compte : l'enveloppe se mesure en Gio, et un tenseur de
    quelques octets ne prouverait rien du rapport entre mapping et copie.
    """
    dossier = tmp_path / "snapshot"
    dossier.mkdir()
    _ecrire_safetensors(
        dossier / "model-00001-of-00002.safetensors",
        {
            "embed.weight": ([4096, 1024], "BF16", 8 * 1024 * 1024),
            "lm_head.weight": ([4096, 1024], "BF16", 8 * 1024 * 1024),
        },
    )
    _ecrire_safetensors(
        dossier / "model-00002-of-00002.safetensors",
        {
            "layers.0.mlp.weight": ([4096, 1024], "BF16", 8 * 1024 * 1024),
            "layers.1.mlp.weight": ([4096, 1024], "BF16", 8 * 1024 * 1024),
        },
    )
    return dossier


def test_snapshot_vide_donne_une_erreur_nommee(tmp_path):
    vide = tmp_path / "vide"
    vide.mkdir()
    with pytest.raises(FileNotFoundError):
        organ._composer_snapshot(vide)


def test_composition_lit_les_entetes_sans_charger_les_poids(tmp_path):
    composition = organ._composer_snapshot(_snapshot(tmp_path))
    assert composition["fichiers"] == 2
    # 4 tenseurs de 4096 x 1024 elements.
    assert composition["params"] == 4 * 4096 * 1024
    assert composition["octets_donnees"] == 4 * 8 * 1024 * 1024
    assert composition["plus_gros_tenseur"]["octets"] == 8 * 1024 * 1024
    assert composition["plus_gros_tenseur"]["forme"] == [4096, 1024]


def test_le_mapping_copy_on_write_est_une_composante_de_l_enveloppe(tmp_path):
    """Le mapping se paye en totalite : la borne le contient, en octets."""
    composition = organ._composer_snapshot(_snapshot(tmp_path))
    enveloppe = organ._borne_inferieure(composition, "bfloat16", "diffuse")
    assert enveloppe["mapping_gib"] == pytest.approx(
        composition["octets_sur_disque"] / organ.GIB
    )
    # Le mapping n'est pas une ligne marginale : il domine l'enveloppe.
    assert enveloppe["mapping_gib"] > enveloppe["copie_transitoire_gib"]
    assert enveloppe["borne_inferieure_gib"] > enveloppe["mapping_gib"]


def test_le_float32_double_la_copie_du_plus_gros_tenseur(tmp_path):
    composition = organ._composer_snapshot(_snapshot(tmp_path))
    bf16 = organ._borne_inferieure(composition, "bfloat16", "diffuse")
    fp32 = organ._borne_inferieure(composition, "float32", "diffuse")
    assert fp32["copie_transitoire_gib"] == pytest.approx(
        2 * bf16["copie_transitoire_gib"]
    )
    assert fp32["borne_inferieure_gib"] > bf16["borne_inferieure_gib"]


def test_un_dtype_inconnu_est_refuse(tmp_path):
    composition = organ._composer_snapshot(_snapshot(tmp_path))
    with pytest.raises(ValueError):
        organ._borne_inferieure(composition, "float8_ecret", "diffuse")


def test_le_pic_de_commit_du_lanceur_est_relu(tmp_path):
    journal = tmp_path / "garde.log"
    journal.write_text(
        "[09:25:00] FIN : pic de commit du job 22.6 GiB / plafond 32.0 GiB "
        "(marge 9.4 GiB).\n",
        encoding="utf-8",
    )
    pic = organ._pic_de_commit_du_log(journal)
    assert pic["pic_gib"] == pytest.approx(22.6)
    assert pic["plafond_gib"] == pytest.approx(32.0)


def test_un_journal_sans_pic_de_commit_est_refuse(tmp_path):
    journal = tmp_path / "garde.log"
    journal.write_text("[09:25:00] FIN : rc=0\n", encoding="utf-8")
    with pytest.raises(ValueError):
        organ._pic_de_commit_du_log(journal)


def test_le_plafond_recommande_laisse_la_marge_au_dessus_du_pic():
    reco = organ._recommandation(27.3, 20.0)
    assert reco["plafond_recommande_gib"] == 33  # ceil(27.3 * 1.2)
    assert reco["plafond_recommande_gib"] > reco["pic_observe_gib"]


def test_un_seuil_sous_la_borne_sort_en_echec(tmp_path, capsys):
    """Le lanceur doit pouvoir refuser un plafond trop serre."""
    snapshot = _snapshot(tmp_path)
    code = organ.main(["--from-snapshot", str(snapshot), "--seuil-gib", "0.001"])
    assert code == 1
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["verdict"] == "INSUFFISANT"


def test_un_seuil_au_dessus_de_la_borne_passe(tmp_path, capsys):
    snapshot = _snapshot(tmp_path)
    code = organ.main(["--from-snapshot", str(snapshot), "--seuil-gib", "64"])
    assert code == 0
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["verdict"] == "SUFFISANT"
    assert rapport["enveloppe"]["borne_inferieure_gib"] > 0


def test_le_code_de_sortie_de_la_ligne_de_commande_refuse_le_plafond(tmp_path):
    """Le contrat CLI : exit 1 quand le plafond est sous la borne."""
    snapshot = _snapshot(tmp_path)
    fini = subprocess.run(
        [sys.executable, str(SCRIPTS / "estimate_commit_envelope.py"),
         "--from-snapshot", str(snapshot), "--seuil-gib", "0.001"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    assert fini.returncode == 1
    rapport = json.loads(fini.stdout)
    assert rapport["verdict"] == "INSUFFISANT"
