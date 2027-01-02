#!/usr/bin/env python3
r"""Tests de l'organe de rejeu du corpus Lean nagi-quant (#35632).

Pinent les cinq responsabilites de l'organe, et surtout les trois pieges
qu'il ferme :

1. le PARSAGE est celui de l'organe natif (`audit_nf185_axioms`), et il lit
   la liste d'axiomes **etalee sur plusieurs lignes** -- la forme que Lean
   produit des que la liste depasse la largeur d'ecriture, presente dans la
   majorite des piliers. Un parseur naif (une ligne = une declaration)
   perdrait `Classical.choice` et `Quot.sound` ;
2. une **commande `#print axioms` sans declaration lue** est un echec : une
   sortie tronquee ne passe pas sous un code de sortie nul ;
3. un axiome **hors liste blanche** est signale, comme `sorryAx` et comme une
   erreur de compilation -- les trois temoins negatifs sont verifies ;
4. un pilier **sans receipt** alors que des receipts sont attendus n'est pas
   lu comme « sans ecart » : il est nomme, compte, et le code de sortie est 3.

Hors-ligne : aucun test ne compile de Lean, ne lance de processus et ne
touche le reseau ; la compilation est simulee par un log et un code de sortie.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "research"))

import nagi_quant_lean_replay as replay  # noqa: E402

# Forme reelle de la sortie de Lean : la liste des axiomes separee sur
# plusieurs lignes quand elle depasse la largeur d'ecriture.
LOG_SAIN = (
    "'Pillar1.theorem1a_bennett_bit_gain' depends on axioms: [propext,\n"
    " Classical.choice,\n"
    " Quot.sound]\n"
    "'Pillar1.theorem1b_qfield_nonvacuity' does not depend on any axioms\n"
)

SOURCE_SAIN = (
    "-- un commentaire qui mentionne #print axioms Foo.barne doit pas compter\n"
    "#print axioms Pillar1.theorem1a_bennett_bit_gain\n"
    "#print axioms Pillar1.theorem1b_qfield_nonvacuity\n"
)


def analyse(log: str, source: str = SOURCE_SAIN, allow=()):
    """Analyse un log simule avec la normalisation neutre (tests hermetiques)."""
    report = replay.PillarReport(pillar="1", file="Pillar1.lean")
    report.print_commands = replay.count_print_commands(source)
    replay.analyse_output(report, log, allow, lambda name: name)
    return report


# --- 1. le parseur natif lit la liste etalee --------------------------------

def test_le_parseur_lit_une_liste_d_axiomes_etalee():
    report = analyse(LOG_SAIN)
    assert [name for name, _ in report.audited] == [
        "Pillar1.theorem1a_bennett_bit_gain",
        "Pillar1.theorem1b_qfield_nonvacuity",
    ]
    assert report.audited[0][1] == ["propext", "Classical.choice", "Quot.sound"]
    assert report.audited[1][1] == []
    assert report.violations == []


def test_le_compte_des_commandes_ignore_les_lignes_de_commentaire():
    assert replay.count_print_commands(SOURCE_SAIN) == 2


# --- 2. les trois temoins negatifs ------------------------------------------

def test_un_axiome_hors_liste_blanche_est_signale():
    log = "'Pillar1.theorem1a' depends on axioms: [propext, Montrouge.m_axiom]\n"
    report = analyse(log)
    assert any("hors liste blanche" in reason for reason in report.violations)


def test_sorry_ax_est_signale():
    log = "'Pillar1.theorem1a' depends on axioms: [propext, sorryAx]\n"
    report = analyse(log)
    assert any("sorryAx" in reason for reason in report.violations)


def test_une_erreur_de_compilation_est_signalee():
    log = "Pillar1.lean:12:5: error: unknown identifier 'foo'\n"
    report = analyse(log)
    assert any("erreur" in reason for reason in report.violations)


def test_une_sortie_tronquee_est_signalee():
    # Le source annonce deux commandes, le log n'en rend qu'une.
    report = analyse(LOG_SAIN.splitlines()[0] + "\n")
    assert any("declaration(s) lue(s)" in reason for reason in report.violations)


def test_un_code_de_sortie_non_nul_est_signale():
    report = analyse(LOG_SAIN)
    report.exit_code = 1
    replay.analyse_output(report, LOG_SAIN, (), lambda name: name)
    assert any("code de sortie" in reason for reason in report.violations)


# --- 3. la confrontation aux receipts ---------------------------------------

def test_un_ecart_avec_le_receipt_amont_est_signale(tmp_path):
    receipts = tmp_path / "receipts"
    receipts.mkdir()
    (receipts / "Pillar1_receipt.txt").write_text(
        "'Pillar1.theorem1a_bennett_bit_gain' depends on axioms: [propext]\n"
        "'Pillar1.theorem1b_qfield_nonvacuity' does not depend on any axioms\n"
        "'Pillar1.theorem1c_ajoute' does not depend on any axioms\n",
        encoding="utf-8",
    )
    report = analyse(LOG_SAIN)
    assert replay.compare_with_receipts([report], receipts) == 1
    assert report.receipt_compared is True
    assert report.receipt_only == ["Pillar1.theorem1c_ajoute"]
    assert report.replay_only == []
    assert report.axiom_drift == ["Pillar1.theorem1a_bennett_bit_gain"]


def test_un_receipt_absent_est_compte_et_ne_passe_pas_silencieusement(tmp_path):
    # Dossier de receipts vide : aucune confrontation n'a eu lieu.
    receipts = tmp_path / "receipts"
    receipts.mkdir()
    report = analyse(LOG_SAIN)
    assert replay.compare_with_receipts([report], receipts) == 0
    assert report.receipt_compared is False
    assert replay.missing_receipts([report]) == ["Pillar1"]


# --- 4. la CLI : codes de retour --------------------------------------------

def ecrire_pilier_sain(tmp_path):
    """Pose un pilier sain deja compile (source, log, code de sortie, duree)."""
    formal = tmp_path / "formal"
    formal.mkdir()
    (formal / "Pillar1_X.lean").write_text(SOURCE_SAIN, encoding="utf-8")
    logs = tmp_path / "logs"
    logs.mkdir()
    (logs / "Pillar1_X.log").write_text(LOG_SAIN, encoding="utf-8")
    (logs / "Pillar1_X.rc").write_text("0\n", encoding="utf-8")
    (logs / "Pillar1_X.secs").write_text("7.5\n", encoding="utf-8")


def test_la_cli_rend_2_si_le_dossier_des_piliers_est_absent(tmp_path):
    code = replay.main(
        [
            "--formal-dir",
            str(tmp_path / "absent"),
            "--out-dir",
            str(tmp_path / "out"),
            "--parse-only",
        ]
    )
    assert code == 2


def test_la_cli_rend_1_et_pose_le_json_si_un_pilier_echoue(tmp_path):
    formal = tmp_path / "formal"
    formal.mkdir()
    (formal / "Pillar1_X.lean").write_text(SOURCE_SAIN, encoding="utf-8")
    logs = tmp_path / "logs"
    logs.mkdir()
    (logs / "Pillar1_X.log").write_text(
        "'Pillar1.theorem1a_bennett_bit_gain' depends on axioms: [propext, sorryAx]\n",
        encoding="utf-8",
    )
    (logs / "Pillar1_X.rc").write_text("1\n", encoding="utf-8")
    (logs / "Pillar1_X.secs").write_text("1.0\n", encoding="utf-8")
    rapport = tmp_path / "replay.json"

    code = replay.main(
        [
            "--formal-dir",
            str(formal),
            "--out-dir",
            str(tmp_path),
            "--parse-only",
            "--json",
            str(rapport),
        ]
    )
    assert code == 1
    contenu = json.loads(rapport.read_text(encoding="utf-8"))
    assert "Pillar1_X.lean" in contenu["failed_pillars"]
    assert contenu["audited_declarations"] == 1
    assert contenu["print_commands"] == 2


def test_la_cli_rend_0_sur_un_pilier_sain(tmp_path):
    ecrire_pilier_sain(tmp_path)

    code = replay.main(
        ["--formal-dir", str(tmp_path / "formal"), "--out-dir", str(tmp_path), "--parse-only"]
    )
    assert code == 0


def test_la_cli_rend_3_si_le_dossier_des_receipts_est_vide(tmp_path, capsys):
    ecrire_pilier_sain(tmp_path)
    receipts = tmp_path / "receipts"
    receipts.mkdir()
    rapport = tmp_path / "replay.json"

    code = replay.main(
        [
            "--formal-dir",
            str(tmp_path / "formal"),
            "--out-dir",
            str(tmp_path),
            "--parse-only",
            "--receipts-dir",
            str(receipts),
            "--json",
            str(rapport),
        ]
    )
    assert code == 3
    contenu = json.loads(rapport.read_text(encoding="utf-8"))
    assert contenu["receipts"] == {"compared": 0, "missing": ["Pillar1"]}
    assert contenu["receipt_drift"] == {}
    tableau = capsys.readouterr().out
    assert "0 compare(s) sur 1 pilier(s), 1 absent(s) : Pillar1" in tableau
    assert tableau.rstrip().splitlines()[-1].endswith("NON")


def test_la_cli_rend_3_si_le_dossier_des_receipts_est_mal_ecrit(tmp_path):
    ecrire_pilier_sain(tmp_path)
    rapport = tmp_path / "replay.json"

    code = replay.main(
        [
            "--formal-dir",
            str(tmp_path / "formal"),
            "--out-dir",
            str(tmp_path),
            "--parse-only",
            "--receipts-dir",
            str(tmp_path / "recettes"),
            "--json",
            str(rapport),
        ]
    )
    assert code == 3
    contenu = json.loads(rapport.read_text(encoding="utf-8"))
    assert contenu["receipts"] == {"compared": 0, "missing": ["Pillar1"]}


def test_la_cli_rend_0_quand_chaque_pilier_est_compare_sans_ecart(tmp_path, capsys):
    ecrire_pilier_sain(tmp_path)
    receipts = tmp_path / "receipts"
    receipts.mkdir()
    (receipts / "Pillar1_receipt.txt").write_text(LOG_SAIN, encoding="utf-8")
    rapport = tmp_path / "replay.json"

    code = replay.main(
        [
            "--formal-dir",
            str(tmp_path / "formal"),
            "--out-dir",
            str(tmp_path),
            "--parse-only",
            "--receipts-dir",
            str(receipts),
            "--json",
            str(rapport),
        ]
    )
    assert code == 0
    contenu = json.loads(rapport.read_text(encoding="utf-8"))
    assert contenu["receipts"] == {"compared": 1, "missing": []}
    assert contenu["receipt_drift"] == {}
    tableau = capsys.readouterr().out
    assert "1 compare(s) sur 1 pilier(s), 0 absent(s)" in tableau
    assert tableau.rstrip().splitlines()[-1].endswith("oui")


def test_la_cli_rend_3_si_un_receipt_diverge(tmp_path):
    ecrire_pilier_sain(tmp_path)
    receipts = tmp_path / "receipts"
    receipts.mkdir()
    (receipts / "Pillar1_receipt.txt").write_text(
        "'Pillar1.theorem1a_bennett_bit_gain' depends on axioms: [propext]\n"
        "'Pillar1.theorem1b_qfield_nonvacuity' does not depend on any axioms\n",
        encoding="utf-8",
    )
    rapport = tmp_path / "replay.json"

    code = replay.main(
        [
            "--formal-dir",
            str(tmp_path / "formal"),
            "--out-dir",
            str(tmp_path),
            "--parse-only",
            "--receipts-dir",
            str(receipts),
            "--json",
            str(rapport),
        ]
    )
    assert code == 3
    contenu = json.loads(rapport.read_text(encoding="utf-8"))
    assert contenu["receipts"] == {"compared": 1, "missing": []}
    assert contenu["receipt_drift"]["1"]["axiom_drift"] == ["Pillar1.theorem1a_bennett_bit_gain"]


def test_sans_receipts_fournis_la_cli_annonce_qu_elle_n_a_rien_compare(tmp_path, capsys):
    ecrire_pilier_sain(tmp_path)
    rapport = tmp_path / "replay.json"

    code = replay.main(
        [
            "--formal-dir",
            str(tmp_path / "formal"),
            "--out-dir",
            str(tmp_path),
            "--parse-only",
            "--json",
            str(rapport),
        ]
    )
    assert code == 0
    contenu = json.loads(rapport.read_text(encoding="utf-8"))
    assert contenu["receipts"] is None
    tableau = capsys.readouterr().out
    assert "receipts   : aucun fourni -- aucune confrontation" in tableau
    assert tableau.rstrip().splitlines()[-1].endswith("-")


# --- 5. la decouverte des piliers -------------------------------------------

def test_les_piliers_sont_tries_par_numero(tmp_path):
    for nom in ("Pillar10_Z.lean", "Pillar2_A.lean", "Pillar1_B.lean"):
        (tmp_path / nom).write_text("-- vide\n", encoding="utf-8")
    (tmp_path / "Notes.lean").write_text("-- hors perimetre\n", encoding="utf-8")
    trouves = replay.find_pillars(tmp_path)
    assert [number for number, _ in trouves] == [1, 2, 10]
    assert [path.name for _, path in trouves] == [
        "Pillar1_B.lean",
        "Pillar2_A.lean",
        "Pillar10_Z.lean",
    ]


@pytest.mark.parametrize(
    "chemin,attendu",
    [
        ("leanprover/lean4:v4.37.1", "4.37.1"),
        ("leanprover/lean4:v4.36.0", "4.36.0"),
    ],
)
def test_la_version_attendue_est_extraite_du_chemin_du_toolchain(chemin, attendu):
    assert replay.expected_version(chemin) == attendu
    assert replay.expected_version(replay.DEFAULT_TOOLCHAIN) == "4.37.1"
