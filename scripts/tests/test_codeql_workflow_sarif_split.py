#!/usr/bin/env python3
"""Le decoupage analyse / televersement de `.github/workflows/codeql.yml` (#30383).

Pourquoi un test structurel et pas une relecture : le defaut d'origine n'etait
pas une ligne fausse mais un **couplage** -- `analyze@v4` televersait son SARIF
dans la meme etape que l'analyse, donc un `403` de quota au televersement
detruisait un resultat deja calcule (run 47021346036, job 143981271769,
tentative 1 : analyse de 5 min, puis `API rate limit exceeded for installation`
a 03:48:50Z ; la tentative 2 a rejoue l'analyse entiere). Un futur passage qui
re-poserait `upload: always` ou qui retirerait `continue-on-error` remettrait ce
couplage sans qu'aucun test de code ne rougisse : ce fichier le rend visible.

Ce qui est verrouille :

1. l'etape `analyze` n'uploade pas elle-meme et nomme un repertoire de SARIF ;
2. le televersement est une etape distincte, non bloquante, meme `sarif_file`
   et une `category` par langage ;
3. l'attente passe par l'organe `scripts/ci/wait_quota_reset.py`, avec une
   borne explicite -- jamais un `sleep` en dur ;
4. la reprise ne part que si l'attente l'a dit (`retente == '1'`) ;
5. le verdict rougit par lui-meme quand le SARIF n'a pas ete televerse : le
   televersement porte `continue-on-error`, donc sans `exit 1` la jambe
   resterait verte.

Run: python -m pytest scripts/tests/test_codeql_workflow_sarif_split.py
"""
from __future__ import annotations

from pathlib import Path

import pytest

yaml = pytest.importorskip("yaml")

RACINE = Path(__file__).resolve().parents[2]
WORKFLOW = RACINE / ".github" / "workflows" / "codeql.yml"


def _etapes() -> list[dict]:
    donnees = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    assert isinstance(donnees, dict), "le workflow doit parser en mapping"
    return donnees["jobs"]["analyze"]["steps"]


def _etape(identifiant: str) -> dict:
    for etape in _etapes():
        if etape.get("id") == identifiant:
            return etape
    pytest.fail(f"etape `id: {identifiant}` absente de jobs.analyze.steps")


def test_l_analyse_ecrit_le_sarif_sans_televerser():
    analyze = _etape("analyze")
    assert analyze["uses"] == "github/codeql-action/analyze@v4"
    assert analyze["with"]["upload"] == "failure-only", (
        "`upload: always` remet le televersement DANS l'analyse : un 403 de "
        "quota detruirait un resultat deja calcule (#30383)"
    )
    assert analyze["with"]["output"].strip()


def test_le_televersement_est_une_etape_separee_non_bloquante():
    analyze = _etape("analyze")
    upload = _etape("upload")
    assert upload["uses"] == "github/codeql-action/upload-sarif@v4"
    assert upload.get("continue-on-error") is True, (
        "un echec de televersement doit laisser jouer l'attente et la reprise"
    )
    assert upload["with"]["sarif_file"] == analyze["with"]["output"]
    assert upload["with"]["category"].strip(), (
        "sans categorie, deux langages televerses sur la meme tete se recouvrent"
    )
    assert upload.get("if", "").find("steps.analyze.outcome") >= 0


def test_l_attente_passe_par_l_organe_et_porte_une_borne():
    attente = _etape("attente")
    commande = attente["run"]
    assert "scripts/ci/wait_quota_reset.py" in commande
    assert "--cap-seconds" in commande, "une attente sans borne tient un runner"
    assert "sleep" not in commande.replace("sleep_", ""), (
        "la duree se decide dans l'organe teste, jamais en dur ici"
    )
    assert attente.get("if", "").find("steps.upload.outcome == 'failure'") >= 0


def test_la_reprise_ne_part_que_si_l_attente_le_dit():
    reprise = _etape("upload_reprise")
    assert reprise["uses"] == "github/codeql-action/upload-sarif@v4"
    condition = reprise["if"]
    assert "steps.upload.outcome == 'failure'" in condition
    assert "steps.attente.outputs.retente == '1'" in condition
    assert "continue-on-error" not in reprise, (
        "la reprise est le dernier mot du televersement : son echec doit rougir"
    )


def test_le_verdict_rougit_par_lui_meme_quand_le_sarif_manque():
    verdict = next(
        (e for e in _etapes() if e.get("name") == "Publish verdict"), None
    )
    assert verdict is not None
    script = verdict["run"]
    assert "UPLOAD_OUTCOME" in verdict["env"]
    assert "UPLOAD_RETRY_OUTCOME" in verdict["env"]
    assert "exit 1" in script, (
        "le televersement porte `continue-on-error` : sans `exit 1` un SARIF "
        "jamais televerse laisserait la jambe verte"
    )
    assert script.count("exit 1") >= 2, (
        "deux rouges : analyse echouee, et analyse reussie sans televersement"
    )


def test_le_verdict_nomme_l_heure_de_reprise_quand_il_n_a_pas_attendu():
    """Mesure du 04/12 sur #30395 : reset annonce dans 1037 s, borne 900 s,
    donc `retente=0` -- correct, mais le rouge ne disait pas quand rejouer.
    Six jambes `PR gate` ont ete rejouees a l'aveugle le meme jour."""
    attente = _etape("attente")
    assert "reset_at" in attente["run"], (
        "l'organe imprime `reset_at=` ; l'attente doit le transmettre"
    )
    verdict = next(
        (e for e in _etapes() if e.get("name") == "Publish verdict"), None
    )
    assert verdict is not None
    assert "RESET" in verdict["env"]
    assert "reset annonce" in verdict["run"], (
        "le rouge doit nommer l'heure de reprise, pas seulement `retente=0`"
    )
