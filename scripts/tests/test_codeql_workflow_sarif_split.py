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
3. la lecture du reset passe par l'organe `scripts/ci/wait_quota_reset.py`, en
   `--dry-run` : aucune attente en dur, la jambe ne tient pas un runner ;
4. `upload-sarif` n'est invoque qu'UNE fois par job : l'action refuse la
   seconde invocation du meme job et du meme couple (tool, category), meme
   quand la premiere a echoue -- mesure du 04/12, job 145429627656,
   `JOB_STATUS_CONFIGURATION_ERROR` ;
5. le verdict rougit par lui-meme quand le SARIF n'a pas ete televerse, et
   nomme la commande de rejeu de la jambe (`gh run rerun ... --job ...`).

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


def test_la_lecture_du_reset_ne_tient_pas_de_runner():
    attente = _etape("attente")
    commande = attente["run"]
    assert "scripts/ci/wait_quota_reset.py" in commande
    assert "--dry-run" in commande, (
        "la reprise ne peut pas jouer dans ce job : attendre le reset ne "
        "ferait que retarder le rouge, jamais televerser (mesure du 04/12)"
    )
    assert "--cap-seconds" not in commande, (
        "une borne d'attente n'a plus d'objet : rien ne televerse apres elle"
    )
    assert "sleep" not in commande.replace("sleep_", ""), (
        "la duree se decide dans l'organe teste, jamais en dur ici"
    )
    assert attente.get("if", "").find("steps.upload.outcome == 'failure'") >= 0


def test_une_seule_invocation_de_upload_sarif_par_job():
    """Mesure du 04/12 (PR #30503, job 145429627656) : la reprise ajoutee par
    #30395 re-invoquait `upload-sarif` dans le meme job. L'action refuse la
    seconde invocation -- « only one run of the codeql/analyze or
    codeql/upload-sarif actions is allowed per job per tool/category » -- et le
    job rougit en `JOB_STATUS_CONFIGURATION_ERROR`. La premiere invocation
    consomme le creneau `(tool, category)` MEME quand elle echoue : toute
    seconde invocation est morte par construction."""
    invocations = [
        e for e in _etapes() if e.get("uses") == "github/codeql-action/upload-sarif@v4"
    ]
    assert len(invocations) == 1, (
        "une seule invocation de `upload-sarif` par job : la seconde est "
        "refusee par l'action, meme apres un echec de la premiere (#30383)"
    )
    assert invocations[0].get("id") == "upload"
    assert not any(e.get("id") == "upload_reprise" for e in _etapes()), (
        "la reprise en seconde etape a ete retiree : elle ne pouvait que rougir"
    )


def test_le_verdict_rougit_par_lui_meme_quand_le_sarif_manque():
    verdict = next(
        (e for e in _etapes() if e.get("name") == "Publish verdict"), None
    )
    assert verdict is not None
    script = verdict["run"]
    assert "UPLOAD_OUTCOME" in verdict["env"]
    assert "exit 1" in script, (
        "le televersement porte `continue-on-error` : sans `exit 1` un SARIF "
        "jamais televerse laisserait la jambe verte"
    )
    assert script.count("exit 1") >= 2, (
        "deux rouges : analyse echouee, et analyse reussie sans televersement"
    )
    assert "gh run rerun" in script, (
        "le rouge doit nommer la commande de rejeu de la jambe : c'est la "
        "seule reprise qui fonctionne (une seconde invocation du meme job est "
        "refusee par l'action, #30383)"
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
