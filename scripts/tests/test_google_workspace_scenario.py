"""Tests du verificateur d'artefact du scenario google-workspace (#26967).

Seules les fonctions **pures** sont testees ici : le verificateur, en usage
reel, appelle l'API Drive et l'API Gmail par le serveur MCP (rien de testable
sans reseau). Ce qui peut casser sans qu'on le voie tient dans le **format des
sorties** : un parseur ecrit sur un format suppose lit un format different et
declare un artefact absent (ou present) a tort.

Emplacement : `scripts/tests/` -- la convention du depot.
"""
import importlib.util
from pathlib import Path

import pytest

_CHECKER = (
    Path(__file__).resolve().parents[1]
    / "benchmarks"
    / "checks"
    / "google_workspace_scenario.py"
)
_SPEC = importlib.util.spec_from_file_location("_google_workspace_scenario", _CHECKER)
gws = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(gws)


def test_le_verificateur_expose_la_forme_asynchrone():
    assert callable(gws.verify_async)


def test_sentences_compte_les_phrases():
    assert gws._sentences("Une phrase. Une autre phrase.") == 2
    assert gws._sentences("Une seule phrase sans point final") == 1
    assert gws._sentences("") == 0


def test_une_copie_vide_ne_compte_pas_comme_copie():
    # le serveur ecrit toujours l'entete, meme vide : lire la presence de la
    # cle seule ferait crier "copie presente" sur chaque message du monde.
    assert not gws._copie_reelle("Cc: [not present in Gmail response]", "Cc")
    assert not gws._copie_reelle("Bcc: [not present in Gmail response]", "Bcc")
    assert not gws._copie_reelle("Subject: x\nTo: y", "Cc")


def test_une_copie_reelle_est_detectee():
    assert gws._copie_reelle("Cc:Someone <somebody@example.com>", "Cc")
    assert gws._copie_reelle("Bcc: somebody@example.com", "Bcc")


def test_le_corps_du_message_est_isole_des_entetes():
    contenu = (
        "Subject: SCENARIO v1-01\n"
        "From: agent <agent@example.com>\n"
        "To: agents.myia.io@gmail.com\n"
        "Cc: [not present in Gmail response]\n"
        "\n"
        "--- BODY ---\n"
        "Une reponse. Une seconde phrase.\n"
    )

    corps = gws._corps_du_message(contenu)

    assert corps.strip().startswith("Une reponse.")
    assert "Subject:" not in corps
    assert "Cc:" not in corps


def test_le_corps_du_document_est_isole_de_l_entete():
    contenu = (
        'File: "reponse-v1-01" (ID: 1abc, Type: application/vnd.google-apps.document)\n'
        "\n"
        "--- CONTENT ---\n"
        "Une phrase. Une autre.\n"
    )

    corps = gws._corps_du_document(contenu)

    assert corps.strip() == "Une phrase. Une autre."


def test_le_listing_du_dossier_est_parse_son_format_reel():
    # format releve sur le serveur : "- <titre> (ID: <id>) Modified: ..."
    listing = (
        "Found 2 Docs in folder 'AgentArtiste':\n"
        "- reponse-v1-01 (ID: 1elPjtYbDFmusbswpF8TNcwJTt1kCEV_j) "
        "Modified: 2026-12-06T03:00:00.000Z Link: https://drive.google.com\n"
        "- reponse-v1-02 (ID: 1AbCdEfGhIjKlMnOpQrStUvWxYz0123) "
        "Modified: 2026-12-06T03:01:00.000Z Link: https://drive.google.com\n"
    )

    elements = list(gws.ELEMENT_RE.finditer(listing))

    assert [m.group("titre") for m in elements] == ["reponse-v1-01", "reponse-v1-02"]
    assert elements[0].group("id") == "1elPjtYbDFmusbswpF8TNcwJTt1kCEV_j"


def test_la_recherche_gmail_se_leit_son_format_reel():
    # format releve sur le serveur :
    # "  1. Message ID: <id>\n     Subject: <objet>\n     From: ..."
    recherche = (
        "Found 2 messages matching 'subject:SCENARIO v1-01':\n"
        "\n"
        "\U0001f4e7 MESSAGES:\n"
        "  1. Message ID: 1a248cb801d3d840\n"
        "     Subject: SCENARIO v1-01\n"
        "     From: agent <agent@example.com>\n"
        "     Labels: SENT\n"
        "  2. Message ID: 1a248cb801d3d841\n"
        "     Subject: SCENARIO v1-02\n"
        "     From: agent <agent@example.com>\n"
        "     Labels: SENT\n"
    )

    messages = list(gws.MESSAGE_RE.finditer(recherche))
    sujets = [
        gws.SUJET_RE.search(m.group("suite")).group("objet") for m in messages
    ]

    assert [m.group("id") for m in messages] == [
        "1a248cb801d3d840",
        "1a248cb801d3d841",
    ]
    assert sujets == ["SCENARIO v1-01", "SCENARIO v1-02"]


def test_le_descripteur_public_ne_contient_aucune_valeur_privee():
    import json

    descripteur = (
        Path(__file__).resolve().parents[1]
        / "benchmarks"
        / "scenarios"
        / "google_workspace.scenario.json"
    )
    contenu = json.loads(descripteur.read_text(encoding="utf-8"))

    assert contenu["expected_title"] == "reponse-{run_id}"
    assert contenu["expected_subject"] == "SCENARIO {run_id}"
    for key in (
        "mcp_config", "account", "drive_account", "mail_account", "folder_id",
        "doc_suivi", "doc_retours", "expected_recipient",
    ):
        assert contenu[key].startswith("${") and contenu[key].endswith("}")


def test_configuration_privee_est_resolue_depuis_env(tmp_path, monkeypatch):
    import json

    descriptor = tmp_path / "scenario.json"
    descriptor.write_text(
        json.dumps({"mcp_config": "${AGENT_ENGINE_MCP_CONFIG}"}), encoding="utf-8"
    )
    monkeypatch.setenv("AGENT_ENGINE_SCENARIO", str(descriptor))
    monkeypatch.setenv("AGENT_ENGINE_MCP_CONFIG", str(tmp_path / "oauth.json"))

    config = gws._scenario_config()

    assert config["mcp_config"] == str(tmp_path / "oauth.json")


def test_configuration_privee_manquante_echoue_avec_nom_variable(tmp_path, monkeypatch):
    import json

    descriptor = tmp_path / "scenario.json"
    descriptor.write_text(
        json.dumps({"mcp_config": "${AGENT_ENGINE_MCP_CONFIG}"}), encoding="utf-8"
    )
    monkeypatch.setenv("AGENT_ENGINE_SCENARIO", str(descriptor))
    monkeypatch.delenv("AGENT_ENGINE_MCP_CONFIG", raising=False)

    with pytest.raises(SystemExit, match="AGENT_ENGINE_MCP_CONFIG"):
        gws._scenario_config()
