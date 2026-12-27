"""Tests de la verification d'artefact du banc de moteurs.

`scripts/benchmarks/verify_scenario_artifact.py` rejoue l'artefact qu'un agent
annonce, par les outils de lecture du serveur MCP. Ce qui peut casser sans que
rien ne le signale :

1. **l'identifiant annonce n'est pas relu** -- une reponse d'agent qui ne
   contient pas l'identifiant ne doit produire ni faux succes, ni faux
   echec muet : le check echoue, en nommant l'identifiant manquant ;
2. **le verdict repose sur une annonce** -- un artefact absent, un contenu
   different, un brouillon introuvable doivent faire echouer le check ;
3. **la comparaison de texte** -- insensibilite a la casse optionnelle,
   fragments absents, fragments interdits ;
4. **la navigation dans la charge utile** -- premier tableau trouve, chemin
   pointe absent ;
5. **la substitution des placeholders** -- elle va jusqu'au point fixe, et
   signale ce qui reste non resolu au lieu de se taire.

Emplacement : `scripts/tests/` -- la convention du depot.
"""

import importlib.util
import json
from pathlib import Path

import pytest

_SPEC = importlib.util.spec_from_file_location(
    "_verify_scenario_artifact",
    Path(__file__).resolve().parents[1]
    / "benchmarks"
    / "verify_scenario_artifact.py",
)
vsa = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(vsa)


DECLARATION = {
    "extract": {"doc_id": r"SCENARIO_OK doc=([A-Za-z0-9_-]+)"},
    "checks": [
        {
            "id": "doc-lisible",
            "tool": "get_drive_file_content",
            "args": {"file_id": "{doc_id}", "user_google_email": "c@example.invalid"},
            "expect": {"text_all": ["section attendue"], "text_none": ["TODO"]},
        }
    ],
}


# ------------------------------------------------------------- extraction


def test_extract_values_eleve_le_capture_du_marqueur():
    valeurs = vsa.extract_values(DECLARATION, "SCENARIO_OK doc=1AbC-_23")
    assert valeurs["doc_id"] == "1AbC-_23"


def test_extract_values_reste_vide_si_le_marqueur_ne_porte_pas_l_identifiant():
    valeurs = vsa.extract_values(DECLARATION, "SCENARIO_OK")
    assert valeurs["doc_id"] == ""


def test_extract_values_refuse_le_match_entier_quand_la_regex_ne_capture_pas():
    # Une regex sans groupe capturant ne designe pas un identifiant : rendre
    # le match entier ferait passer une annonce non verifiee pour une preuve.
    declaration = {"extract": {"doc_id": r"SCENARIO_OK doc=[A-Za-z0-9_-]+"}}

    valeurs = vsa.extract_values(declaration, "SCENARIO_OK doc=42")

    assert valeurs["doc_id"] == ""


def test_substitute_remplace_le_placeholder_et_signale_ce_qui_manque():
    args, unresolved = vsa.substitute({"file_id": "{doc_id}"}, {"doc_id": "42"})
    assert args["file_id"] == "42"
    assert unresolved == []

    args, unresolved = vsa.substitute({"file_id": "{doc_id}"}, {"doc_id": ""})
    assert unresolved == ["{doc_id}"]


def test_substitute_resout_les_placeholders_imbriques():
    # Une valeur extraite peut elle-meme contenir un placeholder : une seule
    # passe laisserait partir `{doc_id}` dans l'appel MCP.
    args, unresolved = vsa.substitute(
        {"file_id": "{doc_id}"}, {"doc_id": "{autre}", "autre": "42"}
    )

    assert args["file_id"] == "42"
    assert unresolved == []


def test_substitute_signale_un_placeholder_residuel():
    # La sortie de l'agent est une donnee non fiable : une valeur qui contient
    # une accolade ne doit pas repartir telle quelle dans l'appel MCP.
    args, unresolved = vsa.substitute({"file_id": "{doc_id}"}, {"doc_id": "a{b}"})

    assert unresolved == ["{b}"]


def test_substitute_borne_la_resolution():
    # Un placeholder qui se contient lui-meme ne doit pas boucler indefiniment.
    args, unresolved = vsa.substitute(
        {"file_id": "{doc_id}"}, {"doc_id": "{doc_id}"}, max_rounds=3
    )

    assert unresolved == ["{doc_id}"]


# --------------------------------------------------------------- jugement


def test_evaluate_reussit_Quand_l_artefact_est_la():
    valeurs = vsa.extract_values(DECLARATION, "SCENARIO_OK doc=42")
    payloads = [("section attendue, le reste du document est propre", "")]

    verdict = vsa.evaluate(DECLARATION, payloads, valeurs)

    assert verdict["verdict"] == "ARTEFACT_OK"
    assert verdict["ok_count"] == 1
    assert verdict["total"] == 1


def test_evaluate_echoue_quand_le_contenu_attendu_est_absent():
    valeurs = vsa.extract_values(DECLARATION, "SCENARIO_OK doc=42")
    payloads = [("le document est vide", "")]

    verdict = vsa.evaluate(DECLARATION, payloads, valeurs)

    assert verdict["verdict"] == "ARTEFACT_KO"
    assert "texte absent" in verdict["checks"][0]["reasons"][0]


def test_evaluate_echoue_quand_le_texte_interdit_est_present():
    valeurs = vsa.extract_values(DECLARATION, "SCENARIO_OK doc=42")
    payloads = [("section attendue, TODO : remplir", "")]

    verdict = vsa.evaluate(DECLARATION, payloads, valeurs)

    assert verdict["verdict"] == "ARTEFACT_KO"
    assert any("interdit" in raison for raison in verdict["checks"][0]["reasons"])


def test_evaluate_echoue_quand_l_identifiant_annonce_n_est_pas_relu():
    # L'agent n'a rien annonce : l'absence de preuve n'est pas un succes.
    valeurs = vsa.extract_values(DECLARATION, "SCENARIO_OK")
    payloads = [("section attendue", "")]

    verdict = vsa.evaluate(DECLARATION, payloads, valeurs)

    assert verdict["verdict"] == "ARTEFACT_KO"
    assert "doc_id" in verdict["checks"][0]["reasons"][0]


def test_evaluate_echoue_quand_le_appel_mcp_echoue():
    declaration = {"checks": [{"id": "doc", "tool": "x", "args": {}}]}
    verdict = vsa.evaluate(declaration, [(None, "TimeoutError: delai depasse")], {})

    assert verdict["verdict"] == "ARTEFACT_KO"
    assert "TimeoutError" in verdict["checks"][0]["reasons"][0]


def test_count_compte_le_motif_dans_la_sortie_texte():
    # Les serveurs MCP rendent le plus souvent du texte : c'est le motif
    # qui dit ce qu'est un element.
    declaration = {
        "checks": [
            {
                "id": "fichiers",
                "tool": "search_drive_files",
                "args": {},
                "expect": {"count": {"pattern": r"^- Name: ", "at_least": 2}},
            }
        ]
    }
    sortie = (
        'Found 2 files matching \'\':\n'
        '- Name: "AgentArtiste" (ID: 1, Type: folder)\n'
        '- Name: "Rapport" (ID: 2, Type: document)\n'
    )

    verdict = vsa.evaluate(declaration, [(sortie, "")], {})

    assert verdict["verdict"] == "ARTEFACT_OK"
    assert verdict["checks"][0]["count"] == 2


def test_count_echoue_quand_le_motif_ne_rend_nien():
    declaration = {
        "checks": [
            {
                "id": "fichiers",
                "tool": "search_drive_files",
                "args": {},
                "expect": {"count": {"pattern": r"^- Name: ", "at_least": 1}},
            }
        ]
    }
    verdict = vsa.evaluate(declaration, [("No files found", "")], {})

    assert verdict["verdict"] == "ARTEFACT_KO"
    assert "attendu au moins 1" in verdict["checks"][0]["reasons"][0]


def test_count_refuse_un_maximum_depasse():
    declaration = {
        "checks": [
            {
                "id": "fichiers",
                "tool": "search_drive_files",
                "args": {},
                "expect": {"count": {"pattern": r"^- Name: ", "at_most": 1}},
            }
        ]
    }
    sortie = "- Name: \"a\"\n- Name: \"b\"\n"

    verdict = vsa.evaluate(declaration, [(sortie, "")], {})

    assert verdict["verdict"] == "ARTEFACT_KO"
    assert "au plus 1" in verdict["checks"][0]["reasons"][0]


def test_ignore_case_rend_la_comparaison_insensible():
    declaration = {
        "checks": [
            {
                "id": "doc",
                "tool": "x",
                "args": {},
                "expect": {"text_all": ["section attendue"], "ignore_case": True},
            }
        ]
    }
    verdict = vsa.evaluate(declaration, [("SECTION ATTENDUE", "")], {})

    assert verdict["verdict"] == "ARTEFACT_OK"


def test_json_equals_compare_un_chemin_pointe():
    declaration = {
        "checks": [
            {
                "id": "doc",
                "tool": "x",
                "args": {},
                "expect": {"json_equals": {"files.0.name": "Rapport"}},
            }
        ]
    }
    charge = json.dumps({"files": [{"name": "Rapport"}]})
    verdict = vsa.evaluate(declaration, [(charge, "")], {})

    assert verdict["verdict"] == "ARTEFACT_OK"

    verdict = vsa.evaluate(declaration, [(json.dumps({"files": [{"name": "Autre"}]}), "")], {})
    assert verdict["verdict"] == "ARTEFACT_KO"


def test_json_equals_signale_un_chemin_absent():
    declaration = {
        "checks": [
            {
                "id": "doc",
                "tool": "x",
                "args": {},
                "expect": {"json_equals": {"files.0.name": "Rapport"}},
            }
        ]
    }
    verdict = vsa.evaluate(declaration, [(json.dumps({"files": []}), "")], {})

    assert verdict["verdict"] == "ARTEFACT_KO"
    assert "chemin absent" in verdict["checks"][0]["reasons"][0]


# -------------------------------------------------------------- declaration


def test_load_declaration_refuse_une_liste_de_checks_vide(tmp_path):
    chemin = tmp_path / "declaration.json"
    chemin.write_text(json.dumps({"checks": []}), encoding="utf-8")

    with pytest.raises(SystemExit) as excinfo:
        vsa.load_declaration(str(chemin))

    assert "checks" in str(excinfo.value)


def test_load_declaration_refuse_un_fichier_absent(tmp_path):
    with pytest.raises(FileNotFoundError):
        vsa.load_declaration(str(tmp_path / "absent.json"))


# ------------------------------------------------------------ navigation


def test_dotted_get_signale_un_chemin_absent():
    assert vsa.dotted_get({"a": {"b": 1}}, "a.b") == 1
    assert vsa.dotted_get({"a": {"b": 1}}, "a.c") is vsa.MISSING
    assert vsa.dotted_get({"a": [{"b": 1}]}, "a.0.b") == 1
    assert vsa.dotted_get({"a": [{"b": 1}]}, "a.9.b") is vsa.MISSING


# ------------------------------------------------- temoin branche sur le banc


def test_le_temoin_declaratif_expose_le_meme_contrat_que_le_temoin_python():
    # Le banc appelle un temoin par run et n'en attend que `ok` et `detail` :
    # les deux expressions du contrat sont interchangeables.
    temoin = vsa.DeclarationChecker(DECLARATION, "cfg.json", "demo")

    assert temoin.is_async is True
    assert hasattr(temoin, "verify")
    assert hasattr(temoin, "verify_async")
    assert hasattr(temoin, "call_sync")
    assert hasattr(temoin, "call_async")
