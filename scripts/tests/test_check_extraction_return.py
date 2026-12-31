"""Tests de la garde de contrat de retour des extractions (#13902, item 4).

Le produit n'est pas son verificateur : ces tests portent sur la
**fonction pure** `classify()` (aucun reseau), et le temoin « echoue
avant / passe apres » vient de l'absence de la fonction sur
`origin/main` (l'organe n'existait pas).
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

MODULE_PATH = (
    Path(__file__).resolve().parents[1] / "ci" / "check_extraction_return.py"
)


def _load_module():
    spec = importlib.util.spec_from_file_location(
        "check_extraction_return", MODULE_PATH)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


organ = _load_module()

SUB_PATH = "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentum/Cards/x.md"
OTHER_PATH = "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Foo.ipynb"


def test_sans_declaration_hors_perimetre():
    verdict, lines = organ.classify("Une PR ordinaire, sans declaration.\n",
                                    [SUB_PATH])
    assert verdict == "HORS-PERIMETRE"
    assert lines


def test_extraction_interne_hors_perimetre():
    verdict, _ = organ.classify(
        "Extraction d'une utilitaire depuis le carnet 03.\n", [OTHER_PATH])
    assert verdict == "HORS-PERIMETRE"


def test_extraction_sans_sous_module_nom_e_hors_perimetre():
    verdict, _ = organ.classify(
        "Extraction d'une primitive vers CoursIA.\n", [OTHER_PATH])
    assert verdict == "HORS-PERIMETRE"


def test_extraction_sans_retour_est_un_constat():
    verdict, lines = organ.classify(
        "Extraction d'une carte Argumentum vers CoursIA.\n", [SUB_PATH])
    assert verdict == "MANQUANT"
    assert any("rend a l'amont" in line for line in lines)


def test_extraction_avec_section_retour_conforme():
    verdict, _ = organ.classify(
        "Extraction d'une carte Argumentum vers CoursIA.\n\n"
        "## Ce que cette extraction rend a l'amont\n\n"
        "Une fiche de retour est ouverte dans Argumentum.\n",
        [SUB_PATH],
    )
    assert verdict == "CONFORME"


def test_extraction_avec_declaration_ne_rend_rien_conforme():
    verdict, _ = organ.classify(
        "Extraction d'une carte Argumentum vers CoursIA. Ne rend rien : "
        "la primitive est deja complete cote amont.\n",
        [SUB_PATH],
    )
    assert verdict == "CONFORME"


def test_sous_module_declare_dans_le_body_sans_fichier():
    verdict, _ = organ.classify(
        "Extraction depuis semantic-fleet : la primitive est copiee, "
        "pas de section de retour.\n",
        [OTHER_PATH],
    )
    assert verdict == "MANQUANT"


def test_body_vide_hors_perimetre():
    verdict, _ = organ.classify(None, None)
    assert verdict == "HORS-PERIMETRE"


def test_ne_rend_pas_a_l_amont_est_un_constat():
    """« ne rend pas a l'amont » n'est pas une section de retour."""
    verdict, _ = organ.classify(
        "Extraction d'une carte Argumentum vers CoursIA ; cette extraction "
        "ne rend pas a l'amont.\n",
        [SUB_PATH],
    )
    assert verdict == "MANQUANT"


def test_retour_accentue_et_apostrophe_typographique_conforme():
    """« Retour à l’amont » (accent + apostrophe typographique U+2019)
    est une section de retour."""
    verdict, _ = organ.classify(
        "Extraction d’une carte Argumentum vers CoursIA.\n\n"
        "## Retour à l’amont\n\n"
        "Une fiche de retour est ouverte dans Argumentum.\n",
        [SUB_PATH],
    )
    assert verdict == "CONFORME"


def test_ne_rend_pas_a_l_amont_accentue_est_un_constat():
    """« ne rend pas à l’amont » reste une negation, pas un retour."""
    verdict, _ = organ.classify(
        "Extraction d’une carte Argumentum vers CoursIA ; cette extraction "
        "ne rend pas à l’amont.\n",
        [SUB_PATH],
    )
    assert verdict == "MANQUANT"


def test_ne_rend_rien_de_plus_est_un_constat():
    """« ne rend rien de plus » ne doit pas matcher « ne rend rien »."""
    verdict, _ = organ.classify(
        "Extraction d'une carte Argumentum vers CoursIA. Le retour amont "
        "existant ne rend rien de plus.\n",
        [SUB_PATH],
    )
    assert verdict == "MANQUANT"


def test_ne_rend_a_l_amont_que_du_bruit_est_un_constat():
    """Contre-exemple secretaire (30/12) : « ne rend a l'amont que du
    bruit » nie le retour utile — le match positif sous negation ne
    rend pas CONFORME."""
    verdict, _ = organ.classify(
        "Cette extraction Argumentum ne rend à l’amont que du bruit.\n",
        [SUB_PATH],
    )
    assert verdict == "MANQUANT"


def test_negation_ailleurs_ne_veto_pas_une_vraie_section():
    """Une negation dans une phrase ne veto pas une section de retour
    declaree dans une autre phrase."""
    verdict, _ = organ.classify(
        "Extraction d'une carte Argumentum vers CoursIA. La premiere "
        "tentative ne rend a l'amont que du bruit.\n\n"
        "## Retour à l'amont\n\n"
        "Une fiche de retour est ouverte dans Argumentum.\n",
        [SUB_PATH],
    )
    assert verdict == "CONFORME"


def test_sous_module_en_sous_chaine_n_est_pas_touche():
    """`ArgumentumX` dans le body ne touche pas le sous-module `Argumentum`."""
    verdict, _ = organ.classify(
        "Extraction d'une primitive depuis ArgumentumX vers CoursIA.\n",
        [OTHER_PATH],
    )
    assert verdict == "HORS-PERIMETRE"


def test_les_verdicts_non_constat_ne_sont_pas_des_constats():
    for verdict in ("HORS-PERIMETRE", "CONFORME"):
        assert verdict not in organ.FINDING_VERDICTS
    assert "MANQUANT" in organ.FINDING_VERDICTS


def test_le_cli_sort_2_quand_la_mesure_est_impossible(monkeypatch, capsys):
    def _boom(*_args, **_kwargs):
        raise RuntimeError("gh indisponible")

    monkeypatch.setattr(organ, "fetch_pr", _boom)
    sys.argv = ["check_extraction_return.py", "--pr", "1"]
    assert organ.main() == 2
    assert "UNKNOWN" in capsys.readouterr().out


def test_le_cli_reste_advisory_sans_strict(monkeypatch):
    monkeypatch.setattr(
        organ, "fetch_pr",
        lambda _pr, _repo: {
            "body": "Extraction depuis Argumentum, sans retour.\n",
            "files": [SUB_PATH],
        },
    )
    sys.argv = ["check_extraction_return.py", "--pr", "1"]
    assert organ.main() == 0


def test_le_cli_strict_rend_1_sur_un_constat(monkeypatch):
    monkeypatch.setattr(
        organ, "fetch_pr",
        lambda _pr, _repo: {
            "body": "Extraction depuis Argumentum, sans retour.\n",
            "files": [SUB_PATH],
        },
    )
    sys.argv = ["check_extraction_return.py", "--pr", "1", "--strict"]
    assert organ.main() == 1


def test_le_cli_json_rend_le_verdict(monkeypatch, capsys):
    import json

    monkeypatch.setattr(
        organ, "fetch_pr",
        lambda _pr, _repo: {
            "body": "Extraction depuis Argumentum, sans retour.\n",
            "files": [SUB_PATH],
        },
    )
    sys.argv = ["check_extraction_return.py", "--pr", "1", "--json"]
    assert organ.main() == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["verdict"] == "MANQUANT"
    assert payload["status"] == "FINDING"
    assert payload["pr"] == 1


def test_le_cli_json_rend_unknown_quand_la_mesure_est_impossible(
        monkeypatch, capsys):
    import json

    def _boom(*_args, **_kwargs):
        raise RuntimeError("gh indisponible")

    monkeypatch.setattr(organ, "fetch_pr", _boom)
    sys.argv = ["check_extraction_return.py", "--pr", "1", "--json"]
    assert organ.main() == 2
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "UNKNOWN"


def test_le_cli_json_rend_unknown_sur_timeout_gh(monkeypatch, capsys):
    import json
    import subprocess

    def _timeout(*_args, **_kwargs):
        raise subprocess.TimeoutExpired(
            cmd=["gh", "pr", "view"], timeout=60)

    monkeypatch.setattr(organ, "fetch_pr", _timeout)
    sys.argv = ["check_extraction_return.py", "--pr", "1", "--json"]
    assert organ.main() == 2
    payload = json.loads(capsys.readouterr().out)
    assert payload["status"] == "UNKNOWN"
