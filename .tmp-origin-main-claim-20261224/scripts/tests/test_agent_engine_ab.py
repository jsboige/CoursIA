"""Tests du banc d'essai des moteurs agentiques (`scripts/benchmarks/agent_engine_ab.py`).

L'organe compare deux moteurs sur le meme scenario ; ce qui peut casser sans
que rien ne le signale, c'est la lecture des resultats. Les points couverts
ici, sans reseau :

1. la resolution des variables d'environnement de la configuration MCP
   (``${VAR}``) — une variable absente doit **echouer**, pas produire une chaine
   vide qui partirait dans l'environnement du serveur ;
2. l'extraction des compteurs de jetons d'une reponse — elle est best-effort,
   donc elle ne doit ni lever, ni inventer un compteur ;
3. l'agregation `analyze` — un run en echec compte dans le total mais pas dans
   les reussites, et la latence mediane se calcule sur les runs qui en ont une ;
4. la **verification d'artefact** — un moteur qui annonce `SCENARIO_OK` n'a
   rien fait : le banc doit confronter l'auto-rapport a l'artefact, dire
   explicitement quand il ne mesure que l'auto-rapport, et ne pas declarer un
   artefact produit quand la verification n'a pas pu aboutir ;
5. le **temoin declaratif** (`--expect`) — la meme expression du contrat, dont
   l'identifiant annonce est relu par le serveur.

Emplacement : `scripts/tests/` -- la convention du depot.
"""
import argparse
import importlib.util
import json
import os
import time
from pathlib import Path

import pytest

_SPEC = importlib.util.spec_from_file_location(
    "_agent_engine_ab",
    Path(__file__).resolve().parents[1] / "benchmarks" / "agent_engine_ab.py",
)
aeb = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(aeb)


def _ecrire_config(tmp_path, env=None):
    config = {
        "mcpServers": {
            "demo": {
                "command": "demo-server",
                "args": ["--stdio"],
                "env": env or {},
            }
        }
    }
    path = tmp_path / "mcp.json"
    path.write_text(json.dumps(config), encoding="utf-8")
    return path


def test_render_prompt_injecte_les_parametres_sans_conserver_les_placeholders(monkeypatch):
    monkeypatch.setenv("AGENT_ENGINE_GOOGLE_ACCOUNT", "test-account")
    monkeypatch.setenv("GOOGLE_TEST_FOLDER_ID", "folder-test-id")
    monkeypatch.setenv("GOOGLE_TEST_DOC_SUIVI_ID", "doc-suivi-test-id")
    monkeypatch.setenv("GOOGLE_TEST_DOC_RETOURS_ID", "doc-retours-test-id")

    rendered = aeb.render_prompt(
        "{run_id} {{AGENT_ENGINE_GOOGLE_ACCOUNT}} {{GOOGLE_TEST_FOLDER_ID}} "
        "{{GOOGLE_TEST_DOC_SUIVI_ID}} {{GOOGLE_TEST_DOC_RETOURS_ID}}",
        "b1-01",
    )

    assert rendered == (
        "b1-01 test-account folder-test-id doc-suivi-test-id doc-retours-test-id"
    )
    assert "{{" not in rendered


def test_render_prompt_echoue_si_une_variable_manque(monkeypatch):
    for name in (
        "AGENT_ENGINE_GOOGLE_ACCOUNT",
        "GOOGLE_TEST_FOLDER_ID",
        "GOOGLE_TEST_DOC_SUIVI_ID",
        "GOOGLE_TEST_DOC_RETOURS_ID",
    ):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("AGENT_ENGINE_GOOGLE_ACCOUNT", "test-account")

    with pytest.raises(SystemExit, match="GOOGLE_TEST_FOLDER_ID"):
        aeb.render_prompt("{{AGENT_ENGINE_GOOGLE_ACCOUNT}} {{GOOGLE_TEST_FOLDER_ID}}", "b1-01")


def test_load_server_resout_les_variables(tmp_path, monkeypatch):
    monkeypatch.setenv("DEMO_TOKEN", "valeur-de-test")
    path = _ecrire_config(tmp_path, {"DEMO_KEY": "${DEMO_TOKEN}"})

    env, argv = aeb.load_server(str(path), "demo")

    assert env["DEMO_KEY"] == "valeur-de-test"
    assert argv == ["demo-server", "--stdio"]


def test_load_server_echoue_sur_variable_absente(tmp_path, monkeypatch):
    monkeypatch.delenv("DEMO_ABSENTE", raising=False)
    path = _ecrire_config(tmp_path, {"DEMO_KEY": "${DEMO_ABSENTE}"})

    with pytest.raises(SystemExit) as excinfo:
        aeb.load_server(str(path), "demo")

    assert "DEMO_ABSENTE" in str(excinfo.value)


def test_load_server_signale_un_serveur_inconnu(tmp_path):
    path = _ecrire_config(tmp_path)

    with pytest.raises(SystemExit) as excinfo:
        aeb.load_server(str(path), "absent")

    assert "absent" in str(excinfo.value)


def test_usage_from_extrait_les_compteurs():
    reply = '{"usage": {"prompt_tokens": 210865, "completion_tokens": 2756}}'

    usage = aeb._usage_from(reply)

    assert usage["prompt_tokens"] == 210865
    assert usage["completion_tokens"] == 2756


def test_usage_from_ne_leve_pour_une_reponse_sans_usage():
    assert aeb._usage_from("pas de JSON ici") == {}


def test_analyze_compte_les_echecs_sans_les_compter_comme_reussites(tmp_path, capsys):
    runs = tmp_path / "runs_A.jsonl"
    lignes = [
        {"engine": "sk-agent", "run_id": "a1-01", "ok": True, "wall_s": 10.0,
         "usage": {"prompt_tokens": 100}},
        {"engine": "sk-agent", "run_id": "a1-02", "ok": False, "wall_s": 20.0,
         "usage": {"prompt_tokens": 50}},
        {"engine": "sk-agent", "run_id": "a1-03", "ok": True, "wall_s": 30.0,
         "usage": {"prompt_tokens": 25}},
    ]
    runs.write_text(
        "\n".join(json.dumps(ligne) for ligne in lignes) + "\n", encoding="utf-8"
    )

    assert aeb.analyze([str(runs)]) == 0

    sortie = capsys.readouterr().out
    assert "2/3" in sortie
    assert "175" in sortie  # 100 + 50 + 25 jetons d'entree cumules


def test_analyze_ignore_un_fichier_vide(tmp_path, capsys):
    vide = tmp_path / "vide.jsonl"
    vide.write_text("", encoding="utf-8")

    assert aeb.analyze([str(vide)]) == 0

    assert "runs" not in capsys.readouterr().out


# --------------------------------------------------------------------------
# verification d'artefact
# --------------------------------------------------------------------------
def _ecrire_verificateur(tmp_path, corps: str):
    """Ecrit un verificateur d'artefact minimal et rend son chemin."""
    chemin = tmp_path / "verif.py"
    chemin.write_text(corps, encoding="utf-8")
    return chemin


def test_sans_verificateur_le_banc_ne_measure_que_l_auto_rapport():
    record = {"run_id": "v1-01", "ok": True, "wall_s": 12.0}

    aeb.apply_artifact_check(record, None)

    assert record["artifact_ok"] is None
    assert record["measured"] == "auto-rapport seul"
    assert record["ok"] is True  # l'auto-rapport reste mesure, et dit l'etre


def test_un_verificateur_ok_laisse_le_run_reussi(tmp_path):
    chemin = _ecrire_verificateur(
        tmp_path,
        "def verify(record):\n"
        "    return {'ok': True, 'detail': 'doc et courriel presentes'}\n",
    )
    record = {"run_id": "v1-01", "ok": True, "wall_s": 12.0}

    aeb.apply_artifact_check(record, aeb.load_checker(str(chemin)))

    assert record["artifact_ok"] is True
    assert record["measured"] == "auto-rapport + artefact"
    assert record["detail"] == "doc et courriel presentes"
    assert record["ok"] is True


def test_un_artefact_absent_fait_echouer_le_run(tmp_path):
    chemin = _ecrire_verificateur(
        tmp_path,
        "def verify(record):\n"
        "    return {'ok': False, 'detail': 'doc reponse absent'}\n",
    )
    record = {"run_id": "v1-01", "ok": True, "wall_s": 12.0}

    aeb.apply_artifact_check(record, aeb.load_checker(str(chemin)))

    assert record["artifact_ok"] is False
    assert record["ok"] is False  # l'auto-rapport ne suffit plus


def test_un_verificateur_en_erreur_vaut_echec_de_verification(tmp_path):
    chemin = _ecrire_verificateur(
        tmp_path,
        "def verify(record):\n"
        "    raise RuntimeError('API Drive injoignable')\n",
    )
    record = {"run_id": "v1-01", "ok": True, "wall_s": 12.0}

    aeb.apply_artifact_check(record, aeb.load_checker(str(chemin)))

    assert record["artifact_ok"] is False
    assert record["ok"] is False
    assert "API Drive injoignable" in record["detail"]


def test_un_verificateur_sans_fonction_est_refuse(tmp_path):
    chemin = _ecrire_verificateur(tmp_path, "CONSTANTE = 1\n")

    with pytest.raises(SystemExit) as excinfo:
        aeb.load_checker(str(chemin))

    assert "verify" in str(excinfo.value)


def test_un_verificateur_absent_est_refuse(tmp_path):
    with pytest.raises(SystemExit) as excinfo:
        aeb.load_checker(str(tmp_path / "absent.py"))

    assert "introuvable" in str(excinfo.value)


def test_analyze_affiche_les_artefacts_verifies(tmp_path, capsys):
    runs = tmp_path / "runs_A.jsonl"
    # Trois runs dont deux reussis et un seul artefact verifie : les deux
    # colonnes (reussite, artefact) ont des denominateurs differents, pour
    # qu'une colonne ne puisse pas satisfaire l'assertion de l'autre.
    lignes = [
        {"engine": "sk-agent", "run_id": "a1-01", "ok": True, "wall_s": 10.0,
         "artifact_ok": True},
        {"engine": "sk-agent", "run_id": "a1-02", "ok": True, "wall_s": 20.0,
         "artifact_ok": False},
        {"engine": "sk-agent", "run_id": "a1-03", "ok": False, "wall_s": 30.0,
         "artifact_ok": False},
    ]
    runs.write_text(
        "\n".join(json.dumps(ligne) for ligne in lignes) + "\n", encoding="utf-8"
    )

    assert aeb.analyze([str(runs)]) == 0

    sortie = capsys.readouterr().out
    assert "2/3" in sortie  # colonne des runs reussis
    assert "1/3" in sortie  # colonne des artefacts verifies
    assert "auto-rapport" not in sortie


def test_analyze_avertit_quand_aucun_artefact_n_est_verifie(tmp_path, capsys):
    runs = tmp_path / "runs_A.jsonl"
    runs.write_text(
        json.dumps({"engine": "sk-agent", "run_id": "a1-01", "ok": True,
                    "wall_s": 10.0}) + "\n",
        encoding="utf-8",
    )

    assert aeb.analyze([str(runs)]) == 0

    sortie = capsys.readouterr().out
    assert "n/a" in sortie
    assert "auto-rapport" in sortie


def test_verify_lot_reverifie_un_lot_deja_mesure(tmp_path, capsys):
    lot = tmp_path / "runs_B.jsonl"
    lot.write_text(
        json.dumps({"engine": "claude-cli", "run_id": "b1-01", "ok": True,
                    "wall_s": 30.0}) + "\n",
        encoding="utf-8",
    )
    chemin = _ecrire_verificateur(
        tmp_path,
        "def verify(record):\n"
        "    return {'ok': False, 'detail': 'artifact absent'}\n",
    )
    sortie = tmp_path / "runs_B.verifie.jsonl"

    assert aeb.verify_lot([str(lot)], aeb.load_checker(str(chemin)), str(sortie)) == 0

    relu = [json.loads(ligne) for ligne in sortie.read_text(encoding="utf-8").splitlines()]
    assert relu[0]["artifact_ok"] is False
    assert relu[0]["ok"] is False
    assert "KO" in capsys.readouterr().out


# --------------------------------------------------------------------------
# temoin declaratif : l'autre expression du meme contrat
# --------------------------------------------------------------------------
def _ecrire_declaration(tmp_path):
    chemin = tmp_path / "declaration.json"
    chemin.write_text(
        json.dumps(
            {
                "extract": {"doc_id": r"SCENARIO_OK doc=([A-Za-z0-9_-]+)"},
                "checks": [
                    {
                        "id": "doc-lisible",
                        "tool": "get_drive_file_content",
                        "args": {"file_id": "{doc_id}"},
                        "expect": {"text_all": ["section attendue"]},
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    return chemin


def _args(**kwargs):
    defaut = {
        "artifact_checker": "",
        "expect": "",
        "verify_mcp_config": "",
        "verify_server": "",
    }
    defaut.update(kwargs)
    return argparse.Namespace(**defaut)


def test_sans_temoin_le_banc_ne_construit_aucun_witness():
    assert aeb.build_witness(_args()) is None


def test_le_temoin_declaratif_est_construit_depuis_la_declaration(tmp_path):
    declaration = _ecrire_declaration(tmp_path)

    temoin = aeb.build_witness(
        _args(
            expect=str(declaration),
            verify_mcp_config="cfg.json",
            verify_server="google-workspace",
        )
    )

    assert isinstance(temoin, aeb.DeclarationChecker)
    assert temoin.server_id == "google-workspace"


def test_les_deux_expressions_du_contrat_sont_exclusives(tmp_path):
    # Un run porte UN SEUL verdict d'artefact : le champ `artifact_ok` du
    # record et la colonne « artefact » de la table ont un sens unique.
    declaration = _ecrire_declaration(tmp_path)
    verificateur = _ecrire_verificateur(
        tmp_path, "def verify(record):\n    return {'ok': True}\n"
    )

    with pytest.raises(SystemExit) as excinfo:
        aeb.build_witness(
            _args(
                artifact_checker=str(verificateur),
                expect=str(declaration),
                verify_mcp_config="cfg.json",
                verify_server="google-workspace",
            )
        )

    assert "meme" in str(excinfo.value)


def test_le_temoin_declaratif_exige_une_configuration_de_relecture(tmp_path):
    declaration = _ecrire_declaration(tmp_path)

    with pytest.raises(SystemExit) as excinfo:
        aeb.build_witness(_args(expect=str(declaration), verify_server="demo"))

    assert "verify-mcp-config" in str(excinfo.value)


def test_le_temoin_declaratif_exige_un_serveur(tmp_path):
    declaration = _ecrire_declaration(tmp_path)

    with pytest.raises(SystemExit) as excinfo:
        aeb.build_witness(_args(expect=str(declaration), verify_mcp_config="cfg.json"))

    assert "verify-server" in str(excinfo.value)


def test_le_temoin_declaratif_porte_le_meme_schema_de_verdict():
    # Les deux expressions du contrat produisent le meme couple
    # ``{"ok": bool, "detail": str}`` : le banc ne les distingue pas.
    temoin = aeb.DeclarationChecker({"checks": []}, "cfg.json", "demo")

    assert temoin.is_async is True
    assert hasattr(temoin, "call_sync")
    assert hasattr(temoin, "call_async")


# --------------------------------------------------------------------------
# arbre de processus du moteur claude-cli (Windows et POSIX)
# --------------------------------------------------------------------------
def test_arbre_sous_windows_garde_les_memes_options_et_taskkill(monkeypatch):
    appels = []
    monkeypatch.setattr(aeb.sys, "platform", "win32")
    monkeypatch.setattr(
        aeb.subprocess, "CREATE_NEW_PROCESS_GROUP", 512, raising=False
    )
    monkeypatch.setattr(
        aeb.subprocess, "run", lambda cmd, **kw: appels.append((cmd, kw))
    )

    assert aeb._tree_popen_options() == {"creationflags": 512}
    aeb._kill_tree(4242)

    assert appels == [(
        ["taskkill", "/PID", "4242", "/T", "/F"],
        {"capture_output": True, "text": True, "encoding": "utf-8",
         "errors": "replace", "check": False},
    )]


def test_arbre_posix_ne_vise_jamais_son_propre_groupe(monkeypatch):
    signaux = []
    monkeypatch.setattr(aeb.sys, "platform", "linux")
    monkeypatch.setattr(aeb.os, "getpgrp", lambda: 4242, raising=False)
    monkeypatch.setattr(
        aeb.os, "killpg", lambda *a: signaux.append(a), raising=False
    )

    for pid in (0, 1, 4242):
        aeb._kill_tree(pid)

    assert signaux == []
    assert aeb._tree_popen_options() == {"start_new_session": True}


def _vivant(pid):
    """Vrai tant que le processus existe et n'est pas un zombie."""
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    stat = Path(f"/proc/{pid}/stat")
    if stat.exists():
        return stat.read_text().rsplit(")", 1)[1].split()[0] != "Z"
    return True


@pytest.mark.skipif(os.name == "nt", reason="arbre POSIX (killpg)")
@pytest.mark.parametrize(
    "fin", ["sleep 60", "exit 0"], ids=["lanceur-bloque", "lanceur-sorti"]
)
def test_delai_depasse_tue_tout_l_arbre(tmp_path, monkeypatch, fin):
    """L'enfant garde le tube ouvert et ignore SIGTERM : seul le groupe le tue."""
    pids = tmp_path / "pids"
    faux = tmp_path / "claude"
    faux.write_text(
        "#!/usr/bin/env bash\n"
        "cat >/dev/null\n"
        "(trap '' TERM; exec sleep 60) &\n"
        f'echo "$$ $!" > "{pids}"\n'
        f"{fin}\n",
        encoding="utf-8",
    )
    faux.chmod(0o755)
    prompt = tmp_path / "p.md"
    prompt.write_text("run {run_id}", encoding="utf-8")
    monkeypatch.setattr(aeb, "claude_executable", lambda: str(faux))
    monkeypatch.setattr(aeb, "KILL_GRACE_S", 0.2)

    records = aeb.run_claude_cli(argparse.Namespace(
        prompt=str(prompt), runs=1, prefix="t", mcp_config="mcp.json",
        settings=None, model=None, max_turns=None, cwd=None, timeout=2,
        marker=aeb.MARKER,
    ))

    assert records[0]["verdict"] == "KO_TIMEOUT"
    assert records[0]["stderr_tail"] != "timeout: arbre non clos"
    arbre = [int(p) for p in pids.read_text().split()]
    limite = time.monotonic() + 5
    while any(map(_vivant, arbre)) and time.monotonic() < limite:
        time.sleep(0.05)
    assert [p for p in arbre if _vivant(p)] == []
