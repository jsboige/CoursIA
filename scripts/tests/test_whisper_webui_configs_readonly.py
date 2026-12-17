#!/usr/bin/env python3
"""Non-regression : le service n'ecrit plus dans le fichier des configs du depot.

Amont (jhj0517/Whisper-WebUI, branche `master`) :

    modules/utils/paths.py :
        WEBUI_DIR = abspath(dirname(__file__)/../..)
        CONFIGS_DIR = os.path.join(WEBUI_DIR, "configs")
        DEFAULT_PARAMETERS_CONFIG_PATH = os.path.join(CONFIGS_DIR, "default_parameters.yaml")

    modules/whisper/base_transcription_pipeline.py (cache_parameters) :
        cached_params = load_yaml(DEFAULT_PARAMETERS_CONFIG_PATH)
        save_yaml(cached_yaml, DEFAULT_PARAMETERS_CONFIG_PATH)

Le meme fichier est donc lu au demarrage (pour pre-remplir l'interface) et ecrit
a la fin d'une execution (pour memoriser les parametres). Monte en bind sur
le chemin que l'amont ecrit, il etait le receptacle de l'ecriture : le
fichier du depot se recouvrait de l'etat de la derniere execution
(`max_new_tokens: null` -> `max_new_tokens: 3`), c'est-a-dire une limite de
trois jetons neufs par tronc de trente secondes appliquee a tous les
utilisateurs suivants.

Le correctif : le dossier des configs du depot est une REFERENCE en lecture
seule, montee ailleurs ; le chemin que l'amont ecrit est un volume nomme,
amorce depuis la reference par `entrypoint.sh`.

Le temoin rejoue le routage des montages dans un bac a sable et y applique
l'ecriture de l'amont : le fichier du depot doit rester intact. Sans Docker ni
GPU.

Run:
    python -m pytest scripts/tests/test_whisper_webui_configs_readonly.py
"""
from __future__ import annotations

import shutil
from pathlib import Path

import pytest
import yaml

SERVICE_DIR = (
    Path(__file__).resolve().parents[2]
    / "docker-configurations"
    / "services"
    / "whisper-webui"
)
COMPOSE = SERVICE_DIR / "docker-compose.yml"
ENTRYPOINT = SERVICE_DIR / "entrypoint.sh"
ENV_EXAMPLE = SERVICE_DIR / ".env.example"
TRACKED_CONFIGS = SERVICE_DIR / "configs"

# Le chemin que l'amont code en dur (modules/utils/paths.py : CONFIGS_DIR).
APP_CONFIG_DIR = "/Whisper-WebUI/configs"
# Le fichier que cache_parameters() ecrit.
APP_CONFIG_FILE = "default_parameters.yaml"
# Ce que l'amont ecrit dans ce fichier apres une execution.
UPSTREAM_WRITE = "max_new_tokens: 3\n"
# Le volume de runtime qui recoit l'ecriture de l'amont.
RUNTIME_VOLUME = "whisper-webui-configs"


def _compose() -> dict:
    assert COMPOSE.is_file(), f"{COMPOSE} absent"
    return yaml.safe_load(COMPOSE.read_text(encoding="utf-8"))


def _service() -> dict:
    return _compose()["services"]["whisper-webui"]


def _mounts() -> list[dict]:
    return _service()["volumes"]


def _reference_mounts() -> list[dict]:
    """Les montages qui portent le dossier des configs du depot."""
    return [
        mount
        for mount in _mounts()
        if str(mount.get("source", "")).startswith("${WHISPER_CONFIGS_PATH")
    ]


def test_the_app_path_is_not_a_bind_of_the_tracked_configs() -> None:
    """Le chemin que l'amont ecrit ne peut pas etre le dossier du depot."""
    at_app_path = [m for m in _mounts() if m.get("target") == APP_CONFIG_DIR]
    assert len(at_app_path) == 1, at_app_path
    assert at_app_path[0].get("type") == "volume", at_app_path[0]


def test_the_tracked_configs_are_a_read_only_reference() -> None:
    """Le dossier du depot est monte en lecture seule, ailleurs."""
    references = _reference_mounts()
    assert len(references) == 1, references
    mount = references[0]
    assert mount.get("type") == "bind", mount
    assert mount.get("read_only") is True, mount
    assert mount.get("target") != APP_CONFIG_DIR, mount


def test_the_runtime_volume_is_declared() -> None:
    """Le volume de runtime est declare au niveau du fichier de composition."""
    volumes = _compose().get("volumes", {})
    assert RUNTIME_VOLUME in volumes, volumes


def test_the_entrypoint_is_mounted_and_runs_before_the_app() -> None:
    """Le script d'amorcage est monte, et c'est lui qui lance l'application."""
    service = _service()
    assert service["entrypoint"] == ["/bin/bash", "/entrypoint.sh"], service["entrypoint"]
    assert service["command"][:2] == ["python", "app.py"], service["command"]
    mounted = [m for m in _mounts() if m.get("target") == "/entrypoint.sh"]
    assert len(mounted) == 1, mounted
    assert mounted[0].get("source") == "./entrypoint.sh", mounted[0]


def test_the_entrypoint_seeds_the_runtime_before_launching() -> None:
    """L'amorcage precede le lancement ; il passe par un marqueur."""
    assert ENTRYPOINT.is_file(), f"{ENTRYPOINT} absent"
    text = ENTRYPOINT.read_text(encoding="utf-8")
    assert 'cp "${REFERENCE_DIR}/${file}"' in text, text
    assert 'exec "$@"' in text, text
    assert text.index('cp "${REFERENCE_DIR}/${file}"') < text.index('exec "$@"'), text
    # Le marqueur distingue « jamais amorce » de « volume vide » : Docker
    # pre-alimente un volume neuf avec le contenu de l'image.
    assert 'MARKER="${RUNTIME_DIR}' in text, text


def test_the_env_example_documents_the_reference() -> None:
    """Le .env.example nomme le dossier des configs comme source de reference."""
    text = ENV_EXAMPLE.read_text(encoding="utf-8")
    assert "WHISPER_CONFIGS_PATH" in text, text
    assert "reference" in text.lower(), text


def test_the_upstream_write_cannot_reach_the_tracked_file(tmp_path: Path) -> None:
    """Le temoin : l'ecriture de l'amont laisse le fichier du depot intact.

    Le routage des montages est rejoue dans un bac a sable : le dossier des
    configs du depot y est une copie, le volume de runtime un dossier vide.
    L'ecriture de l'amont est appliquee au chemin qu'il code en dur ; selon
    le montage, elle atterrit dans le volume ou dans le dossier du depot.
    """
    tracked = TRACKED_CONFIGS / APP_CONFIG_FILE
    assert tracked.is_file(), f"{tracked} absent"
    before = tracked.read_bytes()

    repo_configs = tmp_path / "configs"
    shutil.copytree(TRACKED_CONFIGS, repo_configs)
    runtime = tmp_path / "runtime"
    runtime.mkdir()

    resolved: dict[str, Path] = {}
    for mount in _mounts():
        target = mount.get("target")
        source = str(mount.get("source", ""))
        if target == APP_CONFIG_DIR:
            resolved[target] = runtime if mount.get("type") == "volume" else repo_configs
        elif source.startswith("${WHISPER_CONFIGS_PATH"):
            resolved[target] = repo_configs
    assert APP_CONFIG_DIR in resolved, resolved

    # L'amont ecrit dans le chemin qu'il a code en dur.
    destination = resolved[APP_CONFIG_DIR] / APP_CONFIG_FILE
    destination.write_text(UPSTREAM_WRITE, encoding="utf-8")

    assert (repo_configs / APP_CONFIG_FILE).read_bytes() == before, (
        "l'ecriture de l'amont a atteint le fichier du depot"
    )
    assert (runtime / APP_CONFIG_FILE).read_text(encoding="utf-8") == UPSTREAM_WRITE, (
        "l'ecriture de l'amont n'a pas atterri dans le volume de runtime"
    )


@pytest.mark.parametrize("name", ["default_parameters.yaml", "translation.yaml"])
def test_the_tracked_configs_are_present(name: str) -> None:
    """La reference existe : l'amorcage n'a rien a inventer."""
    assert (TRACKED_CONFIGS / name).is_file(), name
