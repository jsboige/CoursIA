#!/usr/bin/env python3
"""Non-regression: epinglage GPU de comfyui-video (banc po-2023, WSL2).

Sous WSL2, `deploy.resources.reservations.devices` et
`NVIDIA_VISIBLE_DEVICES` n'isolent pas une carte : un conteneur declare avec
`device_ids=["1"]` voit encore les cartes du banc (mesure du 2026-11-24).
Seul `CUDA_VISIBLE_DEVICES` isole. Or le compose de comfyui-video portait la
valeur litterale `CUDA_VISIBLE_DEVICES=0,1`, qui ignore le `.env` du service :
les cartes restaient visibles alors que ce fichier visait la RTX 3090.

Sans GPU ni Docker, ces tests verifient :

1. que l'identifiant nvidia-smi de la carte visee est passe **tel quel** a
   `--cuda-device`, sans traduction en position dans le masque ;
2. que l'entrypoint s'arrete si la carte visee est absente du masque, la
   comparaison se faisant sur une liste delimitee par des virgules (`1` ne
   matche pas `10`) ;
3. que le compose lise le masque dans le `.env` au lieu de l'ecraser, et garde
   l'ordre `PCI_BUS_ID`, sans lequel le pre-filtrage remappe les index
   (#3204).

**Pourquoi l'identifiant passe tel quel.** ComfyUI recopie la valeur de
`--cuda-device` dans `CUDA_VISIBLE_DEVICES`, en REMPLACANT le masque du
conteneur (avant tout import de torch) : l'argument attendu est donc
l'identifiant nvidia-smi, pas sa position dans la liste visible. Traduire
l'identifiant en position (une seule carte visible -> 0) envoie le serveur
sur l'autre carte : mesure du 2026-11-28, masque `1` et `--cuda-device 0`,
ComfyUI demarre sur la 3080 Ti (`Total VRAM 16384 MB`) alors que le
conteneur ne voyait que la 3090.

Le temoin sur machine reelle est la lecture des cartes vues de CUDA depuis le
conteneur (torch). `nvidia-smi -L` ne le donne pas : il ignore le masque.

Run:
    python -m pytest scripts/tests/test_comfyui_video_gpu_pin.py
"""
from __future__ import annotations

import os
import re
import subprocess
from pathlib import Path

import pytest

from ._bash_resolution import resolve_bash

SERVICE_DIR = (
    Path(__file__).resolve().parents[2]
    / "docker-configurations"
    / "services"
    / "comfyui-video"
)
ENTRYPOINT = SERVICE_DIR / "entrypoint.sh"
COMPOSE = SERVICE_DIR / "docker-compose.yml"
ENV_EXAMPLE = SERVICE_DIR / ".env.example"

# Resolve bash ONCE, explicitly (cf test_bash_e_rc_capture.py, #17201).
BASH = resolve_bash()

_NO_BASH = pytest.mark.skipif(BASH is None, reason="no sane bash available (#17201)")

# Le garde de masque de l'entrypoint, de sa ligne de declaration a son `fi`.
_GUARD = re.compile(
    r"^GPU_ID=\$\{GPU_DEVICE_ID:-0\}\n.*?^fi\n", re.DOTALL | re.MULTILINE
)


def _run_guard(gpu_id: str, visible: str) -> subprocess.CompletedProcess[str]:
    """Run the real mask guard of the entrypoint under `bash -e`.

    The guard reads `GPU_DEVICE_ID` and `CUDA_VISIBLE_DEVICES` from the
    environment, exactly as the container does; it exits 1 when the targeted
    card is absent from the mask, and echoes the card id it kept.
    """
    match = _GUARD.search(ENTRYPOINT.read_text(encoding="utf-8"))
    assert match, "garde de masque absent de entrypoint.sh"
    script = match.group(0) + '\nprintf "%s" "$GPU_ID"\n'
    child_env = {
        **os.environ,
        "GPU_DEVICE_ID": gpu_id,
        "CUDA_VISIBLE_DEVICES": visible,
    }
    return subprocess.run(
        [BASH, "-e", "-c", script, "test"],
        capture_output=True,
        text=True,
        encoding="utf-8", errors="replace",
        env=child_env,
    )


def _compose_entry(name: str) -> str:
    """The `environment:` entry `- NAME=value` of the compose file."""
    found = re.findall(
        rf"^\s*- {re.escape(name)}=(.*)$",
        COMPOSE.read_text(encoding="utf-8"),
        re.MULTILINE,
    )
    assert len(found) == 1, f"{name} : {len(found)} entrees dans le compose"
    return found[0].strip()


@_NO_BASH
@pytest.mark.parametrize(
    ("gpu_id", "visible"),
    [
        pytest.param("1", "1", id="carte-seule"),
        pytest.param("1", "0,1", id="masque-large"),
        pytest.param("0", "", id="sans-masque"),
        pytest.param("1", "1,0", id="ordre-du-masque"),
        pytest.param("0", " 1, 0 ", id="espaces"),
    ],
)
def test_guard_accepts_a_card_inside_the_mask(
    gpu_id: str, visible: str
) -> None:
    """La carte visee presente dans le masque : le demarrage continue, et la
    carte retenue est l'identifiant nvidia-smi, pas sa position."""
    r = _run_guard(gpu_id, visible)
    assert r.returncode == 0, r.stderr
    assert r.stdout == gpu_id


@_NO_BASH
@pytest.mark.parametrize(
    ("gpu_id", "visible"),
    [
        pytest.param("2", "0,1", id="carte-inexistante"),
        pytest.param("1", "0", id="carte-hors-masque"),
        pytest.param("10", "1", id="prefixe-du-masque"),
    ],
)
def test_guard_refuses_a_card_outside_the_mask(
    gpu_id: str, visible: str
) -> None:
    """La carte visee absente du masque : echec, sans repli vers une autre
    carte. La comparaison est delimitee par des virgules : la carte `1` ne
    matche pas un masque qui ne porte que `10`."""
    assert _run_guard(gpu_id, visible).returncode == 1


def test_entrypoint_passes_the_card_id_to_pytorch() -> None:
    """`--cuda-device` recoit l'identifiant nvidia-smi : ComfyUI le recopie
    dans CUDA_VISIBLE_DEVICES, en remplacant le masque du conteneur."""
    exec_lines = [
        line
        for line in ENTRYPOINT.read_text(encoding="utf-8").splitlines()
        if line.startswith("exec ")
    ]
    assert len(exec_lines) == 1, exec_lines
    assert "--cuda-device ${GPU_ID}" in exec_lines[0]
    assert "--cuda-device ${CUDA_INDEX}" not in exec_lines[0]


def test_entrypoint_does_not_translate_the_card_into_a_position() -> None:
    """La traduction identifiant -> position dans le masque est ce qui
    envoyait le serveur sur l'autre carte : elle n'a plus de place."""
    text = ENTRYPOINT.read_text(encoding="utf-8")
    assert "cuda_index_for" not in text
    assert "CUDA_INDEX" not in text


def test_entrypoint_stops_when_the_card_is_outside_the_mask() -> None:
    text = ENTRYPOINT.read_text(encoding="utf-8")
    match = _GUARD.search(text)
    assert match, "garde de masque absent de entrypoint.sh"
    branch = match.group(0)
    assert "exit 1" in branch, branch
    assert ",${GPU_MASK}," in branch and ",${GPU_ID}," in branch, branch


def test_compose_reads_the_mask_from_the_env_file() -> None:
    """Le litteral `CUDA_VISIBLE_DEVICES=0,1` ignorait le `.env`, ou la carte
    visee est posee.

    Le defaut du compose suit la convention d'index de #28423 : `GPU 1` est la
    RTX 3090, sur laquelle `comfyui-video` est epingle (#28423, arbitrage du
    2026-12-21, choix (a)).
    """
    assert (
        _compose_entry("CUDA_VISIBLE_DEVICES")
        == "${CUDA_VISIBLE_DEVICES:-${GPU_DEVICE_ID:-1}}"
    )


def test_compose_keeps_the_pci_bus_id_order() -> None:
    """Sans cet ordre, l'index CUDA est l'inverse de nvidia-smi sur ce banc :
    le masque `1` designait alors la RTX 3080 Ti (#3204)."""
    assert _compose_entry("CUDA_DEVICE_ORDER") == "PCI_BUS_ID"


def test_env_example_shows_only_the_targeted_card() -> None:
    values = {}
    for line in ENV_EXAMPLE.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#") and "=" in line:
            key, value = line.split("=", 1)
            values[key] = value
    assert values["GPU_DEVICE_ID"] == values["CUDA_VISIBLE_DEVICES"]
