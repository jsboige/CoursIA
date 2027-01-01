"""Le placement des poids va-t-il droit sur la carte, ou par la RAM hote ?

`from_pretrained` sans `device_map` materialise d'abord la copie CPU
complete du state dict, puis l'appel `.to(device)` la recopie sur la carte.
Sur un siege dont la **limite de commit** (RAM + pagefile) est juste,
l'echec vient du systeme de fichiers -- `OSError` 1455 en `safe_open` --
avant d'atteindre la carte.

Ce test observe les **appels reellement faits au chargeur** : il ne lit
aucune signature de fonction (une signature inventee ne prouve rien -- le
cas d'un `low_cpu_mem_usage` que `transformers` ne declare sur aucune
version). Il echoue sur l'ancien code -- pas de `device_map`, `.to(device)`
appele -- et passe sur le nouveau.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

# L'env CI de la serie est sans torch (cf. ict-tests.yml) : le module
# entierement ignore, comme `test_sae_traces_layout.py`.
pytest.importorskip("torch", reason="le placement des poids exige torch")
pytest.importorskip("transformers", reason="le chargeur exige transformers")

import torch  # noqa: E402

_ICT_SERIES = Path(__file__).resolve().parents[2]
_SCRIPTS = _ICT_SERIES / "scripts"


def _load_script(name: str):
    """Charge un script de `scripts/` par son **nom de fichier**."""
    path = _SCRIPTS / f"{name}.py"
    if str(_ICT_SERIES) not in sys.path:
        sys.path.insert(0, str(_ICT_SERIES))
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class _RecordingModel:
    """Double qui note les appels de placement recus."""

    def __init__(self) -> None:
        self.to_calls: list[tuple] = []
        self.eval_calls = 0

    def eval(self):
        self.eval_calls += 1
        return self

    def to(self, *args, **kwargs):
        self.to_calls.append((args, kwargs))
        return self


def _patch_loader(monkeypatch, recorded: dict, model: _RecordingModel) -> None:
    from transformers import AutoModelForCausalLM, AutoTokenizer

    def fake_from_pretrained(model_id, **kwargs):
        recorded["model_id"] = model_id
        recorded.update(kwargs)
        return model

    monkeypatch.setattr(
        AutoModelForCausalLM, "from_pretrained", staticmethod(fake_from_pretrained))
    monkeypatch.setattr(
        AutoTokenizer, "from_pretrained", staticmethod(lambda *a, **k: object()))


def test_le_chargeur_place_les_poids_sur_la_carte_sans_copie_cpu(monkeypatch):
    """Le chemin nominal passe `device_map` et ne recopie pas le modele."""
    reread_control = _load_script("reread_control")
    recorded: dict = {}
    model = _RecordingModel()
    _patch_loader(monkeypatch, recorded, model)

    device = torch.device("cpu")
    tokenizer, returned = reread_control.load_model("fake/model-1.7b", device, None)

    assert recorded["model_id"] == "fake/model-1.7b"
    assert recorded.get("device_map") == {"": device}
    assert model.to_calls == [], "recopie CPU -> carte : le chemin n'est pas sobre"
    assert returned is model
    assert model.eval_calls == 1
    assert tokenizer is not None


def test_le_budget_gpu_garde_le_placement_auto(monkeypatch):
    """Le budget GPU garde `device_map="auto"` (placement maximise)."""
    reread_control = _load_script("reread_control")
    recorded: dict = {}
    model = _RecordingModel()
    _patch_loader(monkeypatch, recorded, model)

    device = torch.device("cpu")
    reread_control.load_model("fake/model-1.7b", device, 8.0)

    assert recorded.get("device_map") == "auto"
    assert model.to_calls == []


def test_le_script_des_traces_place_aussi_sur_la_carte():
    """L'organe des traces ne recopie plus le modele apres le chargement.

    Verification au niveau de la source : `main()` de l'organe fait du
    travail GPU que ce test ne rejoue pas.
    """
    source = (_SCRIPTS / "extract_sae_traces.py").read_text(encoding="utf-8")
    chargeur = [l for l in source.splitlines()
                if "from_pretrained(args.model" in l]
    assert chargeur, "le chargement direct n'est plus visible"
    assert not chargeur[0].rstrip().endswith(".to(device)"), (
        "le modele est encore recopie apres le chargement")
    assert 'kwargs["device_map"] = {"": device}' in source
