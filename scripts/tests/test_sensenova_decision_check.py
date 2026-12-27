"""Tests CPU pour le banc SenseNova sans chargement de poids."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

import pytest


SCRIPT = Path(__file__).resolve().parents[1] / "genai-stack" / "sensenova_decision_check.py"
SPEC = importlib.util.spec_from_file_location("sensenova_decision_check", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
organ = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(organ)


class FauxCuda:
    def __init__(self) -> None:
        self.sync_count = 0
        self.reset_count = 0

    @staticmethod
    def is_available() -> bool:
        return True

    def synchronize(self) -> None:
        self.sync_count += 1

    def reset_peak_memory_stats(self) -> None:
        self.reset_count += 1

    @staticmethod
    def max_memory_allocated() -> int:
        return 2 * 1024 * 1024 * 1024


class FauxTorch:
    def __init__(self) -> None:
        self.cuda = FauxCuda()


class FauxModel:
    def __init__(self, response: dict[str, Any] | None = None) -> None:
        self.response = response
        self.seen: list[dict[str, Any]] = []

    def predict(self, payload: dict[str, Any]) -> dict[str, Any]:
        self.seen.append(payload)
        if self.response is not None:
            return self.response
        answers: dict[str, Any] = {}
        for question in payload["questions"]:
            if question["type"] == "choice":
                answers[question["id"]] = {
                    "choice": question["options"][0],
                    "probabilities": {option: 1.0 if i == 0 else 0.0
                                      for i, option in enumerate(question["options"])},
                    "confidence": 1.0,
                }
            elif question["type"] == "score":
                answers[question["id"]] = {
                    "probabilities": {str(level): 1.0 if i == 0 else 0.0
                                      for i, level in enumerate(question["levels"])},
                    "expected_score": float(question["levels"][0]),
                    "confidence": 1.0,
                }
            else:
                answers[question["id"]] = {"probability": 0.75}
        return {"model": "SenseNova-Decision", "answers": answers, "usage": {}}


def _write_request(path: Path, payload: dict[str, Any]) -> Path:
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


def _example_payload() -> dict[str, Any]:
    return {
        "state": "Evaluate this message.",
        "questions": [{
            "id": "verdict",
            "type": "choice",
            "options": ["safe", "unsafe"],
        }],
    }


class TestRequestContract:
    def test_loads_model_class_from_local_official_entrypoint(self, tmp_path: Path) -> None:
        entrypoint = tmp_path / "inference.py"
        entrypoint.write_text(
            "class SenseNovaDecisionModel:\n"
            "    def __init__(self, model_dir, device='auto', batch_token_budget=None):\n"
            "        self.args = (model_dir, device, batch_token_budget)\n",
            encoding="utf-8",
        )
        path_before = list(sys.path)

        model = organ.charger_modele(tmp_path, "cpu", 64)

        assert model.args == (str(tmp_path), "cpu", 64)
        assert sys.path == path_before

    def test_preserves_official_choice_score_noul_and_image_payloads(self, tmp_path: Path) -> None:
        payload = {
            "state": "Inspect this image and classify the scene.",
            "questions": [
                {"id": "scene", "type": "choice", "options": ["inside", "outside"]},
                {"id": "quality", "type": "score", "levels": [1, 2, 3, 4, 5]},
                {"id": "has_sign", "type": "noul", "statement": "A sign is visible."},
            ],
            "images": ["data:image/jpeg;base64,ZmFrZS1pbWFnZQ=="],
        }
        path = _write_request(tmp_path / "image.json", payload)

        loaded = organ.lire_requete(path)
        model = FauxModel()
        report = organ.executer_banc(model, [(str(path), loaded)], FauxTorch(), "cpu", 0.25)

        assert model.seen == [payload]
        assert report["items"] == 1
        assert report["results"][0]["question_count"] == 3
        assert report["results"][0]["image_bearing"] is True
        assert set(report["results"][0]["response"]["answers"]) == {
            "scene", "quality", "has_sign"
        }
        assert report["load_seconds"] == 0.25
        assert report["peak_vram_mib"] is None

    @pytest.mark.parametrize("payload", [[], {"questions": []}, {"state": "x", "questions": []}])
    def test_refuses_invalid_request(self, tmp_path: Path, payload: Any) -> None:
        path = _write_request(tmp_path / "invalid.json", payload)
        with pytest.raises(organ.RequeteInvalide):
            organ.lire_requete(path)

    def test_refuses_duplicate_question_ids(self, tmp_path: Path) -> None:
        payload = {
            "state": "Classify.",
            "questions": [
                {"id": "same", "type": "noul", "statement": "A."},
                {"id": "same", "type": "noul", "statement": "B."},
            ],
        }
        with pytest.raises(organ.RequeteInvalide, match="uniques"):
            organ.lire_requete(_write_request(tmp_path / "duplicate.json", payload))

    def test_rejects_empty_or_incomplete_predictions(self) -> None:
        payload = _example_payload()
        with pytest.raises(RuntimeError, match="answers"):
            organ.valider_reponse(payload, {"answers": {}}, "request.json")
        with pytest.raises(RuntimeError, match="verdict"):
            organ.valider_reponse(payload, {"answers": {"other": {"choice": "safe"}}},
                                  "request.json")


class TestCliSafety:
    def test_dry_run_never_loads_model(self, monkeypatch: pytest.MonkeyPatch,
                                       tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
        request = _write_request(tmp_path / "request.json", _example_payload())
        output = tmp_path / "result.json"

        def fail_loader(*args: Any) -> Any:
            pytest.fail("Le dry-run ne doit pas charger de modele")

        code = organ.main([
            "--model-dir", str(tmp_path / "model"), "--input", str(request),
            "--device", "cpu", "--output", str(output), "--dry-run",
        ], environ={}, loader=fail_loader)

        result = json.loads(capsys.readouterr().out)
        assert code == 0
        assert result == {
            "validated_requests": 1,
            "question_count": 1,
            "image_bearing_requests": 0,
            "model_loaded": False,
        }
        assert not output.exists()

    def test_successful_run_writes_nonempty_aggregate(self, monkeypatch: pytest.MonkeyPatch,
                                                      tmp_path: Path) -> None:
        request = _write_request(tmp_path / "request.json", _example_payload())
        output = tmp_path / "results" / "aggregate.json"
        monkeypatch.setitem(sys.modules, "torch", FauxTorch())

        code = organ.main([
            "--model-dir", str(tmp_path / "model"), "--input", str(request),
            "--device", "cpu", "--output", str(output),
        ], environ={}, loader=lambda *_: FauxModel())

        aggregate = json.loads(output.read_text(encoding="utf-8"))
        assert code == 0
        assert aggregate["items"] == 1
        assert aggregate["results"][0]["response"]["answers"]["verdict"]["choice"] == "safe"

    def test_incomplete_response_does_not_write_aggregate(self, monkeypatch: pytest.MonkeyPatch,
                                                          tmp_path: Path) -> None:
        request = _write_request(tmp_path / "request.json", _example_payload())
        output = tmp_path / "aggregate.json"
        monkeypatch.setitem(sys.modules, "torch", FauxTorch())

        code = organ.main([
            "--model-dir", str(tmp_path / "model"), "--input", str(request),
            "--device", "cpu", "--output", str(output),
        ], environ={}, loader=lambda *_: FauxModel(response={"answers": {}}))

        assert code == 3
        assert not output.exists()

    def test_gpu_requires_lane_device_scope_before_loading(self, tmp_path: Path) -> None:
        request = _write_request(tmp_path / "request.json", _example_payload())
        loaded = False

        def loader(*args: Any) -> Any:
            nonlocal loaded
            loaded = True
            return FauxModel()

        code = organ.main([
            "--model-dir", str(tmp_path / "model"), "--input", str(request),
            "--output", str(tmp_path / "result.json"),
        ], environ={"CUDA_DEVICE_ORDER": "PCI_BUS_ID", "CUDA_VISIBLE_DEVICES": "0"},
           loader=loader)

        assert code == 2
        assert not loaded

    def test_gpu_report_includes_peak_allocation(self) -> None:
        model = FauxModel()
        torch = FauxTorch()
        report = organ.executer_banc(
            model, [("choice.json", _example_payload())], torch, "cuda:0", 1.0
        )

        assert report["peak_vram_mib"] == 2048
        assert torch.cuda.reset_count == 0
        assert torch.cuda.sync_count == 2


@pytest.mark.parametrize(
    "device,environ,valid",
    [
        ("cpu", {}, True),
        ("cuda:0", {"CUDA_DEVICE_ORDER": "PCI_BUS_ID", "CUDA_VISIBLE_DEVICES": "2"}, True),
        ("cuda:0", {"CUDA_DEVICE_ORDER": "PCI_BUS_ID", "CUDA_VISIBLE_DEVICES": "0"}, False),
        ("cuda:0", {"CUDA_VISIBLE_DEVICES": "2"}, False),
    ],
)
def test_device_scope(device: str, environ: dict[str, str], valid: bool) -> None:
    if valid:
        organ.verifier_configuration(device, environ)
    else:
        with pytest.raises(RuntimeError):
            organ.verifier_configuration(device, environ)
