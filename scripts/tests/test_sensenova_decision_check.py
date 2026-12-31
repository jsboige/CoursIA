"""Tests CPU pour le banc SenseNova sans chargement de poids."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys
import types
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
        for identifiant, question in payload["questions"].items():
            kind = question["type"]
            if kind == "choice":
                options = list(question["criteria"])
                answers[identifiant] = {
                    "choice": options[0],
                    "probabilities": {option: 1.0 if i == 0 else 0.0
                                      for i, option in enumerate(options)},
                    "confidence": 1.0,
                }
            elif kind == "score":
                levels = question["criteria"]
                answers[identifiant] = {
                    "probabilities": {str(level): 1.0 if i == 0 else 0.0
                                      for i, level in enumerate(levels)},
                    "expected_score": float(levels[0]),
                    "confidence": 1.0,
                }
            else:
                answers[identifiant] = {"probability": 0.75}
        return {"model": "SenseNova-Decision", "answers": answers, "usage": {}}


def _write_request(path: Path, payload: dict[str, Any]) -> Path:
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


def _example_payload() -> dict[str, Any]:
    return {
        "state": "Evaluate this message.",
        "questions": {
            "verdict": {
                "type": "choice",
                "instructions": "Should this message be blocked?",
                "criteria": {"safe": "Safe", "unsafe": "Unsafe"},
            },
        },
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
            "questions": {
                "scene": {
                    "type": "choice",
                    "instructions": "Where is the scene?",
                    "criteria": {"inside": "Inside", "outside": "Outside"},
                },
                "quality": {
                    "type": "score",
                    "instructions": "Rate the quality.",
                    "criteria": [1, 2, 3, 4, 5],
                },
                "has_sign": {
                    "type": "noul",
                    "instructions": "A sign is visible.",
                },
            },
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

    @pytest.mark.parametrize("payload", [
        [],
        {"questions": {}},
        {"state": "x", "questions": []},
        {"state": "x", "questions": {"a": {"type": "inconnu"}}},
        {"state": "x", "questions": {"a": {"type": "choice", "criteria": {}}}},
        {"state": "x", "questions": {"a": {"type": "score", "criteria": "high"}}},
        {"state": "x", "questions": {"a": {"type": "noul", "criteria": {"maybe": "x"}}}},
        {"state": "x", "questions": {"a": {"type": "box", "criteria": {"k": "v"}}}},
        {"state": "x", "questions": {"a": {"type": "bbox"}}},
        {"state": "x", "questions": {"a": {"type": "temporal_grounding"}}},
    ])
    def test_refuses_invalid_request(self, tmp_path: Path, payload: Any) -> None:
        path = _write_request(tmp_path / "invalid.json", payload)
        with pytest.raises(organ.RequeteInvalide):
            organ.lire_requete(path)

    def test_refuses_a_question_list_instead_of_the_official_object(self, tmp_path: Path) -> None:
        payload = {
            "state": "Classify.",
            "questions": [{"id": "same", "type": "noul"}],
        }
        with pytest.raises(organ.RequeteInvalide, match="objet"):
            organ.lire_requete(_write_request(tmp_path / "list.json", payload))

    def test_rejects_empty_or_incomplete_predictions(self) -> None:
        payload = _example_payload()
        with pytest.raises(RuntimeError, match="answers"):
            organ.valider_reponse(payload, {"answers": {}}, "request.json")
        with pytest.raises(RuntimeError, match="verdict"):
            organ.valider_reponse(payload, {"answers": {"other": {"choice": "safe"}}},
                                  "request.json")


class TestGoldEtCalibration:
    """Le gold alimente exactitude et calibration ; il ne touche jamais la requete."""

    def test_refuses_a_malformed_gold(self, tmp_path: Path) -> None:
        invalide = tmp_path / "gold.json"
        invalide.write_text(json.dumps({"a.json": {"type": "inconnu"}}), encoding="utf-8")
        with pytest.raises(organ.RequeteInvalide, match="gold inconnu"):
            organ.lire_gold(invalide)

        hors_bornes = tmp_path / "gold2.json"
        hors_bornes.write_text(
            json.dumps({"a.json": {"type": "noul", "probability": 1.5}}), encoding="utf-8"
        )
        with pytest.raises(organ.RequeteInvalide, match="probability"):
            organ.lire_gold(hors_bornes)

    def test_computes_accuracy_and_calibration(self) -> None:
        observations = [
            {"kind": "choice", "value": "a", "expected": "a", "correct": True},
            {"kind": "choice", "value": "b", "expected": "a", "correct": False},
            {"kind": "noul", "value": 0.9, "expected": 1.0, "correct": None},
            {"kind": "noul", "value": 0.1, "expected": 0.0, "correct": None},
        ]

        mesure = organ.mesurer_calibration(observations)

        assert mesure["accuracy"] == 0.5
        assert mesure["choice_items"] == 2
        assert mesure["noul_items"] == 2
        assert mesure["brier"] == pytest.approx(0.01)
        assert mesure["ece"] == pytest.approx(0.1)

    def test_empty_gold_leaves_the_measures_empty(self) -> None:
        mesure = organ.mesurer_calibration([])

        assert mesure["accuracy"] is None
        assert mesure["brier"] is None
        assert mesure["ece"] is None

    def test_run_with_gold_reports_accuracy(self, monkeypatch: pytest.MonkeyPatch,
                                            tmp_path: Path) -> None:
        request = _write_request(tmp_path / "request.json", _example_payload())
        gold = tmp_path / "gold.json"
        gold.write_text(
            json.dumps({str(request): {"type": "choice", "answer": "safe"}}), encoding="utf-8"
        )
        output = tmp_path / "aggregate.json"
        monkeypatch.setitem(sys.modules, "torch", FauxTorch())

        code = organ.main([
            "--model-dir", str(tmp_path / "model"), "--input", str(request),
            "--device", "cpu", "--output", str(output), "--gold", str(gold),
        ], environ={}, loader=lambda *_, **__: FauxModel())

        aggregate = json.loads(output.read_text(encoding="utf-8"))
        assert code == 0
        assert aggregate["calibration"]["accuracy"] == 1.0
        assert aggregate["calibration"]["choice_items"] == 1


class TestChargementDirectGpu:
    """Le mode frugal : les poids n'occupent jamais la RAM de l'hote."""

    @staticmethod
    def _paquet(monkeypatch: pytest.MonkeyPatch, calls: list[tuple[str, str]]) -> Any:
        package = types.ModuleType("sensenova_decision.inference")

        def load_file(path: str, device: str = "cpu") -> dict[str, Any]:
            calls.append((path, device))
            return {}

        package.load_file = load_file
        monkeypatch.setitem(sys.modules, "sensenova_decision.inference", package)
        return package

    def test_patch_forces_weights_device(self, monkeypatch: pytest.MonkeyPatch) -> None:
        calls: list[tuple[str, str]] = []
        package = self._paquet(monkeypatch, calls)

        info = organ.activer_chargement_direct_gpu("cuda:0")
        package.load_file("/tmp/model.safetensors", device="cpu")

        assert calls == [("/tmp/model.safetensors", "cuda:0")]
        assert info["weights_device"] == "cuda:0"
        assert info["patched_module"] == "sensenova_decision.inference"

    def test_refuses_a_cpu_target(self) -> None:
        with pytest.raises(RuntimeError, match="cuda"):
            organ.activer_chargement_direct_gpu("cpu")

    def test_refuses_when_the_package_is_not_imported(self,
                                                      monkeypatch: pytest.MonkeyPatch) -> None:
        monkeypatch.delitem(sys.modules, "sensenova_decision.inference", raising=False)
        monkeypatch.setitem(sys.modules, "sensenova_decision", None)
        with pytest.raises(RuntimeError, match="importable"):
            organ.activer_chargement_direct_gpu("cuda:0")

    def test_charger_modele_patches_only_when_asked(self, tmp_path: Path,
                                                    monkeypatch: pytest.MonkeyPatch) -> None:
        calls: list[tuple[str, str]] = []
        package = self._paquet(monkeypatch, calls)
        original = package.load_file
        (tmp_path / "inference.py").write_text(
            "class SenseNovaDecisionModel:\n"
            "    def __init__(self, model_dir, device='auto', batch_token_budget=None):\n"
            "        self.args = (model_dir, device, batch_token_budget)\n",
            encoding="utf-8",
        )

        organ.charger_modele(tmp_path, "cuda:0", 64, chargement_direct_gpu=True)

        assert package.load_file is not original
        assert package.load_file.__name__ == "_load_file_direct"

    def test_charger_modele_leaves_the_loader_untouched_by_default(
        self, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
    ) -> None:
        calls: list[tuple[str, str]] = []
        package = self._paquet(monkeypatch, calls)
        original = package.load_file
        (tmp_path / "inference.py").write_text(
            "class SenseNovaDecisionModel:\n"
            "    def __init__(self, model_dir, device='auto', batch_token_budget=None):\n"
            "        self.args = (model_dir, device, batch_token_budget)\n",
            encoding="utf-8",
        )

        organ.charger_modele(tmp_path, "cuda:0", 64)

        assert package.load_file is original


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
        ], environ={}, loader=lambda *_, **__: FauxModel())

        aggregate = json.loads(output.read_text(encoding="utf-8"))
        assert code == 0
        assert aggregate["items"] == 1
        assert aggregate["results"][0]["response"]["answers"]["verdict"]["choice"] == "safe"
        assert aggregate["chargement_direct_gpu"] is False

    def test_incomplete_response_does_not_write_aggregate(self, monkeypatch: pytest.MonkeyPatch,
                                                          tmp_path: Path) -> None:
        request = _write_request(tmp_path / "request.json", _example_payload())
        output = tmp_path / "aggregate.json"
        monkeypatch.setitem(sys.modules, "torch", FauxTorch())

        code = organ.main([
            "--model-dir", str(tmp_path / "model"), "--input", str(request),
            "--device", "cpu", "--output", str(output),
        ], environ={}, loader=lambda *_, **__: FauxModel(response={"answers": {}}))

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
