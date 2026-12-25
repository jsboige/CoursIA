#!/usr/bin/env python3
"""Banc local minimal pour l'API native SenseNova-Decision.

Chaque fichier d'entree contient une requete JSON officielle (`state` et
`questions`). Le banc transmet cette requete sans transformation a
`SenseNovaDecisionModel.predict`, puis mesure le temps par item et le pic VRAM.
Il ne telecharge aucun poids et ne charge le modele qu'en mode execution.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import statistics
import sys
import time
from pathlib import Path
from typing import Any, Callable


class RequeteInvalide(ValueError):
    """Une requete ne respecte pas le contrat d'entree documente."""


def lire_requete(path: Path) -> dict[str, Any]:
    """Charge et valide une requete sans modifier son contenu."""
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise RequeteInvalide(f"{path}: lecture JSON impossible: {exc}") from exc

    if not isinstance(payload, dict):
        raise RequeteInvalide(f"{path}: la racine JSON doit etre un objet")
    if not isinstance(payload.get("state"), str):
        raise RequeteInvalide(f"{path}: le champ 'state' doit etre une chaine")
    questions = payload.get("questions")
    if not isinstance(questions, list) or not questions:
        raise RequeteInvalide(f"{path}: 'questions' doit etre une liste non vide")

    ids: list[str] = []
    for question in questions:
        if not isinstance(question, dict) or not isinstance(question.get("id"), str):
            raise RequeteInvalide(f"{path}: chaque question doit avoir un id texte")
        ids.append(question["id"])
    if len(ids) != len(set(ids)):
        raise RequeteInvalide(f"{path}: les identifiants de question doivent etre uniques")
    return payload


def contient_images(value: Any) -> bool:
    """Detecte une cle `images` dans un payload, sans examiner les donnees."""
    if isinstance(value, dict):
        return any(
            (key == "images" and bool(child)) or contient_images(child)
            for key, child in value.items()
        )
    if isinstance(value, list):
        return any(contient_images(item) for item in value)
    return False


def valider_reponse(payload: dict[str, Any], response: Any, source: str) -> dict[str, Any]:
    """Refuse une reponse vide ou sans entree pour les questions mesurees."""
    if not isinstance(response, dict) or not isinstance(response.get("answers"), dict):
        raise RuntimeError(f"{source}: predict() n'a pas renvoye un objet 'answers'")
    answer_ids = response["answers"]
    missing = [question["id"] for question in payload["questions"] if question["id"] not in answer_ids]
    if missing:
        raise RuntimeError(f"{source}: reponse sans answers pour: {', '.join(missing)}")
    return response


def charger_modele(model_dir: Path, device: str, batch_token_budget: int | None) -> Any:
    """Importe l'entrypoint local SenseNova uniquement au vrai lancement."""
    entrypoint = model_dir / "inference.py"
    if not entrypoint.is_file():
        raise RuntimeError(f"entrypoint SenseNova introuvable: {entrypoint}")

    module_name = "_sensenova_decision_entrypoint"
    spec = importlib.util.spec_from_file_location(module_name, entrypoint)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"impossible de preparer l'import de {entrypoint}")

    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    sys.path.insert(0, str(model_dir))
    try:
        spec.loader.exec_module(module)
    except (ImportError, OSError) as exc:
        raise RuntimeError(f"import de l'entrypoint SenseNova impossible: {exc}") from exc
    finally:
        sys.path.remove(str(model_dir))
        sys.modules.pop(module_name, None)

    model_class = getattr(module, "SenseNovaDecisionModel", None)
    if model_class is None:
        raise RuntimeError(f"{entrypoint} n'expose pas SenseNovaDecisionModel")
    return model_class(str(model_dir), device=device, batch_token_budget=batch_token_budget)


def synchroniser_cuda(torch: Any, device: str) -> None:
    if device.startswith("cuda"):
        torch.cuda.synchronize()


def executer_banc(
    model: Any,
    requetes: list[tuple[str, dict[str, Any]]],
    torch: Any,
    device: str,
    load_seconds: float,
) -> dict[str, Any]:
    """Mesure les requetes injectees par le modele et retourne un agregat."""
    result_items: list[dict[str, Any]] = []
    run_started = time.perf_counter()
    for source, payload in requetes:
        synchroniser_cuda(torch, device)
        started = time.perf_counter()
        response = model.predict(payload)
        synchroniser_cuda(torch, device)
        elapsed = time.perf_counter() - started
        response = valider_reponse(payload, response, source)
        result_items.append({
            "source": source,
            "question_count": len(payload["questions"]),
            "image_bearing": contient_images(payload),
            "latency_seconds": elapsed,
            "response": response,
        })

    total_seconds = time.perf_counter() - run_started
    latencies = [item["latency_seconds"] for item in result_items]
    peak_memory_mib = None
    if device.startswith("cuda"):
        peak_memory_mib = torch.cuda.max_memory_allocated() / (1024 * 1024)

    return {
        "model": "SenseNova-Decision",
        "device": device,
        "load_seconds": load_seconds,
        "evaluation_seconds": total_seconds,
        "items": len(result_items),
        "mean_item_seconds": statistics.mean(latencies),
        "median_item_seconds": statistics.median(latencies),
        "peak_vram_mib": peak_memory_mib,
        "results": result_items,
    }


def verifier_configuration(device: str, environ: dict[str, str]) -> None:
    """Impose le routage GPU 2 du siege avant tout chargement de poids."""
    if not device.startswith("cuda"):
        return
    if environ.get("CUDA_DEVICE_ORDER") != "PCI_BUS_ID":
        raise RuntimeError("CUDA_DEVICE_ORDER=PCI_BUS_ID est obligatoire pour le GPU")
    if environ.get("CUDA_VISIBLE_DEVICES") != "2":
        raise RuntimeError("CUDA_VISIBLE_DEVICES=2 est obligatoire pour le GPU de cette lane")


def construire_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model-dir", type=Path, required=True)
    parser.add_argument("--input", type=Path, action="append", required=True,
                        help="Requete JSON; repetable, une requete par item mesure")
    parser.add_argument("--device", default="cuda:0", choices=("cpu", "cuda:0"))
    parser.add_argument("--batch-token-budget", type=int)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--dry-run", action="store_true",
                        help="Valide et resume les requetes sans charger de modele")
    return parser


def main(
    argv: list[str] | None = None,
    *,
    environ: dict[str, str] | None = None,
    loader: Callable[[Path, str, int | None], Any] = charger_modele,
) -> int:
    args = construire_parser().parse_args(argv)
    environ = environ if environ is not None else __import__("os").environ

    if args.batch_token_budget is not None and args.batch_token_budget <= 0:
        print("--batch-token-budget doit etre strictement positif", file=sys.stderr)
        return 2
    try:
        verifier_configuration(args.device, environ)
        requetes = [(str(path), lire_requete(path)) for path in args.input]
    except (RequeteInvalide, RuntimeError) as exc:
        print(str(exc), file=sys.stderr)
        return 2

    if args.dry_run:
        print(json.dumps({
            "validated_requests": len(requetes),
            "question_count": sum(len(payload["questions"]) for _, payload in requetes),
            "image_bearing_requests": sum(contient_images(payload) for _, payload in requetes),
            "model_loaded": False,
        }, ensure_ascii=False, indent=2))
        return 0

    try:
        import torch
    except ImportError as exc:
        print(f"torch est introuvable dans l'environnement: {exc}", file=sys.stderr)
        return 2

    if args.device.startswith("cuda") and not torch.cuda.is_available():
        print("CUDA indisponible; aucun modele charge", file=sys.stderr)
        return 2

    try:
        if args.device.startswith("cuda"):
            torch.cuda.reset_peak_memory_stats()
        load_started = time.perf_counter()
        model = loader(args.model_dir, args.device, args.batch_token_budget)
        synchroniser_cuda(torch, args.device)
        load_seconds = time.perf_counter() - load_started
        aggregate = executer_banc(model, requetes, torch, args.device, load_seconds)
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(
            json.dumps(aggregate, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )
    except (OSError, RuntimeError, TypeError, ValueError) as exc:
        print(f"Echec du banc: {exc}", file=sys.stderr)
        return 3

    print(json.dumps({key: value for key, value in aggregate.items() if key != "results"},
                     ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
