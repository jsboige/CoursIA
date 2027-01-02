#!/usr/bin/env python3
"""Banc local minimal pour l'API native SenseNova-Decision.

Chaque fichier d'entree contient une requete JSON officielle (`state` et
`questions`). Le banc transmet cette requete sans transformation a
`SenseNovaDecisionModel.predict`, puis mesure le temps par item et le pic VRAM.
Il ne telecharge aucun poids et ne charge le modele qu'en mode execution.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import platform
import statistics
import sys
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Callable


class RequeteInvalide(ValueError):
    """Une requete ne respecte pas le contrat d'entree documente."""


#: Les formes de question du contrat officiel SenseNova-Decision.
#: `box` est la forme structuree ; `bbox` et `temporal_grounding` les formes
#: natives (requetes porteuses d'images ou de videos).
TYPES_QUESTION = ("choice", "score", "noul", "box", "bbox", "temporal_grounding")


def _valider_question(identifiant: str, question: Any) -> None:
    """Valide une question du contrat officiel (forme et bornes)."""
    if not isinstance(question, dict):
        raise RequeteInvalide(f"{identifiant}: la question doit etre un objet")
    kind = question.get("type")
    if kind not in TYPES_QUESTION:
        raise RequeteInvalide(
            f"{identifiant}: type de question inconnu ({kind!r}) ; "
            f"attendu: {', '.join(TYPES_QUESTION)}"
        )
    criteria = question.get("criteria")
    if kind == "choice":
        if not isinstance(criteria, dict) or not 1 <= len(criteria) <= 255:
            raise RequeteInvalide(
                f"{identifiant}: 'choice' exige un objet 'criteria' de 1 a 255 options"
            )
    elif kind == "score":
        if not isinstance(criteria, list) or not 1 <= len(criteria) <= 10:
            raise RequeteInvalide(
                f"{identifiant}: 'score' exige une liste 'criteria' de 1 a 10 niveaux"
            )
    elif kind == "noul":
        if criteria is not None and (
            not isinstance(criteria, dict) or set(criteria) - {"true", "false"}
        ):
            raise RequeteInvalide(
                f"{identifiant}: 'noul' n'accepte que les criteres 'true' et 'false'"
            )
    elif kind == "box":
        if "criteria" in question:
            raise RequeteInvalide(f"{identifiant}: 'box' n'accepte pas 'criteria'")
    elif kind == "bbox":
        if not isinstance(question.get("image"), int):
            raise RequeteInvalide(f"{identifiant}: 'bbox' exige un index 'image'")
    elif not isinstance(question.get("video"), int):
        raise RequeteInvalide(f"{identifiant}: 'temporal_grounding' exige un index 'video'")


def lire_requete(path: Path) -> dict[str, Any]:
    """Charge et valide une requete sans modifier son contenu.

    Le contrat est celui de l'API officielle : `state` (chaine) et `questions`,
    un **objet** non vide qui associe un identifiant a une question
    (`choice`, `score`, `noul`, `box`). Les requetes natives (images, videos)
    passent par le meme objet `questions`.
    """
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise RequeteInvalide(f"{path}: lecture JSON impossible: {exc}") from exc

    if not isinstance(payload, dict):
        raise RequeteInvalide(f"{path}: la racine JSON doit etre un objet")
    if not isinstance(payload.get("state"), str):
        raise RequeteInvalide(f"{path}: le champ 'state' doit etre une chaine")
    questions = payload.get("questions")
    if not isinstance(questions, dict) or not questions:
        raise RequeteInvalide(
            f"{path}: 'questions' doit etre un objet non vide (identifiant -> question)"
        )

    for identifiant, question in questions.items():
        if not isinstance(identifiant, str) or not identifiant.strip():
            raise RequeteInvalide(f"{path}: chaque identifiant de question doit etre un texte")
        _valider_question(f"{path}:{identifiant}", question)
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
    missing = [identifiant for identifiant in payload["questions"] if identifiant not in answer_ids]
    if missing:
        raise RuntimeError(f"{source}: reponse sans answers pour: {', '.join(missing)}")
    return response


def activer_chargement_direct_gpu(device: str) -> dict[str, Any]:
    """Force le chargement des poids directement sur la carte.

    Le chargeur de reference (`sensenova_decision.inference.load_model`)
    materialise **tout** le fichier `model.safetensors` en RAM hote (9,09 Go
    pour ce checkpoint) avant de le deplacer sur la carte. Sur un hote dont la
    porte RAM est ORANGE, ce lot-la est refuse : c'est la place restante qui
    decide de l'admission, pas la carte. Ce mode remplace le `load_file` du
    paquet par un equivalent qui ecrit chaque tenseur directement sur la carte ;
    l'hote ne porte plus qu'un tenseur a la fois.

    Le paquet expose `load_model` par un import **paresseux** : le sous-module
    `sensenova_decision.inference` n'existe dans `sys.modules` qu'au premier
    appel. Le patch l'importe donc lui-meme, puis remplace le global
    `load_file` que le chargeur de reference appelle.
    """
    if not device.startswith("cuda"):
        raise RuntimeError("le chargement direct GPU exige une cible cuda")
    module = sys.modules.get("sensenova_decision.inference")
    if module is None:
        try:
            module = importlib.import_module("sensenova_decision.inference")
        except ImportError as exc:
            raise RuntimeError(
                f"le paquet sensenova_decision n'est pas importable: {exc}"
            ) from exc
    original = getattr(module, "load_file", None)
    if original is None:
        raise RuntimeError("sensenova_decision.inference n'expose pas load_file")

    cible = device

    def _load_file_direct(*args: Any, **kwargs: Any) -> Any:
        kwargs["device"] = cible
        return original(*args, **kwargs)

    module.load_file = _load_file_direct
    return {"patched_module": "sensenova_decision.inference", "weights_device": cible}


def charger_modele(
    model_dir: Path,
    device: str,
    batch_token_budget: int | None,
    *,
    chargement_direct_gpu: bool = False,
) -> Any:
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
        if chargement_direct_gpu:
            # Le patch doit voir le paquet : il est resolu par le chemin du
            # modele, qui est encore sur `sys.path` a cet instant.
            activer_chargement_direct_gpu(device)
    except (ImportError, OSError) as exc:
        raise RuntimeError(f"import de l'entrypoint SenseNova impossible: {exc}") from exc
    finally:
        sys.path.remove(str(model_dir))
        sys.modules.pop(module_name, None)

    model_class = getattr(module, "SenseNovaDecisionModel", None)
    if model_class is None:
        raise RuntimeError(f"{entrypoint} n'expose pas SenseNovaDecisionModel")
    return model_class(str(model_dir), device=device, batch_token_budget=batch_token_budget)


def lire_gold(path: Path) -> dict[str, dict[str, Any]]:
    """Charge les reponses attendues, indexees par fichier de requete.

    Le gold ne touche jamais la requete envoyee au modele : il sert seulement
    a mesurer. Trois formes :
    - `{"type": "choice", "answer": "<libelle>"}` : exactitude ;
    - `{"type": "noul", "probability": 1.0}` : verite binaire (Brier, ECE) ;
    - `{"type": "score", "level": 3}` : niveau vrai d'une echelle ordonnee
      (index 0 du niveau le plus bas), mesure par erreur absolue, Brier
      normalise, exactitude du niveau modal et taux a un niveau pres.
    """
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise RequeteInvalide(f"{path}: lecture JSON impossible: {exc}") from exc
    if not isinstance(payload, dict):
        raise RequeteInvalide(f"{path}: le gold doit etre un objet (source -> attendu)")

    gold: dict[str, dict[str, Any]] = {}
    for source, attendu in payload.items():
        if not isinstance(source, str) or not isinstance(attendu, dict):
            raise RequeteInvalide(f"{path}: chaque entree du gold est (source -> objet)")
        kind = attendu.get("type")
        if kind == "choice":
            if not isinstance(attendu.get("answer"), str):
                raise RequeteInvalide(f"{path}:{source}: 'choice' exige 'answer'")
        elif kind == "noul":
            probability = attendu.get("probability")
            if not isinstance(probability, (int, float)) or not 0.0 <= float(probability) <= 1.0:
                raise RequeteInvalide(f"{path}:{source}: 'noul' exige 'probability' dans [0, 1]")
        elif kind == "score":
            level = attendu.get("level")
            if isinstance(level, bool) or not isinstance(level, int) or not 0 <= level <= 9:
                raise RequeteInvalide(
                    f"{path}:{source}: 'score' exige 'level' (entier de 0 a 9, index du niveau)"
                )
        else:
            raise RequeteInvalide(
                f"{path}:{source}: type de gold inconnu ({kind!r}) ; attendu: choice, noul"
            )
        gold[source] = attendu
        # La cle resolue permet de retrouver l'entree quel que soit le chemin
        # ecrit au lancement (absolu ou relatif).
        resolu = str(Path(source).resolve())
        if resolu != source:
            gold[resolu] = attendu
    return gold


def _reponse_de(answer: dict[str, Any], gold: dict[str, Any],
                niveaux: int | None = None) -> dict[str, Any] | None:
    """Extrait la reponse utile d'une question, ou ``None`` si elle est absente.

    Pour la forme `score`, le modele renvoie l'**esperance** de niveau
    (`score`, echelle 0..n-1) et la distribution par niveau
    (`probabilities`) ; le niveau modal en est l'argmax. `niveaux` est le
    nombre de niveaux de l'echelle, lu dans la requete : il normalise les
    mesures sur [0, 1].
    """
    if gold.get("type") == "choice":
        valeur = answer.get("choice")
        if not isinstance(valeur, str):
            return None
        return {"kind": "choice", "value": valeur, "expected": gold["answer"],
                "correct": valeur == gold["answer"]}
    if gold.get("type") == "score":
        valeur = answer.get("score")
        probabilities = answer.get("probabilities")
        if isinstance(valeur, bool) or not isinstance(valeur, (int, float)):
            return None
        if not isinstance(probabilities, dict) or not probabilities:
            return None
        if not isinstance(niveaux, int) or niveaux < 2:
            return None
        attendu = int(gold["level"])
        modal = max(probabilities, key=lambda cle: probabilities[cle])
        try:
            modal_level = int(modal)
        except (TypeError, ValueError):
            return None
        portee = float(niveaux - 1)
        return {"kind": "score", "value": float(valeur), "expected": float(attendu),
                "modal": modal_level, "correct": modal_level == attendu,
                "within_one": abs(modal_level - attendu) <= 1,
                "confidence": answer.get("confidence"), "levels": niveaux}
    probability = answer.get("noul")
    if not isinstance(probability, (int, float)):
        return None
    expected = float(gold["probability"])
    return {"kind": "noul", "value": float(probability), "expected": expected,
            "correct": None}


def mesurer_calibration(observations: list[dict[str, Any]]) -> dict[str, Any]:
    """Exactitude (choice), calibration (noul) et echelle ordonnee (score).

    Pour `score`, les mesures sont normalisees sur [0, 1] par la portee de
    l'echelle (`levels - 1`) : l'erreur absolue moyenne, le Brier, l'exactitude
    du niveau modal et le taux d'un niveau modal a un niveau pres du vrai.
    """
    choix = [item for item in observations if item["kind"] == "choice"]
    noul = [item for item in observations if item["kind"] == "noul"]
    notes = [item for item in observations if item["kind"] == "score"]

    exactitude = None
    if choix:
        exactitude = sum(1 for item in choix if item["correct"]) / len(choix)

    brier = None
    ece = None
    if noul:
        brier = sum((item["value"] - item["expected"]) ** 2 for item in noul) / len(noul)
        bins: list[list[dict[str, Any]]] = [[] for _ in range(10)]
        for item in noul:
            index = min(9, max(0, int(item["value"] * 10)))
            bins[index].append(item)
        total = len(noul)
        ece = 0.0
        for bucket in bins:
            if not bucket:
                continue
            confiance = sum(item["value"] for item in bucket) / len(bucket)
            verite = sum(item["expected"] for item in bucket) / len(bucket)
            ece += (len(bucket) / total) * abs(confiance - verite)

    score_mae = None
    score_brier = None
    score_top1 = None
    score_within_one = None
    score_confidence = None
    if notes:
        portees = [float(item["levels"] - 1) for item in notes]
        ecarts = [item["value"] - item["expected"] for item in notes]
        score_mae = sum(abs(ecart) for ecart in ecarts) / len(ecarts) / (
            sum(portees) / len(portees)
        )
        score_brier = sum(ecart ** 2 for ecart in ecarts) / len(ecarts) / (
            (sum(portees) / len(portees)) ** 2
        )
        score_top1 = sum(1 for item in notes if item["correct"]) / len(notes)
        score_within_one = sum(1 for item in notes if item["within_one"]) / len(notes)
        confiances = [
            float(item["confidence"]) for item in notes
            if isinstance(item.get("confidence"), (int, float))
        ]
        if confiances:
            score_confidence = sum(confiances) / len(confiances)

    return {
        "accuracy": exactitude,
        "choice_items": len(choix),
        "brier": brier,
        "ece": ece,
        "noul_items": len(noul),
        "score_items": len(notes),
        "score_mae": score_mae,
        "score_brier": score_brier,
        "score_top1": score_top1,
        "score_within_one": score_within_one,
        "score_confidence_mean": score_confidence,
    }


def empreinte_fichier(path: str) -> str | None:
    """sha256 du fichier de requete : l'ancre de falsifiabilite de l'agregat."""
    try:
        contenu = Path(path).read_bytes()
    except OSError:
        return None
    return hashlib.sha256(contenu).hexdigest()


def decrire_environnement(torch: Any, device: str) -> dict[str, Any]:
    """Ce qui a reellement fait la mesure (python, torch, carte)."""
    environnement: dict[str, Any] = {
        "python": platform.python_version(),
        "torch": getattr(torch, "__version__", None),
        "device": device,
    }
    if device.startswith("cuda"):
        try:
            proprietes = torch.cuda.get_device_properties(0)
            environnement["gpu"] = torch.cuda.get_device_name(0)
            environnement["vram_total_mib"] = proprietes.total_memory / (1024 * 1024)
        except Exception:  # noqa: BLE001 - l'environnement ne doit pas faire echouer le banc
            environnement["gpu"] = None
    return environnement


def synchroniser_cuda(torch: Any, device: str) -> None:
    if device.startswith("cuda"):
        torch.cuda.synchronize()


def mesurer_rss_hote_mib() -> int | None:
    """RSS observe du processus hote ; ``None`` si l'instrument est absent."""
    try:
        import psutil
    except ImportError:
        return None
    return psutil.Process().memory_info().rss / (1024 * 1024)


def executer_banc(
    model: Any,
    requetes: list[tuple[str, dict[str, Any]]],
    torch: Any,
    device: str,
    load_seconds: float,
    rss_apres_chargement_mib: int | None = None,
    gold: dict[str, dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Mesure les requetes injectees par le modele et retourne un agregat."""
    result_items: list[dict[str, Any]] = []
    rss_samples: list[int] = []
    observations: list[dict[str, Any]] = []
    run_started = time.perf_counter()
    for source, payload in requetes:
        synchroniser_cuda(torch, device)
        started = time.perf_counter()
        response = model.predict(payload)
        synchroniser_cuda(torch, device)
        elapsed = time.perf_counter() - started
        response = valider_reponse(payload, response, source)
        rss = mesurer_rss_hote_mib()
        if rss is not None:
            rss_samples.append(int(rss))
        if gold:
            attendu = gold.get(source)
            if attendu is None:
                attendu = gold.get(str(Path(source).resolve()))
            if attendu is not None:
                identifiant = next(iter(payload["questions"]))
                answer = response["answers"].get(identifiant)
                if isinstance(answer, dict):
                    question = payload["questions"][identifiant]
                    criteres = question.get("criteria")
                    niveaux = len(criteres) if isinstance(criteres, list) else None
                    mesure = _reponse_de(answer, attendu, niveaux)
                    if mesure is not None:
                        observations.append(mesure)
        result_items.append({
            "source": source,
            "source_sha256": empreinte_fichier(source),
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
    rss_candidates = list(rss_samples)
    if rss_apres_chargement_mib is not None:
        rss_candidates.append(int(rss_apres_chargement_mib))

    return {
        "model": "SenseNova-Decision",
        "device": device,
        "environnement": decrire_environnement(torch, device),
        "load_seconds": load_seconds,
        "evaluation_seconds": total_seconds,
        "items": len(result_items),
        "mean_item_seconds": statistics.mean(latencies),
        "median_item_seconds": statistics.median(latencies),
        "peak_vram_mib": peak_memory_mib,
        "host_peak_rss_mib": max(rss_candidates) if rss_candidates else None,
        "calibration": mesurer_calibration(observations),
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
    parser.add_argument("--gold", type=Path,
                        help=("JSON des reponses attendues, indexe par fichier de requete ; "
                              "alimente exactitude (choice), Brier/ECE (noul) et les "
                              "mesures d'echelle ordonnee (score)"))
    parser.add_argument("--chargement-direct-gpu", action="store_true",
                        help=("Ecrit les poids directement sur la carte au lieu de les "
                              "materialiser en RAM hote (lot admis sur un hote dont la "
                              "porte RAM est ORANGE)"))
    return parser


def main(
    argv: list[str] | None = None,
    *,
    environ: dict[str, str] | None = None,
    loader: Callable[..., Any] = charger_modele,
) -> int:
    args = construire_parser().parse_args(argv)
    environ = environ if environ is not None else __import__("os").environ

    if args.batch_token_budget is not None and args.batch_token_budget <= 0:
        print("--batch-token-budget doit etre strictement positif", file=sys.stderr)
        return 2
    try:
        verifier_configuration(args.device, environ)
        requetes = [(str(path), lire_requete(path)) for path in args.input]
        gold = lire_gold(args.gold) if args.gold else None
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
        model = loader(args.model_dir, args.device, args.batch_token_budget,
                       chargement_direct_gpu=args.chargement_direct_gpu)
        synchroniser_cuda(torch, args.device)
        load_seconds = time.perf_counter() - load_started
        rss_apres_chargement = mesurer_rss_hote_mib()
        aggregate = executer_banc(model, requetes, torch, args.device, load_seconds,
                                  rss_apres_chargement_mib=rss_apres_chargement, gold=gold)
        aggregate["chargement_direct_gpu"] = bool(args.chargement_direct_gpu)
        aggregate["genere_le"] = datetime.now(timezone.utc).isoformat()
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
