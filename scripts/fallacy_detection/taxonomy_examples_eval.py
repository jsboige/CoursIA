#!/usr/bin/env python3
"""Détection de sophismes « hors invite » sur les exemples de la taxonomie (#10355).

Le modèle reçoit un texte et choisit entre les sept familles et « Aucun sophisme ».
Les exemples de la taxonomie ne figurent pas dans l'invite ; ce sont des illustrations
de concepts connus, pas un corpus naturel.

Les exemples sont tous des sophismes : leur rappel seul ne mesure rien (répondre
toujours « sophisme » donne 100 %). La même invite est donc posée aux deux bras du lot
apparié (FR). Son bras négatif est une étiquette de construction, non une preuve
indépendante d'absence de tout sophisme : son taux de signalement est un proxy.

Les réponses brutes vont dans un checkpoint hors dépôt, qui permet la reprise. Le
rapport porte les agrégats et les prédictions codées sur un caractère, ce qui permet de
recalculer les taux. La clé est lue dans ``VLLM_API_KEY_MEDIUM``. Une coupure réseau
pendant une relecture d'identité attend que le hub revienne ; un appel sans réponse est
compté et jamais écrit, et un relancement reprend au checkpoint.

Usage::

    python scripts/fallacy_detection/taxonomy_examples_eval.py \
        --checkpoint <hors dépôt>/taxonomy_examples_checkpoint.jsonl \
        --report <dossier>/taxonomy_examples_report.json
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import http.client
import json
import math
import random
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from fallacy_detection.branch_detection_verdict import macro_f1  # noqa: E402
from fallacy_detection.generate_teacher_corpus import DEFAULT_MODEL, HubTeacher  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
TAXONOMY = ROOT / "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/data/argumentum_fallacies_taxonomy.csv"
TEACHER = ROOT / "MyIA.AI.Notebooks/GenAI/FallacyDetection/data/teacher"
CORPUS = TEACHER / "val_fr.jsonl"
PAIRED = TEACHER / "paired_scenario_corpus.jsonl"

NONE = "none"
PROTOCOL = 6
EXPECTED_WEIGHTS = "GuilhermeCBR/Muse-Glimmer-1.5-30B-INT4-vLLM"
EXPECTED_REVISION = "27363bc1cb8edc7c5d9714588c00487a20b4c7c3"
DRAWS = 2000
MAX_FAILURES = 50
# Relecture d'identité : une coupure réseau attend que le hub revienne, bornée.
IDENTITY_ATTEMPTS = 8
IDENTITY_BACKOFF = 15.0
IDENTITY_BACKOFF_MAX = 120.0
IDENTITY_SLEEP = time.sleep
INSTRUCTIONS = {
    "fr": ("Le texte placé après la liste contient-il un sophisme ? Si oui, réponds par la "
           "lettre de sa famille ; sinon, par la lettre de « Aucun sophisme ». "
           "Réponds uniquement par la lettre."),
    "en": ("Does the text after the list contain a fallacy? If so, reply with the letter of "
           "its family; if not, with the letter of \"No fallacy\". Reply with the letter only."),
}
NONE_TITLES = {"fr": "Aucun sophisme", "en": "No fallacy"}

Key = tuple[str, str, str]


def digest(path: Path) -> str:
    """Empreinte indépendante des fins de ligne du checkout (autocrlf)."""
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def read_jsonl(path: Path) -> list[dict]:
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def item_key(item: dict) -> Key:
    return item["set"], item["id"], item["lang"]


def load_examples(path: Path) -> tuple[list[dict], dict[str, dict[str, str]]]:
    with path.open(encoding="utf-8-sig", newline="") as handle:
        rows = list(csv.DictReader(handle))
    families = {r["Family"]: {"fr": r["Famille"].strip(), "en": r["Family"].strip(),
                              "desc_fr": r["desc_fr"].strip(), "desc_en": r["desc_en"].strip()}
                for r in rows if r["depth"] == "1"}
    if len(families) != 7:
        raise ValueError(f"Sept familles attendues, trouvé : {len(families)}")
    examples = []
    for row in rows:
        if row["Family"] not in families:
            continue
        for lang in ("fr", "en"):
            text = row[f"example_{lang}"].strip()
            if text:
                examples.append({"set": "taxonomy", "id": row["PK"], "lang": lang,
                                 "family": row["Family"], "text": text,
                                 "depth": int(row["depth"])})
    return examples, families


def load_paired(path: Path, families: dict) -> list[dict]:
    """Deux bras par paire ; NONE pour le négatif est une hypothèse, non une vérité vérifiée."""
    by_title = {titles[lang]: key for key, titles in families.items() for lang in ("fr", "en")}
    items, arms = [], Counter()
    for row in read_jsonl(path):
        arm, pair = row["arm"], row["pair_group_id"]
        if arm not in ("with_fallacy", "without_fallacy") or row["has_fallacy"] != (arm == "with_fallacy"):
            raise ValueError(f"Bras incohérent dans le lot apparié : {pair}")
        arms[pair, arm] += 1
        items.append({"set": "paired", "id": f"{pair}:{arm}", "lang": row["lang"], "pair": pair,
                      "arm": arm, "text": row["text"],
                      "family": by_title[row["family"]] if arm == "with_fallacy" else NONE})
    pairs = {item["pair"] for item in items}
    if not pairs or any(arms[p, a] != 1 for p in pairs for a in ("with_fallacy", "without_fallacy")):
        raise ValueError("Chaque paire doit porter exactement un bras avec et un bras sans")
    return items


def make_prompt(item: dict, families: dict, seed: int,
                definitions: bool = False) -> tuple[str, list[str]]:
    """Même invite pour les deux jeux ; les deux bras d'une paire partagent l'ordre."""
    lang = item["lang"]
    labels = sorted(families) + [NONE]
    random.Random(f"{seed}:{item.get('pair') or item['id']}:{lang}").shuffle(labels)
    choices = "\n".join(
        f"{chr(65 + i)}. {NONE_TITLES[lang] if label == NONE else families[label][lang]}"
        + (f" — {families[label][f'desc_{lang}']}" if definitions and label != NONE else "")
        for i, label in enumerate(labels))
    return f"{INSTRUCTIONS[lang]}\n{choices}\n\n{item['text']}\n", labels


def parse_choice(text: str, labels: list[str]) -> str | None:
    """Une lettre seule ; toute autre réponse est non interprétable."""
    match = re.fullmatch(r"\s*([A-Ha-h])[.)]?\s*", text)
    if not match:
        return None
    index = ord(match.group(1).upper()) - 65
    return labels[index] if index < len(labels) else None


def normalise(text: str) -> str:
    text = unicodedata.normalize("NFKC", text).replace("\u2019", "'")
    return " ".join(text.casefold().split())


def overlap(examples: list[dict], corpus: list[dict]) -> dict:
    """Recherche chaque exemple entier dans les textes du corpus maître."""
    texts = [normalise(str(row.get("text", ""))) for row in corpus]
    hits = [{"id": item["id"], "lang": item["lang"]} for item in examples
            if any(normalise(item["text"]) in text for text in texts)]
    by_lang = Counter(hit["lang"] for hit in hits)
    return {"matched_examples": len(hits), "examined_examples": len(examples),
            "matched_by_lang": {lang: by_lang[lang] for lang in ("fr", "en")},
            "corpus_rows": len(texts),
            "corpus_languages": sorted({str(row.get("lang", "?")) for row in corpus}),
            "method": "exemple entier en sous-chaîne d'un texte du corpus (NFKC, casse, espaces)",
            "matches": hits}


def duplicates(examples: list[dict], lang: str) -> dict:
    """Textes identiques portés par plusieurs nœuds, avec des familles différentes."""
    groups: dict[str, Counter] = {}
    for item in examples:
        if item["lang"] == lang:
            groups.setdefault(normalise(item["text"]), Counter())[item["family"]] += 1
    total = sum(sum(group.values()) for group in groups.values())
    conflicting = [group for group in groups.values() if len(group) > 1]
    return {"examples": total, "distinct_texts": len(groups),
            "texts_with_conflicting_families": len(conflicting),
            "examples_in_conflict": sum(sum(group.values()) for group in conflicting),
            "accuracy_ceiling_for_text_only_classifier":
                sum(max(group.values()) for group in groups.values()) / total if total else None}


def confidence(values: list[float], seed: int, draws: int = DRAWS) -> list[float]:
    """Intervalle bootstrap percentile à 95 % de la moyenne."""
    if not values:
        return []
    rng = random.Random(seed)
    means = sorted(sum(rng.choices(values, k=len(values))) / len(values) for _ in range(draws))
    return [means[int(0.025 * draws)], means[min(draws - 1, int(0.975 * draws))]]


def wilson(successes: int, total: int) -> list[float]:
    """Intervalle de Wilson : reste informatif quand le bootstrap dégénère en 0 ou 1."""
    if not total:
        return []
    z = 1.959963984540054
    p, denom = successes / total, 1 + z * z / total
    centre = (p + z * z / (2 * total)) / denom
    half = z * math.sqrt(p * (1 - p) / total + z * z / (4 * total * total)) / denom
    return [max(0.0, centre - half), min(1.0, centre + half)]


def rate(flags: list[bool], seed: int) -> dict:
    values = [float(flag) for flag in flags]
    successes = sum(flags)
    return {"n": len(values), "k": successes,
            "value": successes / len(values) if values else None,
            "ci95": confidence(values, seed), "ci95_wilson": wilson(successes, len(values))}


def macro_f1_interval(pairs: list[tuple[str, str]], labels: list[str], seed: int,
                      draws: int = DRAWS) -> list[float]:
    """Bootstrap stratifié par famille réelle ; supports par famille fixés."""
    groups = {label: [pair for pair in pairs if pair[0] == label] for label in labels}
    if not labels or any(not group for group in groups.values()):
        return []
    rng = random.Random(seed)
    scores = []
    for _ in range(draws):
        sample = [pair for group in groups.values() for pair in rng.choices(group, k=len(group))]
        _, per_class = macro_f1([truth for truth, _ in sample],
                                [prediction for _, prediction in sample])
        scores.append(sum(per_class.get(label, 0.0) for label in labels) / len(labels))
    scores.sort()
    return [scores[int(0.025 * draws)], scores[min(draws - 1, int(0.975 * draws))]]


def detected(record: dict) -> bool:
    """Le modèle a désigné une famille (une réponse illisible ne détecte rien)."""
    return record["prediction"] not in (None, NONE)


def depth_metrics(subset: list[dict], done: list[tuple[dict, dict]], seed: int,
                  by_text: dict[str, set[str]] | None = None) -> dict:
    """Agrège signalement et exactitude par profondeur des exemples mesurés.

    ``by_text`` est la table texte normalisé -> familles portant ce texte sur
    toute la langue, celle de l'exactitude « texte partagé » globale : un
    exemple placé à plusieurs profondeurs accepte donc la famille de l'autre
    profondeur. Sans table fournie, elle est construite sur ``subset`` entier.
    """
    if by_text is None:
        by_text = {}
        for item in subset:
            by_text.setdefault(normalise(item["text"]), set()).add(item["family"])
    by_depth = {}
    for depth in sorted({x["depth"] for x in subset}):
        rows = [(x, r) for x, r in done if x["depth"] == depth]
        by_depth[str(depth)] = {
            "n": len(rows),
            "detection_recall": rate([detected(r) for _, r in rows], seed),
            "family_accuracy": rate([r["prediction"] == x["family"] for x, r in rows], seed),
            "family_accuracy_text_aware": rate([
                r["prediction"] in by_text[normalise(x["text"])] for x, r in rows], seed),
        }
    return by_depth


def taxonomy_metrics(examples: list[dict], records: dict, families: dict, lang: str,
                     seed: int) -> dict:
    subset = [x for x in examples if x["set"] == "taxonomy" and x["lang"] == lang]
    done = [(x, records[item_key(x)]) for x in subset if item_key(x) in records]
    by_text: dict[str, set[str]] = {}
    for item in subset:
        by_text.setdefault(normalise(item["text"]), set()).add(item["family"])
    counts = Counter(x["family"] for x in subset)
    per_family = {}
    for family in sorted(families):
        pairs = [r for x, r in done if x["family"] == family]
        per_family[family] = {
            "expected": counts[family],
            "detection_recall": rate([detected(r) for r in pairs], seed),
            "family_accuracy": rate([r["prediction"] == family for r in pairs], seed)}
    truth = [x["family"] for x, _ in done]
    predicted = [r["prediction"] or "unparseable" for _, r in done]
    complete = bool(subset) and len(done) == len(subset)
    macro_available = complete and bool(families) and all(counts[f] for f in families)
    per_class = macro_f1(truth, predicted)[1] if macro_available else {}
    total, options = len(subset), len(families) + 1
    share = max(counts.values()) / total if total else 0.0
    return {
        "expected": total, "completed": len(done),
        "unparseable": sum(r["prediction"] is None for _, r in done),
        "answered_no_fallacy": sum(r["prediction"] == NONE for _, r in done),
        "detection_recall": rate([detected(r) for _, r in done], seed),
        "family_accuracy": rate([r["prediction"] == x["family"] for x, r in done], seed),
        "family_accuracy_text_aware": rate([
            r["prediction"] in by_text[normalise(x["text"])] for x, r in done], seed),
        "by_depth": depth_metrics(subset, done, seed, by_text),
        "macro_f1": (sum(per_class.get(f, 0.0) for f in families) / len(families)
                     if macro_available else None),
        "macro_f1_ci95_stratified": (macro_f1_interval(list(zip(truth, predicted)),
                                                       sorted(families), seed) if macro_available else []),
        "baselines": {
            "majority_family": counts.most_common(1)[0][0] if counts else None,
            "majority_family_accuracy": share,
            "majority_macro_f1": 2 * share / (1 + share) / len(families),
            "chance_family_accuracy": 1 / options,
            "chance_macro_f1": sum(2 * (counts[f] / total) / options / (counts[f] / total + 1 / options)
                                   for f in families if counts[f]) / len(families) if total else None,
            "chance_detection_recall": (options - 1) / options,
            "always_fallacy_detection_recall": 1.0},
        "families": per_family,
    }


def mcnemar_p(only_first: int, only_second: int) -> float:
    """Test exact bilatéral sur les paires discordantes."""
    total = only_first + only_second
    tail = sum(math.comb(total, k) for k in range(min(only_first, only_second) + 1))
    return min(1.0, 2 * tail / 2 ** total) if total else 1.0


def paired_metrics(items: list[dict], records: dict, seed: int) -> dict:
    pairs: dict[str, dict[str, tuple[dict, dict]]] = {}
    expected = {item["pair"] for item in items if item["set"] == "paired"}
    for item in items:
        if item["set"] == "paired" and item_key(item) in records:
            pairs.setdefault(item["pair"], {})[item["arm"]] = (item, records[item_key(item)])
    done = [pairs[pair] for pair in sorted(pairs) if len(pairs[pair]) == 2]
    hits = [detected(p["with_fallacy"][1]) for p in done]
    # Une réponse illisible compte comme signalement sur le bras étiqueté négatif.
    alarms = [p["without_fallacy"][1]["prediction"] != NONE for p in done]
    family = [p["with_fallacy"][1]["prediction"] == p["with_fallacy"][0]["family"] for p in done]
    gaps = [float(hit) - float(alarm) for hit, alarm in zip(hits, alarms)]
    hit_only = sum(hit and not alarm for hit, alarm in zip(hits, alarms))
    alarm_only = sum(alarm and not hit for hit, alarm in zip(hits, alarms))
    gap = sum(gaps) / len(gaps) if gaps else None
    return {
        "pairs_expected": len(expected), "pairs_completed": len(done),
        "label_limitation": ("Le bras négatif rejette le sophisme cible selon un vote du modèle ; "
                             "l'absence de tout sophisme et son attribution ne sont pas vérifiées. "
                             "Fausse alarme et accuracy équilibrée sont conditionnelles à cette étiquette."),
        "unparseable": sum(arm[1]["prediction"] is None for p in done for arm in p.values()),
        "recall_with_fallacy": rate(hits, seed),
        "false_alarm_rate_sound": rate(alarms, seed),
        "family_accuracy_with_fallacy": rate(family, seed),
        "recall_minus_false_alarm": {"value": gap, "ci95_paired_bootstrap": confidence(gaps, seed)},
        "balanced_accuracy": None if gap is None else (gap + 1) / 2,
        "discordant_pairs": {"alarm_on_fallacy_only": hit_only, "alarm_on_sound_only": alarm_only,
                             "mcnemar_exact_p": mcnemar_p(hit_only, alarm_only)},
        "baselines": {"always_fallacy": {"recall": 1.0, "false_alarm_rate": 1.0},
                      "uniform_over_options": {"recall": 7 / 8, "false_alarm_rate": 7 / 8}},
    }


def encode_predictions(items: list[dict], records: dict, families: dict) -> dict:
    """Un caractère par item, dans l'ordre des fichiers sources."""
    codes = {label: str(i) for i, label in enumerate(sorted(families))}
    codes.update({NONE: "n", None: "?"})
    vectors: dict[str, str] = {}
    for item in items:
        record = records.get(item_key(item))
        name = f"{item['set']}_{item['lang']}"
        vectors[name] = vectors.get(name, "") + ("-" if record is None else codes[record["prediction"]])
    return {"legend": {**{str(i): label for i, label in enumerate(sorted(families))},
                       "n": "aucun sophisme", "?": "réponse illisible", "-": "non mesuré"},
            "vectors": vectors}


def report(items: list[dict], records: dict, families: dict, corpus: list[dict],
           seed: int) -> dict:
    taxonomy = [x for x in items if x["set"] == "taxonomy"]
    return {
        "title": "Détection de sophismes hors invite : exemples de la taxonomie",
        "scope": "hors invite : les exemples ne figurent pas dans l'invite",
        "beats_verdict": None,
        "beats_verdict_reason": ("aucun verdict BEATS : le rappel seul ne discrimine pas, et la mesure "
                                 "n'a ni référence apprise sur le même corpus ni réplication"),
        "instructions": INSTRUCTIONS,
        "taxonomy": {lang: taxonomy_metrics(items, records, families, lang, seed)
                     for lang in ("fr", "en")},
        "paired_fr": paired_metrics(items, records, seed),
        "example_overlap": overlap(taxonomy, corpus),
        "duplicate_examples": {lang: duplicates(taxonomy, lang) for lang in ("fr", "en")},
        "calls": {"expected": len(items), "answered": len(records),
                  "missing": len(items) - len(records),
                  "unparseable": sum(r["prediction"] is None for r in records.values())},
        "predictions": encode_predictions(items, records, families),
        "complete": len(records) == len(items),
    }


def show(measure: dict) -> str:
    if measure["value"] is None:
        return "non mesuré"
    low, high = measure["ci95"]
    text = f"{measure['value']:.3f} [{low:.3f} ; {high:.3f}]"
    if low == high:
        text += " (Wilson [{:.3f} ; {:.3f}])".format(*measure["ci95_wilson"])
    return text


def render_markdown(result: dict, families: dict) -> str:
    """Rendu lisible ; chaque valeur est lue du rapport."""
    model, paired, calls = result["model"], result["paired_fr"], result["calls"]
    gap = paired["recall_minus_false_alarm"]
    discordant = paired["discordant_pairs"]
    lines = [
        f"# {result['title']}", "",
        "Le modèle choisit entre les sept familles de la taxonomie et « Aucun sophisme ».",
        "Les exemples ne figurent pas dans l'invite (« hors invite »). Ce sont des illustrations",
        "de concepts connus : aucune hypothèse de distribution n'est testée ici.", "",
        f"- modèle demandé : `{model['requested']}` (défaut des scripts voisins)",
        f"- poids déclarés pour ce nom : `{model['served_weights']}` (champ `root` de `/v1/models`)",
        f"- alias déclarés sur cette racine : {', '.join(model['announced_aliases']) or 'non relevés'} ; "
        f"alias renvoyés : {', '.join(model['response_aliases']) or 'non relevés'}",
        f"- variante d'invite : `{result['provenance'].get('prompt_variant', 'titles')}`",
        f"- température 0, désactivation de réflexion demandée mais non garantie, graine {result['provenance']['seed']} ; "
        f"mesure du {', '.join(result['measured_on']) or 'non daté'}",
        f"- appels : {calls['answered']}/{calls['expected']} répondus, {calls['missing']} manquants, "
        f"{calls['unparseable']} réponses illisibles", "",
        "## Rappel et signalement, à lire ensemble", "",
        "Le signalement est la part des exemples où le modèle nomme une famille ; ce n'est pas",
        "le rappel du modèle seul. Les tableaux par profondeur vont du plus général au plus spécifique ;",
        "ils publient côte à côte famille exacte stricte et famille exacte acceptant toute famille",
        "portée par le même texte. La colonne de droite mesure les signalements sur le bras étiqueté négatif.",
        paired["label_limitation"], "",
        "| Langue | Rappel, exemples de la taxonomie | Signalement, bras négatif apparié |",
        "|---|---|---|",
    ]
    for lang in ("fr", "en"):
        measure = result["taxonomy"][lang]["detection_recall"]
        sound = (show(paired["false_alarm_rate_sound"]) + f" (n = {paired['false_alarm_rate_sound']['n']})"
                 if lang == "fr" else "aucun bras négatif apparié en anglais")
        lines.append(f"| {lang.upper()} | {show(measure)} (n = {measure['n']}) | {sound} |")
    lines += [
        "", "Intervalles : bootstrap percentile à 95 %, 2000 tirages. Références de détection :",
        "répondre toujours « sophisme » donne 1,000 / 1,000 ; tirer au hasard parmi les huit",
        "options donne 0,875 / 0,875.", "",
        f"## Lot apparié FR ({paired['pairs_completed']}/{paired['pairs_expected']} paires)", "",
        "Même scénario et même locuteur, bras étiquetés positif et négatif.", "",
        "| Mesure | Valeur |", "|---|---|",
        f"| Rappel, bras étiqueté positif | {show(paired['recall_with_fallacy'])} |",
        f"| Signalement, bras étiqueté négatif | {show(paired['false_alarm_rate_sound'])} |",
        f"| Famille exacte, bras étiqueté positif | {show(paired['family_accuracy_with_fallacy'])} |",
    ]
    if gap["value"] is not None:
        low, high = gap["ci95_paired_bootstrap"]
        lines += [f"| Rappel moins signalement négatif (bootstrap apparié) | {gap['value']:.3f} "
                  f"[{low:.3f} ; {high:.3f}] |",
                  f"| Accuracy équilibrée conditionnelle (hasard 0,500) | {paired['balanced_accuracy']:.3f} |",
                  f"| Paires discordantes (positif seul / négatif seul) | "
                  f"{discordant['alarm_on_fallacy_only']} / {discordant['alarm_on_sound_only']} |",
                  f"| McNemar exact, p | {discordant['mcnemar_exact_p']:.2g} |"]
    lines += ["", "## Famille exacte sur les exemples de la taxonomie", "",
              "| Langue | Famille exacte | Macro-F1 (bootstrap stratifié) | Majoritaire : accuracy / macro-F1 "
              "| Hasard : accuracy / macro-F1 |", "|---|---|---|---|---|"]
    for lang in ("fr", "en"):
        data = result["taxonomy"][lang]
        lines += ["", f"### Par profondeur, {lang.upper()}", "",
                  "| Profondeur | n | Signalement | Famille exacte (stricte) | "
                  "Famille exacte (texte partagé) |", "|---:|---:|---|---|---|"]
        for depth, measures in data["by_depth"].items():
            lines.append(f"| {depth} | {measures['n']} | {show(measures['detection_recall'])} | "
                         f"{show(measures['family_accuracy'])} | "
                         f"{show(measures['family_accuracy_text_aware'])} |")
        base = data["baselines"]
        interval = data["macro_f1_ci95_stratified"]
        score = (f"{data['macro_f1']:.3f} [{interval[0]:.3f} ; {interval[1]:.3f}]"
                 if data["macro_f1"] is not None else "non mesurée (données incomplètes ou famille absente)")
        if data['expected']:
            majority = f"{base['majority_family_accuracy']:.3f} / {base['majority_macro_f1']:.3f}"
            chance = f"{base['chance_family_accuracy']:.3f} / {base['chance_macro_f1']:.3f}"
        else:
            majority = chance = "non mesurable (aucun exemple)"
        lines.append(f"| {lang.upper()} | {show(data['family_accuracy'])} | {score} | "
                     f"{majority} | {chance} |")
    for lang in ("fr", "en"):
        lines += ["", f"## Par famille, {lang.upper()}", "",
                  "| Famille | n mesuré / attendu | Rappel de détection | Famille exacte |", "|---|---:|---|---|"]
        for family, data in result["taxonomy"][lang]["families"].items():
            lines.append(f"| {families[family]['fr']} | {data['detection_recall']['n']} / {data['expected']} | "
                         f"{show(data['detection_recall'])} | {show(data['family_accuracy'])} |")
    hits = result["example_overlap"]
    lines += [
        "", "## Recouvrement avec le corpus maître", "",
        f"`example_overlap` : {hits['matched_examples']} exemple(s) sur {hits['examined_examples']} "
        f"retrouvé(s) dans les {hits['corpus_rows']} textes du corpus maître (FR "
        f"{hits['matched_by_lang']['fr']}, EN {hits['matched_by_lang']['en']}). "
        f"Langues du corpus : {', '.join(hits['corpus_languages'])}.",
        f"Méthode : {hits['method']}. Elle ne détecte pas une paraphrase.", "",
        "## Limites", "",
        "- L'identité repose sur les métadonnées déclarées par le serveur : elle ne vérifie pas",
        "  indépendamment les poids chargés, ni un changement temporaire entre les contrôles.",
        "- Aucun verdict BEATS : le rappel seul ne discrimine pas, et la mesure n'a ni référence",
        "  apprise sur le même corpus ni réplication.",
        "- Le rappel des exemples et le signalement du bras négatif viennent de deux genres de",
        "  textes différents ; la comparaison à genre constant est celle du lot apparié.",
        "- Le lot apparié a été généré et filtré par le modèle enseignant du dépôt (bras positif",
        "  reconnu à l'aller-retour, bras négatif retenu si la cible n'est pas reclassée) :",
        "  aucun contrôle indépendant n'établit l'absence d'autres sophismes ou leur auteur.",
        "- Les textes négatifs suivent une consigne unique (défense loyale, limites reconnues) : un",
        "  indice de style peut suffire à les reconnaître.",
    ]
    for lang in ("fr", "en"):
        twin = result["duplicate_examples"][lang]
        ceiling = twin['accuracy_ceiling_for_text_only_classifier']
        ceiling_text = f"{ceiling:.3f}" if ceiling is not None else "non mesurable (aucun exemple)"
        lines.append(f"- {lang.upper()} : {twin['texts_with_conflicting_families']} texte(s) portés par "
                     f"plusieurs familles ({twin['examples_in_conflict']} exemples) ; un classifieur qui "
                     f"ne voit que le texte plafonne à {ceiling_text}.")
    lines += [
        "", "## Rejeu", "",
        "Le rapport JSON voisin porte une prédiction par item (`predictions`, un caractère, dans",
        "l'ordre des fichiers sources) et les empreintes SHA-256 des trois entrées (fins de ligne",
        "LF). Les réponses brutes restent dans un checkpoint hors dépôt.", "",
    ]
    return "\n".join(lines)


def validate_identity(identity: dict, requested: str, actual: str) -> None:
    """Vérifie l'identité déclarée et l'appartenance des deux alias à la même racine."""
    if not isinstance(identity, dict):
        raise ValueError("Identité du modèle absente")
    root = identity.get("root")
    match = re.fullmatch(r".*/models--([^/]+)--([^/]+)/snapshots/([0-9a-f]{40})/?", root or "")
    if (not match or f"{match[1]}/{match[2]}" != EXPECTED_WEIGHTS
            or match[3] != EXPECTED_REVISION
            or identity.get("weights") != EXPECTED_WEIGHTS
            or identity.get("revision") != EXPECTED_REVISION):
        raise ValueError("Racine ou révision du modèle absente ou divergente")
    aliases = identity.get("aliases")
    if not isinstance(aliases, list) or requested not in aliases or actual not in aliases:
        raise ValueError("Modèle de réponse divergent ou absent des alias de la racine attendue")


def served_identity(teacher: object) -> dict:
    """Lit /models et conserve uniquement les alias qui annoncent exactement le même root."""
    request = urllib.request.Request(teacher.url.replace("/chat/completions", "/models"),
                                     headers={"Authorization": f"Bearer {teacher.api_key}"})
    with urllib.request.urlopen(request, timeout=30) as response:
        models = json.load(response)["data"]
    ids = [row.get("id") for row in models]
    if len(ids) != len(set(ids)):
        raise ValueError("Alias dupliqué dans /models")
    root = next((row.get("root") for row in models if row.get("id") == teacher.model), None)
    identity = {"root": root, "weights": EXPECTED_WEIGHTS, "revision": EXPECTED_REVISION,
                "aliases": sorted(row["id"] for row in models
                                  if root and row.get("root") == root and isinstance(row.get("id"), str))}
    validate_identity(identity, teacher.model, teacher.model)
    return identity


def transient(exc: BaseException) -> bool:
    """Vrai pour une coupure qui peut se refermer seule (réseau, passerelle) ; faux pour tout le reste."""
    if isinstance(exc, urllib.error.HTTPError):
        return exc.code >= 500 or exc.code == 429
    return isinstance(exc, (urllib.error.URLError, OSError, http.client.HTTPException,
                            json.JSONDecodeError))


def reread_identity(teacher: object, stage: str) -> dict:
    """Relit l'identité servie ; une coupure attend le hub, une identité divergente arrête aussitôt."""
    delay = IDENTITY_BACKOFF
    for attempt in range(1, IDENTITY_ATTEMPTS + 1):
        try:
            return served_identity(teacher)
        except Exception as exc:
            if not transient(exc) or attempt == IDENTITY_ATTEMPTS:
                raise
            print(f"Relecture d'identité ({stage}) : {type(exc).__name__} ; "
                  f"nouvel essai dans {delay:.0f} s ({attempt}/{IDENTITY_ATTEMPTS - 1})", flush=True)
            IDENTITY_SLEEP(delay)
            delay = min(delay * 2, IDENTITY_BACKOFF_MAX)
    raise AssertionError("boucle de relecture d'identité injoignable")  # pragma: no cover


def load_checkpoint(path: Path, items_by_key: dict, families: dict, provenance: dict,
                    seed: int) -> dict:
    records: dict[Key, dict] = {}
    if not path.exists():
        return records
    content = path.read_text(encoding="utf-8")
    if content and not content.endswith("\n"):
        raise ValueError("Checkpoint incomplet : dernière ligne sans séparateur ; fichier préservé")
    for line in content.splitlines():
        row = json.loads(line)
        if row["provenance"] != provenance:
            raise ValueError("Checkpoint incompatible avec les entrées ou paramètres")
        key = (row["set"], row["id"], row["lang"])
        if key in records or key not in items_by_key:
            raise ValueError(f"Identifiant du checkpoint inattendu ou dupliqué : {key}")
        validate_identity(row.get("served_identity"), provenance["model"], row.get("response_model"))
        if row.get("finish_reason") == "length":
            raise ValueError(f"Réponse tronquée dans le checkpoint : {key}")
        _, labels = make_prompt(items_by_key[key], families, seed, provenance["prompt_variant"] == "definitions")
        if (row.get("order") != labels or not isinstance(row.get("reply"), str)
                or "prediction" not in row
                or row["prediction"] != parse_choice(row["reply"], labels)):
            raise ValueError(f"Réponse ou ordre incohérent dans le checkpoint : {key}")
        records[key] = row
    return records


def collect(todo: list[dict], records: dict, families: dict, teacher: HubTeacher,
            checkpoint: Path, provenance: dict, args: argparse.Namespace) -> Counter:
    """Appelle le modèle pour les items absents ; rend le compte des échecs par motif."""
    failures: Counter = Counter()
    if not todo:
        return failures
    identity = reread_identity(teacher, "avant le lot")
    if any(r.get("served_identity") != identity for r in records.values()):
        raise ValueError("Les poids servis ont changé depuis le début du checkpoint")

    def ask(item: dict) -> tuple[list[str], object]:
        prompt, labels = make_prompt(item, families, args.seed, args.definitions)
        return labels, teacher.complete(prompt, max_tokens=args.max_tokens, temperature=0)

    def store(item: dict, labels: list[str], reply: object, sink: object) -> None:
        actual = getattr(reply, "response_model", None)
        validate_identity(identity, args.model, actual)
        if reply.finish_reason == "length":
            failures["réponse tronquée"] += 1
            return
        row = {"set": item["set"], "id": item["id"], "lang": item["lang"],
               "order": labels, "reply": reply.text, "response_model": actual,
               "finish_reason": reply.finish_reason,
               "prediction": parse_choice(reply.text, labels),
               "served_identity": identity,
               "date": datetime.now(timezone.utc).date().isoformat(),
               "provenance": provenance}
        sink.write(json.dumps(row, ensure_ascii=False) + "\n")
        sink.flush()
        records[item_key(item)] = row
        if len(records) % 200 == 0:
            print(f"{len(records)} réponses", flush=True)

    checkpoint.parent.mkdir(parents=True, exist_ok=True)
    with checkpoint.open("a", encoding="utf-8", newline="\n") as sink:
        # Une première réponse contrôle l'identité avant de soumettre le lot entier.
        try:
            labels, reply = ask(todo[0])
        except Exception as exc:
            failures[type(exc).__name__] += 1
            return failures
        store(todo[0], labels, reply, sink)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = {pool.submit(ask, item): item for item in todo[1:]}
            for future in as_completed(futures):
                item = futures[future]
                try:
                    labels, reply = future.result()
                except Exception as exc:  # jamais écrit au checkpoint
                    failures[type(exc).__name__] += 1
                else:
                    try:
                        store(item, labels, reply, sink)
                    except ValueError:
                        pool.shutdown(cancel_futures=True)
                        raise
                if sum(failures.values()) >= MAX_FAILURES:
                    pool.shutdown(cancel_futures=True)
                    break
    if reread_identity(teacher, "après le lot") != identity:
        raise ValueError("Les poids servis ont changé pendant la mesure")
    return failures


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--taxonomy", type=Path, default=TAXONOMY)
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    parser.add_argument("--paired", type=Path, default=PAIRED)
    parser.add_argument("--checkpoint", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True, help="JSON ; le rendu .md suit")
    parser.add_argument("--model", default=DEFAULT_MODEL)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--max-tokens", type=int, default=1024)
    parser.add_argument("--reasoning-effort", choices=("low", "medium", "high"), default="low",
                        help="les poids servis raisonnent malgré enable_thinking=false")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--limit", type=int, default=0, help="maximum de nouveaux appels")
    parser.add_argument("--report-only", action="store_true")
    parser.add_argument("--definitions", action="store_true",
                        help="ajouter la définition de chaque famille dans l'invite")
    args = parser.parse_args()
    if args.max_tokens <= 0 or args.limit < 0 or args.workers <= 0:
        parser.error("--max-tokens et --workers doivent être positifs, --limit non négatif")
    markdown = args.report.with_suffix(".md")
    paths = [args.taxonomy, args.corpus, args.paired, args.checkpoint, args.report, markdown]
    for i, first in enumerate(paths):
        for second in paths[i + 1:]:
            if (first.resolve() == second.resolve()
                    or (first.exists() and second.exists() and first.samefile(second))):
                parser.error("Les entrées, le checkpoint et les rapports doivent être distincts")
    examples, families = load_examples(args.taxonomy)
    items = examples + load_paired(args.paired, families)
    items_by_key = {item_key(item): item for item in items}
    if len(items_by_key) != len(items) or not examples or any(not item["id"] for item in items):
        raise ValueError("Exemples absents ou identifiants vides ou dupliqués")
    corpus = read_jsonl(args.corpus)
    if not corpus:
        raise ValueError("Corpus de comparaison vide")
    provenance = {"taxonomy_sha256": digest(args.taxonomy), "corpus_sha256": digest(args.corpus),
                  "paired_sha256": digest(args.paired), "model": args.model, "seed": args.seed,
                  "max_tokens": args.max_tokens, "protocol": PROTOCOL,
                  "reasoning_effort": args.reasoning_effort,
                  "prompt_variant": "definitions" if args.definitions else "titles"}
    records = load_checkpoint(args.checkpoint, items_by_key, families, provenance, args.seed)
    failures: Counter = Counter()
    if not args.report_only:
        todo = [item for item in items if item_key(item) not in records]
        todo = todo[:args.limit] if args.limit else todo
        teacher = HubTeacher(model=args.model, reasoning_effort=args.reasoning_effort)
        failures = collect(todo, records, families, teacher,
                           args.checkpoint, provenance, args)
    identities = {json.dumps(r["served_identity"], sort_keys=True) for r in records.values()}
    if len(identities) > 1:
        raise ValueError("Le checkpoint mêle plusieurs identités servies")
    identity = json.loads(next(iter(identities))) if identities else None
    weights = f"{identity['weights']}@{identity['revision']}" if identity else "non relevé"
    result = report(items, records, families, corpus, args.seed)
    result["provenance"] = provenance
    result["model"] = {"requested": args.model, "served_weights": weights,
                       "announced_aliases": identity["aliases"] if identity else [],
                       "response_aliases": sorted({r["response_model"] for r in records.values()}),
                       "temperature": 0, "enable_thinking_requested": False,
                       "reasoning_effort_requested": args.reasoning_effort}
    result["measured_on"] = sorted({r["date"] for r in records.values() if "date" in r})
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, ensure_ascii=False, indent=1) + "\n",
                           encoding="utf-8", newline="\n")
    markdown.write_text(render_markdown(result, families), encoding="utf-8", newline="\n")
    print(f"Mesurés : {len(records)}/{len(items)} ; complet : {result['complete']}")
    if failures:
        raise RuntimeError(f"{sum(failures.values())} appel(s) sans réponse enregistrée "
                           f"({dict(failures)}) ; relancer pour reprendre")


if __name__ == "__main__":
    main()
