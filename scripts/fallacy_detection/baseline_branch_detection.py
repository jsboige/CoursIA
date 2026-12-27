#!/usr/bin/env python3
"""Baselines de la Phase 3 (gate de #17578, EPIC #10355) sur le corpus enseignant.

Le gate de la Phase 3 exige une macro-F1 superieure a « la baseline majoritaire et a
une baseline a regles ». Aucune des deux n'existait dans le depot : cet instrument les
mesure, et il mesure surtout **a quel niveau elles sont mesurables**.

Trois decisions portent l'instrument, chacune falsifiable :

1. **Le niveau se mesure ou il se refuse.** Une macro-F1 par etiquette sur un seul
   exemple par etiquette ne mesure pas le corpus, elle mesure le tirage. L'outil
   verifie le support de chaque etiquette et **refuse** le niveau demande en nommant
   le deficit (nombre d'etiquettes sous le plancher, support minimal, etiquettes en
   deca) au lieu de rendre un chiffre qui aurait l'air d'un resultat.

2. **Les plis sont groupes par scenario.** Les paires du corpus partagent leurs
   scenarios (un scenario porte plusieurs paires). Un decoupage naif met le meme
   scenario des deux cotes de la barriere : le modele apprend la formulation du
   scenario, pas la famille, et le chiffre publie est gonfle. Les plis groupes
   interdisent ce recouvrement.

3. **La fuite est mesuree, pas supposee.** Le meme modele est evalue deux fois, plis
   groupes et plis naifs ; l'ecart est rapporte comme une grandeur du rapport. Un ecart
   nul dit qu'il n'y avait rien a fuir ; un ecart large dit ce que le chiffre naif
   devait a la fuite.

Les quatre baselines existent a **chaque niveau** : au niveau « branche », le
dictionnaire de regles est celui de la famille ; au niveau « nœud », c'est celui du
noeud lui-meme (titre et definition de sa ligne de taxonomie). Un noeud se rattache a
sa ligne par le couple (famille, cle) : les deux taxonomies ont leurs propres
numerotations, le chiffre seul ne dit pas de laquelle il vient.

Le modele lexical est un TF-IDF (uni- et bigrammes de mots) suivi d'un plus proche
centroide, en bibliotheque standard : la place du corpus (280 documents, ~48 mots)
rend l'implementation directe, et le depot ne declare aucune dependance scientifique
pour `scripts/`. L'implementation a ete contre-verifiee contre `sklearn`
(`TfidfVectorizer` + `NearestCentroid`) ; le resultat de cette contre-verification est
rapporte dans la PR, il n'est pas rejoue ici (pas de dependance ajoutee au depot).

Usage::

    python scripts/fallacy_detection/baseline_branch_detection.py \
        --corpus MyIA.AI.Notebooks/GenAI/FallacyDetection/data/teacher/val_fr.jsonl \
        --out-dir MyIA.AI.Notebooks/GenAI/FallacyDetection/data/teacher \
        --level branch --folds 5 --random-draws 200 --seed 42
"""

from __future__ import annotations

import argparse
import csv
import functools
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path


# #26364 (tranche T7) : la couche de VERDICT sort dans
# `scripts/fallacy_detection/branch_detection_verdict.py`, un module NEUF et PUR :
# l'organe lit le disque et mesure, le module decide. Les noms extraits restent
# accessibles depuis l'organe : rien ne change pour les scripts qui l'importent.
if __package__:
    from .branch_detection_verdict import (
        MIN_EXAMPLES_PER_LABEL,
        Refus,
        TAXONOMY_SCHEMAS,
        TOKEN_RE,
        TfidfCentroids,
        detect_schema,
        evaluate,
        evaluate_whole,
        grouped_folds,
        idf_over_families,
        macro_f1,
        macro_f1_reference,
        make_rules_predictor,
        node_pk_of,
        predictor_lexical,
        predictor_majority,
        predictor_random,
        quantile,
        render_report,
        require_measurable,
        stratified_folds,
        tokenize,
    )
else:
    from branch_detection_verdict import (
        MIN_EXAMPLES_PER_LABEL,
        Refus,
        TAXONOMY_SCHEMAS,
        TOKEN_RE,
        TfidfCentroids,
        detect_schema,
        evaluate,
        evaluate_whole,
        grouped_folds,
        idf_over_families,
        macro_f1,
        macro_f1_reference,
        make_rules_predictor,
        node_pk_of,
        predictor_lexical,
        predictor_majority,
        predictor_random,
        quantile,
        render_report,
        require_measurable,
        stratified_folds,
        tokenize,
    )



#: Les refus du module pur (`Refus`) redeviennent, a la frontiere de l'organe, les
#: `SystemExit` que l'organe portait avant l'extraction : tout appelant -- y compris
#: celui qui appelle directement une fonction reexportee -- voit exactement la meme
#: exception et le meme message.
def _enveloppe(fonction):
    """Enveloppe mince : convertit `Refus` en `SystemExit`, sans changer le message."""
    @functools.wraps(fonction)
    def appel(*args, **kwargs):
        try:
            resultat = fonction(*args, **kwargs)
        except Refus as refus:
            raise SystemExit(str(refus)) from None
        if callable(resultat) and not isinstance(resultat, type):
            return _enveloppe(resultat)
        return resultat
    return appel


def _enveloppe_classe(classe):
    """Sous-classe mince : ses methodes convertissent `Refus` en `SystemExit`."""
    membres = {}
    for nom, membre in vars(classe).items():
        if nom.startswith("_"):
            continue
        if isinstance(membre, staticmethod):
            membres[nom] = staticmethod(_enveloppe(membre.__func__))
        elif isinstance(membre, classmethod):
            membres[nom] = classmethod(_enveloppe(membre.__func__))
        elif callable(membre):
            membres[nom] = _enveloppe(membre)
    return type(classe.__name__, (classe,), {"__module__": classe.__module__, **membres})


#: Les noms reexportes sont enveloppes : la conversion se fait ici, pas dans `main`,
#: pour qu'un appel direct a une fonction reexportee rende le meme `SystemExit`.
TfidfCentroids = _enveloppe_classe(TfidfCentroids)
detect_schema = _enveloppe(detect_schema)
evaluate = _enveloppe(evaluate)
evaluate_whole = _enveloppe(evaluate_whole)
grouped_folds = _enveloppe(grouped_folds)
idf_over_families = _enveloppe(idf_over_families)
macro_f1 = _enveloppe(macro_f1)
macro_f1_reference = _enveloppe(macro_f1_reference)
make_rules_predictor = _enveloppe(make_rules_predictor)
node_pk_of = _enveloppe(node_pk_of)
predictor_lexical = _enveloppe(predictor_lexical)
predictor_majority = _enveloppe(predictor_majority)
predictor_random = _enveloppe(predictor_random)
quantile = _enveloppe(quantile)
render_report = _enveloppe(render_report)
require_measurable = _enveloppe(require_measurable)
stratified_folds = _enveloppe(stratified_folds)
tokenize = _enveloppe(tokenize)


#: Champs du corpus enseignant, par niveau de mesure.
LEVEL_FIELDS = {"branch": "family", "node": "node_key"}


def sha256_of(path: Path) -> str:
    """Empreinte SHA-256 d'un fichier, lue par blocs."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()



def load_corpus(path: Path, level: str) -> list[dict]:
    """Charge le corpus ; echoue (fail-closed) sur toute ligne inexploitable."""
    if level not in LEVEL_FIELDS:
        raise SystemExit(f"Niveau inconnu '{level}' : attendu {sorted(LEVEL_FIELDS)}.")
    label_field = LEVEL_FIELDS[level]
    if not path.exists():
        raise SystemExit(f"Corpus introuvable : {path}")
    items: list[dict] = []
    with path.open(encoding="utf-8") as handle:
        for lineno, line in enumerate(handle, start=1):
            line = line.strip()
            if not line:
                continue
            record = json.loads(line)
            missing = [f for f in ("text", label_field, "scenario_path") if f not in record]
            if missing:
                raise SystemExit(f"Ligne {lineno} de {path} : champs manquants {missing}.")
            if not str(record["text"]).strip():
                raise SystemExit(f"Ligne {lineno} : texte vide.")
            item = {
                "text": str(record["text"]),
                "label": str(record[label_field]),
                "group": str(record["scenario_path"]),
                "family": str(record.get("family", "")),
            }
            if level == "node":
                # Le noeud se rattache a sa ligne de taxonomie par (famille, cle).
                item["node_pk"] = str(record.get("node_pk", ""))
            items.append(item)
    if not items:
        raise SystemExit(f"{path} : aucun enregistrement charge.")
    return items


TAXONOMY_DEFAULTS = (
    "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/data/argumentum_fallacies_taxonomy.csv",
    "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/data/argumentum_virtues_taxonomy.csv",
)


def read_taxonomy(path: Path) -> list[dict]:
    """Lit une taxonomie : une ligne = (famille, titre, description, cle)."""
    if not path.exists():
        raise SystemExit(f"Taxonomie introuvable : {path}")
    with path.open(encoding="utf-8-sig", newline="") as handle:
        reader = csv.DictReader(handle)
        schema = detect_schema(reader.fieldnames or [])
        return [{
            "family": (row.get(schema["family"]) or "").strip(),
            "title": (row.get(schema["title"]) or "").strip(),
            "description": (row.get(schema["description"]) or "").strip(),
            "key": (row.get(schema["key"]) or "").strip(),
        } for row in reader]


def load_node_lexicon(paths: list[Path], labels: set[str], node_families: dict[str, str],
                      node_pks: dict[str, str] | None = None) -> tuple[dict[str, set[str]], dict[str, dict]]:
    """Dictionnaires de noeud : titre et definition **du noeud**, jamais `example_*`.

    Un noeud se rattache a sa ligne de taxonomie par le couple (famille, cle) : la
    famille dit de quelle taxonomie il vient, la cle dit quelle ligne. Sans ce
    rattachement, la baseline a regles n'existe pas au niveau noeud -- et c'est
    ce qui rendait ce niveau inatteignable, alors que le corpus, lui, le permet.
    """
    tables: list[dict] = []
    for path in paths:
        tables.extend(read_taxonomy(path))
    lexicon: dict[str, set[str]] = {}
    report: dict[str, dict] = {}
    for label in sorted(labels):
        family = node_families.get(label, "")
        pk = node_pk_of(label, node_pks)
        # Une taxonomie peut porter la cle du noeud directement dans sa colonne
        # famille ; sinon, le noeud se rattache a sa ligne par (famille, cle).
        direct = [row for row in tables if row["family"] == label]
        matches = direct or [row for row in tables if row["family"] == family and row["key"] == pk]
        if not matches:
            raise SystemExit(
                f"Noeud '{label}' introuvable dans les taxonomies : famille '{family}', "
                f"cle '{pk}'. Verifier que le corpus et les taxonomies portent la meme "
                "numerotation de noeuds."
            )
        tokens: set[str] = set()
        for row in matches:
            tokens |= set(tokenize(f"{row['title']} {row['description']}"))
        lexicon[label] = tokens
        report[label] = {"nodes": len(matches), "tokens": len(tokens)}
    empty = sorted(label for label, tokens in lexicon.items() if not tokens)
    if empty:
        raise SystemExit(
            f"Dictionnaire vide pour {empty} : aucune regle lexicale ne peut etre batie "
            "pour ces familles. Verifier les colonnes de titre et de definition."
        )
    return lexicon, report


def load_lexicon(paths: list[Path], labels: set[str], level: str = "branch",
                 node_families: dict[str, str] | None = None,
                 node_pks: dict[str, str] | None = None) -> tuple[dict[str, set[str]], dict[str, dict]]:
    """Dictionnaires de famille : titres et definitions des nœuds, **jamais** `example_*`.

    Les champs `example_*` sont exclus par la meme regle d'anti-circularite que la
    tranche A applique aux prompts : un dictionnaire bati sur les exemples du nœud
    mesurerait le recouvrement avec les exemples, pas la capacite de la regle.

    Au niveau « noeud », le dictionnaire porte le noeud lui-meme (titre et definition
    de sa ligne de taxonomie) et non sa famille : voir `load_node_lexicon`.
    """
    if level == "node":
        return load_node_lexicon(paths, labels, node_families or {}, node_pks)
    lexicon: dict[str, set[str]] = {label: set() for label in labels}
    report: dict[str, dict] = {}
    for path in paths:
        for row in read_taxonomy(path):
            family = row["family"]
            if family not in lexicon:
                continue
            tokens = set(tokenize(f"{row['title']} {row['description']}"))
            cell = report.setdefault(family, {"nodes": 0, "tokens": 0})
            cell["nodes"] += 1
            if tokens:
                lexicon[family] |= tokens
                cell["tokens"] = len(lexicon[family])
    empty = sorted(label for label, tokens in lexicon.items() if not tokens)
    if empty:
        raise SystemExit(
            f"Dictionnaire vide pour {empty} : aucune regle lexicale ne peut etre batie "
            "pour ces familles. Verifier les colonnes de titre et de definition."
        )
    return lexicon, report


def run(corpus_path: Path, level: str, folds_count: int, random_draws: int, seed: int,
        taxonomy_paths: list[Path] | None = None) -> dict:
    """Mesure complete : structure, plis, baselines, et l'ecart de fuite."""
    items = load_corpus(corpus_path, level)
    support = Counter(item["label"] for item in items)
    groups = Counter(item["group"] for item in items)
    structure = {
        "rows": len(items),
        "labels": len(support),
        "support_min": min(support.values()),
        "support_max": max(support.values()),
        "groups": len(groups),
        "group_max_reuse": max(groups.values()),
    }
    # Le niveau nœud se mesure sur le corpus reel : il est refuse ici, nommement.
    node_support = None
    if level == "branch":
        with corpus_path.open(encoding="utf-8") as handle:
            node_keys = [json.loads(line)["node_key"] for line in handle if line.strip()]
        node_support = Counter(node_keys)
        structure["node_labels"] = len(node_support)
        structure["node_support_max"] = max(node_support.values())

    require_measurable(support, level)

    grouped = grouped_folds(items, folds_count)
    naive = stratified_folds(items, folds_count)
    overlap = sum(1 for a, b in zip(grouped, naive) if sorted(a) == sorted(b))

    results = {
        "majority_grouped": evaluate(predictor_majority, items, grouped),
        "lexical_centroid_grouped": evaluate(predictor_lexical, items, grouped),
        "lexical_centroid_naive": evaluate(predictor_lexical, items, naive),
    }

    draw_scores = []
    for draw in range(random_draws):
        scores = [f["macro_f1"] for f in evaluate(predictor_random(seed, random_draws, draw), items, grouped)["folds"]
                  if f["macro_f1"] is not None]
        if scores:
            draw_scores.append(math.fsum(scores) / len(scores))
    draw_scores.sort()
    results["random_grouped"] = {
        "draws": random_draws,
        "macro_f1_mean": round(math.fsum(draw_scores) / len(draw_scores), 4) if draw_scores else None,
        "macro_f1_p2_5": round(quantile(draw_scores, 0.025), 4) if draw_scores else None,
        "macro_f1_p97_5": round(quantile(draw_scores, 0.975), 4) if draw_scores else None,
    }

    # La baseline a regles n'apprend rien des items etiquetes : regle deterministe sur le
    # texte, evaluee sur le corpus entier. Les plis ne la concernent pas.
    taxonomy_resolved = [Path(p) for p in (taxonomy_paths or TAXONOMY_DEFAULTS)]
    if level == "node":
        node_families = {item["label"]: item.get("family", "") for item in items}
        node_pks = {item["label"]: item.get("node_pk", "") for item in items}
    else:
        node_families, node_pks = None, None
    lexicon, lexicon_report = load_lexicon(taxonomy_resolved, set(support), level,
                                           node_families, node_pks)
    results["rules_full"] = evaluate_whole(
        make_rules_predictor(lexicon, idf_over_families(lexicon), sorted(support)), items
    )

    grouped_mean = results["lexical_centroid_grouped"]["macro_f1_mean"]
    naive_mean = results["lexical_centroid_naive"]["macro_f1_mean"]
    # Au niveau nœud, le corpus mesure déjà les nœuds : le support de la passe est le
    # bon témoin (require_measurable a garanti le plancher avant d'arriver ici). Sinon
    # node_level dirait « non mesurable » alors même que la mesure vient d'avoir lieu.
    node_measured = node_support if node_support is not None else support
    return {
        "issue": "Phase 3 gate (tranche de #17578, EPIC #10355)",
        "corpus": {"path": str(corpus_path).replace("\\", "/"), "sha256": sha256_of(corpus_path)},
        "level": level,
        "seed": seed,
        "folds": folds_count,
        "structure": structure,
        "node_level": {
            "measurable": min(node_measured.values()) >= MIN_EXAMPLES_PER_LABEL,
            "labels": len(node_measured),
            "support_max": max(node_measured.values()),
            "floor": MIN_EXAMPLES_PER_LABEL,
        },
        "folds_identical": overlap,
        "lexicon": {
            "taxonomies": [str(p).replace("\\", "/") for p in taxonomy_resolved],
            "families": lexicon_report,
        },
        "baselines": results,
        "leakage": {
            "grouped_mean": grouped_mean,
            "naive_mean": naive_mean,
            "gap": round(naive_mean - grouped_mean, 4) if None not in (naive_mean, grouped_mean) else None,
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--corpus", required=True, type=Path, help="JSONL du corpus enseignant")
    parser.add_argument("--out-dir", required=True, type=Path, help="repertoire de sortie")
    parser.add_argument("--level", default="branch", choices=sorted(LEVEL_FIELDS))
    parser.add_argument("--folds", type=int, default=5)
    parser.add_argument("--random-draws", type=int, default=200)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--taxonomy", action="append", default=None,
                        help="CSV de taxonomie (defaut : les deux taxonomies Argumentum)")
    args = parser.parse_args(argv)

    taxonomies = [Path(p) for p in args.taxonomy] if args.taxonomy else None
    report = run(args.corpus, args.level, args.folds, args.random_draws, args.seed, taxonomies)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    json_path = args.out_dir / f"baselines_{args.level}.json"
    md_path = args.out_dir / f"baselines_{args.level}.md"
    json_path.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    md_path.write_text(render_report(report), encoding="utf-8")
    print(json.dumps(report, ensure_ascii=False, indent=2))
    print(f"Rapport : {json_path}")
    print(f"Rapport : {md_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
