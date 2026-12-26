#!/usr/bin/env python3
"""Couche de VERDICT de la detection de branche (#26364, tranche T7).

`scripts/fallacy_detection/baseline_branch_detection.py` (l'organe) lit le corpus
et les taxonomies, bati les dictionnaires, mesure et ecrit les rapports. Ce module
ne lit AUCUN fichier : il recoit des textes et des structures DEJA lues et rend des
structures -- mesures, plis, predictions, table de rapport.

Ce que ce module decide
-----------------------
* le decoupage en plis (`grouped_folds`, `stratified_folds`) ;
* le refus d'un niveau non mesurable (`require_measurable`) ;
* les mesures (`macro_f1`, `macro_f1_reference`, `evaluate`, `evaluate_whole`,
  `quantile`) ;
* les baselines (predicteur majoritaire, predicteur aleatoire, le modele lexical
  `TfidfCentroids` et son entree `predictor_lexical`, la baseline a regles
  `idf_over_families`, `make_rules_predictor`) ;
* les briques de lecture deja en memoire (`tokenize`, `detect_schema`,
  `node_pk_of`) ;
* le rendu du rapport (`render_report`).

Ce qui reste dans l'organe
--------------------------
Les effets : lecture du corpus et des taxonomies sur le disque, empreinte du
fichier (`sha256_of`), chargement des dictionnaires, orchestration de `run`, ecriture
des rapports JSON et markdown, `main` et ses codes de sortie. `sha256_of` lit un
fichier : elle n'est PAS pure et reste dans l'organe.

Le module ne parle a personne : ni disque, ni reseau, ni horloge, ni journal, ni
`print`, ni `SystemExit`, ni `sys.exit`. Ses refus levent `Refus`, une exception
ordinaire portant le message de l'organe ; l'organe la convertit en `SystemExit` a sa
frontiere, pour que le comportement observable reste identique. Le module ne rend
aucun code de sortie et n'importe pas `sys`.

La fleche est a sens unique : l'organe importe ce module, ce module n'importe
jamais l'organe.
"""

from __future__ import annotations

import math
import random
import re
from collections import Counter

TOKEN_RE = re.compile(r"[0-9a-zà-öø-ÿ]+")


#: Support minimal par etiquette : en dessous, la macro-F1 mesure le tirage.
MIN_EXAMPLES_PER_LABEL = 2


class Refus(Exception):
    """Refus d'une decision impossible : exception ordinaire, sans code de sortie.

    L'organe la rattrape a sa frontiere et la relance en `SystemExit` avec le meme
    message : un module de decision pur ne porte aucun code de sortie.
    """


def tokenize(text: str) -> list[str]:
    """Jetons en minuscules : lettres accentuees et chiffres."""
    return TOKEN_RE.findall(text.lower())


def require_measurable(support: Counter, level: str, floor: int = MIN_EXAMPLES_PER_LABEL) -> None:
    """Refuse un niveau dont le support par etiquette est trop faible pour une macro-F1.

    Le refus nomme le **support minimal** et les etiquettes en deca : c'est le
    deficit qui refuse, pas le support le plus favorable. Annoncer le maximum
    donnerait un message contradictoire (« support maximal 14, plancher exige 2 »
    pour un corpus refuse).
    """
    deficits = {label: n for label, n in support.items() if n < floor}
    if not deficits:
        return
    minimum = min(support.values())
    examples = ", ".join(f"{label} ({n})" for label, n in sorted(deficits.items())[:5])
    raise Refus(
        f"Niveau '{level}' non mesurable sur ce corpus : {len(support)} etiquettes, "
        f"{len(deficits)} sous le plancher de {floor} paires, support minimal "
        f"{minimum} (support maximal {max(support.values())}). "
        f"Etiquettes en deca : {examples}. Une macro-F1 par etiquette "
        "calculee sur un seul exemple mesure le tirage, pas le corpus. "
        "Fournir un corpus ou chaque etiquette porte au moins "
        f"{floor} paires, ou mesurer un niveau plus large."
    )


def grouped_folds(items: list[dict], n_folds: int) -> list[list[int]]:
    """Plis groupes par scenario, equilibres en taille, sans aucun alea.

    Un scenario entier tombe dans un seul pli : aucune paire d'un scenario de test
    n'a de soeur dans l'entrainement. L'affectation est deterministe (groupes tries
    par taille decroissante puis par nom, chacun au pli le plus leger), pour qu'un
    meme corpus rende toujours les memes plis.
    """
    if n_folds < 2:
        raise Refus(f"Nombre de plis invalide : {n_folds} (minimum 2).")
    by_group: dict[str, list[int]] = {}
    for index, item in enumerate(items):
        by_group.setdefault(item["group"], []).append(index)
    loads = [0] * n_folds
    folds: list[list[int]] = [[] for _ in range(n_folds)]
    for group in sorted(by_group, key=lambda g: (-len(by_group[g]), g)):
        target = min(range(n_folds), key=lambda k: (loads[k], k))
        folds[target].extend(by_group[group])
        loads[target] += len(by_group[group])
    for fold in folds:
        fold.sort()
    return folds


def stratified_folds(items: list[dict], n_folds: int) -> list[list[int]]:
    """Plis naifs : stratifies par etiquette, **sans** egard au scenario.

    C'est le decoupage qu'on ecrit par reflexe, et c'est celui qui fuit : deux paires
    d'un meme scenario se retrouvent de part et d'autre de la barriere. Il n'est pas
    la pour etre utilise comme protocole, mais pour etre l'**objet** de la mesure.
    """
    if n_folds < 2:
        raise Refus(f"Nombre de plis invalide : {n_folds} (minimum 2).")
    by_label: dict[str, list[int]] = {}
    for index, item in enumerate(items):
        by_label.setdefault(item["label"], []).append(index)
    folds: list[list[int]] = [[] for _ in range(n_folds)]
    for label in sorted(by_label):
        for position, index in enumerate(by_label[label]):
            folds[position % n_folds].append(index)
    for fold in folds:
        fold.sort()
    return folds


def macro_f1(y_true: list[str], y_pred: list[str]) -> tuple[float, dict[str, float]]:
    """Macro-F1 sur l'union des etiquettes vues -- une etiquette inventee dilue la moyenne.

    Les compteurs (tp, fp, fn) sont comptes en **un seul passage** sur les paires :
    au niveau noeud (1 629 etiquettes, 2 800 paires de test par pli) le balayage
    par etiquette etait cubique en pratique -- 1 000 evaluations pour la seule
    baseline aleatoire. Les comptes etant entiers, la formule par etiquette est
    inchangee : `macro_f1_reference` (balayage par etiquette) sert de temoin.

    La somme finale passe par `math.fsum` (arrondi exact) et non par `sum` : depuis
    CPython 3.12, `sum` cumule les flottants avec une compensation de Neumaier, donc
    la meme liste rend un dernier bit different en 3.11 et en 3.12+. Quand deux
    familles sont a egalite de score, cet ecart decide l'etiquette predite : mesure
    sur le corpus enseignant, 1 item sur 280 change au niveau branche et la macro-F1
    affichee bouge d'une unite au 4e decimal (0,0328 sur 3.12+, 0,0327 sur 3.11).
    `math.fsum` rend le meme resultat sur toutes les versions de CPython.
    """
    labels = sorted(set(y_true) | set(y_pred))
    if not labels:
        raise Refus("macro_f1 : aucun label a evaluer.")
    true_positives: Counter = Counter()
    false_positives: Counter = Counter()
    false_negatives: Counter = Counter()
    for true_label, predicted_label in zip(y_true, y_pred):
        if true_label == predicted_label:
            true_positives[true_label] += 1
        else:
            false_negatives[true_label] += 1
            false_positives[predicted_label] += 1
    per_label: dict[str, float] = {}
    for label in labels:
        tp = true_positives.get(label, 0)
        fp = false_positives.get(label, 0)
        fn = false_negatives.get(label, 0)
        precision = tp / (tp + fp) if tp + fp else 0.0
        recall = tp / (tp + fn) if tp + fn else 0.0
        per_label[label] = 2 * precision * recall / (precision + recall) if precision + recall else 0.0
    return math.fsum(per_label.values()) / len(per_label), per_label


def macro_f1_reference(y_true: list[str], y_pred: list[str]) -> tuple[float, dict[str, float]]:
    """Témoin : le balayage par étiquette (O(étiquettes x paires)).

    C'est la forme d'origine de `macro_f1`, conservée comme référence mesurée :
    les deux versions doivent rendre le même score, au bit près.
    """
    labels = sorted(set(y_true) | set(y_pred))
    if not labels:
        raise Refus("macro_f1 : aucun label a evaluer.")
    pairs = list(zip(y_true, y_pred))
    per_label: dict[str, float] = {}
    for label in labels:
        tp = sum(1 for t, p in pairs if t == label and p == label)
        fp = sum(1 for t, p in pairs if t != label and p == label)
        fn = sum(1 for t, p in pairs if t == label and p != label)
        precision = tp / (tp + fp) if tp + fp else 0.0
        recall = tp / (tp + fn) if tp + fn else 0.0
        per_label[label] = 2 * precision * recall / (precision + recall) if precision + recall else 0.0
    return math.fsum(per_label.values()) / len(per_label), per_label


class TfidfCentroids:
    """TF-IDF (uni- et bigrammes) + plus proche centroide, en bibliotheque standard.

    Conventions de ponderation alignees sur `sklearn` : tf brut,
    `idf = ln((1+n)/(1+df)) + 1`, vecteurs normalises L2, centroide = moyenne des
    vecteurs normalises de la classe.

    **La regle d'affectation, elle, differe de `NearestCentroid`** : ici le plus grand
    produit scalaire avec le centroide ; `NearestCentroid` minimise la distance
    euclidienne, dont le terme `||c||^2` varie d'une classe a l'autre et favorise donc
    les classes au centroide proche de l'origine. Les deux regles ne coincident pas.
    Mesure sur le corpus enseignant, memes plis groupes : 0,2197 ici, 0,2062 avec
    `TfidfVectorizer` + `NearestCentroid` (ecart 0,0135, inferieur a l'ecart-type
    inter-plis de 0,042) -- accord dans le bruit, pas identite.
    """

    def __init__(self) -> None:
        self.vocabulary: dict[str, int] = {}
        self.idf: list[float] = []
        self.n_documents = 0

    @staticmethod
    def features(tokens: list[str]) -> list[str]:
        bigrams = [f"{a} {b}" for a, b in zip(tokens, tokens[1:])]
        return tokens + bigrams

    def fit(self, texts: list[str]) -> "TfidfCentroids":
        document_frequency: Counter = Counter()
        for text in texts:
            document_frequency.update(set(self.features(tokenize(text))))
        self.n_documents = len(texts)
        self.vocabulary = {term: i for i, term in enumerate(sorted(document_frequency))}
        self.idf = [0.0] * len(self.vocabulary)
        for term, index in self.vocabulary.items():
            self.idf[index] = math.log((1 + self.n_documents) / (1 + document_frequency[term])) + 1.0
        return self

    def transform(self, text: str) -> dict[int, float]:
        counts = Counter(self.vocabulary[t] for t in self.features(tokenize(text)) if t in self.vocabulary)
        if not counts:
            return {}
        weights = {i: count * self.idf[i] for i, count in counts.items()}
        norm = math.sqrt(math.fsum(w * w for w in weights.values()))
        return {i: w / norm for i, w in weights.items()} if norm else {}

    def centroids(self, items: list[dict]) -> dict[str, dict[int, float]]:
        accumulators: dict[str, dict[int, float]] = {}
        counts: Counter = Counter()
        for item in items:
            vector = self.transform(item["text"])
            accumulator = accumulators.setdefault(item["label"], {})
            for index, weight in vector.items():
                accumulator[index] = accumulator.get(index, 0.0) + weight
            counts[item["label"]] += 1
        return {
            label: {i: w / counts[label] for i, w in accumulator.items()}
            for label, accumulator in accumulators.items()
        }

    @staticmethod
    def predict(vector: dict[int, float], centroids: dict[str, dict[int, float]]) -> str:
        """Reference : le centroide qui maximise le produit scalaire.

    Cette version parcourt **tous** les centroides pour chaque vecteur : au niveau
        branche (14 familles) elle est la plus simple ; au niveau noeud (1 629 etiquettes)
        elle serait trop lente. `predict_indexed` en est l'equivalent mesure, avec un
        index inverse ; les deux sont comparees par un test d'equivalence.
        """
        best_label, best_score = None, None
        for label in sorted(centroids):
            score = math.fsum(weight * centroids[label].get(i, 0.0) for i, weight in vector.items())
            if best_score is None or score > best_score:
                best_label, best_score = label, score
        if best_label is None:
            raise Refus("Aucun centroide : entrainement vide.")
        return best_label

    @staticmethod
    def index(centroids: dict[str, dict[int, float]]) -> dict[int, dict[str, float]]:
        """Index inverse : feature -> {etiquette: poids du centroide}."""
        index: dict[int, dict[str, float]] = {}
        for label, weights in centroids.items():
            for feature, weight in weights.items():
                index.setdefault(feature, {})[label] = weight
        return index

    @staticmethod
    def predict_indexed(vector: dict[int, float], centroids: dict[str, dict[int, float]],
                        index: dict[int, dict[str, float]]) -> str:
        """Equivalent mesure de `predict`, avec l'index inverse.

        Meme ordre d'accumulation (celui des features du vecteur), meme departage
        (la premiere etiquette, en ordre alphabetique, qui atteint le maximum reste
        la meilleure) : les deux versions rendent le meme label, au bit pres.
        """
        if not centroids:
            raise Refus("Aucun centroide : entrainement vide.")
        # Produits regroupes par etiquette, dans l'ordre des features du vecteur,
        # puis cumules par `math.fsum` : meme somme, meme ordre, et un arrondi exact
        # qui ne depend pas de la version de CPython (voir `macro_f1`).
        buckets: dict[str, list[float]] = {}
        for feature, weight in vector.items():
            for label, centroid_weight in index.get(feature, {}).items():
                buckets.setdefault(label, []).append(weight * centroid_weight)
        # L'etiquette alphabetiquement premiere porte le score nul des etiquettes
        # absentes de l'index : elle est le point de depart, comme dans `predict`.
        best_label = min(centroids)
        best_score = math.fsum(weight * centroids[best_label].get(i, 0.0) for i, weight in vector.items())
        for label in sorted(buckets):
            score = math.fsum(buckets[label])
            if score > best_score:
                best_label, best_score = label, score
        return best_label


def evaluate(predict, items: list[dict], folds: list[list[int]]) -> dict:
    """Evalue un predicat sur des plis donnes ; le rapport porte la couverture des etiquettes."""
    labelled = sorted(set(item["label"] for item in items))
    per_fold = []
    for number, test_indices in enumerate(folds):
        if not test_indices:
            per_fold.append({"fold": number, "n_test": 0, "macro_f1": None,
                             "labels_in_test": 0, "labels_unseen_in_train": None})
            continue
        test_set = set(test_indices)
        test_items = [items[i] for i in test_indices]
        train_items = [item for i, item in enumerate(items) if i not in test_set]
        predictions = predict(train_items, test_items, number)
        score, per_label = macro_f1([item["label"] for item in test_items], predictions)
        train_labels = set(item["label"] for item in train_items)
        unseen = sorted(set(item["label"] for item in test_items) - train_labels)
        per_fold.append({
            "fold": number,
            "n_test": len(test_items),
            "macro_f1": round(score, 4),
            "labels_in_test": len(set(item["label"] for item in test_items)),
            "labels_unseen_in_train": len(unseen),
            "worst_labels": sorted(per_label, key=lambda l: (per_label[l], l))[:3],
        })
    scored = [f["macro_f1"] for f in per_fold if f["macro_f1"] is not None]
    mean = math.fsum(scored) / len(scored) if scored else None
    spread = None
    if len(scored) > 1:
        spread = math.sqrt(math.fsum((s - mean) ** 2 for s in scored) / (len(scored) - 1))
    return {
        "folds": per_fold,
        "labels_total": len(labelled),
        "macro_f1_mean": round(mean, 4) if mean is not None else None,
        "macro_f1_std": round(spread, 4) if spread is not None else None,
    }


def predictor_majority(train_items: list[dict], test_items: list[dict], _fold: int) -> list[str]:
    """Baseline majoritaire : l'etiquette la plus frequente de l'entrainement (ex aequo : ordre alphabetique)."""
    counts = Counter(item["label"] for item in train_items)
    if not counts:
        raise Refus("Baseline majoritaire : entrainement vide.")
    label = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))[0][0]
    return [label] * len(test_items)


def predictor_random(seed: int, draws: int, draw: int):
    """Baseline aleatoire : tirage uniforme sur les etiquettes vues a l'entrainement."""
    def predict(train_items: list[dict], test_items: list[dict], fold: int) -> list[str]:
        labels = sorted(set(item["label"] for item in train_items))
        if not labels:
            raise Refus("Baseline aleatoire : entrainement vide.")
        # Graine textuelle : `random.Random` n'accepte pas de tuple, et une graine
        # derivee de (graine, tirage, pli) garde la reproductibilite par pli.
        rng = random.Random(f"{seed}:{draw}:{fold}")
        return [labels[rng.randrange(len(labels))] for _ in test_items]
    return predict


def predictor_lexical(train_items: list[dict], test_items: list[dict], _fold: int) -> list[str]:
    """Baseline lexicale : TF-IDF + plus proche centroide, entraine sur le seul pli d'entrainement."""
    space = TfidfCentroids().fit([item["text"] for item in train_items])
    centroids = space.centroids(train_items)
    index = TfidfCentroids.index(centroids)
    return [TfidfCentroids.predict_indexed(space.transform(item["text"]), centroids, index)
            for item in test_items]


def quantile(sorted_values: list[float], fraction: float) -> float:
    """Quantile par interpolation lineaire (convention `statistics.quantiles`)."""
    if not sorted_values:
        raise Refus("quantile : serie vide.")
    position = fraction * (len(sorted_values) - 1)
    low = math.floor(position)
    high = math.ceil(position)
    if low == high:
        return sorted_values[low]
    return sorted_values[low] + (sorted_values[high] - sorted_values[low]) * (position - low)


#: Schemas des deux taxonomies Argumentum ; reconnus par leurs colonnes, pas par leur nom
#: de fichier. Les racines (« Argument fallacieux », « Argument valable ») existent dans
#: les CSV mais pas dans le corpus : la tranche A les a exclues, ici elles ne sont pas
#: des classes et ne sont donc pas notees.
TAXONOMY_SCHEMAS = (
    {"family": "Famille", "title": "nom_vulgarisé", "description": "desc_fr", "key": "PK"},
    {"family": "family_fr", "title": "title_fr", "description": "description_fr", "key": "pk"},
)


def detect_schema(fieldnames: list[str]) -> dict:
    """Reconnait le schema d'une taxonomie par ses colonnes ; refuse un fichier inconnu."""
    names = {f.lstrip("\ufeff") for f in fieldnames}
    for schema in TAXONOMY_SCHEMAS:
        if set(schema.values()) <= names:
            return schema
    raise Refus(
        f"Taxonomie de schema inconnu : colonnes {sorted(names)[:6]}... "
        "Attendu les colonnes d'une taxonomie Argumentum (sophismes ou vertus)."
    )


def node_pk_of(label: str, node_pks: dict[str, str] | None = None) -> str:
    """Cle de taxonomie d'un noeud : celle du corpus, sinon le chiffre de la cle.

    Le corpus enseignant porte la polarite dans la cle du noeud (« F798 » : sophisme
    798, « V12 » : vertu 12). Les deux taxonomies ont leurs propres numerotations
    (0-1407 pour les sophismes, 0-222 pour les vertus) : le chiffre seul ne dit pas
    d'ou vient le noeud, la famille du corpus, si.
    """
    if node_pks and label in node_pks and str(node_pks[label]).strip():
        return str(node_pks[label]).strip()
    digits = re.search(r"(\d+)$", label)
    return digits.group(1) if digits else ""


def idf_over_families(lexicon: dict[str, set[str]]) -> dict[str, float]:
    """Poids IDF d'un jeton sur les familles : un jeton present partout ne discrimine pas."""
    total = len(lexicon)
    document_frequency = Counter(term for tokens in lexicon.values() for term in tokens)
    return {term: math.log(total / df) + 1.0 for term, df in document_frequency.items()}


def make_rules_predictor(lexicon: dict[str, set[str]], weights: dict[str, float], labels: list[str]):
    """Baseline a regles : dictionnaire de famille pondere par IDF, plus haute couverture.

    Aucun entrainement : la regle est une fonction deterministe du texte. Elle est donc
    evaluee sur le corpus entier, sans plis -- un decoupage n'aurait aucun sens pour un
    predicteur qui n'apprend rien des items etiquetes.

    L'index inverse (jeton -> etiquettes qui le portent) remplace le balayage de toutes
    les etiquettes pour chaque texte : meme ordre d'accumulation (jetons tries), meme
    departage (la premiere etiquette, dans l'ordre donne, qui atteint le maximum reste
    la meilleure), donc memes predictions -- mais au niveau noeud, ou les etiquettes se
    comptent par milliers, la difference de cout est decisive.
    """
    index: dict[str, list[str]] = {}
    for label in labels:
        for term in lexicon[label]:
            index.setdefault(term, []).append(label)

    def predict_one(text: str) -> str:
        tokens = sorted(set(tokenize(text)))
        # Les poids sont regroupes par etiquette, dans l'ordre des jetons, puis
        # cumules par `math.fsum` : c'est la meme somme, dans le meme ordre, que celle
        # du balayage de reference, avec un arrondi exact -- donc independant de la
        # version de CPython (voir `macro_f1` pour pourquoi `sum` ne convient pas).
        buckets: dict[str, list[float]] = {}
        for term in tokens:
            weight = weights.get(term, 0.0)
            if not weight:
                continue
            for label in index.get(term, ()):
                buckets.setdefault(label, []).append(weight)
        scores = {label: math.fsum(buckets.get(label, ())) for label in labels}
        best_label, best_score = None, None
        for label in labels:
            score = scores[label]
            if best_score is None or score > best_score:
                best_label, best_score = label, score
        if best_label is None:
            raise Refus("Baseline a regles : aucune famille candidate.")
        return best_label
    return predict_one


def evaluate_whole(predict_one, items: list[dict]) -> dict:
    """Evalue un predicteur sans entrainement sur le corpus entier : macro-F1 et exactitude."""
    y_true = [item["label"] for item in items]
    y_pred = [predict_one(item["text"]) for item in items]
    score, per_label = macro_f1(y_true, y_pred)
    hits = sum(1 for t, p in zip(y_true, y_pred) if t == p)
    return {
        "n": len(items),
        "macro_f1": round(score, 4),
        "accuracy": round(hits / len(items), 4),
        "labels_never_predicted": sorted(set(y_true) - set(y_pred)),
        "worst_labels": sorted(per_label, key=lambda l: (per_label[l], l))[:3],
    }


def render_report(report: dict) -> str:
    """Table markdown du rapport de baselines."""
    structure = report["structure"]
    level_fr = {"branch": "branche", "node": "nœud"}.get(report["level"], report["level"])
    lines = [
        f"# Baselines de la Phase 3 — niveau « {level_fr} »",
        "",
        f"Corpus : `{report['corpus']['path']}` (SHA-256 `{report['corpus']['sha256'][:12]}`), "
        f"{structure['rows']} paires, {structure['labels']} etiquettes, "
        f"{structure['groups']} scenarios (le plus reemploye {structure['group_max_reuse']} fois).",
        "",
        "| Baseline | Protocole | Macro-F1 moyenne | Ecart-type |",
        "|---|---|---:|---:|",
    ]
    labels = {
        "majority_grouped": "Majoritaire",
        "random_grouped": "Aleatoire (uniforme sur l'entrainement)",
        "lexical_centroid_grouped": "Lexicale (TF-IDF + centroide)",
        "lexical_centroid_naive": "Lexicale, plis naifs (controle de fuite)",
        "rules_full": ("A regles (dictionnaires de noeud ponderes IDF)"
                       if report["level"] == "node"
                       else "A regles (dictionnaires de famille ponderes IDF)"),
    }
    protocols = {
        "lexical_centroid_naive": "plis stratifies, sans groupes",
        "rules_full": "aucun entrainement, corpus entier",
    }
    order = ["majority_grouped", "random_grouped", "rules_full",
             "lexical_centroid_grouped", "lexical_centroid_naive"]
    for key in order:
        block = report["baselines"][key]
        protocol = protocols.get(key, "plis groupes par scenario")
        mean = block.get("macro_f1_mean", block.get("macro_f1"))
        std = block.get("macro_f1_std")
        if std is None and block.get("macro_f1_p2_5") is not None:
            std = f"IC 95 % [{block['macro_f1_p2_5']} ; {block['macro_f1_p97_5']}]"
        if std is None and block.get("accuracy") is not None:
            std = f"exactitude {block['accuracy']}"
        lines.append(f"| {labels[key]} | {protocol} | {mean} | {std if std is not None else '—'} |")

    lexicon = report.get("lexicon", {}).get("families", {})
    if lexicon:
        # Au niveau noeud, l'unite du dictionnaire est le noeud ; au niveau branche,
        # c'est la famille. La prose suit l'unite, sinon elle.describe autre chose.
        unite = "noeuds" if report["level"] == "node" else "familles"
        thin = sorted(lexicon, key=lambda f: (lexicon[f]["nodes"], f))[:3]
        detail = ", ".join(f"{f} ({lexicon[f]['nodes']} nœuds, {lexicon[f]['tokens']} jetons)" for f in thin)
        rules = report["baselines"]["rules_full"]
        never = rules.get("labels_never_predicted") or []
        rules_f1 = rules.get("macro_f1")
        random_mean = report["baselines"]["random_grouped"].get("macro_f1_mean")
        if rules_f1 is None or random_mean is None:
            verdict = "Mesure : macro-F1 non comparable ici (moyenne aleatoire indisponible)"
            conclusion = ("Sa place de reference basse dans le gate se decide contre le reste "
                          "du tableau.")
        elif rules_f1 < random_mean:
            verdict = (f"Mesure : elle est **inferieure a l'aleatoire** ({rules_f1} contre "
                       f"{random_mean} en moyenne)")
            conclusion = ("Une baseline a regles construite sur ces dictionnaires ne peut pas "
                          "servir de reference basse utile au gate sur ce corpus : elle est "
                          "battue par le tirage uniforme.")
        elif rules_f1 > random_mean:
            verdict = (f"Mesure : elle est **superieure a l'aleatoire** ({rules_f1} contre "
                       f"{random_mean} en moyenne)")
            conclusion = ("Sa place de reference basse dans le gate se decide contre le reste "
                          "du tableau, pas contre le seul tirage uniforme.")
        else:
            verdict = f"Mesure : elle egale le tirage uniforme ({rules_f1})"
            conclusion = ("Sa place de reference basse dans le gate se decide contre le reste "
                          "du tableau.")
        biggest = max(lexicon, key=lambda f: (lexicon[f]["tokens"], f))
        smallest = min(lexicon, key=lambda f: (lexicon[f]["tokens"], f))
        never_detail = f" ({', '.join(never)})" if never else ""
        lines += [
            "",
            f"Dictionnaires de la baseline a regles : {len(lexicon)} {unite} bâties sur les "
            f"titres et definitions des deux taxonomies Argumentum, **jamais** sur les champs "
            f"`example_*` (meme regle d'anti-circularite que les prompts de la tranche A). "
            f"Les trois plus maigres : {detail}.",
            "",
            "**Ce que la baseline a regles a montre, contre l'attente** : le prompt de generation "
            "portait le titre et la definition du nœud cible, donc un texte repris de sa propre "
            "definition devait etre compte juste par sa propre famille -- cette reserve annoncait "
            f"un chiffre *optimiste*. {verdict}, et {len(never)} etiquettes sur "
            f"{structure['labels']} ne sont jamais predites{never_detail}. "
            "Le canal de l'echo existe, mais un effet structurel le domine : le dictionnaire "
            f"de `{biggest}` ({lexicon[biggest]['tokens']} jetons) couvre plus de texte que "
            f"celui de `{smallest}` ({lexicon[smallest]['tokens']}), donc la regle favorise les "
            f"{unite} aux dictionnaires larges au detriment des autres. " + conclusion,
        ]
    leak = report["leakage"]
    if leak.get("gap") is not None:
        leak_line = (
            f"**Ecart de fuite mesure** : {leak['naive_mean']} (plis naifs) − "
            f"{leak['grouped_mean']} (plis groupes) = **{leak['gap']}** de macro-F1. "
            "C'est l'ecart observe entre les deux protocoles de plis : le recouvrement de "
            "scenario en est une cause possible, la composition et la taille des plis une "
            "autre -- l'ecart seul n'attribue rien."
        )
    else:
        leak_line = ("**Ecart de fuite mesure** : non calculable (moyenne manquante sur l'un "
                     "des deux protocoles).")
    node = report["node_level"]
    if node["measurable"]:
        node_line = (
            f"Niveau « nœud » : **{node['labels']} etiquettes pour {structure['rows']} paires** "
            f"(support maximal {node['support_max']}) — au-dessus du plancher de {node['floor']} "
            "par etiquette : **mesurable** sur ce corpus."
        )
    else:
        node_line = (
            f"Niveau « nœud » : **{node['labels']} etiquettes pour {structure['rows']} paires** "
            f"(support maximal {node['support_max']}) — sous le plancher de {node['floor']} par "
            "etiquette, donc **non mesurable** sur ce corpus. Le gate de Phase 3 exige une "
            "exactitude a la feuille exacte : elle demande un corpus ou chaque nœud porte "
            "plusieurs paires."
        )
    lines += ["", leak_line, "", node_line, ""]
    return "\n".join(lines)
