"""Chargement et curation GPU-free des traces SAE d'ICT-21 (strate 5, #5101).

Outille le notebook **ICT-21 -- SAETrajectoires** et tout l'aval S4 (#5102
LLMSubstrat, #5635 WorkspaceIgnition) : le pipeline GPU
(:mod:`scripts.extract_sae_traces`) stocke pour chaque token la representation
**sparse exhaustive** du SAE top-k officiel Qwen-Scope (indices + valeurs du
top-50). Toute activation hors top-50 vaut **exactement zero** par construction
du SAE top-k : la densification ici est donc *exacte*, pas une approximation.

Ce module est un **adaptateur mince** (precedent :mod:`ict.feature_dynamics`) :

* :func:`load_traces` -- recharge un ``.npz`` d'extraction (sans pickle) en
  structure par (jeu de prompts, index de prompt) ;
* :func:`densify` -- materialise [T, F] dense pour un sous-ensemble de
  features, depuis le sparse (ids, vals) ;
* :func:`mean_activation_by_set` -- vecteur d'activation moyenne [d_sae] par
  jeu de prompts, accumule depuis le sparse ;
* :func:`differential_features` -- selection top-K des features qui
  *discriminent les regimes* (variance inter-jeux de l'activation moyenne) :
  c'est le ``acts_topk`` (K~64) du schema amende de #5101 ;
* :func:`binarize_quantile` / :func:`states_from_panel` -- panel binarise
  (~10 features) -> codes d'etats discrets consommables par
  :func:`ict.synthesis.emergence_gain` (meme discipline de creditation que
  S1-S3, aucune complaisance nouvelle).

Numpy uniquement : AUCUN import torch ici (regle d'architecture de la serie,
le GPU est confine au script d'extraction).
"""

from __future__ import annotations

import json
import warnings
from pathlib import Path

import numpy as np

__all__ = [
    "load_traces",
    "densify",
    "mean_activation_by_set",
    "differential_features",
    "acts_topk_panels",
    "binarize_quantile",
    "states_from_panel",
    # Garde-fous cross-echelle (9B/W64K <-> 2B/W32K)
    "resolve_capture_layer",
    "check_sae_model_match",
    "check_sae_pairing",
    "assert_bf16_readout",
    "assert_sae_topk_compatible",
    "trace_filename",
    # Hysteresis multi-passes (limite 1 du pilote ICT-42, #8236)
    "ramp_alpha",
]


# --------------------------------------------------------------------------- #
# Chargement
# --------------------------------------------------------------------------- #
def _load_npz_unchecked(path: str | Path) -> tuple[dict, dict[tuple[str, int], dict]]:
    """Lit un ``.npz`` et retourne ``(meta, prompts)`` SANS validation contrat.

    Fonction interne partagee entre :func:`load_traces` (SAE) et le chargeur
    J-Lens (:mod:`ict.jlens_traces`) : la validation du contrat v1 et
    l'enforcement d'instrument sont faits par l'appelant, PAS ici. Cela
    evite que :func:`ict.jlens_traces.load_traces` (qui appelle historiquement
    le chargeur SAE via delegation) refuse systematiquement les traces
    J-Lens au premier controle d'instrument.
    """
    data = np.load(Path(path), allow_pickle=False)
    meta = json.loads(str(data["__meta__"]))
    prompts: dict[tuple[str, int], dict] = {}
    for key in data.files:
        if key == "__meta__":
            continue
        set_name, idx, field = key.rsplit("__", 2)
        entry = prompts.setdefault((set_name, int(idx)), {})
        if field == "topk_ids":
            entry["ids"] = data[key].astype(np.int32)
        elif field == "topk_vals":
            entry["vals"] = data[key].astype(np.float32)
        elif field == "tokens":
            entry["tokens"] = data[key]
    for (set_name, idx), entry in prompts.items():
        missing = {"ids", "vals"} - set(entry)
        if missing:
            raise ValueError(f"trace {set_name}__{idx} incomplete : manque {missing}")
        n_bad = int((~np.isfinite(entry["vals"])).sum())
        if n_bad:
            # Defaut BOS-inf du run 8B (#12388) : une trace portant des vals
            # non-finies contamine les panneaux differentiels. Le producteur
            # (extract_sae_traces.py corrige) exclut ces positions a la
            # capture — une trace qui en porte est ANTERIEURE au correctif.
            raise ValueError(
                f"trace {set_name}__{idx} : {n_bad} vals non-finies — trace "
                f"pre-correctif (#12388), regenerer via extract_sae_traces.py "
                f"a jour (il exclut les positions non-finies a la capture)")
    return meta, prompts


def load_traces(path: str | Path, *, strict: bool = False) -> dict:
    """Recharge un ``.npz`` produit par ``scripts/extract_sae_traces.py``.

    Retourne ``{"meta": dict, "prompts": {(set_name, i): {"ids", "vals",
    "tokens"}}}`` avec ``ids`` [T, k] int32, ``vals`` [T, k] float32 (depuis
    float16), ``tokens`` [T] str. Aucun ``allow_pickle`` requis.

    Validation du **contrat de trace v1** (:mod:`ict.trace_contract`) :
    appelle :func:`ict.trace_contract.validate_manifest` puis
    :func:`ict.trace_contract.enforce_instrument` avec ``expected="sae"``.
    Toute trace ``meta['instrument'] == 'jlens'`` (ou un manifeste sans
    ``instrument`` et sans ``lens`` legacy) est REFUSEE avec un diagnostic
    actionnable -- c'est l'acceptance #1 anti-melange du ticket #15476.

    Le parametre ``strict`` (defaut ``False``) regle la rigueur du contrat :
    ``False`` accepte les manifestes historiques (sans ``instrument`` declare
    ou avec le seul champ legacy ``meta['lens']='sae'``), ``True`` exige un
    manifeste complet conforme au contrat v1. Les notebooks existants
    chargent en ``strict=False`` ; les extracteurs GPU neuf et les tests
    du contrat chargent en ``strict=True``.
    """
    meta, prompts = _load_npz_unchecked(path)
    # Contrat v1 : validation + anti-melange (acceptance #1).
    # Import local pour eviter tout cycle d'import (trace_contract ne depend
    # de rien du package, sae_traces trace_contract ne depend pas de sae_traces).
    from .trace_contract import validate_manifest, enforce_instrument
    # ``expected="sae"`` declare au contrat l'intention du chargeur : un
    # manifeste strictement minimal (juste d_sae, k, layer, sans
    # discriminant declare) sera accepte avec
    # UserWarning plutot que REFUSE comme un melange silencieux.
    meta = validate_manifest(meta, strict=strict, expected="sae")
    enforce_instrument(meta, "sae")
    return {"meta": meta, "prompts": prompts}


# --------------------------------------------------------------------------- #
# Densification exacte depuis le sparse top-k
# --------------------------------------------------------------------------- #
def densify(ids: np.ndarray, vals: np.ndarray, feature_ids: np.ndarray) -> np.ndarray:
    """Materialise [T, F] dense pour ``feature_ids``, exact par construction.

    Une feature absente du top-50 d'un token a une activation exactement nulle
    (SAE top-k) : aucun biais de troncature.
    """
    feature_ids = np.asarray(feature_ids, dtype=np.int64)
    T = ids.shape[0]
    dense = np.zeros((T, feature_ids.size), dtype=np.float32)
    if feature_ids.size == 0:
        return dense
    # Une feature demandee plusieurs fois doit remplir chacune de ses colonnes.
    unique, inverse = np.unique(feature_ids, return_inverse=True)
    compact = np.zeros((T, unique.size), dtype=np.float32)
    pos = np.searchsorted(unique, ids)
    pos = np.clip(pos, 0, unique.size - 1)
    hit = unique[pos] == ids
    rows = np.broadcast_to(np.arange(T)[:, None], ids.shape)
    compact[rows[hit], pos[hit]] = vals[hit]
    return compact[:, inverse]


def mean_activation_by_set(traces: dict, *, skip: int = 0,
                            only_prompts: tuple[int, ...] | None = None
                            ) -> dict[str, np.ndarray]:
    """Activation moyenne [d_sae] par jeu de prompts, accumulee du sparse.

    `skip` retire les `skip` premieres positions de chaque sequence ;
    `only_prompts` ne conserve que les prompts d'index indique (une
    **moitie** des prompts d'un jeu : le transfert sur textes disjoints).
    Sans ces deux options, le comportement est celui de la mesure scellee :
    tous les tokens du jeu sont accumules, chaque token compte une fois.
    """
    d_sae = int(traces["meta"]["d_sae"])
    sums: dict[str, np.ndarray] = {}
    counts: dict[str, int] = {}
    for (set_name, index), entry in traces["prompts"].items():
        if only_prompts is not None and index not in only_prompts:
            continue
        ids = entry["ids"][skip:]
        vals = entry["vals"][skip:]
        if ids.shape[0] == 0:
            continue
        acc = sums.setdefault(set_name, np.zeros(d_sae, dtype=np.float64))
        np.add.at(acc, ids.ravel(), vals.ravel().astype(np.float64))
        counts[set_name] = counts.get(set_name, 0) + ids.shape[0]
    return {s: (acc / counts[s]).astype(np.float32) for s, acc in sums.items()}


def differential_features(traces: dict, k: int = 64, *, skip: int = 0) -> np.ndarray:
    """Top-``k`` features par variance inter-jeux de l'activation moyenne.

    C'est la selection ``acts_topk`` du schema amende de #5101 : les features
    qui *discriminent les regimes* (code vs prose vs dialogue...), pas les plus
    actives en absolu (qui seraient dominees par la ponctuation/le formatage).

    Les colonnes a score non fini (une seule activation ``inf``/``NaN`` en
    amont suffit) sont **exclues** du classement et signalees par
    ``RuntimeWarning`` : sans ce garde, ``var`` rend ``inf``/``NaN`` pour ces
    colonnes et ``argsort()[::-1]`` les promeut **en tete** du top-k au lieu
    de les ecarter — une donnee polluee devient une corruption de classement
    invisible (#12560 : facteur 3,3 sur ``overlap_diff64`` des traces 8B).
    S'il reste moins de ``k`` colonnes finies, la sortie est tronquee d'autant.

    Avec **moins de 2 jeux de prompts** la variance inter-jeux est
    *identiquement nulle* : ``argsort`` sur un vecteur de zeros rend alors un
    panel determine par l'**ordre des indices**, independant des activations —
    un classement qui ne classe rien, et silencieux. Le cas est **mesure** et
    signale par ``RuntimeWarning`` (cf. grille critique d'ICT-21, #16750) :
    ``case3/confab_faux``, un seul jeu, rend le **meme** panel pour des traces
    dont le nombre de tokens varie de 152 a 179, et trois jeux de donnees
    **disjoints** -- dont un a activations nulles -- rendent aussi ce meme
    panel.

    L'ordre exact rendu n'est **pas** un contrat : sur des scores tous nuls, le
    departage des ex aequo appartient a l'implementation du tri, et deux
    versions de numpy ne rendent pas la meme queue de liste (mesure 2026-09-21 :
    ``[511, 510, 509, ...]`` en numpy 2.4.6 contre ``[511, 510, 161, ...]`` en
    2.2.6). C'est pourquoi le test associe verifie l'**egalite entre jeux de
    donnees**, jamais une liste litterale.
    """
    means = mean_activation_by_set(traces, skip=skip)
    stack = np.stack(list(means.values()))               # [n_sets, d_sae]
    score = stack.var(axis=0)
    if stack.shape[0] < 2:
        warnings.warn(
            f"differential_features : {stack.shape[0]} seul(s) jeu(x) de prompts "
            "-- la variance INTER-JEUX est identiquement nulle, donc le panel "
            "rendu ne depend PAS des donnees (argsort sur des zeros : ordre des "
            "indices). Il n'est pas un panel differentiel : utiliser >= 2 jeux, "
            "ou un autre critere de selection.",
            RuntimeWarning, stacklevel=2)
    finite = np.isfinite(score)
    if not finite.all():
        warnings.warn(
            f"differential_features : {int(np.count_nonzero(~finite))} colonne(s) "
            "a score non fini (activation inf/NaN en amont) exclue(s) du "
            "classement — la trace est polluee, corriger la cause avant "
            "d'interpreter le top-k.",
            RuntimeWarning, stacklevel=2)
    finite_idx = np.flatnonzero(finite)
    order = finite_idx[np.argsort(score[finite_idx])[::-1][:k]]
    return order.astype(np.int64)


def acts_topk_panels(traces: dict, feature_ids: np.ndarray) -> dict[tuple[str, int], np.ndarray]:
    """Panels denses [T, K] float32 par prompt pour ``feature_ids`` (schema amende)."""
    return {key: densify(e["ids"], e["vals"], feature_ids)
            for key, e in traces["prompts"].items()}


# --------------------------------------------------------------------------- #
# Panel binarise -> etats discrets (consommable par ict.synthesis)
# --------------------------------------------------------------------------- #
def binarize_quantile(dense: np.ndarray, q: float = 0.5) -> np.ndarray:
    """Binarise [T, F] par seuil au quantile ``q`` des valeurs POSITIVES de
    chaque feature (les zeros structurels du top-k n'ecrasent pas le seuil).

    Une feature jamais active sur la fenetre reste toute a False.
    """
    if not 0.0 <= q < 1.0:
        raise ValueError(f"quantile q={q} hors [0, 1)")
    T, F = dense.shape
    bits = np.zeros((T, F), dtype=bool)
    for j in range(F):
        col = dense[:, j]
        pos = col[col > 0]
        if pos.size == 0:
            continue
        bits[:, j] = col > np.quantile(pos, q)
    return bits


def states_from_panel(bits: np.ndarray) -> np.ndarray:
    """Encode chaque ligne binaire en un code d'etat entier (bit-packing).

    Limite volontaire a 20 features (2^20 etats) : au-dela, l'estimation de
    TPM d':func:`ict.synthesis.emergence_gain` n'aurait de toute facon plus
    aucun support statistique sur quelques milliers de tokens.
    """
    T, F = bits.shape
    if F > 20:
        raise ValueError(f"panel a {F} features : bit-packing limite a 20 "
                         "(explosion d'etats vs support statistique)")
    weights = (1 << np.arange(F)).astype(np.int64)
    return bits.astype(np.int64) @ weights


# --------------------------------------------------------------------------- #
# Garde-fous cross-echelle (9B/W64K <-> 2B/W32K) — #5105 / #7396
#
# Ces quatre fonctions sont volontairement pures (aucun torch, aucun reseau) :
# elles decrivent le contrat d'une extraction SAE, donc elles doivent etre
# testables sans GPU, et le script d'extraction les consomme au lieu de
# reimplementer les memes verifications en ligne.
# --------------------------------------------------------------------------- #
def resolve_capture_layer(n_layers: int,
                          layer: int | None = None,
                          layer_frac: float | None = None) -> dict:
    """Resout la couche de capture et rend sa **profondeur relative**.

    Le piege que cette fonction existe pour fermer : ``--layer 16`` est
    silencieusement comparable a lui-meme d'une echelle a l'autre alors qu'il
    ne l'est pas. Sur ``Qwen3.5-9B-Base`` (32 couches) la couche 16 est le
    mi-reseau ; sur ``Qwen3.5-2B-Base`` (24 couches) c'est **deux tiers** de la
    profondeur. Un differentiel de features entre les deux melangerait alors
    l'effet cherche et un simple artefact de profondeur, **sans jamais lever
    d'erreur** — le mode de defaillance le plus couteux qui soit.

    Passer ``layer_frac`` rend l'intention explicite et transposable :
    ``0.5`` donne 16 sur le 9B (16/31) et 12 sur le 2B (12/23).

    Exactement un des deux parametres doit etre fourni.
    """
    if (layer is None) == (layer_frac is None):
        raise ValueError("fournir exactement un de layer / layer_frac "
                         f"(recu layer={layer}, layer_frac={layer_frac})")
    if n_layers is None or n_layers < 1:
        raise ValueError(f"n_layers invalide : {n_layers!r} — la config du "
                         "modele n'expose pas num_hidden_layers")
    if layer_frac is not None:
        if not 0.0 <= layer_frac <= 1.0:
            raise ValueError(f"layer_frac={layer_frac} hors [0, 1]")
        layer = int(round(layer_frac * (n_layers - 1)))
    if not 0 <= layer < n_layers:
        raise ValueError(
            f"couche {layer} hors bornes : ce modele a {n_layers} couches "
            f"(indices 0-{n_layers - 1}). Le defaut 16 vise le mi-reseau d'un "
            "modele 32 couches ; pour une autre echelle, preferer "
            "--layer-frac 0.5.")
    return {"layer": int(layer),
            "n_layers": int(n_layers),
            "layer_frac": round(layer / (n_layers - 1), 4) if n_layers > 1 else 0.0}


def check_sae_model_match(sae_d_model: int, model_d_model: int,
                          sae_repo: str = "", model: str = "") -> None:
    """Verifie que le SAE encode bien le residual stream de CE modele.

    Remplace un ``assert`` nu : un ``assert`` disparait sous ``python -O`` et
    son message n'indiquait pas quoi corriger. La confusion realiste, une fois
    deux echelles en jeu, est de garder le SAE 9B/W64K (d_model 4096) en
    changeant le modele pour le 2B (d_model 2048) — le produit ``h @ W_enc.T``
    echouerait alors sur une erreur de forme torch illisible.
    """
    if int(sae_d_model) != int(model_d_model):
        raise ValueError(
            f"d_model incompatible : le SAE {sae_repo or '(?)'} encode "
            f"{sae_d_model} dimensions, le modele {model or '(?)'} en produit "
            f"{model_d_model}. Apparier les familles : "
            "Qwen3.5-9B-Base <-> SAE-Res-Qwen3.5-9B-Base-W64K-*, "
            "Qwen3.5-2B(-Base) <-> SAE-Res-Qwen3.5-2B-Base-W32K-*.")


def normalize_model_id(model: str) -> str:
    """Identifiant de modele normalise, pour comparer deux noms HF.

    ``"Qwen/Qwen3-1.7B-Base"`` et ``"qwen3-1.7b-base"`` doivent se reconnaitre
    comme le meme modele ; le prefixe d'organisation, les tirets, les
    soulignes et les espaces ne portent aucune information ici.
    """
    name = str(model or "").strip().lower()
    if "/" in name:
        name = name.rsplit("/", 1)[-1]
    return (name.replace("-", "").replace("_", "").replace(" ", "")
            .replace(".", ""))


def check_sae_pairing(sae_cfg: dict, model_facts: dict, model: str,
                      sae_repo: str = "", allow_sibling: bool = False,
                      base_facts: dict | None = None,
                      lineage: str | None = None) -> dict:
    """Verifie que le SAE et le modele vise relevent de la meme famille.

    :func:`check_sae_model_match` ne compare que ``d_model``. C'est
    insuffisant, et le defaut est **mesure** : ``Qwen/Qwen3-1.7B-Base`` et
    ``Qwen/Qwen3.5-2B-Base`` ont tous deux ``d_model = 2048``, mais 28
    couches contre 24. Un SAE appris sur le 1,7 B applique au 2 B passe donc
    la garde existante et lit des features a la **mauvaise profondeur**, sans
    lever la moindre erreur.

    Cette garde compare trois choses :

    * l'**identite exacte** du modele que le SAE a appris
      (``sae_cfg["base_model"]``) ;
    * en mode jumeau, la **lignee declaree** par la carte du modele vise
      (balise HF ``base_model:finetune:<base>``) -- elle doit designer le
      modele que le SAE a appris, pas un cousin de meme taille ;
    * l'**architecture** : ``d_model``, nombre de couches, taille de
      vocabulaire.

    Deux modes sont possibles :

    ``exact``
        le modele vise est celui sur lequel le SAE a ete appris. Les
       wiches doivent concorder : un ``config.json`` qui contredit la fiche
        du modele est refuse.
    ``sibling``
        le modele vise est un **jumeau** du modele de base (meme
        architecture, poids differents : c'est le transfert de sonde que
        #35181 veut mesurer). Ce mode n'est accessible qu'avec
        ``allow_sibling=True``, et il exige *deux* preuves : la lignee
        declaree, et l'egalite d'architecture avec le modele de base.

    Parameters
    ----------
    sae_cfg : dict
        ``config.json`` du depot SAE (cles ``base_model``, ``d_model``,
        ``num_layers``).
    model_facts : dict
        Faits d'architecture du modele vise : ``d_model``, ``n_layers``,
        ``vocab_size`` (``None`` si inconnu).
    model : str
        Identifiant HF du modele vise.
    sae_repo : str
        Depot SAE, pour le message d'erreur.
    allow_sibling : bool
        Autorise le mode jumeau. Sans lui, tout modele autre que celui du
        SAE est refuse.
    base_facts : dict | None
        Faits d'architecture du **modele de base** (celui du SAE). Requis en
        mode jumeau : l'egalite d'architecture se verifie base contre vise.
    lineage : str | None
        Modele de base declare par la carte du modele vise (balise HF
        ``base_model:``). Requis en mode jumeau.

    Returns
    -------
    dict
        Verdict : ``mode``, ``base_model``, ``model``, ``d_model``,
        ``n_layers``, ``vocab_size``.

    Raises
    ------
    ValueError
        Si l'appariement n'est pas etabli, avec le remedy dans le message.
    """
    base_model = str((sae_cfg or {}).get("base_model") or "")
    if not base_model:
        raise ValueError(
            f"le config.json du SAE {sae_repo or '(?)'} ne dit pas sur quel "
            "modele il a ete appris (cle 'base_model' absente) : "
            "l'appariement ne peut pas etre verifie, donc il n'est pas "
            "suppose. Utiliser un depot Qwen-Scope (qui publie cette cle) "
            "ou passer explicitement par un chemin verifie a la main.")

    sae_d_model = int((sae_cfg or {}).get("d_model") or 0)
    sae_n_layers = int((sae_cfg or {}).get("num_layers") or 0)

    if normalize_model_id(base_model) == normalize_model_id(model):
        # Mode exact : leswiches doivent concorder avec la fiche du modele.
        if sae_d_model and int(model_facts.get("d_model") or 0) != sae_d_model:
            raise ValueError(
                f"contradiction : le SAE {sae_repo} declare d_model="
                f"{sae_d_model} mais le modele {model} en produit "
                f"{model_facts.get('d_model')}.")
        if sae_n_layers and int(model_facts.get("n_layers") or 0) != sae_n_layers:
            raise ValueError(
                f"contradiction : le SAE {sae_repo} a ete appris sur "
                f"{sae_n_layers} couches, le modele {model} en a "
                f"{model_facts.get('n_layers')}.")
        return {"mode": "exact", "base_model": base_model, "model": model,
                "d_model": sae_d_model, "n_layers": sae_n_layers,
                "vocab_size": model_facts.get("vocab_size")}

    if not allow_sibling:
        raise ValueError(
            f"le SAE {sae_repo} a ete appris sur {base_model}, pas sur "
            f"{model}. Refus par defaut : appliquer un SAE a un autre modele "
            "est une mesure, pas une approximation. Si {model} est le "
            "**jumeau** de {base_model} (meme architecture, poids "
            "differents) et que le transfert est l'objet de la mesure, "
            "passer --allow-sibling : la garde verifiera alors la lignee "
            "declaree et l'egalite d'architecture.")

    # Mode jumeau : deux preuves exigees.
    if not lineage:
        raise ValueError(
            f"mode jumeau refuse : la carte de {model} ne declare aucun "
            f"modele de base (balise HF 'base_model:'), donc rien ne prouve "
            f"que {model} descend de {base_model}. Sans cette preuve, "
            "--allow-sibling autoriserait n'importe quel appariement.")
    if normalize_model_id(lineage) != normalize_model_id(base_model):
        raise ValueError(
            f"mode jumeau refuse : {model} declare descendre de {lineage}, "
            f"or le SAE {sae_repo} a ete appris sur {base_model}. Ce sont "
            "deux lignees differentes : la sonde ne transfererait pas.")
    if base_facts is None:
        raise ValueError(
            f"mode jumeau refuse : l'architecture du modele de base "
            f"({base_model}) est inconnue, donc l'egalite avec {model} ne "
            "peut pas etre verifiee.")
    for key, label in (("d_model", "d_model"),
                       ("n_layers", "nombre de couches"),
                       ("vocab_size", "taille de vocabulaire")):
        base_value = base_facts.get(key)
        model_value = model_facts.get(key)
        if base_value is None or model_value is None:
            continue
        if int(base_value) != int(model_value):
            raise ValueError(
                f"mode jumeau refuse : {label} different entre {base_model} "
                f"({base_value}) et {model} ({model_value}). Deux modeles "
                "d'architecture differente ne sont pas des jumeaux, meme si "
                "un seul d_model coincide.")
    return {"mode": "sibling", "base_model": base_model, "model": model,
            "d_model": sae_d_model, "n_layers": sae_n_layers,
            "vocab_size": model_facts.get("vocab_size")}


def assert_bf16_readout(quantization_config: object | None,
                        allow_quantized: bool = False) -> None:
    """Refuse une lecture SAE sur un modele charge quantifie.

    Les SAE Qwen-Scope ont ete entraines sur le residual stream **pleine
    precision** du modele *Base*. Lire les features d'un modele post-entraine
    charge en 4-bit et les comparer a une base bf16 produirait un differentiel
    indiscernable de l'erreur d'arrondi de la quantification : le resultat
    aurait l'air d'un effet de post-training alors qu'il mesurerait NF4.

    Le regime correct pour l'arc PT-12 est dissocie : QLoRA (base gelee 4-bit,
    adapters bf16) pour la **boucle d'entrainement**, puis rechargement en
    **bf16** — base + adapters fusionnes — pour la **lecture SAE**.

    ``allow_quantized=True`` reste possible pour une exploration assumee, mais
    doit etre demande explicitement et ecrit dans les metadonnees de la trace.
    """
    if quantization_config is not None and not allow_quantized:
        raise ValueError(
            "modele charge quantifie (quantization_config present) : la "
            "lecture SAE exige bf16. Les SAE sont entraines sur le residual "
            "stream pleine precision, donc un differentiel mesure en 4-bit "
            "melangerait l'effet du post-training et l'erreur d'arrondi NF4. "
            "Recharger base+adapters fusionnes en bf16, ou passer "
            "--allow-quantized-readout pour une exploration assumee.")


def w_dec_needs_transpose(w_dec_shape: tuple[int, int], d_model: int) -> bool:
    """Decide si un ``W_dec`` de checkpoint doit etre transpose vers [d_sae, d_model].

    Layout heterogene des releases Qwen-Scope (mesure firsthand #12940) : les
    checkpoints W32K (1.7B et 2B) stockent ``W_dec`` en **[d_model, d_sae]**
    (p.ex. (2048, 32768)), alors que l'indexation par feature — le hook de
    clamp Gate 24 comme la reconstruction — exige ``W_dec[feature_ids] =
    directions [C, d_model]``, donc un stockage **[d_sae, d_model]**. Sans
    normalisation, un clamp_id > d_model leve un IndexError immediat, et tout
    clamp_id < d_model soustrait des **dimensions du residual stream** au lieu
    des directions decodees des features visees — faux en silence.

    Le layout du 9B/W64K n'est pas sondable localement (checkpoint absent du
    cache) : cette garde rend la question muette pour la correction — les deux
    layouts sont acceptes — mais le boolean retourne reste journalise par le
    producteur pour la confirmation pre-Gate-24.

    Le cas carre (d_model == d_sae) est refuse : la forme seule ne permet plus
    de lever l'ambiguite, transposer « au cas ou » reviendrait a parier.
    (Aucune release visee n'est carree : 2048 vs 32768/65536.)
    """
    rows, cols = int(w_dec_shape[0]), int(w_dec_shape[1])
    if rows == d_model and cols != d_model:
        return True
    if cols == d_model and rows != d_model:
        return False
    raise ValueError(
        f"layout W_dec ambigue {w_dec_shape} pour d_model={d_model} : ni "
        f"[d_model, d_sae] ni [d_sae, d_model] ne se deduit de la forme seule "
        "(cas carre). Verifier le layout de la release a la main avant le "
        "Gate 24.")


# --------------------------------------------------------------------------- #
# Garde-fou cross-L0 (L0_50 <-> L0_100) — etape 2 PT-12 (#10289)
#
# Meme modele, meme d_sae (32 768), mais le top-k officiel du SAE change
# (50 vs 100). Si le script d'extraction encode en top-k=50 sur un SAE
# officiellement L0_100, on perd la moitie des activations et la lecture
# n'est plus comparable a la release officielle — sans erreur, juste une
# mesure degradee. Cette garde refuse systematiquement le desaccord.
# --------------------------------------------------------------------------- #
def assert_sae_topk_compatible(k_sae: int, k_requested: int) -> None:
    """Refuse un encodage top-k qui ne respecte pas le k officiel du SAE.

    Le defaut silencieux que cette fonction ferme : passer ``k=50`` a
    :func:`sae_encode_topk` sur un depot ``L0_100`` ne leve pas d'erreur,
    ``torch.topk`` rend simplement les 50 premieres activations sur 100,
    et tout le reste du pipeline (densification, panel, sortie) tourne
    une mesure **a la moitie de la largeur officielle** — silencieusement,
    sans bandeau, sans garde-fou. C'est exactement le mode de defaillance
    que la note PT-12 de #10289 pointe comme « piege a ne pas rater ».

    La garde impose -- et la garde seule -- que ``k_requested`` egale
    ``k_sae`` (le ``k`` du ``config.json`` du depot SAE). Une exception
    documentee (``--allow-k-override``) est implementee cote CLI dans
    ``extract_sae_traces.py`` pour permettre un encodage non comparable a
    la release (usage recherche explicite uniquement).
    """
    if int(k_sae) != int(k_requested):
        raise ValueError(
            f"top-k incompatible : le SAE est officiellement k={k_sae} (sa "
            f"config.json), la requete est k={k_requested}. Encodage "
            f"silencieusement degrade sinon (top-{k_requested} sur "
            f"top-{k_sae}), sortie non comparable a la release officielle. "
            f"Deux repos distincts sur le meme modele : "
            f"Qwen/SAE-Res-Qwen3.5-2B-Base-W32K-L0_50 (k=50) et "
            f"Qwen/SAE-Res-Qwen3.5-2B-Base-W32K-L0_100 (k=100). "
            f"Realigner --k ou --sae-repo et relancer.")


def ramp_alpha(n_tokens: int, cycles: int = 1, peak: float = 1.0) -> np.ndarray:
    """Profil triangulaire periodique d'intensite alpha(t) — hysteresis
    multi-passes du pilote ICT-42 (limite 1, #8236).

    Le protocole d'inoculation statique applique un alpha CONSTANT a tout le
    contexte : il ne peut pas distinguer une representation qui suit
    instantanement la perturbation d'une representation qui la MEMORISE. La
    limite 1 du pilote demande l'**insertion contrastive sequentielle** —
    inoculer, relacher, re-inoculer le meme contexte — c'est-a-dire un alpha
    dependant du token : montee lineaire 0 -> peak, descente peak -> 0, le
    tout repete ``cycles`` fois sur les ``n_tokens`` tokens du prompt. A
    position egale dans le cycle (donc a alpha egal), la divergence de la
    branche montante vs descendante mesure la memoire du residu : c'est
    l'hysteresis.

    Numpy pur, sans GPU : le pipeline d'extraction materialise ce profil par
    prompt (tableau ``{set}__{i}__alpha`` aligne sur les tokens finis) pour
    que le banc d'analyse GPU-free trace divergence(t) contre alpha(t) sans
    re-deriver la phase.

    Parameters
    ----------
    n_tokens : int
        Nombre de tokens du prompt (>= 1). Le profil couvre le prompt ENTIER :
        chaque prompt vit ses propres ``cycles`` complets, quelle que soit sa
        longueur — la phase est relative au prompt, pas au corpus.
    cycles : int
        Nombre de cycles montee+descente (>= 1). ``cycles=2`` realise
        litteralement « inoculer, relacher, re-inoculer ».
    peak : float
        Amplitude maximale dans (0, 1] — meme bornes que ``--clamp-scale`` :
        1.0 = annulation complete des features du panel au sommet, >1
        sur-clamperait (signe inverse de la contribution decodee).

    Returns
    -------
    numpy.ndarray
        ``[n_tokens]`` float32, valeurs dans [0, peak]. Le premier token vaut
        0 et le dernier tend vers 0 (fin de descente du dernier cycle) : le
        prompt demarre et finit NON inocule, l'etat final mesure le retour
        (ou le non-retour) a l'etat initial.
    """
    if n_tokens < 1:
        raise ValueError(f"n_tokens >= 1 requis (recu {n_tokens}).")
    if int(cycles) != cycles or cycles < 1:
        raise ValueError(f"cycles entier >= 1 requis (recu {cycles}).")
    if not 0.0 < peak <= 1.0:
        raise ValueError(f"peak dans (0, 1] requis (recu {peak}) : >1 "
                         "sur-clampe, signe inverse de la contribution decodee.")
    t = np.arange(n_tokens, dtype=np.float64)
    u = np.mod(t * float(cycles) / float(n_tokens), 1.0)   # phase dans le cycle
    alpha = peak * np.where(u < 0.5, 2.0 * u, 2.0 * (1.0 - u))
    alpha = np.clip(alpha, 0.0, peak)
    return alpha.astype(np.float32)


def ramp_band_mask(n_tokens: int, cycles: int, cycle_idx: int, branch: str,
                   band: int, n_bands: int, peak: float = 1.0) -> np.ndarray:
    """Masque des positions ou la rampe visite une bande donnee (temoin
    negatif ICT-42e, #20772 / #20985).

    Le temoin negatif exige un regime ou l'histoire ne peut pas jouer : le
    clamp est reinitialise a chaque passe (pilote ICT-42), la perturbation
    n'ayant lieu QUE sur la plage de tokens d'une bande de la rampe. Ce
    masque est la geometrie de ce regime : il marque, pour la branche
    ``montee`` ou ``descente`` du cycle ``cycle_idx`` de la rampe
    :func:`ramp_alpha` (meme ``cycles``, meme ``peak``), les positions dont
    l'intensite rampante tombe dans la bande ``band`` — l'intervalle
    semi-ouvert ``[(band-1)*peak/n_bands, band*peak/n_bands)`` —
    ferme en ``peak`` pour la bande haute (le sommet exact appartient a une
    bande).

    Le prefixe AVANT la bande est vierge par construction (alpha nul hors
    bande au moment du temoin), et la bande porte une intensite constante
    egale a ``band/n_bands`` (le niveau de la grille const-alpha du pilote
    quand ``n_bands=4`` : {0.25, 0.5, 0.75, 1.0} — l'appariement de 42d sans
    son arrondi +-0.125). L'aire d'hysterese mesuree sur des passes
    reinitialisees doit etre NULLE si l'aire de 42c vient de l'histoire ;
    non nulle, c'est la position qui la porte.

    Parameters
    ----------
    n_tokens : int
        Longueur du prompt (>= 1) — la geometrie est relative au prompt,
        comme la rampe.
    cycles : int
        Nombre de cycles de la rampe de reference (>= 1), meme valeur que
        le ``--clamp-ramp`` qui a produit la trace etudiee.
    cycle_idx : int
        Cycle vise, 1-based (``1`` = premier cycle, comme la prose de 42c).
    branch : str
        ``"montee"`` ou ``"descente"`` — premiere ou seconde moitie du
        cycle, meme vocabulaire que les carnets.
    band : int
        Bande d'intensite visee, 1-based (1 = plus basse).
    n_bands : int
        Decoupage de [0, peak] en bandes (>= 2 : une seule bande serait la
        rampe entiere, pas un temoin).
    peak : float
        Amplitude de la rampe de reference, dans (0, 1].

    Returns
    -------
    numpy.ndarray
        ``[n_tokens]`` bool.
    """
    if n_tokens < 1:
        raise ValueError(f"n_tokens >= 1 requis (recu {n_tokens}).")
    if int(cycles) != cycles or cycles < 1:
        raise ValueError(f"cycles entier >= 1 requis (recu {cycles}).")
    if not 0.0 < peak <= 1.0:
        raise ValueError(f"peak dans (0, 1] requis (recu {peak}) : >1 "
                         "sur-clampe, signe inverse de la contribution decodee.")
    if int(cycle_idx) != cycle_idx or not 1 <= cycle_idx <= cycles:
        raise ValueError(f"cycle_idx entier 1..{cycles} requis (recu {cycle_idx}).")
    if branch not in ("montee", "descente"):
        raise ValueError(f"branch in ('montee', 'descente') requis (recu {branch!r}).")
    if int(n_bands) != n_bands or n_bands < 2:
        raise ValueError(f"n_bands entier >= 2 requis (recu {n_bands}) : une "
                         "seule bande couvrirait la rampe entiere, pas un temoin.")
    if int(band) != band or not 1 <= band <= n_bands:
        raise ValueError(f"band entier 1..{n_bands} requis (recu {band}).")
    t = np.arange(n_tokens, dtype=np.float64)
    phase = t * float(cycles) / float(n_tokens)          # cycles ecoules en t
    u = np.mod(phase, 1.0)                               # phase dans le cycle
    tri = peak * np.where(u < 0.5, 2.0 * u, 2.0 * (1.0 - u))
    tri = np.clip(tri, 0.0, peak)
    cycle_of_t = np.floor(phase).astype(int)
    asc = u < 0.5
    lo = (band - 1) * peak / float(n_bands)
    hi = band * peak / float(n_bands)
    # Bande haute FERMEE en peak : le sommet exact de la rampe (u = 0.5,
    # tri = peak) doit appartenir a une bande, sinon la partition des passes
    # temoins oublie le token le plus inocule de toutes.
    in_band = (tri <= peak) if band == n_bands else (tri < hi)
    mask = ((cycle_of_t == cycle_idx - 1)
            & (asc if branch == "montee" else ~asc)
            & (tri >= lo) & in_band)
    return mask


def witness_alpha(n_tokens: int, mask: np.ndarray, level: float) -> np.ndarray:
    """Profil alpha du temoin negatif : constant sur le masque, nul ailleurs.

    Complement d'execution de :func:`ramp_band_mask` : la passe temoin
    inocule a intensite ``level`` UNIQUEMENT sur les positions masquees (la
    bande), le reste du prompt reste vierge. Le niveau protocolaire est
    ``band / n_bands`` (grille const-alpha du pilote), mais il reste un
    parametre explicite pour ne pas lier la construction du profil a une
    convention de numerotation.

    Parameters
    ----------
    n_tokens : int
        Longueur du prompt (>= 1).
    mask : numpy.ndarray
        ``[n_tokens]`` bool — typiquement la sortie de :func:`ramp_band_mask`.
    level : float
        Intensite appliquee sur la bande, dans (0, 1] (meme bornes que le
        clamp : 0 rendrait la passe trivialement identique a la reference,
        >1 sur-clamperait).

    Returns
    -------
    numpy.ndarray
        ``[n_tokens]`` float32, valeurs dans {0.0, level}.
    """
    if n_tokens < 1:
        raise ValueError(f"n_tokens >= 1 requis (recu {n_tokens}).")
    mask = np.asarray(mask)
    if mask.shape != (n_tokens,) or mask.dtype != np.bool_:
        raise ValueError(f"mask [n_tokens] bool requis (recu shape "
                         f"{mask.shape}, dtype {mask.dtype}).")
    if not 0.0 < level <= 1.0:
        raise ValueError(f"level dans (0, 1] requis (recu {level}).")
    return (mask * float(level)).astype(np.float32)


def trace_filename(variant: str, layer: int, *, model: str = "",
                   default_model: str = "", n_layers: int | None = None,
                   n_clamp: int = 0, clamp_scale: float | None = None,
                   clamp_ramp: tuple[int, float] | None = None,
                   clamp_witness: tuple[int, int, str, int, int] | None = None,
                   prefix: str = "ict21_sae") -> str:
    """Nom de fichier de trace **discriminant par echelle**.

    Defaut historique conserve a l'octet pour le modele de reference (les
    traces ``ict21_sae_layer16_{trained,control}.npz`` deja committees et les
    notebooks ICT-21/ICT-24 qui les chargent par chemin explicite continuent de
    fonctionner). Des que le modele differe, un slug d'echelle est insere :
    sans lui, un run 2B et un run 9B a la meme couche 16 ecrivent **le meme
    nom** et le second efface le premier en silence — perte de donnees, pas
    seulement confusion.

    ``clamp_scale`` (experience pilote #8236) : intensite alpha du clamp,
    h' = h - alpha * delta. Le suffixe ``_s{alpha}`` n'est insere **que si**
    alpha s'ecarte de 1.0 — a intensite unitaire le nom reste byte-identique
    au defaut historique, et les traces existantes a clamp plein ne se
    retrouvent pas dupliquees sous deux noms.

    ``clamp_ramp`` (hysteresis multi-passes, limite 1 du pilote #8236) :
    ``(cycles, peak)`` du profil triangulaire alpha(t) — cf :func:`ramp_alpha`.
    Le suffixe ``_ramp{cycles}p{peak}`` est insere apres ``_clamp{n}`` : deux
    traces de rampes differentes ne doivent JAMAIS partager un nom (le
    protocole compare les passages entre eux). Mutuellement exclusif du
    suffixe ``_s`` : la rampe remplace l'intensite constante.

    ``clamp_witness`` (temoin negatif ICT-42e, #20772) : ``(cycles, cycle_idx,
    branch, band, n_bands)`` de la passe reinitialisee — cf
    :func:`ramp_band_mask`. Le suffixe ``_witness{cycles}_{cycle}{m|d}b{band}n{n_bands}``
    est insere au meme endroit que ``_ramp`` : deux passes temoins differentes
    (bande, branche ou cycle) ne doivent jamais partager un nom, et une passe
    temoin ne doit jamais se confondre avec la rampe ni avec un const. Mutuellement
    exclusif de ``_ramp`` et de ``_s`` : le temoin REMPLACE la trajectoire.
    """
    clamp = f"_clamp{n_clamp}" if n_clamp else ""
    if clamp_witness is not None and n_clamp:
        w_cycles, w_cycle, w_branch, w_band, w_n = clamp_witness
        b = "m" if w_branch == "montee" else "d"
        clamp += f"_witness{int(w_cycles)}_{int(w_cycle)}{b}b{int(w_band)}n{int(w_n)}"
    elif clamp_ramp is not None and n_clamp:
        cycles, peak = int(clamp_ramp[0]), float(clamp_ramp[1])
        clamp += f"_ramp{cycles}p{peak:g}"
    elif clamp_scale is not None and n_clamp and abs(clamp_scale - 1.0) > 1e-9:
        clamp += f"_s{clamp_scale:g}"
    if model and default_model and model != default_model:
        slug = model.rstrip("/").split("/")[-1].lower().replace(".", "")
        depth = f"layer{layer}of{n_layers}" if n_layers else f"layer{layer}"
        return f"{prefix}_{slug}_{depth}_{variant}{clamp}.npz"
    return f"{prefix}_layer{layer}_{variant}{clamp}.npz"
