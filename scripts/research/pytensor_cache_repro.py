#!/usr/bin/env python3
"""Reproduction et mesure de la divergence NUTS induite par le cache PyTensor (#31209).

Contexte. L'issue #31209 etablit un constat mesure : a graine, code et noyau
identiques, un modele hierarchique non centre donne deux jeux de tirages NUTS
differents selon que les fonctions compilees viennent de la memoire ou du cache
disque de PyTensor. Trois lanes ont mesure le mecanisme cote numerique
(11/12 : ecart de logp de l'ordre de 15 ULP, gradients identiques bit a bit ;
14/12 : isolement du sous-dossier `numba/`, cause localisee au noyau compile du
pas NUTS ; 20/12, poste Linux : 19 logp sur 20 different d'une ULP, gradients
identiques, controles `numba__cache=False` et `numba__fastmath=False` sans
divergence). Ce module rend la reproduction **committable et rejouable** -- les
scripts precedents vivaient dans un scratch de lane -- et mesure la seule piste
de l'issue qui n'a jamais ete traitee : verifier que les deux jeux de tirages
ciblent la **meme loi**.

Trois questions, trois experiences :

  * **reproduction** : deux passes successives sur un meme dossier de compilation
    donnent-elles deux empreintes differentes ? (le fait mesure de l'issue)
  * **loi** : a tirages plus nombreux et a graines d'echantillonnage variables,
    l'ecart entre les deux etats reste-t-il du bruit de Monte-Carlo, ou
    depasse-t-il l'erreur MC mesuree ? Repondu par un test z sur la moyenne et
    sur l'ecart-type de `theta_E`, avec l'erreur MC obtenue par bootstrap
    par blocs, et par l'etendue des estimations entre graines a etat de cache
    fixe ;
  * **mecanisme** : sur des points fixes, la log-probabilite et son gradient
    different-ils entre l'etat froid et l'etat chaud ? Mesure en hexadecimal,
    donc bit a bit, sur le graphe conjoint `logp_dlogp_function` (celui que
    NUTS utilise) et sur les graphes separes `compile_logp` / `compile_dlogp`.

Le modele, la graine de donnees et le protocole d'echantillonnage sont ceux de
l'issue : ils ne sont pas modifies. Seule la graine d'echantillonnage est
decouplee de la graine de generation des donnees pour que les graines
supplementaires faisquent varier le bruit de Monte-Carlo sans changer la loi
ciblee.

Chaque experience dechute dans son propre dossier de compilation : l'etat
"froid" est un dossier vide, l'etat "chaud" est le meme dossier reutilise. Un
controle de determinisme (deux passes chaudes de meme graine) verifie que
l'etat du cache est bien la variable manipulee entre les deux passes ; le
verdict `cache_state_is_the_sole_variable` distingue l'etat du cache des
autres variables (graines d'echantillonnage, fastmath).

Usage :

    python scripts/research/pytensor_cache_repro.py run --out-dir <dossier> \\
        --json <fichier.json> [--draws N] [--tune N] [--chains N]

    python scripts/research/pytensor_cache_repro.py single --label <nom> \\
        --compiledir <dossier> --out <fichier.json> [--draws N] [--tune N] \\
        [--chains N] [--sampler-seed N] [--no-sample] [--no-numba-cache] \\
        [--no-fastmath]

    python scripts/research/pytensor_cache_repro.py compare --passes <f1.json> \\
        <f2.json> ... --out <fichier.json>

Les options `--no-numba-cache` et `--no-fastmath` agissent sur l'environnement
du processus fils : elles sont donc lues par `run` (elles s'appliquent a toutes
les passes) et par `single` (une passe isolee). La commande `pass`, dont
l'environnement vient du parent, ne les declare pas : une option sans effet ne
doit pas exister.

Environnement mesure (25/12) : Windows 11, Python 3.13.18, PyMC 6.3.2,
PyTensor 3.3.7, Numba 0.68.0, llvmlite 0.50.0, NumPy 2.5.5. Le lien par defaut
est `NumbaLinker()` : sans compilateur C (`cxx` vide), PyTensor compile les
operations par Numba et ecrit son cache dans `<base_compiledir>/numba`. C'est
ce cache -- et lui seul -- qui porte l'effet mesure.

Sorties : `--json` ecrit l'agregat falsifiable (empreintes, statistiques,
ecarts bit a bit). Les series completes de tirages, trop volumineuses pour le
depot, sont ecrites a part et leur chemin est cite dans l'agregat.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile
import warnings
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

# Graine de generation des donnees : celle de l'issue, inchangee.
DATA_SEED = 20240825
# Graine d'echantillonnage de reference : identique a la graine de donnees,
# elle reproduit exactement le protocole de l'issue.
REFERENCE_SAMPLER_SEED = DATA_SEED
# Graines d'echantillonnage supplementaires : memes donnees, tirages differents.
# Elles servent a mesurer l'etendue du bruit de Monte-Carlo a etat de cache fixe.
COMPARISON_SAMPLER_SEEDS = (DATA_SEED, 20240826, 20240827)
# Nombre de points de sondage de la piste 2 (points fixes + points tires).
N_PROBE_POINTS = 20
# Longueur de bloc du bootstrap par blocs utilise pour l'erreur MC de l'ecart-type.
BOOTSTRAP_BLOCK = 50
N_BOOTSTRAP = 400

# Protocole d'echantillonnage de l'issue #31209, verbatim : la reproduction
# doit l'appliquer tel quel, sinon elle mesure autre chose que l'issue.
ISSUE_PROTOCOL = {
    "draws": 1000,
    "tune": 1000,
    "chains": 4,
    "cores": 1,
    "target_accept": 0.95,
}
# Racine du depot : sert a relativiser les chemins que l'agregat porte.
REPO_ROOT = Path(__file__).resolve().parents[2]


def relativize_path(value: Any) -> str:
    """Rend un chemin lisible par tous : plus de prefixe machine dans l'agregat.

    L'agregat est commite : il ne doit pas porter le nom d'utilisateur ni le
    repertoire de travail de la machine qui l'a produit. Un chemin sous le depot
    devient relatif a la racine, un chemin sous le dossier temporaire ou le
    dossier personnel devient `{TEMP}/...` ou `{HOME}/...`.
    """
    if value is None:
        return ""
    text = str(value).replace("\\", "/")
    if not text:
        return text
    prefixes = (
        (Path(tempfile.gettempdir()).as_posix(), "{TEMP}"),
        (REPO_ROOT.as_posix(), "."),
        (Path.home().as_posix(), "{HOME}"),
    )
    for prefix, token in prefixes:
        if text.lower().startswith(prefix.lower()):
            rest = text[len(prefix) :].lstrip("/")
            return f"{token}/{rest}" if rest else token
    return text


def relativize_flags(value: str) -> str:
    """Relativise les valeurs de chemin d'une ligne `PYTENSOR_FLAGS`."""
    if not value:
        return value
    parts = []
    for item in value.split(","):
        key, sep, val = item.partition("=")
        if sep and ("/" in val or "\\" in val):
            parts.append(f"{key}={relativize_path(val)}")
        else:
            parts.append(item)
    return ",".join(parts)


# --------------------------------------------------------------------------
# Modele de reference (issue #31209, verbatim hors formatage)
# --------------------------------------------------------------------------


def build_model() -> tuple[Any, Any]:
    """Construit le modele hierarchique non centre de l'issue.

    Retourne le modele PyMC et le vecteur de sinistres observe, deja tires avec
    la graine de donnees de l'issue. Rien n'est modifie par rapport au script
    de l'issue : le modele est la piece a reproduire, pas un modele voisin.
    """
    import numpy as np
    import pymc as pm

    rng = np.random.default_rng(DATA_SEED)
    theta_true = np.array([0.040, 0.055, 0.080, 0.095, 0.130])
    exposure = np.array([50, 200, 800, 2500, 5000])
    n_sinistres = rng.poisson(theta_true * exposure)
    idx_obs = np.arange(4)  # le cinquieme groupe est tenu a part

    with pm.Model() as model:
        mu_0_log = pm.Normal("mu_0_log", mu=np.log(0.10), sigma=0.5)
        sigma_0 = pm.HalfNormal("sigma_0", sigma=0.5)
        z = pm.Normal("z", 0.0, 1.0, shape=5)
        theta = pm.Deterministic("theta", pm.math.exp(mu_0_log + sigma_0 * z))
        pm.Poisson(
            "obs",
            mu=theta[idx_obs] * exposure[idx_obs],
            observed=n_sinistres[idx_obs],
        )
    return model, n_sinistres


# --------------------------------------------------------------------------
# Mesures
# --------------------------------------------------------------------------


def environment_fingerprint() -> dict[str, Any]:
    """Relit la configuration reellement en vigueur dans le processus courant."""
    import numpy as np
    import numba
    import pymc as pm
    import pytensor
    from pytensor.compile.mode import get_mode

    cfg = pytensor.config
    # Le mode effectif se lit par `get_mode` : l'attribut `config.mode` peut
    # rester une chaine selon l'ordre d'import.
    mode = get_mode(None)
    return {
        "python": sys.version.split()[0],
        "pymc": pm.__version__,
        "pytensor": pytensor.__version__,
        "numba": numba.__version__,
        "numpy": np.__version__,
        "pytensor_cxx": cfg.cxx,
        "pytensor_linker": type(mode.linker).__name__,
        "pytensor_linker_config": str(getattr(cfg, "linker", "")),
        "pytensor_base_compiledir": relativize_path(cfg.base_compiledir),
        "pytensor_flags": relativize_flags(os.environ.get("PYTENSOR_FLAGS", "")),
        "numba__cache": bool(cfg.numba__cache),
        "numba__fastmath": bool(cfg.numba__fastmath),
        "numba_cpu_name": os.environ.get("NUMBA_CPU_NAME", ""),
        "thread_env": {
            key: os.environ.get(key, "")
            for key in (
                "OMP_NUM_THREADS",
                "MKL_NUM_THREADS",
                "OPENBLAS_NUM_THREADS",
                "NUMBA_NUM_THREADS",
            )
        },
    }


def effective_compiledir() -> Path:
    """Dossier de compilation **effectivement** en vigueur dans le processus.

    Mesurer le dossier demande n'a pas de sens : c'est celui que PyTensor
    s'est donne qui compte. On lit donc `pytensor.config.base_compiledir`.
    """
    import pytensor

    return Path(str(pytensor.config.base_compiledir))


def cache_inventory(compiledir: Path) -> dict[str, Any]:
    """Inventorie le cache numba du dossier de compilation.

    Le dossier porte deux choses : l'extension `lazylinker_ext` du linker
    paresseux et le cache JIT numba (`.nbi` / `.nbc`). Seule la seconde
    compte pour l'effet mesure.
    """
    numba_dir = compiledir / "numba"
    entries: list[dict[str, Any]] = []
    if numba_dir.is_dir():
        for path in sorted(numba_dir.iterdir()):
            if path.is_file():
                entries.append({"name": path.name, "size": path.stat().st_size})
    lines = "\n".join(f"{entry['name']}:{entry['size']}" for entry in entries)
    return {
        "numba_dir": relativize_path(numba_dir),
        "n_files": len(entries),
        "total_bytes": sum(entry["size"] for entry in entries),
        "digest": hashlib.sha256(lines.encode()).hexdigest()[:16],
        "entries": entries,
    }


def probe_points() -> list[list[float]]:
    """Points fixes ou le log-probabilite et le gradient sont compares.

    Deux familles. La premiere imite le test court mesure sur un poste Linux :
    une base fixe `[-2, -1, 0, 0, 0, 0, 0]` avec les cinq composantes de `z`
    balayees a `arange(5)/a`. La seconde tire des points dans un voisinage du
    point initial, par un flux a graine fixe : elle ajoute de la largeur hors
    des regions balayees.
    """
    import numpy as np

    points: list[list[float]] = []
    for a in range(1, N_PROBE_POINTS + 1):
        x = np.array([-2.0, -1.0, 0.0, 0.0, 0.0, 0.0, 0.0])
        x[2:] = np.arange(5) / a
        points.append([float(v) for v in x])

    rng = np.random.default_rng(DATA_SEED)
    for _ in range(N_PROBE_POINTS):
        x = np.concatenate(
            [
                rng.normal(np.log(0.10), 0.5, size=1),
                rng.normal(np.log(0.5), 0.5, size=1),
                rng.normal(0.0, 1.0, size=5),
            ]
        )
        points.append([float(v) for v in x])
    return points


def measure_probe(model: Any, points: list[list[float]]) -> dict[str, Any]:
    """Mesure log-probabilite et gradient sur les points fixes.

    Deux graphes sont mesures : le graphe conjoint `logp_dlogp_function`,
    celui que NUTS utilise reellement, et les graphes separes `compile_logp`
    et `compile_dlogp`. Les valeurs sont rendues en hexadecimal, ce qui permet
    une comparaison bit a bit entre deux etats de cache.
    """
    import numpy as np

    out: dict[str, Any] = {"n_points": len(points), "graphs": {}}

    joint: list[dict[str, Any]] = []
    try:
        func = model.logp_dlogp_function(ravel_inputs=True)
        func.trust_input = True
        for x in points:
            score, grad = func([x], extra_vars={})
            joint.append(
                {
                    "logp": float(score).hex(),
                    "grad": [float(v).hex() for v in np.asarray(grad).ravel()],
                }
            )
        out["graphs"]["joint"] = joint
    except Exception as exc:  # pragma: no cover - dependance de version
        out["graphs"]["joint_error"] = f"{type(exc).__name__}: {exc}"

    try:
        logp_fn = model.compile_logp()
        dlogp_fn = model.compile_dlogp()
        # Le point plat (7 valeurs) se reassemble selon les formes des variables
        # a valeur : un scalaire pour `mu_0_log` et `sigma_0_log__`, un vecteur
        # de 5 pour `z`.
        base = model.initial_point()
        shapes = [(v.name, np.asarray(base[v.name]).shape) for v in model.value_vars]
        separate: list[dict[str, Any]] = []
        for x in points:
            point: dict[str, Any] = {}
            cursor = 0
            for name, shape in shapes:
                size = int(np.prod(shape)) if shape else 1
                chunk = np.asarray(x[cursor : cursor + size])
                cursor += size
                point[name] = chunk.reshape(shape)
            separate.append(
                {
                    "logp": float(logp_fn(point)).hex(),
                    "grad": [float(v).hex() for v in np.asarray(dlogp_fn(point)).ravel()],
                }
            )
        out["graphs"]["separate"] = separate
    except Exception as exc:  # pragma: no cover - dependance de version
        out["graphs"]["separate_error"] = f"{type(exc).__name__}: {exc}"

    return out


def bootstrap_std_mcse(
    chain_draws: Any, block: int = BOOTSTRAP_BLOCK, n_boot: int = N_BOOTSTRAP
) -> float:
    """Erreur MC de l'ecart-type, par bootstrap par blocs glissants.

    L'ecart-type d'une marginale lourde n'a pas d'erreur MC standard ; le
    bootstrap par blocs glissants sur la serie de chaque chaine en donne une
    estimation honnete, en conservant l'autocorrelation intra-chaine.
    """
    import numpy as np

    rng = np.random.default_rng(DATA_SEED)
    chains, draws = chain_draws.shape
    block = max(1, min(block, draws))
    n_blocks = max(1, draws // block)
    offsets = np.arange(block)
    stats = np.empty(n_boot)
    for b in range(n_boot):
        parts = []
        for c in range(chains):
            starts = rng.integers(0, draws - block + 1, size=n_blocks)
            idx = (starts[:, None] + offsets[None, :]).ravel()[:draws]
            parts.append(chain_draws[c][idx])
        stats[b] = np.concatenate(parts).std()
    return float(stats.std(ddof=1))


def _arviz_vector(stat: Any) -> Any:
    """Extrait le vecteur de valeurs d'une sortie arviz.

    Arviz rend un `Dataset` selon les versions et un `DataTree` a partir de
    1.4 : le nom de la variable est donc indexe explicitement, et `values` est
    lu comme une propriete ou comme une methode selon le conteneur.
    """
    import numpy as np

    node = stat["theta"]
    values = getattr(node, "values", None)
    if callable(values):
        values = values()
    return np.asarray(values)


def measure_sample(
    model: Any, draws: int, tune: int, chains: int, sampler_seed: int
) -> tuple[dict[str, Any], Any]:
    """Echantillonne le modele et resume les tirages de `theta`.

    Retourne le resume et le tableau des tirages de `theta_E` (chains x draws),
    que le conducteur ecrit dans les series completes.
    """
    import arviz as az
    import numpy as np
    import pymc as pm

    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        idata = pm.sample(
            draws=draws,
            tune=tune,
            chains=chains,
            cores=1,
            target_accept=0.95,
            progressbar=False,
            random_seed=sampler_seed,
            model=model,
            compute_convergence_checks=False,
        )

    tirages = idata.posterior["theta"].values  # (chains, draws, 5)
    theta_e = tirages[..., 4]
    fingerprint = hashlib.sha256(tirages.tobytes()).hexdigest()[:16]
    ess = float(_arviz_vector(az.ess(idata, var_names=["theta"]))[4])
    mcse_mean = float(_arviz_vector(az.mcse(idata, var_names=["theta"], method="mean"))[4])
    mcse_std = bootstrap_std_mcse(theta_e)
    sample_stats = idata.sample_stats
    summary = {
        "fingerprint": fingerprint,
        "theta_e_mean": float(theta_e.mean()),
        "theta_e_std": float(theta_e.std()),
        "theta_e_ess": ess,
        "theta_e_mcse_mean": mcse_mean,
        "theta_e_mcse_std": mcse_std,
        "per_chain_mean": [float(v) for v in theta_e.mean(axis=1)],
        "per_chain_std": [float(v) for v in theta_e.std(axis=1)],
        "n_divergences": int(sample_stats["diverging"].values.sum()),
        "mean_tree_depth": float(sample_stats["tree_depth"].values.mean()),
        "step_size_mean": float(sample_stats["step_size"].values.mean()),
        "energy_mean": float(sample_stats["energy"].values.mean()),
        "energy_sd": float(sample_stats["energy"].values.std()),
        "n_draws_total": int(tirages.shape[0] * tirages.shape[1]),
        "theta_e_quantiles": {
            "q05": float(np.quantile(theta_e, 0.05)),
            "q50": float(np.quantile(theta_e, 0.50)),
            "q95": float(np.quantile(theta_e, 0.95)),
        },
    }
    return summary, theta_e


# --------------------------------------------------------------------------
# Une passe de mesure
# --------------------------------------------------------------------------


def run_pass(args: argparse.Namespace) -> dict[str, Any]:
    """Execute une passe de mesure et ecrit son JSON.

    Une passe ne fait qu'une chose : compiler dans l'etat de cache courant,
    mesurer, rendre compte. Le conducteur (`run`) enchaine les passes et
    decide des etats.
    """
    import numpy as np

    compiledir = Path(args.compiledir).resolve()
    compiledir.mkdir(parents=True, exist_ok=True)
    effective = effective_compiledir()
    before = cache_inventory(effective)

    model, n_sinistres = build_model()
    record: dict[str, Any] = {
        "label": args.label,
        "compiledir": relativize_path(compiledir),
        "effective_compiledir": relativize_path(effective),
        "generated_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "environment": environment_fingerprint(),
        "config": {
            "draws": args.draws,
            "tune": args.tune,
            "chains": args.chains,
            "sampler_seed": args.sampler_seed,
            "data_seed": DATA_SEED,
            "target_accept": 0.95,
            "cores": 1,
            "observed_counts": [int(v) for v in np.asarray(n_sinistres).ravel()],
        },
        "cache_before": {"n_files": before["n_files"], "digest": before["digest"]},
    }

    theta_e = None
    if not args.no_sample:
        summary, theta_e = measure_sample(
            model, args.draws, args.tune, args.chains, args.sampler_seed
        )
        record["sample"] = summary
    if not args.no_probe:
        record["probe"] = measure_probe(model, probe_points())

    after = cache_inventory(effective)
    before_names = {entry["name"] for entry in before["entries"]}
    new_entries = [
        entry for entry in after["entries"] if entry["name"] not in before_names
    ]
    record["cache_after"] = {
        "n_files": after["n_files"],
        "digest": after["digest"],
        "total_bytes": after["total_bytes"],
        "new_entries": new_entries,
        "n_new_entries": len(new_entries),
    }
    # Aucun nouvel entree de cache : les graphes de cette passe ont ete
    # recharges depuis le disque, et non recompiles.
    record["cache_reused"] = len(new_entries) == 0

    if args.series_dir and theta_e is not None:
        series_dir = Path(args.series_dir)
        series_dir.mkdir(parents=True, exist_ok=True)
        np.savez(series_dir / f"{args.label}_theta_E.npz", theta_e=theta_e)

    Path(args.out).write_text(json.dumps(record, indent=2), encoding="utf-8")
    return record


# --------------------------------------------------------------------------
# Comparaison
# --------------------------------------------------------------------------


def _ulp_distance(a: float, b: float) -> float:
    """Distance en unites de la derniere place (ULP) entre deux flottants."""
    if a == b:
        return 0.0
    scale = max(abs(a), abs(b))
    if scale == 0.0:
        return float("inf")
    return abs(a - b) / math.ulp(scale)


def _probe_family(label: str) -> tuple[str, str]:
    """(etat de cache, famille) d'un libelle de passe.

    `cold_reference` et `warm_reference` sont la meme famille (la reference) ;
    `probe_cold` et `probe_warm` aussi (la famille `probe`) ; de meme pour les
    controles `control_nocache_*` et `control_nofastmath_*`.
    """
    for prefix in (
        "control_nocache_",
        "control_nofastmath_",
        "cold_",
        "warm_",
        "probe_",
    ):
        if label.startswith(prefix):
            rest = label[len(prefix) :]
            if rest in ("cold", "warm"):
                return rest, prefix.rstrip("_")
            if prefix in ("cold_", "warm_"):
                return prefix[:-1], rest
            return rest, prefix.rstrip("_")
    return "", label


def _probe_pair(ref_graphs: dict[str, Any], cur_graphs: dict[str, Any]) -> dict[str, Any]:
    """Compare bit a bit deux series de valeurs mesurees sur les points fixes."""
    entry: dict[str, Any] = {}
    for graph_name in ("joint", "separate"):
        ref_values = ref_graphs.get(graph_name)
        cur_values = cur_graphs.get(graph_name)
        if not ref_values or not cur_values:
            entry[graph_name] = {"error": "graph absent"}
            continue
        n_logp_diff = 0
        max_delta_logp = 0.0
        max_ulp_logp = 0.0
        n_grad_diff = 0
        max_delta_grad = 0.0
        max_ulp_grad = 0.0
        for ref_item, cur_item in zip(ref_values, cur_values, strict=True):
            a = float.fromhex(ref_item["logp"])
            b = float.fromhex(cur_item["logp"])
            if a != b:
                n_logp_diff += 1
                max_delta_logp = max(max_delta_logp, abs(a - b))
                max_ulp_logp = max(max_ulp_logp, _ulp_distance(a, b))
            for ga, gb in zip(ref_item["grad"], cur_item["grad"], strict=True):
                x = float.fromhex(ga)
                y = float.fromhex(gb)
                if x != y:
                    n_grad_diff += 1
                    max_delta_grad = max(max_delta_grad, abs(x - y))
                    max_ulp_grad = max(max_ulp_grad, _ulp_distance(x, y))
        entry[graph_name] = {
            "n_points": len(ref_values),
            "n_logp_differing": n_logp_diff,
            "logp_identical": n_logp_diff == 0,
            "max_abs_delta_logp": max_delta_logp,
            "max_ulp_logp": max_ulp_logp,
            "n_grad_differing": n_grad_diff,
            "grad_identical": n_grad_diff == 0,
            "max_abs_delta_grad": max_delta_grad,
            "max_ulp_grad": max_ulp_grad,
        }
    return entry


def compare_probes(records: list[dict[str, Any]]) -> dict[str, Any]:
    """Compare bit a bit les valeurs mesurees sur les points fixes.

    Deux comparaisons interessent : l'etat froid contre l'etat chaud **a
    l'interieur d'une famille** (la divergence portee par l'etat du cache), et
    l'etat froid contre un **autre** etat froid (le controle : a etat de cache
    constant, les valeurs sont bit-identiques).
    """
    by_label = {
        rec["label"]: rec.get("probe", {}).get("graphs", {})
        for rec in records
        if "probe" in rec
    }
    if len(by_label) < 2:
        return {"error": "moins de deux passes avec sonde"}
    out: dict[str, Any] = {}

    families: dict[str, dict[str, str]] = {}
    for label in by_label:
        state, family = _probe_family(label)
        families.setdefault(family, {})[state] = label
    for family, states in families.items():
        cold_label = states.get("cold")
        warm_label = states.get("warm")
        if cold_label and warm_label:
            out[f"{cold_label}__vs__{warm_label}"] = _probe_pair(
                by_label[cold_label], by_label[warm_label]
            )

    ref = by_label.get("cold_reference")
    if ref:
        for label, graphs in by_label.items():
            state, _family = _probe_family(label)
            if state == "cold" and label != "cold_reference":
                out[f"cold_reference__vs__{label}"] = _probe_pair(ref, graphs)
    return out


def compare_samples(records: list[dict[str, Any]]) -> dict[str, Any]:
    """Compare les passes d'echantillonnage : reproduction, determinisme, loi."""
    samples = [rec for rec in records if "sample" in rec]
    by_label = {rec["label"]: rec for rec in samples}
    out: dict[str, Any] = {}

    def fingerprint(label: str) -> str | None:
        rec = by_label.get(label)
        return rec["sample"]["fingerprint"] if rec else None

    cold = fingerprint("cold_reference")
    warm = fingerprint("warm_reference")
    if cold and warm:
        out["reproduction"] = {
            "cold_fingerprint": cold,
            "warm_fingerprint": warm,
            "identical": cold == warm,
        }
    warm_again = fingerprint("warm_reference_repeat")
    if warm and warm_again:
        out["determinism_control"] = {
            "warm_fingerprint": warm,
            "warm_fingerprint_repeat": warm_again,
            "identical": warm == warm_again,
        }

    # Piste 1 : les deux jeux ciblent-ils la meme loi ?
    # A etat de cache fixe, les graines d'echantillonnage font varier le bruit
    # de Monte-Carlo sans changer la loi ; l'ecart inter-etats se lit alors
    # contre cette etendue et contre l'erreur MC mesuree par bootstrap.
    law: dict[str, Any] = {"per_state": {}, "seeds": list(COMPARISON_SAMPLER_SEEDS)}
    for state in ("cold", "warm"):
        per_seed = []
        for seed in COMPARISON_SAMPLER_SEEDS:
            # La graine de reference porte un libelle propre : c'est elle qui
            # reproduit le protocole de l'issue.
            if seed == REFERENCE_SAMPLER_SEED:
                label = f"{state}_reference"
            else:
                label = f"{state}_seed{seed}"
            rec = by_label.get(label)
            if rec:
                per_seed.append(
                    {
                        "sampler_seed": seed,
                        "fingerprint": rec["sample"]["fingerprint"],
                        "mean": rec["sample"]["theta_e_mean"],
                        "std": rec["sample"]["theta_e_std"],
                        "mcse_mean": rec["sample"]["theta_e_mcse_mean"],
                        "mcse_std": rec["sample"]["theta_e_mcse_std"],
                    }
                )
        law["per_state"][state] = {"seeds": per_seed}
        if len(per_seed) >= 2:
            means = [item["mean"] for item in per_seed]
            stds = [item["std"] for item in per_seed]
            law["per_state"][state]["spread_mean"] = max(means) - min(means)
            law["per_state"][state]["spread_std"] = max(stds) - min(stds)

    cold_items = law["per_state"].get("cold", {}).get("seeds", [])
    warm_items = law["per_state"].get("warm", {}).get("seeds", [])
    if cold_items and warm_items:
        paired = []
        for cold_item, warm_item in zip(cold_items, warm_items, strict=True):
            if cold_item["sampler_seed"] != warm_item["sampler_seed"]:
                continue
            d_mean = warm_item["mean"] - cold_item["mean"]
            d_std = warm_item["std"] - cold_item["std"]
            mcse_mean = math.hypot(cold_item["mcse_mean"], warm_item["mcse_mean"])
            mcse_std = math.hypot(cold_item["mcse_std"], warm_item["mcse_std"])
            paired.append(
                {
                    "sampler_seed": cold_item["sampler_seed"],
                    "delta_mean": d_mean,
                    "delta_std": d_std,
                    "mcse_mean": mcse_mean,
                    "mcse_std": mcse_std,
                    "z_mean": d_mean / mcse_mean if mcse_mean else float("inf"),
                    "z_std": d_std / mcse_std if mcse_std else float("inf"),
                }
            )
        law["paired_differences"] = paired
        if paired:
            z_mean = max(abs(item["z_mean"]) for item in paired)
            z_std = max(abs(item["z_std"]) for item in paired)
            spread_mean = max(
                law["per_state"][state].get("spread_mean", 0.0)
                for state in ("cold", "warm")
            )
            spread_std = max(
                law["per_state"][state].get("spread_std", 0.0)
                for state in ("cold", "warm")
            )
            law["verdict"] = {
                "max_abs_z_mean": z_mean,
                "max_abs_z_std": z_std,
                "within_state_spread_mean": spread_mean,
                "within_state_spread_std": spread_std,
                "same_law": bool(z_mean < 2.0 and z_std < 2.0),
                "criterion": "z < 2 sur la moyenne et sur l'ecart-type, l'ecart "
                "inter-etats etant compare a l'erreur MC (bootstrap par blocs) "
                "et a l'etendue entre graines a etat de cache fixe",
            }
    out["law_test"] = law
    return out


def build_comparison(records: list[dict[str, Any]]) -> dict[str, Any]:
    """Agrege les passes en un verdict de comparaison."""
    comparison: dict[str, Any] = {
        "schema": 1,
        "issue": 31209,
        "generated_by": "scripts/research/pytensor_cache_repro.py",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "labels": [rec["label"] for rec in records],
        "samples": compare_samples(records),
        "probes": compare_probes(records),
    }
    samples = comparison["samples"]
    reproduction = samples.get("reproduction", {})
    determinism = samples.get("determinism_control", {})
    law = samples.get("law_test", {}).get("verdict", {})
    gone_without_cache = _divergence_gone(records, "control_nocache")
    gone_without_fastmath = _divergence_gone(records, "control_nofastmath")
    discriminants: list[str] = []
    if gone_without_cache:
        discriminants.append("numba__cache")
    if gone_without_fastmath:
        discriminants.append("numba__fastmath")
    comparison["verdict"] = {
        "divergence_reproduced": bool(reproduction.get("identical") is False),
        "warm_state_deterministic": bool(determinism.get("identical") is True),
        "same_law": law.get("same_law"),
        # La divergence exige le cache numba ET fastmath : chaque controle
        # suffit a la faire disparaitre. Ces champs sont CALCULES depuis les
        # controles mesures -- une version anterieure affirmait « le cache,
        # et lui seul » alors que le controle fastmath etait deja mesure.
        "divergence_disappears_without_cache": gone_without_cache,
        "divergence_disappears_without_fastmath": gone_without_fastmath,
        "discriminating_variables": discriminants,
        "cache_state_is_the_sole_variable": bool(
            gone_without_cache is True and gone_without_fastmath is False
        ),
    }
    return comparison


def _divergence_gone(records: list[dict[str, Any]], prefix: str) -> bool | None:
    """La divergence disparait-elle dans ce controle ? None si absent.

    Un controle mesure la meme comparaison que la reproduction (etat froid
    contre etat chaud) sous une condition changee : si les deux empreintes
    coincident, la divergence a disparu sous cette condition.
    """
    found: dict[str, str | None] = {f"{prefix}_cold": None, f"{prefix}_warm": None}
    for rec in records:
        label = rec.get("label", "")
        if label in found:
            found[label] = rec.get("sample", {}).get("fingerprint")
    cold = found[f"{prefix}_cold"]
    warm = found[f"{prefix}_warm"]
    if cold is None or warm is None:
        return None
    return cold == warm


# --------------------------------------------------------------------------
# Conducteur
# --------------------------------------------------------------------------


def _child_env(
    compiledir: Path,
    no_numba_cache: bool = False,
    no_fastmath: bool = False,
    numba_cpu_name: str = "",
) -> dict[str, str]:
    """Environnement du processus enfant : dossier de compilation et options.

    Le chemin est passe avec des **barres obliques** : PyTensor interprete la
    valeur de `PYTENSOR_FLAGS` comme un litteral, et une valeur Windows avec
    des antislash y perd ses separateurs (le dossier de compilation devient
    `C:UsersMYIA...`, un chemin relatif au lecteur `C:`). Les barres obliques
    passent intactes sous Windows comme sous Linux.
    """
    env = os.environ.copy()
    flags = [f"base_compiledir={compiledir.as_posix()}"]
    if no_numba_cache:
        flags.append("numba__cache=False")
    if no_fastmath:
        flags.append("numba__fastmath=False")
    env["PYTENSOR_FLAGS"] = ",".join(flags)
    for key in (
        "OMP_NUM_THREADS",
        "MKL_NUM_THREADS",
        "OPENBLAS_NUM_THREADS",
        "NUMBA_NUM_THREADS",
    ):
        env.setdefault(key, "1")
    if numba_cpu_name:
        env["NUMBA_CPU_NAME"] = numba_cpu_name
    return env


def _spawn_pass(
    script: Path,
    env: dict[str, str],
    compiledir: Path,
    out_path: Path,
    label: str,
    args: argparse.Namespace,
    no_sample: bool = False,
    no_probe: bool = False,
) -> None:
    """Lance une passe dans un processus fils et verifie qu'elle a abouti."""
    cmd = [
        sys.executable,
        str(script),
        "pass",
        "--label",
        label,
        "--compiledir",
        str(compiledir),
        "--out",
        str(out_path),
        "--draws",
        str(args.draws),
        "--tune",
        str(args.tune),
        "--chains",
        str(args.chains),
        "--sampler-seed",
        str(args.sampler_seed),
        "--series-dir",
        str(args.series_dir),
    ]
    if no_sample:
        cmd.append("--no-sample")
    if no_probe:
        cmd.append("--no-probe")
    proc = subprocess.run(
        cmd,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"passe {label} en echec (code {proc.returncode}) :\n"
            f"{proc.stdout[-2000:]}\n{proc.stderr[-2000:]}"
        )


def run_experiments(args: argparse.Namespace) -> dict[str, Any]:
    """Enchaine les experiences : reproduction, loi, mecanisme, controles."""
    script = Path(__file__).resolve()
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    series_dir = Path(args.series_dir).resolve() if args.series_dir else out_dir / "series"
    series_dir.mkdir(parents=True, exist_ok=True)

    records: list[dict[str, Any]] = []
    scratch = Path(tempfile.mkdtemp(prefix="pytensor-cache-repro-"))

    def do_pass(
        label: str,
        compiledir: Path,
        sampler_seed: int,
        no_numba_cache: bool | None = None,
        no_fastmath: bool | None = None,
        no_sample: bool = False,
    ) -> None:
        # `None` signifie "herit de la ligne de commande" : les options
        # `--no-numba-cache` et `--no-fastmath` de la commande `run` s'appliquent
        # donc a toutes les passes, sauf celles qui les forcent (les controles).
        cache_off = args.no_numba_cache if no_numba_cache is None else no_numba_cache
        fastmath_off = args.no_fastmath if no_fastmath is None else no_fastmath
        env = _child_env(compiledir, cache_off, fastmath_off, args.numba_cpu_name)
        out_path = out_dir / f"{label}.json"
        local = argparse.Namespace(**vars(args))
        local.label = label
        local.compiledir = str(compiledir)
        local.sampler_seed = sampler_seed
        local.out = str(out_path)
        local.series_dir = str(series_dir)
        local.no_sample = no_sample
        _spawn_pass(script, env, compiledir, out_path, label, local, no_sample)
        records.append(json.loads(out_path.read_text(encoding="utf-8")))

    # Experience A : reproduction et loi.
    # Pour chaque graine d'echantillonnage, un dossier neuf pour l'etat froid
    # et le meme dossier pour l'etat chaud.
    for seed in COMPARISON_SAMPLER_SEEDS:
        cold_dir = scratch / f"cold_{seed}"
        do_pass(
            "cold_reference" if seed == REFERENCE_SAMPLER_SEED else f"cold_seed{seed}",
            cold_dir,
            seed,
        )
        do_pass(
            "warm_reference" if seed == REFERENCE_SAMPLER_SEED else f"warm_seed{seed}",
            cold_dir,
            seed,
        )
        if seed == REFERENCE_SAMPLER_SEED:
            # Controle de determinisme : meme etat, meme graine, deuxieme passe.
            do_pass("warm_reference_repeat", cold_dir, seed)

    # Experience B : mecanisme, sur points fixes, sans echantillonnage.
    probe_dir = scratch / "probe"
    do_pass("probe_cold", probe_dir, REFERENCE_SAMPLER_SEED, no_sample=True)
    do_pass("probe_warm", probe_dir, REFERENCE_SAMPLER_SEED, no_sample=True)

    # Experience C : controles. Ni le cache numba, ni fastmath : la
    # divergence doit disparaitre.
    if not args.skip_controls:
        ctrl_dir = scratch / "control_cache"
        do_pass(
            "control_nocache_cold",
            ctrl_dir,
            REFERENCE_SAMPLER_SEED,
            no_numba_cache=True,
        )
        do_pass(
            "control_nocache_warm",
            ctrl_dir,
            REFERENCE_SAMPLER_SEED,
            no_numba_cache=True,
        )
        ctrl_dir2 = scratch / "control_fastmath"
        do_pass(
            "control_nofastmath_cold",
            ctrl_dir2,
            REFERENCE_SAMPLER_SEED,
            no_fastmath=True,
        )
        do_pass(
            "control_nofastmath_warm",
            ctrl_dir2,
            REFERENCE_SAMPLER_SEED,
            no_fastmath=True,
        )

    aggregate = build_aggregate(records, str(series_dir))
    Path(args.json).write_text(json.dumps(aggregate, indent=2), encoding="utf-8")
    return aggregate


def run_single(args: argparse.Namespace) -> dict[str, Any]:
    """Une passe isolee, avec les options de cache et de fastmath.

    C'est ici que `--no-numba-cache` et `--no-fastmath` prennent effet : ces
    options modifient l'environnement du processus fils, donc elles ne
    peuvent pas etre appliquees par la seule commande `pass`, dont
    l'environnement lui vient du parent.
    """
    script = Path(__file__).resolve()
    compiledir = Path(args.compiledir).resolve()
    out_path = Path(args.out).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    series_dir = (
        Path(args.series_dir).resolve()
        if args.series_dir
        else out_path.parent / "series"
    )
    series_dir.mkdir(parents=True, exist_ok=True)
    env = _child_env(
        compiledir, args.no_numba_cache, args.no_fastmath, args.numba_cpu_name
    )
    local = argparse.Namespace(**vars(args))
    local.out = str(out_path)
    local.series_dir = str(series_dir)
    _spawn_pass(
        script,
        env,
        compiledir,
        out_path,
        args.label,
        local,
        args.no_sample,
        args.no_probe,
    )
    return json.loads(out_path.read_text(encoding="utf-8"))


TITRE_AGREGAT = (
    "Divergence NUTS induite par le cache PyTensor : reproduction commitee "
    "et test de la meme loi"
)

NOTE_SERIES = (
    "Les series completes des tirages (theta_E par chaine) restent hors du "
    "depot : elles sont volumineuses et regenerables par la commande "
    "ci-dessus. L'agregat porte les empreintes, les statistiques, les ecarts "
    "bit a bit et les controles ; les passes conservees permettent de "
    "reconstruire l'agregat sans re-echantillonner."
)


def _protocol_block(records: list[dict[str, Any]]) -> dict[str, Any]:
    """Le protocole, tel que l'organe l'applique (et tel que l'issue l'etait).

    Les valeurs viennent des passes mesurees, pas d'une constante ecrite en
    dur : l'agregat dit donc exactement ce qui a ete echantillonne, meme si la
    commande a ete relancee avec d'autres arguments.
    """
    config = (records[0].get("config") if records else None) or {}
    draws = int(config.get("draws", ISSUE_PROTOCOL["draws"]))
    tune = int(config.get("tune", ISSUE_PROTOCOL["tune"]))
    chains = int(config.get("chains", ISSUE_PROTOCOL["chains"]))
    aligne = (
        draws == ISSUE_PROTOCOL["draws"]
        and tune == ISSUE_PROTOCOL["tune"]
        and chains == ISSUE_PROTOCOL["chains"]
    )
    return {
        "organ": "scripts/research/pytensor_cache_repro.py",
        "commande": (
            "python scripts/research/pytensor_cache_repro.py run --out-dir "
            "<dossier> --json <fichier.json> --series-dir <dossier> --draws "
            f"{draws} --tune {tune} --chains {chains}"
        ),
        "modele": (
            "issue #31209, verbatim : modele hierarchique non centre, 5 "
            "groupes, 4 groupes observes, loi de Poisson"
        ),
        "graine_donnees": DATA_SEED,
        "graines_echantillonnage": list(COMPARISON_SAMPLER_SEEDS),
        "protocole_echantillonnage": (
            f"pm.sample(draws={draws}, tune={tune}, chains={chains}, cores=1, "
            "target_accept=0.95, progressbar=False, random_seed=<graine>)"
        ),
        "protocole_issue": (
            "issue #31209 : pm.sample(draws=1000, tune=1000, chains=4, "
            "cores=1, target_accept=0.95)"
        ),
        "protocole_aligne_sur_issue": aligne,
        "etats": (
            "chaque graine a son propre dossier de compilation : passe froide "
            "(dossier vide) puis passe chaude (meme dossier, cache recharge)"
        ),
        "empreinte": (
            "sha256 des octets de idata.posterior['theta'].values, prefixe 16"
        ),
        "erreur_mc_ecart_type": (
            "bootstrap par blocs glissants (bloc 50, 400 tirages), par chaine"
        ),
        "critere_meme_loi": (
            "z < 2 sur la moyenne et sur l'ecart-type de theta_E, l'ecart "
            "inter-etats etant compare a l'erreur MC et a l'etendue entre "
            "graines a etat de cache fixe"
        ),
    }


def _pass_entry(rec: dict[str, Any]) -> dict[str, Any]:
    """L resume d'une passe, tel qu'il figure dans l'agregat."""
    sample = rec.get("sample", {})
    cache_after = rec.get("cache_after", {})
    return {
        "label": rec.get("label"),
        "effective_compiledir": relativize_path(rec.get("effective_compiledir")),
        "fingerprint": sample.get("fingerprint"),
        "theta_e_mean": sample.get("theta_e_mean"),
        "theta_e_std": sample.get("theta_e_std"),
        "theta_e_ess": sample.get("theta_e_ess"),
        "theta_e_mcse_mean": sample.get("theta_e_mcse_mean"),
        "theta_e_mcse_std": sample.get("theta_e_mcse_std"),
        "theta_e_quantiles": sample.get("theta_e_quantiles"),
        "n_divergences": sample.get("n_divergences"),
        "step_size_mean": sample.get("step_size_mean"),
        "mean_tree_depth": sample.get("mean_tree_depth"),
        "n_draws_total": sample.get("n_draws_total"),
        "cache_entries_after": cache_after.get("n_files"),
        "cache_new_entries": cache_after.get("n_new_entries"),
        "cache_total_bytes": cache_after.get("total_bytes"),
        "cache_reused": rec.get("cache_reused"),
        "config": rec.get("config"),
    }


def build_aggregate(
    records: list[dict[str, Any]],
    series_dir: str | None = None,
) -> dict[str, Any]:
    """L AGREGAT falsifiable, au sens ou l'organe le produit.

    Les deux chemins (`run` et `compare`) passent par ici : l'agregat commite
    est donc reproductible depuis les passes conservees, sans re-echantillonner.
    """
    comparison = build_comparison(records)
    aggregate: dict[str, Any] = {
        "schema": 1,
        "issue": 31209,
        "generated_by": "scripts/research/pytensor_cache_repro.py",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "title": TITRE_AGREGAT,
        "protocol": _protocol_block(records),
        "environment": records[0].get("environment", {}) if records else {},
        "verdict": comparison["verdict"],
        "samples": comparison["samples"],
        "probes": comparison["probes"],
        "controls": {
            "numba_cache_false": {
                "cold": _brief(records, "control_nocache_cold"),
                "warm": _brief(records, "control_nocache_warm"),
            },
            "numba_fastmath_false": {
                "cold": _brief(records, "control_nofastmath_cold"),
                "warm": _brief(records, "control_nofastmath_warm"),
            },
        },
        "passes": [_pass_entry(rec) for rec in records],
        "series_dir": relativize_path(series_dir),
        "note_series": NOTE_SERIES,
    }
    return aggregate


def _brief(records: list[dict[str, Any]], label: str) -> dict[str, Any]:
    """Extrait l'essentiel d'une passe, pour un agregat lisible."""
    for rec in records:
        if rec["label"] == label:
            sample = rec.get("sample", {})
            return {
                "fingerprint": sample.get("fingerprint"),
                "theta_e_mean": sample.get("theta_e_mean"),
                "theta_e_std": sample.get("theta_e_std"),
                "n_new_cache_entries": rec.get("cache_after", {}).get("n_new_entries"),
                # Le volume du cache : sans lui, le compte d'octets cite
                # dans une prose n'a d'appui dans aucun fichier commite.
                "cache_total_bytes": rec.get("cache_after", {}).get("total_bytes"),
            }
    return {}


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Reproduction et mesure de la divergence NUTS induite par le cache PyTensor (#31209)."
        ),
    )
    sub = parser.add_subparsers(dest="command", required=True)

    run = sub.add_parser("run", help="enchaine les experiences et ecrit l'agregat")
    run.add_argument("--out-dir", required=True, help="dossier des JSON de passe")
    run.add_argument("--json", required=True, help="fichier de l'agregat")
    run.add_argument("--series-dir", default=None, help="dossier des series completes")
    run.add_argument("--draws", type=int, default=ISSUE_PROTOCOL["draws"])
    run.add_argument("--tune", type=int, default=ISSUE_PROTOCOL["tune"])
    run.add_argument("--chains", type=int, default=ISSUE_PROTOCOL["chains"])
    run.add_argument("--sampler-seed", type=int, default=REFERENCE_SAMPLER_SEED)
    run.add_argument("--numba-cpu-name", default="", help="NUMBA_CPU_NAME force")
    run.add_argument("--no-numba-cache", action="store_true")
    run.add_argument("--no-fastmath", action="store_true")
    run.add_argument("--skip-controls", action="store_true")

    single = sub.add_parser("pass", help="une passe de mesure (environnement fourni par le parent)")
    single.add_argument("--label", required=True)
    single.add_argument("--compiledir", required=True)
    single.add_argument("--out", required=True)
    single.add_argument("--series-dir", default=None)
    single.add_argument("--draws", type=int, default=ISSUE_PROTOCOL["draws"])
    single.add_argument("--tune", type=int, default=ISSUE_PROTOCOL["tune"])
    single.add_argument("--chains", type=int, default=ISSUE_PROTOCOL["chains"])
    single.add_argument("--sampler-seed", type=int, default=REFERENCE_SAMPLER_SEED)
    single.add_argument("--no-sample", action="store_true")
    single.add_argument("--no-probe", action="store_true")

    one = sub.add_parser(
        "single",
        help=(
            "une passe isolee, avec les options de cache numba et de fastmath "
            "(--no-numba-cache, --no-fastmath)"
        ),
    )
    one.add_argument("--label", required=True)
    one.add_argument("--compiledir", required=True)
    one.add_argument("--out", required=True)
    one.add_argument("--series-dir", default=None)
    one.add_argument("--draws", type=int, default=ISSUE_PROTOCOL["draws"])
    one.add_argument("--tune", type=int, default=ISSUE_PROTOCOL["tune"])
    one.add_argument("--chains", type=int, default=ISSUE_PROTOCOL["chains"])
    one.add_argument("--sampler-seed", type=int, default=REFERENCE_SAMPLER_SEED)
    one.add_argument("--no-sample", action="store_true")
    one.add_argument("--no-probe", action="store_true")
    one.add_argument("--no-numba-cache", action="store_true")
    one.add_argument("--no-fastmath", action="store_true")
    one.add_argument("--numba-cpu-name", default="")

    cmp_parser = sub.add_parser(
        "compare",
        help=("compare des JSON de passe : reconstruit l'agregat complet "
              "sans re-echantillonner"),
    )
    cmp_parser.add_argument("--passes", nargs="+", required=True)
    cmp_parser.add_argument("--out", required=True)
    cmp_parser.add_argument("--series-dir", default=None,
                            help="dossier des series completes (cite dans l'agregat)")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.command == "run":
        comparison = run_experiments(args)
        print(json.dumps(comparison["verdict"], indent=2))
        return 0
    if args.command == "single":
        record = run_single(args)
        print(
            json.dumps(
                {
                    "label": record["label"],
                    "fingerprint": record.get("sample", {}).get("fingerprint"),
                    "theta_e_mean": record.get("sample", {}).get("theta_e_mean"),
                    "theta_e_std": record.get("sample", {}).get("theta_e_std"),
                    "n_new_cache_entries": record["cache_after"]["n_new_entries"],
                    "effective_compiledir": record.get("effective_compiledir"),
                },
                indent=2,
            )
        )
        return 0
    if args.command == "pass":
        record = run_pass(args)
        print(
            json.dumps(
                {
                    "label": record["label"],
                    "fingerprint": record.get("sample", {}).get("fingerprint"),
                    "theta_e_mean": record.get("sample", {}).get("theta_e_mean"),
                    "theta_e_std": record.get("sample", {}).get("theta_e_std"),
                    "n_new_cache_entries": record["cache_after"]["n_new_entries"],
                },
                indent=2,
            )
        )
        return 0
    if args.command == "compare":
        records = [
            json.loads(Path(path).read_text(encoding="utf-8")) for path in args.passes
        ]
        aggregate = build_aggregate(records, args.series_dir)
        Path(args.out).write_text(json.dumps(aggregate, indent=2), encoding="utf-8")
        print(json.dumps(aggregate["verdict"], indent=2))
        return 0
    parser.error("commande inconnue")
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
