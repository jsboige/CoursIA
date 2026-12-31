"""Grokking transformer — track experimental GPU-2 (issue #7258, piece 3).

« track GPU-2 » est le nom du track tel que titré dans l'issue #7258 ; il ne
désigne pas une carte. La carte se désigne par son identité -- cf. Usage.

Extrait l'architecture canonique ``GrokTransformer`` du notebook
``ICT-13b-Grokking-CompressionProgress-Python.ipynb`` et l'instrumentalise pour le
**capstone micro/macro** (issue capstone #7259) : capturer dans la *meme*
trajectoire d'entrainement (1) le **macro-grok** (generalisation soudaine sur
``a*b mod p``) et (2) les **micro-ignitions** (concentration soudaine de
l'activite sur un sous-ensemble de features, lecture Dehaene temporelle de
``ict.workspace``). Le test : les deux signatures co-localisent-elles au grok
point ?

Branche sur le package ``ict`` (PR #7257) :
  - ``ict.beauty`` : compression-progress de Schmidhuber (couche 1) + frontiere
    MDL Levin/PowerPlay (couche 2). Macro-grok via
    ``fold_in_compressibility_curve`` sur la norme des poids ||w||^2 (proxy
    structurel qui, dans le notebook ICT-13b, co-localise son pli avec le grok)
    et ``beauty_events`` sur la prediction-string.
  - ``ict.workspace`` : concentration_series + ignition_events. Micro-ignitions
    via la concentration (Gini) des **hidden states** au token STOP sur un set
    d'evaluation fixe, mesuree a chaque checkpoint.

Architecture : transformeur 1 couche, 4 tetes, d_model=128 (canonique grokking,
Power et al. 2022, recette wd=1.0 / lr=1e-3 verifiee contre 4 implémentations
independantes — cf notebook ICT-13b §1). Multi-seed (>=4 parmi 0/1/7/42/99).

Verdict honnete (gate issue #7258) : signature d'ignition au grok point
(capstone confirme) OU verdict negatif "signature absente = cadre affaibli"
(resultat honnete, pas enjolive). Le notebook CPU (ICT-13b) porte deja la
falsifiabilite ; ce track GPU-2 est le test le plus propre du capstone.

Usage
-----
CPU smoke (sans GPU) :
    python scripts/train_grok_transformer.py --smoke

Run court multi-seed (apres green-light coord) :
    # la carte se designe par son IDENTITE (identifiant lu par `nvidia-smi -L`) ;
    # un numero de carte n'est pas portable d'une machine a l'autre :
    CUDA_VISIBLE_DEVICES=GPU-<uuid> PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
        python scripts/train_grok_transformer.py --seeds 0 1 7 42 --steps 4000

Run complet (5 seeds) :
    CUDA_VISIBLE_DEVICES=GPU-<uuid> python scripts/train_grok_transformer.py

Sortie : ``results/grok_transformer/<timestamp>_seed<seed>.json`` par seed +
``<timestamp>_summary.json`` (capstone co-localisation cross-seed). Les
checkpoints ``.pt`` sont transients (PAS stages dans la PR).

References
----------
- Power et al. (2022), "Grokking: Generalization Beyond Overfitting on Small
  Algorithmic Datasets", arXiv:2201.02177.
- Schmidhuber (2010), compression-progress = beaute (jambe K du cadre ICT).
- Notebook ICT-13b (ce repo) : banc CPU, recette canonique, verdict proxy-dependant.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
import zlib
from datetime import datetime
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

# --- Package ict (beauty + workspace + mdl, PR #7257) -----------------------
# Le script vit dans ICT-Series/scripts/ ; le package ict est un niveau au-dessus.
SCRIPT_DIR = Path(__file__).resolve().parent
SERIES_DIR = SCRIPT_DIR.parent
sys.path.insert(0, str(SERIES_DIR))

from ict import beauty as BTY   # noqa: E402
from ict import workspace as WS  # noqa: E402

RESULTS_DIR = SERIES_DIR / "results" / "grok_transformer"


# =========================================================================== #
#  Architecture canonique du grokking (extrait verbatim du notebook ICT-13b)  #
# =========================================================================== #

class GrokTransformer(nn.Module):
    """Transformeur 1 couche (architecture canonique du grokking).

    Entree : 3 tokens [a, b, STOP] ; on lit la representation en position STOP
    (le jeton STOP appris signe la demande de reponse). Verbatim du notebook
    ICT-13b-Grokking-CompressionProgress-Python.ipynb (Power et al. 2022).
    """

    def __init__(self, vocab: int, d_model: int = 128, n_heads: int = 4,
                 d_ff: int = 512):
        super().__init__()
        self.tok = nn.Embedding(vocab + 1, d_model)   # +1 pour le token STOP
        self.pos = nn.Embedding(3, d_model)
        layer = nn.TransformerEncoderLayer(
            d_model=d_model, nhead=n_heads, dim_feedforward=d_ff,
            batch_first=True, activation="gelu", norm_first=True)
        self.tr = nn.TransformerEncoder(layer, num_layers=1)
        self.ln = nn.LayerNorm(d_model)
        self.head = nn.Linear(d_model, vocab)
        self.stop_id = vocab
        self.register_buffer("pos_ids", torch.arange(3))

    def forward(self, a, b):
        stop = torch.full_like(a, self.stop_id)
        x = torch.stack([a, b, stop], dim=1)             # (B, 3)
        h = self.tok(x) + self.pos(self.pos_ids)
        h = self.tr(h)
        return self.head(self.ln(h[:, -1]))              # lit la position STOP

    @torch.no_grad()
    def stop_representation(self, a, b) -> torch.Tensor:
        """Representation (B, d_model) au token STOP — substrat des micro-ignitions.

        On retire la tete de classification et on lit le hidden state post-LayerNorm
        en position STOP. C'est l'activite qui nourrit ``concentration_series``
        (Gini sur les dimensions d_model) puis ``ignition_events``.
        """
        stop = torch.full_like(a, self.stop_id)
        x = torch.stack([a, b, stop], dim=1)
        h = self.tok(x) + self.pos(self.pos_ids)
        h = self.tr(h)
        return self.ln(h[:, -1])


# =========================================================================== #
#  Dataset : a*b mod p (Power et al. 2022)                                     #
# =========================================================================== #

def build_modmul_dataset(p: int, frac_train: float, rng: np.random.Generator):
    """Couples (a, b) -> a*b mod p. Train = sous-ensemble, test = grille complete."""
    pairs = torch.cartesian_prod(torch.arange(p), torch.arange(p))
    labels = (pairs[:, 0] * pairs[:, 1]) % p
    n = pairs.shape[0]
    perm = rng.permutation(n)
    n_train = int(frac_train * n)
    tr = torch.as_tensor(perm[:n_train], dtype=torch.long)
    return (pairs[tr, 0], pairs[tr, 1], labels[tr],
            pairs[:, 0], pairs[:, 1], labels, n_train)


# =========================================================================== #
#  Proxys K (cf notebook ICT-13b)                                              #
# =========================================================================== #

def weight_norm_sq(model: nn.Module) -> float:
    """Somme des carres de tous les parametres (proxy de la codelength du modele)."""
    return float(sum((pp.detach() ** 2).sum().item() for pp in model.parameters()))


def fisher_trace(model: nn.Module, fish_a, fish_b, fish_y) -> float:
    """Trace de Fisher empirique = moyenne sur un batch de ||grad log p(y|x)||^2.

    Sensibilite locale de la vraisemblance (proxy K "sensibilite"). Verbatim du
    notebook ICT-13b.
    """
    model.zero_grad(set_to_none=True)
    logits = model(fish_a, fish_b)
    logp = torch.log_softmax(logits, dim=-1)
    ll = logp[torch.arange(fish_y.shape[0]), fish_y].sum()
    ll.backward()
    tr = 0.0
    for pp in model.parameters():
        if pp.grad is not None:
            tr += (pp.grad.detach() ** 2).sum().item()
    model.zero_grad(set_to_none=True)
    return tr / fish_y.shape[0]


@torch.no_grad()
def accuracy(model, a, b, y, bs=2048) -> float:
    model.eval()
    tot = 0
    for i in range(0, a.shape[0], bs):
        tot += (model(a[i:i + bs], b[i:i + bs]).argmax(-1) == y[i:i + bs]).sum().item()
    model.train()
    return tot / a.shape[0]


@torch.no_grad()
def prediction_string(model, ev_a, ev_b) -> List[int]:
    """Labels argmax predits sur le set d'eval fixe — substrat de la macro-compressibilite."""
    model.eval()
    preds = model(ev_a, ev_b).argmax(-1).tolist()
    model.train()
    return preds


def pred_zlib_len(preds: List[int]) -> int:
    """Longueur zlib de la prediction-string : proxy de la compressibilite de la sortie."""
    s = ",".join(str(x) for x in preds)
    return len(zlib.compress(s.encode()))


# =========================================================================== #
#  Boucle d'entrainement instrumentee                                          #
# =========================================================================== #

def train_one_seed(
    seed: int, p: int, steps: int, log_every: int, batch: int,
    frac_train: float, device: str, eval_n: int,
) -> dict:
    """Entraine un GrokTransformer sur a*b mod p, capture la trajectoire capstone.

    A chaque checkpoint on journalise :
      - **macro-grok** : te_acc, ||w||^2, Fisher trace, pred-zlib len (proxys K
        du notebook ICT-13b) + la prediction-string complete (pour beauty_events).
      - **micro-ignition** : hidden states au token STOP sur le set d'eval fixe
        (eval_n exemples x d_model) -> concentration Gini par dimension ->
        concentration moyenne du checkpoint (substrat d'ignition_events sur la
        serie temporelle des checkpoints).

    Le capstone co-localise le grok_step (macro) avec les ignitions (micro).
    """
    rng = np.random.default_rng(seed)
    torch.manual_seed(seed)
    np.random.seed(seed)

    tr_a, tr_b, tr_y, te_a, te_b, te_y, n_train = build_modmul_dataset(
        p, frac_train, rng)
    tr_a, tr_b, tr_y = tr_a.to(device), tr_b.to(device), tr_y.to(device)
    te_a, te_b, te_y = te_a.to(device), te_b.to(device), te_y.to(device)

    model = GrokTransformer(p).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=1e-3, weight_decay=1.0)

    # Batch fixe pour la trace de Fisher (verbatim notebook).
    fish_a = tr_a[:128].to(device)
    fish_b = tr_b[:128].to(device)
    fish_y = tr_y[:128].to(device)
    # Set d'eval fixe pour la compressibilite + les hidden states (micro-ignitions).
    ev_a = te_a[:eval_n].to(device)
    ev_b = te_b[:eval_n].to(device)

    rows: List[dict] = []
    conc_per_ckpt: List[np.ndarray] = []   # (eval_n, d_model) par checkpoint
    n_params = sum(pp.numel() for pp in model.parameters())
    t0 = time.time()

    for step in range(1, steps + 1):
        idx = torch.randint(0, n_train, (batch,), device=device)
        loss = F.cross_entropy(model(tr_a[idx], tr_b[idx]), tr_y[idx])
        opt.zero_grad(); loss.backward(); opt.step()

        if step % log_every == 0 or step == 1:
            with torch.no_grad():
                stop_rep = model.stop_representation(ev_a, ev_b).cpu().numpy()
            # concentration Gini par dimension sur le set d'eval : (eval_n, d_model).
            # concentration_series attend (T, K) ; ici T = eval_n, K = d_model.
            # Pas de repli silencieux : une panne de l'instrument se lirait sinon
            # comme une concentration nulle, donc comme une signature absente.
            # L'echec remonte ; la concentration non mesuree est notee NaN.
            try:
                conc_series = WS.concentration_series(stop_rep, metric="gini")
            except Exception:
                conc_series = np.full(eval_n, np.nan)
            conc_mean = (float(np.mean(conc_series))
                         if conc_series.size and np.all(np.isfinite(conc_series))
                         else None)
            conc_per_ckpt.append(conc_series)
            preds = prediction_string(model, ev_a, ev_b)
            row = dict(
                step=step,
                loss=float(loss.item()),
                tr_acc=accuracy(model, tr_a, tr_b, tr_y),
                te_acc=accuracy(model, te_a, te_b, te_y),
                wn=weight_norm_sq(model),
                ftr=fisher_trace(model, fish_a, fish_b, fish_y),
                pzlen=pred_zlib_len(preds),
                conc_mean=conc_mean,
                preds=preds,   # prediction-string (macro-compressibilite)
                n_params=n_params,
            )
            rows.append(row)
            print(f"  [seed {seed}] step {step:5d}  loss {row['loss']:.4f}  "
                  f"tr {row['tr_acc']:.3f}  te {row['te_acc']:.3f}  "
                  f"||w||^2 {row['wn']:.0f}  Ftr {row['ftr']:.2f}  "
                  f"conc {row['conc_mean']:.3f}", flush=True)

    elapsed = time.time() - t0
    return {
        "seed": seed, "p": p, "steps": steps, "log_every": log_every,
        "frac_train": frac_train, "n_train": int(n_train), "n_params": n_params,
        "device": device, "elapsed_s": round(elapsed, 1),
        "rows": rows,
        # Concentration par exemple x checkpoint : empilee pour ignition_events.
        "conc_stack": np.stack(conc_per_ckpt, axis=1) if conc_per_ckpt else None,
    }


# =========================================================================== #
#  Analyse capstone : co-localisation micro/macro                              #
# =========================================================================== #

def grok_step_of(rows: List[dict], tr_thresh: float = 0.95,
                 te_thresh: float = 0.85) -> Optional[int]:
    """Step du grok = premier checkpoint ou train>=tr_thresh ET test>=te_thresh."""
    for r in rows:
        if r["tr_acc"] >= tr_thresh and r["te_acc"] >= te_thresh:
            return int(r["step"])
    return None


def macro_folds(rows: List[dict]) -> Tuple[dict, dict]:
    """Pli de Thom (fold_in_compressibility_curve) sur chaque proxy K macro.

    Reprend les 5 proxys du notebook ICT-13b §3 : ||w||^2, Fisher trace,
    Fisher-MDL, pred-zlib, 1 - test_acc. Renvoie le fold_step de chaque.

    Un proxy dont le pli n'a pas pu etre calcule est **non mesure** : sa valeur
    est ``None`` et la raison est rendue dans le second dictionnaire. Le repli
    silencieux (zeros) est interdit : une panne de l'instrument se lirait
    sinon comme une absence de signature.
    """
    steps = np.array([r["step"] for r in rows], dtype=float)
    wn = np.array([r["wn"] for r in rows], dtype=float)
    ftr = np.array([r["ftr"] for r in rows], dtype=float)
    pz = np.array([r["pzlen"] for r in rows], dtype=float)
    te = np.array([r["te_acc"] for r in rows], dtype=float)
    n_params = rows[0]["n_params"]
    fmdl = 0.5 * np.log2(1.0 + (ftr * wn) / max(n_params, 1))

    folds = {}
    errors = {}
    for name, vals in [
        ("wn", wn), ("ftr", ftr), ("fmdl", fmdl), ("pz", pz), ("1-te", 1.0 - te),
    ]:
        try:
            rep = BTY.fold_in_compressibility_curve(steps, vals, smooth=3)
            folds[name] = rep.get("fold_step")
        except Exception as exc:
            folds[name] = None
            errors[name] = f"{type(exc).__name__}: {exc}"
    return folds, errors


def micro_ignitions(seed_result: dict, q_thresh: float = 0.9,
                    persistence: int = 3) -> Tuple[List[dict], np.ndarray, bool]:
    """Micro-ignitions sur la concentration des hidden states, cross-checkpoint.

    On moyenne la concentration Gini sur le set d'eval a chaque checkpoint ->
    serie temporelle (n_checkpoints,). ``ignition_events`` detecte les fenetres
    persistantes au-dessus du quantile ``q_thresh`` (seuil documente, calibre
    sur la distribution empirique de ``conc``, cf workspace.ignition_events).

    Renvoie (ignitions, serie, mesure) : ``mesure`` est False quand la
    concentration n'a pas pu etre mesuree sur un checkpoint — on ne conclut
    alors **rien** sur les micro-ignitions (une absence d'ignition ne vaut pas
    une absence de signature).
    """
    conc_stack = seed_result.get("conc_stack")
    if conc_stack is None:
        return [], np.array([]), False
    # moyenne sur le set d'eval (axis 0 = exemples) -> (n_checkpoints,)
    conc_t = conc_stack.mean(axis=0)
    if not np.all(np.isfinite(conc_t)):
        return [], conc_t, False
    threshold = float(np.quantile(conc_t, q_thresh))
    igns = WS.ignition_events(conc_t, threshold=threshold, persistence=persistence)
    return igns, conc_t, True


def capstone_verdict_one_seed(seed_result: dict, tol_steps: int = 300) -> dict:
    """Verdict capstone pour une seed : co-localisation micro/macro.

    Macro-grok : fold de ||w||^2 (proxy structurel qui co-localise avec le grok
    dans le notebook ICT-13b) + grok_step behaviorale.
    Micro-ignition : ignitions de concentration sur les hidden states.

    Capstone confirme si une ignition micro tombe pres du grok_step (|ecart|
    <= ``tol_steps``). Sinon : signature absente (cadre affaibli, honnete).

    ``tol_steps`` vaut par defaut 300 pas : trois points de mesure de part et
    d'autre, les checkpoints etant espaces de 100 pas (LOG_EVERY = 100).
    """
    rows = seed_result["rows"]
    steps = [r["step"] for r in rows]
    grok_step = grok_step_of(rows)
    folds, fold_errors = macro_folds(rows)
    igns, conc_t, conc_measured = micro_ignitions(seed_result)
    ckpt_step = np.array(steps, dtype=float)
    # Tolerance = 3 points de mesure de part et d'autre (3 * LOG_EVERY = 300 pas).
    tol = float(tol_steps)

    ign_steps = []
    coloc = False
    for ig in igns:
        # ig["center"] est un indice de checkpoint -> convertir en step.
        ci = ig.get("center")
        s = float(ckpt_step[ci]) if ci is not None and ci < len(ckpt_step) else None
        ign_steps.append({"center_step": s, "peak": ig.get("peak"),
                          "length": ig.get("length")})
        if grok_step is not None and s is not None and abs(s - grok_step) <= tol:
            coloc = True

    n_macro = sum(1 for v in folds.values() if v is not None and grok_step is not None
                  and abs(v - grok_step) <= tol)

    verdict = "CAPSTONE_CONFIRMED" if (coloc and grok_step is not None) else \
              ("SIGNATURE_ABSENT" if grok_step is not None else "NO_GROK")
    return {
        "seed": seed_result["seed"],
        "grok_step": grok_step,
        "macro_folds": folds,
        "macro_fold_errors": fold_errors,
        "macro_colocated_count": n_macro,
        "micro_ignitions": ign_steps,
        "micro_concentration_measuree": conc_measured,
        "micro_colocated_with_grok": coloc,
        "tolerance_steps": tol,
        "verdict": verdict,
    }


def aggregate_seeds(capstones: List[dict]) -> dict:
    """Agregation honnete cross-seed du verdict capstone.

    Capstone confirme au niveau cluster si >= 50% des seeds voient une
    co-localisation micro/macro. Sinon : signature absente (cadre affaibli),
    resultat honnete que l'issue #7258 accepte.

    Les proxys **non mesures** et les concentrations non mesurees sont
    comptes et rendus : ils ne sont jamais silentement convertis en zeros.
    """
    n = len(capstones)
    confirmed = sum(1 for c in capstones if c["verdict"] == "CAPSTONE_CONFIRMED")
    no_grok = sum(1 for c in capstones if c["verdict"] == "NO_GROK")
    absent = sum(1 for c in capstones if c["verdict"] == "SIGNATURE_ABSENT")
    grok_steps = [c["grok_step"] for c in capstones if c["grok_step"] is not None]
    non_measured = sum(len(c.get("macro_fold_errors", {})) for c in capstones)
    conc_non_measuree = sum(1 for c in capstones
                            if not c.get("micro_concentration_measuree", True))
    # Seuil de confirmation : au moins la moitie des graines (>= 50 %), pas
    # « la moitie arrondie inferieure » : 2 sur 5 ne vaut pas 50 %.
    if confirmed * 2 >= n:
        cluster = "CAPSTONE_CONFIRMED"
    elif no_grok == n:
        cluster = "NO_GROK_ANY_SEED"
    else:
        cluster = "SIGNATURE_ABSENT"
    return {
        "n_seeds": n,
        "n_capstone_confirmed": confirmed,
        "n_signature_absent": absent,
        "n_no_grok": no_grok,
        "n_proxys_non_measures": non_measured,
        "n_graines_concentration_non_measuree": conc_non_measuree,
        "grok_steps": grok_steps,
        "grok_step_median": float(np.median(grok_steps)) if grok_steps else None,
        "cluster_verdict": cluster,
    }


# =========================================================================== #
#  CLI                                                                         #
# =========================================================================== #

def recompute_from_traces(run_ts: str, out_dir: Path, tol_steps: int,
                          curated_out: Optional[str] = None,
                          curated_meta: Optional[str] = None) -> dict:
    """Recalcule le verdict capstone depuis les traces deja mesurees.

    Aucun reentrainement : on relit les ``<ts>_seed<seed>.json`` et on rejoue
    ``capstone_verdict_one_seed`` / ``aggregate_seeds`` avec le code courant.
    Les traces d'origine ne sont jamais modifiees : la sortie est un fichier
    distinct ``<ts>_summary_recalcule.json``.

    ``curated_out`` ecrit l'artefact publie (mesures seules, jamais relues a la
    main) ; ``curated_meta`` est un JSON de prose (note, issue, lecture,
    rejouer) repris tel quel.
    """
    summary_path = out_dir / f"{run_ts}_summary.json"
    with open(summary_path, encoding="utf-8") as fh:
        old_summary = json.load(fh)

    capstones: List[dict] = []
    seed_files: List[str] = []
    for seed_path in sorted(out_dir.glob(f"{run_ts}_seed*.json")):
        with open(seed_path, encoding="utf-8") as fh:
            sr = json.load(fh)
        if sr.get("conc_stack") is not None:
            sr["conc_stack"] = np.asarray(sr["conc_stack"], dtype=float)
        cap = capstone_verdict_one_seed(sr, tol_steps=tol_steps)
        capstones.append(cap)
        seed_files.append(str(seed_path))
        print(f"  seed {cap['seed']:>3} : {cap['verdict']} "
              f"(grok@{cap['grok_step']}, {cap['macro_colocated_count']} folds colocalises, "
              f"tolerance={cap['tolerance_steps']:.0f} pas)")

    agg = aggregate_seeds(capstones)
    out = {
        "timestamp": run_ts,
        "recomputed_from": seed_files,
        "source_summary": str(summary_path),
        "config": old_summary.get("config", {}),
        "tolerance_steps": float(tol_steps),
        "capstones_per_seed": capstones,
        "cluster": agg,
    }
    out_path = out_dir / f"{run_ts}_summary_recalcule.json"
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print(f"\nRecalcul -> {out_path}")
    print(f"  cluster={agg['cluster_verdict']} "
          f"({agg['n_capstone_confirmed']}/{agg['n_seeds']} confirmees, "
          f"{agg['n_proxys_non_measures']} proxys non mesures)")

    if curated_out:
        meta = {}
        if curated_meta:
            with open(curated_meta, encoding="utf-8") as fh:
                meta = json.load(fh)
        curated = dict(meta)
        curated["run_timestamp"] = run_ts
        curated["device"] = old_summary.get("device", "cuda")
        curated["config"] = old_summary.get("config", {})
        curated["capstones_per_seed"] = capstones
        curated["cluster"] = agg
        curated["verdict"] = agg["cluster_verdict"]
        with open(curated_out, "w", encoding="utf-8") as fh:
            json.dump(curated, fh, indent=2, ensure_ascii=False)
        print(f"Artefact publie -> {curated_out}")
    return out


def main():
    parser = argparse.ArgumentParser(
        description="Grokking transformer — capstone micro/macro (issue #7258).")
    parser.add_argument("--smoke", action="store_true",
                        help="CPU smoke : 1 seed, 60 steps, rapide (validation du harnais).")
    parser.add_argument("--seeds", nargs="+", type=int, default=[0, 1, 7, 42, 99])
    parser.add_argument("--p", type=int, default=59, help="Modulus du a*b mod p (premier).")
    parser.add_argument("--steps", type=int, default=4000)
    parser.add_argument("--log-every", type=int, default=100)
    parser.add_argument("--batch", type=int, default=512)
    parser.add_argument("--frac-train", type=float, default=0.30)
    parser.add_argument("--eval-n", type=int, default=300,
                        help="Taille du set d'eval fixe (hidden states + compressibilite).")
    parser.add_argument("--device", default=None,
                        help="Force 'cpu' ou 'cuda'. Defaut : cuda si dispo.")
    parser.add_argument("--out-dir", default=str(RESULTS_DIR))
    parser.add_argument("--recompute-traces", default=None,
                        help="Recalcule le verdict depuis les traces <ts>_seed*.json "
                             "de --out-dir (aucun reentrainement).")
    parser.add_argument("--curated-out", default=None,
                        help="Ecrit l'artefact publie (mesures recalculees) a ce chemin.")
    parser.add_argument("--curated-meta", default=None,
                        help="JSON de prose repris tel quel dans l'artefact publie.")
    args = parser.parse_args()

    if args.recompute_traces:
        out_dir = Path(args.out_dir)
        recompute_from_traces(args.recompute_traces, out_dir, 3 * args.log_every,
                              curated_out=args.curated_out,
                              curated_meta=args.curated_meta)
        return

    if args.smoke:
        args.seeds = [0]
        args.steps = 60
        args.log_every = 20
        if args.device is None:
            args.device = "cpu"

    device = args.device or ("cuda" if torch.cuda.is_available() else "cpu")
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")

    print("=" * 78)
    print("GROKKING TRANSFORMER — capstone micro/macro (issue #7258 piece 3)")
    print("=" * 78)
    print(f"Date: {datetime.now().isoformat()}")
    print(f"Device: {device}  (smoke={args.smoke})")
    print(f"Task: a*b mod {args.p} | frac_train={args.frac_train} | steps={args.steps}")
    print(f"Seeds: {args.seeds} ({len(args.seeds)} seeds)")
    print(f"Log every: {args.log_every} | batch: {args.batch} | eval_n: {args.eval_n}")
    print(f"Output: {out_dir}")
    print()

    capstones: List[dict] = []
    seed_files: List[str] = []
    for i, seed in enumerate(args.seeds):
        print(f"\n{'='*60}\n[{i+1}/{len(args.seeds)}] seed {seed}\n{'='*60}")
        sr = train_one_seed(
            seed=seed, p=args.p, steps=args.steps, log_every=args.log_every,
            batch=args.batch, frac_train=args.frac_train, device=device,
            eval_n=args.eval_n,
        )
        # json ne serialise pas les ndarray ; on convertit conc_stack en list.
        sr_json = {k: v for k, v in sr.items()}
        if sr_json.get("conc_stack") is not None:
            sr_json["conc_stack"] = sr_json["conc_stack"].tolist()
        seed_path = out_dir / f"{ts}_seed{seed}.json"
        with open(seed_path, "w", encoding="utf-8") as fh:
            json.dump(sr_json, fh)
        seed_files.append(str(seed_path))
        print(f"  -> ecrit {seed_path} ({len(sr['rows'])} checkpoints)")

        cap = capstone_verdict_one_seed(sr, tol_steps=3 * args.log_every)
        capstones.append(cap)
        print(f"  CAPSTONE seed {seed}: {cap['verdict']} "
              f"(grok@{cap['grok_step']}, {cap['macro_colocated_count']} macro-folds colocalises, "
              f"{len(cap['micro_ignitions'])} micro-ignitions, "
              f"micro-coloc={cap['micro_colocated_with_grok']})")

    agg = aggregate_seeds(capstones)
    print("\n" + "=" * 78)
    print("CAPSTONE CLUSTER VERDICT")
    print("=" * 78)
    print(f"  {agg['cluster_verdict']}  ({agg['n_capstone_confirmed']}/{agg['n_seeds']} seeds confirmees, "
          f"{agg['n_signature_absent']} signature-absent, {agg['n_no_grok']} no-grok)")
    if agg["grok_step_median"] is not None:
        print(f"  grok_step median cross-seed: {agg['grok_step_median']:.0f}")

    summary = {
        "timestamp": ts,
        "device": device,
        "smoke": args.smoke,
        "config": {
            "p": args.p, "steps": args.steps, "log_every": args.log_every,
            "batch": args.batch, "frac_train": args.frac_train,
            "eval_n": args.eval_n, "seeds": args.seeds,
        },
        "seed_files": seed_files,
        "capstones_per_seed": capstones,
        "cluster": agg,
    }
    summary_path = out_dir / f"{ts}_summary.json"
    with open(summary_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
    print(f"\nResume -> {summary_path}")
    print("\nVerdict honnete (gate issue #7258) : CAPSTONE_CONFIRMED = signature")
    print("d'ignition co-localisee au grok point ; SIGNATURE_ABSENT = cadre affaibli")
    print("(resultat honnete, pas enjolive).")


if __name__ == "__main__":
    main()
