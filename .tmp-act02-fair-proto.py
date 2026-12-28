"""Prototype: fair section-11 replays. 20 seeds x 3 taus x 2 modes."""
import numpy as np, pymc as pm, warnings, time
warnings.filterwarnings("ignore")

rng = np.random.default_rng(20260825)
K = 20
LAMBDA_TOTAL = 0.12
CV_LAMBDA = 0.25
MU_LOG = np.log(3000.0)
SIGMA = 0.70
T = 3
n_insured = np.array([20, 150, 35, 300, 25, 120, 18, 250, 40, 90, 22, 180, 30, 100, 15, 200, 28, 80, 45, 60])
eta = rng.normal(0, 1, K)
lam_true = LAMBDA_TOTAL * np.exp(CV_LAMBDA * eta - CV_LAMBDA**2 / 2)

def draw_data(tau, seed):
    r = np.random.default_rng(seed)
    uu = r.normal(0, 1, K)
    mu_k = MU_LOG + tau * uu
    NN = r.poisson(n_insured * T * lam_true)
    indiv, seg_id = [], []
    for k in range(K):
        if NN[k] > 0:
            indiv.append(r.normal(mu_k[k], SIGMA, NN[k]))
            seg_id.append(np.full(NN[k], k))
    indiv = np.concatenate(indiv) if indiv else np.array([])
    seg_id = np.concatenate(seg_id) if seg_id else np.array([], dtype=int)
    return mu_k, NN, indiv, seg_id

def baselines_known(NN, indiv, seg_id, mu_k):
    pp_true = lam_true * np.exp(mu_k + SIGMA**2 / 2)
    pp_no = np.full(K, np.nan)
    for k in range(K):
        if NN[k] > 0:
            pp_no[k] = (NN[k] / (n_insured[k] * T)) * np.exp(indiv[seg_id == k].mean() + SIGMA**2 / 2)
    ff_val = (NN.sum() / (n_insured * T).sum()) * np.exp(indiv.mean() + SIGMA**2 / 2)
    return pp_true, pp_no, np.full(K, ff_val)

def baselines_learned(NN, indiv, seg_id, mu_k):
    pp_true = lam_true * np.exp(mu_k + SIGMA**2 / 2)
    # pooled within-segment sd (no-pooling sigma) ; global sd (full-pooling sigma)
    resid = indiv - np.array([indiv[seg_id == k].mean() if NN[k] > 0 else 0.0 for k in seg_id])
    sg_within = np.sqrt(np.sum(resid**2) / max(len(indiv) - K, 1))
    sg_global = indiv.std(ddof=1)
    pp_no = np.full(K, np.nan)
    for k in range(K):
        if NN[k] > 0:
            pp_no[k] = (NN[k] / (n_insured[k] * T)) * np.exp(indiv[seg_id == k].mean() + sg_within**2 / 2)
    ff_val = (NN.sum() / (n_insured * T).sum()) * np.exp(indiv.mean() + sg_global**2 / 2)
    return pp_true, pp_no, np.full(K, ff_val)

def fit_partial(NN, indiv, seg_id, seed, sigma_known, draws=200):
    expo = n_insured * T
    with pm.Model() as m:
        l0 = pm.Normal("l0", np.log(LAMBDA_TOTAL), 0.5); tl = pm.HalfNormal("tl", 0.5)
        et = pm.Normal("et", 0, 1, shape=K); lk = pm.Deterministic("lk", pm.math.exp(l0 + tl * et))
        mu2 = pm.Normal("mu2", MU_LOG, 0.5); t2 = pm.HalfNormal("t2", 0.5)
        uk = pm.Normal("uk", 0, 1, shape=K); mk = pm.Deterministic("mk", mu2 + t2 * uk)
        if sigma_known:
            sg = SIGMA
        else:
            sg = pm.HalfNormal("sg", 0.5)
        pm.Poisson("oN", expo * lk, observed=NN)
        pm.Normal("oS", mk[seg_id], sg, observed=indiv)
        pm.Deterministic("pk", lk * pm.math.exp(mk + sg**2 / 2))
        tr = pm.sample(draws, tune=draws, target_accept=0.9, chains=1,
                       compute_convergence_checks=False, progressbar=False, random_seed=seed)
    pp = tr.posterior["pk"].mean(dim=["chain", "draw"]).values
    t2l = float(tr.posterior["t2"].mean(dim=["chain", "draw"]).values)
    sgl = float(tr.posterior["sg"].mean(dim=["chain", "draw"]).values) if not sigma_known else SIGMA
    return pp, t2l, sgl

def rel_rmse(est, true, mask):
    return np.sqrt(np.mean(((est[mask] - true[mask]) / true[mask]) ** 2))

t0 = time.time()
for mode, known in [("sigma connu pour tous", True), ("sigma appris pour tous (montants individuels)", False)]:
    print(f"=== {mode} ===", flush=True)
    for tau_ in [0.05, 0.25, 0.60]:
        rows = []
        for rep in range(20):
            seed = 20260825 + rep * 7919
            mu_k, NN, indiv, seg_id = draw_data(tau_, seed)
            if known:
                pp_true, pp_no, ff = baselines_known(NN, indiv, seg_id, mu_k)
            else:
                pp_true, pp_no, ff = baselines_learned(NN, indiv, seg_id, mu_k)
            pp_part, t2l, sgl = fit_partial(NN, indiv, seg_id, seed, known)
            m = ~np.isnan(pp_no)
            rows.append((rel_rmse(pp_no, pp_true, m), rel_rmse(ff, pp_true, np.ones(K, bool)),
                         rel_rmse(pp_part, pp_true, np.ones(K, bool)), t2l, sgl))
        a = np.mean(rows, axis=0)
        print(f"  tau={tau_:.2f}  t2_appris={a[3]:.3f}  sg_appris={a[4]:.3f}  "
              f"no={a[0]:.4f}  full={a[1]:.4f}  partial={a[2]:.4f}", flush=True)
print(f"elapsed {time.time()-t0:.0f}s")
