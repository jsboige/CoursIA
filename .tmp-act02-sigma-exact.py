"""Exact replication of cells 3+6+24, plus sg reporting."""
import numpy as np, pymc as pm, warnings
warnings.filterwarnings("ignore")

rng = np.random.default_rng(20260825)
K = 20
LAMBDA_TOTAL = 0.12
CV_LAMBDA = 0.25
MU_LOG = np.log(3000.0)
TAU = 0.25
SIGMA = 0.70
T = 3
n_insured = np.array([20, 150, 35, 300, 25, 120, 18, 250, 40, 90, 22, 180, 30, 100, 15, 200, 28, 80, 45, 60])
eta = rng.normal(0, 1, K)
lam_true = LAMBDA_TOTAL * np.exp(CV_LAMBDA * eta - CV_LAMBDA**2 / 2)
u = rng.normal(0, 1, K)
mu_k_true = MU_LOG + TAU * u
N_k = rng.poisson(n_insured * T * lam_true)
sum_logS_k = np.full(K, np.nan)
for k in range(K):
    if N_k[k] > 0:
        sum_logS_k[k] = rng.normal(N_k[k] * mu_k_true[k], SIGMA * np.sqrt(N_k[k]))

def generer(tau, seed, draws=400):
    r = np.random.default_rng(seed)
    uu = r.normal(0, 1, K)
    mu_k = MU_LOG + tau * uu
    NN = r.poisson(n_insured * T * lam_true)
    ssum = np.full(K, np.nan)
    for k in range(K):
        if NN[k] > 0:
            ssum[k] = r.normal(NN[k] * mu_k[k], SIGMA * np.sqrt(NN[k]))
    pp_true = lam_true * np.exp(mu_k + SIGMA**2 / 2)
    pp_no = np.full(K, np.nan)
    for k in range(K):
        if NN[k] > 0:
            pp_no[k] = (NN[k] / (n_insured[k] * T)) * np.exp(ssum[k] / NN[k] + SIGMA**2 / 2)
    ff = np.full(K, (NN.sum() / (n_insured * T).sum()) * np.exp(np.nansum(ssum) / NN.sum() + SIGMA**2 / 2))
    with pm.Model() as m2:
        l0 = pm.Normal("l0", np.log(LAMBDA_TOTAL), 0.5); tl = pm.HalfNormal("tl", 0.5)
        et = pm.Normal("et", 0, 1, shape=K); lk = pm.Deterministic("lk", pm.math.exp(l0 + tl * et))
        mu2 = pm.Normal("mu2", MU_LOG, 0.5); t2 = pm.HalfNormal("t2", 0.5)
        uk = pm.Normal("uk", 0, 1, shape=K); mk = pm.Deterministic("mk", mu2 + t2 * uk)
        sg = pm.HalfNormal("sg", 0.5)
        ix = NN > 0
        pm.Poisson("oN", n_insured * T * lk, observed=NN)
        pm.Normal("oS", NN[ix] * mk[ix], sg * np.sqrt(NN[ix]), observed=ssum[ix])
        pm.Deterministic("pk", lk * pm.math.exp(mk + sg**2 / 2))
        tr = pm.sample(draws, tune=draws, target_accept=0.9, chains=1, compute_convergence_checks=False,
                       progressbar=False, random_seed=seed)
    pp_part = tr.posterior["pk"].mean(dim=["chain", "draw"]).values
    t2_learn = float(tr.posterior["t2"].mean(dim=["chain", "draw"]).values)
    sg_learn = float(tr.posterior["sg"].mean(dim=["chain", "draw"]).values)
    m = ~np.isnan(pp_no)
    r_no = np.sqrt(np.mean(((pp_no[m] - pp_true[m]) / pp_true[m]) ** 2))
    r_full = np.sqrt(np.mean(((ff - pp_true) / pp_true) ** 2))
    r_part = np.sqrt(np.mean(((pp_part - pp_true) / pp_true) ** 2))
    return t2_learn, sg_learn, r_no, r_full, r_part

for tau_ in [0.05, 0.25, 0.60]:
    t2l, sgl, r_no, r_full, r_part = generer(tau_, 20260825)
    print(f"tau={tau_:.2f}  t2_learn={t2l:.3f}  sg_learn={sgl:.3f} (vrai {SIGMA})  "
          f"no={r_no:.4f} full={r_full:.4f} partial={r_part:.4f}", flush=True)
