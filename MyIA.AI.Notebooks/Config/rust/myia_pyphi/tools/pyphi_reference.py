"""Valeurs de reference : PyPhi 1.2.0 sur des reseaux tires au hasard.

Usage : pyphi_reference.py GRAINE RESEAUX DONT_EMERGENCE SORTIE
La sortie se relit avec `cargo run --release --example compare_pyphi -- SORTIE`.
"""
import os, sys, random, warnings
os.environ["PYPHI_WELCOME_OFF"] = "yes"
warnings.filterwarnings("ignore")
import numpy as np, pyphi
pyphi.config.PROGRESS_BARS = False
pyphi.config.PARALLEL_CUT_EVALUATION = False
pyphi.config.VALIDATE_SUBSYSTEM_STATES = False
assert pyphi.__version__ == "1.2.0", pyphi.__version__
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); MACRO = int(sys.argv[3])
out = open(sys.argv[4], "w", newline="\n")
def r(x): return repr(float(x))
def tup(p): return ",".join(map(str, p)) or "-"
def tpm_of(n, cm, kind):
    # chaque noeud ne depend que de ses parents : cm et TPM s'accordent
    t = [[0.0]*n for _ in range(1 << n)]
    for j in range(n):
        par = [i for i in range(n) if cm[i][j]]
        table = [rng.choice([0.0, 1.0]) if kind == 0 else round(rng.random(), 2) if kind == 1 else rng.choice([0.0, 0.3, 0.5, 1.0]) for _ in range(1 << len(par))]
        for s in range(1 << n):
            t[s][j] = table[sum(((s >> i) & 1) << k for k, i in enumerate(par))]
    return t
def order(m): return (len(m), m)
for case in range(N):
    n = rng.choice([1, 2, 2, 3, 3, 3, 3, 4]) if case >= MACRO else rng.choice([2, 3, 3])
    dens = rng.choice([0.5, 0.8, 1.0])
    cm = [[1 if rng.random() < dens else 0 for _ in range(n)] for _ in range(n)]
    kind = rng.randrange(3)
    t = tpm_of(n, cm, kind)
    full = rng.random() < 0.3
    state = tuple(rng.randrange(2) for _ in range(n))
    nodes = tuple(range(n)) if rng.random() < 0.75 else tuple(sorted(rng.sample(range(n), rng.randint(1, n))))
    net = pyphi.Network(np.array(t), cm=None if full else np.array(cm))
    cmu = np.ones((n, n), int).tolist() if full else cm
    out.write(f"NET {n} {''.join(str(c) for l in cmu for c in l)} {''.join(map(str, state))} {tup(nodes)} {' '.join(r(x) for l in t for x in l)}\n")
    sub = pyphi.Subsystem(net, state, nodes)
    try:
        pyphi.validate.state_reachable(sub); reach = 1
    except pyphi.exceptions.StateUnreachableError: reach = 0
    phi = float(pyphi.compute.phi(sub))
    out.write(f"PHI {r(phi)} {reach}\n")
    for c in sorted(pyphi.compute.ces(sub), key=lambda c: order(c.mechanism)):
        out.write(f"CON {tup(c.mechanism)} {r(c.phi)} {r(c.cause.phi)} {tup(c.cause.purview)} {r(c.effect.phi)} {tup(c.effect.purview)}\n")
    cx = pyphi.compute.complexes(net, state); mj = pyphi.compute.major_complex(net, state)
    out.write('CPX ' + ' '.join(f"{tup(c.subsystem.node_indices)}={r(c.phi)}" for c in list(cx) + [mj]) + '\n')
    if case < MACRO:
        # la validation est requise ici : phi_by_grain et emergence ecartent par elle
        m = pyphi.macro.emergence(net, state, do_blackbox=False, do_coarse_grain=True, time_scales=[1])
        out.write(f"EME {r(m.phi)} {r(m.micro_phi)} {r(m.emergence)} {str(m.coarse_grain.partition).replace(' ', '')} {tup(m.system)}\n")
        out.write(f"EI {r(pyphi.macro.effective_info(net))}\n")
        for g in pyphi.macro.phi_by_grain(net, state):
            size, phi = g[0], g[1]
            out.write(f"GRA {size} {r(phi)}\n")
out.close()
