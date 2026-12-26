#!/usr/bin/env python3
"""Sonde de protection du volet A de PT-16 (#27376) : qu'est-ce qui protege une tache consolidee ?

Cinq variantes du bras `sommeil` du pilote v1.3 sur une graine PILOTE, memes tirages :

  lineaire        l'expert du pilote (branche de rang faible), sommeil du pilote ;
  lineaire_garde  le meme expert, plus un terme de garde au sommeil ;
  relu            expert non lineaire B.relu(A.LN(h) + c), sommeil du pilote ;
  relu_garde      les deux ;
  routeur         l'expert du pilote derriere une porte par enonce, g_k(x) dans [0, 1] : un
                  detecteur de jetons (plongement seul, sans position), maximum lisse sur l'enonce.
                  Au sommeil, la porte de l'expert neuf apprend a s'ouvrir sur les enonces de la
                  tache courante et a se fermer sur les enonces de format tires au hasard.

Terme de garde : sur des enonces de format tires au hasard dans le vocabulaire (une entite
hors de la tache courante, quatre valeurs d'un meme bloc), l'etudiant doit rendre la
distribution des quatre lettres du modele d'avant la veille (base + experts deja actifs,
adaptateur rapide eteint). Aucune etiquette n'est lue, aucun enonce d'une tache passee n'est
conserve : le modele d'avant la veille se reconstruit en masquant l'adaptateur rapide.

Controles :
  K1  `lineaire` rend, point par point, l'etat que la sonde des masques a releve (--reference) ;
  K2  a St, sans l'expert neuf, on retrouve l'etat du point de sommeil precedent ;
  K3  T0 et W1 sont identiques dans toutes les variantes (memes tirages, meme depart).

Le terme de garde et la porte sont des choix de cette sonde, pas ceux d'une publication : ils
servent a comparer des mecanismes sur le sujet du pilote, pas a reproduire une architecture.

Refuse toute graine d'etude. Ne rend aucun verdict : exploration sur graines pilotes, apres le
resultat nul de la v1.3. Importe le sujet de `sleep_weights_toy.py` sans le modifier.

Usage, sur une base enregistree par `sleep_weights_probe.py pre --save-base` :

    python scripts/research/sleep_weights_protection.py --base <base.pt> --seed 1000 \\
        --reference <masques-1000.json> --out <fichier.json>

`--variantes` restreint le passage ; `--steps N` remplace les pas de veille et de sommeil du
calibrage (essai a blanc, pour les tests). Le fichier est reecrit apres chaque variante.

Codes de retour : 0 sonde ecrite et controles tous vrais ; 1 un controle faux ; 2 usage ou
graine refusee.
"""

from __future__ import annotations

import argparse
import json
import math
import pathlib
import random
import sys
import time
from dataclasses import replace

# Le frere de dossier masque le GPU avant d'importer torch.
from sleep_weights_toy import (  # noqa: E402
    BOS,
    ENTITE0,
    GABARITS,
    GABARITS_VUS,
    ID_MOT,
    LARGEUR,
    LETTRES,
    MOT0,
    PAD,
    VALEUR0,
    Config,
    Items,
    ModeleTroisNiveaux,
    arrondi,
    donnees_de,
    fixer_trainable,
    graine_de,
    logits_lettre,
    perte,
)

import torch  # noqa: E402
from torch.nn import functional as F  # noqa: E402

GRAINES_PILOTES = (1000, 1001, 1002, 1003, 1004)
CALIBRATION = (
    pathlib.Path(__file__).resolve().parents[1] / "results" / "pt16-sleep-poids-2026-12-22" / "calibration.json"
)
VARIANTES = {
    "lineaire": {"relu": False, "garde": False, "routeur": False},
    "lineaire_garde": {"relu": False, "garde": True, "routeur": False},
    "relu": {"relu": True, "garde": False, "routeur": False},
    "relu_garde": {"relu": True, "garde": True, "routeur": False},
    "routeur": {"relu": False, "garde": False, "routeur": True},
}
N_REVES = 8192
BETA = 1.0
MU = 1.0
CACHE_ROUTEUR = 32


class Sujet:
    """Le modele du pilote, avec un expert lineaire (celui du pilote) ou non lineaire."""

    def __init__(self, cfg: Config, relu: bool, routeur: bool = False, graine: int = 0) -> None:
        self.cfg = cfg
        self.relu = relu
        self.routeur = routeur
        self.modele = ModeleTroisNiveaux(cfg)
        self.biais = [torch.zeros(cfg.rank_slow) for _ in range(cfg.n_experts * cfg.n_layers)]
        # Routeur : un petit reseau par expert, tire avec son propre generateur (le flux
        # principal de torch reste celui du bras `sommeil`).
        g0 = torch.Generator().manual_seed(graine_de(f"{graine}/routeur") % (2**63))
        d = cfg.d_model
        self.r_w1 = [torch.randn(CACHE_ROUTEUR, d, generator=g0) * d**-0.5 for _ in range(cfg.n_experts)]
        self.r_b1 = [torch.zeros(CACHE_ROUTEUR) for _ in range(cfg.n_experts)]
        self.r_w2 = [torch.randn(CACHE_ROUTEUR, generator=g0) * CACHE_ROUTEUR**-0.5 for _ in range(cfg.n_experts)]
        self.r_b2 = [torch.zeros(()) for _ in range(cfg.n_experts)]

    def params_routeur(self, k: int) -> list[torch.Tensor]:
        return [self.r_w1[k], self.r_b1[k], self.r_w2[k], self.r_b2[k]]

    def porte(self, ids: torch.Tensor, length: torch.Tensor, k: int, logit: bool = False) -> torch.Tensor:
        """Porte de l'expert k, une valeur par enonce : detecteur de jetons, maximum lisse sur l'enonce.

        Le maximum dur ne demarre pas : tant qu'un jeton commun aux deux familles d'enonces
        l'emporte, le gradient des deux termes s'annule. Le maximum lisse (log de la moyenne des
        exponentielles) donne un gradient a chaque jeton.
        """
        dans = torch.arange(ids.shape[1])[None, :] < length[:, None]
        jetons = F.layer_norm(self.modele.emb(ids), (self.cfg.d_model,))
        cache = F.relu(jetons @ self.r_w1[k].transpose(0, 1) + self.r_b1[k])
        par_jeton = (cache @ self.r_w2[k] + self.r_b2[k]).masked_fill(~dans, -1e9)
        score = torch.logsumexp(par_jeton, dim=1) - torch.log(length.to(torch.float32))
        return score if logit else torch.sigmoid(score)

    def avant(
        self, ids: torch.Tensor, length: torch.Tensor, rapide: bool, experts: tuple[int, ...], stats: dict | None = None
    ) -> torch.Tensor:
        m = self.modele
        if not self.relu and not self.routeur and stats is None:
            return m(ids, length, rapide, experts)
        portes = {k: self.porte(ids, length, k) for k in experts} if self.routeur else {}
        cfg = self.cfg
        n, taille = ids.shape
        causal = torch.triu(torch.full((taille, taille), -1e9), diagonal=1)
        valide = torch.where(torch.arange(taille)[None, :] < length[:, None], 0.0, -1e9)
        masque = causal[None, None] + valide[:, None, None, :]
        x = m.emb(ids) + m.pos[:taille]
        for l, bloc in enumerate(m.blocs):
            h = bloc.ln0(x)
            entree = x
            if rapide:
                x = x + (h @ m.rapide_a[l].transpose(0, 1)) @ m.rapide_b[l].transpose(0, 1)
            for k in experts:
                i = k * cfg.n_layers + l
                z = h @ m.lent_a[i].transpose(0, 1)
                if self.relu:
                    z = F.relu(z + self.biais[i])
                delta = z @ m.lent_b[i].transpose(0, 1)
                if self.routeur:
                    delta = delta * portes[k][:, None, None]
                if stats is not None:
                    stats[(l, k)] = (delta.norm(dim=-1), entree.norm(dim=-1))
                x = x + delta
            hh = bloc.ln1(x)
            q, kk, v = (w(hh).view(n, taille, bloc.tetes, -1).transpose(1, 2) for w in (bloc.wq, bloc.wk, bloc.wv))
            att = torch.softmax(q @ kk.transpose(-2, -1) / math.sqrt(q.shape[-1]) + masque, dim=-1)
            x = x + bloc.wo((att @ v).transpose(1, 2).reshape(n, taille, cfg.d_model))
            x = x + bloc.w2(F.relu(bloc.w1(bloc.ln2(x))))
        return m.ln_f(x) @ m.emb.weight.T

    @torch.no_grad()
    def precision(self, items: Items, rapide: bool, experts: tuple[int, ...]) -> float | None:
        if items.ids.shape[0] == 0:
            return None
        pred = logits_lettre(self.avant(items.ids, items.length, rapide, experts), items.length)[:, LETTRES].argmax(1)
        return arrondi(float((pred == items.letter).float().mean()))

    def veille(self, items: Items, actifs: tuple[int, ...]) -> None:
        """Veille du pilote (section 6.1), adaptateur rapide seul."""
        cfg = self.cfg
        fixer_trainable(self.modele, self.modele.params_rapide())
        opt = torch.optim.Adam([p for p in self.modele.parameters() if p.requires_grad], cfg.lr_wake)
        n = items.ids.shape[0]
        for _ in range(cfg.steps_wake):
            idx = torch.randint(n, (min(cfg.batch_wake, n),))
            ids, lg, lettre = items.ids[idx], items.length[idx], items.letter[idx]
            opt.zero_grad()
            perte(self.avant(ids, lg, True, actifs), lg, lettre).backward()
            opt.step()

    def sommeil(
        self,
        items: Items,
        expert: int,
        actifs: tuple[int, ...],
        reves: Items | None,
        gen: torch.Generator,
        garde: bool = False,
    ) -> None:
        """Sommeil du pilote (section 6.2) ; avec `reves`, terme de garde ou pression sur la porte."""
        cfg = self.cfg
        params = self.modele.params_expert(expert)
        fixer_trainable(self.modele, params)
        extra = [self.biais[expert * cfg.n_layers + l] for l in range(cfg.n_layers)] if self.relu else []
        if self.routeur:
            extra += self.params_routeur(expert)
        for p in extra:
            p.requires_grad_(True)
        opt = torch.optim.Adam([*params, *extra], cfg.lr_sleep)
        etudiant = (*actifs, expert)
        n = items.ids.shape[0]
        alpha, lam = cfg.alpha, cfg.lam
        for _ in range(cfg.steps_sleep):
            idx = torch.randint(n, (min(cfg.batch_sleep, n),))
            ids, lg = items.ids[idx], items.length[idx]
            with torch.no_grad():
                logp_t = F.log_softmax(logits_lettre(self.avant(ids, lg, True, actifs), lg)[:, LETTRES], dim=1)
                echantillon = torch.multinomial(logp_t.exp(), 1).squeeze(1)
            logp_s = F.log_softmax(logits_lettre(self.avant(ids, lg, False, etudiant), lg)[:, LETTRES], dim=1)
            divergence = (1 - lam) * (logp_t.exp() * (logp_t - logp_s)).sum(1) + lam * (
                logp_s.exp() * (logp_s - logp_t)
            ).sum(1)
            perte_ = alpha * divergence.mean()
            perte_ = perte_ - (1 - alpha) * logp_s.gather(1, echantillon[:, None]).exp().mean()
            if reves is not None:
                j = torch.randint(reves.ids.shape[0], (cfg.batch_sleep,), generator=gen)
                r_ids, r_lg = reves.ids[j], reves.length[j]
            if reves is not None and self.routeur:
                ouvre = self.porte(ids, lg, expert, logit=True)
                ferme = self.porte(r_ids, r_lg, expert, logit=True)
                perte_ = perte_ + MU * (
                    F.binary_cross_entropy_with_logits(ouvre, torch.ones_like(ouvre))
                    + F.binary_cross_entropy_with_logits(ferme, torch.zeros_like(ferme))
                )
            if reves is not None and garde:
                with torch.no_grad():
                    logp_a = F.log_softmax(logits_lettre(self.avant(r_ids, r_lg, False, actifs), r_lg)[:, LETTRES], dim=1)
                logp_e = F.log_softmax(logits_lettre(self.avant(r_ids, r_lg, False, etudiant), r_lg)[:, LETTRES], dim=1)
                perte_ = perte_ + BETA * (logp_a.exp() * (logp_a - logp_e)).sum(1).mean()
            opt.zero_grad()
            perte_.backward()
            opt.step()
        for p in extra:
            p.requires_grad_(False)


def reves_de(graine: int, t: int, cfg: Config) -> Items:
    """Enonces de format tires dans le vocabulaire, entites de la tache courante exclues."""
    rng = random.Random(graine_de(f"{graine}/reves/{t}"))
    debut = ENTITE0 + cfg.entities_pre + (t - 1) * cfg.entities_task
    courantes = set(range(debut, debut + cfg.entities_task))
    total = cfg.entities_pre + cfg.n_tasks * cfg.entities_task
    entites = [ENTITE0 + i for i in range(total) if ENTITE0 + i not in courantes]
    blocs = [[VALEUR0 + 8 * b + j for j in range(8)] for b in range(cfg.n_tasks + 1)]
    ids = torch.full((N_REVES, LARGEUR), PAD, dtype=torch.long)
    length = torch.zeros(N_REVES, dtype=torch.long)
    for i in range(N_REVES):
        prefixe, suffixe = GABARITS[rng.choice(GABARITS_VUS)]
        seq = [BOS, *(ID_MOT[m] for m in prefixe), rng.choice(entites), *(ID_MOT[m] for m in suffixe)]
        for j, v in enumerate(rng.sample(rng.choice(blocs), 4)):
            seq += [LETTRES[j], ID_MOT[")"], v]
        seq += [ID_MOT["Reponse"], ID_MOT[":"]]
        length[i] = len(seq)
        ids[i, : len(seq)] = torch.tensor(seq)
        ids[i, len(seq)] = LETTRES[0]
    return Items(ids, length, torch.zeros(N_REVES, dtype=torch.long))


@torch.no_grad()
def selectivite(sujet: Sujet, enc: list, actifs: tuple[int, ...]) -> dict:
    """A S3 : sortie de chaque expert rapportee a l'entree du bloc, au rang de l'entite et au dernier rang."""
    out: dict = {}
    for s, e in enumerate(enc):
        it = e.test_id
        stats: dict = {}
        sujet.avant(it.ids, it.length, False, actifs, stats)
        est_entite = (it.ids >= ENTITE0) & (it.ids < MOT0)
        est_entite &= torch.arange(it.ids.shape[1])[None, :] < it.length[:, None]
        lignes = torch.arange(it.ids.shape[0])
        for (l, k), (dn, xn) in stats.items():
            r = dn / xn
            out[f"expert{k}_couche{l}_tache{s}"] = {
                "entite": arrondi(float(r[est_entite].mean())),
                "dernier": arrondi(float(r[lignes, it.length - 1].mean())),
            }
    return out


@torch.no_grad()
def portes_s3(sujet: Sujet, enc: list, actifs: tuple[int, ...]) -> dict:
    """A S3 : porte moyenne de chaque expert sur les enonces de test de chaque tache."""
    return {
        f"expert{k}_tache{s}": arrondi(float(sujet.porte(e.test_id.ids, e.test_id.length, k).mean()))
        for k in actifs
        for s, e in enumerate(enc)
    }


def jouer(nom: str, graine: int, cfg: Config, etat_base: list, enc: list) -> dict:
    opts = VARIANTES[nom]
    sujet = Sujet(cfg, opts["relu"], opts["routeur"], graine)
    torch.manual_seed(graine_de(f"{graine}/commun"))
    sujet.modele.remettre_a_zero(etat_base)
    torch.manual_seed(graine_de(f"{graine}/sommeil"))
    gen = torch.Generator().manual_seed(graine_de(f"{graine}/reves/lots") % (2**63))
    points: dict = {}
    k2: list[bool] = []
    secondes = {"veille": 0.0, "sommeil": 0.0}

    def releve(rapide: bool, experts: tuple[int, ...]) -> dict:
        return {
            f"tache{i}": {d: sujet.precision(getattr(e, d), rapide, experts) for d in ("val", "test_id", "test_ood")}
            for i, e in enumerate(enc)
        }

    actifs: tuple[int, ...] = ()
    points["T0"] = releve(True, actifs)
    dernier = points["T0"]
    for t in range(1, cfg.n_tasks + 1):
        train = enc[t].train
        debut = time.perf_counter()
        sujet.veille(train, actifs)
        secondes["veille"] += time.perf_counter() - debut
        points[f"W{t}"] = releve(True, actifs)
        debut = time.perf_counter()
        reves = reves_de(graine, t, cfg) if opts["garde"] or opts["routeur"] else None
        sujet.sommeil(train, t - 1, actifs, reves, gen, garde=opts["garde"])
        secondes["sommeil"] += time.perf_counter() - debut
        anciens = actifs
        actifs = (*actifs, t - 1)
        sujet.modele.remettre_a_zero(None, rapide=True, experts=False)
        k2.append(releve(False, anciens) == dernier)
        points[f"S{t}"] = releve(True, actifs)
        dernier = points[f"S{t}"]
        vu = [dernier[f"tache{i}"]["test_id"] for i in range(cfg.n_tasks + 1)]
        print(json.dumps({"variante": nom, "point": f"S{t}", "test_id": vu}), flush=True)
    return {
        "points": points,
        "K2": k2,
        "secondes": {k: round(v, 1) for k, v in secondes.items()},
        "selectivite_S3": selectivite(sujet, enc, actifs),
        "portes_S3": portes_s3(sujet, enc, actifs) if opts["routeur"] else None,
        "biais_min_max": [
            [arrondi(float(b.min())), arrondi(float(b.max()))] for b in sujet.biais
        ]
        if opts["relu"]
        else None,
    }


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Sonde de protection, graines pilotes seulement.")
    p.add_argument("--base", type=pathlib.Path, required=True)
    p.add_argument("--seed", type=int, required=True)
    p.add_argument("--out", type=pathlib.Path, required=True)
    p.add_argument("--reference", type=pathlib.Path, default=None, help="JSON de la sonde des masques, pour K1")
    p.add_argument("--variantes", nargs="+", default=list(VARIANTES), choices=list(VARIANTES))
    p.add_argument("--threads", type=int, default=2)
    p.add_argument("--steps", type=int, default=0, help="essai a blanc : pas de veille et de sommeil")
    args = p.parse_args(argv)
    if args.seed not in GRAINES_PILOTES:
        p.error(f"graine {args.seed} refusee : pilotes admises {GRAINES_PILOTES}")
    torch.set_num_threads(args.threads)
    cfg = Config(**json.loads(CALIBRATION.read_text(encoding="utf-8"))["retenue"])
    if args.steps:
        cfg = replace(cfg, steps_wake=args.steps, steps_sleep=args.steps)
    enc = donnees_de(args.seed, cfg).encodees
    etat_base = torch.load(args.base, weights_only=True)
    rapport: dict = {
        "nature": "exploration sur graine pilote, aucun verdict",
        "graine": args.seed,
        "torch": torch.__version__,
        "fils": torch.get_num_threads(),
        "pas": {"veille": cfg.steps_wake, "sommeil": cfg.steps_sleep},
        "garde": {"enonces": N_REVES, "beta": BETA, "mu": MU, "cache_routeur": CACHE_ROUTEUR},
        "variantes": {},
        "controles": {},
    }
    for nom in args.variantes:
        rapport["variantes"][nom] = jouer(nom, args.seed, cfg, etat_base, enc)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(rapport, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    v = rapport["variantes"]
    c = rapport["controles"]
    c["K2"] = {nom: all(x["K2"]) for nom, x in v.items()}
    premier = next(iter(v.values()))["points"]
    c["K3"] = all(x["points"][pt] == premier[pt] for x in v.values() for pt in ("T0", "W1"))
    if args.reference is not None and "lineaire" in v and not args.reference.exists():
        c["K1"] = False
        rapport["K1_note"] = "reference absente a la fin du passage : K1 non mesure"
    elif args.reference is not None and "lineaire" in v:
        ref = json.loads(args.reference.read_text(encoding="utf-8"))["points"]
        c["K1"] = all(
            v["lineaire"]["points"][pt][tache][d] == ref[pt]["etat"][tache][d]
            for pt in ref
            for tache in ref[pt]["etat"]
            for d in ("val", "test_id")
        )
    rapport["controles_tous_vrais"] = all(
        (all(x.values()) if isinstance(x, dict) else bool(x)) for x in c.values()
    )
    args.out.write_text(json.dumps(rapport, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(json.dumps({"controles": c}), flush=True)
    return 0 if rapport["controles_tous_vrais"] else 1


if __name__ == "__main__":
    sys.exit(main())
