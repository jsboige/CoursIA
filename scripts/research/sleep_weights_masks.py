#!/usr/bin/env python3
"""Sonde des masques du volet A de PT-16 (#27376) : d'ou vient l'oubli du bras `sommeil` ?

Rejoue le bras `sommeil` du pilote v1.3 sur une graine PILOTE, a partir d'une base
enregistree par `sleep_weights_probe.py pre`, et releve a chaque point, en plus de l'etat
que l'instrument publie :

  * l'etat sans le dernier module appris (adaptateur rapide a W, expert neuf a S) ;
  * l'etat ou ce dernier module n'agit que sur une categorie de positions
    (jeton d'entite, jetons de valeur, tout le reste) ;
  * l'amplitude relative de sa sortie, par categorie de positions et par tache ;
  * a S3, la precision de chaque tache sous chaque sous-ensemble d'experts.

Controles d'identite (exacts par construction, verifies ici) :
  C-a  a Wt, sans l'adaptateur rapide, on retrouve l'etat du point de sommeil precedent ;
  C-b  a St, sans l'expert neuf, on retrouve l'etat du point de sommeil precedent ;
  C-c  a S3, le prefixe d'experts (0..s-1) rend l'etat de Ss ;
  C-d  le passage avant reecrit ici rend les memes logits que celui du sujet ;
  C-e  l'etat releve ici est celui que rend `evaluer` du sujet.

Refuse toute graine d'etude. Ne rend aucun verdict : exploration sur graines pilotes, apres le
resultat nul de la v1.3. Importe le sujet de `sleep_weights_toy.py` sans le modifier.

Usage, sur une base enregistree par `sleep_weights_probe.py pre --save-base` :

    python scripts/research/sleep_weights_masks.py --base <base.pt> --seed 1000 --out <fichier.json>

`--steps N` remplace les pas de veille et de sommeil du calibrage : essai a blanc, pour les tests.

Codes de retour : 0 sonde ecrite et controles tous vrais ; 1 un controle faux ; 2 usage ou
graine refusee.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import pathlib
import sys
from dataclasses import replace

# Le frere de dossier masque le GPU avant d'importer torch.
from sleep_weights_toy import (  # noqa: E402
    ENTITE0,
    LETTRES,
    MOT0,
    VALEUR0,
    Config,
    Items,
    ModeleTroisNiveaux,
    arrondi,
    donnees_de,
    entrainer,
    evaluer,
    fixer_trainable,
    graine_de,
    logits_lettre,
    sommeil_ks,
)

import torch  # noqa: E402
from torch.nn import functional as F  # noqa: E402

GRAINES_PILOTES = (1000, 1001, 1002, 1003, 1004)
CALIBRATION = (
    pathlib.Path(__file__).resolve().parents[1] / "results" / "pt16-sleep-poids-2026-12-22" / "calibration.json"
)
CATEGORIES = ("entite", "valeur", "autre")

Branche = tuple[object, torch.Tensor | None]


def categories(ids: torch.Tensor, length: torch.Tensor) -> dict[str, torch.Tensor]:
    """Masques de positions de l'enonce : jeton d'entite, jetons de valeur, tout le reste."""
    dans = torch.arange(ids.shape[1])[None, :] < length[:, None]
    entite = (ids >= ENTITE0) & (ids < MOT0) & dans
    valeur = (ids >= VALEUR0) & (ids < ENTITE0) & dans
    return {
        "entite": entite,
        "valeur": valeur,
        "autre": dans & ~entite & ~valeur,
        "non_entite": dans & ~entite,
    }


def avant(
    modele: ModeleTroisNiveaux,
    ids: torch.Tensor,
    length: torch.Tensor,
    branches: list[Branche],
    stats: dict | None = None,
) -> torch.Tensor:
    """Passage avant du sujet, avec un masque de positions optionnel par branche."""
    cfg = modele.cfg
    n, taille = ids.shape
    causal = torch.triu(torch.full((taille, taille), -1e9), diagonal=1)
    valide = torch.where(torch.arange(taille)[None, :] < length[:, None], 0.0, -1e9)
    masque = causal[None, None] + valide[:, None, None, :]
    x = modele.emb(ids) + modele.pos[:taille]
    for l, bloc in enumerate(modele.blocs):
        h = bloc.ln0(x)
        entree = x
        for nom, m in branches:
            if nom == "rapide":
                a, b = modele.rapide_a[l], modele.rapide_b[l]
            else:
                a, b = modele.lent_a[nom * cfg.n_layers + l], modele.lent_b[nom * cfg.n_layers + l]
            delta = (h @ a.transpose(0, 1)) @ b.transpose(0, 1)
            if m is not None:
                delta = delta * m[..., None].to(delta.dtype)
            if stats is not None:
                stats[(l, nom)] = (delta.norm(dim=-1), entree.norm(dim=-1))
            x = x + delta
        hh = bloc.ln1(x)
        q, k, v = (w(hh).view(n, taille, bloc.tetes, -1).transpose(1, 2) for w in (bloc.wq, bloc.wk, bloc.wv))
        att = torch.softmax(q @ k.transpose(-2, -1) / math.sqrt(q.shape[-1]) + masque, dim=-1)
        x = x + bloc.wo((att @ v).transpose(1, 2).reshape(n, taille, cfg.d_model))
        x = x + bloc.w2(F.relu(bloc.w1(bloc.ln2(x))))
    return modele.ln_f(x) @ modele.emb.weight.T


@torch.no_grad()
def precision(modele: ModeleTroisNiveaux, items: Items, spec: list[tuple[object, str | None]]) -> float:
    cats = categories(items.ids, items.length)
    branches = [(nom, None if cat is None else cats[cat]) for nom, cat in spec]
    pred = logits_lettre(avant(modele, items.ids, items.length, branches), items.length)[:, LETTRES].argmax(1)
    return arrondi(float((pred == items.letter).float().mean()))


@torch.no_grad()
def amplitudes(modele: ModeleTroisNiveaux, enc: list, spec: list[tuple[object, str | None]], nom: object) -> dict:
    """Norme de la sortie de la branche `nom` rapportee a la norme de l'entree du bloc."""
    out = {}
    for i, e in enumerate(enc):
        it = e.test_id
        cats = categories(it.ids, it.length)
        stats: dict = {}
        avant(modele, it.ids, it.length, [(n, None) for n, _ in spec], stats)
        ligne = {}
        for l in range(modele.cfg.n_layers):
            dn, xn = stats[(l, nom)]
            r = dn / xn
            for c in CATEGORIES:
                ligne[f"couche{l}_{c}"] = arrondi(float(r[cats[c]].mean()))
        out[f"tache{i}"] = ligne
    return out


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Sonde des masques, graines pilotes seulement.")
    p.add_argument("--base", type=pathlib.Path, required=True)
    p.add_argument("--seed", type=int, required=True)
    p.add_argument("--out", type=pathlib.Path, required=True)
    p.add_argument("--threads", type=int, default=2)
    p.add_argument("--steps", type=int, default=0, help="essai a blanc : pas de veille et de sommeil")
    args = p.parse_args(argv)
    if args.seed not in GRAINES_PILOTES:
        p.error(f"graine {args.seed} refusee : pilotes admises {GRAINES_PILOTES}")
    torch.set_num_threads(args.threads)
    cfg = Config(**json.loads(CALIBRATION.read_text(encoding="utf-8"))["retenue"])
    if args.steps:
        cfg = replace(cfg, steps_wake=args.steps, steps_sleep=args.steps)
    d = donnees_de(args.seed, cfg)
    enc = d.encodees
    modele = ModeleTroisNiveaux(cfg)
    etat_base = torch.load(args.base, weights_only=True)
    torch.manual_seed(graine_de(f"{args.seed}/commun"))
    modele.remettre_a_zero(etat_base)
    torch.manual_seed(graine_de(f"{args.seed}/sommeil"))

    controles = {"C-a": [], "C-b": [], "C-c": [], "C-d": [], "C-e": []}
    points: dict = {}
    rapport = {
        "nature": "exploration sur graine pilote, aucun verdict",
        "graine": args.seed,
        "bras": "sommeil",
        "torch": torch.__version__,
        "fils": torch.get_num_threads(),
        "points": points,
        "controles": controles,
    }

    def mesure(spec: list[tuple[object, str | None]]) -> dict:
        return {
            f"tache{i}": {"val": precision(modele, e.val, spec), "test_id": precision(modele, e.test_id, spec)}
            for i, e in enumerate(enc)
        }

    def libres(noms) -> list[tuple[object, str | None]]:
        return [(n, None) for n in noms]

    def etat(actifs: tuple[int, ...]) -> dict:
        spec = [("rapide", None), *libres(actifs)]
        m = mesure(spec)
        # C-d : memes logits que le sujet ; C-e : meme precision que `evaluer`.
        it = enc[1].val
        with torch.no_grad():
            mien = avant(modele, it.ids, it.length, [(n, None) for n, _ in spec])
            sien = modele(it.ids, it.length, True, actifs)
        controles["C-d"].append(bool(torch.equal(mien, sien)))
        controles["C-e"].append(
            all(m[f"tache{i}"]["val"] == arrondi(evaluer(modele, e.val, actifs)) for i, e in enumerate(enc))
        )
        return m

    def restreint(nom: object, autres: tuple[int, ...]) -> dict:
        return {
            f"sur_{cat}": mesure([*libres(autres), (nom, cat)]) for cat in ("entite", "valeur", "autre", "non_entite")
        }

    actifs: tuple[int, ...] = ()
    points["T0"] = {"etat": etat(actifs)}
    dernier_sommeil = points["T0"]["etat"]
    etats_s: dict[int, dict] = {0: dernier_sommeil}
    for t in range(1, cfg.n_tasks + 1):
        train = enc[t].train
        fixer_trainable(modele, modele.params_rapide())
        entrainer(modele, train, cfg.steps_wake, cfg.lr_wake, cfg.batch_wake, actifs)
        sans = mesure(libres(actifs))
        controles["C-a"].append(sans == dernier_sommeil)
        points[f"W{t}"] = {
            "etat": etat(actifs),
            "sans_rapide": sans,
            "rapide": restreint("rapide", actifs),
            "amplitude_rapide": amplitudes(modele, enc, [("rapide", None), *libres(actifs)], "rapide"),
        }
        vu = {k: v["test_id"] for k, v in points[f"W{t}"]["etat"].items()}
        print(json.dumps({"point": f"W{t}", "etat": vu}), flush=True)
        sommeil_ks(modele, train, t - 1, actifs, cfg, alpha=cfg.alpha, lam=cfg.lam, imite=True)
        anciens = actifs
        actifs = (*actifs, t - 1)
        modele.remettre_a_zero(None, rapide=True, experts=False)
        sans = mesure(libres(anciens))
        controles["C-b"].append(sans == dernier_sommeil)
        points[f"S{t}"] = {
            "etat": etat(actifs),
            "sans_le_neuf": sans,
            "neuf_seul": mesure(libres((t - 1,))),
            "neuf": restreint(t - 1, anciens),
            "amplitude_neuf": amplitudes(modele, enc, libres(actifs), t - 1),
        }
        dernier_sommeil = points[f"S{t}"]["etat"]
        etats_s[t] = dernier_sommeil
        print(json.dumps({"point": f"S{t}", "etat": {k: v["test_id"] for k, v in dernier_sommeil.items()}}), flush=True)
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(rapport, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")

    sous = {}
    for r in range(cfg.n_tasks + 1):
        for s in itertools.combinations(range(cfg.n_tasks), r):
            sous[",".join(map(str, s)) or "aucun"] = mesure(libres(s))
    rapport["sous_ensembles_S3"] = sous
    for s in range(cfg.n_tasks + 1):
        cle = ",".join(map(str, range(s))) or "aucun"
        controles["C-c"].append(sous[cle] == etats_s[s])
    rapport["controles_tous_vrais"] = all(all(v) for v in controles.values())
    args.out.write_text(json.dumps(rapport, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(json.dumps({"controles": {k: (sum(v), len(v)) for k, v in controles.items()}}), flush=True)
    return 0 if rapport["controles_tous_vrais"] else 1


if __name__ == "__main__":
    sys.exit(main())
