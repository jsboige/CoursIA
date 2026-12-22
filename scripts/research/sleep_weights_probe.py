#!/usr/bin/env python3
"""Sondes de dimensionnement du volet A de PT-16 (#27376), sur la graine pilote seulement.

Le calibrage v1.2 s'est arrete a la porte de pre-entrainement, et les quatre
sondes qui l'ont explique n'avaient ni commande ni fichier : elles n'etaient
pas rejouables. Ce module les remplace par des courbes que l'on peut refaire.

Il ne rend aucun verdict, ne joue aucun bras et refuse toute graine d'etude :
une sonde sert a **choisir une grille avant de la sceller**, jamais a lire une
hypothese. Il importe le sujet de `sleep_weights_toy.py` sans le modifier.

Deux sondes :

  * `pre`  : pre-entrainement sur la tache 0, precision relevee tous les
    `--every` pas. `--per-pair` est le nombre d'enonces d'apprentissage par
    couple (gabarit, entite) : 8 est la valeur scellee (2 304 enonces). Les
    enonces ajoutes au-dela de 8 sont tires par un flux separe et excluent
    ceux de la validation et du test, qui restent donc **les memes** ;
  * `wake` : a partir d'une base enregistree, la sequence de veilles du bras
    `seq` (adaptateurs rapides seuls), meme releve.

`--d-model` et `--layers` sondent la capacite du sujet (FFN de deux fois la
largeur, comme le sujet scelle) ; sans eux, le sujet est celui du protocole.
Une base se relit avec les memes valeurs que celles qui l'ont produite.

Une courbe vaut toute une grille : le tirage des lots ne depend que de la
graine, et une evaluation ne consomme aucun alea. Le point releve au pas `P`
est donc celui qu'un entrainement de `P` pas aurait rendu.

Usage :

    python scripts/research/sleep_weights_probe.py pre --steps 16000 --batch 128 \\
        --out <fichier.json> --save-base <base.pt>
    python scripts/research/sleep_weights_probe.py wake --base <base.pt> \\
        --steps 400 --every 25 --out <fichier.json>

Codes de retour : 0 sonde ecrite ; 2 usage ou graine refusee.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import random
import sys
import time

# Le frere de dossier vide `CUDA_VISIBLE_DEVICES` avant d'importer torch.
from sleep_weights_toy import (  # noqa: E402
    GABARITS_TENUS,
    GABARITS_VUS,
    Config,
    Items,
    ModeleTroisNiveaux,
    Tache,
    _decoupe,
    arrondi,
    encoder,
    evaluer,
    fixer_trainable,
    generer_taches,
    graine_de,
    perte,
    preparer,
)

import torch  # noqa: E402

GRAINE_PILOTE = 1000
PAR_COUPLE_SCELLE = 8


def sujet(args: argparse.Namespace) -> Config:
    """Configuration scellee, sauf la largeur et le nombre de couches quand la sonde les change."""
    return Config(d_model=args.d_model, n_layers=args.layers, d_ff=2 * args.d_model)


def etendre_apprentissage(t0: Tache, graine: int, par_couple: int) -> Items:
    """Enonces d'apprentissage de la tache 0, completes a `par_couple` par (gabarit, entite)."""
    if par_couple < PAR_COUPLE_SCELLE:
        raise ValueError(f"par_couple doit valoir au moins {PAR_COUPLE_SCELLE}")
    train = t0.train
    if par_couple > PAR_COUPLE_SCELLE:
        vus = {(g, e, *o) for d in (t0.train, t0.val, t0.test_id) for g, e, o in d}
        rng = random.Random(graine_de(f"taches/{graine}/extension"))
        train = train + _decoupe(
            rng, GABARITS_VUS + GABARITS_TENUS, t0.valeurs, t0.correspondance, par_couple - PAR_COUPLE_SCELLE, vus
        )
    return encoder(train, t0.correspondance)


def courbe(modele, items: Items, steps: int, every: int, lr: float, lot: int, releve) -> None:
    """Meme boucle que `entrainer`, avec un releve tous les `every` pas (et au dernier)."""
    opt = torch.optim.Adam([p for p in modele.parameters() if p.requires_grad], lr)
    n = items.ids.shape[0]
    cumul = 0.0
    depuis = 0
    for pas in range(1, steps + 1):
        idx = torch.randint(n, (min(lot, n),))
        ids, lg, lettre = items.ids[idx], items.length[idx], items.letter[idx]
        opt.zero_grad()
        valeur = perte(modele(ids, lg, True, ()), lg, lettre)
        valeur.backward()
        opt.step()
        cumul += valeur.item()
        depuis += 1
        if pas % every == 0 or pas == steps:
            releve(pas, cumul / depuis)
            cumul, depuis = 0.0, 0


def _ecrire(chemin: pathlib.Path, contenu: dict) -> None:
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(json.dumps(contenu, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")


def _entete(args: argparse.Namespace) -> dict:
    exclus = {"out", "save_base", "base"}
    return {
        "graine": GRAINE_PILOTE,
        "sonde": args.commande,
        "reglages": {k: v for k, v in vars(args).items() if k not in exclus | {"commande"}},
        "torch": torch.__version__,
        "fils": torch.get_num_threads(),
        "points": [],
    }


def sonder_pre(args: argparse.Namespace) -> dict:
    cfg = sujet(args)
    t0 = generer_taches(GRAINE_PILOTE, cfg)[0]
    train = etendre_apprentissage(t0, GRAINE_PILOTE, args.per_pair)
    val, test = encoder(t0.val, t0.correspondance), encoder(t0.test_id, t0.correspondance)
    temoin = Items(*(x[:512] for x in (train.ids, train.length, train.letter)))
    torch.manual_seed(graine_de(f"base/{GRAINE_PILOTE}"))
    modele = ModeleTroisNiveaux(cfg)
    fixer_trainable(modele, modele.params_base())
    rapport = _entete(args) | {
        "enonces_apprentissage": int(train.ids.shape[0]),
        "parametres_base": sum(p.numel() for p in modele.params_base()),
    }
    debut = time.perf_counter()

    def releve(pas: int, perte_moyenne: float) -> None:
        point = {
            "pas": pas,
            "perte": round(perte_moyenne, 4),
            "apprentissage": arrondi(evaluer(modele, temoin, ())),
            "val": arrondi(evaluer(modele, val, ())),
            "test": arrondi(evaluer(modele, test, ())),
            "secondes": round(time.perf_counter() - debut, 1),
        }
        rapport["points"].append(point)
        _ecrire(args.out, rapport)
        print(json.dumps(point), flush=True)
        if args.save_base:
            torch.save([p.detach().clone() for p in modele.params_base()], args.save_base)

    courbe(modele, train, args.steps, args.every, args.lr, args.batch, releve)
    return rapport


def sonder_veille(args: argparse.Namespace) -> dict:
    cfg = sujet(args)
    encodees = preparer(generer_taches(GRAINE_PILOTE, cfg))
    modele = ModeleTroisNiveaux(cfg)
    torch.manual_seed(graine_de(f"{GRAINE_PILOTE}/commun"))
    modele.remettre_a_zero(torch.load(args.base, weights_only=True))
    torch.manual_seed(graine_de(f"{GRAINE_PILOTE}/seq"))
    rapport = _entete(args)
    for t in range(1, cfg.n_tasks + 1):
        fixer_trainable(modele, modele.params_rapide())

        def releve(pas: int, perte_moyenne: float, t: int = t) -> None:
            point = {"tache": t, "pas": pas, "perte": round(perte_moyenne, 4)}
            for i, e in enumerate(encodees[: t + 1]):
                point[f"val{i}"] = arrondi(evaluer(modele, e.val, ()))
            point["ood"] = arrondi(evaluer(modele, encodees[t].test_ood, ()))
            rapport["points"].append(point)
            _ecrire(args.out, rapport)
            print(json.dumps(point), flush=True)

        courbe(modele, encodees[t].train, args.steps, args.every, args.lr, args.batch, releve)
    return rapport


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="commande", required=True)
    p = sub.add_parser("pre")
    p.add_argument("--per-pair", type=int, default=PAR_COUPLE_SCELLE)
    p.add_argument("--save-base", type=pathlib.Path)
    w = sub.add_parser("wake")
    w.add_argument("--base", type=pathlib.Path, required=True)
    for s, lot, every in ((p, 128, 500), (w, 32, 25)):
        s.add_argument("--steps", type=int, required=True)
        s.add_argument("--batch", type=int, default=lot)
        s.add_argument("--every", type=int, default=every)
        s.add_argument("--lr", type=float, default=3e-3)
        s.add_argument("--d-model", type=int, default=Config().d_model)
        s.add_argument("--layers", type=int, default=Config().n_layers)
        s.add_argument("--threads", type=int, default=4)
        s.add_argument("--seed", type=int, default=GRAINE_PILOTE)
        s.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args(argv)
    if args.seed != GRAINE_PILOTE:
        parser.error(f"seule la graine pilote {GRAINE_PILOTE} est admise pour une sonde")
    torch.set_num_threads(args.threads)
    (sonder_pre if args.commande == "pre" else sonder_veille)(args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
