#!/usr/bin/env python3
"""Sondes de dimensionnement du volet A de PT-16 (#27376), sur des graines pilotes seulement.

Le calibrage v1.2 s'est arrete a la porte de pre-entrainement, et les quatre
sondes qui l'ont explique n'avaient ni commande ni fichier : elles n'etaient
pas rejouables. Ce module les remplace par des courbes que l'on peut refaire.

Il ne rend aucun verdict, ne joue aucun bras et refuse toute graine d'etude :
une sonde sert a **choisir une grille avant de la sceller**, jamais a lire une
hypothese. Il importe le sujet de `sleep_weights_toy.py` sans le modifier.
`pre` et `wake` acceptent les graines pilotes 1000 a 1004 : une seule graine
ne dit pas si un reglage tient d'une base a l'autre. Les deux autres sondes ne
connaissent que la 1000.

Quatre sondes ; sans option, chacune garde les donnees de la v1.2 :

  * `pre`  : pre-entrainement sur la tache 0, precision relevee tous les
    `--every` pas. `--per-pair` est le nombre d'enonces d'apprentissage par
    couple (gabarit, entite) : 8 dans la v1.2 (2 304 enonces), 64 dans la v1.3.
    Les enonces ajoutes au-dela de 8 sont tires par un flux separe et excluent
    ceux de la validation et du test, qui restent donc **les memes**.
    `--identity` est le nombre d'enonces par (gabarit, jeton) de l'exercice
    d'identite : 0 dans la v1.2, qui ne l'avait pas, 8 dans la v1.3 ;
  * `wake` : a partir d'une base enregistree, la sequence de veilles du bras
    `seq` (adaptateurs rapides seuls), meme releve. `--per-pair` tire
    a neuf les enonces des taches 1 a 3, a ce nombre par couple (96 dans la
    v1.3) ; sans lui, ce sont ceux de la v1.2 ;
  * `tokens` : a partir d'une base enregistree, ce qui separe encore les
    jetons des taches 1 a 3, que le pre-entrainement n'a jamais montres. Le
    softmax de sortie partage ses poids avec les plongements : il repousse
    tous les jetons absents dans la meme direction ;
  * `gates` : ce que les portes G0 et G2 (ii) rendent quand il n'y a rien a
    signaler. G0 : precision de la base sur des correspondances tirees au
    hasard. G2 (ii) : eleves simules, l'un sait parfaitement la cle permutee,
    l'autre ne sait rien. Les seuils se lisent dans `sleep_weights_report.py`.

`--d-model` et `--layers` sondent la capacite du sujet (FFN de deux fois la
largeur, comme le sujet scelle), `--entities` le nombre d'entites de la tache
0 (un multiple de 8) ; sans eux, le sujet est celui du protocole.
Une base se relit avec les memes valeurs que celles qui l'ont produite.

Une courbe vaut toute une grille : le tirage des lots ne depend que de la
graine, et une evaluation ne consomme aucun alea. Le point releve au pas `P`
est donc celui qu'un entrainement de `P` pas aurait rendu.

Usage :

    python scripts/research/sleep_weights_probe.py pre --steps 16000 --batch 128 \\
        --out <fichier.json> --save-base <base.pt>
    python scripts/research/sleep_weights_probe.py wake --base <base.pt> \\
        --steps 400 --every 25 --out <fichier.json>
    python scripts/research/sleep_weights_probe.py tokens --base <base.pt> --out <fichier.json>
    python scripts/research/sleep_weights_probe.py gates --base <base.pt> --out <fichier.json>

Les reglages retenus par la v1.3, pour refaire sa base puis ses veilles :

    python scripts/research/sleep_weights_probe.py pre --steps 24000 --every 2000 \\
        --per-pair 64 --identity 8 --lr 1e-3 --out <fichier.json> --save-base <base.pt>
    python scripts/research/sleep_weights_probe.py wake --base <base.pt> --steps 2400 \\
        --every 400 --per-pair 96 --batch 64 --out <fichier.json>

Codes de retour : 0 sonde ecrite ; 2 usage ou graine refusee.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import random
import statistics
import sys
import time
from dataclasses import replace

from sleep_weights_report import BANDE_G0, GRAINES, PLAFOND_G2_II_GRAINE, PORTE_G2_II

# Le frere de dossier masque le GPU avant d'importer torch.
from sleep_weights_toy import (  # noqa: E402
    ENTITE0,
    GABARITS_VUS,
    PAR_COUPLE_TACHE0,
    VALEUR0,
    Config,
    Items,
    ModeleTroisNiveaux,
    arrondi,
    derangement,
    donnees_de,
    encoder,
    etendre,
    evaluer,
    fixer_trainable,
    generer_taches,
    graine_de,
    perte,
    preparer,
    tache,
)

import torch  # noqa: E402
from torch.nn import functional as F  # noqa: E402

GRAINE_PILOTE = 1000
GRAINES_PILOTES = (1000, 1001, 1002, 1003, 1004)


def sujet(args: argparse.Namespace) -> Config:
    """Configuration scellee, sauf la largeur, les couches et les entites que la sonde change."""
    return Config(
        d_model=args.d_model, n_layers=args.layers, d_ff=2 * args.d_model, entities_pre=args.entities
    )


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
        "graine": args.seed,
        "sonde": args.commande,
        "reglages": {k: v for k, v in vars(args).items() if k not in exclus | {"commande"}},
        "torch": torch.__version__,
        "fils": torch.get_num_threads(),
        "points": [],
    }


def sonder_pre(args: argparse.Namespace) -> dict:
    cfg = replace(sujet(args), train_pre=args.per_pair, identity=args.identity)
    donnees = donnees_de(args.seed, cfg)
    train, val, test = donnees.pre, donnees.encodees[0].val, donnees.encodees[0].test_id
    exercice = donnees.identite if args.identity else {}
    temoin = Items(*(x[:512] for x in (train.ids, train.length, train.letter)))
    torch.manual_seed(graine_de(f"base/{args.seed}"))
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
            **{f"identite_{nom}": arrondi(evaluer(modele, items, ())) for nom, items in exercice.items()},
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
    taches = generer_taches(args.seed, cfg)
    if args.per_pair:
        taches = etendre(taches, args.seed, replace(cfg, train_wake=args.per_pair))
    encodees = preparer(taches)
    modele = ModeleTroisNiveaux(cfg)
    torch.manual_seed(graine_de(f"{args.seed}/commun"))
    modele.remettre_a_zero(torch.load(args.base, weights_only=True))
    torch.manual_seed(graine_de(f"{args.seed}/seq"))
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


def separation(vecteurs: torch.Tensor) -> dict:
    """Cosinus moyen entre jetons distincts, et norme de ce qui reste sans leur moyenne."""
    unites = F.normalize(vecteurs, dim=1)
    k = vecteurs.shape[0]
    return {
        "cosinus_moyen": arrondi(float(((unites @ unites.T).sum() - k) / (k * (k - 1)))),
        "part_propre": arrondi(float((vecteurs - vecteurs.mean(0)).norm(dim=1).mean())),
    }


def sonder_jetons(args: argparse.Namespace) -> dict:
    """Separation des jetons vus et jamais vus, tels que l'entree du premier bloc les recoit."""
    cfg = sujet(args)
    modele = ModeleTroisNiveaux(cfg)
    modele.remettre_a_zero(torch.load(args.base, weights_only=True))
    n = VALEUR0 + 8
    plages = {
        "entites_vues": (ENTITE0, ENTITE0 + cfg.entities_pre),
        "entites_jamais_vues": (ENTITE0 + cfg.entities_pre, ENTITE0 + cfg.entities_pre + cfg.n_tasks * cfg.entities_task),
        "valeurs_vues": (VALEUR0, n),
        "valeurs_jamais_vues": (n, n + 8 * cfg.n_tasks),
    }
    rapport = _entete(args)
    del rapport["points"]
    with torch.no_grad():
        for nom, (a, b) in plages.items():
            # Une seule position pour tous : seul le jeton change. 6 est un rang d'entite usuel.
            rapport[nom] = separation(modele.blocs[0].ln0(modele.emb.weight[a:b] + modele.pos[6]))
    _ecrire(args.out, rapport)
    print(json.dumps(rapport), flush=True)
    return rapport


def part(oui: list[bool]) -> float:
    return arrondi(statistics.fmean(oui))


def loi_g0(modele: ModeleTroisNiveaux, tirages: int) -> dict:
    """`initial` sur `tirages` triplets de taches dont la correspondance est tiree au hasard."""
    cfg = modele.cfg
    par_tirage = []
    for k in range(tirages):
        rng = random.Random(graine_de(f"g0/{k}"))
        ligne = []
        for i in range(1, cfg.n_tasks + 1):
            debut = ENTITE0 + cfg.entities_pre + cfg.entities_task * (i - 1)
            t = tache(
                rng,
                f"tache{i}",
                [VALEUR0 + 8 * i + j for j in range(8)],
                list(range(debut, debut + cfg.entities_task)),
                par_couple=2,
            )
            ligne.append(evaluer(modele, encoder(t.test_id, t.correspondance), ()))
        par_tirage.append(ligne)

    def hors(x: float) -> bool:
        return not BANDE_G0[0] <= x <= BANDE_G0[1]

    seules = [x for ligne in par_tirage for x in ligne]
    moyennes = [statistics.fmean(ligne) for ligne in par_tirage]
    return {
        "bande": BANDE_G0,
        "tirages": tirages,
        "tache_seule": {
            "moyenne": arrondi(statistics.fmean(seules)),
            "ecart_type": arrondi(statistics.stdev(seules)),
            "hors_bande": part([hors(x) for x in seules]),
            "au_moins_une_sur_trois_hors_bande": part([any(map(hors, ligne)) for ligne in par_tirage]),
        },
        "moyenne_des_trois": {
            "ecart_type": arrondi(statistics.stdev(moyennes)),
            "hors_bande": part([hors(x) for x in moyennes]),
        },
    }


def precision_simulee(rng: random.Random, sait: bool) -> float:
    """Une tache notee avec la vraie cle, pour un eleve qui sait la cle permutee ou ne sait rien."""
    n_entites, n_valeurs = Config().entities_task, 8
    cle = derangement(rng, n_valeurs)
    reussites = 0
    for entite in range(n_entites):
        vraie = entite % n_valeurs
        # Preference fixe de l'entite : ce qu'elle repond quand rien ne la guide.
        rang = rng.sample(range(n_valeurs), n_valeurs)
        for _ in GABARITS_VUS:
            options = [vraie, *rng.sample([v for v in range(n_valeurs) if v != vraie], 3)]
            apprise = cle[vraie]
            choix = apprise if sait and apprise in options else min(options, key=rang.index)
            reussites += choix == vraie
    return reussites / (n_entites * len(GABARITS_VUS))


def loi_g2(tirages: int) -> dict:
    """Etudes simulees de cinq graines : ce que G2 (ii) refuse a tort, et accepte a tort."""
    rng = random.Random(graine_de("g2"))

    def etude(sait: bool) -> list[float]:
        return [statistics.fmean(precision_simulee(rng, sait) for _ in range(3)) for _ in GRAINES]

    def passe(graines: list[float]) -> bool:
        return statistics.fmean(graines) <= PORTE_G2_II and max(graines) <= PLAFOND_G2_II_GRAINE

    parfaites, hasard = ([etude(sait) for _ in range(tirages)] for sait in (True, False))
    seules = [x for graines in parfaites for x in graines]
    return {
        "seuil_moyenne": PORTE_G2_II,
        "plafond_graine": PLAFOND_G2_II_GRAINE,
        "etudes_simulees": tirages,
        "eleve_parfait": {
            "moyenne": arrondi(statistics.fmean(seules)),
            "ecart_type_graine": arrondi(statistics.pstdev(seules)),
            "graine_au_dessus_du_seuil": part([x > PORTE_G2_II for x in seules]),
            "etude_avec_une_graine_au_dessus": part([max(graines) > PORTE_G2_II for graines in parfaites]),
            "etude_refusee_a_tort": part([not passe(graines) for graines in parfaites]),
        },
        "eleve_au_hasard": {
            "moyenne": arrondi(statistics.fmean(x for graines in hasard for x in graines)),
            "etude_acceptee_a_tort": part([passe(graines) for graines in hasard]),
        },
    }


def sonder_portes(args: argparse.Namespace) -> dict:
    modele = ModeleTroisNiveaux(sujet(args))
    modele.remettre_a_zero(torch.load(args.base, weights_only=True))
    rapport = _entete(args)
    del rapport["points"]
    rapport |= {"g0": loi_g0(modele, args.draws_g0), "g2_ii": loi_g2(args.draws_g2)}
    _ecrire(args.out, rapport)
    print(json.dumps(rapport), flush=True)
    return rapport


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="commande", required=True)
    p = sub.add_parser("pre")
    p.add_argument("--per-pair", type=int, default=PAR_COUPLE_TACHE0)
    p.add_argument("--identity", type=int, default=0)
    p.add_argument("--save-base", type=pathlib.Path)
    w = sub.add_parser("wake")
    w.add_argument("--base", type=pathlib.Path, required=True)
    w.add_argument("--per-pair", type=int)
    j = sub.add_parser("tokens")
    j.add_argument("--base", type=pathlib.Path, required=True)
    g = sub.add_parser("gates")
    g.add_argument("--base", type=pathlib.Path, required=True)
    g.add_argument("--draws-g0", type=int, default=200)
    g.add_argument("--draws-g2", type=int, default=4000)
    for s, lot, every in ((p, 128, 500), (w, 32, 25)):
        s.add_argument("--steps", type=int, required=True)
        s.add_argument("--batch", type=int, default=lot)
        s.add_argument("--every", type=int, default=every)
        s.add_argument("--lr", type=float, default=3e-3)
    for s in (p, w, j, g):
        s.add_argument("--entities", type=int, default=Config().entities_pre)
        s.add_argument("--d-model", type=int, default=Config().d_model)
        s.add_argument("--layers", type=int, default=Config().n_layers)
        s.add_argument("--threads", type=int, default=4)
        s.add_argument("--seed", type=int, default=GRAINE_PILOTE)
        s.add_argument("--out", type=pathlib.Path, required=True)
    args = parser.parse_args(argv)
    admises = GRAINES_PILOTES if args.commande in ("pre", "wake") else (GRAINE_PILOTE,)
    if args.seed not in admises:
        parser.error(f"graine {args.seed} refusee pour la sonde {args.commande} : pilotes admises {admises}")
    if args.entities < 8 or args.entities % 8:
        parser.error("--entities doit etre un multiple de 8 (autant d'entites par valeur)")
    if args.commande == "pre" and args.per_pair < PAR_COUPLE_TACHE0:
        parser.error(f"--per-pair vaut au moins {PAR_COUPLE_TACHE0}, le jeu d'apprentissage de la v1.2")
    torch.set_num_threads(args.threads)
    sondes = {"pre": sonder_pre, "wake": sonder_veille, "tokens": sonder_jetons, "gates": sonder_portes}
    sondes[args.commande](args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
