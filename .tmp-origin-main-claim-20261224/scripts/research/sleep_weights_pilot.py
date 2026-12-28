#!/usr/bin/env python3
"""Pilote du volet A de PT-16 : le mecanisme Sleep a l'echelle jouet (#27376).

Ce module est l'**executeur** du protocole scelle dans
`docs/genai/pt16-sleep-poids-protocole.md` (scellement v1 `37a6d65b33`,
corrections v1.1 `39590dcad2`, v1.2 `3f63555754` et v1.3 `f4e33e4f95`, cette
derniere ecrite apres le calibrage nul de la v1.2 et avant toute graine
d'etude). Il ne concoit rien et ne choisit aucun seuil : bras, budgets,
grille de calibrage et portes sont lus dans le document scelle, qui est sa
seule source de verite. Toute divergence entre le document et ce code est
un defaut de code, jamais un choix.

Le sujet — vocabulaire, donnees, modele a trois niveaux, primitives
d'entrainement, de Knowledge Seeding et de dreaming — vit dans
`sleep_weights_toy.py`, son frere de dossier. La coupure suit le sujet ;
elle vient aussi du cliquet de taille du depot (plafond de 800 lignes
pour un script neuf), que le module unique a 867 lignes franchissait.

Ce que fait l'instrument, et rien de plus :

  * `calibrate` : sur la graine pilote 1000 seulement, parcourt la grille de
    la section 6.3 dans l'ordre, s'arrete au premier palier qui passe sa
    porte, ecrit `calibration.json` avec tous les paliers essaies ;
  * `study` : avec la configuration figee, joue les onze bras de la section 5
    sur une graine d'etude et ecrit leurs mesures brutes ;
  * `merge` : rassemble les fichiers par graine en un seul `runs.json` ;
  * `self-check` : verifie l'empreinte du protocole, l'absence de CUDA, et
    rejoue un couple (graine, bras) pour exiger des mesures identiques.

Refus par conception (section 10 du protocole) : l'instrument refuse de
tourner si le document sur disque ne porte pas l'empreinte scellee, ou si un
dispositif CUDA est visible. Les verdicts ne sont pas calcules ici :
`sleep_weights_report.py` les derive de `runs.json`.

Deux details d'instrument, publies dans le document de resultats : la
precision est l'argument maximum parmi les quatre lettres (la reponse est un
jeton unique), et tous les bras d'une graine partagent la base et le tirage
initial de leurs adaptateurs. La premiere veille n'est pas identique d'un bras
a l'autre pour autant : l'ordre des exemples derive de (graine, nom de bras).

Usage :

    python scripts/research/sleep_weights_pilot.py calibrate --out <dossier>
    python scripts/research/sleep_weights_pilot.py study \\
        --calibration <dossier>/calibration.json --seeds 0 --out <dossier>
    python scripts/research/sleep_weights_pilot.py merge \\
        --dir <dossier> --seeds 0,1,7,42,99
    python scripts/research/sleep_weights_pilot.py self-check --dir <dossier> \\
        --seed 0 --arm sommeil

Codes de retour : 0 ok ; 1 scelle absent ou different, calibrage non
interpretable ou autocontrole en echec ; 2 usage.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import sys
import time
from dataclasses import asdict, replace

# Le frere de dossier pose `CUDA_VISIBLE_DEVICES=-1` avant d'importer torch : il
# s'importe donc avant torch, sinon la variable arriverait trop tard.
from sleep_weights_toy import (  # noqa: E402
    Config,
    Donnees,
    Encodees,
    Items,
    ModeleTroisNiveaux,
    donnees_de,
    entrainer,
    evaluer,
    fixer_trainable,
    fusionner,
    graine_de,
    rever,
    sommeil_ks,
    arrondi,
)

import torch  # noqa: E402  (importe apres le frere, cf commentaire ci-dessus)

# --- Scelle (section 10) ------------------------------------------------------

PROTOCOLE = pathlib.Path(__file__).resolve().parents[2] / "docs" / "genai" / "pt16-sleep-poids-protocole.md"
PROTOCOLE_SHA256 = "6518baa6a944f0b73ae73de4c9e105d026925a1eb2a9446a3b0ecb67f3fac2d0"
SCELLEMENTS = {"v1": "37a6d65b33", "v1.1": "39590dcad2", "v1.2": "3f63555754", "v1.3": "f4e33e4f95"}
GRAINE_PILOTE = 1000
GRAINES_ETUDE = (0, 1, 7, 42, 99)

# --- Bras et points (section 5) ---------------------------------------------------

BRAS = (
    "initial", "seq", "seq_calibre", "reinitialisation",
    "sommeil", "sommeil_sans_expansion", "sommeil_sans_lti", "sommeil_hors_politique",
    "sommeil_reve", "replay", "controle_permute",
)
BRAS_SOMMEIL = frozenset(b for b in BRAS if b.startswith("sommeil")) | {"controle_permute"}
POINTS = ("T0", "W1", "S1", "W2", "S2", "W3", "S3")
PHASES = ("veille", "sommeil", "reve", "supplement")

GRILLE_PRE = (24000,)
GRILLE_VEILLE = (800, 1600, 2400, 3200)
GRILLE_SOMMEIL = ((1e-3, 1), (3e-3, 1), (3e-3, 2))
PORTE_ACQUISITION = 0.90
PORTE_TRANSFERT = 0.10


def verifier_scelle() -> None:
    """Refuse de tourner si le document scelle sur disque a bouge (section 10)."""
    if not PROTOCOLE.is_file():
        raise SystemExit(f"protocole introuvable : {PROTOCOLE.name}")
    empreinte = hashlib.sha256(PROTOCOLE.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    if empreinte != PROTOCOLE_SHA256:
        raise SystemExit(
            f"scelle different : {PROTOCOLE.name} porte {empreinte[:12]}, "
            f"l'instrument attend {PROTOCOLE_SHA256[:12]} (section 10 du protocole)"
        )


def _forme_perte(bras: str, cfg: Config) -> dict:
    """Forme de la perte de sommeil du bras (section 5) : sans LTI, hors politique, ou complete."""
    if bras == "sommeil_sans_lti":
        return {"alpha": 1.0, "lam": cfg.lam, "imite": False}
    if bras == "sommeil_hors_politique":
        return {"alpha": cfg.alpha, "lam": 0.0, "imite": False}
    return {"alpha": cfg.alpha, "lam": cfg.lam, "imite": True}


# --- Bras (section 5) --------------------------------------------------------------


def run_arm(
    modele: ModeleTroisNiveaux,
    etat_base: list[torch.Tensor],
    encodees: list[Encodees],
    bras: str,
    cfg: Config,
    graine: int,
    vraies: list[Encodees] | None = None,
) -> dict:
    """Joue un bras sur la sequence T0, W1, S1, ..., W3, S3 et rend les mesures aux sept points.

    `vraies` sert au seul temoin `controle_permute` : la porte G2 (ii) se notant avec la
    **vraie** correspondance, l'instrument releve en plus `test_id_vraie` et `val_vraie`
    depuis ces encodages, sans quoi la mesure (ii) n'aurait pas de source.
    """
    torch.manual_seed(graine_de(f"{graine}/commun"))
    modele.remettre_a_zero(etat_base)
    torch.manual_seed(graine_de(f"{graine}/{bras}"))
    actifs: tuple[int, ...] = ()
    appris: list[Items] = []
    mesures: dict = {}
    reve: list[dict] = []
    pas = {phase: 0 for phase in PHASES}
    chronos = {phase: 0.0 for phase in PHASES}

    def releve(point: str) -> None:
        mesures[point] = {}
        for i, e in enumerate(encodees):
            m = {nom: arrondi(evaluer(modele, getattr(e, nom), actifs)) for nom in ("val", "test_id", "test_ood")}
            if vraies is not None:
                m["val_vraie"] = arrondi(evaluer(modele, vraies[i].val, actifs))
                m["test_id_vraie"] = arrondi(evaluer(modele, vraies[i].test_id, actifs))
            mesures[point][f"tache{i}"] = m

    def resultat() -> dict:
        return {
            "pas": pas,
            "secondes": {k: round(v, 3) for k, v in chronos.items()},
            "reve": reve,
            "mesures": mesures,
        }

    releve("T0")
    if bras == "initial":
        for point in POINTS[1:]:
            releve(point)
        return resultat()
    for t in range(1, cfg.n_tasks + 1):
        train = encodees[t].train
        debut = time.perf_counter()
        fixer_trainable(modele, modele.params_rapide())
        entrainer(modele, train, cfg.steps_wake, cfg.lr_wake, cfg.batch_wake, actifs)
        chronos["veille"] += time.perf_counter() - debut
        pas["veille"] += cfg.steps_wake
        releve(f"W{t}")
        appris.append(train)
        if bras in BRAS_SOMMEIL:
            debut = time.perf_counter()
            k = 0 if bras == "sommeil_sans_expansion" else t - 1
            sommeil_ks(modele, train, k, actifs, cfg, **_forme_perte(bras, cfg))
            actifs = (*actifs, k)
            modele.remettre_a_zero(None, rapide=True, experts=False)
            chronos["sommeil"] += time.perf_counter() - debut
            pas["sommeil"] += cfg.steps_sleep
            if bras == "sommeil_reve":
                debut = time.perf_counter()
                reve.append(rever(modele, encodees[t].val, train, k, actifs, cfg))
                chronos["reve"] += time.perf_counter() - debut
                pas["reve"] += reve[-1]["pas"]
        elif bras == "reinitialisation":
            modele.remettre_a_zero(None, rapide=True, experts=False)
        elif bras in ("seq_calibre", "replay"):
            debut = time.perf_counter()
            fixer_trainable(modele, modele.params_rapide())
            entrainer(
                modele,
                train if bras == "seq_calibre" else fusionner(appris),
                cfg.steps_sleep,
                cfg.lr_wake,
                cfg.batch_wake,
                actifs,
            )
            chronos["supplement"] += time.perf_counter() - debut
            pas["supplement"] += cfg.steps_sleep
        releve(f"S{t}")
    return resultat()


# --- Pre-entrainement, calibrage (6.3), etude ------------------------------------------


def qualite_base(modele: ModeleTroisNiveaux, d: Donnees) -> dict:
    """Ce que la base sait faire a l'issue du pre-entrainement ; seule la tache 0 porte une porte."""
    return {
        "val": arrondi(evaluer(modele, d.encodees[0].val, ())),
        "test": arrondi(evaluer(modele, d.encodees[0].test_id, ())),
        **{f"identite_{nom}": arrondi(evaluer(modele, items, ())) for nom, items in d.identite.items()},
    }


def pre_entrainer(graine: int, items: Items, cfg: Config) -> tuple[ModeleTroisNiveaux, list[torch.Tensor]]:
    """Base neuve sous la graine `base/<graine>`, puis `steps_pre` pas sur les enonces donnes."""
    torch.manual_seed(graine_de(f"base/{graine}"))
    modele = ModeleTroisNiveaux(cfg)
    fixer_trainable(modele, modele.params_base())
    entrainer(modele, items, cfg.steps_pre, cfg.lr_pre, cfg.batch_pre, ())
    return modele, [p.detach().clone() for p in modele.params_base()]


def calibrer(out: pathlib.Path) -> dict:
    """Grille de la section 6.3 sur la graine pilote, arret au premier palier qui passe sa porte."""
    cfg = Config()
    d = donnees_de(GRAINE_PILOTE, cfg)
    encodees = d.encodees
    paliers: dict = {"pre_entrainement": [], "veille": [], "sommeil": []}
    rapport: dict = {"graine": GRAINE_PILOTE, "paliers": paliers}
    modele = etat_base = None
    garde = None
    for p in GRILLE_PRE:
        modele, etat_base = pre_entrainer(GRAINE_PILOTE, d.pre, replace(cfg, steps_pre=p))
        base = qualite_base(modele, d)
        paliers["pre_entrainement"].append({"pas": p, **base})
        _suivre(out, rapport)
        if min(base["val"], base["test"]) >= PORTE_ACQUISITION:
            garde = p
            break
    if garde is None:
        return rapport | {"interpretable": False, "cause": "pre_entrainement"}
    veille = None
    for w in GRILLE_VEILLE:
        res = run_arm(modele, etat_base, encodees, "seq", replace(cfg, steps_pre=garde, steps_wake=w), GRAINE_PILOTE)
        acq = [res["mesures"][f"W{t}"][f"tache{t}"]["val"] for t in range(1, cfg.n_tasks + 1)]
        paliers["veille"].append({"pas": w, "acquisition": acq})
        _suivre(out, rapport)
        if min(acq) >= PORTE_ACQUISITION:
            veille = w
            break
    if veille is None:
        return rapport | {"interpretable": False, "cause": "veille"}
    passe = None
    for lr_s, mult in GRILLE_SOMMEIL:
        c = replace(cfg, steps_pre=garde, steps_wake=veille, steps_sleep=mult * veille, lr_sleep=lr_s)
        res = run_arm(modele, etat_base, encodees, "sommeil", c, GRAINE_PILOTE)
        acq, ret = res["mesures"]["W1"]["tache1"]["val"], res["mesures"]["S1"]["tache1"]["val"]
        paliers["sommeil"].append({"lr": lr_s, "pas": mult * veille, "acquisition": acq, "retention": ret})
        _suivre(out, rapport)
        if ret >= acq - PORTE_TRANSFERT:
            passe = (lr_s, mult)
            break
    lr_s, mult = passe or GRILLE_SOMMEIL[-1]
    retenue = replace(cfg, steps_pre=garde, steps_wake=veille, steps_sleep=mult * veille, lr_sleep=lr_s)
    return rapport | {"interpretable": True, "sommeil_porte_passee": passe is not None, "retenue": asdict(retenue)}


def etudier(out: pathlib.Path, calibration: dict, graines: list[int], bras_voulus: list[str]) -> None:
    """Graines d'etude, configuration figee : une base par graine, tous les bras demandes."""
    cfg = Config(**calibration["retenue"])
    for graine in graines:
        d = donnees_de(graine, cfg)
        modele, etat_base = pre_entrainer(graine, d.pre, cfg)
        base = qualite_base(modele, d)
        chemin = out / f"etude_graine{graine}.json"
        bras: dict = {}
        for nom in BRAS:
            if nom in bras_voulus:
                permute = nom == "controle_permute"
                bras[nom] = run_arm(
                    modele,
                    etat_base,
                    d.permutees if permute else d.encodees,
                    nom,
                    cfg,
                    graine,
                    vraies=d.encodees if permute else None,
                )
                _ecrire(chemin, _meta(cfg, modele) | {"graine": graine, "base": base, "bras": bras}, indent=1)


def fusionner_runs(dossier: pathlib.Path, graines: list[int]) -> dict:
    """Rassemble les fichiers par graine en `runs.json`, apres controle de coherence."""
    contenus = []
    for g in graines:
        chemin = dossier / f"etude_graine{g}.json"
        if not chemin.is_file():
            raise SystemExit(f"graine {g} absente : {chemin.name} introuvable dans {dossier}")
        c = json.loads(chemin.read_text(encoding="utf-8"))
        if c["graine"] != g or c["protocole_sha256"] != PROTOCOLE_SHA256 or sorted(c["bras"]) != sorted(BRAS):
            raise SystemExit(f"fichier incoherent pour la graine {g} : graine, scelle ou bras absent")
        contenus.append(c)
    runs = {"protocole_sha256": PROTOCOLE_SHA256, "scellements": SCELLEMENTS, "graines": contenus}
    _ecrire(dossier / "runs.json", runs)
    return runs


def _meta(cfg: Config | None, modele: ModeleTroisNiveaux) -> dict:
    """En-tete de chaque fichier de graine : scelle, versions, config, comptes de parametres.

    `cfg` vaut None quand aucun palier n'a ete retenu (calibrage non interpretable).
    Publier alors la configuration par defaut laisserait lire « steps_pre: 0 » juste
    sous des mesures prises a 400, 800 et 1 600 pas ; la cle `config` est donc omise
    et son absence motivee (revue NanoClaw 6252659729).
    """
    compte = lambda ps: sum(p.numel() for p in ps)  # noqa: E731
    try:
        import psutil

        memoire = round(psutil.Process().memory_info().peak_wset / 2**20, 1)
    except (ImportError, AttributeError):  # pragma: no cover - mesure absente : declaree absente
        memoire = None
    entete = {
        "protocole_sha256": PROTOCOLE_SHA256,
        "scellements": SCELLEMENTS,
        "torch": torch.__version__,
        "fils": torch.get_num_threads(),
        "cuda": torch.cuda.is_available(),
        "parametres": {
            "base": compte(modele.params_base()),
            "rapide": compte(modele.params_rapide()),
            "expert": compte(modele.params_expert(0)),
            "experts": sum(compte(modele.params_expert(k)) for k in range(modele.cfg.n_experts)),
        },
        "memoire_crete_mib": memoire,
        "argv": [pathlib.Path(a).name if pathlib.Path(a).is_absolute() else a for a in sys.argv[1:]],
    }
    if cfg is None:
        entete["config_absente"] = (
            "aucun palier interpretable : aucune configuration retenue ; les pas "
            "reellement joues sont dans `paliers`"
        )
    else:
        entete["config"] = asdict(cfg)
    return entete


def _ecrire(chemin: pathlib.Path, contenu: dict, indent: int | None = None) -> None:
    chemin.parent.mkdir(parents=True, exist_ok=True)
    separators = (",", ":") if indent is None else None
    chemin.write_text(
        json.dumps(contenu, ensure_ascii=False, indent=indent, separators=separators) + "\n", encoding="utf-8"
    )


def _suivre(out: pathlib.Path, rapport: dict) -> None:
    """Paliers deja joues, ecrits au fil de l'eau : un arret brutal ne les perd pas."""
    _ecrire(out / "calibration_en_cours.json", rapport, indent=1)


def lire_graine(dossier: pathlib.Path, graine: int) -> dict:
    """Mesures publiees d'une graine : son fichier s'il existe, sinon `runs.json`, seul verse au depot."""
    chemin = dossier / f"etude_graine{graine}.json"
    if chemin.is_file():
        return json.loads(chemin.read_text(encoding="utf-8"))
    runs = dossier / "runs.json"
    if runs.is_file():
        for contenu in json.loads(runs.read_text(encoding="utf-8"))["graines"]:
            if contenu["graine"] == graine:
                return contenu
    raise SystemExit(f"graine {graine} absente de {dossier} : ni {chemin.name}, ni entree dans runs.json")


def autocontrole(dossier: pathlib.Path, graine: int, bras: str, fils: int) -> int:
    """Rejoue un couple (graine, bras) et exige des mesures identiques (section 10)."""
    calibration = json.loads((dossier / "calibration.json").read_text(encoding="utf-8"))
    stocke = lire_graine(dossier, graine)
    if bras not in stocke["bras"]:
        raise SystemExit(f"bras {bras} absent du fichier de la graine {graine}")
    cfg = Config(**calibration["retenue"])
    d = donnees_de(graine, cfg)
    permute = bras == "controle_permute"
    modele, etat_base = pre_entrainer(graine, d.pre, cfg)
    rejoue = run_arm(
        modele,
        etat_base,
        d.permutees if permute else d.encodees,
        bras,
        cfg,
        graine,
        vraies=d.encodees if permute else None,
    )
    reference = stocke["bras"][bras]["mesures"]
    ecarts = [
        (point, tache, cle, valeur, reference[point][tache][cle])
        for point, m in rejoue["mesures"].items()
        for tache, v in m.items()
        for cle, valeur in v.items()
        if valeur != reference[point][tache][cle]
    ]
    if ecarts:
        print(f"AUTOCONTROLE EN ECART ({fils} fils) : {len(ecarts)} mesures differentes, premier = {ecarts[0]}")
        return 1
    n = sum(len(v) for m in rejoue["mesures"].values() for v in m.values())
    print(f"AUTOCONTROLE OK ({fils} fils) : graine {graine}, bras {bras}, {n} mesures identiques")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="commande", required=True)
    c = sub.add_parser("calibrate")
    c.add_argument("--out", required=True, type=pathlib.Path)
    c.add_argument("--threads", type=int, default=4)
    s = sub.add_parser("study")
    s.add_argument("--calibration", required=True, type=pathlib.Path)
    s.add_argument("--seeds", required=True)
    s.add_argument("--out", required=True, type=pathlib.Path)
    s.add_argument("--arms", default="all")
    s.add_argument("--threads", type=int, default=4)
    f = sub.add_parser("merge")
    f.add_argument("--dir", required=True, type=pathlib.Path)
    f.add_argument("--seeds", required=True)
    k = sub.add_parser("self-check")
    k.add_argument("--dir", required=True, type=pathlib.Path)
    k.add_argument("--seed", required=True, type=int)
    k.add_argument("--arm", default="sommeil")
    k.add_argument("--threads", type=int, default=0)
    args = parser.parse_args(argv)
    verifier_scelle()
    if args.commande == "self-check" and not args.threads:
        args.threads = lire_graine(args.dir, args.seed)["fils"]
    if args.commande != "merge":  # la fusion ne calcule rien : elle n'a pas d'option de fils
        torch.set_num_threads(args.threads)
    if torch.cuda.is_available():
        raise SystemExit("dispositif CUDA visible : le protocole est CPU seulement (section 10)")
    graines = [int(x) for x in args.seeds.split(",")] if args.commande in ("study", "merge") else []
    if args.commande == "calibrate":
        rapport = calibrer(args.out)
        retenue = rapport.get("retenue")
        cfg = Config(**retenue) if retenue is not None else None
        # Sans retenue, aucune configuration n'a mesure : `_meta(None, ...)` omet `config`.
        _ecrire(args.out / "calibration.json", rapport | _meta(cfg, ModeleTroisNiveaux(cfg or Config())), indent=1)
        (args.out / "calibration_en_cours.json").unlink(missing_ok=True)
        if not rapport["interpretable"]:
            raise SystemExit(f"calibrage non interpretable : porte « {rapport['cause']} » echouee")
        print(json.dumps({k: rapport[k] for k in ("interpretable", "sommeil_porte_passee", "retenue")}))
    elif args.commande == "study":
        calibration = json.loads(args.calibration.read_text(encoding="utf-8"))
        if "retenue" not in calibration:
            raise SystemExit(
                "calibrage non interpretable : aucune configuration figee, "
                "aucune graine d'etude ne peut tourner"
            )
        etudier(args.out, calibration, graines, list(BRAS) if args.arms == "all" else args.arms.split(","))
    elif args.commande == "merge":
        fusionner_runs(args.dir, graines)
    else:
        return autocontrole(args.dir, args.seed, args.arm, torch.get_num_threads())
    return 0


if __name__ == "__main__":
    sys.exit(main())
