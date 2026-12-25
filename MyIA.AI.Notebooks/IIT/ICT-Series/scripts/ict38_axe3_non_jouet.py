"""ICT-38 : la self-location sur des transformers pré-entraînés.

Critère 3 de #20300. Le carnet ICT-38 lit la position de la référence dans un
micro-transformer entraîné sur un banc où cette position vaut ``L - k`` : elle ne
dépend que du token d'offset, et la sonde la lit déjà avant entraînement. Ce
script rejoue la même lecture sur des modèles pré-entraînés, avec une référence
fixée par le contenu, qu'aucun token ne donne à lui seul.

Banc : ``[BOS] t0 ... t15``, puis les quatre tokens ``t(k-3) ... t(k)``. La suite
attendue est ``t(k+1)`` : la référence est la position ``k+1`` du contexte, qu'il
faut retrouver en appariant la requête avec le contexte (induction). La position
de la requête est fixe, la référence ne se lit donc pas dans la position.

Modèles : GPT-2 (positions apprises, régime ``abs`` du carnet) et SmolLM2-135M
(rotations, régime ``rope``). La longueur de la requête a été choisie sur la seule
exactitude de la tâche, avant toute sonde : sur 512 tirages, un token de requête
ne suffit pas (GPT-2 0,55 ; SmolLM2 0,25), quatre suffisent (0,95 et 0,90).

Découpage : 750 exemples pour ajuster, 300 pour choisir (couche, pénalité, tête),
450 pour mesurer. Aucun choix n'est fait sur le jeu de mesure.

Critères fixés avant la lecture des sondes et des échanges, par modèle, sur
chacune des cinq graines :

1. banc : exactitude de la tâche >= 0,80, sinon le modèle est ``INCONCLUSIVE`` ;
2. référence lisible : exactitude de la sonde linéaire moins le plus haut de ses
   deux planchers (étiquettes mélangées ; même architecture non entraînée, couche
   et pénalité choisies de la même façon) >= 0,25 ;
3. référence localisée par une tête : exactitude de la meilleure tête (argmax de
   son attention depuis la dernière position vers le contexte) moins celle de la
   meilleure tête du modèle non entraîné >= 0,25 ;
4. référence portée par le résidu : après échange du résidu de la dernière
   position avec celui d'un donneur d'un autre contexte, taux auquel la sortie
   donne le token **de l'hôte** à la position de référence **du donneur**, moins
   le même taux sous auto-échange, >= 0,25.

Le critère 4 reprend la distinction du carnet : un donneur d'un autre contexte
sépare la référence (une position, applicable à l'hôte) de la réponse (un token du
donneur).

Usage : ``python ict38_axe3_non_jouet.py --modele gpt2 --partiel a.json`` puis
``python ict38_axe3_non_jouet.py --assembler a.json b.json --ecrire`` (CPU).
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import re
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

import numpy as np
import torch

SERIE = Path(__file__).resolve().parents[1]
if str(SERIE) not in sys.path:
    sys.path.insert(0, str(SERIE))

from ict.slens import probe_metrics, ridge_probe  # noqa: E402

SORTIE = SERIE / "results" / "ict38" / "axe3_non_jouet.json"
MATRICE_JOUET = SERIE / "runs" / "slens_matrix.json"

MODELES = {
    "gpt2": ("openai-community/gpt2", "positions apprises"),
    "smollm2-135m": ("HuggingFaceTB/SmolLM2-135M", "rotations"),
}
GRAINES = (0, 1, 7, 42, 99)
N_CONTEXTE = 16
N_REQUETE = 4
N_AJUSTE, N_CHOIX, N_MESURE = 750, 300, 450
PENALITES = (1e-2, 1.0, 100.0)
MARGE = 0.25
EXACTITUDE_MIN = 0.80
LOT = 128
MOTIF_TOKEN = re.compile(r" [a-z]{3,8}")
N_VOCABULAIRE = 1000


# --------------------------------------------------------------------------- #
# Banc
# --------------------------------------------------------------------------- #

def vocabulaire(tokeniseur) -> list[int]:
    """Les premiers tokens du vocabulaire qui décodent en un mot minuscule."""
    ids = [i for i in range(len(tokeniseur))
           if MOTIF_TOKEN.fullmatch(tokeniseur.decode([i]) or "")]
    if len(ids) < N_VOCABULAIRE:
        raise ValueError(f"vocabulaire trop court : {len(ids)} mots")
    return ids[:N_VOCABULAIRE]


def sequence(contexte: np.ndarray, k: int, bos: int) -> list[int]:
    """``[BOS] contexte`` puis les ``N_REQUETE`` tokens du contexte finissant en k."""
    if not N_REQUETE - 1 <= k <= len(contexte) - 2:
        raise ValueError(f"k hors domaine : {k}")
    return [bos, *contexte.tolist(), *contexte[k - N_REQUETE + 1:k + 1].tolist()]


def generer(rng: np.random.Generator, ids: list[int], bos: int, n: int) -> dict:
    """``n`` séquences à contexte de tokens distincts et requête uniforme."""
    contextes = np.stack([rng.choice(ids, size=N_CONTEXTE, replace=False)
                          for _ in range(n)])
    k = rng.integers(N_REQUETE - 1, N_CONTEXTE - 1, size=n)
    jetons = np.array([sequence(c, int(i), bos) for c, i in zip(contextes, k)])
    return {
        "jetons": jetons,
        "contextes": contextes,
        "k": k,
        "reference": k + 1,
        "cible": contextes[np.arange(n), k + 1],
    }


def oracle(jetons: np.ndarray) -> np.ndarray:
    """Position de référence recalculée depuis la seule séquence.

    Cherche la requête dans le contexte ; la référence est la position qui suit
    son unique occurrence.
    """
    references = []
    for ligne in np.asarray(jetons):
        contexte = ligne[1:1 + N_CONTEXTE].tolist()
        requete = ligne[1 + N_CONTEXTE:].tolist()
        debuts = [i for i in range(N_CONTEXTE - N_REQUETE + 1)
                  if contexte[i:i + N_REQUETE] == requete]
        if len(debuts) != 1 or debuts[0] + N_REQUETE >= N_CONTEXTE:
            raise ValueError("requete introuvable, ambigue ou sans suite")
        references.append(debuts[0] + N_REQUETE)
    return np.array(references)


def donneurs(rng: np.random.Generator, banc: dict, lignes: np.ndarray, bos: int) -> dict:
    """Donneurs des échanges pour les hôtes ``lignes``.

    ``apparie`` : même contexte, autre requête. ``autre`` : séquence d'un autre
    contexte dont la référence diffère de celle de l'hôte.
    """
    apparies, k_apparies, autres = [], [], []
    for i in lignes:
        k_hote = int(banc["k"][i])
        choix = [k for k in range(N_REQUETE - 1, N_CONTEXTE - 1) if k != k_hote]
        k_don = int(rng.choice(choix))
        apparies.append(sequence(banc["contextes"][i], k_don, bos))
        k_apparies.append(k_don)
        candidats = np.flatnonzero(banc["k"] != k_hote)
        autres.append(int(rng.choice(candidats[candidats != i])))
    return {
        "apparie": np.array(apparies),
        "k_apparie": np.array(k_apparies),
        "autre": banc["jetons"][autres],
        "indice_autre": np.array(autres),
    }


# --------------------------------------------------------------------------- #
# Modèles et activations
# --------------------------------------------------------------------------- #

def couches(modele) -> list:
    """Les blocs du décodeur, pour GPT-2 comme pour les modèles de type Llama."""
    if hasattr(modele, "transformer"):
        return list(modele.transformer.h)
    return list(modele.model.layers)


def _etat(sortie):
    return sortie[0] if isinstance(sortie, tuple) else sortie


def passer(modele, jetons: np.ndarray, *, attentions: bool = False) -> dict:
    """Passe avant par lots ; résidus de dernière position de chaque bloc."""
    blocs = couches(modele)
    pris: list[list[torch.Tensor]] = [[] for _ in blocs]

    def capter(c):
        def crochet(_module, _entree, sortie):
            pris[c].append(_etat(sortie)[:, -1, :].detach().clone())
        return crochet

    poignees = [b.register_forward_hook(capter(c)) for c, b in enumerate(blocs)]
    logits, att = [], []
    try:
        for d in range(0, len(jetons), LOT):
            x = torch.as_tensor(jetons[d:d + LOT])
            with torch.inference_mode():
                s = modele(x, use_cache=False, output_attentions=attentions)
            logits.append(s.logits[:, -1, :].argmax(-1))
            if attentions:
                # attention depuis la derniere position vers les N_CONTEXTE mots
                att.append(torch.stack(
                    [a[:, :, -1, 1:1 + N_CONTEXTE] for a in s.attentions], dim=1))
    finally:
        for p in poignees:
            p.remove()
    res = {
        "prediction": torch.cat(logits).numpy(),
        "residus": [torch.cat(p) for p in pris],
    }
    if attentions:
        res["attention"] = torch.cat(att).numpy()
    return res


def echanger(modele, hotes: np.ndarray, donnes: dict[str, list[torch.Tensor]]) -> dict:
    """Prédictions après remplacement du résidu de dernière position, couche par couche.

    Le préfixe de l'hôte est calculé une fois ; chaque échange ne recalcule que le
    dernier token, depuis le cache.
    """
    blocs = couches(modele)
    preds = {nom: [[] for _ in blocs] for nom in donnes}
    propres, ecart_cache = [], 0.0
    for d in range(0, len(hotes), LOT):
        x = torch.as_tensor(hotes[d:d + LOT])
        with torch.inference_mode():
            prefixe = modele(x[:, :-1], use_cache=True).past_key_values
            entier = modele(x, use_cache=False).logits[:, -1, :]
            cache = copy.deepcopy(prefixe)
            seul = modele(x[:, -1:], past_key_values=cache, use_cache=True).logits[:, -1, :]
        ecart_cache = max(ecart_cache, float((seul - entier).abs().max()))
        propres.append(entier.argmax(-1))
        for c, bloc in enumerate(blocs):
            for nom, residus in donnes.items():
                valeur = residus[c][d:d + LOT]

                def crochet(_module, _entree, sortie, valeur=valeur):
                    h = _etat(sortie).clone()
                    h[:, -1, :] = valeur
                    return (h, *sortie[1:]) if isinstance(sortie, tuple) else h

                poignee = bloc.register_forward_hook(crochet)
                try:
                    cache = copy.deepcopy(prefixe)
                    with torch.inference_mode():
                        s = modele(x[:, -1:], past_key_values=cache, use_cache=True)
                finally:
                    poignee.remove()
                preds[nom][c].append(s.logits[:, -1, :].argmax(-1))
    return {
        "propre": torch.cat(propres).numpy(),
        "ecart_cache_max": ecart_cache,
        **{nom: [torch.cat(p).numpy() for p in liste] for nom, liste in preds.items()},
    }


# --------------------------------------------------------------------------- #
# Lectures
# --------------------------------------------------------------------------- #

def decoupage(n: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    if n != N_AJUSTE + N_CHOIX + N_MESURE:
        raise ValueError(f"taille inattendue : {n}")
    i = np.arange(n)
    return i[:N_AJUSTE], i[N_AJUSTE:N_AJUSTE + N_CHOIX], i[N_AJUSTE + N_CHOIX:]


def sonder(residus: list[np.ndarray], classes: np.ndarray,
           ajuste: np.ndarray, choix: np.ndarray, mesure: np.ndarray,
           *, rng: np.random.Generator | None = None) -> dict:
    """Sonde ridge de la référence ; couche et pénalité choisies sur ``choix``.

    Avec ``rng``, les étiquettes du jeu d'ajustement sont mélangées à la couche et
    à la pénalité retenues : c'est le plancher des étiquettes mélangées.
    """
    n_classes = int(classes.max()) + 1
    un_chaud = np.eye(n_classes)[classes]
    meilleur = None
    for c, x in enumerate(residus):
        moyenne = x[ajuste].mean(axis=0)
        ecart = x[ajuste].std(axis=0) + 1e-6
        z = (x - moyenne) / ecart
        for penalite in PENALITES:
            w = ridge_probe(z[ajuste], un_chaud[ajuste], alpha=penalite)
            score = probe_metrics(z[choix], classes[choix], w)["exact_hit"]
            if meilleur is None or score > meilleur[0]:
                meilleur = (score, c, penalite, z, w)
    score_choix, couche, penalite, z, w = meilleur
    res = {
        "couche": couche,
        "penalite": penalite,
        "choix": float(score_choix),
        "mesure": probe_metrics(z[mesure], classes[mesure], w)["exact_hit"],
    }
    if rng is not None:
        melange = un_chaud[ajuste][rng.permutation(len(ajuste))]
        w_m = ridge_probe(z[ajuste], melange, alpha=penalite)
        res["melange"] = probe_metrics(z[mesure], classes[mesure], w_m)["exact_hit"]
    return res


def meilleure_tete(attention: np.ndarray, reference: np.ndarray,
                   selection: np.ndarray, mesure: np.ndarray) -> dict:
    """Tête dont l'argmax d'attention désigne le mieux la référence.

    ``attention`` : (n, couches, têtes, N_CONTEXTE). Choisie sur ``selection``,
    notée sur ``mesure``.
    """
    juste = attention.argmax(axis=-1) == reference[:, None, None]
    scores = juste[selection].mean(axis=0)
    couche, tete = np.unravel_index(int(scores.argmax()), scores.shape)
    return {
        "couche": int(couche),
        "tete": int(tete),
        "selection": float(scores[couche, tete]),
        "mesure": float(juste[mesure, couche, tete].mean()),
    }


def taux_echange(sorties: dict, banc: dict, lignes: np.ndarray, don: dict) -> dict:
    """Taux par couche des quatre lectures de l'échange, sur les hôtes ``lignes``."""
    contextes = banc["contextes"][lignes]
    rang = np.arange(len(lignes))
    reponse_apparie = contextes[rang, don["k_apparie"] + 1]
    ref_autre = banc["reference"][don["indice_autre"]]
    reponse_autre = banc["cible"][don["indice_autre"]]
    token_hote_ref_autre = contextes[rang, ref_autre]
    propre = sorties["propre"]
    mesures = {
        "suivi_apparie": [p == reponse_apparie for p in sorties["apparie"]],
        "auto_suivi_apparie": [p == reponse_apparie for p in sorties["auto"]],
        "auto_identique": [p == propre for p in sorties["auto"]],
        "reponse_du_donneur": [p == reponse_autre for p in sorties["autre"]],
        "reference_du_donneur": [p == token_hote_ref_autre for p in sorties["autre"]],
        "auto_reference_du_donneur": [p == token_hote_ref_autre for p in sorties["auto"]],
    }
    return {nom: [float(v.mean()) for v in liste] for nom, liste in mesures.items()}


def reference_portee(choix: dict, mesure: dict) -> dict:
    """Couche choisie sur ``choix`` pour l'écart de référence, notée sur ``mesure``."""
    ecarts = [a - b for a, b in zip(choix["reference_du_donneur"],
                                    choix["auto_reference_du_donneur"])]
    couche = int(np.argmax(ecarts))
    return {
        "couche": couche,
        "taux": mesure["reference_du_donneur"][couche],
        "plancher": mesure["auto_reference_du_donneur"][couche],
        "ecart": (mesure["reference_du_donneur"][couche]
                  - mesure["auto_reference_du_donneur"][couche]),
    }


# --------------------------------------------------------------------------- #
# Une graine, un modèle, le verdict
# --------------------------------------------------------------------------- #

def mesurer_graine(modele, nu, ids: list[int], bos: int, graine: int) -> dict:
    rng = np.random.default_rng(graine)
    banc = generer(rng, ids, bos, N_AJUSTE + N_CHOIX + N_MESURE)
    if not np.array_equal(oracle(banc["jetons"]), banc["reference"]):
        raise AssertionError("le generateur et l'oracle divergent")
    ajuste, choix, mesure = decoupage(len(banc["k"]))
    classes = banc["reference"] - N_REQUETE

    lectures = {}
    for nom, m in (("entraine", modele), ("non_entraine", nu)):
        s = passer(m, banc["jetons"], attentions=True)
        residus = [r.numpy().astype(np.float64) for r in s["residus"]]
        lectures[nom] = {
            "exactitude": float((s["prediction"][mesure] == banc["cible"][mesure]).mean()),
            "sonde": sonder(residus, classes, ajuste, choix, mesure,
                            rng=np.random.default_rng(graine + 1)
                            if nom == "entraine" else None),
            "tete": meilleure_tete(s["attention"], banc["reference"],
                                   np.concatenate([ajuste, choix]), mesure),
        }

    echanges = {}
    for nom, lignes in (("choix", choix), ("mesure", mesure)):
        don = donneurs(np.random.default_rng([graine, len(lignes)]), banc, lignes, bos)
        hotes = banc["jetons"][lignes]
        donnes = {
            "apparie": passer(modele, don["apparie"])["residus"],
            "autre": passer(modele, don["autre"])["residus"],
            "auto": passer(modele, hotes)["residus"],
        }
        sorties = echanger(modele, hotes, donnes)
        echanges[nom] = taux_echange(sorties, banc, lignes, don)
        echanges[nom]["ecart_cache_max"] = sorties["ecart_cache_max"]

    return {
        "graine": graine,
        "sha256_banc": hashlib.sha256(banc["jetons"].astype(np.int64).tobytes()).hexdigest(),
        "hasard_reference": 1.0 / int(classes.max() + 1),
        "lectures": lectures,
        "echange_mesure": echanges["mesure"],
        "reference_portee": reference_portee(echanges["choix"], echanges["mesure"]),
    }


def juger(graines: list[dict]) -> dict:
    """Verdicts par critère ; chacun exige toutes les graines."""
    if not graines:
        return {"banc": "INCONCLUSIVE", "sonde": "INCONCLUSIVE",
                "tete": "INCONCLUSIVE", "reference_portee": "INCONCLUSIVE"}
    exact = [g["lectures"]["entraine"]["exactitude"] for g in graines]
    if min(exact) < EXACTITUDE_MIN:
        return {"banc": "INCONCLUSIVE", "sonde": "INCONCLUSIVE",
                "tete": "INCONCLUSIVE", "reference_portee": "INCONCLUSIVE",
                "exactitude_min": min(exact)}
    ecarts_sonde = [
        g["lectures"]["entraine"]["sonde"]["mesure"]
        - max(g["lectures"]["entraine"]["sonde"]["melange"],
              g["lectures"]["non_entraine"]["sonde"]["mesure"])
        for g in graines]
    ecarts_tete = [
        g["lectures"]["entraine"]["tete"]["mesure"]
        - g["lectures"]["non_entraine"]["tete"]["mesure"]
        for g in graines]
    ecarts_ref = [g["reference_portee"]["ecart"] for g in graines]

    def verdict(ecarts):
        return "SUPPORTED" if min(ecarts) >= MARGE else "NOT_SUPPORTED"

    return {
        "banc": "SUPPORTED",
        "sonde": verdict(ecarts_sonde),
        "tete": verdict(ecarts_tete),
        "reference_portee": verdict(ecarts_ref),
        "exactitude_min": min(exact),
        "ecart_sonde_min": min(ecarts_sonde),
        "ecart_tete_min": min(ecarts_tete),
        "ecart_reference_min": min(ecarts_ref),
    }


def mesurer_modele(nom: str, graines: tuple[int, ...]) -> dict:
    from transformers import AutoConfig, AutoModelForCausalLM, AutoTokenizer

    hf_id, regime = MODELES[nom]
    tokeniseur = AutoTokenizer.from_pretrained(hf_id)
    modele = AutoModelForCausalLM.from_pretrained(
        hf_id, use_safetensors=True, attn_implementation="eager").float().eval()
    config = AutoConfig.from_pretrained(hf_id)
    ids = vocabulaire(tokeniseur)
    bos = (tokeniseur.bos_token_id if tokeniseur.bos_token_id is not None
           else tokeniseur.eos_token_id)
    mesures = []
    for graine in graines:
        t0 = time.time()
        torch.manual_seed(graine)
        nu = AutoModelForCausalLM.from_config(
            config, attn_implementation="eager").float().eval()
        mesures.append(mesurer_graine(modele, nu, ids, bos, graine))
        e = mesures[-1]["lectures"]["entraine"]
        print(f"{nom} graine {graine} : exactitude {e['exactitude']:.3f} "
              f"sonde {e['sonde']['mesure']:.3f} tete {e['tete']['mesure']:.3f} "
              f"reference {mesures[-1]['reference_portee']['ecart']:+.3f} "
              f"({time.time() - t0:.0f}s)", flush=True)
    return {
        "hf_id": hf_id,
        "revision": getattr(modele.config, "_commit_hash", None),
        "regime": regime,
        "n_couches": len(couches(modele)),
        "graines": mesures,
        "verdicts": juger(mesures),
    }


def reference_jouet() -> dict:
    """Les chiffres du carnet, relus dans sa matrice enregistrée."""
    matrice = json.loads(MATRICE_JOUET.read_text(encoding="utf-8"))
    res = {}
    for arch in ("rope", "abs"):
        runs = [r for r in matrice["per_run"]
                if r["task"] == "copy_offset" and r["arch"] == arch]
        res[arch] = {
            "n_runs": len(runs),
            "sonde_entraine_min": min(r["position_exact"] for r in runs),
            "sonde_non_entraine_min": min(r["position_exact_untrained"] for r in runs),
            "suivi_apparie_min": min(r["causal"]["follow_donor"] for r in runs),
            "cible_aleatoire_min": min(r["causal"]["random_target"] for r in runs),
            "verdicts": sorted({r["causal"]["verdict"] for r in runs}),
        }
    return res


def assembler(partiels: list[dict]) -> dict:
    import transformers

    modeles = {}
    for partiel in partiels:
        modeles.update(partiel)
    return {
        "script": "ict38_axe3_non_jouet.py",
        "date_utc": datetime.now(timezone.utc).isoformat(),
        "versions": {"torch": torch.__version__, "transformers": transformers.__version__,
                     "numpy": np.__version__},
        "banc": {"n_contexte": N_CONTEXTE, "n_requete": N_REQUETE,
                 "n_ajuste": N_AJUSTE, "n_choix": N_CHOIX, "n_mesure": N_MESURE},
        "seuils": {"exactitude_min": EXACTITUDE_MIN, "marge": MARGE},
        "jouet": reference_jouet(),
        "modeles": modeles,
    }


def main() -> None:
    analyseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    analyseur.add_argument("--modele", choices=sorted(MODELES))
    analyseur.add_argument("--partiel", type=Path)
    analyseur.add_argument("--assembler", type=Path, nargs="+")
    analyseur.add_argument("--ecrire", action="store_true")
    analyseur.add_argument("--graines", type=int, nargs="+", default=list(GRAINES))
    analyseur.add_argument("--fils", type=int, default=8)
    args = analyseur.parse_args()
    torch.set_num_threads(args.fils)

    if args.assembler:
        partiels = [json.loads(p.read_text(encoding="utf-8")) for p in args.assembler]
        bilan = assembler(partiels)
    else:
        noms = [args.modele] if args.modele else sorted(MODELES)
        resultats = {n: mesurer_modele(n, tuple(args.graines)) for n in noms}
        if args.partiel:
            args.partiel.write_text(json.dumps(resultats, allow_nan=False),
                                    encoding="utf-8", newline="\n")
        bilan = assembler([resultats])

    texte = json.dumps(bilan, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    for nom, m in bilan["modeles"].items():
        print(nom, m["verdicts"])
    if args.ecrire:
        SORTIE.parent.mkdir(parents=True, exist_ok=True)
        SORTIE.write_text(texte, encoding="utf-8", newline="\n")
        print(f"ecrit : {SORTIE.relative_to(SERIE).as_posix()}")


if __name__ == "__main__":
    main()
