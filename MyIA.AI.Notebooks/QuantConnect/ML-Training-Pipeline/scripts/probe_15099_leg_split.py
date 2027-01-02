#!/usr/bin/env python
"""Separe les jambes de budget d'une campagne GRPO/DAPO et mesure ce que l'agregat `summarize` confond.

Contexte (issue #15293, harnais `scripts/probe_15099_dapo_grpo.py`).

Une campagne GRPO/DAPO se lit par etage de taille, et chaque etage a un
budget de completion : `TIER_MAX_COMPLETION` vaut 384 pour l'etage 0.8-2B et
1024 pour l'etage 8-14B (harnais l. 80) ; le budget d'un run suit l'etage par
defaut (harnais l. 2500-2506). Deux graines du meme modele entrainees a des
budgets differents ne sont donc PAS interchangeables : leur taux de
troncuration n'est pas le meme, donc leur signal d'apprentissage non plus.

Or `summarize` lit les artefacts recursivement (harnais l. 2234) et regroupe
les graines par `model_key` SEUL (harnais l. 2254-2256). Rien dans le
fichier d'agregat ne dit de quel budget vient une graine. Le jour ou une
graine de l'etage 8-14B est produite a son budget nominal 1024, elle atterrit
dans le meme seau `qwen3_8b` que les graines 384 deja commitees : les
moyennes, les intervalles +-1 std et le verdict inter-etage (BEATS) se
melangent, et rien ne signale le melange.

Ce script :

1. lit les artefacts JSON de la campagne ;
2. classe les runs avec la classification du harnais (`classify_run`) ;
3. regroupe les graines SCOREES par jambe de budget (le champ
   `max_completion_length` de l'artefact) ;
4. recalcule, par jambe, les statistiques par modele, la table par etage et
   le verdict inter-etage, en APPELANT les fonctions du harnais
   (`build_tier_table`) : aucune regle du comparatif n'est reecrite ici ;
5. compare l'agregat "par modele" (ce que fait `summarize`) a l'agregat
   "par jambe" (ce qu'il faudrait) ;
6. en mode sonde, mesure sur une COPIE TEMPORAIRE ce que changerait
   l'arrivee d'une graine dans une autre jambe.

La sonde ne produit AUCUNE mesure d'entrainement : elle copie un artefact
de la campagne, en change le champ `max_completion_length` et le `seed`, puis
recalcule les agregats. Elle mesure la SENSIBILITE de l'agregat a l'arrivee
d'une graine dans une autre jambe. La valeur copiee est declaree dans la
sortie : un resultat de sonde n'est jamais un resultat de run.

Usage :

    python scripts/probe_15099_leg_split.py
    python scripts/probe_15099_leg_split.py --json
    python scripts/probe_15099_leg_split.py --markdown
    python scripts/probe_15099_leg_split.py --sans-sonde

Code de sortie : 0 si l'agregat par modele et l'agregat par jambe concordent
sur les artefacts reels (cas attendu aujourd'hui : une seule jambe de
budget) ET si l'agregat par modele reproduit l'agregat publie
(`summary.json`) au chiffre pres ; 1 sinon. Une discordance de la premiere
sorte signale que les chiffres publies melangent des budgets, une discordance
de la seconde que le harnais ou les artefacts ont bouge depuis la publication.
Le controle de concordance porte aussi sur la PRESENCE d'un modele de chaque
cote : un modele score ici et absent du resume publie (ou l'inverse) est un
ecart, jamais un cas ignore.

Le rendu markdown donne DEUX tableaux annonces separement : le premier est
par jambe de budget, et les moyennes d'etage y sont etiquetees par leur
budget (le seau `tiers` existe deja par jambe) ; le second porte l'agregat
tous budgets confondus, celui que produit `summarize`.
"""

from __future__ import annotations

import argparse
import json
import shutil
import sys
import tempfile
from pathlib import Path
from typing import Any

# Le harnais vit dans le meme dossier. On l'ajoute explicitement au
# `sys.path` parce que `python -I` (mode des organes du depot) retire le
# repertoire du script de la recherche de modules.
SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import probe_15099_dapo_grpo as harness  # noqa: E402

MOTIF_GRAINES = "*_seed*.json"
RESULTATS_PAR_DEFAUT = harness.REPO_RESULTS
# Graine utilisee par la sonde : 9001 est hors des graines de la campagne,
# pour qu'une sonde ne puisse pas etre confondue avec un run reel.
GRAINES_SONDE = 9001


def lire_runs(results_dir: Path) -> list[tuple[str, Path, dict[str, Any]]]:
    """Les artefacts de graine, lus recursivement comme le fait `summarize`."""
    runs: list[tuple[str, Path, dict[str, Any]]] = []
    for chemin in sorted(results_dir.rglob(MOTIF_GRAINES)):
        try:
            donnees = json.loads(chemin.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            print(f"artefact illisible ignore : {chemin} ({exc})")
            continue
        runs.append((chemin.name, chemin, donnees))
    return runs


def classer(
    runs: list[tuple[str, Path, dict[str, Any]]],
) -> tuple[list[tuple[str, Path, dict[str, Any]]], list[dict[str, Any]]]:
    """Separe les graines SCOREES (les seules comparables) des autres runs.

    La classification est celle du harnais (`classify_run`) : un smoke, un run
    partiel, un run arrete par la garde d'entree et un artefact sans budget
    de pas ne se melangent jamais a une graine.
    """
    scores: list[tuple[str, Path, dict[str, Any]]] = []
    autres: list[dict[str, Any]] = []
    for nom, chemin, donnees in runs:
        classe = harness.classify_run(nom, donnees)
        if classe == "seed" and donnees.get("post_eval") is not None:
            scores.append((nom, chemin, donnees))
        else:
            autres.append({
                "nom": nom,
                "chemin": str(chemin),
                "classe": classe,
                "model_key": donnees.get("model_key"),
                "seed": donnees.get("seed"),
            })
    return scores, autres


def jambe(donnees: dict[str, Any]) -> int | None:
    """La jambe de budget d'un artefact : son `max_completion_length`."""
    budget = donnees.get("max_completion_length")
    if isinstance(budget, bool) or not isinstance(budget, (int, float)):
        return None
    return int(budget)


def _recompenses(donnees: dict[str, Any]) -> tuple[float, float]:
    pre = donnees["pre_eval"]["reward_mean"]
    post = donnees["post_eval"]["reward_mean"]
    return float(pre), float(post)


def stats_modele(model_key: str, items: list[tuple[str, Path, dict[str, Any]]]) -> dict[str, Any]:
    """Statistiques d'un modele, avec les MEMES formules que le harnais.

    L'ecart-type est celui de POPULATION (divise par n), comme au harnais
    (l. 2296-2297) : un ecart-type d'echantillon rendrait les intervalles
    +-1 std du comparatif non comparables a ceux publies.
    """
    triees = sorted(items, key=lambda item: item[2]["seed"])
    deltas: list[float] = []
    pre_valeurs: list[float] = []
    post_valeurs: list[float] = []
    for _nom, _chemin, donnees in triees:
        pre, post = _recompenses(donnees)
        pre_valeurs.append(pre)
        post_valeurs.append(post)
        deltas.append(post - pre)
    moyenne = sum(deltas) / len(deltas)
    ecart = (sum((d - moyenne) ** 2 for d in deltas) / len(deltas)) ** 0.5
    modele = harness.MODELS.get(model_key, {})
    return {
        "label": modele.get("label", model_key),
        "tier": modele.get("tier"),
        "budget_nominal_etage": harness.TIER_MAX_COMPLETION.get(modele.get("tier", "")),
        "n_seeds": len(deltas),
        "pre_mean": sum(pre_valeurs) / len(pre_valeurs),
        "post_mean": sum(post_valeurs) / len(post_valeurs),
        "delta_mean": moyenne,
        "delta_std": ecart,
        "deltas": deltas,
        "delta_par_graine": {
            str(donnees["seed"]): delta
            for (_n, _c, donnees), delta in zip(triees, deltas)
        },
        "graines": [donnees["seed"] for (_n, _c, donnees) in triees],
    }


def courbes_saines(items: list[tuple[str, Path, dict[str, Any]]]) -> bool:
    """Meme regle que `curves_healthy` du harnais (l. 2344-2358).

    Une courbe est saine si la reward d'evaluation progresse sur CHAQUE graine
    et si la longueur moyenne des completions ne s'effondre pas de plus de
    20 % entre le premier et le dernier quart des steps.
    """
    ameliorees = all(post > pre for (_n, _c, donnees) in items
                     for pre, post in [_recompenses(donnees)])
    sans_efondrement = True
    for _nom, _chemin, donnees in items:
        longueurs = [entree["completions/mean_length"]
                     for entree in donnees.get("log_history", [])
                     if "completions/mean_length" in entree]
        if longueurs:
            n = len(longueurs)
            quart = max(1, n // 4)
            debut = sum(longueurs[:quart]) / quart
            fin = sum(longueurs[-quart:]) / quart
            if fin < 0.8 * debut:
                sans_efondrement = False
    return ameliorees and sans_efondrement


def construire_table(items: list[tuple[str, Path, dict[str, Any]]]) -> dict[str, Any]:
    """Table de comparaison (statistiques, etage, verdict) pour un ensemble de graines."""
    per_model: dict[str, dict[str, Any]] = {}
    saines: dict[str, bool] = {}
    for model_key in sorted({item[2]["model_key"] for item in items}):
        du_modele = [item for item in items if item[2]["model_key"] == model_key]
        per_model[model_key] = stats_modele(model_key, du_modele)
        saines[model_key] = courbes_saines(du_modele)
    table = harness.build_tier_table(per_model, saines)
    return {
        "n_seeds": len(items),
        "per_model": per_model,
        "courbes_saines": saines,
        "tiers": table["tiers"],
        "inter_etage": table["cross_tier"],
    }


def table_par_jambe(
    scores: list[tuple[str, Path, dict[str, Any]]],
) -> dict[int | None, dict[str, Any]]:
    """Une table par jambe de budget (le `max_completion_length` de l'artefact)."""
    groupes: dict[int | None, list[tuple[str, Path, dict[str, Any]]]] = {}
    for item in scores:
        groupes.setdefault(jambe(item[2]), []).append(item)
    return {
        budget: construire_table(items)
        for budget, items in sorted(groupes.items(), key=lambda kv: (kv[0] is None, kv[0]))
    }


def aggregate_par_modele(
    scores: list[tuple[str, Path, dict[str, Any]]],
) -> dict[str, Any]:
    """L'agregat du harnais : un seul seau par `model_key`, jambe ignoree."""
    return construire_table(scores)


def ecart_agregats(
    par_jambe: dict[int | None, dict[str, Any]],
    par_modele: dict[str, Any],
) -> list[dict[str, Any]]:
    """Compare, modele par modele, l'agregat par modele a l'agregat par jambe."""
    ecarts: list[dict[str, Any]] = []
    for model_key, stats in par_modele["per_model"].items():
        jambes = {budget: table for budget, table in par_jambe.items()
                   if model_key in table["per_model"]}
        if len(jambes) <= 1:
            continue
        valeurs = {budget: table["per_model"][model_key]["delta_mean"]
                   for budget, table in jambes.items()}
        ecarts.append({
            "model_key": model_key,
            "delta_par_jambe": valeurs,
            "delta_agregat_par_modele": stats["delta_mean"],
            "ecart_max": max(abs(v - stats["delta_mean"]) for v in valeurs.values()),
        })
    return ecarts


def graine_mediane(items: list[tuple[str, Path, dict[str, Any]]]) -> tuple[int, float]:
    """La graine de delta median, avec son delta.

    Choix neutre pour une sonde : ni la meilleure ni la pire graine du bras.
    """
    couples = []
    for _nom, _chemin, donnees in items:
        pre, post = _recompenses(donnees)
        couples.append((donnees["seed"], post - pre))
    couples.sort(key=lambda couple: couple[1])
    return couples[len(couples) // 2]


def sonde(
    results_dir: Path,
    model_key: str,
    budget_cible: int,
) -> dict[str, Any]:
    """Mesure, sur une COPIE TEMPORAIRE, l'effet de l'arrivee d'une graine.

    Le repertoire temporaire est supprime a la sortie ; les artefacts de la
    campagne ne sont jamais modifies. La valeur de la graine copiee est
    declaree : elle n'est pas une mesure.
    """
    with tempfile.TemporaryDirectory(prefix="leg_split_sonde_") as temporaire:
        copie = Path(temporaire) / "resultats"
        shutil.copytree(results_dir, copie)
        runs = lire_runs(copie)
        scores, _autres = classer(runs)
        du_modele = [item for item in scores if item[2]["model_key"] == model_key]
        if not du_modele:
            raise SystemExit(f"sonde impossible : aucune graine scoree pour {model_key}")
        seed_source, delta_source = graine_mediane(du_modele)
        source = next(item[1] for item in du_modele if item[2]["seed"] == seed_source)
        donnees = json.loads(source.read_text(encoding="utf-8"))
        donnees["max_completion_length"] = budget_cible
        donnees["seed"] = GRAINES_SONDE
        donnees["sonde_agregation"] = (
            f"copie de {source.name} (graine {seed_source}), champ "
            f"max_completion_length porte a {budget_cible} ; aucun run"
        )
        nom_sonde = f"{model_key}_seed{GRAINES_SONDE}_sonde_leg{budget_cible}.json"
        (copie / nom_sonde).write_text(json.dumps(donnees, ensure_ascii=False), encoding="utf-8")
        scores_sonde, _ = classer(lire_runs(copie))
        return {
            "model_key": model_key,
            "budget_cible": budget_cible,
            "graine_source": seed_source,
            "delta_copie": delta_source,
            "fichier_sonde": nom_sonde,
            "par_jambe": table_par_jambe(scores_sonde),
            "par_modele": aggregate_par_modele(scores_sonde),
        }


def verifier_contre_summary(
    results_dir: Path,
    par_modele: dict[str, Any],
) -> list[dict[str, Any]]:
    """Compare l'agregat par modele a l'agregat PUBLIE (`summary.json`).

    Le controle est la preuve que la lecture par jambe ne contredit pas les
    chiffres deja publies : l'agregat par modele doit reproduire `summary.json`
    au chiffre pres. Un desaccord signale que le harnais a change (ou que les
    artefacts ont ete reecrits) et que la lecture par jambe doit etre revue.
    """
    chemin = results_dir / "summary.json"
    if not chemin.is_file():
        return []
    publie = json.loads(chemin.read_text(encoding="utf-8"))
    publie_par_modele: dict[str, Any] = publie.get("per_model") or {}
    lignes: list[dict[str, Any]] = []
    for model_key, stats in par_modele["per_model"].items():
        publie_model = publie_par_modele.get(model_key)
        if not isinstance(publie_model, dict):
            # Un modele scoree mais absent du resume publie est un ECART, pas
            # un cas a sauter : le resume ne rend pas compte d'une graine
            # commitee. Sauter la ligne laissait le controle vert.
            lignes.append({
                "model_key": model_key,
                "concordant": False,
                "ecart": "scoree ici, absente du resume publie",
                "controles": {},
                "publie": {"n_seeds": None, "delta_mean": None, "delta_std": None},
            })
            continue
        controles = {
            "n_seeds": publie_model.get("n_seeds") == stats["n_seeds"],
            "delta_mean": abs(float(publie_model.get("delta_mean", 0.0))
                               - stats["delta_mean"]) < 1e-12,
            "delta_std": abs(float(publie_model.get("delta_std", 0.0))
                             - stats["delta_std"]) < 1e-12,
        }
        lignes.append({
            "model_key": model_key,
            "concordant": all(controles.values()),
            "ecart": None if all(controles.values()) else "chiffres differents",
            "controles": controles,
            "publie": {
                "n_seeds": publie_model.get("n_seeds"),
                "delta_mean": publie_model.get("delta_mean"),
                "delta_std": publie_model.get("delta_std"),
            },
        })
    for model_key in sorted(publie_par_modele):
        # Reciproque : un modele du resume publie qui n'a plus de graine
        # scoree ici (artefact retire, run reclasse) dit que les chiffres
        # publies ne decrivent plus les artefacts commites.
        if model_key in par_modele["per_model"]:
            continue
        publie_model = publie_par_modele[model_key]
        lignes.append({
            "model_key": model_key,
            "concordant": False,
            "ecart": "publiee, absente des artefacts scores ici",
            "controles": {},
            "publie": {
                "n_seeds": publie_model.get("n_seeds"),
                "delta_mean": publie_model.get("delta_mean"),
                "delta_std": publie_model.get("delta_std"),
            },
        })
    return lignes


def _fmt(nombre: float | None, decimales: int = 4) -> str:
    if nombre is None:
        return "n.d."
    return f"{nombre:.{decimales}f}".replace(".", ",")


def rendre_markdown(
    par_jambe: dict[int | None, dict[str, Any]],
    par_modele: dict[str, Any],
) -> str:
    """Deux tableaux markdown (destines a la documentation), annonces separement.

    Le premier est PAR JAMBE : chaque ligne y porte le budget de sa jambe,
    les moyennes d'etage comprises -- le seau `tiers` existe deja par jambe
    (construire_table), il est lu la. La moyenne tous budgets confondus,
    celle que produit `summarize`, n'y entre pas : avec deux jambes elle
    n'appartient a aucune d'elles, et la placer dans le tableau « par jambe »
    y reintroduisait le melange que ce script mesure. Elle a son propre
    tableau, annonce comme tel.
    """
    par_jambe_md = [
        "| Jambe de budget | Modele | Etage | Graines | eval pre | eval post | delta | +- 1 std | courbes saines |",
        "|---|---|---|---:|---:|---:|---:|---:|---|",
    ]
    for budget, table in par_jambe.items():
        etiquette = str(budget) if budget is not None else "n.d."
        for model_key, stats in table["per_model"].items():
            par_jambe_md.append(
                f"| {etiquette} "
                f"| {stats['label']} | {stats['tier']} | {stats['n_seeds']} "
                f"| {_fmt(stats['pre_mean'])} | {_fmt(stats['post_mean'])} "
                f"| {_fmt(stats['delta_mean'])} | {_fmt(stats['delta_std'])} "
                f"| {'oui' if table['courbes_saines'][model_key] else 'non'} |"
            )
        for tier, valeurs in table["tiers"].items():
            par_jambe_md.append(
                f"| {etiquette} : **moyenne etage {tier}** | | {tier} "
                f"| {valeurs['n_seeds']} | | "
                f"| {_fmt(valeurs['delta_mean'])} | {_fmt(valeurs['delta_std'])} "
                f"| {'oui' if valeurs['toutes_courbes_saines'] else 'non'} |"
            )
    tous_budgets_md = [
        "",
        "Agregat par modele, tous budgets confondus (ce que produit `summarize`) :",
        "",
        "| Etage | Graines | delta | +- 1 std | courbes saines |",
        "|---|---:|---:|---:|---|",
    ]
    for tier, valeurs in par_modele["tiers"].items():
        tous_budgets_md.append(
            f"| {tier} | {valeurs['n_seeds']} "
            f"| {_fmt(valeurs['delta_mean'])} | {_fmt(valeurs['delta_std'])} "
            f"| {'oui' if valeurs['toutes_courbes_saines'] else 'non'} |"
        )
    return "\n".join(par_jambe_md + tous_budgets_md)


def rendre_texte(
    par_jambe: dict[int | None, dict[str, Any]],
    par_modele: dict[str, Any],
    autres: list[dict[str, Any]],
    resultat_sonde: dict[str, Any] | None,
    concordance: list[dict[str, Any]],
) -> str:
    sortie: list[str] = []
    sortie.append("Jambes de budget mesurees (artefacts commites)")
    for budget, table in par_jambe.items():
        legende = str(budget) if budget is not None else "budget inconnu"
        sortie.append(f"  jambe {legende} : {table['n_seeds']} graines scorees")
        for model_key, stats in table["per_model"].items():
            saine = "oui" if table["courbes_saines"][model_key] else "non"
            sortie.append(
                f"    {stats['label']} ({stats['tier']}) : n={stats['n_seeds']} "
                f"delta={_fmt(stats['delta_mean'])} +- {_fmt(stats['delta_std'])} "
                f"courbes saines={saine} "
                f"budget nominal de l'etage={stats['budget_nominal_etage']}"
            )
        inter = table["inter_etage"]
        sortie.append(
            f"    comparatif inter-etage : comparable={inter.get('comparable')} "
            f"intervalles disjoints={inter.get('delta_intervals_disjoint')} "
            f"BEATS={inter.get('beats')}"
        )
    if autres:
        sortie.append("Runs non retenus comme graines (classification du harnais) :")
        for autre in autres:
            sortie.append(f"  {autre['nom']} : {autre['classe']}")
    sortie.append("")
    sortie.append("Agregat par modele (ce que fait `summarize` : modele seul)")
    for model_key, stats in par_modele["per_model"].items():
        sortie.append(
            f"  {stats['label']} : n={stats['n_seeds']} "
            f"delta={_fmt(stats['delta_mean'])} +- {_fmt(stats['delta_std'])}"
        )
    inter = par_modele["inter_etage"]
    sortie.append(
        f"  comparatif inter-etage : comparable={inter.get('comparable')} "
        f"intervalles disjoints={inter.get('delta_intervals_disjoint')} "
        f"BEATS={inter.get('beats')}"
    )
    if concordance:
        sortie.append("")
        sortie.append("Controle de concordance avec l'agregat publie (summary.json) :")
        for ligne in concordance:
            sortie.append(
                f"  {ligne['model_key']} : concordant={ligne['concordant']}"
                + (f" -- {ligne['ecart']}" if ligne["ecart"] else "")
                + f" (n={ligne['publie']['n_seeds']}, "
                f"delta={_fmt(ligne['publie']['delta_mean'])}, "
                f"+- {_fmt(ligne['publie']['delta_std'])})"
            )
    if resultat_sonde is not None:
        sortie.append("")
        sortie.append(
            f"SONDE (copie temporaire, aucun run) : ajout d'une graine "
            f"{resultat_sonde['model_key']} au budget "
            f"{resultat_sonde['budget_cible']} (delta copie "
            f"{_fmt(resultat_sonde['delta_copie'])}, graine source "
            f"{resultat_sonde['graine_source']})"
        )
        for budget, table in resultat_sonde["par_jambe"].items():
            legende = str(budget) if budget is not None else "budget inconnu"
            sortie.append(f"  jambe {legende} : {table['n_seeds']} graines scorees")
            for model_key, stats in table["per_model"].items():
                sortie.append(
                    f"    {stats['label']} : n={stats['n_seeds']} "
                    f"delta={_fmt(stats['delta_mean'])} +- {_fmt(stats['delta_std'])}"
                )
            inter_sonde = table["inter_etage"]
            sortie.append(
                f"    comparatif inter-etage : comparable={inter_sonde.get('comparable')} "
                f"intervalles disjoints={inter_sonde.get('delta_intervals_disjoint')} "
                f"BEATS={inter_sonde.get('beats')}"
            )
        sortie.append("  agregat par modele apres la sonde :")
        for model_key, stats in resultat_sonde["par_modele"]["per_model"].items():
            sortie.append(
                f"    {stats['label']} : n={stats['n_seeds']} "
                f"delta={_fmt(stats['delta_mean'])} +- {_fmt(stats['delta_std'])}"
            )
        inter_sonde = resultat_sonde["par_modele"]["inter_etage"]
        sortie.append(
            f"    comparatif inter-etage : comparable={inter_sonde.get('comparable')} "
            f"intervalles disjoints={inter_sonde.get('delta_intervals_disjoint')} "
            f"BEATS={inter_sonde.get('beats')}"
        )
    return "\n".join(sortie)


def main() -> int:
    parseur = argparse.ArgumentParser(
        description="Separe les jambes de budget d'une campagne GRPO/DAPO.")
    parseur.add_argument("--results-dir", default=str(RESULTATS_PAR_DEFAUT),
                         help="repertoire des artefacts (defaut : celui du harnais)")
    parseur.add_argument("--json", action="store_true",
                         help="sortie JSON au lieu du rapport texte")
    parseur.add_argument("--markdown", action="store_true",
                         help="sortie des deux tableaux markdown seuls "
                              "(par jambe, puis tous budgets confondus)")
    parseur.add_argument("--sans-sonde", action="store_true",
                         help="ne pas lancer la sonde d'agregation")
    parseur.add_argument("--sonde-modele", default="qwen3_8b",
                         help="modele sur lequel porte la sonde")
    parseur.add_argument("--sonde-budget", type=int,
                         default=harness.TIER_MAX_COMPLETION["8-14B"],
                         help="budget de la jambe simulee par la sonde")
    args = parseur.parse_args()

    results_dir = Path(args.results_dir)
    if not results_dir.is_dir():
        raise SystemExit(f"repertoire de resultats introuvable : {results_dir}")
    runs = lire_runs(results_dir)
    if not runs:
        raise SystemExit(f"aucun artefact de graine sous {results_dir}")
    scores, autres = classer(runs)
    par_jambe = table_par_jambe(scores)
    par_modele = aggregate_par_modele(scores)
    ecarts = ecart_agregats(par_jambe, par_modele)
    concordance = verifier_contre_summary(results_dir, par_modele)
    discordance = [ligne["model_key"] for ligne in concordance
                    if not ligne["concordant"]]

    resultat_sonde = None
    if not args.sans_sonde:
        try:
            resultat_sonde = sonde(results_dir, args.sonde_modele, args.sonde_budget)
        except SystemExit as exc:
            print(f"sonde non lancee : {exc}")

    if args.json:
        charge = {
            "results_dir": str(results_dir),
            "n_artefacts": len(runs),
            "par_jambe": {str(k): v for k, v in par_jambe.items()},
            "par_modele": par_modele,
            "runs_non_retenus": autres,
            "ecarts_agregats": ecarts,
            "concordance_avec_summary": concordance,
            "sonde": resultat_sonde,
        }
        print(json.dumps(charge, ensure_ascii=False, indent=2))
    elif args.markdown:
        print(rendre_markdown(par_jambe, par_modele))
    else:
        print(rendre_texte(par_jambe, par_modele, autres, resultat_sonde, concordance))
        if ecarts:
            print("")
            print("ECART : l'agregat par modele et l'agregat par jambe DIFFERENT.")
            for ecart in ecarts:
                print(f"  {ecart['model_key']} : {ecart['delta_par_jambe']} "
                      f"contre {ecart['delta_agregat_par_modele']}")
        if discordance:
            print("")
            print("DISCORDANCE : l'agregat par modele ne reproduit pas "
                  "`summary.json` pour : " + ", ".join(discordance))
    return 1 if (ecarts or discordance) else 0


if __name__ == "__main__":
    raise SystemExit(main())
