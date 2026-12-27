#!/usr/bin/env python3
"""La **couche de rendu** de l'organe de classification des rouges (#32169).

L'organe (`scripts/ci/classify_pr_gate_red.py`) lit GitHub et rend des
donnees ; ce module les rend en **texte**. Il est separe pour une raison
mesuree : l'organe etait a deux lignes du plafond des scripts neufs
(800 lignes, `scripts/tests/test_script_size_ratchet.py`), et la correction
de la lecture paginee et de la base incomplete y ajoutait encore des
lignes. Le repo a choisi la scission plutot que l'epinglage (cf. le
docstring de l'organe : « les trois moities restent sous le plafond, sans
epinglage ») -- ce module est la cinquieme moitie.

Il ne lit rien : il recoit le **resultat** (le dict que l'organe a rendu) et
l'imprime. Le vocabulaire des verdicts vient du module pur, jamais d'une
copie.

Deux choses sont rendues **explicites**, qu'un rapport muet laissait
cacher (revue du coordinateur sur #32409, 2026-12-17) :

* la **raison** d'une base, toujours -- la masquer quand la base avait
  rendu un verdict cachait la lecture perdue ;
* la **lecture incomplete** de la base et la **troncature** de l'inventaire
  des jambes : une base dont une lecture candidate a echoue ne couvre pas
  la lecture perdue, et un inventaire tronque ne se lit pas comme un
  inventaire complet ;
* la **population des check-runs tronquee** : des check-runs non lus
  peuvent porter le rouge, donc la population lue ne prouve rien.
"""
from __future__ import annotations

try:
    import pr_gate_red_classify as _pur
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import pr_gate_red_classify as _pur  # type: ignore[no-redef]

#: Le vocabulaire des verdicts vient du module pur, jamais d'une copie.
REMEDES = _pur.REMEDES


def print_report(result: dict) -> None:
    """Rend le resultat de l'organe en texte.

    ``result`` est le dict rendu par `analyse` (mode PR) ou `analyse_run`
    (mode run) : les deux modes partagent le meme rendu.
    """
    counts = result["counts"]
    if result.get("mode") == "run":
        print(
            f"run {result['run']} — workflow {result['workflow']} — "
            f"tete {result['head'][:12]}"
        )
        print(
            f"evenement {result['event']} — conclusion {result['conclusion']} "
            f"— cree le {result['created_at']}"
        )
    else:
        print(f"PR #{result['pr']} — tete {result['head'][:12]}")
    print(f"base : branche {result['base_branch']}")
    for source in result["base_sources"]:
        chrono = source.get("chrono")
        print(
            f"  workflow {source['workflow']} — run {source['run']} — "
            + ("verdict rendu" if source["verdict"] else "aucun verdict lisible")
            + (f" — base {chrono}" if chrono else "")
        )
        # La raison est rendue **toujours** : la masquer quand la base a
        # rendu un verdict cachait la lecture perdue (revue du coordinateur
        # sur #32409, 2026-12-17 : « la raison du rouge illisible reste
        # cachee par le vert plus ancien dans la sortie texte »).
        raison = source.get("raison")
        if raison:
            marqueur = "ATTENTION" if source.get("read_errors") else "raison"
            print(f"      {marqueur} : {raison}")
    print(
        "verdict de la base : "
        + ("rendu" if result["base_verdict"] else "ABSENT (aucune base exploitable)")
    )
    if result.get("base_read_errors"):
        print(
            "ATTENTION : lecture de la base INCOMPLETE — l'imputation "
            "« candidat » est suspendue : "
            + " ; ".join(result["base_read_errors"])
        )
    population = result.get("population_check_runs") or {}
    if population.get("tronquee"):
        # La population tronquee ne se lit pas comme une population entiere :
        # des check-runs non lus peuvent porter le rouge.
        print(
            "ATTENTION : population des check-runs INCOMPLETE — des "
            "check-runs non lus peuvent porter le rouge : "
            + str(population.get("raison") or "")
        )
    if result.get("troncature"):
        print(f"ATTENTION : {result['troncature']}")
    if result.get("mode") == "run":
        print(
            "en mode run, le verdict `candidat_introduit_par_la_pr` se lit "
            "« candidat introduit par ce run »"
        )
    if not result["classification"]:
        # La formulation ne double pas le mot « de » : « ... jambes rouges du
        # run » et « ... jambes rouges de la PR » se lisent, la concatenation
        # brute « de » + « du run » ne se lisait pas.
        print(
            "aucun test ni check en echec releve sur les jambes rouges "
            + ("du run" if result.get("mode") == "run" else "de la PR")
        )
        return
    for row in result["classification"]:
        print(f"  [{row['verdict']}] {row['test']}")
        print(f"      {row['raison']}")
        print(f"      {row.get('remede') or REMEDES.get(row['verdict'], '')}")
    print(
        "compte : "
        + ", ".join(f"{key} = {value}" for key, value in counts.items())
    )
