"""Agregat falsifiable de la mesure du checkout (#22469).

Usage :
    python scripts/ci/build_checkout_aggregate.py \
        --instrument .tmp/checkout.json \
        --artifact checkout_22469_routing_2026-12-01 \
        --issue "#22469" --lane myia-ai-01:CoursIA-2 \
        --commande "scripts/ci/measure_checkout_p90.py --hours 24 --sample 80 --seed 20261201" \
        --out scripts/results/checkout_22469_routing_2026-12-01.json

Ce que ca fait :
- lit le rapport JSON de `scripts/ci/measure_checkout_p90.py` ;
- en fait l'agregat de reference : enveloppe (fenetre, population, echantillon,
  declencheur), blocs de mesure, et les tableaux `par_workflow` et
  `par_workflow_pool` ;
- n'appelle JAMAIS l'API. L'agregat se joue a partir d'une sortie deja
  collectee : la ventilation `workflow x pool` ne coute donc aucun appel
  supplementaire, et l'agregat reste reproductible a partir du rapport.

Ce que ca ne fait pas : interpreter. L'agregat rend des compteurs et des
verdicts ; il ne conclut pas a la place du lecteur. La seule mise en forme
qu'il fait est le classement des tableaux par cout de checkout cumule, qui
est le classement par lequel on les lit.

Ce qui a remplace une construction a la main : l'agregat de reference du
2026-11-30 avait ete ecrit a la main a partir de la sortie de l'instrument.
Une enveloppe ecrite a la main n'est pas rejouable -- et c'est ce qui rendait
la relecture de l'artefact une inference plutot qu'une lecture.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

#: Les colonnes du tableau par workflow, dans l'ordre de lecture.
COLONNES_WORKFLOW = (
    "workflow",
    "jobs",
    "checkout_med_min",
    "checkout_p90_min",
    "checkout_max_min",
    "checkout_min_somme",
    "job_min_somme",
    "checkout_share_du_temps",
)

#: Les colonnes de la ventilation workflow x pool : les memes compteurs que
#: le tableau par workflow et que le bloc par pool, plus le pool lui-meme.
COLONNES_WORKFLOW_POOL = (
    "workflow",
    "pool",
    "jobs_vus",
    "jobs",
    "mediane",
    "p90",
    "checkout_min_somme",
    "job_min_somme",
    "part_du_temps_total",
    "ic95_mediane",
)

#: Ce que l'instrument doit avoir rendu pour que l'agregat soit complet.
CLES_REQUISES = ("part_du_checkout", "rows", "selection")


def _cout_desc(cells: list[dict]) -> list[dict]:
    """Classe les cellules par cout de checkout cumule, decroissant.

    Le tri est stable : a cout egal, l'ordre de l'instrument (qui classe par
    p90 de checkout decroissant) est conserve.
    """
    return sorted(cells, key=lambda cell: -(cell.get("checkout_min_somme") or 0.0))


def table_par_workflow(rows: list[dict], note: str) -> dict:
    """Le tableau par workflow : une ligne par workflow, memes compteurs."""
    return {
        "colonnes": list(COLONNES_WORKFLOW),
        "note": note,
        "lignes": [[row.get(colonne) for colonne in COLONNES_WORKFLOW] for row in rows],
    }


def table_par_workflow_pool(ventilation: dict | None, note: str) -> dict:
    """Le tableau de ventilation workflow x pool.

    C'est la table qui rend decidable l'association entre un workflow et le
    pool qui le sert : sans elle, les deux marges (par workflow, par pool)
    ne disent rien de leur articulation.
    """
    bloc = ventilation or {}
    cellules = _cout_desc(list(bloc.get("lignes") or []))
    return {
        "definition": bloc.get("definition"),
        "colonnes": list(COLONNES_WORKFLOW_POOL),
        "note": note,
        "lignes": [
            [cell.get(colonne) for colonne in COLONNES_WORKFLOW_POOL] for cell in cellules
        ],
    }


def agregat(
    instrument: dict, artifact: str, issue: str, lane: str, commande: str
) -> dict:
    """L'agregat de reference, a partir du rapport de l'instrument."""
    selection = instrument.get("selection") or {}
    part_du_checkout = instrument.get("part_du_checkout") or {}
    note = selection.get("note") or ""
    return {
        "artifact": artifact,
        "produit_par": commande,
        "issue": issue,
        "lane": lane,
        "fenetre": {
            "heures": instrument.get("window_requested_hours"),
            "depuis": instrument.get("window_created_since"),
            "jusqu_a": instrument.get("window_created_until"),
            "couverte": {
                "from": (instrument.get("window_covered") or {}).get("from"),
                "to": (instrument.get("window_covered") or {}).get("to"),
            },
            "complete": instrument.get("window_complete"),
            "note": instrument.get("window_complete_note"),
            "runs_dans_la_fenetre": selection.get("runs_dans_la_fenetre"),
            "runs_inspectes": selection.get("runs_inspectes"),
            "selection": selection,
            # Le declencheur Actions filtre la population : une mesure sur
            # les seuls runs `pull_request` n'est pas celle de toute l'activite.
            "evenement": instrument.get("event_filter"),
        },
        "seuil_checkout_lent_min": instrument.get("seuil_checkout_lent_min"),
        "checkouts_lents_total": instrument.get("checkouts_lents"),
        "checkouts_lents": instrument.get("checkouts_lents_detail") or [],
        "part_du_checkout": part_du_checkout,
        "par_workflow": table_par_workflow(list(instrument.get("rows") or []), note),
        "par_workflow_pool": table_par_workflow_pool(
            part_du_checkout.get("par_workflow_pool"), note
        ),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fabrique l'agregat de reference de la mesure du checkout."
    )
    parser.add_argument("--instrument", required=True, help="rapport JSON de l'instrument")
    parser.add_argument("--artifact", required=True, help="nom de l'agregat")
    parser.add_argument("--issue", default="#22469", help="issue porteuse du critere")
    parser.add_argument("--lane", required=True, help="lane productrice")
    parser.add_argument(
        "--commande",
        required=True,
        help="commande exacte qui a produit le rapport de l'instrument",
    )
    parser.add_argument("--out", default="", help="fichier de sortie (defaut: stdout)")
    args = parser.parse_args(argv)

    source = Path(args.instrument)
    try:
        instrument = json.loads(source.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"rapport de l'instrument illisible : {source} : {exc}", file=sys.stderr)
        return 2
    manquantes = [cle for cle in CLES_REQUISES if cle not in instrument]
    if manquantes:
        print(
            f"rapport de l'instrument incomplet, cles manquantes : {', '.join(manquantes)}",
            file=sys.stderr,
        )
        return 2
    if "par_workflow_pool" not in (instrument.get("part_du_checkout") or {}):
        print(
            "le rapport ne porte pas de ventilation workflow x pool :"
            " l'instrument doit etre relu a jour",
            file=sys.stderr,
        )
        return 2

    texte = json.dumps(
        agregat(instrument, args.artifact, args.issue, args.lane, args.commande),
        indent=2,
        ensure_ascii=False,
    )
    if args.out:
        destination = Path(args.out)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(texte + "\n", encoding="utf-8")
        print(f"ecrit : {destination}")
    else:
        print(texte)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
