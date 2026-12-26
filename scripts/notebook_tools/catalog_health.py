"""Sante du catalogue : un verdict qui partitionne, et un ledger d'attestations (#29415).

Le catalogue publie trois statuts (BROKEN / DEMO / READY). Mesure de l'etape 2 de
#29415 sur `origin/main` : READY passe de 84,5 % a 88,4 % du total en onze semaines
et absorbe 93 % des arrivees (+907 READY pour +977 carnets), parce que la regle qui
le produit -- « toutes les cellules de code ont des sorties » -- est une propriete
que la CI **impose** a la creation (H.3 : un carnet se commet execute). READY ne
mesure donc pas le travail d'amelioration : il mesure l'arrivee.

Ce module separe les deux questions que le statut unique confondait :

``demonstrability`` -- le carnet est-il montrable ? Le verdict statique ci-dessous,
    qui resserre la regle historique sur trois points : une cellule effective (au
    sens de `_effective_code_cells`, donc hors `import`/affectation/stub C.1) sans
    sortie n'est plus « READY », une banniere de repli (`check_output_failure_text`)
    ni une fuite de chemin machine ne le sont non plus.

``attestations`` -- le carnet a-t-il progresse ? Compte des axes de qualite que les
    organes de CI renseignent deja (execution, forensic, revue editoriale, revue
    scientifique, signature de production). C'est le seul nombre qui ne bouge
    qu'avec du travail : au 30/11, 3 carnets sur 2114 portent une revue editoriale
    FINAL et 3 une appreciation scientifique non `UNASSESSED`.

Le cablage du rendu est fait : `generate_catalog.determine_status` consomme
`demonstrability` (import paresseux -- ce module importe le generateur) et lui
transmet les cellules et les exigences qu'il a deja mesurees. Le generateur
reste epingle a sa taille (`scripts/ci/script_size_ceilings.d/`).

Usage :

    python scripts/notebook_tools/catalog_health.py --survey
    python scripts/notebook_tools/catalog_health.py --survey --json
    python scripts/notebook_tools/catalog_health.py --notebook <chemin.ipynb>
    python scripts/notebook_tools/catalog_health.py --series <serie>
"""
from __future__ import annotations

import argparse
import collections
import json
import pathlib
import subprocess
import sys

TOOLS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = TOOLS_DIR.parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import check_output_failure_text as failure_text  # noqa: E402
import generate_catalog as catalog  # noqa: E402

#: Statuts montrables, dans l'ordre de gravite. Identiques au catalogue : on
#: resserre la regle, on n'invente pas un quatrieme nom (le md publie ce que la
#: taxonomie contient, un nom neuf changerait le contrat de la page).
DEMONSTRABILITY = ("BROKEN", "DEMO", "READY")

#: Axes de qualite releves dans une entree de catalogue, avec la valeur qui les
#: satisfait. Chacun correspond a un organe ou registre existant : le catalogue
#: les calcule deja, ce module les compte.
ATTESTATION_AXES = (
    ("execution", "reproducibility", "EXECUTED"),
    ("forensic", "forensic_category", "A_ALL_EXEC_OK"),
    ("editorial", "editorial", "FINAL"),
    ("scientifique", "scientific_review", "RESEARCH"),
    ("production", "production_signed", True),
)


def _needs_service(requirements: dict) -> bool:
    """Le carnet declare-t-il un service externe (api / gpu / cloud) ?"""
    return bool(requirements.get("requires_api")
                or requirements.get("requires_gpu")
                or requirements.get("requires_cloud"))


def demonstrability(
    notebook: dict,
    code_cells: list | None = None,
    requirements: dict | None = None,
) -> tuple[str, list[str]]:
    """Verdict statique d'un carnet, et les motifs qui l'ont produit.

    L'ordre est celui de la regle historique, resserre : un motif plus grave ne
    peut pas etre masque par un motif plus benin.

    ``code_cells`` et ``requirements`` valent ``None`` par defaut : le verdict
    les derive alors du carnet (usage ``--notebook``). Un appelant qui les a
    deja mesures les passe tels quels -- c'est le cablage de
    ``generate_catalog.determine_status`` (#29415, critere 2) : le verdict
    porte sur les cellules et les exigences du site d'appel, surcharges de
    repertoire comprises (QuantConnect -> cloud), jamais sur une seconde
    derivation qui les perdrait. Le scan des bannieres et des chemins machine,
    lui, lit toujours le carnet : il porte sur des sorties et des metadonnees
    que l'appelant n'a pas pre-calculees.
    """
    if code_cells is None:
        code_cells = [c for c in notebook.get("cells", [])
                      if c.get("cell_type") == "code"]
    if not code_cells:
        # Le vocabulaire du catalogue connait deja ce cas (`NO_CODE`) ; on ne le
        # range pas en BROKEN -- un carnet sans code n'est pas casse, il n'est
        # pas montrable.
        return "NO_CODE", ["aucune cellule de code"]

    if requirements is None:
        requirements = catalog.detect_requirements(notebook)

    errors = []
    for cell in code_cells:
        errors.extend(catalog.check_errors(cell.get("outputs", [])))
    if errors:
        return "BROKEN", [f"sortie en erreur ({', '.join(sorted(set(errors)))})"]

    if not any(cell.get("outputs") for cell in code_cells):
        if _needs_service(requirements):
            return "DEMO", ["aucune sortie, service externe declare"]
        return "BROKEN", ["aucune sortie, aucun service declare"]

    effective = catalog._effective_code_cells(code_cells)
    # Le scan passe AVANT le retour READY de la branche `not effective` : une
    # banniere de repli (TOOL_FAILURE), un repli DECLARE ou un chemin machine
    # dans les sorties restent un carnet qui n'a pas fait la chose reelle, meme
    # sans cellule effective -- et l'ancien ordre les masquait (reserve Hermes,
    # #31740). Le scan lit toujours le carnet, pas les cellules derivees.
    scan = failure_text.scan(notebook)
    if not effective:
        if scan["TOOL_FAILURE"]:
            cell, motif = scan["TOOL_FAILURE"][0]
            return "DEMO", [f"banniere de repli en cellule {cell} : {motif.strip()[:80]}"]
        if scan["DECLARED_FALLBACK"]:
            cell, motif = scan["DECLARED_FALLBACK"][0]
            return "DEMO", [f"repli declare en cellule {cell} : {motif.strip()[:80]}"]
        if scan["MACHINE_PATH"]:
            cell, motif = scan["MACHINE_PATH"][0]
            return "DEMO", [f"chemin machine en cellule {cell} : {motif.strip()[:80]}"]
        return "READY", ["aucune cellule a sortie requise (imports, affectations, stubs C.1)"]

    if scan["TOOL_FAILURE"]:
        cell, motif = scan["TOOL_FAILURE"][0]
        return "DEMO", [f"banniere de repli en cellule {cell} : {motif.strip()[:80]}"]
    if scan["DECLARED_FALLBACK"]:
        # L'organe exempte un repli DECLARE dans son cliquet, parce qu'il compare a
        # une base. Le catalogue n'a pas de base : c'est un etat absolu, et un repli
        # declare reste une cellule qui n'a pas fait la chose reelle.
        cell, motif = scan["DECLARED_FALLBACK"][0]
        return "DEMO", [f"repli declare en cellule {cell} : {motif.strip()[:80]}"]
    if scan["MACHINE_PATH"]:
        cell, motif = scan["MACHINE_PATH"][0]
        return "DEMO", [f"chemin machine en cellule {cell} : {motif.strip()[:80]}"]

    unexecuted = [i for i, cell in enumerate(effective) if cell.get("execution_count") is None]
    if unexecuted:
        return "DEMO", [f"cellule effective non executee : {len(unexecuted)} sur {len(effective)}"]

    silent = [i for i, cell in enumerate(effective) if not cell.get("outputs")]
    if silent:
        if _needs_service(requirements):
            return "DEMO", [f"sortie absente ({len(silent)} cellule(s)), service externe declare"]
        return "DEMO", [f"sortie absente ({len(silent)} cellule(s) effective(s)), aucun service declare"]

    return "READY", []


def attestations(entry: dict) -> tuple[int, list[str]]:
    """Nombre d'axes de qualite satisfaits par une entree de catalogue, et lesquels."""
    satisfied = []
    for name, field, required in ATTESTATION_AXES:
        if entry.get(field) == required:
            satisfied.append(name)
    return len(satisfied), satisfied


def ledger(entries: list[dict]) -> dict:
    """Repartition du ledger : combien de carnets portent N axes de qualite."""
    counts = collections.Counter(attestations(entry)[0] for entry in entries)
    per_axis = collections.Counter()
    for entry in entries:
        for name in attestations(entry)[1]:
            per_axis[name] += 1
    return {
        "total": len(entries),
        "by_count": {n: counts.get(n, 0) for n in range(len(ATTESTATION_AXES) + 1)},
        "by_axis": dict(per_axis),
    }


def survey(entries: list[dict]) -> dict:
    """Compare la repartition publiee a la repartition recalculee (sans le scan).

    Le scan des bannieres demande de lire chaque carnet ; il est expose a part
    (`--survey --scan <racine>`), mesure a 2 carnets sur 2305 au 30/11.
    """
    published = collections.Counter(entry.get("status", "?") for entry in entries)
    recalibrated = collections.Counter()
    motifs = collections.Counter()
    flips = []
    for entry in entries:
        status = entry.get("status", "?")
        # Seul READY est resserre : un BROKEN le reste (il porte une erreur), et
        # un DEMO n'a rien a perdre. La regle generale (erreur, absence totale de
        # sortie) est celle de `demonstrability`, desormais celle de
        # `determine_status`.
        if status == "READY" and not _needs_service(entry) and entry.get("cells_without_outputs"):
            recalibrated["DEMO"] += 1
            motifs["sortie absente sur cellule effective"] += 1
            flips.append((entry["path"], status, "DEMO", "sortie absente sur cellule effective"))
            continue
        recalibrated[status] += 1
    return {
        "published": dict(published),
        "recalibrated": dict(recalibrated),
        "flips": flips,
        "motifs": dict(motifs),
        "ledger": ledger(entries),
    }


def pilot_series(series_dir: pathlib.Path, entries: list[dict]) -> dict:
    """Statut publie contre verdict de l'organe, carnet par carnet, dans une serie.

    C'est le dispositif de la serie pilote (#29415, critere 3) : la serie est
    lue carnet par carnet, l'organe tranche, et l'ecart avec le statut publie
    est nomme -- carnet, avant, apres, motif. La bascule n'est donc pas un
    chiffre : elle se lit sur le carnet.

    Les exigences sont mesurees comme le generateur les mesure
    (`detect_requirements`), surcharges de repertoire comprises (QuantConnect
    -> cloud) : c'est le meme site d'appel qui produit le statut publie, donc
    l'ecart est bien celui du recalibrage, pas celui d'une autre derivation.
    """
    published = {entry["path"]: entry.get("status", "?") for entry in entries}
    rows = []
    for nb_path in sorted(series_dir.rglob("*.ipynb")):
        notebook = json.loads(nb_path.read_text(encoding="utf-8"))
        cells = notebook.get("cells", [])
        code_cells = [c for c in cells if c.get("cell_type") == "code"]
        parts = nb_path.relative_to(catalog.NOTEBOOKS_DIR).parts
        requirements = catalog._requirements_for(notebook, parts)
        status = catalog.determine_status(
            nb_path, notebook, code_cells, requirements, True,
        )
        key = nb_path.relative_to(catalog.NOTEBOOKS_DIR).as_posix()
        before = published.get(key, "?")
        motifs = []
        if status != before:
            _verdict, motifs = demonstrability(
                notebook, code_cells=code_cells, requirements=requirements,
            )
        rows.append({
            "path": key,
            "published": before,
            "verdict": status,
            "motifs": motifs,
        })
    flips = [r for r in rows if r["published"] != r["verdict"]]
    return {
        "series": series_dir.as_posix(),
        "notebooks": len(rows),
        "published": dict(collections.Counter(r["published"] for r in rows)),
        "verdict": dict(collections.Counter(r["verdict"] for r in rows)),
        "flips": flips,
        "descents": [r for r in flips if r["published"] == "READY" and r["verdict"] == "DEMO"],
    }


def _published_entries(repo_root: pathlib.Path = REPO_ROOT) -> list[dict]:
    """Les entrees du catalogue publie sur `origin/main` (lecture seule)."""
    for ref in ("origin/main", "HEAD"):
        result = subprocess.run(
            ["git", "-C", str(repo_root), "show", f"{ref}:COURSE_CATALOG.generated.json"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if result.returncode == 0 and result.stdout.strip():
            return json.loads(result.stdout)
    return []


def _print_survey(report: dict) -> None:
    print("Repartition publiee :")
    for status in sorted(report["published"]):
        print(f"  {status:9s} {report['published'][status]:5d}")
    print("Repartition recalculee (lecture des entrees, sans scan) :")
    for status in sorted(report["recalibrated"]):
        print(f"  {status:9s} {report['recalibrated'][status]:5d}")
    print(f"Bascules : {len(report['flips'])}")
    for path, before, after, motif in report["flips"][:20]:
        print(f"  {before} -> {after}  {path}  ({motif})")
    led = report["ledger"]
    print(f"\nLedger d'attestations ({led['total']} carnets) :")
    for count in sorted(led["by_count"], reverse=True):
        print(f"  {count} axe(s) : {led['by_count'][count]:5d}")
    for axis, value in sorted(led["by_axis"].items()):
        print(f"  axe {axis:13s} {value:5d}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--survey", action="store_true",
                        help="comparer la repartition publiee et la repartition recalculee")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    parser.add_argument("--notebook", help="verdict d'un carnet")
    parser.add_argument("--series", help="serie pilote : statut publie contre verdict de l'organe")
    args = parser.parse_args(argv)

    if args.series:
        series_dir = pathlib.Path(args.series)
        if not series_dir.is_absolute():
            series_dir = catalog.NOTEBOOKS_DIR / series_dir
        report = pilot_series(series_dir, _published_entries())
        if args.json:
            print(json.dumps(report, ensure_ascii=False, indent=2))
        else:
            print(f"Serie : {report['series']} ({report['notebooks']} carnets)")
            print("Statut publie :", report["published"])
            print("Verdict de l'organe :", report["verdict"])
            print(f"Bascules : {len(report['flips'])} "
                  f"(descentes READY -> DEMO : {len(report['descents'])})")
            for row in report["flips"]:
                motifs = " ; ".join(row["motifs"]) or "-"
                print(f"  {row['published']:6s} -> {row['verdict']:6s} {row['path']}  ({motifs})")
        return 0

    if args.notebook:
        notebook = json.loads(pathlib.Path(args.notebook).read_text(encoding="utf-8"))
        verdict, motifs = demonstrability(notebook)
        print(json.dumps({"verdict": verdict, "motifs": motifs}, ensure_ascii=False))
        return 0

    if not args.survey:
        parser.error("--survey ou --notebook est requis")

    report = survey(_published_entries())
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        _print_survey(report)
    return 0


if __name__ == "__main__":
    sys.exit(main())
