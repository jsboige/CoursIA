#!/usr/bin/env python3
"""Gate bloquant PR-scopé pour `--verify-recorded-sha` (#32027, F3 de #9399).

Pourquoi ce script existe : la vérification fleet-wide des SHA enregistrés
(`check_twin_parity.py --verify-recorded-sha`) parcourt l'historique entier
(`git rev-list --objects` par côté déclaré) : 585 à 969 s sur 12 runs, pour un
avis qui ne dépend presque pas de la PR. Elle tourne donc une fois par jour,
sur `main`, dans `twin-parity-drift-audit.yml`, en advisory -- le stock
d'écarts anciens y descend sans jamais bloquer une PR qui n'y a rien à voir.

Ce qui manque, c'est le pendant bloquant borné à ce que la PR touche : une
PR qui déplace un carnet du registre, ou réécrit une entrée d'audit, doit
livrer des SHA enregistrés conformes à HEAD. Les paires qu'elle n'a pas
touchées ne sont pas relues : leurs écarts pré-existants relèvent du
rebaseline quotidien, pas de la PR.

Mécanique : `git diff --name-only <base> HEAD` -> correspondance chemin
décaré -> nom de paire, lue dans le registre `twin_pairs.d/` (fichier par
paire, clés `python`/`csharp`/`rust`) -> pour chaque paire touchée, un appel
à l'organe canonique `--verify-recorded-sha --pair <nom> --check --json`.
Aucune logique de verdict n'est réimplémentée ici : le statut OK /
MISMATCH / NO_AUDIT vient de `check_twin_parity.py`, et seul l'agrégat est
rendu.

Sorties (contrat machine, stdout = JSON pur, diagnostics sur stderr) :

    total          nombre de paires touchées vérifiées
    ok / mismatch  comptes issus des rapports de l'organe
    tool_failure   comptes des appels sortis en code autre que 0/1
                   (y compris 2 = paire inconnue, panne d'outil ou JSON
                   illisible) : jamais confondu avec un constat de drift
    touched        noms des paires touchées (triés)
    pairs          rapports --json de l'organe, un par paire touchée
                   (null quand l'appel n'a pas produit de JSON)

Codes de sortie : 0 = aucune paire touchée ou toutes conformes ;
1 = au moins un MISMATCH (gate bloquant) ; 2 = panne d'outil
(diff git illisible, registre illisible, appel à l'organe en échec).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

try:
    import yaml
except ImportError:  # pragma: no cover - l'environnement CI installe PyYAML
    print("Erreur : PyYAML requis (pip install pyyaml).", file=sys.stderr)
    raise SystemExit(2)

from twin_pairs_layout import AUDIT_NAME_RE, discover_fiches  # noqa: E402


def _load_entry(path: Path) -> list[dict]:
    """Charge un fichier d'entrée du registre (liste de paires, ou paire seule)."""
    with open(path, encoding="utf-8") as handle:
        data = yaml.safe_load(handle)
    if isinstance(data, dict):
        return [data]
    if isinstance(data, list):
        return [item for item in data if isinstance(item, dict)]
    return []


def build_indexes(registry_dir: Path) -> tuple[dict[str, str], dict[str, list[str]]]:
    """Construit (chemin déclaré -> nom de paire, slug de fichier -> noms).

    Découverte récursive via `discover_fiches` : une fiche déplacée en
    sous-dossier miroir (#31742) reste lue ; les fichiers d'audit et la
    documentation `_`-préfixée sont écartés par la découverte elle-même.
    """
    path_to_name: dict[str, str] = {}
    slug_to_names: dict[str, list[str]] = {}
    for entry in discover_fiches(registry_dir):
        names: list[str] = []
        for pair in _load_entry(entry):
            name = pair.get("name")
            if not isinstance(name, str) or not name:
                continue
            names.append(name)
            for side in ("python", "csharp", "rust"):
                declared = pair.get(side)
                if isinstance(declared, str) and declared:
                    path_to_name[declared.replace("\\", "/")] = name
        if names:
            slug_to_names[entry.stem] = names
    return path_to_name, slug_to_names


def touched_pairs(
    changed: list[str],
    registry_dir: Path,
    repo_root: Path,
    path_to_name: dict[str, str],
    slug_to_names: dict[str, list[str]],
) -> set[str]:
    """Noms des paires touchées par la liste de chemins modifiés.

    Les chemins de `git diff` sont relatifs à la racine du dépôt : le
    préfixe du registre doit l'être aussi (un préfixe absolu ne matcherait
    jamais — bug corrigé au contrôle négatif de #32027).
    """
    touched: set[str] = set()
    try:
        registry_rel = registry_dir.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        return touched
    registry_prefix = registry_rel.rstrip("/") + "/"
    for path in changed:
        normalized = path.replace("\\", "/")
        if normalized in path_to_name:
            touched.add(path_to_name[normalized])
            continue
        if normalized.startswith(registry_prefix):
            # Disposition miroir (#31742) : le slug n'est pas le premier
            # segment (c'est le nom de la famille). Une attestation
            # `<NNNN>-<annee>-….yaml` vit dans le dossier de sa fiche : le
            # slug est le dossier parent ; une fiche `<slug>.yaml` porte le
            # slug dans son nom, à n'importe quelle profondeur.
            rest = normalized[len(registry_prefix) :].split("/")
            if AUDIT_NAME_RE.match(rest[-1]):
                slug = rest[-2] if len(rest) >= 2 else ""
            else:
                slug = Path(rest[-1]).stem
            touched.update(slug_to_names.get(slug, []))
    return touched


def _changed_files(repo_root: Path, base: str) -> list[str] | None:
    """Chemins modifiés entre `base` et HEAD, ou None si git ne répond pas."""
    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "diff", "--name-only", base, "HEAD"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if proc.returncode != 0:
        print(
            f"git diff --name-only {base} HEAD a échoué (exit {proc.returncode}) : "
            f"{proc.stderr.strip()}",
            file=sys.stderr,
        )
        return None
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def _verify_one(
    repo_root: Path, tool: Path, name: str
) -> tuple[int, dict | None]:
    """Vérifie une paire via l'organe canonique. Retourne (exit, rapport)."""
    proc = subprocess.run(
        [
            # Pas de -I : PyYAML est installé par pip (site-packages) et la
            # convention du workflow twin-parity.yml est `python scripts/...`.
            sys.executable,
            str(tool),
            "--json",
            "--check",
            "--verify-recorded-sha",
            "--pair",
            name,
        ],
        cwd=repo_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    report: dict | None = None
    try:
        parsed = json.loads(proc.stdout)
    except (json.JSONDecodeError, ValueError):
        parsed = None
    if isinstance(parsed, dict) and "pairs" in parsed:
        report = parsed
    if report is None:
        print(
            f"[{name}] rapport de l'organe illisible (exit {proc.returncode}) ; "
            f"stderr : {proc.stderr.strip()[:400]}",
            file=sys.stderr,
        )
    return proc.returncode, report


def main(argv: list[str] | None = None) -> int:
    default_root = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--base",
        required=True,
        help="Commit de base de la PR (premier parent du merge ref, "
        "cf twin-parity.yml) : seul le diff base..HEAD est examiné.",
    )
    parser.add_argument(
        "--repo-root",
        default=str(default_root),
        help="Racine du dépôt (défaut : déduite du chemin du script).",
    )
    parser.add_argument(
        "--registry",
        default=None,
        help="Répertoire twin_pairs.d/ (défaut : <repo>/scripts/notebook_tools/"
        "twin_pairs.d).",
    )
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    registry_dir = (
        Path(args.registry).resolve()
        if args.registry
        else repo_root / "scripts" / "notebook_tools" / "twin_pairs.d"
    )
    tool = repo_root / "scripts" / "notebook_tools" / "check_twin_parity.py"
    if not tool.is_file():
        print(f"Organe introuvable : {tool}", file=sys.stderr)
        return 2
    if not registry_dir.is_dir():
        print(f"Registre introuvable : {registry_dir}", file=sys.stderr)
        return 2
    try:
        path_to_name, slug_to_names = build_indexes(registry_dir)
    except Exception as exc:  # registre illisible = panne d'outil, pas un constat
        print(f"Lecture du registre impossible : {exc}", file=sys.stderr)
        return 2

    changed = _changed_files(repo_root, args.base)
    if changed is None:
        return 2

    names = sorted(
        touched_pairs(changed, registry_dir, repo_root, path_to_name, slug_to_names)
    )
    reports: list[dict | None] = []
    n_ok = n_mismatch = n_tool_failure = 0
    for name in names:
        exit_code, report = _verify_one(repo_root, tool, name)
        reports.append(report)
        if report is not None and exit_code in (0, 1):
            pair_reports = report.get("pairs") or []
            if pair_reports and pair_reports[0].get("status") == "MISMATCH":
                n_mismatch += 1
            else:
                n_ok += 1
        else:
            n_tool_failure += 1

    out = {
        "mode": "verify_touched_pairs",
        "base": args.base,
        "total": len(names),
        "ok": n_ok,
        "mismatch": n_mismatch,
        "tool_failure": n_tool_failure,
        "touched": names,
        "pairs": reports,
    }
    print(json.dumps(out, ensure_ascii=False, indent=2))
    if n_mismatch:
        print(
            f"{n_mismatch} paire(s) touchée(s) avec un SHA enregistré "
            "divergent de HEAD. Remédiation : audit firsthand, puis "
            "`python scripts/notebook_tools/check_twin_parity.py --update "
            "--pair \"<nom>\" --by \"<machine:workspace>\"` (sélecteur "
            "obligatoire, cf #8508).",
            file=sys.stderr,
        )
        return 1
    if n_tool_failure:
        print(
            f"{n_tool_failure} appel(s) à l'organe en échec : panne "
            "d'outil, distincte d'un constat de mismatch.",
            file=sys.stderr,
        )
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
