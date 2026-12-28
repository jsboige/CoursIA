"""Ligne de garde : verifie la signature d'execution des carnets qui en portent une.

Usage :

    python scripts/notebook_tools/check_execution_signature.py --all
    python scripts/notebook_tools/check_execution_signature.py --notebook <chemin> [--notebook <chemin>]
    python scripts/notebook_tools/check_execution_signature.py --stamp <chemin> --reason "raison de l'attestation"
    python scripts/notebook_tools/check_execution_signature.py --self-test

`--all` parcourt le depot et verifie **les seuls carnets qui portent une signature**
(`metadata.execution_signature`) : l'organe est opt-in, il ne rend donc rouge aucun
carnet existant. `--notebook` verifie un carnet donne ; sans `--require-signature`,
un carnet sans signature ne produit **aucun constat** (rc=0) -- l'organe reste
opt-in meme sur un carnet nomme explicitement ; c'est `--require-signature` qui
porte l'exigence : l'absence devient alors un constat `SIGNATURE_ABSENTE`, et la
commande echoue. (Docstring alignee sur le comportement mesure, review #23391
point 1 : le defaut de `main()` est conserve, c'est le texte qui etait faux.)

Codes de retour : 0 = rien a signaler ; 1 = constats mesures ; 2 = NON-MESURE
(la fenetre de verification n'a pas pu etre etablie -- jamais un acquittement,
cf :func:`changed_notebooks` et la lecon #8819).

`--stamp` ecrit la signature dans le carnet (apres une execution) : c'est le geste
d'outillage qui remplace, cote .NET Interactive, le tampon `metadata.papermill`.
Le tampon exige une raison explicite et reprend `metadata.custom_metadata.papermill.end_time`
(ou `metadata.papermill.end_time`) quand elle existe ; sinon, `--executed-at` doit
nommer l'instant de l'execution. L'horodatage est normalise en UTC
`YYYY-MM-DDTHH:MM:SSZ` (fractions de seconde et decalages acceptes) ; un
horodatage illisible ou **sans fuseau** est rejete plutot que devine.

Les versions d'outillage consignees sont celles de l'outillage **.NET** de la
machine de tamponnage (`dotnet_tool_versions`). Elles ne sont mesurees que pour
un carnet a noyau .NET : un carnet Python porte `dotnet_tool_versions: {}`, car
cet outillage n'a pas produit ses sorties.

`--self-test` prouve le temoin negatif de l'organe : une source editee apres
l'execution doit etre detectee.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from execution_signature import (  # noqa: E402
    SIGNATURE_KEY,
    compute_signature,
    load_notebook,
    measure_dotnet_tool_versions,
    save_notebook,
    stamp,
    verify,
)

REPO_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOK_GLOBS = ("MyIA.AI.Notebooks", "dotnet/GradeBookApp")


def iter_repo_notebooks(root: Path) -> list[Path]:
    """Parcourt les carnets du depot."""
    found: list[Path] = []
    for folder in NOTEBOOK_GLOBS:
        base = root / folder
        if base.is_dir():
            found.extend(sorted(base.rglob("*.ipynb")))
    return found


def check_notebook(path: Path, require_signature: bool = False) -> list[dict]:
    """Verifie un carnet et renvoie ses constats.

    `require_signature=False` (defaut) : un carnet **sans** signature est ignore
    -- la garde ne porte que sur les carnets qui en portent une. Avec
    `require_signature=True`, l'absence de signature est elle-meme un constat.
    """
    try:
        notebook = load_notebook(path)
    except (OSError, ValueError) as exc:
        return [{"code": "CARNET_ILLISIBLE", "detail": str(exc)}]
    findings = verify(notebook, require_signature=require_signature)
    for finding in findings:
        finding["notebook"] = str(path)
    return findings


class MeasurementError(RuntimeError):
    """La fenetre de verification n'a pas pu etre etablie (git diff injoignable ou en echec).

    Lecon #8819 : « je n'ai pas pu mesurer » et « j'ai mesure, rien a signaler »
    ne doivent jamais se confondre -- le second est un vert, le premier n'est pas
    un resultat. La CI voit la difference via errexit (rc!=0) ; l'instrument
    lance a la main la voit via le code 2 et le prefixe ``NON-MESURE``.
    """


def changed_notebooks(root: Path, base_ref: str) -> list[Path]:
    """Renvoie les carnets modifies entre `base_ref` et HEAD.

    C'est la fenetre **seule** ou une signature peut devenir perimee : une
    signature ne peut etre invalidee que par une edition du carnet qu'elle
    atteste, et cette edition figure alors dans le diff. Verifier le depot
    entier n'apporterait rien de plus, pour un cout de lecture de l'integralite
    des carnets.

    Leve :class:`MeasurementError` si `git diff` echoue -- jamais de retour
    silencieux a ``[]``, qui se lirait comme « rien a verifier » (faux vert).
    """
    try:
        completed = subprocess.run(
            # `-c core.quotePath=false` : git cite les chemins non ASCII, et le
            # chemin cite n'existe pas sur le disque -- le carnet etait donc
            # ignore en silence (faux vert). Precedent : `check_notebook_navlinks.py`.
            ["git", "-C", str(root), "-c", "core.quotePath=false",
             "diff", "--name-only", f"{base_ref}...HEAD"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise MeasurementError(f"git diff {base_ref}...HEAD injoignable : {exc}") from exc
    if completed.returncode != 0:
        raise MeasurementError(
            f"git diff {base_ref}...HEAD a echoue (rc={completed.returncode}) : "
            f"{completed.stderr.strip() or 'aucun message d erreur'}"
        )
    out = []
    for line in completed.stdout.splitlines():
        candidate = (root / line.strip())
        if candidate.suffix == ".ipynb" and candidate.is_file():
            out.append(candidate)
    return out


def signed_notebooks(root: Path) -> list[Path]:
    """Renvoie les carnets du depot qui portent une signature d'execution.

    Le depistage se fait sur le **texte brut** : charger et deserialiser tous les
    carnets du depot pour y chercher une cle serait inutilement lent (le depot
    compte plus d'un millier de carnets). Le filtre textuel ne peut produire
    qu'un faux positif (une occurrence de la cle hors metadonnees), que la
    lecture JSON suivante ecarte.
    """
    signed = []
    needle = f'"{SIGNATURE_KEY}"'
    for path in iter_repo_notebooks(root):
        try:
            with open(path, "r", encoding="utf-8", errors="replace") as handle:
                if needle not in handle.read():
                    continue
            notebook = load_notebook(path)
        except (OSError, ValueError):
            continue
        if SIGNATURE_KEY in (notebook.get("metadata") or {}):
            signed.append(path)
    return signed


def is_dotnet_notebook(notebook: dict) -> bool:
    """Vrai si le noyau demande par le carnet est un noyau .NET Interactive."""
    name = ((notebook.get("metadata") or {}).get("kernelspec") or {}).get("name") or ""
    normalized = str(name).strip().lower()
    return normalized.startswith((".net", "dotnet"))


def stamp_notebook(
    path: Path,
    executed_at: str | None = None,
    reason: str | None = None,
) -> dict:
    """Ecrit la signature d'execution dans un carnet et renvoie la signature.

    L'horodatage (``executed_at`` ou `metadata.papermill.end_time`) est normalise
    en UTC ``YYYY-MM-DDTHH:MM:SSZ`` ; un horodatage illisible ou sans fuseau leve
    ``ValueError``. Les versions d'outillage .NET ne sont mesurees que pour un
    carnet a noyau .NET : un carnet Python porte ``dotnet_tool_versions: {}``.
    """
    if not isinstance(reason, str) or not reason.strip():
        raise ValueError("une raison non vide est requise pour tamponner un carnet")
    notebook = load_notebook(path)
    if executed_at is None:
        metadata = notebook.get("metadata") or {}
        papermill = (metadata.get("custom_metadata") or {}).get("papermill")
        papermill = papermill or metadata.get("papermill") or {}
        executed_at = papermill.get("end_time")
        if not executed_at:
            raise ValueError("fournir --executed-at ou une metadata.papermill.end_time")
    dotnet_versions = measure_dotnet_tool_versions() if is_dotnet_notebook(notebook) else {}
    signature = stamp(notebook, dotnet_versions, executed_at, reason)
    save_notebook(path, notebook)
    return signature


def _synthetic_notebook() -> dict:
    """Carnet minimal pour l'auto-test."""
    return {
        "cells": [
            {"cell_type": "markdown", "source": ["# titre\n"]},
            {"cell_type": "code", "source": ["var a = 1;\n"], "execution_count": 1, "outputs": []},
            {"cell_type": "code", "source": ["var b = a + 1;\n"], "execution_count": 2, "outputs": []},
        ],
        "metadata": {"kernelspec": {"name": ".net-csharp", "display_name": ".NET (C#)"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def self_test() -> int:
    """Auto-test : le temoin negatif de l'organe doit etre detecte."""
    checks: list[tuple[str, bool]] = []

    notebook = _synthetic_notebook()
    stamp(notebook, {"dotnet_sdk": "self-test"}, reason="auto-test du schema 2")
    findings = verify(notebook)
    checks.append(("carnet signe et intact : aucun constat", not findings))

    signed = notebook["metadata"][SIGNATURE_KEY]
    checks.append((
        "versions d'outillage .NET nommees explicitement",
        "dotnet_tool_versions" in signed and "tool_versions" not in signed,
    ))

    edited = json.loads(json.dumps(notebook))
    edited["cells"][1]["source"] = ["var a = 2;\n"]
    codes = [f["code"] for f in verify(edited)]
    checks.append(("source editee apres execution : SIGNATURE_PERIMEE", "SIGNATURE_PERIMEE" in codes))

    with_draft = _synthetic_notebook()
    with_draft["cells"].append({
        "cell_type": "code",
        "source": ["var c = 2;\n"],
        "execution_count": None,
        "outputs": [],
    })
    stamp(with_draft, {"dotnet_sdk": "self-test"}, reason="auto-test cellule non executee")
    edited_draft = json.loads(json.dumps(with_draft))
    edited_draft["cells"][3]["source"] = ["var c = 3;\n"]
    codes = [f["code"] for f in verify(edited_draft)]
    checks.append((
        "source d'une cellule non executee editee : SIGNATURE_PERIMEE",
        "SIGNATURE_PERIMEE" in codes,
    ))

    unexecuted = json.loads(json.dumps(notebook))
    unexecuted["cells"][2]["execution_count"] = None
    codes = [f["code"] for f in verify(unexecuted)]
    checks.append(("cellule non executee : CELLULE_NON_EXECUTEE", "CELLULE_NON_EXECUTEE" in codes))

    moved = json.loads(json.dumps(notebook))
    moved["cells"][1], moved["cells"][2] = moved["cells"][2], moved["cells"][1]
    codes = [f["code"] for f in verify(moved)]
    checks.append(("cellule deplacee : SIGNATURE_PERIMEE", "SIGNATURE_PERIMEE" in codes))

    output_changed = json.loads(json.dumps(notebook))
    output_changed["cells"][1]["outputs"] = [{
        "output_type": "stream", "name": "stdout", "text": ["changed\\n"],
    }]
    codes = [f["code"] for f in verify(output_changed)]
    checks.append(("sortie modifiee : OUTPUTS_PERIMEES", "OUTPUTS_PERIMEES" in codes))

    legacy = _synthetic_notebook()
    stamp(legacy, {"dotnet_sdk": "legacy-test"})
    checks.append(("ancienne signature schema 1 acceptee", not verify(legacy)))

    malformed = json.loads(json.dumps(notebook))
    malformed["metadata"][SIGNATURE_KEY].pop("reason")
    codes = [f["code"] for f in verify(malformed)]
    checks.append(("raison absente : SIGNATURE_ILLISIBLE", "SIGNATURE_ILLISIBLE" in codes))

    absent = verify(_synthetic_notebook())
    codes = [f["code"] for f in absent]
    checks.append(("carnet non signe : SIGNATURE_ABSENTE", "SIGNATURE_ABSENTE" in codes))

    normalized = compute_signature(
        _synthetic_notebook(),
        reason="auto-test horodatage",
        executed_at="2026-12-14T11:19:56.761811+00:00",
    )
    checks.append((
        "horodatage Papermill normalise en UTC",
        normalized["executed_at"] == "2026-12-14T11:19:56Z",
    ))

    try:
        compute_signature(
            _synthetic_notebook(),
            reason="auto-test rejet",
            executed_at="2026-12-14T11:19:56",
        )
        checks.append(("horodatage sans fuseau rejete", False))
    except ValueError:
        checks.append(("horodatage sans fuseau rejete", True))

    try:
        changed_notebooks(REPO_ROOT, "refs/heads/inexistant-auto-test-23391")
        checks.append(("fenetre non mesurable : MeasurementError", False))
    except MeasurementError:
        checks.append(("fenetre non mesurable : MeasurementError", True))

    ok = True
    for label, passed in checks:
        print(f"[{'OK' if passed else 'ECHEC'}] {label}")
        ok = ok and passed
    print("auto-test:", "SUCCES" if ok else "ECHEC")
    return 0 if ok else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", default=str(REPO_ROOT), help="racine du depot")
    parser.add_argument("--notebook", action="append", default=[], help="carnet a verifier (repetable)")
    parser.add_argument("--all", action="store_true", help="verifier tous les carnets signatures du depot")
    parser.add_argument(
        "--changed-from",
        help="verifier les carnets modifies entre cette reference et HEAD (ex: origin/main)",
    )
    parser.add_argument(
        "--require-signature",
        action="store_true",
        help="signaler l'absence de signature (defaut : les carnets sans signature sont ignores)",
    )
    parser.add_argument("--stamp", help="ecrire la signature d'execution dans ce carnet")
    parser.add_argument(
        "--reason",
        help="raison obligatoire de l'attestation (requis avec --stamp)",
    )
    parser.add_argument(
        "--executed-at",
        help=(
            "instant reel de l'execution attestee (ISO-8601 avec fuseau, normalise "
            "en UTC YYYY-MM-DDTHH:MM:SSZ ; un horodatage sans fuseau est rejete) ; "
            "par defaut, metadata Papermill"
        ),
    )
    parser.add_argument("--json", action="store_true", help="sortie structuree")
    parser.add_argument("--self-test", action="store_true", help="executer l'auto-test de l'organe")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.stamp:
        if not args.reason or not args.reason.strip():
            parser.error("--stamp requiert --reason non vide")
        try:
            signature = stamp_notebook(Path(args.stamp), args.executed_at, args.reason)
        except (OSError, ValueError) as exc:
            parser.error(str(exc))
        print(json.dumps(signature, ensure_ascii=False, indent=2) if args.json else
              f"signature ecrite : {signature['source_digest']} "
              f"({signature['executed_cells']} cellules executees, noyau {signature['kernel']['name']})")
        return 0

    root = Path(args.root)
    targets: list[Path] = [Path(p) for p in args.notebook]
    if args.changed_from:
        try:
            targets.extend(changed_notebooks(root, args.changed_from))
        except MeasurementError as exc:
            detail = str(exc)
            if args.json:
                print(json.dumps({"non_mesure": True, "detail": detail}, ensure_ascii=False))
            else:
                print(f"[NON-MESURE] {detail}")
                print("la fenetre de verification n'a pas pu etre etablie : ce n'est pas un acquittement")
            return 2
    if args.all:
        targets.extend(signed_notebooks(root))

    if not targets:
        print("aucun carnet a verifier (preciser --notebook, --changed-from ou --all)")
        return 0

    findings: list[dict] = []
    for path in targets:
        findings.extend(check_notebook(path, require_signature=args.require_signature))

    if args.json:
        print(json.dumps({"checked": len(targets), "findings": findings}, ensure_ascii=False, indent=2))
    else:
        for finding in findings:
            print(f"[{finding['code']}] {finding.get('notebook', '')} : {finding.get('detail', '')}")
        print(f"{len(targets)} carnet(s) verifie(s), {len(findings)} constat(s)")
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
