#!/usr/bin/env python3
"""Portes de workflow absorbees par la voie rapide dont le verdict tenait a du shell (#25510).

La plupart des gardes absorbes (`scripts/ci/fast_lane.py`) sont une commande :
leur argv va tel quel au registre. Sept portes n'etaient pas dans ce cas -- leur
workflow enchainait deux organes, relisait un rapport JSON, ou traduisait un code
de sortie en avertissement. Recopier ce shell dans l'argv est impossible, et
l'abandonner perdrait un verdict. Ce script porte ces traductions, une
sous-commande par porte :

| Sous-commande | Workflow d'origine | Ce que le shell faisait |
|---|---|---|
| `twin-attestation-name` | `twin-attestation-name-guard.yml` | plafond de 150 caracteres par composant de chemin sous `twin_pairs.d/`, lu dans l'arbre committe |
| `twin-attestation-orphan` | `twin-attestation-orphan-gate.yml` | rapport JSON illisible = rouge AVANT de lire le code 2 ; JSON lisible et code 2 = avertissement |
| `twin-index-collision` | `twin-index-collision-gate.yml` | revendications des PR ouvertes (best effort), puis collision d'index base x tete |
| `new-notebook-ids` | `notebook-ids-gate.yml` | diff avec renommages, filtre « introduit par la PR », cliquet des identifiants |
| `kernel-drift` | `notebook-kernel-drift-guard.yml` | corps de la PR passe a l'organe par `PR_BODY_FILE` |
| `notebook-structure` | `notebook-validation.yml` | `nbformat` sur les carnets modifies, plancher d'arbre, balayage C.2 consultatif |
| `math-render` | `notebook-math-render.yml` | occurrences = avertissement, erreur du detecteur = rouge |

Contrat commun, celui des workflows d'origine : 0 = vert, 1 = rouge. Un organe qui
plante ou rend un rapport illisible est ROUGE, jamais vert -- une sortie vide n'est
pas une absence de defaut. Aucune porte n'est assouplie ici : ce qui etait un
avertissement le reste, ce qui bloquait bloque.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
_CI = ROOT / "scripts" / "ci"
_NBTOOLS = ROOT / "scripts" / "notebook_tools"

NOTEBOOK_TREE = "MyIA.AI.Notebooks"
NOTEBOOK_GLOB = f"{NOTEBOOK_TREE}/**/*.ipynb"

# Plafond defensif d'un composant de chemin (#15112) : 180 casse tout checkout
# Windows un peu profond, 150 est a la marge selon la profondeur.
ATTESTATION_DIR = "scripts/notebook_tools/twin_pairs.d/"
ATTESTATION_LIMIT = 150

# Plancher d'arbre (#20174) : le corpus ne fait que croitre, 1000 est loin sous
# le compte reel et loin au-dessus d'un checkout ampute.
NOTEBOOK_FLOOR = 1000


def say(text: str) -> None:
    """Imprime et vide le tampon : l'ordre avec la sortie des organes en depend."""
    print(text, flush=True)


def run(argv: list[str], *, env: dict[str, str] | None = None,
        stdin: str | None = None) -> subprocess.CompletedProcess[str]:
    """Lance un organe en capturant ses deux sorties, separement."""
    child = dict(os.environ, PYTHONIOENCODING="utf-8")
    child.update(env or {})
    return subprocess.run(
        argv, env=child, input=stdin, capture_output=True, text=True,
        encoding="utf-8", errors="replace", check=False,
    )


def organ(path: Path, *args: str) -> list[str]:
    return [sys.executable, str(path), *args]


# ---------------------------------------------------------------------------
# twin-attestation-name
# ---------------------------------------------------------------------------
def long_components(paths: list[str], limit: int = ATTESTATION_LIMIT) -> list[str]:
    """Composants de chemin plus longs que `limit`, uniques, du plus long au plus court."""
    found = {part for path in paths for part in path.split("/") if len(part) > limit}
    return sorted(found, key=lambda part: (-len(part), part))


def gate_twin_attestation_name(_args: argparse.Namespace) -> int:
    # `git ls-tree` et non l'arbre de travail : un checkout Windows echoue en
    # silence a materialiser un composant long, et le montrerait absent.
    listing = run(["git", "-c", "core.quotePath=false", "ls-tree", "-r", "--name-only", "HEAD",
                   "--", ATTESTATION_DIR])
    if listing.returncode != 0:
        say(f"::error::git ls-tree illisible (rc={listing.returncode}) : {listing.stderr.strip()}")
        return 1
    bad = long_components(listing.stdout.splitlines())
    if not bad:
        say(f"twin_pairs.d : aucun composant de plus de {ATTESTATION_LIMIT} caracteres.")
        return 0
    say(f"::error title=twin_pairs.d component >{ATTESTATION_LIMIT} chars::"
        f"{len(bad)} composant(s) au-dela du plafond.")
    for part in bad:
        say(f"{len(part):4d} caracteres  {part}")
    say("Un checkout, un clone ou un `git worktree add` Windows casse (MAX_PATH) sur un "
        "composant proche de la limite NTFS 255 (#15112).")
    say("Correctif : `git mv` vers un nom court deterministe (prefixe semantique + recit "
        "tronque + `-<sha8>-`), contenu inchange : le recit complet vit deja dans le YAML.")
    return 1


# ---------------------------------------------------------------------------
# twin-index-collision
# ---------------------------------------------------------------------------
def gate_twin_index_collision(args: argparse.Namespace) -> int:
    with tempfile.TemporaryDirectory(prefix="twin-index-") as tmp:
        claims_args: list[str] = []
        if args.pr:
            # Deux PR paralleles qui prennent le meme ordinal passent toutes deux
            # la porte de base (#24010 x #23832). L'API illisible ne bloque pas :
            # la porte de base reste appliquee, et le motif est affiche.
            claims = run(organ(_NBTOOLS / "jumeaux" / "twin_open_claims.py", "--json"))
            if claims.returncode == 0 and claims.stdout.strip():
                claims_file = Path(tmp) / "twin_open_claims.json"
                claims_file.write_text(claims.stdout, encoding="utf-8")
                claims_args = ["--open-claims", str(claims_file), "--head-pr", str(args.pr)]
            else:
                say("::notice title=Twin ordinal claims illisibles::L'API des PR ouvertes n'a "
                    f"pas pu etre lue (rc={claims.returncode}). La porte d'index s'applique "
                    "sans la couche des PR ouvertes.")
                say(claims.stderr.strip())
        say(f"Twin index collision : base={args.base}  head={args.head}")
        # `--merged` : la porte juge aussi l'arbre de fusion (`git
        # merge-tree --write-tree`), pas seulement base x tete. Sans lui,
        # une attestation dont l'ordinal est plus haut mais la date plus
        # ancienne qu'une attestation deja sur `main` passait : la tete
        # seule et la base seule sont saines, seule leur fusion porte
        # l'inversion ordinal/date (#34050, #32015 x #32738).
        gate = run(organ(
            _NBTOOLS / "check_twin_index_collisions.py",
            "--base", args.base, "--head", args.head, "--gate", "--merged",
            "--json", *claims_args,
        ))
    return report_twin_index(gate.returncode, gate.stdout, gate.stderr)


def report_twin_index(rc: int, stdout: str, stderr: str) -> int:
    """Verdict de la porte d'index : le champ `gate_fail` du rapport, jamais le rc seul."""
    if stderr.strip():
        say("Diagnostics de l'organe (stderr) :")
        say(stderr.strip())
    try:
        data = json.loads(stdout)
    except ValueError:
        data = None
    if not isinstance(data, dict):
        say("::error title=Twin index collision report unparseable::Rapport JSON illisible "
            f"(rc={rc}). Fin de la sortie : {stdout[-400:]!r}")
        return 1
    if not data.get("gate_fail"):
        say("Aucune collision d'index introduite par cette revision "
            f"(base={data.get('base_ref')}, head={', '.join(data.get('refs') or [])}).")
        return 0
    reasons = data.get("gate_reasons") or []
    say(f"::error title=Twin index collision introduced::Cette PR INTRODUIT {len(reasons)} "
        "collision(s) d'index dans le registre twin-pairs : le merge la rendra visible sur `main`.")
    for reason in reasons:
        say(f"- {reason.get('pair')} / index {reason.get('index')} ({reason.get('kind')})")
        say(f"  noms en jeu : {', '.join(reason.get('names') or [])}")
        say(f"  geste : {reason.get('gist', '')}")
    say("Correctif : un `git mv` PUR suffit (aucun contenu a toucher, aucune re-execution) -- "
        "renumeroter le fichier de la tete vers le premier index libre de la paire.")
    return 1


# ---------------------------------------------------------------------------
# twin-attestation-orphan
# ---------------------------------------------------------------------------
def gate_twin_attestation_orphan(args: argparse.Namespace) -> int:
    say(f"Twin attestation orphan : base={args.base}  head={args.head}")
    gate = run(organ(
        _CI / "check_twin_attestation_orphans.py",
        "--base", args.base, "--head", args.head, "--gate", "--json",
    ))
    return report_twin_orphans(gate.returncode, gate.stdout, gate.stderr)


def report_twin_orphans(rc: int, stdout: str, stderr: str) -> int:
    """Verdict de la porte des attestations orphelines, dans l'ordre du workflow d'origine.

    Le rapport est lu AVANT le code de sortie : l'organe rend 2 sans aucun JSON
    quand une attestation est malformee (YAML en forme de liste, par exemple),
    et ce cas etait rouge. Seul un rapport lisible accompagne d'un code 2 laisse
    la porte sans se prononcer.
    """
    if stderr.strip():
        say("Diagnostics de l'organe (stderr) :")
        say(stderr.strip())
    try:
        data = json.loads(stdout)
    except ValueError:
        data = None
    if not isinstance(data, dict):
        say("::error title=Twin attestation orphan report unparseable::Rapport JSON illisible "
            f"(rc={rc}). Fin de la sortie : {stdout[-400:]!r}")
        return 1
    if rc == 2:
        say("::warning title=Twin attestation orphan gate indeterminate::L'organe n'a pas pu "
            "lire son entree (rc=2) : la porte ne se prononce pas.")
        return 0
    orphelines = data.get("orphelines") or []
    if not data.get("gate_fail"):
        say("Aucune attestation orpheline introduite par cette revision "
            f"(base={data.get('base')}, head={data.get('head')}, "
            f"attestations examinees={data.get('examines')}).")
        return 0
    say(f"::error title=Twin attestation orpheline::Cette PR INTRODUIT {len(orphelines)} "
        "attestation(s) de parite orpheline(s) : le blob atteste n'existe ni sur la base ni a "
        "la tete de la revision, il n'arrivera donc jamais sur `main`.")
    for element in orphelines:
        say(f"- {element.get('attestation')} : {element.get('cle')}={element.get('sha')}")
    say("Geste : attestation orpheline apres squash : retirer, ou resceller en derniere "
        "operation (apres la derniere modification du carnet).")
    return 1


# ---------------------------------------------------------------------------
# new-notebook-ids
# ---------------------------------------------------------------------------
def gate_new_notebook_ids(args: argparse.Namespace) -> int:
    diff = run(["git", "-c", "core.quotePath=false", "diff", "--name-status", "-M",
                f"{args.base}...HEAD", "--", NOTEBOOK_GLOB])
    if diff.returncode != 0:
        # Le workflow d'origine avalait cet echec (`|| true`) et rendait vert.
        say(f"::error title=Notebook-ids gate::diff illisible (rc={diff.returncode}) : "
            f"{diff.stderr.strip()}")
        return 1
    status = diff.stdout
    if not status.strip():
        say("Aucun carnet modifie : rien a verifier.")
        return 0
    refs = ("--base", args.base, "--main-ref", args.main_ref, "--head-ref", "HEAD")
    owned = run(organ(_CI / "filter_pr_introduced_notebooks.py", *refs, "--stats"), stdin=status)
    say(owned.stderr.strip())
    if owned.returncode != 0:
        say("::error title=Notebook-ids gate::filtre PR-introduit en echec "
            f"(rc={owned.returncode}) -- gate non concluant, motif ci-dessus.")
        return 1
    if not owned.stdout.strip():
        say("Aucun carnet ecrit par un commit propre a la PR : rien a verifier.")
        return 0
    ids = run(organ(_CI / "check_new_notebook_ids.py", *refs), stdin=owned.stdout)
    say(ids.stdout.strip())
    say(ids.stderr.strip())
    return 0 if ids.returncode == 0 else 1


# ---------------------------------------------------------------------------
# kernel-drift
# ---------------------------------------------------------------------------
def gate_kernel_drift(args: argparse.Namespace) -> int:
    # L'exemption `## Diagnostic derive` vit dans le corps de la PR, que l'organe
    # lit au chemin `PR_BODY_FILE`. Sans corps, le chemin pointe un fichier
    # absent : pas d'exemption, et jamais le corps d'un autre run qui trainerait
    # au chemin par defaut (`/tmp/pr_body`) d'un slot persistant.
    with tempfile.TemporaryDirectory(prefix="kernel-drift-") as tmp:
        body = args.body_file or str(Path(tmp) / "pr_body")
        result = run(
            organ(_NBTOOLS / "check_kernel_drift.py", args.base, "--explain", "--json"),
            env={"PR_BODY_FILE": body},
        )
    say(result.stdout.strip())
    say(result.stderr.strip())
    say(f"check_kernel_drift.py : rc={result.returncode}")
    return 0 if result.returncode == 0 else 1


# ---------------------------------------------------------------------------
# notebook-structure
# ---------------------------------------------------------------------------
def validate_notebook(path: Path) -> tuple[str, str]:
    """Rend (`OK`|`WARN`|`FAIL`, motif) pour un carnet -- le bareme de la porte.

    Un identifiant de cellule vide ou hors motif bloque (critere 4 de #25136) ;
    les autres ecarts de schema gardent leur avertissement, ils ont leur propre
    compte de base (#24090).
    """
    import nbformat

    try:
        with path.open("r", encoding="utf-8") as handle:
            notebook = nbformat.read(handle, as_version=4)
        nbformat.validate(notebook)
    except json.JSONDecodeError as exc:
        return "FAIL", f"invalid JSON - {exc}"
    except nbformat.ValidationError as exc:
        where = [str(part) for part in getattr(exc, "path", [])]
        if getattr(exc, "validator", None) == "pattern" and "id" in where:
            return "FAIL", f"invalid cell id - {exc.message[:100]}"
        return "WARN", f"nbformat warning - {exc.message[:100]}"
    except Exception as exc:  # noqa: BLE001 - un carnet illisible est un rouge, quel que soit le motif
        return "FAIL", str(exc)
    return "OK", ""


def check_structure(base: str, root: Path) -> int:
    """Structure des carnets de la PR : portee de `changed_notebooks`, arbre entier au doute."""
    sys.path.insert(0, str(_CI))
    import changed_notebooks

    def diff_reader(_ref: str) -> list[str]:
        listing = run(["git", "-c", "core.quotePath=false", "diff", "--name-only", f"{base}...HEAD"])
        if listing.returncode != 0:
            raise RuntimeError(listing.stderr.strip() or f"git diff rc={listing.returncode}")
        return listing.stdout.splitlines()

    mode, notebooks, reason = changed_notebooks.scope(
        "pull_request", readers=[(f"diff {base}...HEAD", diff_reader)], tree_root=str(root),
    )
    say(f"Portee : {mode} -- {reason}")
    if not notebooks:
        say("::error::Aucun carnet a valider : checkout incomplet (#14799) ou organe de portee en defaut.")
        return 1
    tree = sum(
        1 for path in (root / NOTEBOOK_TREE).rglob("*.ipynb")
        if not any(part.startswith(".") for part in path.relative_to(root).parts)
    )
    if tree < NOTEBOOK_FLOOR:
        say(f"::error::{NOTEBOOK_TREE} porte {tree} carnets (plancher {NOTEBOOK_FLOOR}) : "
            "checkout ampute (#20174).")
        return 1
    failures = 0
    for rel in notebooks:
        verdict, detail = validate_notebook(root / rel)
        if verdict != "OK" or mode == "restricted":
            say(f"{verdict} {rel}" + (f": {detail}" if detail else ""))
        failures += verdict == "FAIL"
    if failures:
        say(f"FAILED: {failures} notebook(s) with errors")
        return 1
    say(f"{len(notebooks)} carnet(s) valide(s).")
    return 0


def check_c2() -> int:
    """Balayage C.2 : les violations avertissent, un scanner muet ou plante bloque (#14799)."""
    scan = run(organ(_NBTOOLS / "check_c2_compliance.py", "--json"))
    if not scan.stdout.strip():
        say(f"::error::check_c2_compliance.py rc={scan.returncode} sans rapport JSON (#14799) : "
            f"{scan.stderr.strip()[-400:]}")
        return 1
    try:
        rows = json.loads(scan.stdout)
    except ValueError:
        say("::error::Rapport C.2 illisible -- sortie tronquee ou non JSON (debut : "
            f"{scan.stdout[:120]!r}) (#14799)")
        return 1
    if not rows:
        say("::error::Le scanner C.2 n'a trouve aucun carnet a verifier alors que le catalogue en "
            "liste (#20198) : checkout incomplet probable.")
        return 1
    guilty = [row for row in rows if row["violations"]]
    cells = sum(len(row["violations"]) for row in guilty)
    if guilty:
        say(f"::warning::{len(guilty)} notebooks, {cells} cells missing outputs (C.2, consultatif)")
    else:
        say("All notebooks C.2 compliant.")
    return 0


def gate_notebook_structure(args: argparse.Namespace) -> int:
    structure = check_structure(args.base, Path.cwd())
    return max(structure, check_c2())


# ---------------------------------------------------------------------------
# math-render
# ---------------------------------------------------------------------------
def gate_math_render(args: argparse.Namespace) -> int:
    scan = run(organ(_NBTOOLS / "check_math_render.py", "--pr-diff", args.base, args.head))
    say(scan.stdout.strip())
    say(scan.stderr.strip())
    if scan.returncode == 0:
        say("Aucune syntaxe math non rendable dans les notebooks touches.")
        return 0
    if scan.returncode == 1:
        say("::warning::Syntaxe math non rendable dans les notebooks touches (consultatif, "
            "#17380) : corriger la cause (delimiteurs, parite des $, portee KaTeX).")
        return 0
    say(f"::error::Detecteur math-render en ERREUR (rc={scan.returncode}) : verdict inconnu, "
        "voir ci-dessus (#14849).")
    return 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    gates = parser.add_subparsers(dest="gate", required=True)

    gates.add_parser("twin-attestation-name").set_defaults(func=gate_twin_attestation_name)

    orphan = gates.add_parser("twin-attestation-orphan")
    orphan.add_argument("--base", required=True)
    orphan.add_argument("--head", required=True)
    orphan.set_defaults(func=gate_twin_attestation_orphan)

    index = gates.add_parser("twin-index-collision")
    index.add_argument("--base", required=True)
    index.add_argument("--head", required=True)
    index.add_argument("--pr", type=int, default=0)
    index.set_defaults(func=gate_twin_index_collision)

    ids = gates.add_parser("new-notebook-ids")
    ids.add_argument("--base", required=True)
    ids.add_argument("--main-ref", default="origin/main")
    ids.set_defaults(func=gate_new_notebook_ids)

    drift = gates.add_parser("kernel-drift")
    drift.add_argument("--base", required=True)
    drift.add_argument("--body-file", default="")
    drift.set_defaults(func=gate_kernel_drift)

    structure = gates.add_parser("notebook-structure")
    structure.add_argument("--base", required=True)
    structure.set_defaults(func=gate_notebook_structure)

    math = gates.add_parser("math-render")
    math.add_argument("--base", required=True)
    math.add_argument("--head", required=True)
    math.set_defaults(func=gate_math_render)
    return parser


def main(argv: list[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    args = build_parser().parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
