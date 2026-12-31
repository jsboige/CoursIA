#!/usr/bin/env python3
"""Conformite DIFFERENTIELLE des carnets Rust (Pli 3 de l'Epic Origami #26510).

Ce que cet outil fait
---------------------
Pour un triplet de carnets jumeaux (Python, C#, Rust), il compare les
**sorties numeriques** du carnet Rust a celles de ses jumeaux, a une
**tolerance declaree par cellule**. Il ne compare pas des fichiers, il compare
des **grandeurs** : une grille resolue, un nombre de solutions, un compteur de
noeuds. Chaque grandeur est declaree dans le registre avec, pour chaque cote,
la cellule qui la porte et la regle d'extraction.

Pourquoi un registre, et pas une comparaison « cell by cell » automatique
---------------------------------------------------------------------------
Les trois cotes n'ont **pas** la meme structure : le carnet Rust est un portage
vers la crate `dlx`, le Python est une implementation from-scratch (Knuth
Algorithm X), le C# delega a `DlxLib`. Les cellules ne se correspondent donc
ni par index ni par ordre. Une correspondance automatique serait une
invention : elle comparerait des grandeurs differentes en pretending qu'elles
sont les memes. Ici la correspondance est **ecrite, par un humain, et
attestee** -- et l'outil echoue si une extraction declaree ne donne pas de
valeur.

Le registre vit dans `scripts/notebook_tools/rust_conformance.d/` (un fichier
YAML par triplet, plus `_schema.yaml`).

Les deux controles exiges par le pli
-----------------------------------
- **controle POSITIF** : le pilote `Sudoku/Sudoku-02-DancingLinks-Rust.ipynb`
  est conforme (les grandeurs declarees coincident sur les cotes declares) ;
- **controle NEGATIF** : une sortie alteree doit etre detectee -- un test
  pertube la sortie commitee et exige que l'organe la signale.

Couverture du registre (ajout #27933)
-------------------------------------
Le registre ne garde que les carnets qu'il **declare**. Un carnet Rust neuf,
ou livre sans entree, n'etait donc garde par rien : l'absence de ce garde est
le residu declare dans le body de #28488. Mesure du 10/12/2026 sur
`origin/main`, 132 carnets `*-Rust.ipynb` suivis pour 129 entrees, soit 3
carnets sans aucune grandeur-pivot controlee. Le controle de **couverture**
ferme ce trou : tout carnet `*-Rust.ipynb` suivi par git sous
`MyIA.AI.Notebooks/` doit etre declare par la cle `rust:` d'une entree, sinon
l'organe rend rc=1 et nomme les manquants.

Il ne tourne que sur le registre **entier** (pas en `--entry`) : un controle
borne a un triplet n'a pas a rougir des trous des autres.

Les chemins se comparent a l'**egalite stricte**, sans normalisation : une cle
prefixee `./`, une casse differente sur un systeme insensible ou un separateur
Windows produiraient un faux rouge. C'est l'erreur du bon cote -- une cle qui
ne correspond a aucun chemin suivi est aussi rendue a part (`orphan`), donc le
rouge se diagnostique sans desactiver le garde. Ne pas « corriger » un tel
rouge en coupant la couverture : corriger la cle.

Regles fail-CLOSED
------------------
- un carnet Rust suivi mais non declare -> **couverture incomplete**, rc=1 ;
- un scan qui ne voit **aucun** carnet Rust -> **couverture non mesurable**,
  rc=2 : dans un depot qui en compte des dizaines, une liste vide est une
  panne d'instrument (glob, racine, checkout clairseme), pas un registre
  complet. Le zero ne rend jamais un vert ;
- un cote declare sans extraction lisible -> **finding** (pas un silence) ;
- un cote `absent:` est qualifie : cellule localisee verifiee, constat lexical
  sur les sorties sans cellule cible, ou absence non mesurable. Le constat
  lexical ne prouve pas qu'une grandeur n'existe pas sous une autre forme ;
- une tolerance declaree s'applique aux grandeurs numeriques ; les grandeurs
  non numeriques se comparent a l'egalite stricte ; la transformation
  `labels` compare un ENSEMBLE d'etiquettes, sans tenir compte de leur
  ordre (l'ordre de retour d'un core n'est pas une garantie d'API) ;
- une table affichee en HTML (`text/html` sans `text/plain`, ex. `myia_nb::table::affiche_table`)
  est lue par son texte visible ; la transformation `text_spaces` ramene
  toute suite d'espaces a une espace, pour comparer des nombres sans leur
  mise en page.

Usage
-----
    python scripts/notebook_tools/check_rust_conformance.py            # tout le registre
    python scripts/notebook_tools/check_rust_conformance.py --entry sudoku-02-dancinglinks
    python scripts/notebook_tools/check_rust_conformance.py --json
    python scripts/notebook_tools/check_rust_conformance.py --no-coverage

Sortie : `0` si toutes les grandeurs declarees sont conformes **et** si le
registre couvre tous les carnets Rust suivis, `1` si au moins une diverge, si
une extraction declaree echoue ou si un carnet Rust n'est declare par aucune
entree, `2` si l'instrument lui-meme est en panne (registre illisible, notebook
absent) **ou si la selection demandee n'a rien controle** (`--entry` sans
correspondance, registre vide) : un controle qui ne mesure rien ne rend jamais
un vert.
"""
from __future__ import annotations

import argparse
import html
import json
import re
import subprocess
import sys
from pathlib import Path

try:
    import yaml
except ImportError:  # pragma: no cover - dependance de l'instrument
    print("YAML manquant : `pip install pyyaml` (l'organe lit un registre YAML)",
          file=sys.stderr)
    raise

SIDE_ORDER = ("python", "csharp", "rust")
DEFAULT_REGISTRY = Path(__file__).resolve().parent / "rust_conformance.d"


# --- lecture des notebooks ---------------------------------------------------

_HTML_TAG = re.compile(r"<[^>]+>")


def _html_table_text(fragment: str) -> str:
    """Texte visible d'une sortie HTML qui porte une TABLE (`<table>`).

    Un carnet Rust qui affiche une table avec `myia_nb::table::affiche_table`
    (protocole evcxr `EVCXR_BEGIN_CONTENT text/html`) n'a pas de `text/plain` :
    son `execute_result` ne porte que le HTML. Le texte visible de cette table
    -- balises remplacees par une espace, entites decodees, espaces reduits a
    une seule -- est lu comme la sortie de la cellule, pour que les mesures en
    extraient les nombres. Les autres sorties HTML ne sont pas lues : le
    decorateur `<span>Took Nms</span>` qu'evcxr ajoute a chaque cellule Rust,
    un message d'installation C# -- aucun n'est une table, et les glisser dans
    le texte de la cellule fausserait toutes les mesures existantes.
    """
    return re.sub(r"\s+", " ", html.unescape(_HTML_TAG.sub(" ", fragment))).strip()


def read_notebook_outputs(path: Path) -> dict[int, str]:
    """Retourne {index de cellule de code: texte des sorties}.

    Les sorties sont cumulees : `stream` (texte), `execute_result` et
    `display_data` (mime `text/plain`). Une sortie qui n'a pas de `text/plain`
    mais porte une table HTML (mime `text/html` contenant `<table>`) est lue
    par son texte visible (`_html_table_text`). Une cellule sans sortie donne
    une chaine vide -- l'absence de sortie est une donnee, pas une erreur de
    lecture (c'est l'extraction declaree qui decidera).
    """
    nb = json.loads(path.read_text(encoding="utf-8"))
    out: dict[int, str] = {}
    for index, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        chunks: list[str] = []
        for output in cell.get("outputs") or []:
            if "text" in output:
                chunks.append("".join(output["text"]))
            data = output.get("data") or {}
            if "text/plain" in data:
                chunks.append("".join(data["text/plain"]))
            elif "text/html" in data:
                fragment = "".join(data["text/html"])
                if "<table" in fragment.lower():
                    chunks.append(_html_table_text(fragment))
        out[index] = "".join(chunks)
    return out


def _transform(region: str, transform: str) -> str | float | int:
    """Applique la transformation declaree a la region capturee."""
    if transform == "digits":
        return re.sub(r"\D", "", region)
    if transform == "float":
        match = re.search(r"-?\d+(?:[.,]\d+)?", region)
        if not match:
            raise ValueError("aucun nombre dans la region capturee")
        return float(match.group(0).replace(",", "."))
    if transform == "int":
        match = re.search(r"-?\d+", region)
        if not match:
            raise ValueError("aucun entier dans la region capturee")
        return int(match.group(0))
    if transform == "text":
        return region.strip()
    if transform == "text_lf":
        # Meme chose que `text`, une fois les fins de ligne ramenees a LF :
        # un carnet C# execute sous Windows stocke ses sorties en CRLF, et le
        # texte est identique au Python une fois cette difference de plateforme
        # neutralisee. Rien d'autre n'est normalise (accents, espaces, casse).
        return region.replace("\r\n", "\n").replace("\r", "\n").strip()
    if transform == "text_spaces":
        # Meme chose que `text`, toute suite d'espaces ou de fins de ligne
        # ramenee a une seule espace : compare les nombres d'une table sans sa
        # mise en page (colonnes alignees cote Python, cellules HTML cote Rust).
        return re.sub(r"\s+", " ", region).strip()
    if transform == "labels":
        # Comparaison d'un ENSEMBLE d'etiquettes, independamment de leur
        # ordre : les jetons sont tries avant la comparaison.
        #
        # Pourquoi : `get_unsat_core` renvoie un sous-ensemble insatisfaisable
        # d'etiquettes, mais l'API ne garantit NI l'ordre de retour NI la
        # minimalite generale. Comparer le core en texte strict comparerait
        # une grandeur qui n'en est pas une (la position d'une etiquette).
        # Compare comme un ENSEMBLE, la mesure porte sur le contenu du core.
        jetons = re.findall(r"[A-Za-z0-9_]+", region)
        if not jetons:
            raise ValueError("aucune etiquette dans la region capturee")
        return " ".join(sorted(jetons))
    raise ValueError(f"transformation inconnue : {transform!r}")


def extract_value(text: str, spec: dict) -> tuple[str | float | int | None, str]:
    """Extrait la valeur declaree dans la sortie d'une cellule.

    Retourne `(valeur, motif)` : la valeur est `None` quand l'extraction
    echoue, et le motif explique pourquoi (fail-CLOSED : l'appelant doit
    pouvoir distinguer « pas de sortie » de « sortie illisible »).
    """
    cell = spec.get("cell")
    if cell is None:
        return None, "aucune cellule declaree"
    if not isinstance(cell, int) or isinstance(cell, bool) or cell < 0:
        return None, "cellule invalide"
    if cell not in text:
        # `text` est le dict {index: texte} passe par l'appelant -- cette
        # branche est atteinte par le appelant, pas ici.
        return None, f"cellule {cell} absente"
    body = text[cell]
    if not body.strip():
        return None, f"cellule {cell} sans sortie"
    pattern = spec.get("pattern")
    if not pattern:
        return None, "aucun motif declare"
    transform = spec.get("transform", "text")
    if transform not in ("digits", "float", "int", "text", "text_lf", "text_spaces", "labels"):
        return None, f"transformation inconnue : {transform!r}"
    try:
        match = re.search(pattern, body, re.DOTALL)
    except (re.error, TypeError) as exc:
        return None, f"motif invalide : {exc}"
    if not match:
        return None, f"motif absent dans la cellule {cell}"
    region = match.group(1) if match.groups() else match.group(0)
    if region is None:
        return None, "groupe de capture non renseigne"
    try:
        return _transform(region, spec.get("transform", "text")), ""
    except ValueError as exc:
        return None, str(exc)


# --- registre ----------------------------------------------------------------

def load_registry(registry_dir: Path) -> list[dict]:
    """Lit tous les triplets declares dans le registre (un YAML par triplet)."""
    entries: list[dict] = []
    for path in sorted(registry_dir.glob("*.yaml")):
        if path.name.startswith("_"):
            continue
        data = yaml.safe_load(path.read_text(encoding="utf-8")) or []
        if isinstance(data, dict):
            data = [data]
        for entry in data:
            entry = dict(entry)
            entry["_source"] = path.name
            entries.append(entry)
    return entries


def twin_paths(registry_dir: Path = DEFAULT_REGISTRY) -> list[str]:
    """Carnets declares par le registre, sur tous leurs cotes (#29269).

    Le garde de la voie rapide se declenche sur ces chemins : une revision de
    N'IMPORTE QUEL jumeau peut casser une grandeur-pivot, pas seulement le
    carnet Rust (#29055 ne touchait que le jumeau Python de Z3-13). Fail-closed :
    registre absent, illisible ou sans aucun chemin de carnet -> RuntimeError.
    """
    if not registry_dir.is_dir():
        raise RuntimeError(f"registre rust-conformance absent : {registry_dir}")
    try:
        entries = load_registry(registry_dir)
    except (OSError, yaml.YAMLError, TypeError, ValueError) as exc:
        raise RuntimeError(f"registre rust-conformance illisible : {exc}") from exc
    paths = {entry[side] for entry in entries for side in SIDE_ORDER
             if isinstance(entry.get(side), str) and entry[side]}
    if not paths:
        raise RuntimeError(
            f"registre rust-conformance sans aucun chemin de carnet : {registry_dir}")
    return sorted(paths)


RUST_NOTEBOOK_GLOB = ":(glob)MyIA.AI.Notebooks/**/*-Rust.ipynb"


def tracked_rust_notebooks(repo_root: Path) -> list[str]:
    """Carnets `*-Rust.ipynb` SUIVIS par git, chemins POSIX relatifs a la racine.

    `git ls-files` et non un parcours du disque : un carnet non suivi (brouillon
    local, sortie de tapis non commitee) n'est pas un livrable et ne doit pas
    faire rougir la couverture. Repli `rglob` quand git est indisponible
    (archive exportee, `git` absent du PATH) : le repli mesure alors l'ARBRE,
    pas l'index, et l'annonce sur stderr pour que personne ne prenne ce compte
    pour celui de git.
    """
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "ls-files", "-z", "--", RUST_NOTEBOOK_GLOB],
            capture_output=True, check=True)
    except (OSError, subprocess.CalledProcessError) as exc:
        base = repo_root / "MyIA.AI.Notebooks"
        if not base.is_dir():
            raise RuntimeError(
                f"ni git ni {base} : la couverture n'a rien pu mesurer") from exc
        print(f"[couverture] git indisponible ({exc.__class__.__name__}) : repli "
              f"sur le parcours disque de {base} (les carnets non suivis compteront)",
              file=sys.stderr)
        return sorted(p.relative_to(repo_root).as_posix()
                      for p in base.rglob("*-Rust.ipynb"))
    return sorted(name for name in proc.stdout.decode("utf-8", "replace").split("\0")
                  if name)


def check_coverage(entries: list[dict], repo_root: Path) -> dict:
    """Carnets Rust suivis que le registre ne declare pas.

    Une entree declare un carnet par sa cle `rust:` ; les cles de jumeaux
    (`python:`, `csharp:`) ne couvrent rien -- c'est le carnet Rust qui est
    l'objet de l'organe. Un `rust:` qui designe un fichier absent n'est pas une
    couverture : `check_entry` le signale deja comme anomalie du triplet, et il
    est rendu a part (`orphan`) pour que le triplet suivi / declare / manquant
    se lise sans confondre une cle morte avec un carnet couvert.
    """
    declared = {entry["rust"] for entry in entries
                if isinstance(entry.get("rust"), str) and entry["rust"]}
    scanned = tracked_rust_notebooks(repo_root)
    if not scanned:
        # Un zero n'est pas une mesure. Ce depot compte des dizaines de carnets
        # Rust ; `git ls-files` muet veut dire glob, racine ou checkout
        # clairseme en panne, pas « registre complet ». Meme doctrine que le
        # reste du fichier : un instrument qui n'a rien vu rend 2, jamais 0.
        raise RuntimeError(
            f"couverture non mesurable : 0 carnet Rust suivi (glob "
            f"{RUST_NOTEBOOK_GLOB!r}, racine {str(repo_root)!r})")
    uncovered = [path for path in scanned if path not in declared]
    return {
        "rust_notebooks": len(scanned),
        "declared": len(declared),
        "orphan": sorted(declared.difference(scanned)),
        "uncovered": uncovered,
        "complete": not uncovered,
    }


def _values_match(left, right, tolerance: float,
                  case_insensitive: bool = False) -> bool:
    """Compare deux valeurs : numerique a la tolerance, sinon egalite stricte."""
    if isinstance(left, (int, float)) and isinstance(right, (int, float)):
        return abs(float(left) - float(right)) <= tolerance
    if case_insensitive:
        return str(left).strip().lower() == str(right).strip().lower()
    return str(left) == str(right)


# --- controle ----------------------------------------------------------------

def _check_unlocated_absence(side: str, entry: dict, reference: str,
                             ref_spec: dict, extracted: dict, outputs: dict) -> dict:
    """Cherche le seul motif de reference, sans supposer de correspondance."""
    if side not in outputs:
        reason = ("aucun carnet declare pour ce cote ; grandeur non localisee"
                  if not entry.get(side) else "carnet indisponible")
        return {"status": "unmeasured", "reason": reason}
    texts = [text for text in outputs[side].values() if text.strip()]
    if reference not in extracted or not texts:
        return {"status": "unmeasured", "reason": "reference ou sorties indisponibles"}
    pattern = ref_spec.get("pattern")
    try:
        found = any(re.search(pattern, text, re.DOTALL) for text in texts)
    except (re.error, TypeError) as exc:
        return {"status": "invalid", "reason": f"motif de reference invalide : {exc}"}
    if found:
        return {"status": "unmeasured", "reason":
                "motif de reference present ; cellule cible non localisee"}
    return {"status": "pattern_not_found", "reason":
            "motif de reference absent des sorties non vides ; autre forme possible"}


def _check_absence(side: str, spec: dict, entry: dict, reference: str,
                   ref_spec: dict, extracted: dict, outputs: dict,
                   tolerance: float, case_insensitive: bool) -> dict:
    """Verifie une declaration d'absence et rend son statut et son motif."""
    spec = dict(spec)
    if "cell" not in spec and "pattern" not in spec:
        return _check_unlocated_absence(side, entry, reference, ref_spec, extracted, outputs)
    selector_origin = "motif du cote"
    if "pattern" not in spec:
        spec["pattern"] = ref_spec.get("pattern")
        spec["transform"] = ref_spec.get("transform", "text")
        selector_origin = "motif de reference"
    cell, pattern = spec.get("cell"), spec["pattern"]
    transform = spec.get("transform", "text")
    if not isinstance(cell, int) or isinstance(cell, bool) or cell < 0:
        return {"status": "invalid", "reason": "cellule invalide ou non declaree"}
    if not isinstance(pattern, str) or not pattern:
        return {"status": "invalid", "reason": "motif invalide ou vide"}
    if transform not in ("digits", "float", "int", "text", "text_lf", "text_spaces", "labels"):
        return {"status": "invalid", "reason": f"transformation inconnue : {transform!r}"}
    try:
        re.compile(pattern)
    except re.error as exc:
        return {"status": "invalid", "reason": f"motif invalide : {exc}"}
    if side not in outputs or cell not in outputs[side]:
        return {"status": "invalid", "reason": "cote ou cellule declaree introuvable"}
    if not outputs[side][cell].strip():
        return {"status": "unmeasured", "reason": "cellule sans sortie"}
    if reference not in extracted:
        return {"status": "unmeasured", "reason": "reference illisible"}
    value, reason = extract_value(outputs[side], spec)
    if value is None and reason.startswith("motif absent"):
        return {"status": "confirmed", "reason": f"{reason} ({selector_origin})"}
    if value is None:
        return {"status": "invalid", "reason": reason}
    if _values_match(extracted[reference], value, tolerance, case_insensitive):
        return {"status": "contradicted", "reason":
                f"valeur presente et egale a {reference} : {value!r}"}
    return {"status": "confirmed", "reason":
            f"valeur differente de la reference ({selector_origin})"}


def check_measure(entry: dict, measure: dict, outputs: dict[str, dict[int, str]]
                  ) -> dict:
    """Controle une grandeur declaree sur tous ses cotes."""
    tolerance = float(measure.get("tolerance", 0.0))
    case_insensitive = bool(measure.get("case_insensitive"))
    sides = measure.get("sides") or {}
    reference_side = measure.get("reference") or next(
        (s for s in SIDE_ORDER if s in sides), None)
    extracted: dict[str, object] = {}
    absent: dict[str, str] = {}
    failures: list[str] = []
    absent_checks: dict[str, dict[str, str]] = {}

    for side in SIDE_ORDER:
        spec = sides.get(side)
        if spec is None:
            continue
        if spec.get("absent"):
            absent[side] = str(spec["absent"])
            continue
        value, reason = extract_value(outputs.get(side, {}), spec)
        if value is None:
            failures.append(f"{side}: {reason}")
            continue
        extracted[side] = value

    if reference_side is None or reference_side not in extracted:
        failures.append(
            f"cote de reference absent ou illisible : {reference_side!r}")
    else:
        reference = extracted[reference_side]
        for side, value in sorted(extracted.items()):
            if side == reference_side:
                continue
            if not _values_match(reference, value, tolerance, case_insensitive):
                failures.append(
                    f"{side} != {reference_side} : {value!r} vs {reference!r} "
                    f"(tolerance {tolerance})")

    for side in absent:
        result = _check_absence(side, sides[side], entry, reference_side,
                                sides.get(reference_side) or {}, extracted, outputs,
                                tolerance, case_insensitive)
        absent_checks[side] = result
        if result["status"] == "invalid":
            failures.append(f"{side}: selecteur ou extraction d'absence invalide : {result['reason']}")
        elif result["status"] == "contradicted":
            failures.append(f"{side}: absence dementie : {result['reason']}")

    return {
        "id": measure.get("id"),
        "description": measure.get("description", ""),
        "reference": reference_side,
        "tolerance": tolerance,
        "values": {k: (v if isinstance(v, (int, float)) else str(v))
                   for k, v in sorted(extracted.items())},
        "absent": absent,
        "absent_checks": absent_checks,
        "failures": failures,
        "status": "OK" if not failures else "DIVERGENCE",
    }


def check_entry(entry: dict, repo_root: Path) -> dict:
    """Controle un triplet : lecture des trois carnets, puis de ses grandeurs.

    Le cote `rust` est obligatoire (c'est l'objet de l'organe) ; les cotes
    `python` et `csharp` sont facultatifs -- une serie peut n'avoir qu'un
    jumeau Python, et une grandeur peut alors n'etre comparee qu'entre le
    Rust et le Python. Un cote declare dont le FICHIER manque est une
    anomalie ; un cote non declare n'en est pas une.
    """
    paths = {side: entry.get(side) for side in SIDE_ORDER}
    outputs: dict[str, dict[int, str]] = {}
    missing: list[str] = []
    if not paths.get("rust"):
        missing.append("rust: non declare (le cote Rust est obligatoire)")
    for side, rel in paths.items():
        if not rel:
            continue
        path = repo_root / rel
        if not path.exists():
            missing.append(f"{side}: fichier absent ({rel})")
            continue
        outputs[side] = read_notebook_outputs(path)

    measures = [check_measure(entry, measure, outputs)
                for measure in entry.get("measures") or []]
    findings = list(missing)
    findings += [f"mesure {m['id']} : {f}" for m in measures for f in m["failures"]]
    return {
        "name": entry.get("name"),
        "source": entry.get("_source"),
        "missing": missing,
        "measures": measures,
        "status": "OK" if not findings else "DIVERGENCE",
        "findings": findings,
    }


def run(registry_dir: Path, repo_root: Path,
        only: str | None = None, coverage: bool = False) -> tuple[int, dict]:
    """Controle complet du registre. Retourne (rc, rapport).

    **fail-CLOSED sur la selection.** Un `--entry` qui ne correspond a aucun
    triplet n'est PAS une conformite : c'est une demande non satisfaite. Une
    coquille dans le nom d'une entree (ou un renommage) donnerait sinon un
    vert muet -- l'organe aurait « controle » zero triplet et l'afficherait
    conforme. Meme principe pour un registre vide : un controle qui ne mesure
    rien ne peut pas rendre un vert.
    """
    if not registry_dir.is_dir():
        print(f"registre introuvable : {registry_dir}", file=sys.stderr)
        return 2, {"entries": []}
    entries = load_registry(registry_dir)
    if only:
        selection = [e for e in entries
                     if only in (e.get("name") or "") or only in e.get("_source", "")]
        if not selection:
            print(f"entree introuvable : --entry {only!r} ne correspond a aucun "
                  f"triplet du registre ({len(entries)} entree(s) declaree(s))",
                  file=sys.stderr)
            return 2, {"entries": [], "conformes": 0, "divergences": 0,
                       "error": f"entree introuvable : {only}"}
        entries = selection
    if not entries:
        print(f"registre vide : aucune entree declaree dans {registry_dir}",
              file=sys.stderr)
        return 2, {"entries": [], "conformes": 0, "divergences": 0,
                   "error": "registre vide"}
    results = [check_entry(entry, repo_root) for entry in entries]
    n_div = sum(1 for r in results if r["status"] != "OK")
    report = {"entries": results,
              "conformes": len(results) - n_div,
              "divergences": n_div}
    rc = 1 if n_div else 0
    if coverage:
        try:
            report["coverage"] = check_coverage(entries, repo_root)
        except RuntimeError as exc:
            # Fail-CLOSED sans traceback : une couverture NON MESURABLE n'est
            # pas une couverture complete. rc=2 dit « je n'ai rien pu mesurer »
            # -- ni le vert muet d'un garde desactive, ni le rouge forge d'un
            # plantage.
            report["error"] = f"couverture non mesurable : {exc}"
            print(f"couverture non mesurable : {exc}", file=sys.stderr)
            return 2, report
        if not report["coverage"]["complete"]:
            rc = 1
    return rc, report


def main(argv=None) -> int:
    # Windows hors CI : la sortie est un tuyau encode en cp1252, et une mesure
    # peut porter un caractere absent de cette page (l'ensemble vide d'un
    # domaine, un accent). Sans ce forcage, l'organe meurt sur son PROPRE
    # affichage et rend un rouge forge alors que la mesure etait bonne.
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if reconfigure is not None:
            reconfigure(encoding="utf-8", errors="replace")

    parser = argparse.ArgumentParser(
        description="Conformite differentielle des carnets Rust (Pli 3, #26510)")
    parser.add_argument("--registry", default=str(DEFAULT_REGISTRY),
                        help="repertoire du registre (defaut : rust_conformance.d)")
    parser.add_argument("--repo-root", default=str(Path(__file__).resolve().parents[2]),
                        help="racine du depot (les chemins du registre y sont relatifs)")
    parser.add_argument("--entry", default=None,
                        help="ne controler qu'un triplet (nom ou fichier)")
    parser.add_argument("--json", action="store_true",
                        help="sortie structuree (JSON)")
    parser.add_argument("--no-coverage", dest="coverage", action="store_false",
                        help="ne pas exiger que tout carnet *-Rust.ipynb suivi "
                             "soit declare par une entree")
    args = parser.parse_args(argv)

    # La couverture ne porte que sur le registre entier : un `--entry` borne a
    # un triplet n'a pas a rougir des trous des autres.
    coverage = args.coverage and args.entry is None
    rc, report = run(Path(args.registry), Path(args.repo_root), args.entry,
                     coverage=coverage)

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return rc

    for entry in report["entries"]:
        print(f"== {entry['name']} ({entry['source']})")
        for measure in entry["measures"]:
            values = ", ".join(f"{k}={v}" for k, v in measure["values"].items())
            absent = "".join(
                f" | absent {measure['absent_checks'][k]['status']}: {k} ({why}; "
                f"{measure['absent_checks'][k]['reason']})"
                for k, why in measure["absent"].items())
            print(f"   {measure['status']:<10} {measure['id']}: {values}{absent}")
            for failure in measure["failures"]:
                print(f"       -> {failure}")
        for finding in entry["missing"]:
            print(f"   ANOMALIE  {finding}")
    coverage_report = report.get("coverage")
    if coverage_report is not None:
        print(f"\nCouverture du registre : {coverage_report['rust_notebooks']} carnet(s) "
              f"Rust suivi(s), {coverage_report['declared']} declare(s), "
              f"{len(coverage_report['uncovered'])} non declare(s)")
        for path in coverage_report["uncovered"]:
            print(f"   NON DECLARE  {path}")
        for path in coverage_report["orphan"]:
            # Cle `rust:` qui ne designe aucun carnet suivi : elle ne couvre
            # rien et ne doit pas se lire comme un carnet declare.
            print(f"   CLE MORTE   {path}")
    if report.get("error"):
        print(f"\nERREUR  {report['error']}")
    print(f"\n{report['conformes']} conforme(s), {report['divergences']} divergence(s)")
    return rc


if __name__ == "__main__":
    sys.exit(main())
