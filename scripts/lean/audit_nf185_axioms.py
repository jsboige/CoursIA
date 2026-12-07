#!/usr/bin/env python3
"""Audit de l'artefact NF185/PA epingle : empreinte + inventaire d'axiomes.

Pourquoi cet organe existe
---------------------------

La Greffe D (issue #27537, jalon 2) doit consommer un artefact amont epingle
-- le paquet Lean `jpointcalibration` publie par `wlad-svennik/notes` -- sans
le vendoriser (contrainte 1 de l'issue : aucune licence detectee au niveau du
depot amont). Cet organe rend mesurable ce qui est mesurable SANS Lean :

1. l'**integrite** de l'artefact : le SHA-256 de l'archive telechargee au
   commit epingle est compare a la somme publiee par l'amont lui-meme
   (`nf-bb185/pa/SHA256SUMS`) ;
2. l'**inventaire d'axiomes** enregistre par l'amont (`theorem-axioms.txt` et
   `pa/AXIOMS.txt`), rejoue declaration par declaration ;
3. la **confrontation** de cet inventaire a l'allow-list nommee de la famille
   (`scripts/lean/allow_axioms_nf185.txt`), avec exactement la meme
   normalisation que le gate `proof-integrity` (`normalize_axiom_name`).

Ce que cet organe ne prouve PAS
--------------------------------

Il ne prouve pas que le rapport d'axiomes de l'amont est *fidele* : cela
exige de compiler le paquet amont et de redemander `#print axioms` a Lean
(volet « lac consommateur » du jalon 2). Il ne prouve pas non plus la
correction du theoreme. Ce qu'il prouve : l'artefact telecharge est *celui*
que l'amont a publie (empreinte), son rapport est *coherent avec lui-meme*
(comptes annonces = ancres listees), et il est *confrontable* a notre
politique d'ancres. Un rapport d'axiomes recopie n'est pas une preuve
d'axiomes : l'ecart entre ce que l'amont ecrit et ce que Lean repond reste
a mesurer par un build.

Zero vendoring : rien n'est ecrit dans le depot. Tout est telecharge au pin
(URL de commit, immuable) dans un cache hors depot (`--cache-dir`).

Usage
-----

    # Rapport complet (texte), sortie en code 1 si l'artefact n'est pas conforme
    python scripts/lean/audit_nf185_axioms.py

    # Rapport machine
    python scripts/lean/audit_nf185_axioms.py --json

    # Rejeu sur un cache deja rempli (aucun reseau)
    python scripts/lean/audit_nf185_axioms.py --offline --cache-dir <dir>

Codes de sortie
----------------

    0 : conforme (empreinte verifiee, inventaire coherent, ancres du
        perimetre whitelistees, aucun sorryAx)
    1 : non-conformite (empreinte fausse, compte incoherent, ancre
        native_decide non whitelistee, sorryAx present)
    2 : erreur d'outil (reseau indisponible, fichier amont absent, pin
        inconnu) -- jamais un verdict de conformite
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]

# --- Epinglage de l'artefact amont -----------------------------------------
# Le pin est un commit : l'URL brute correspondante est immuable. Une
# revision non epinglee serait un artefact qui bouge sous les pieds du carnet.
UPSTREAM_REPO = "wlad-svennik/notes"
UPSTREAM_REV = "604f0f54fd564de283a92776e3c874ed9b529f9c"

# Rapports d'axiomes enregistres par l'amont.
REPORT_THEOREM = "nf-bb185/theorem-axioms.txt"   # sortie de `#print axioms`
REPORT_PA = "nf-bb185/pa/AXIOMS.txt"              # inventaire par declaration
# Archive du paquet Lean amont + sommes publiees par l'amont.
ARCHIVE = "nf-bb185/pa/NF185_PA_verification.tar.xz"
SUMS_FILE = "nf-bb185/pa/SHA256SUMS"

# Allow-list de la famille (noms nommes, aucun joker).
ALLOW_FILE = "scripts/lean/allow_axioms_nf185.txt"

# Les trois axiomes standard que la allow-list de base couvre deja.
STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")

# Perimetre : le rapport `theorem-axioms.txt` porte la famille NF185 (le
# theoreme non borne vise par le jalon 2). Le rapport `pa/AXIOMS.txt` porte
# le transfert PA 192 -> 185 et ses 65 ancres FrozenSite : hors perimetre du
# jalon 2, il est RAPPORTE (chiffres exacts) mais ne gate pas. Le dire
# plutot que le taire : une liste blanche qui passe en force est une liste
# blanche qui ne veut plus rien dire.
SCOPE_THEOREM = "theorem-axioms.txt"
SCOPE_REPORTED = "AXIOMS.txt"


def load_normalizer():
    """Charge `normalize_axiom_name` du serveur Lean (une seule copie).

    Le gate `proof-integrity` compare les ancres avec cette normalisation
    (docs/lean/lean-anchor-naming.md). Un audit qui normaliserait
    autrement accepterait ou refuserait differemment le meme nom : la
    copie locale serait un second standard. On importe donc le fichier
    directement (comme le fait `lean_server.py` pour `lean_utils`), jamais
    via un `import` de package.
    """
    import importlib.util

    path = REPO_ROOT / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "agent_tests" / "lean_server.py"
    spec = importlib.util.spec_from_file_location("_lean_server_audit", path)
    if spec is None or spec.loader is None:  # pragma: no cover - garde
        raise SystemExit(f"lean_server.py introuvable : {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.normalize_axiom_name


def load_allow_parser():
    """Charge `parse_allow` (scripts/lean/allow_list.py) -- l'organe du gate."""
    import importlib.util

    path = REPO_ROOT / "scripts" / "lean" / "allow_list.py"
    spec = importlib.util.spec_from_file_location("_allow_list_audit", path)
    if spec is None or spec.loader is None:  # pragma: no cover - garde
        raise SystemExit(f"allow_list.py introuvable : {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.parse_allow


# --- Telechargement epingle -------------------------------------------------

def raw_url(repo: str, rev: str, path: str) -> str:
    return f"https://raw.githubusercontent.com/{repo}/{rev}/{path}"


def fetch_pinned(repo: str, rev: str, path: str, cache_dir: Optional[Path],
                 offline: bool) -> bytes:
    """Retourne le contenu du fichier au commit epingle (cache si possible)."""
    if cache_dir is not None:
        cache_dir.mkdir(parents=True, exist_ok=True)
        cached = cache_dir / (path.replace("/", "__") + f".{rev}")
        if cached.is_file():
            return cached.read_bytes()
        if offline:
            raise FileNotFoundError(f"cache absent pour {path} et mode --offline")
        data = _download(raw_url(repo, rev, path))
        cached.write_bytes(data)
        return data
    if offline:
        raise FileNotFoundError(f"mode --offline sans cache : {path}")
    return _download(raw_url(repo, rev, path))


def _download(url: str) -> bytes:
    try:
        with urllib.request.urlopen(url, timeout=60) as response:
            return response.read()
    except urllib.error.URLError as exc:
        raise SystemExit(f"echec de telechargement {url} : {exc}") from exc


# --- Lecture des sommes publiees -------------------------------------------

def parse_sha256sums(text: str) -> Dict[str, str]:
    """Parse un fichier `SHA256SUMS` : {nom relatif: sha256}."""
    sums: Dict[str, str] = {}
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            continue
        digest, name = parts[0].strip(), parts[1].strip().lstrip("*")
        sums[name] = digest.lower()
    return sums


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# --- Lecture des rapports d'axiomes ----------------------------------------

def parse_print_axioms(text: str) -> List[Tuple[str, List[str]]]:
    """Parse la sortie de `#print axioms` : ('Nom' depends on axioms: [..]).

    Format : une declaration par bloc, la liste pouvant s'etaler sur
    plusieurs lignes, la virgule fermant le crochet. La premiere ligne
    porte deja le premier element de la liste apres `[` : le perdre
    sous-countrait l'inventaire d'un axiome.
    """
    entries: List[Tuple[str, List[str]]] = []
    current_name: Optional[str] = None
    current: List[str] = []
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("'"):
            if current_name is not None:
                entries.append((current_name, current))
            match = re.match(r"^'(?P<name>[^']+)'", line)
            current_name = match.group("name") if match else line.strip("'")
            current = []
            body = ""
            if "depends on axioms:" in line:
                body = line.split("depends on axioms:", 1)[1].strip()
            closed = False
            if body.startswith("["):
                body = body[1:].strip()
            if body.endswith("]"):
                body = body[:-1].strip()
                closed = True
            for part in body.split(","):
                part = part.strip()
                if part:
                    current.append(part)
            if closed:
                entries.append((current_name, current))
                current_name = None
                current = []
            continue
        if current_name is not None:
            body = line.rstrip(",").strip()
            closed = body.endswith("]")
            if body.startswith("["):
                body = body[1:].strip()
            if closed:
                body = body[:-1].strip()
            if body:
                current.append(body)
            if closed:
                entries.append((current_name, current))
                current_name = None
                current = []
    if current_name is not None:
        entries.append((current_name, current))
    return entries


def parse_axioms_txt(text: str) -> List[Dict[str, object]]:
    """Parse l'inventaire `AXIOMS.txt` : une declaration par bloc.

    Bloc :
        NomDeclaration
            NN total, MM beyond propext, Classical.choice and Quot.sound
            NomAxiome
            ...

    Le nom de declaration est moins indente que ses ancres : c'est
    l'indentation qui delimite le bloc, pas le contenu (un nom d'ancre
    ressemble a un nom de declaration).
    """
    blocks: List[Dict[str, object]] = []
    lines = text.splitlines()
    index = 0
    count_re = re.compile(r"(?P<total>\d+)\s+total,\s*(?P<beyond>\d+)\s+beyond")
    while index < len(lines):
        raw = lines[index]
        line = raw.strip()
        index += 1
        if not line or line.startswith(("Lean ", "Public ", "Machine", "Axioms reported")):
            continue
        if count_re.search(line):
            # ligne de compte sans son nom de declaration : on l'ignore
            continue
        indent = len(raw) - len(raw.lstrip())
        name = line
        axioms: List[str] = []
        total: Optional[int] = None
        beyond: Optional[int] = None
        while index < len(lines):
            nxt = lines[index]
            stripped = nxt.strip()
            if not stripped:
                index += 1
                continue
            if len(nxt) - len(nxt.lstrip()) <= indent:
                break  # declaration suivante
            index += 1
            match = count_re.search(stripped)
            if match:
                total = int(match.group("total"))
                beyond = int(match.group("beyond"))
                continue
            # Une ancre peut porter la decoration finale que Lean imprime
            # (U+271D) : le nom est conserve tel quel, c'est la comparaison
            # qui normalise (normalize_axiom_name).
            if re.match(r"^[A-Za-z_][\w.'!?]*✝?$", stripped):
                axioms.append(stripped)
        if total is None or beyond is None:
            continue
        blocks.append({
            "declaration": name,
            "total": total,
            "beyond": beyond,
            "axioms": axioms,
        })
    return blocks


# --- Classification et confrontation ---------------------------------------

def is_standard(name: str) -> bool:
    return name.strip() in STANDARD_AXIOMS


def is_native_decide(name: str) -> bool:
    """Reduction par code compile (`native_decide`) -- classe interdite chez nous."""
    return "native_decide" in name


def is_kernel_decide(name: str) -> bool:
    """Reduction par le noyau (`decide`) -- meme nature, classe distincte.

    `decide` et `native_decide` sont deux reducteurs de meme nature : le
    premier evalue par le noyau, le second par du code compile. Notre
    politique nomme `native_decide.*` comme classe interdite ; nommer
    aussi la famille `decide` evite qu'un lecteur croie les ancres
    `FrozenSite` (`decide.ax_1_1`) hors de toute famille de reduction.
    """
    return "decide.ax_1_1" in name and "native_decide" not in name


def is_sorry(name: str) -> bool:
    return "sorryAx" in name


def audit_declarations(entries: List[Tuple[str, List[str]]], allow: List[str],
                       normalize) -> List[Dict[str, object]]:
    """Confronte chaque declaration a l'allow-list (perimetre = gate)."""
    allowed = {normalize(name) for name in allow}
    report: List[Dict[str, object]] = []
    for name, axioms in entries:
        standard = [a for a in axioms if is_standard(a)]
        native = [a for a in axioms if is_native_decide(a)]
        other = [a for a in axioms if not is_standard(a) and not is_native_decide(a)]
        sorry = [a for a in axioms if is_sorry(a)]
        not_allowed = [a for a in native if normalize(a) not in allowed]
        report.append({
            "declaration": name,
            "total": len(axioms),
            "standard": standard,
            "native_decide": native,
            "other": other,
            "sorryAx": sorry,
            "native_decide_non_whitelistees": not_allowed,
        })
    return report


def audit_reported_blocks(blocks: List[Dict[str, object]]) -> List[Dict[str, object]]:
    """Coherence interne de l'inventaire `AXIOMS.txt` (rapporte, non gate)."""
    report: List[Dict[str, object]] = []
    for block in blocks:
        axioms = list(block["axioms"])  # type: ignore[arg-type]
        non_standard = [a for a in axioms if not is_standard(a)]
        standard_listed = [a for a in axioms if is_standard(a)]
        beyond = int(block["beyond"])  # type: ignore[arg-type]
        total = int(block["total"])  # type: ignore[arg-type]
        incoherent = []
        if len(non_standard) != beyond:
            incoherent.append(
                f"annonce {beyond} axiomes hors standard, liste en compte {len(non_standard)}")
        if total - beyond != len(STANDARD_AXIOMS):
            incoherent.append(
                f"total {total} - beyond {beyond} != {len(STANDARD_AXIOMS)} axiomes standard")
        unknown_standard = [a for a in standard_listed if a not in STANDARD_AXIOMS]
        if unknown_standard:
            incoherent.append(f"axiome standard inconnu : {unknown_standard}")
        report.append({
            "declaration": block["declaration"],
            "total": total,
            "beyond": beyond,
            "listed": len(axioms),
            "standard_listed": standard_listed,
            "non_standard_listed": len(non_standard),
            "native_decide_listed": len([a for a in non_standard if is_native_decide(a)]),
            "decide_listed": len([a for a in non_standard if is_kernel_decide(a)]),
            "sorryAx": [a for a in axioms if is_sorry(a)],
            "incoherent": incoherent,
        })
    return report


# --- Rapport ----------------------------------------------------------------

def build_report(repo: str, rev: str, cache_dir: Optional[Path], offline: bool,
                 allow_path: Path) -> Dict[str, object]:
    normalize = load_normalizer()
    parse_allow = load_allow_parser()
    # Chemin absolu : parse_allow resout un chemin absolu tel quel (os.path.isabs).
    allow = parse_allow(f"@{allow_path.as_posix()}", REPO_ROOT)

    theorem_text = fetch_pinned(repo, rev, REPORT_THEOREM, cache_dir, offline).decode("utf-8")
    pa_text = fetch_pinned(repo, rev, REPORT_PA, cache_dir, offline).decode("utf-8")
    sums_text = fetch_pinned(repo, rev, SUMS_FILE, cache_dir, offline).decode("utf-8")
    archive_bytes = fetch_pinned(repo, rev, ARCHIVE, cache_dir, offline)

    sums = parse_sha256sums(sums_text)
    archive_name = ARCHIVE.rsplit("/", 1)[-1]
    published = sums.get(archive_name)
    computed = sha256_bytes(archive_bytes)
    digest_ok = bool(published) and published == computed

    theorem_entries = parse_print_axioms(theorem_text)
    theorem_audit = audit_declarations(theorem_entries, allow, normalize)
    blocks = parse_axioms_txt(pa_text)
    reported = audit_reported_blocks(blocks)

    perimeter_problems: List[str] = []
    if not digest_ok:
        perimeter_problems.append(
            f"empreinte de l'archive : publiee {published} != calculee {computed}")
    for entry in theorem_audit:
        for axiom in entry["sorryAx"]:  # type: ignore[index]
            perimeter_problems.append(f"sorryAx present : {axiom}")
        for axiom in entry["native_decide_non_whitelistees"]:  # type: ignore[index]
            perimeter_problems.append(f"ancre native_decide non whitelistee : {axiom}")
    reported_problems: List[str] = []
    for entry in reported:
        for problem in entry["incoherent"]:  # type: ignore[index]
            reported_problems.append(f"{entry['declaration']} : {problem}")  # type: ignore[index]
        for axiom in entry["sorryAx"]:  # type: ignore[index]
            reported_problems.append(f"{entry['declaration']} : sorryAx present : {axiom}")

    return {
        "upstream": {"repo": repo, "rev": rev},
        "allow_file": allow_path.as_posix(),
        "allow_count": len(allow),
        "archive": {
            "path": ARCHIVE,
            "bytes": len(archive_bytes),
            "published_sha256": published,
            "computed_sha256": computed,
            "digest_ok": digest_ok,
        },
        "perimetre": {
            "source": REPORT_THEOREM,
            "declarations": theorem_audit,
            "problems": perimeter_problems,
        },
        "rapporte_hors_perimetre": {
            "source": REPORT_PA,
            "declarations": reported,
            "problems": reported_problems,
        },
        "conforme": not perimeter_problems,
    }


def render_text(report: Dict[str, object]) -> str:
    lines: List[str] = []
    upstream = report["upstream"]  # type: ignore[index]
    archive = report["archive"]  # type: ignore[index]
    lines.append("=== Audit de l'artefact NF185/PA epingle (Greffe D, #27537) ===")
    lines.append(f"Amont      : {upstream['repo']} @ {upstream['rev']}")  # type: ignore[index]
    lines.append(f"Archive    : {archive['path']} ({archive['bytes']} octets)")  # type: ignore[index]
    lines.append(f"SHA-256    : publie {archive['published_sha256']}")  # type: ignore[index]
    lines.append(f"             calcule {archive['computed_sha256']}")
    lines.append(f"Empreinte  : {'CONFORME' if archive['digest_ok'] else 'ECART'}")
    lines.append(f"Allow-list : {report['allow_file']} ({report['allow_count']} ancres)")  # type: ignore[index]
    lines.append("")
    lines.append("--- Perimetre (jalon 2) : rapport #print axioms ---")
    perimetre = report["perimetre"]  # type: ignore[index]
    for entry in perimetre["declarations"]:  # type: ignore[index]
        lines.append(f"  {entry['declaration']}")
        lines.append(f"    total {entry['total']} | standard {len(entry['standard'])} | "
                     f"native_decide {len(entry['native_decide'])}")
        for axiom in entry["native_decide"]:
            lines.append(f"      [nd] {axiom}")
        for axiom in entry["native_decide_non_whitelistees"]:
            lines.append(f"      [NON WHITELISTEE] {axiom}")
    for problem in perimetre["problems"]:
        lines.append(f"  PROBLEME : {problem}")
    lines.append("")
    lines.append("--- Rapporte hors perimetre (non gate) : inventaire PA ---")
    hors = report["rapporte_hors_perimetre"]  # type: ignore[index]
    for entry in hors["declarations"]:
        lines.append(f"  {entry['declaration']} : total {entry['total']}, "
                     f"beyond {entry['beyond']}, listes {entry['listed']} "
                     f"(dont {entry['native_decide_listed']} native_decide, "
                     f"{entry['decide_listed']} decide)")
        for problem in entry["incoherent"]:
            lines.append(f"    INCOHERENT : {problem}")
    for problem in hors["problems"]:
        lines.append(f"  PROBLEME (rapporte) : {problem}")
    lines.append("")
    lines.append(f"VERDICT : {'CONFORME' if report['conforme'] else 'NON CONFORME'}")
    return "\n".join(lines)


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", default=UPSTREAM_REPO)
    parser.add_argument("--rev", default=UPSTREAM_REV)
    parser.add_argument("--allow", default=str(REPO_ROOT / ALLOW_FILE))
    parser.add_argument("--cache-dir", default=None)
    parser.add_argument("--offline", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    cache_dir = Path(args.cache_dir) if args.cache_dir else None
    allow_path = Path(args.allow)
    if not allow_path.is_absolute():
        allow_path = REPO_ROOT / allow_path

    try:
        report = build_report(args.repo, args.rev, cache_dir, args.offline, allow_path)
    except FileNotFoundError as exc:
        print(f"ERREUR OUTIL : {exc}", file=sys.stderr)
        return 2
    except SystemExit as exc:  # parse_allow fail-closed / reseau
        print(f"ERREUR OUTIL : {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(render_text(report))
    return 0 if report["conforme"] else 1


if __name__ == "__main__":
    sys.exit(main())
