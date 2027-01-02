#!/usr/bin/env python3
"""Rejeu independant d'un corpus Lean externe, sans lake (piliers nagi-quant, #35632).

Objet
-----
Un depot externe peut appliquer la FORME d'un standard de receipts (un
receipt par fichier, une commande `#print axioms` par declaration auditee)
sans en appliquer la MOITIE executable : pas de `lean-toolchain` epingle, pas
de `lakefile`, pas de CI, et un script de verification dont la ligne
« EXIT CODE: 0 » est une constante ecrite en dur plutot qu'une mesure.

Ce module rejoue un tel corpus ici et rend une preuve rejouable :

1. le toolchain est EPINGLE (fichier `lean-toolchain` ecrit dans le
   repertoire de sortie) et sa version est LUE puis VERIFIEE avant toute
   compilation -- un receipt produit avec un autre toolchain ne se rejoue pas ;
2. chaque fichier est compile seul (`lean <fichier>`), comme le fait le script
   amont, et le CODE DE SORTIE REEL est releve ;
3. la sortie de `#print axioms` est PARSEE par l'organe natif du depot
   (`scripts/lean/audit_nf185_axioms.py`), qui sait lire la liste d'axiomes
   etalee sur plusieurs lignes -- la forme que Lean produit quand la liste
   depasse la largeur d'ecriture, et que la majorite des piliers presentent ;
4. chaque commande `#print axioms` du source doit donner EXACTEMENT une
   declaration lue : une sortie tronquee ne passe pas sur un seul exit code ;
5. chaque declaration est confrontee a la liste blanche par NOM (les trois
   axiomes standard du noyau Lean 4) ;
6. le resultat est CONFRONTE aux receipts amont quand ils sont fournis :
   l'ecart est rapporte, pas ignore, et les receipts lus sont COMPTES -- un
   pilier sans receipt est nomme, parce qu'une confrontation qui n'a pas eu
   lieu ne se lit pas comme une absence d'ecart.

Sortie
------
Codes de retour :

- ``0`` : rejeu complet, aucun echec, aucun axiome hors liste blanche, et
  (si des receipts sont fournis) chaque pilier compare a son receipt sans
  ecart ;
- ``1`` : au moins un pilier a echoue -- code de sortie non nul, erreur de
  compilation, mention de `sorry`/`sorryAx`, declaration auditee non lue,
  ou axiome hors liste blanche ;
- ``2`` : lecture impossible (formal-dir absent, log manquant en mode
  ``--parse-only``, version de toolchain inattendue) : AUCUNE mesure n'a ete
  produite, ce qui n'est pas la meme chose qu'un rejet ;
- ``3`` : le rejeu est propre mais diverge des receipts amont -- l'ecart est
  dans la sortie et dans le JSON -- ou n'a pas pu les confronter :
  ``--receipts-dir`` est fourni et au moins un pilier n'a pas son receipt.

Usage
-----
    python scripts/research/nagi_quant_lean_replay.py \\
        --formal-dir <dossier des .lean> --out-dir <dossier de sortie> \\
        --receipts-dir <dossier des receipts amont> --json <fichier.json>

    # relire des logs deja produits, sans recompiler
    python scripts/research/nagi_quant_lean_replay.py \\
        --formal-dir <dossier> --out-dir <dossier> --parse-only --json <fichier.json>

Organe natif
------------
Le PARSAGE et la CLASSIFICATION des axiomes ne sont pas reimplementes ici :
ils viennent de `scripts/lean/audit_nf185_axioms.py` (meme parseur, meme
normalisation, meme politique d'ancres que le gate `proof-integrity`). Ce
module n'apporte que ce qui manque a l'amont : l'epinlage du toolchain, la
mesure des codes de sortie, la confrontation commande / declaration lue, et
la comparaison aux receipts.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import re
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Iterable, List, Optional, Sequence, Tuple

DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.37.1"
DEFAULT_TIMEOUT_S = 900

# L'organe natif du depot : parseur de `#print axioms`, classification des
# ancres (standard / native_decide / sorry), normalisation partagee avec le
# gate `proof-integrity`. On l'INVOQUE, on ne le reimplemente pas.
_LEAN_TOOLS = Path(__file__).resolve().parents[1] / "lean"
if str(_LEAN_TOOLS) not in sys.path:
    sys.path.insert(0, str(_LEAN_TOOLS))

from audit_nf185_axioms import (  # noqa: E402
    STANDARD_AXIOMS,
    audit_declarations,
    is_sorry,
    load_normalizer,
    parse_print_axioms,
)

PILLAR_RE = re.compile(r"^Pillar(\d+)")
PRINT_CMD_RE = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+\S+")
ERROR_RE = re.compile(r":\d+:\d+:\s+error:")
SORRY_RE = re.compile(r"\bsorryAx\b|declaration uses 'sorry'")
VERSION_RE = re.compile(r"Lean \(version (?P<version>[^,)]+),")


@dataclass
class PillarReport:
    """Mesures relevees sur un pilier."""

    pillar: str
    file: str
    exit_code: Optional[int] = None
    duration_s: Optional[float] = None
    timed_out: bool = False
    print_commands: int = 0
    audited: List[Tuple[str, List[str]]] = field(default_factory=list)
    errors: List[str] = field(default_factory=list)
    sorry_mentions: List[str] = field(default_factory=list)
    violations: List[str] = field(default_factory=list)
    receipt_only: List[str] = field(default_factory=list)
    replay_only: List[str] = field(default_factory=list)
    axiom_drift: List[str] = field(default_factory=list)
    receipt_compared: bool = False

    @property
    def axiom_free(self) -> int:
        return sum(1 for _, axioms in self.audited if not axioms)


def _to_text(value: object) -> str:
    """Normalise une sortie de processus en texte, fins de ligne comprises."""
    if value is None:
        return ""
    if isinstance(value, bytes):
        value = value.decode("utf-8", errors="replace")
    text = str(value)
    return text.replace("\r\n", "\n").replace("\r", "\n")


def count_print_commands(source: str) -> int:
    """Compte les commandes `#print axioms` d'un source, hors lignes de commentaire.

    C'est le nombre de declarations que le fichier INTEND auditer : le
    confronter au nombre de declarations lues detecte une sortie tronquee,
    ce qu'un code de sortie nul ne dit pas.
    """
    code_lines = [
        line for line in _to_text(source).split("\n") if not line.lstrip().startswith("--")
    ]
    return sum(1 for line in code_lines if PRINT_CMD_RE.match(line))


def find_pillars(formal_dir: Path) -> List[Tuple[int, Path]]:
    """Retourne les fichiers `Pillar<N>_*.lean` tries par N."""
    found: List[Tuple[int, Path]] = []
    for path in sorted(formal_dir.glob("Pillar*.lean")):
        match = PILLAR_RE.match(path.stem)
        if match:
            found.append((int(match.group(1)), path))
    return sorted(found, key=lambda item: item[0])


def expected_version(toolchain: str) -> str:
    """Rend la version attendue d'un chemin de toolchain (`...:v4.37.1` -> `4.37.1`)."""
    return toolchain.rsplit(":", 1)[-1].lstrip("v")


def toolchain_version(out_dir: Path, toolchain: str) -> str:
    """Ecrit le `lean-toolchain`, puis lit et verifie la version reellement utilisee.

    Fail-closed : une version differente de celle demandee est refusee. Un
    receipt produit avec un autre toolchain ne se rejoue pas, et compiler
    quand meme produirait un ecart sans cause nommee.
    """
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    result = subprocess.run(
        ["lean", "--version"],
        cwd=out_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    raw = _to_text(result.stdout) + _to_text(result.stderr)
    match = VERSION_RE.search(raw)
    if result.returncode != 0 or match is None:
        raise RuntimeError(
            f"version de toolchain illisible (rc={result.returncode}) : {raw.strip()[:200]}"
        )
    version = match.group("version").strip()
    wanted = expected_version(toolchain)
    if wanted not in version:
        raise RuntimeError(
            f"toolchain attendu {wanted}, version obtenue {version} -- rejeu refuse (fail-closed)"
        )
    return version


def analyse_output(
    report: PillarReport,
    output: str,
    allow: Sequence[str],
    normalize: Callable[[str], str],
) -> None:
    """Remplit le rapport a partir de la sortie de compilation.

    Le PARSAGE est celui de l'organe natif (`parse_print_axioms`), la
    CLASSIFICATION celui du meme organe (`audit_declarations`).
    """
    report.audited = parse_print_axioms(output)
    report.errors = [line.strip() for line in output.split("\n") if ERROR_RE.search(line)]
    report.sorry_mentions = [
        line.strip() for line in output.split("\n") if SORRY_RE.search(line)
    ]

    violations: List[str] = []
    if report.timed_out:
        violations.append("delai depasse")
    elif report.exit_code is not None and report.exit_code != 0:
        violations.append(f"code de sortie {report.exit_code}")
    if report.errors:
        violations.append(f"{len(report.errors)} erreur(s) de compilation")
    if report.sorry_mentions:
        violations.append(f"{len(report.sorry_mentions)} mention(s) de sorry")
    if len(report.audited) != report.print_commands:
        violations.append(
            f"{report.print_commands} commande(s) `#print axioms` dans le source, "
            f"{len(report.audited)} declaration(s) lue(s)"
        )

    allowed = {normalize(name) for name in allow}
    for entry in audit_declarations(report.audited, list(allow), normalize):
        name = str(entry["declaration"])
        if entry["sorryAx"]:
            violations.append(f"{name} : sorryAx")
        candidates = list(entry["other"]) + list(entry["native_decide_non_whitelistees"])
        outside = sorted({a for a in candidates if not is_sorry(a) and normalize(a) not in allowed})
        if outside:
            violations.append(f"{name} : axiome hors liste blanche {outside}")
    report.violations = violations


def compile_pillar(
    number: int,
    path: Path,
    out_dir: Path,
    allow: Sequence[str],
    normalize: Callable[[str], str],
    lean_bin: str = "lean",
    timeout_s: int = DEFAULT_TIMEOUT_S,
) -> PillarReport:
    """Compile un pilier et ecrit son log, son code de sortie et sa duree."""
    logs = out_dir / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    report = PillarReport(pillar=str(number), file=path.name)
    report.print_commands = count_print_commands(
        path.read_text(encoding="utf-8", errors="replace")
    )
    started = time.monotonic()
    try:
        result = subprocess.run(
            [lean_bin, str(path)],
            cwd=out_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired as expired:
        report.timed_out = True
        output = _to_text(expired.stdout) + _to_text(expired.stderr)
    else:
        report.exit_code = result.returncode
        output = _to_text(result.stdout) + _to_text(result.stderr)
    report.duration_s = round(time.monotonic() - started, 2)
    (logs / f"{path.stem}.log").write_text(output, encoding="utf-8")
    (logs / f"{path.stem}.rc").write_text(
        "timeout" if report.timed_out else str(report.exit_code), encoding="utf-8"
    )
    (logs / f"{path.stem}.secs").write_text(str(report.duration_s), encoding="utf-8")
    analyse_output(report, output, allow, normalize)
    return report


def read_pillar_logs(
    number: int,
    path: Path,
    out_dir: Path,
    allow: Sequence[str],
    normalize: Callable[[str], str],
) -> PillarReport:
    """Relit un pilier deja compile (mode `--parse-only`)."""
    logs = out_dir / "logs"
    log = logs / f"{path.stem}.log"
    if not log.exists():
        raise RuntimeError(f"log absent en mode --parse-only : {log}")
    report = PillarReport(pillar=str(number), file=path.name)
    report.print_commands = count_print_commands(
        path.read_text(encoding="utf-8", errors="replace")
    )
    rc_file = logs / f"{path.stem}.rc"
    if rc_file.exists():
        raw_rc = rc_file.read_text(encoding="utf-8").strip()
        if raw_rc == "timeout":
            report.timed_out = True
        elif raw_rc.lstrip("-").isdigit():
            report.exit_code = int(raw_rc)
    secs_file = logs / f"{path.stem}.secs"
    if secs_file.exists():
        try:
            report.duration_s = float(secs_file.read_text(encoding="utf-8").strip())
        except ValueError:
            report.duration_s = None
    output = log.read_text(encoding="utf-8", errors="replace")
    analyse_output(report, output, allow, normalize)
    return report


def compare_with_receipts(reports: Iterable[PillarReport], receipts_dir: Path) -> int:
    """Confronte chaque pilier a son receipt amont (noms et ensembles d'axiomes).

    Rend le nombre de receipts lus. Un pilier dont le receipt manque n'est pas
    compare : il garde `receipt_compared` a faux, et `missing_receipts` le
    nomme -- sinon un dossier vide ou mal ecrit se lirait comme « aucun ecart ».
    """
    compared = 0
    for report in reports:
        receipt = receipts_dir / f"Pillar{report.pillar}_receipt.txt"
        if not receipt.exists():
            continue
        theirs = dict(
            parse_print_axioms(receipt.read_text(encoding="utf-8", errors="replace"))
        )
        mine = dict(report.audited)
        report.receipt_only = sorted(set(theirs) - set(mine))
        report.replay_only = sorted(set(mine) - set(theirs))
        report.axiom_drift = sorted(
            name
            for name in set(mine) & set(theirs)
            if sorted(mine[name]) != sorted(theirs[name])
        )
        report.receipt_compared = True
        compared += 1
    return compared


def missing_receipts(reports: Iterable[PillarReport]) -> List[str]:
    """Piliers qui n'ont pas ete compares faute de receipt, par nom de pilier."""
    return [f"Pillar{report.pillar}" for report in reports if not report.receipt_compared]


def load_gate_normalizer() -> Callable[[str], str]:
    """Charge la normalisation du gate `proof-integrity` (organe natif)."""
    try:
        return load_normalizer()
    except SystemExit as error:  # l'organe natif sort par SystemExit s'il manque
        raise RuntimeError(f"normaliseur du gate introuvable : {error}") from error


def replay(
    formal_dir: Path,
    out_dir: Path,
    receipts_dir: Optional[Path],
    toolchain: str,
    allow: Sequence[str],
    jobs: int,
    parse_only: bool,
    timeout_s: int,
    corpus_ref: Optional[str],
) -> Tuple[List[PillarReport], dict]:
    """Rejoue (ou relit) le corpus et rend les rapports plus un resume."""
    pillars = find_pillars(formal_dir)
    if not pillars:
        raise RuntimeError(f"aucun pilier `Pillar<N>_*.lean` sous {formal_dir}")
    normalize = load_gate_normalizer()

    version = "inconnue"
    if parse_only:
        reports = [
            read_pillar_logs(number, path, out_dir, allow, normalize)
            for number, path in pillars
        ]
    else:
        version = toolchain_version(out_dir, toolchain)
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
            reports = list(
                pool.map(
                    lambda item: compile_pillar(
                        item[0], item[1], out_dir, allow, normalize, timeout_s=timeout_s
                    ),
                    pillars,
                )
            )

    receipts: Optional[dict] = None
    if receipts_dir is not None:
        compared = compare_with_receipts(reports, receipts_dir)
        receipts = {
            "compared": compared,
            "missing": missing_receipts(reports),
        }

    axiom_usage: dict[str, int] = {}
    for report in reports:
        for _, axioms in report.audited:
            for axiom in axioms:
                axiom_usage[axiom] = axiom_usage.get(axiom, 0) + 1

    summary = {
        "corpus_ref": corpus_ref,
        "toolchain": toolchain,
        "version": version,
        "normalizer": "lean_server.normalize_axiom_name",
        "parse_only": parse_only,
        "pillars": len(reports),
        "audited_declarations": sum(len(report.audited) for report in reports),
        "print_commands": sum(report.print_commands for report in reports),
        "axiom_free_declarations": sum(report.axiom_free for report in reports),
        "axiom_usage": dict(sorted(axiom_usage.items())),
        "axioms_standard": list(STANDARD_AXIOMS),
        "failed_pillars": {
            report.file: report.violations for report in reports if report.violations
        },
        "receipts": receipts,
        "receipt_drift": {
            report.pillar: {
                "replay_only": report.replay_only,
                "receipt_only": report.receipt_only,
                "axiom_drift": report.axiom_drift,
            }
            for report in reports
            if report.replay_only or report.receipt_only or report.axiom_drift
        },
        "per_pillar": {
            report.pillar: {
                "file": report.file,
                "exit_code": report.exit_code,
                "duration_s": report.duration_s,
                "print_commands": report.print_commands,
                "audited": len(report.audited),
                "axiom_free": report.axiom_free,
                "errors": len(report.errors),
                "sorry_mentions": len(report.sorry_mentions),
                "violations": report.violations,
            }
            for report in reports
        },
    }
    return reports, summary


def render(reports: Sequence[PillarReport], summary: dict) -> str:
    """Rend le tableau lisible du rejeu."""
    usage = summary["axiom_usage"]
    lines = [
        f"corpus     : {summary['corpus_ref'] or 'non renseigne'}",
        f"toolchain  : {summary['toolchain']} ({summary['version']})",
        f"piliers    : {summary['pillars']}   declarations auditees : "
        f"{summary['audited_declarations']} (commandes `#print axioms` : "
        f"{summary['print_commands']})   sans axiome : "
        f"{summary['axiom_free_declarations']}",
        "axiomes    : " + (", ".join(f"{n} {c}" for n, c in usage.items()) or "aucun"),
    ]
    receipts = summary.get("receipts")
    if receipts is None:
        lines.append("receipts   : aucun fourni -- aucune confrontation")
    else:
        lines.append(
            f"receipts   : {receipts['compared']} compare(s) sur {summary['pillars']} "
            f"pilier(s), {len(receipts['missing'])} absent(s)"
            + (" : " + ", ".join(receipts["missing"]) if receipts["missing"] else "")
        )
    lines += [
        "",
        f"{'P':>3}  {'fichier':<50} {'rc':>4} {'s':>6} {'cmd':>4} {'aud':>4} "
        f"{'libre':>6} {'err':>4} {'rec':>4}",
    ]
    for report in reports:
        receipt_cell = "-" if receipts is None else ("oui" if report.receipt_compared else "NON")
        lines.append(
            f"{report.pillar:>3}  {report.file:<50} "
            f"{str(report.exit_code):>4} {str(report.duration_s):>6} "
            f"{report.print_commands:>4} {len(report.audited):>4} "
            f"{report.axiom_free:>6} {len(report.errors):>4} {receipt_cell:>4}"
        )
    if summary["failed_pillars"]:
        lines.append("")
        lines.append("piliers en echec :")
        for name, reasons in summary["failed_pillars"].items():
            lines.append(f"  {name}")
            for reason in reasons:
                lines.append(f"    - {reason}")
    if summary["receipt_drift"]:
        lines.append("")
        lines.append("ecart avec les receipts amont :")
        for pillar, drift in summary["receipt_drift"].items():
            lines.append(
                f"  P{pillar}: +rejeu {len(drift['replay_only'])} "
                f"+amont {len(drift['receipt_only'])} "
                f"axiomes divergents {len(drift['axiom_drift'])}"
            )
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--formal-dir", required=True, type=Path)
    parser.add_argument("--out-dir", required=True, type=Path)
    parser.add_argument("--receipts-dir", type=Path, default=None)
    parser.add_argument("--toolchain", default=DEFAULT_TOOLCHAIN)
    parser.add_argument(
        "--allow-axiom",
        action="append",
        default=[],
        help="axiome supplementaire accepte, par NOM explicite (jamais de joker)",
    )
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_S)
    parser.add_argument("--parse-only", action="store_true")
    parser.add_argument("--corpus-ref", default=None, help="revision du corpus, pour la trace")
    parser.add_argument("--json", dest="json_path", type=Path, default=None)
    args = parser.parse_args(argv)

    allow = tuple(STANDARD_AXIOMS) + tuple(args.allow_axiom)
    try:
        reports, summary = replay(
            formal_dir=args.formal_dir,
            out_dir=args.out_dir,
            receipts_dir=args.receipts_dir,
            toolchain=args.toolchain,
            allow=allow,
            jobs=args.jobs,
            parse_only=args.parse_only,
            timeout_s=args.timeout,
            corpus_ref=args.corpus_ref,
        )
    except (OSError, RuntimeError) as error:
        print(f"REJEU IMPOSSIBLE : {error}", file=sys.stderr)
        return 2

    print(render(reports, summary))
    if args.json_path:
        args.json_path.parent.mkdir(parents=True, exist_ok=True)
        args.json_path.write_text(
            json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )

    if summary["failed_pillars"]:
        return 1
    receipts = summary.get("receipts")
    if summary["receipt_drift"] or (receipts is not None and receipts["missing"]):
        return 3
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
