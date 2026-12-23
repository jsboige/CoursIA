#!/usr/bin/env python3
"""Reproduire des demonstrations MORPH depuis un checkout Git piné.

MORPH (`nllerpark/MORPH`, BSD-3-Clause) est un compilateur de proof-sketchs
Python vers Lean 4, suivi d'un décompilateur déterministe. Ce lanceur clone le
dépôt au commit épinglé, construit ses modules Lean, exécute les commandes
réelles (`compile`, `verify`, `decompile`, `roundtrip`) et n'émet qu'un
agrégat **falsifiable** : chaque champ du rapport est un fait mesurable,
vérifiable indépendamment des autres.

Le checkout, les journaux et les artefacts restent **hors Git** (dossier
scratch `.tmp/` du dépôt). Aucune sortie n'est fabriquée : une absence est
signalée comme absence, jamais présentée comme un compte nul.

Usage :
    python scripts/notebook_tools/morph_reproduction.py prepare
    python scripts/notebook_tools/morph_reproduction.py check
    python scripts/notebook_tools/morph_reproduction.py run
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import subprocess
import sys
from typing import Any

REPO_URL = "https://github.com/nllerpark/MORPH.git"
PIN = "b9a4f44055598431c87953fa69edf35ad45aa1d2"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
UPSTREAM_VERSION = "0.8.0"


def _portable_path(path: pathlib.Path) -> str:
    """Return a repository-relative path, or a non-identifying external label."""
    try:
        return path.resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return f"<external:{path.name}>"


def _portable_text(value: str) -> str:
    """Remove machine-specific checkout roots from text emitted to notebooks."""
    for path in sorted((WORK, ARTIFACTS), key=lambda item: len(str(item)), reverse=True):
        replacement = _portable_path(path)
        escaped_path = json.dumps(str(path))[1:-1]
        value = value.replace(escaped_path + "\\\\", replacement + "/")
        value = value.replace(escaped_path, replacement)
        value = value.replace(str(path) + os.sep, replacement + "/")
        value = value.replace(path.as_posix() + "/", replacement + "/")
        value = value.replace(str(path), replacement)
        value = value.replace(path.as_posix(), replacement)
    return value


def _portable_value(value: Any) -> Any:
    """Sanitize path-bearing strings recursively while preserving report shape."""
    if isinstance(value, str):
        return _portable_text(value)
    if isinstance(value, list):
        return [_portable_value(item) for item in value]
    if isinstance(value, dict):
        return {key: _portable_value(item) for key, item in value.items()}
    return value


# Racine de travail : le dossier `.tmp/` du depot, et NON le repertoire
# courant du notebook (le carnet est appele depuis le dossier de sa serie,
# donc le clone atterrirait dans l'arbre des sources) ni le dossier de ce
# script (le clone pèserait 68 Mo dans `scripts/`, qui est suivi par Git).
# Le scratch est resolu en remontant l'arborescence jusqu'a `.git`.
def _repo_root() -> pathlib.Path:
    here = pathlib.Path(__file__).resolve()
    for candidate in here.parents:
        if (candidate / ".git").exists() or (candidate / "pytest.ini").is_file():
            return candidate
    return here.parents[2]


REPO_ROOT = _repo_root()
SCRATCH = REPO_ROOT / ".tmp"
WORK = pathlib.Path(
    os.environ.get("MORPH_WORK_DIR", str(SCRATCH / "morph-upstream"))
).resolve()
ARTIFACTS = pathlib.Path(
    os.environ.get("MORPH_ARTIFACT_DIR", str(SCRATCH / "morph-artifacts"))
).resolve()

# Exemple canonique du dépôt amont, rejoué tel quel.
EXAMPLE_REL = "examples/forward/am_gm_python.py"
EXAMPLE_THEOREM = "am_gm_two_vars"


def run(
    cmd: list[str], cwd: pathlib.Path | None = None, timeout: int = 180
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=cwd,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        timeout=timeout,
        check=False,
    )


def require_ok(proc: subprocess.CompletedProcess[str], label: str) -> None:
    if proc.returncode:
        raise RuntimeError(
            f"{label}: rc={proc.returncode}\n"
            f"{proc.stdout[-4000:]}\n{proc.stderr[-4000:]}"
        )


def scratch_dir(name: str) -> pathlib.Path:
    """Repertoire de travail HORS du clone MORPH (le clone doit rester propre)."""
    target = ARTIFACTS / name
    target.mkdir(parents=True, exist_ok=True)
    return target


def prepare() -> pathlib.Path:
    """Clone (si besoin) le dépôt au commit épinglé, ou refuse un checkout alien."""
    if WORK.exists():
        if not (WORK / ".git").exists():
            raise RuntimeError(f"refus: {WORK} existe sans dépôt Git")
        origin = run(["git", "remote", "get-url", "origin"], WORK)
        require_ok(origin, "lecture origin")
        if origin.stdout.strip() != REPO_URL:
            raise RuntimeError("refus: origine inattendue")
        status = run(["git", "status", "--porcelain"], WORK)
        require_ok(status, "lecture status")
        if status.stdout.strip():
            raise RuntimeError("refus: checkout MORPH sale")
    else:
        WORK.parent.mkdir(parents=True, exist_ok=True)
        require_ok(run(["git", "clone", "--no-checkout", REPO_URL, str(WORK)]), "clone MORPH")
    require_ok(run(["git", "checkout", "--detach", PIN], WORK), "checkout du pin")
    rev = run(["git", "rev-parse", "HEAD"], WORK)
    require_ok(rev, "lecture HEAD")
    if rev.stdout.strip() != PIN:
        raise RuntimeError("refus: HEAD ne correspond pas au pin")
    return WORK


def execute(
    label: str, cmd: list[str], cwd: pathlib.Path, timeout: int = 180
) -> dict:
    """Execute une commande réelle et conserve ses sorties comme artefacts."""
    proc = run(cmd, cwd, timeout)
    ARTIFACTS.mkdir(parents=True, exist_ok=True)
    (ARTIFACTS / f"{label}.stdout.txt").write_text(proc.stdout, encoding="utf-8")
    (ARTIFACTS / f"{label}.stderr.txt").write_text(proc.stderr, encoding="utf-8")
    record = {
        "label": label,
        "argv": cmd,
        "returncode": proc.returncode,
        "stdout_sha256": hashlib.sha256(proc.stdout.encode()).hexdigest(),
        "stderr_sha256": hashlib.sha256(proc.stderr.encode()).hexdigest(),
        "stdout_tail": proc.stdout[-6000:],
        "stderr_tail": proc.stderr[-2000:],
    }
    # Le stdout complet est conserve dans le record : un rapport JSON peut
    # depasser la fenetre `stdout_tail` et doit rester relisible.
    record["stdout_full"] = proc.stdout
    return record


def verification_summary(stdout: str) -> dict[str, object]:
    """Exposer le statut de vérification sans publier le rapport complet."""
    try:
        payload = json.loads(stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError("verify n'a produit aucun rapport JSON lisible") from exc
    if not isinstance(payload, dict):
        raise RuntimeError("verify n'a pas produit un objet JSON")
    return {
        "status": payload.get("status"),
        "trust_stages": payload.get("trust_stages"),
    }


def cmd_prepare(repo: pathlib.Path, report: dict) -> None:
    """Construit les modules Lean du dépôt épinglé."""
    build = run(["lake", "build", "Morphed"], repo, 1200)
    ARTIFACTS.mkdir(parents=True, exist_ok=True)
    (ARTIFACTS / "lake-build.log").write_text(
        build.stdout + build.stderr, encoding="utf-8"
    )
    report["build"] = {
        "returncode": build.returncode,
        "tail": (build.stdout + build.stderr)[-5000:],
    }
    if build.returncode:
        raise RuntimeError("lake build Morphed a échoué; voir lake-build.log")


def cmd_check(repo: pathlib.Path, report: dict) -> None:
    """Relit la preuve de build deja produite, sans le rejouer."""
    log = ARTIFACTS / "lake-build.log"
    report["build_log_present"] = log.is_file()
    report["build_success"] = (
        report["build_log_present"]
        and "Build completed successfully" in log.read_text(encoding="utf-8", errors="replace")
    )
    if not report["build_success"]:
        raise RuntimeError("preuve lake build absente ou non réussie; lancer prepare")


def cmd_run(repo: pathlib.Path, report: dict) -> None:
    """Rejoue les quatre commandes MORPH sur l'exemple AM-GM du dépôt."""
    proof = repo / EXAMPLE_REL
    if not proof.is_file():
        raise RuntimeError(f"exemple absent au pin : {EXAMPLE_REL}")
    ARTIFACTS.mkdir(parents=True, exist_ok=True)
    generated = ARTIFACTS / "am_gm.lean"
    verified = ARTIFACTS / "am_gm_verified.lean"
    diagnostics = ARTIFACTS / "am_gm_verify_diag.json"

    report["compile"] = execute(
        "compile",
        [sys.executable, "morph", "compile", str(proof), "--out", str(generated)],
        repo,
    )
    if report["compile"]["returncode"]:
        raise RuntimeError("compile a échoué")

    report["verify"] = execute(
        "verify",
        [
            sys.executable,
            "morph",
            "verify",
            str(proof),
            "--out",
            str(verified),
            "--diagnostics-out",
            str(diagnostics),
            "--json",
        ],
        repo,
        240,
    )
    if report["verify"]["returncode"]:
        raise RuntimeError("verify a échoué")
    report["verify"]["summary"] = verification_summary(
        report["verify"]["stdout_full"]
    )

    report["decompile"] = execute(
        "decompile",
        [
            sys.executable,
            "morph",
            "decompile",
            str(generated),
            "--level",
            "audit",
            "--format",
            "markdown",
            "--out",
            str(ARTIFACTS / "am_gm_audit.md"),
        ],
        repo,
        180,
    )
    if report["decompile"]["returncode"]:
        raise RuntimeError("decompile a échoué")

    # `roundtrip` sort avec 1 quand le cycle n'est PAS entierement verifie :
    # le code de retour porte le VERDICT semantique, pas un echec d'outil.
    # On exige donc un rapport JSON lisible, et on note le verdict tel quel.
    report["roundtrip"] = execute(
        "roundtrip",
        [
            sys.executable,
            "morph",
            "roundtrip",
            str(generated),
            "--theorem",
            EXAMPLE_THEOREM,
            "--json",
        ],
        repo,
        180,
    )
    roundtrip_payload = None
    try:
        roundtrip_payload = json.loads(report["roundtrip"]["stdout_full"])
    except (json.JSONDecodeError, TypeError):
        roundtrip_payload = None
    if roundtrip_payload is None:
        raise RuntimeError("roundtrip n'a produit aucun rapport JSON lisible")
    entry = roundtrip_payload[0] if isinstance(roundtrip_payload, list) else roundtrip_payload
    trust = entry.get("trust", {})
    report["roundtrip"]["trust"] = trust
    report["roundtrip"]["verdict"] = {
        "returncode": report["roundtrip"]["returncode"],
        "highest_status": trust.get("highest_status"),
        "lean_kernel_verified": trust.get("lean_kernel_verified"),
        "clean_axioms": trust.get("clean_axioms"),
        "round_trip_verified": trust.get("round_trip_verified"),
        "exposition_semantically_certified": trust.get(
            "exposition_semantically_certified"
        ),
        "unresolved_obligations": trust.get("unresolved_obligations", []),
    }

    report["diagnostics"] = json.loads(diagnostics.read_text(encoding="utf-8"))

    # Le clone doit rester un arbre propre : aucune sonde ne doit y laisser de trace.
    leftover = run(["git", "status", "--porcelain"], repo)
    require_ok(leftover, "lecture status")
    report["clone_clean"] = not leftover.stdout.strip()
    if not report["clone_clean"]:
        raise RuntimeError(
            f"clone MORPH sali par les sondes : {leftover.stdout.strip()[:400]}"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Reproduire les demonstrations MORPH (compile, verify, decompile, "
            "roundtrip) depuis un checkout Git piné, et n'émettre qu'un "
            "agrégat falsifiable."
        )
    )
    parser.add_argument(
        "action",
        choices=["prepare", "check", "run"],
        nargs="?",
        default="check",
        help=(
            "prepare : clone au pin et construit les modules Lean ; "
            "check : relit la preuve de build ; "
            "run : rejoue les quatre commandes MORPH."
        ),
    )
    args = parser.parse_args(argv)

    try:
        repo = prepare()
        report: dict = {
            "pin": PIN,
            "observed_head": PIN,
            "toolchain": TOOLCHAIN,
            "upstream_version": UPSTREAM_VERSION,
            "repo": _portable_path(repo),
            "artifact_dir": _portable_path(ARTIFACTS),
        }
        if args.action == "prepare":
            cmd_prepare(repo, report)
        elif args.action == "check":
            cmd_check(repo, report)
        else:
            cmd_run(repo, report)

        # Le stdout complet n'est pas publie : il est deja conserve dans les
        # fichiers d'artefacts, et le record le garde pour l'analyse en memoire.
        printable = _portable_value(json.loads(json.dumps(report)))
        for record in printable.values():
            if isinstance(record, dict):
                record.pop("stdout_full", None)
        print(json.dumps(printable, ensure_ascii=False, indent=2))
        return 0
    except Exception as exc:  # noqa: BLE001 - le rapport porte l'echec
        print(
            json.dumps(
                {
                    "ok": False,
                    "error": _portable_text(str(exc)),
                    "pin": PIN,
                    "repo": _portable_path(WORK),
                    "artifact_dir": _portable_path(ARTIFACTS),
                },
                ensure_ascii=False,
                indent=2,
            )
        )
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
