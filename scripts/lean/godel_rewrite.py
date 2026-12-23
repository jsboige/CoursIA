#!/usr/bin/env python3
"""Godel rewrite — organe CI de reecriture mesuree sur `conway_lean` (See #16775).

Critere D2 de l'Epic Schmidhuber (#16775) : un mediateur qui, sur preuve
`lake build SUCCESS` ET `proof-integrity SUCCESS`, propose une reecriture
candidate ET produit une preuve Lean que la nouvelle version ameliore un
critere objectif mesurable. Pas de notebook : l'organe s'insere dans la
chaine CI (step opt-in du job matriciel `lean-build.yml`, cle
`godel-rewrite` de `ci_lakes.json`).

Ce que fait l'organe, dans l'ordre
----------------------------------
1. refuse si les deux preuves amont ne valent pas `success`
   (fail-closed : rien n'est propose sans elles) ;
2. mesure `distinct_code_sorry` du lac (`count_code_sorry.py --json`) ;
3. pour chaque candidat du catalogue (`CATALOGUE`), applique la
   substitution sur une copie en memoire des fichiers cibles (FR + jumeau
   `_en`), calcule la metrique declaree avant/apres, et genere un
   certificat Lean autonome (noyau pur, sans import) ecrit dans `--out-dir` :
     - theorie d'equivalence old/new par induction structurelle ;
     - la metrique declaree, encodee en jetons de la source reelle, et
       `theorem godel_rewrite_improves : cout_nouveau < cout_ancien` ;
4. fait accepter par Lean (via `scripts/lean/lean_exec.py`, seul lanceur
   autorise) le certificat puis la reecriture :
     - mode CI (`--apply`) : la reecriture est ecrite dans l'arbre
       (checkout jetable du job) puis `lake build` des modules cibles et de
       leurs dependants directs atteste l'acceptation ;
     - mode verification (`--lean-bin`, local) : le certificat et le module
       reecrit copie dans `--out-dir` sont compiles par le binaire Lean
       indique ; l'arbre n'est jamais modifie ;
     - mode lac sans `--apply` ni `--lean-bin` : copies compilees par
       `lake env lean`, l'arbre n'est pas modifie ;
5. re-compte `distinct_code_sorry` : une hausse = echec (le critere exige
   « sans augmenter sorry count ») ; en `--apply`, l'arbre est restaure ;
6. rend un rapport JSON sur stdout, verdict
   `IMPROVES` / `NO_IMPROVEMENT` / `TRADE-OFF` (ou `REFUSED`).

Metrique declaree du candidat `fractranStep-single-mul`
-------------------------------------------------------
« Nombre de multiplications (`*`) parcourues par l'evaluation d'un pas
accepte, `fracMulNat` deployee » : jetons `*` de la definition de
`fractranStep`, plus ceux du corps de chaque helper qu'elle nomme
(`fracMulNat` pour l'ancienne version, depliage d'un niveau). Ancienne
version : 2 (une multiplication dans `fracMulNat`, une dans le corps du
pas). Nouvelle version : 1 (le produit `n * f.num` est calcule une fois,
lie par `let`, puis partage entre le test de divisibilite et la division).
Le certificat porte, en plus, les listes de jetons effectivement mesurees
(`godelOldTokens`, `godelNewTokens`) : Lean recalcule les deux couts par
`decide` et valide l'inegalite stricte.

Codes de sortie
---------------
0  IMPROVES : au moins un candidat reecrit, accepte par Lean, strictement
   meilleur sur la metrique declaree, sans hausse du compte de sorry ;
1  FAILED : Lean refuse le certificat ou la reecriture, ou le compte de
   sorry augmente (l'arbre est restaure si `--apply`) ;
2  PRECONDITION : `--build-status` ou `--axiom-status` n'est pas `success`,
   ou options incompatibles ;
3  NO_REWRITE : aucun candidat applicable (ancre absente) ou aucun candidat
   n'ameliore la metrique.

Usage (CI, step opt-in de lean-build.yml) :

    python3 scripts/lean/godel_rewrite.py --lake conway \
        --build-status "${{ steps.build.outcome }}" \
        --axiom-status "${{ steps.axioms.outcome }}" \
        --apply --out-dir "$RUNNER_TEMP/godel-rewrite"

Usage (verification locale hors CI, WSL) :

    python3 scripts/lean/godel_rewrite.py --lake conway \
        --build-status success --axiom-status success \
        --lean-bin /root/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent
REPO_ROOT = LEAN_DIR.parents[1]
MANIFEST = LEAN_DIR / "ci_lakes.json"
SORRY_COUNTER = LEAN_DIR / "count_code_sorry.py"

# Timeouts (secondes) : le certificat est autonome (secondes), le build
# lake d'acceptation peut etre long (cache froid), reste borne.
CERT_TIMEOUT_S = 300
BUILD_TIMEOUT_S = 1800
SORRY_TIMEOUT_S = 600
HARNESS_MARGIN_S = 120

# --------------------------------------------------------------------------- #
# Catalogue des candidats
# --------------------------------------------------------------------------- #

_FRAC_MUL_NAT = """\
def fracMulNat (n : Nat) (f : Frac) : Bool :=
  n * f.num % f.den == 0
"""

_FRACTAN_STEP_OLD = """\
def fractranStep : List Frac → Nat → Option Nat
  | [], _ => none
  | f :: rest, n =>
    if fracMulNat n f then some (n * f.num / f.den)
    else fractranStep rest n
"""

_FRACTAN_STEP_NEW = """\
def fractranStep : List Frac → Nat → Option Nat
  | [], _ => none
  | f :: rest, n =>
    let m := n * f.num
    if m % f.den == 0 then some (m / f.den)
    else fractranStep rest n
"""

# Preuve d'equivalence old/new, validee sur Lean 4.33.0 (noyau pur) :
# l'ancien test `fracMulNat n f` est `n * f.num % f.den == 0`, le nouveau
# lie `m := n * f.num` ; les deux branches tombent sous `by_cases`.
_FRACTAN_STEP_PROOF = """\
theorem godel_fractranStep_equiv (prog : List Frac) (n : Nat) :
    GodelAfter.fractranStep prog n = GodelBefore.fractranStep prog n := by
  induction prog generalizing n with
  | nil => rfl
  | cons f rest ih =>
    have h1 : GodelAfter.fractranStep (f :: rest) n
        = (let m := n * f.num
           if m % f.den == 0 then some (m / f.den)
           else GodelAfter.fractranStep rest n) := rfl
    have h2 : GodelBefore.fractranStep (f :: rest) n
        = (if (n * f.num % f.den == 0) then some (n * f.num / f.den)
           else GodelBefore.fractranStep rest n) := rfl
    rw [h1, h2]
    dsimp only
    by_cases h : (n * f.num % f.den == 0) = true
    · simp [h]
    · simp [h]; exact ih n"""


@dataclass(frozen=True)
class Candidate:
    """Un candidat de reecriture : une substitution pure, reversible."""

    id: str
    title: str
    targets: tuple[str, ...]
    old: str
    new: str
    helpers: tuple[tuple[str, str], ...]
    proof: str
    build_modules: tuple[str, ...]
    metric_name: str
    metric_unit: str


CATALOGUE: tuple[Candidate, ...] = (
    Candidate(
        id="fractranStep-single-mul",
        title="fractranStep : un seul n * f.num par pas accepte (produit lie par let)",
        targets=("Conway/Fractran.lean", "Conway/Fractran_en.lean"),
        old=_FRACTAN_STEP_OLD,
        new=_FRACTAN_STEP_NEW,
        helpers=(("fracMulNat", _FRAC_MUL_NAT),),
        proof=_FRACTAN_STEP_PROOF,
        build_modules=(
            "Conway.Fractran",
            "Conway.Fractran_en",
            "Conway.FractranLemmas",
            "Conway.FractranLemmas_en",
        ),
        metric_name="mul-on-accepted-step",
        metric_unit=(
            "multiplications (*) parcourues par un pas accepte, fracMulNat deployee"
        ),
    ),
)


# --------------------------------------------------------------------------- #
# Metrique declaree
# --------------------------------------------------------------------------- #

_LINE_COMMENT_RE = re.compile(r"--[^\n]*")
_TOKEN_RE = re.compile(
    r":=|==|!=|<=|>=|::|⟨|⟩|→|←|[A-Za-z_][A-Za-z0-9_.']*|\d+|[^\sA-Za-z0-9_]"
)


class AnchorError(Exception):
    """L'ancre d'un candidat n'est pas trouvee exactement une fois."""


def lean_tokens(text: str) -> list[str]:
    """Jetons d'un fragment Lean : commentaires de ligne retires, espaces
    ignores. Base de la metrique declaree (comptage des `*`)."""
    cleaned = _LINE_COMMENT_RE.sub(" ", text)
    return _TOKEN_RE.findall(cleaned)


@dataclass(frozen=True)
class Evidence:
    """Jetons mesures et cout declare."""

    tokens: tuple[str, ...]
    cost: int


def measure(candidate: Candidate, snippet: str) -> Evidence:
    """Metrique declaree sur un snippet de definition source.

    Les jetons du snippet sont precedes de ceux des helpers qu'il nomme
    (depliage d'un niveau) : l'ancien `fractranStep` appelle `fracMulNat`,
    dont le corps porte une multiplication. Le cout est le nombre de jetons
    `*` de l'ensemble.
    """
    toks = lean_tokens(snippet)
    names = set(toks)
    deployed: list[str] = []
    for helper_name, helper_src in candidate.helpers:
        if helper_name in names:
            deployed.extend(lean_tokens(helper_src))
    all_tokens = deployed + toks
    return Evidence(tokens=tuple(all_tokens), cost=all_tokens.count("*"))


def verdict_for(deltas: list[int]) -> str:
    """Verdict pour une liste d'ecarts `nouveau - ancien` (negatif = mieux).

    IMPROVES si gain strict et aucune perte ; TRADE-OFF si gain et perte
    coexistent ; NO_IMPROVEMENT sinon.
    """
    gains = any(d < 0 for d in deltas)
    pertes = any(d > 0 for d in deltas)
    if gains and pertes:
        return "TRADE-OFF"
    if gains:
        return "IMPROVES"
    return "NO_IMPROVEMENT"


def aggregate_verdict(per_candidate: list[str]) -> str:
    """Verdict global d'une passe ou tous les candidats ont ete acceptes."""
    if any(v == "TRADE-OFF" for v in per_candidate):
        return "TRADE-OFF"
    if any(v == "IMPROVES" for v in per_candidate):
        return "IMPROVES"
    return "NO_IMPROVEMENT"


# --------------------------------------------------------------------------- #
# Substitution et certificat
# --------------------------------------------------------------------------- #

def substitute_once(text: str, old: str, new: str) -> str:
    """Remplace `old` par `new`, exige exactement une occurrence."""
    found = text.count(old)
    if found != 1:
        raise AnchorError(f"ancre trouvee {found} fois (attendu 1)")
    return text.replace(old, new, 1)


def _lean_string_literal(token: str) -> str:
    if '"' in token or "\\" in token or "\n" in token or "\r" in token:
        raise ValueError(f"jeton non encodable en litteral Lean : {token!r}")
    return '"' + token + '"'


def _tokens_literal(tokens: tuple[str, ...]) -> str:
    return "[" + ", ".join(_lean_string_literal(t) for t in tokens) + "]"


_CERT_TEMPLATE = """\
/- Certificat Godel rewrite — genere par scripts/lean/godel_rewrite.py (See #16775).
   Candidat : @CANDIDATE@ — @TITLE@
   Metrique declaree : @METRIC@ (@UNIT@).
   Ancien cout : @OLD_COST@ ; nouveau cout : @NEW_COST@ ; verdict : @VERDICT@.
   Artefact genere : ne pas editer a la main. -/

structure Frac where
  num : Nat
  den : Nat
  h : den > 0

namespace GodelBefore

@OLD_DEFS@

end GodelBefore

namespace GodelAfter

@NEW_DEFS@

end GodelAfter

@PROOF@

/- Jetons de la branche acceptee, mesures sur la source reelle du module.
   AVANT : definition d'origine, helper deploye. APRES : definition reecrite. -/
def godelOldTokens : List String := @OLD_TOKENS@

def godelNewTokens : List String := @NEW_TOKENS@

/-- Metrique declaree : nombre de multiplications (`*`) parcourues par
l'evaluation d'un pas accepte, helper deploye. -/
def godelMulCost (toks : List String) : Nat :=
  (toks.filter (· == "*")).length

theorem godel_old_cost : godelMulCost godelOldTokens = @OLD_COST@ := by decide
theorem godel_new_cost : godelMulCost godelNewTokens = @NEW_COST@ := by decide

theorem godel_rewrite_improves :
    godelMulCost godelNewTokens < godelMulCost godelOldTokens := by decide
"""


def build_certificate(candidate: Candidate, old_ev: Evidence, new_ev: Evidence,
                      verdict: str) -> str:
    """Texte Lean du certificat : equivalence + metrique + inegalite."""
    old_defs = "\n\n".join(src.rstrip("\n") for _, src in candidate.helpers)
    old_defs = old_defs + "\n\n" + candidate.old.rstrip("\n")
    new_defs = "\n\n".join(src.rstrip("\n") for _, src in candidate.helpers)
    new_defs = new_defs + "\n\n" + candidate.new.rstrip("\n")
    replacements = {
        "@CANDIDATE@": candidate.id,
        "@TITLE@": candidate.title,
        "@METRIC@": candidate.metric_name,
        "@UNIT@": candidate.metric_unit,
        "@OLD_COST@": str(old_ev.cost),
        "@NEW_COST@": str(new_ev.cost),
        "@VERDICT@": verdict,
        "@OLD_DEFS@": old_defs,
        "@NEW_DEFS@": new_defs,
        "@PROOF@": candidate.proof,
        "@OLD_TOKENS@": _tokens_literal(old_ev.tokens),
        "@NEW_TOKENS@": _tokens_literal(new_ev.tokens),
    }
    text = _CERT_TEMPLATE
    for key, value in replacements.items():
        text = text.replace(key, value)
    return text


# --------------------------------------------------------------------------- #
# Preconditions, manifeste, sorry
# --------------------------------------------------------------------------- #

def preconditions_met(build_status: str, axiom_status: str) -> bool:
    """Fail-closed : les deux preuves amont doivent valoir `success`."""
    return build_status == "success" and axiom_status == "success"


def resolve_lake(lake_name: str) -> tuple[Path, dict]:
    """Entree du manifeste (par `lake` ou `display-name`) et dossier du lac."""
    entries = json.loads(MANIFEST.read_text(encoding="utf-8"))
    if isinstance(entries, dict):
        entries = entries.get("lakes", [])
    for entry in entries:
        if lake_name in (entry.get("lake"), entry.get("display-name")):
            lake_dir = (REPO_ROOT / entry["project-path"]).resolve()
            return lake_dir, entry
    raise KeyError(f"lac inconnu du manifeste ci_lakes.json : {lake_name}")


def count_sorry(lake_dir: Path) -> int:
    """`distinct_code_sorry` du lac via l'instrument canonique."""
    proc = subprocess.run(
        [sys.executable, str(SORRY_COUNTER), "--json", "--lake", str(lake_dir)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=SORRY_TIMEOUT_S, check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"count_code_sorry rc={proc.returncode} : {proc.stderr.strip()[:300]}"
        )
    payload = json.loads(proc.stdout)
    lakes = payload.get("lakes", [])
    if len(lakes) != 1:
        raise RuntimeError(f"count_code_sorry : {len(lakes)} lac(s) mesure(s) au lieu de 1")
    return int(lakes[0]["distinct_code_sorry"])


# --------------------------------------------------------------------------- #
# Lanceur Lean (organe canonique lean_exec.py) et lecture des fichiers
# --------------------------------------------------------------------------- #

def _lean_exec_argv(payload: list[str], *, cwd: Path, timeout: float,
                    stdout_file: Path, stderr_file: Path,
                    budget: int = 1) -> list[str]:
    """Argv de l'organe canonique `lean_exec.py` : le payload lake/lean est
    remis AU POINT DE LA REMISE (budget, cap, POSIX/WSL), jamais execute
    directement ici."""
    organ = "lean_exec.py"
    return [
        sys.executable, str(LEAN_DIR / organ), "run",
        "--backend", "auto",
        "--timeout", str(timeout),
        "--budget", str(budget),
        "--caller", "godel_rewrite",
        "--cwd", str(cwd),
        "--stdout-file", str(stdout_file),
        "--stderr-file", str(stderr_file),
        "--json", "--",
    ] + list(payload)


@dataclass(frozen=True)
class LeanRun:
    ok: bool
    status: str
    exit_code: int | None
    stdout: str
    stderr: str


def run_lean(payload: list[str], *, cwd: Path, timeout: float) -> LeanRun:
    """Execute un payload Lean via lean_exec.py et rend son verdict."""
    with tempfile.TemporaryDirectory(prefix="godel-lean-") as tmp:
        out_file = Path(tmp) / "stdout.txt"
        err_file = Path(tmp) / "stderr.txt"
        cmd = _lean_exec_argv(payload, cwd=cwd, timeout=timeout,
                              stdout_file=out_file, stderr_file=err_file)
        try:
            proc = subprocess.run(
                cmd, capture_output=True, text=True, encoding="utf-8",
                errors="replace", timeout=timeout + HARNESS_MARGIN_S, check=False,
            )
        except subprocess.TimeoutExpired:
            return LeanRun(False, "harness_timeout", None, "",
                           "godel_rewrite: lean_exec a depasse son delai")
        stdout_text = out_file.read_text(encoding="utf-8", errors="replace") if out_file.exists() else ""
        stderr_text = err_file.read_text(encoding="utf-8", errors="replace") if err_file.exists() else ""
    try:
        record = json.loads(proc.stdout or "{}")
    except json.JSONDecodeError:
        record = {}
    status = str(record.get("status") or f"rc-{proc.returncode}")
    exit_code = record.get("child_exit_code")
    ok = (
        proc.returncode == 0
        and status == "ok"
        and exit_code == 0
        and not record.get("killed")
    )
    if not ok and not stderr_text:
        reason = record.get("reason")
        if reason:
            stderr_text = f"lean_exec reason={reason}"
    return LeanRun(ok, status, exit_code, stdout_text, stderr_text)


def _read_exact(path: Path) -> str:
    """Lecture sans normalisation de fins de ligne (restauration a l'octet)."""
    with path.open("r", encoding="utf-8", newline="") as handle:
        return handle.read()


def _write_exact(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="") as handle:
        handle.write(text)


# --------------------------------------------------------------------------- #
# Passe d'un candidat
# --------------------------------------------------------------------------- #

def evaluate_candidate(candidate: Candidate, lake_dir: Path, out_dir: Path,
                       apply_mode: bool, lean_bin: str | None,
                       sorry_before: int) -> dict:
    """Substitution, certificat, acceptance Lean, compte de sorry.

    Rend un dictionnaire de rapport ; ne leve pas pour un echec Lean : le
    verdict `FAILED` porte le detail.
    """
    result: dict = {
        "id": candidate.id,
        "title": candidate.title,
        "targets": list(candidate.targets),
        "metric": {
            "name": candidate.metric_name,
            "unit": candidate.metric_unit,
        },
        "verdict": "PENDING",
    }
    target_paths = [lake_dir / rel for rel in candidate.targets]
    missing = [str(p) for p in target_paths if not p.exists()]
    if missing:
        result["verdict"] = "FAILED"
        result["reason"] = f"cibles absentes : {missing}"
        return result

    originals = {p: _read_exact(p) for p in target_paths}
    rewritten: dict[Path, str] = {}
    try:
        for path in target_paths:
            rewritten[path] = substitute_once(originals[path], candidate.old, candidate.new)
    except AnchorError as exc:
        result["verdict"] = "NO_REWRITE"
        result["reason"] = f"ancre non applicable : {exc}"
        return result

    # Jumeaux : la reecriture doit etre identique dans tous les fichiers cibles.
    rewritten_snippets = {
        path: _extract_rewritten(rewritten[path], candidate)
        for path in target_paths
    }
    if len(set(rewritten_snippets.values())) != 1:
        result["verdict"] = "FAILED"
        result["reason"] = "reecriture divergente entre fichiers cibles"
        return result

    old_ev = measure(candidate, candidate.old)
    new_ev = measure(candidate, candidate.new)
    verdict = verdict_for([new_ev.cost - old_ev.cost])
    result["metric"].update({
        "old": old_ev.cost,
        "new": new_ev.cost,
        "old_tokens": len(old_ev.tokens),
        "new_tokens": len(new_ev.tokens),
    })
    result["verdict"] = verdict

    out_dir.mkdir(parents=True, exist_ok=True)
    cert_path = out_dir / f"GodelRewrite_{candidate.id}.lean"
    certificate = build_certificate(candidate, old_ev, new_ev, verdict)
    _write_exact(cert_path, certificate)
    result["certificate"] = str(cert_path)

    def lean_payload(path: Path) -> list[str]:
        if lean_bin:
            return [lean_bin, str(path)]
        return ["lake", "env", "lean", str(path)]

    # Mode `--lean-bin` : aucune racine de lac — le binaire est passe en
    # direct, sans resolution de backend lake (cwd hors du lac).
    cert_cwd = out_dir if lean_bin else lake_dir
    cert_run = run_lean(lean_payload(cert_path), cwd=cert_cwd, timeout=CERT_TIMEOUT_S)
    result["certificate_accepted"] = cert_run.ok
    if not cert_run.ok:
        result["verdict"] = "FAILED"
        result["reason"] = f"Lean refuse le certificat (status={cert_run.status})"
        result["lean_stderr"] = cert_run.stderr[-2000:]
        return result

    applied = False
    if apply_mode:
        try:
            for path in target_paths:
                _write_exact(path, rewritten[path])
            applied = True
            build_run = run_lean(
                ["lake", "build", *candidate.build_modules],
                cwd=lake_dir, timeout=BUILD_TIMEOUT_S,
            )
        finally:
            if not applied:
                for path, original in originals.items():
                    _write_exact(path, original)
        result["rewrite_accepted"] = build_run.ok
        if not build_run.ok:
            for path, original in originals.items():
                _write_exact(path, original)
            result["verdict"] = "FAILED"
            result["reason"] = f"lake build refuse la reecriture (status={build_run.status})"
            result["lean_stderr"] = build_run.stderr[-2000:]
            return result
    else:
        staged_dir = out_dir / "staged"
        staged_runs: list[LeanRun] = []
        for path in target_paths:
            staged = staged_dir / path.relative_to(lake_dir)
            _write_exact(staged, rewritten[path])
            staged_runs.append(run_lean(lean_payload(staged), cwd=staged_dir,
                                        timeout=CERT_TIMEOUT_S))
        result["rewrite_accepted"] = all(r.ok for r in staged_runs)
        if not result["rewrite_accepted"]:
            result["verdict"] = "FAILED"
            result["reason"] = "Lean refuse le module reecrit stage"
            result["lean_stderr"] = "\n".join(
                r.stderr[-1000:] for r in staged_runs if not r.ok
            )
            return result

    try:
        sorry_after = count_sorry(lake_dir)
    except Exception as exc:  # instrument en echec : fail-closed
        if applied:
            for path, original in originals.items():
                _write_exact(path, original)
        result["verdict"] = "FAILED"
        result["reason"] = f"comptage sorry impossible : {exc}"
        return result
    result["sorry_before"] = sorry_before
    result["sorry_after"] = sorry_after
    if sorry_after > sorry_before:
        if applied:
            for path, original in originals.items():
                _write_exact(path, original)
        result["verdict"] = "FAILED"
        result["reason"] = f"sorry augmente ({sorry_before} -> {sorry_after})"
        return result
    result["applied"] = applied
    return result


def _extract_rewritten(text: str, candidate: Candidate) -> str:
    """Snippet effectivement present dans le fichier reecrit (preuve que la
    reecriture inseree est celle mesuree et que l'ancre ancienne a disparu)."""
    if candidate.new not in text or candidate.old in text:
        raise AnchorError("reecriture absente du fichier cible")
    return candidate.new


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #

def _parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Godel rewrite — reecriture mesuree d'un lake Lean (See #16775).",
    )
    parser.add_argument("--lake", default="conway", help="nom de lac (manifeste ci_lakes.json)")
    parser.add_argument("--build-status", required=True,
                        help="outcome du step build amont (success attendu)")
    parser.add_argument("--axiom-status", required=True,
                        help="outcome du step proof-integrity amont (success attendu)")
    parser.add_argument("--apply", action="store_true",
                        help="ecrire la reecriture dans l'arbre + lake build (CI)")
    parser.add_argument("--out-dir", default=None,
                        help="dossier des artefacts (defaut : dossier temporaire)")
    parser.add_argument("--lean-bin", default=None,
                        help="binaire lean hors lake (mode verification locale)")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)
    report: dict = {
        "organ": "godel_rewrite",
        "issue": 16775,
        "lake": args.lake,
        "preconditions": {
            "build_status": args.build_status,
            "axiom_status": args.axiom_status,
        },
        "applied": False,
    }

    if not preconditions_met(args.build_status, args.axiom_status):
        report["verdict"] = "REFUSED"
        report["reason"] = "preconditions non remplies : build et proof-integrity doivent etre success"
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 2

    if args.apply and args.lean_bin:
        report["verdict"] = "REFUSED"
        report["reason"] = "--apply et --lean-bin sont incompatibles"
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 2

    try:
        lake_dir, _entry = resolve_lake(args.lake)
    except KeyError as exc:
        report["verdict"] = "REFUSED"
        report["reason"] = str(exc)
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 2
    if not lake_dir.is_dir():
        report["verdict"] = "REFUSED"
        report["reason"] = f"dossier du lac introuvable : {lake_dir}"
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 2
    report["lake_dir"] = str(lake_dir)

    if args.out_dir:
        out_dir = Path(args.out_dir).resolve()
    else:
        out_dir = Path(tempfile.mkdtemp(prefix="godel-rewrite-"))
    out_dir.mkdir(parents=True, exist_ok=True)
    report["out_dir"] = str(out_dir)

    try:
        sorry_before = count_sorry(lake_dir)
    except Exception as exc:
        report["verdict"] = "FAILED"
        report["reason"] = f"comptage sorry initial impossible : {exc}"
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 1
    report["sorry_before"] = sorry_before

    candidates_out: list[dict] = []
    for candidate in CATALOGUE:
        res = evaluate_candidate(candidate, lake_dir, out_dir, args.apply,
                                 args.lean_bin, sorry_before)
        candidates_out.append(res)
    report["candidates"] = candidates_out

    failed = [c for c in candidates_out if c["verdict"] == "FAILED"]
    if failed:
        report["verdict"] = "FAILED"
        report["reason"] = "; ".join(f"{c['id']}: {c.get('reason', '')}" for c in failed)
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 1

    actionable = [c for c in candidates_out if c["verdict"] in ("IMPROVES", "TRADE-OFF", "NO_IMPROVEMENT")]
    if not actionable:
        report["verdict"] = "NO_REWRITE"
        report["reason"] = "aucun candidat applicable (ancre absente)"
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 3

    report["verdict"] = aggregate_verdict([c["verdict"] for c in actionable])
    report["applied"] = any(c.get("applied") for c in candidates_out)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    if report["verdict"] == "IMPROVES":
        return 0
    return 3


if __name__ == "__main__":
    raise SystemExit(main())
