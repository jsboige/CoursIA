#!/usr/bin/env python3
"""Detect GameTheory C# sibling links that point to a Python twin while a C# twin exists.

Pourquoi cet outil existe
-------------------------
Le critère #28707 — « les liens de fratrie pointent vers le jumeau C# quand il
existe sur `main`, sinon vers le carnet Python — jamais vers un jumeau C# absent »
— n'était tenu que pour les rôles de navigation stricts (Précédent / Suivant /
Pilote), traités pour toute la série par la PR #30234. Sur les liens de fratrie
écrits **en prose** (intro, « Pour aller plus loin », « Carnets voisins »), la
série GameTheory C# renvoyait le lecteur vers la version Python de son carnet
frère alors que la version C# est disponible. Ce n'est pas un lien cassé : chaque
cible existe. C'est un défaut de cohérence de langue (#30244).

L'issue #30244 propose, en 3ᵉ option, « un organe de détection de la classe, sur
le modèle de check_notebook_nav_chain.py : le décompte devient rejouable en CI,
la correction reste manuelle. » C'est ce tool. Il **détecte** et **compte** ; il
n'écrit aucun notebook. La correction (lien par lien, avec jugement) est portée
par des PR de contenu, pas par ce garde.

Comment ça marche
-----------------
L'autorité est un **ref git** (`--ref`, défaut `HEAD`), JAMAIS un checkout de
travail sale — la méthode exacte prescrite par l'issue. Deux appels git :

    git ls-tree -r --name-only <ref> -- MyIA.AI.Notebooks/GameTheory/
    git grep -o -n -E '\\[[^]]*\\]\\(GameTheory-[^)]*\\.ipynb\\)' <ref> \\
        -- 'MyIA.AI.Notebooks/GameTheory/*-CSharp.ipynb'

Le premier donne l'inventaire des carnets (pour savoir si le jumeau C# d'une
cible existe) ; le second liste tous les liens de fratrie partant d'un carnet C#.
On applique ensuite, lien par lien, les quatre conditions du périmètre :

  1. la cible est un frère `-Python.ipynb` **du même dossier** (pas de `/`) ;
  2. le jumeau C# de la cible (`-Python` → `-CSharp`) **existe** sur le ref ;
  3. le libellé n'est **pas** un lien de langue (« Version … ») ;
  4. la cible n'est **pas** le propre jumeau Python du carnet source.

Un lien satisfaisant les quatre est un **finding** : le lecteur d'un jumeau C# y
est renvoyé vers la version Python d'un frère dont la version C# est disponible.
Le finding est clé sur le **tuplet** (carnet source, carnet cible, **libellé**) —
dédoublonné : le libellé fait partie de la clé car l'issue compte en **occurrences**
(« 205 liens ») ; un même (source, cible) portant deux libellés distincts compte
donc deux findings, et seuls les doublons byte-identiques s'effondrent, ce qui
garde la baseline stable.

Ce qui est volontairement hors périmètre
-----------------------------------------
- les liens vers des séries hors GameTheory (la regex ne capte que `GameTheory-`) ;
- les cibles **sans** jumeau C# : là, le critère #28707 veut **rester** sur le
  Python (pas de jumeau C# à pointer) ;
- les liens de langue et le propre jumeau Python (conditions 3-4) ;
- les liens **inter-dossier** (cible contenant un `/`) : la condition 1 impose un
  frère « du même dossier » — prescription littérale de l'issue #30244 et de sa
  commande `git grep` (arrêtée à `GameTheory-[^)]*\.ipynb`). Deux liens du corpus
  en relèvent (`16j-Screening-Loyer-Information-CSharp` → `17b-Asymmetric-
  Information-Python`, `22-Jeux-Stochastiques-Shapley-CSharp` → `17e-Bayesian-
  Persuasion-Python`) : de vrais liens de la classe, mais hors périmètre par
  conception ; les couvrir élargirait la condition 1 (suivi, pas cette PR).

Modes (convention check_notebook_nav_chain.py)
-----------------------------------------------
    python check_gametheory_cs_sibling_links.py --ref origin/main      # scan, exit 1 si findings
    python check_gametheory_cs_sibling_links.py --ref origin/main --baseline
                                                                       # ecrit le baseline
    python check_gametheory_cs_sibling_links.py --ref HEAD --check
                                                                       # exit 1 si NEW vs baseline
    ... --check --ref HEAD --diff-files pr_files.txt                   # NEW bloquants s'imputables au diff
    ... --json                                                         # sortie machine
    ... --quiet                                                        # sortie minimale (CI)

Le baseline enregistre les findings CONNUS (la dette admise au moment de la
capture, sur `origin/main`) ; seul un finding **nouveau** (absent du baseline)
rougit le `--check`. Corriger un lien existant le fait sortir du baseline
(« fixed », informatif) sans bloquer.

Exit codes
----------
    0 = aucun finding (ou mode --check : aucun NEW finding)
    1 = findings presents (ou NEW findings vs baseline)
    2 = erreur d'execution (ref introuvable, git en echec, inventaire vide)

Voir aussi
----------
- scripts/notebook_tools/check_notebook_nav_chain.py (le modèle : baseline +
  findings + --check, sur la chaine de navigation des series)
- #30244 (l'issue, methodes de mesure prescrites), #28707 (le critère de fratrie),
  #26070 (Marathon de parité II)
"""
import argparse
import datetime
import json
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
SERIES_REL = "MyIA.AI.Notebooks/GameTheory"

BASELINE_PATH = REPO_ROOT / "scripts" / "tests" / "baseline_gametheory_cs_sibling_links.json"

# Version de l'instrument, ecrite dans la provenance du baseline. A incrementer
# quand la FORME des findings change.
INSTRUMENT_VERSION = "2026-12-09.1"

# Regex ERE transmise a `git grep -E` : un lien markdown `[libelle](GameTheory-*.ipynb)`.
# C'est la commande exacte de la section « Mesure (rejouable) » de l'issue #30244.
GREP_PATTERN = r"\[[^]]*\]\(GameTheory-[^)]*\.ipynb\)"

# Reforme locale pour parser le match retourne par `git grep -o` :
#   [libelle](GameTheory-XXX.ipynb)
MATCH_RE = re.compile(r"\[([^\]]*)\]\((GameTheory-[^)]*\.ipynb)\)$")


def _git(ref: str, *args: str):
    """Runne une commande git dans le depot, depuis un ref.

    L'environnement est purge de `GIT_DIR` / `GIT_WORK_TREE` : un `git show`
    herite parfois d'un GIT_DIR ambiant qui ecrase le depot cible et renvoie une
    sortie VIDE (mesure c. — « faux vide git show subprocess »). Purger ces deux
    variables et fixer `cwd=REPO_ROOT` rend l'appel deterministe.

    Retourne (returncode, stdout) — stderr passe sur le stderr du process.
    """
    env = {k: v for k, v in os.environ.items() if k not in ("GIT_DIR", "GIT_WORK_TREE")}
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace", env=env,
    )
    return proc.returncode, proc.stdout


def _inventory(ref: str):
    """Ensemble des basenames des carnets de la serie sur le ref (pour le jumeau)."""
    rc, out = _git(ref, "ls-tree", "-r", "--name-only", ref, "--", SERIES_REL + "/")
    if rc != 0:
        raise SystemExit(f"error: git ls-tree <ref> en echec (rc={rc}) : {out.strip()}")
    return {p.split("/")[-1] for p in out.splitlines() if p.strip()}


def _sibling_matches(ref: str):
    """Tous les liens de fratrie partant d'un carnet C# de la serie, sur le ref.

    Retourne la liste brute des lignes `path:line:[libelle](cible)` (prefixe du
    ref deja retire). `git grep` renvoie rc=1 quand il n'y a AUCUN match : ce n'est
    pas une erreur, c'est un resultat vide.
    """
    rc, out = _git(ref, "grep", "-o", "-n", "-E", GREP_PATTERN, ref,
                   "--", f"{SERIES_REL}/*-CSharp.ipynb")
    if rc not in (0, 1):
        raise SystemExit(f"error: git grep <ref> en echec (rc={rc}) : {out.strip()}")
    lines = []
    prefix = ref + ":"
    for line in out.splitlines():
        if not line.strip():
            continue
        if line.startswith(prefix):
            line = line[len(prefix):]
        lines.append(line)
    return lines


def scan(ref: str):
    """Detecte les liens de fratrie C# → jumeau Python a corriger, sur le ref.

    Retourne (findings, stats) : `findings` est la liste de dicts dedoublonnes
    {kind, notebook, target} ; `stats` porte le compte d'occurrences brut et les
    exclusions (pour la transparence — aucune exclusion n'est silencieuse).
    """
    basenames = _inventory(ref)
    if not basenames:
        raise SystemExit(f"error: inventaire vide de {SERIES_REL} sur le ref {ref!r} "
                          f"(ref introuvable ? series vide ?)")

    findings = []
    seen = set()
    occ_total = 0
    dropped = Counter()

    for line in _sibling_matches(ref):
        path, _, rest = line.partition(":")
        _, _, match = rest.partition(":")
        m = MATCH_RE.match(match)
        if not m:
            dropped["unparsed_match"] += 1
            continue
        label, target = m.group(1), m.group(2)
        src_rel = path  # git ls-tree/grep pathspec => deja repo-relatif
        src_nb = path.split("/")[-1]

        occ_total += 1
        # 1. frere du meme dossier (pas de separateur de chemin dans la cible)
        if "/" in target:
            dropped["target_not_same_folder"] += 1
            continue
        # 2. la cible doit etre un jumeau Python
        if not target.endswith("-Python.ipynb"):
            dropped["target_not_python"] += 1
            continue
        # 3. le jumeau C# de la cible doit exister sur le ref
        cs_twin = target.replace("-Python.ipynb", "-CSharp.ipynb")
        if cs_twin not in basenames:
            dropped["no_csharp_twin"] += 1
            continue
        # 4a. pas un lien de langue (« Version … »)
        if "version" in label.lower():
            dropped["version_label"] += 1
            continue
        # 4b. pas le propre jumeau Python du carnet source
        if target == src_nb.replace("-CSharp.ipynb", "-Python.ipynb"):
            dropped["own_twin"] += 1
            continue

        target_rel = f"{SERIES_REL}/{target}"
        # Cle sur (source, cible, libelle) : chaque lien VISIBLE est distinct
        # (l'issue compte en occurrences, « 205 liens ») ; seuls les doublons
        # byte-identiques s'effondrent, ce qui garde la baseline stable.
        key = (src_rel, target_rel, label)
        if key in seen:
            continue
        seen.add(key)
        findings.append({"kind": "cs_sibling_to_python_twin",
                         "notebook": src_rel, "target": target_rel, "label": label})

    findings.sort(key=lambda f: (f["notebook"], f["target"]))
    stats = {"occurrences": occ_total, "pairs": len(findings), "dropped": dict(dropped)}
    return findings, stats


def _finding_keys(findings):
    """Cles de baseline : (kind, notebook, target, label) — un lien visible."""
    return {(f["kind"], f["notebook"], f["target"], f.get("label", "")) for f in findings}


def _provenance(ref: str) -> dict:
    """Provenance du ref mesure : sha resolue + horodatage UTC.

    L'autorite etant un ref COMMITTE (pas un arbre de travail), il n'y a pas de
    notion de « dirty » a controler : on enregistre simplement de quel ref le
    baseline a ete derive, pour le tracer.
    """
    rc, out = _git(ref, "rev-parse", ref)
    ref_sha = out.strip() if rc == 0 else ""
    rc2, om = _git("origin/main", "rev-parse", "origin/main")
    origin_main = om.strip() if rc2 == 0 else ""
    return {
        "instrument": INSTRUMENT_VERSION,
        "ref": ref,
        "ref_sha": ref_sha,
        "origin_main": origin_main,
        "written_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }


def _write_baseline(findings, ref: str, path: Path = BASELINE_PATH):
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "provenance": _provenance(ref),
        "findings": sorted(findings, key=lambda f: (f["kind"], f["notebook"], f["target"])),
    }
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
        f.write("\n")
    return path


def _load_baseline():
    if not BASELINE_PATH.is_file():
        return set(), None
    try:
        with open(BASELINE_PATH, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, json.JSONDecodeError):
        return set(), None
    return _finding_keys(data.get("findings", [])), data.get("provenance")


def _load_diff_files(path: str):
    try:
        with open(path, encoding="utf-8") as f:
            return {l.strip() for l in f if l.strip()}
    except OSError:
        return set()


def _changed_since(base: str):
    rc, out = _git(base, "diff", "--name-only", f"{base}...HEAD")
    if rc != 0:
        print(f"WARN: git diff {base}...HEAD en echec, diff inconnu (fail-closed).",
              file=sys.stderr)
        return set()
    return {l.strip() for l in out.splitlines() if l.strip()}


def _imputable_to_diff(key, diff):
    """Un NEW finding est imputable a la PR si le carnet source OU la cible sont
    dans le diff. Diff vide = fail-closed : tout NEW bloque."""
    _, notebook, target, _label = key
    if not diff:
        return True
    return notebook in diff or target in diff


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="Detecte les liens de fratrie C# de la serie GameTheory qui "
                    "pointent vers un jumeau Python alors que le jumeau C# existe (#30244).")
    parser.add_argument("--ref", default="HEAD",
                        help="Ref git a mesurer (defaut HEAD). Baseline : origin/main.")
    parser.add_argument("--baseline", action="store_true",
                        help="Ecrit le baseline (snapshot des findings du ref).")
    parser.add_argument("--check", action="store_true",
                        help="Compare au baseline ; exit 1 si NEW finding.")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--diff-files", metavar="FILE", dest="diff_files",
                       help="Avec --check : fichier des chemins changes par la PR "
                            "(un par ligne). Seuls les NEW imputables au diff bloquent.")
    scope.add_argument("--diff-base", metavar="REF", dest="diff_base",
                       help="Avec --check : diff calcule ici (git diff REF...HEAD).")
    parser.add_argument("--json", action="store_true", help="Sortie JSON machine.")
    parser.add_argument("--quiet", action="store_true", help="Sortie minimale (CI).")
    args = parser.parse_args(argv)

    findings, stats = scan(args.ref)

    if args.baseline:
        path = _write_baseline(findings, args.ref)
        prov = _provenance(args.ref)
        print(f"baseline ecrit: {path.relative_to(REPO_ROOT)} "
              f"({len(findings)} finding(s), {stats['occurrences']} occurrence(s), ref {args.ref})")
        print(f"  provenance: ref={args.ref} sha={prov['ref_sha'] or '?'} "
              f"origin/main={prov['origin_main'] or '?'}")
        return 0

    if args.check:
        known, prov = _load_baseline()
        if not known and prov is None:
            print(f"WARN: baseline absent ({BASELINE_PATH.relative_to(REPO_ROOT)}) ; "
                  f"tout finding est traite comme NEW.", file=sys.stderr)
        current = _finding_keys(findings)
        new = sorted(current - known)
        fixed = sorted(known - current)
        if args.diff_files or args.diff_base:
            diff = (_load_diff_files(args.diff_files) if args.diff_files
                    else _changed_since(args.diff_base))
            blocking = [k for k in new if _imputable_to_diff(k, diff)]
            warning = [k for k in new if not _imputable_to_diff(k, diff)]
            if warning and not args.quiet:
                print(f"WARN: {len(warning)} NEW finding(s) hors diff (non bloquants):")
                for kind, notebook, target, label in warning:
                    print(f"  [{kind}] {notebook} -> {target}  «{label}»")
            new = blocking
        if new:
            if not args.quiet:
                print(f"FAIL: {len(new)} NEW finding(s) vs baseline"
                      + (" (imputables au diff)" if args.diff_files or args.diff_base else "")
                      + ":")
                for kind, notebook, target, label in new:
                    print(f"  [{kind}] {notebook} -> {target}  «{label}»")
            return 1
        if not args.quiet:
            print(f"OK: 0 NEW finding vs baseline "
                  f"({len(current)} connus, {len(fixed)} resolu(s) depuis le baseline).")
        return 0

    # Mode scan (defaut)
    if args.json:
        json.dump({"ref": args.ref, "total_findings": len(findings), "stats": stats,
                   "findings": findings}, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
    elif not args.quiet:
        by_nb = Counter(f["notebook"] for f in findings)
        print(f"ref {args.ref} : {len(findings)} lien(s) de fratrie C# → jumeau Python "
              f"a corriger, sur {len(by_nb)} carnet(s) "
              f"({stats['occurrences']} occurrence(s) brut).")
        if not findings:
            print("OK : aucun lien de la classe.")
        for notebook, count in by_nb.most_common():
            print(f"  {count:3d}  {notebook}")
        if stats["dropped"]:
            detail = ", ".join(f"{n} {k}" for k, n in sorted(stats["dropped"].items()))
            print(f"(exclusions: {detail})")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
