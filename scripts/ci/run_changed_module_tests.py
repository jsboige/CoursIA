#!/usr/bin/env python3
"""Garde leger : les tests qui importent les modules modifies par la PR.

Mission de prevention #35131 (sous-grain de #25510). Le 27/12, #35110 a
modifie `scripts/lean/attest_local_build.py` sans mettre a jour ses temoins :
la PR est passee verte, la jambe `Scripts Tests (CPU)` etant sautee sur les
PR en mode lot (`CI_HEAVY_IN_LOT`). Le rouge est tombe sur `main` (huit tests
de `scripts/tests/test_attest_local_build_pivots.py`, repares par #35147).

Ce garde-ci rejoue sur la PR les SEULS fichiers de test lies aux modules
modifies. La selection n'est pas reecrite : elle vient de l'organe natif
`scripts/ci/select_tests.py` (P2 de #25510), dont on garde les regles de
LIEN -- `R2-convention` (test_X.py / X_test.py), `R3-reference` (le test cite
le module : chemin, nom de fichier, dote ou tige) et `R5-suite-locale` (un
fichier non-test pose dans un dossier de tests). Les regles `R4` /
`R4-bis` (tests qui parcourent une arborescence, selectionnes quel que soit
le diff -- 105 fichiers pour un seul module mesure le 27/12), `R6-conftest`
et `R7-lecteur-carnets` sont ECARTEES : elles ne disent rien du module
modifie, la suite lourde les couvre. Les fichiers de test que la PR modifie
elle-meme sont ajoutes tels quels.

Perimetre : fichiers modifies par la PR (le garde est selectionne par ses
`paths` sur la voie rapide : `scripts/**` et les fichiers de test du depot).
Trois familles entrent dans la selection :

- les **modules** Python modifies (hors tests, hors `conftest.py`) : leurs
  tests lies par une regle de LIEN ;
- les **fichiers de donnees** modifies (`.yaml`, `.yml`, `.json`, `.toml`,
  `.ini`, `.cfg` : registres, bases de cliquet) : memes regles de lien -- un
  registre n'est pas un module, mais un test qui en cite le chemin est son
  temoin, et c'est exactement la classe « fiche de registre invalide » ;
- les **fichiers de test** modifies par la PR : ajoutes tels quels, ou qu'ils
  vivent (un test ajoute hors de `scripts/**` n'a jamais ete joue avant sa
  fusion quand la jambe lourde est en mode lot).

Ensuite, deux phases. La **collecte** d'abord (`pytest --collect-only`), qui
distingue deux causes derriere un `ModuleNotFoundError` (revue coordinateur du
28/12) :

- le module introuvable **appartient au depot** -- deplace, renomme, import
  oublie : la classe #35189 -- est un echec de COLLECTE : rouge, nomme, aucun
  test n'est joue. L'appartenance se lit dans git : un `<nom>.py` ou un
  dossier `<nom>/` suivi a HEAD, ou suivi a la reference de base (un module
  renomme par la PR n'est plus a HEAD, mais il l'etait a la base) ;
- le module introuvable est une **bibliotheque externe absente de la voie
  rapide** (`numpy`, `pandas`, `torch` : elle n'installe que `pyyaml Pillow
  pytest nbformat`) : verdict NEUTRE pour ce fichier, nomme dans la sortie,
  et les autres fichiers sont joues. Il ne s'installe rien de plus : la voie
  rapide perdrait sa raison d'etre.

Puis les tests eux-memes. Une collecte generale des
suites ne rentre pas dans le budget : mesure du 28/12, `scripts/tests` +
`scripts/ci/tests` = 25 431 tests collectes en 188 s ; la collecte des seuls
fichiers selectionnes coute quelques secondes.

Le garde est LEGER : il ne depasse pas son budget. La phase de tests est
coupee au bout de `--run-budget` secondes (90 par defaut), la collecte au bout
de `--collect-budget` (120). Un budget atteint rend un verdict neutre (sortie
0, texte explicite) : la suite lourde, jouee quatre fois par jour, reste le
filet. Mesure du 28/12 sur ce siege, dix fichiers selectionnes : collecte
44 s, tests 222 s (les suites du registre de la voie rapide pèsent 163 s).

Un fichier de test qu'aucune jambe de CI ne collecte (rubrique `unplayed` de
`scripts/tests/baseline_testpaths_inventory.json`, la dette tenue par
`scripts/check_testpaths_coverage.py`) est ECARTE, et le texte le nomme : le
runner n'a pas de quoi le jouer, son rouge ne dirait rien de la PR. Mesure du
29/12 sur #35521 : `prover/test_fleet_bench.py`, `ModuleNotFoundError` sur la
pile LLM, jamais installee en CI.

Une suite qui a son propre dossier de configuration (`pyproject.toml` ou
`pytest.ini` sous la racine, par exemple `IIT/ICT-Series`) est jouee depuis ce
dossier, comme le fait son workflow. Lancee depuis la racine du depot, elle
prenait le paquet `scripts/` de la racine pour le sien et ne trouvait plus
`ict` : deux PR sans defaut etaient rouges le 30/12 (#36067, #35809).

Un module de test qui se saute lui-meme a la collecte (`pytest.importorskip`)
est NEUTRE, avec sa raison : pytest rend alors 5, « aucun test collecte », ce
qui n'est pas un echec.

Un fichier de test LIE que la PR n'a pas modifie, et qui s'importe sans
exposer aucun test pytest, est NEUTRE aussi : pytest rend 5, sans motif de
saut (un « script de test », aucune fonction `test_*`). Son etat est celui de
la base -- ce n'est pas la PR qui a fait disparaitre des tests. Mesure du
01/01 sur #36428 : `dm_test.py` et `m11c_sharpe_test.py`, lies par
`R5-suite-locale` au module neuf de la PR, etaient rouges sous le libelle
« echec de collecte hors module manquant ». Un tel fichier MODIFIE par la PR
reste rouge : la disparition des tests peut alors etre le fait de la PR.

Aucun fichier lie : rien a jouer, sortie 0.

Au-dela de `--max-files` fichiers de test selectionnes, le garde ne joue rien
et le DIT (sortie 0, texte explicite) : la suite lourde reste le filet.

Usage :
    python scripts/ci/run_changed_module_tests.py --base origin/main
    python scripts/ci/run_changed_module_tests.py --base HEAD^ --dry-run
    python scripts/ci/run_changed_module_tests.py --repo-root <worktree> --base <sha>
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path, PurePosixPath
from typing import Any, Iterable, Mapping

CI_DIR = Path(__file__).resolve().parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

from select_tests import (  # noqa: E402
    changed_from_git,
    is_conftest,
    is_test_file,
    select,
)

ROOT = CI_DIR.parents[1]

#: Les regles de LIEN module -> test (voir la docstring). R1 n'est pas ici :
#: les fichiers de test modifies sont ajoutes directement par `main()`.
LINK_RULES = ("R2-convention", "R3-reference", "R5-suite-locale")

DEFAULT_MAX_FILES = 60

#: Code de sortie de pytest quand rien n'est collecte.
NO_TESTS_COLLECTED = 5

#: Inventaire de la dette des testpaths ; sa rubrique `unplayed` liste les
#: fichiers de test qu'aucune jambe de CI ne collecte.
INVENTORY = "scripts/tests/baseline_testpaths_inventory.json"

#: Suffixe des canaux d'environnement par lesquels l'etape fast-lane de
#: `.github/workflows/always-on-guards.yml` (id `fastlane`) transmet le corps
#: de la PR aux gardes : `MD_CONTENT_LOSS_PR_BODY`, `COLLAPSE_PR_BODY`,
#: `LEAN_CLIQUET_PR_BODY`, `PLAN_LOSS_PR_BODY`, `ENRICH_QUALITY_PR_BODY`,
#: `LIB_VERSIONS_PR_BODY`. Le job les exporte avant `fast_lane.py --shadow`,
#: donc ils heritent dans le pytest lance ici. Un test qui appelle un organe
#: EN PROCESSUS avec `--pr-body-file` verrait alors l'env var l'emporter sur
#: le fichier du test (priorite documentee de `detect_md_content_loss.py`) :
#: rouge qui n'appartient pas a la PR (#35339, mesure sur #35327 -- 11 failed).
BODY_ENV_SUFFIX = "_PR_BODY"


def child_env(environ: Mapping[str, str]) -> dict[str, str]:
    """Environnement de l'enfant pytest : canaux de body de la PR retires."""
    return {k: v for k, v in environ.items() if not k.endswith(BODY_ENV_SUFFIX)}


#: Budgets de temps des deux phases, en secondes. Le garde est LEGER : il ne
#: doit pas depasser le budget de la voie rapide (deux minutes). Mesure du
#: 28/12 sur ce siege, pour une selection de dix fichiers : collecte 44 s,
#: tests 222 s -- les suites du registre de la voie rapide pèsent 163 s a
#: elles seules. Un budget coupe le jeu comme le plafond de fichiers coupe
#: la selection : aucun verdict sur cette PR, la suite lourde reste le filet.
DEFAULT_RUN_BUDGET = 90
DEFAULT_COLLECT_BUDGET = 120

#: Extensions des fichiers de DONNEES : un registre, une base de cliquet, un
#: fichier de configuration. Un module Python n'en fait pas partie ; un test
#: qui cite le chemin d'un registre en est le temoin (regle de lien R3).
DATA_SUFFIXES = (".yaml", ".yml", ".json", ".toml", ".ini", ".cfg")


def _rule_names(reasons: Iterable[Any]) -> set[str]:
    """Noms de regles d'une liste de raisons (objet `Reason`, dict ou str)."""
    names: set[str] = set()
    for reason in reasons:
        if isinstance(reason, str):
            names.add(reason)
        elif isinstance(reason, Mapping):
            names.add(str(reason.get("rule", "")))
        else:
            names.add(str(getattr(reason, "rule", "")))
    return names


def linked_tests(
    selected: Mapping[str, Iterable[Any]],
    link_rules: Iterable[str] = LINK_RULES,
) -> list[str]:
    """Fichiers de test lies par une regle de citation, dans l'ordre stable.

    Pure : prend le dict `Selection.selected` (ou un dict synthetique de
    memes cles) et rend les seuls tests qu'une regle de `link_rules` a
    retenus -- un test retenu par le seul `R4-bis-parcours` n'en fait pas
    partie.
    """
    wanted = set(link_rules)
    out: list[str] = []
    for test, reasons in selected.items():
        if _rule_names(reasons) & wanted:
            out.append(test)
    return sorted(out)


#: Nom du module manquant, tel que Python le nomme dans l'exception
#: (`ModuleNotFoundError: No module named 'numpy'`).
MODULE_NOT_FOUND_RE = re.compile(r"No module named ['\"]([^'\"]+)['\"]")


#: Fichiers qui font d'un dossier une suite pytest a part entiere.
SUITE_MARKERS = ("pytest.ini", "pyproject.toml")

#: Ligne `-rs` d'un module saute a la collecte : `SKIPPED [1] chemin:27: raison`.
SKIPPED_RE = re.compile(r"^SKIPPED \[\d+\] .+?:\d+: (.+)$", re.MULTILINE)


def suite_of(root: Path, rel: str) -> tuple[str, str]:
    """Dossier de lancement et dossier de suite d'un fichier de test.

    Le premier est l'ancetre le plus HAUT qui porte un marqueur de suite
    (`python -m pytest` met ce dossier en tete de `sys.path` : le paquet de la
    suite s'importe) ; le second est l'ancetre le plus PROCHE, qui separe deux
    suites d'un meme paquet (`ICT-Series/tests` et `ICT-Series/ict/tests` ont
    chacune leur configuration). `("", "")` : la racine du depot.
    """
    marked = [
        parent.as_posix()
        for parent in PurePosixPath(rel).parents
        if parent.as_posix() != "."
        and any((root / parent / name).is_file() for name in SUITE_MARKERS)
    ]
    return (marked[-1], marked[0]) if marked else ("", "")


def by_suite(root: Path, paths: Iterable[str]) -> list[tuple[str, list[str]]]:
    """Groupes `(dossier de lancement, chemins relatifs a ce dossier)`."""
    groups: dict[tuple[str, str], list[str]] = {}
    for path in paths:
        start, nearest = suite_of(root, path)
        rel = path[len(start) + 1:] if start else path
        groups.setdefault((start, nearest), []).append(rel)
    return [(start, rels) for (start, _nearest), rels in groups.items()]


def skip_reasons(output: str) -> list[str]:
    """Raisons des modules sautes a la collecte, uniques, ordre stable."""
    return list(dict.fromkeys(m.strip() for m in SKIPPED_RE.findall(output or "")))


def missing_module_names(output: str) -> list[str]:
    """Noms des modules manquants d'une sortie pytest, uniques, ordre stable."""
    names: list[str] = []
    for match in MODULE_NOT_FOUND_RE.finditer(output or ""):
        name = match.group(1).strip()
        if name and name not in names:
            names.append(name)
    return names


def module_path_candidates(name: str) -> list[str]:
    """Chemins plausibles d'un module nomme par `ModuleNotFoundError`.

    Le nom est souvent nu (`numpy`, `tampon_alpha`, importe via `sys.path`)
    ou dote (`scripts.lean.attest_local_build`) ; on cherche donc la tete ET
    la queue du nom dote, plus le chemin dote complet.
    """
    parts = [part for part in name.split(".") if part]
    if not parts:
        return []
    candidates: list[str] = []
    for prefix in (parts[0], parts[-1]):
        for cand in (f"{prefix}.py", f"{prefix}/__init__.py"):
            if cand not in candidates:
                candidates.append(cand)
    rel = "/".join(parts)
    for cand in (f"{rel}.py", f"{rel}/__init__.py"):
        if cand not in candidates:
            candidates.append(cand)
    return candidates


def files_at(root: Path, ref: str) -> list[str]:
    """Chemins suivis a `ref` (liste vide si le ref est illisible)."""
    proc = subprocess.run(
        ["git", "-C", str(root), "-c", "core.quotePath=false",
         "ls-tree", "-r", "--name-only", ref],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        return []
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def repo_owns_module(root: Path, name: str, base_files: Iterable[str] = ()) -> bool:
    """Le module `name` appartient-il au depot ?

    `base_files` = chemins suivis a la reference de base du diff : un module
    renomme ou deplace par la PR n'est plus suivi a HEAD, mais il l'etait a
    la base -- c'est un module du depot, pas une bibliotheque externe.
    """
    candidates = module_path_candidates(name)
    if not candidates:
        return False
    patterns: list[str] = []
    for cand in candidates:
        patterns += [f":(glob)**/{cand}", cand]
    tracked = subprocess.run(
        ["git", "-C", str(root), "-c", "core.quotePath=false",
         "ls-files", "--", *patterns],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    if tracked.returncode == 0 and tracked.stdout.strip():
        return True
    for path in base_files:
        for cand in candidates:
            if path == cand or path.endswith("/" + cand):
                return True
    return False


def unplayed_tests(root: Path) -> set[str]:
    """Fichiers de test que la CI ne collecte nulle part (dette declaree).

    Inventaire absent : ensemble vide, rien n'est ecarte. Inventaire illisible
    ou sans la rubrique : l'erreur remonte -- un garde qui ne sait plus lire sa
    dette ne doit pas passer vert.
    """
    path = root / INVENTORY
    if not path.is_file():
        return set()
    return set(json.loads(path.read_text(encoding="utf-8"))["unplayed"])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", default="origin/main",
                        help="ref de base du diff trois points (defaut origin/main)")
    parser.add_argument("--repo-root", type=Path, default=ROOT,
                        help="racine du depot (defaut : celle de cet organe)")
    parser.add_argument("--max-files", type=int, default=DEFAULT_MAX_FILES,
                        help="au-dela, ne rien jouer et le dire (defaut 60)")
    parser.add_argument("--run-budget", type=int, default=DEFAULT_RUN_BUDGET,
                        help="budget de la phase de tests, en secondes "
                             "(0 = pas de budget ; defaut 90)")
    parser.add_argument("--collect-budget", type=int, default=DEFAULT_COLLECT_BUDGET,
                        help="budget de la phase de collecte, en secondes "
                             "(0 = pas de budget ; defaut 120)")
    parser.add_argument("--dry-run", action="store_true",
                        help="lister la selection sans lancer pytest")
    args = parser.parse_args(argv)

    root = args.repo_root.resolve()
    if not root.is_dir():
        print(f"[tests-modules-modifies] racine introuvable : {root}", file=sys.stderr)
        return 2

    try:
        changed = changed_from_git(root, f"{args.base}...HEAD")
    except RuntimeError as exc:
        print(f"[tests-modules-modifies] diff illisible ({args.base}...HEAD) : {exc}",
              file=sys.stderr)
        return 2

    changed_py = [
        p for p in changed
        if p.endswith(".py") and (root / p).is_file()
    ]
    code = [p for p in changed_py
            if not is_test_file(Path(p)) and not is_conftest(Path(p))]
    changed_tests = sorted(p for p in changed_py if is_test_file(Path(p)))
    data = [
        p for p in changed
        if p.lower().endswith(DATA_SUFFIXES) and (root / p).is_file()
    ]

    linked: list[str] = []
    if code or data:
        linked = linked_tests(select(root, code + data).selected)

    candidates = set(linked) | set(changed_tests)
    set_aside = sorted(candidates & unplayed_tests(root))
    files = sorted(candidates.difference(set_aside))
    for path in set_aside:
        print(f"[tests-modules-modifies] ecarte, aucune jambe de CI ne le joue : {path}")
    print(f"[tests-modules-modifies] {len(changed)} fichier(s) modifie(s) contre "
          f"{args.base} ; {len(code)} module(s) ; {len(data)} donnee(s) ; "
          f"{len(linked)} test(s) lie(s) ; "
          f"{len(changed_tests)} test(s) modifie(s) ; {len(files)} a jouer")
    if not files:
        print("[tests-modules-modifies] aucun test lie : rien a jouer")
        return 0
    if len(files) > args.max_files:
        print(f"[tests-modules-modifies] {len(files)} fichiers de test > plafond "
              f"{args.max_files} : rien n'est joue, la suite lourde couvre la PR")
        return 0
    for path in files:
        print(f"[tests-modules-modifies]   {path}")
    if args.dry_run:
        return 0

    # Phase 1 -- la collecte. Deux causes derriere un `ModuleNotFoundError`
    # (revue coordinateur du 28/12) :
    #   - le module introuvable appartient au depot (deplace, renomme, import
    #     oublie : classe #35189) -> echec de COLLECTE, rouge, nomme, aucun
    #     test n'est joue ;
    #   - le module introuvable est une bibliotheque externe absente de la voie
    #     rapide (numpy, pandas, torch : elle n'installe que pyyaml Pillow
    #     pytest nbformat) -> verdict NEUTRE pour ce fichier, nomme dans la
    #     sortie, et les autres fichiers sont joues.
    #   - le fichier s'importe sans exposer aucun test pytest (exit 5, sans
    #     motif de saut) et la PR ne l'a pas modifie -> verdict NEUTRE, nomme :
    #     son etat est celui de la base, la PR n'a rien fait disparaitre
    #     (#36428). Modifie par la PR, il reste rouge.
    # Un seul pytest pour la collecte tant qu'elle passe ; en cas d'echec, une
    # collecte fichier par fichier attribue la cause. Une collecte generale
    # des suites ne rentre pas dans le budget (mesure du 28/12 : 25 431 tests
    # collectes en 188 s sur `scripts/tests` + `scripts/ci/tests`).
    deadline = time.monotonic() + args.collect_budget if args.collect_budget else None

    # L'enfant ne voit pas les canaux de body de la PR (#35339) : la collecte
    # ne juge pas le corps de la PR a la place du fichier de test.
    def collect(paths: list[str]) -> tuple[int, str, bool]:
        """Collecte `paths` par suite ; rend (code, sortie texte, budget atteint)."""
        code, text = 0, ""
        for start, rels in by_suite(root, paths):
            timeout = None if deadline is None else deadline - time.monotonic()
            if timeout is not None and timeout <= 0:
                return 0, "", True
            try:
                proc = subprocess.run(
                    [sys.executable, "-m", "pytest", "--collect-only", "-q", "-rs", *rels],
                    cwd=root / start, timeout=timeout, capture_output=True, text=True,
                    encoding="utf-8", errors="replace",
                    env=child_env(os.environ),
                )
            except subprocess.TimeoutExpired:
                return 0, "", True
            code = code or proc.returncode
            text += (proc.stdout or "") + (proc.stderr or "")
        return code, text, False

    rc, _out, timed_out = collect(files)
    if timed_out:
        print(f"[tests-modules-modifies] collecte interrompue par le budget "
              f"({args.collect_budget} s) : aucun verdict sur cette PR, "
              "la suite lourde la couvre", file=sys.stderr)
        return 0

    playable: list[str] = list(files)
    if rc != 0:
        playable, neutrals, skipped, empties, reds = [], [], [], [], []
        base_files: list[str] | None = None
        for path in files:
            frc, fout, ftimed = collect([path])
            if ftimed:
                print(f"[tests-modules-modifies] collecte interrompue par le budget "
                      f"({args.collect_budget} s) : aucun verdict sur cette PR, "
                      "la suite lourde la couvre", file=sys.stderr)
                return 0
            if frc == 0:
                playable.append(path)
                continue
            reasons = skip_reasons(fout)
            if frc == NO_TESTS_COLLECTED and reasons:
                skipped.append((path, reasons))
                continue
            if frc == NO_TESTS_COLLECTED and path not in changed_tests:
                # Script de test que la PR n'a pas touche : rien a jouer, et ce
                # zero est celui de la base -- ce n'est pas la PR qui l'a cree.
                empties.append(path)
                continue
            missing = missing_module_names(fout)
            if base_files is None:
                base_files = files_at(root, args.base)
            owned = [name for name in missing if repo_owns_module(root, name, base_files)]
            if missing and not owned:
                neutrals.append((path, missing))
            else:
                reds.append((path, owned or missing))
        for path, libs in neutrals:
            print(f"[tests-modules-modifies] NEUTRE {path} : bibliotheque absente de "
                  f"la voie rapide ({', '.join(libs)}) ; la suite lourde couvre ce fichier")
        for path, reasons in skipped:
            print(f"[tests-modules-modifies] NEUTRE {path} : module saute a la "
                  f"collecte ({' ; '.join(reasons)})")
        for path in empties:
            print(f"[tests-modules-modifies] NEUTRE {path} : aucun test pytest "
                  "(le fichier s'importe sans en definir ; la PR ne l'a pas modifie) "
                  "; rien a jouer, la suite lourde couvre ce fichier")
        if reds:
            for path, names in reds:
                if names:
                    detail = "module du depot introuvable : " + ", ".join(names)
                else:
                    detail = "echec de collecte hors module manquant"
                print(f"[tests-modules-modifies] collecte en echec : {path} ({detail}) "
                      "-- classe #35189 ; aucun test n'est joue", file=sys.stderr)
            return rc
        neutres = len(neutrals) + len(skipped) + len(empties)
        if not playable:
            print(f"[tests-modules-modifies] aucun fichier collectable : "
                  f"{neutres} neutre(s) ; la suite lourde couvre la PR")
            return 0
        print(f"[tests-modules-modifies] {neutres} fichier(s) neutre(s) ecarte(s), "
              f"{len(playable)} joue(s)")

    # Phase 2 -- les tests, dans un budget de temps. Certains temoins sont
    # lourds (mesure du 28/12 sur ce siege : les suites du registre de la voie
    # rapide, 163 s a elles seules) ; le budget est coupe, comme le plafond
    # de fichiers : aucun verdict sur cette PR, la suite lourde reste le
    # filet. 0 = pas de budget.
    run_deadline = time.monotonic() + args.run_budget if args.run_budget else None
    code = 0
    for start, rels in by_suite(root, playable):
        remaining = None if run_deadline is None else run_deadline - time.monotonic()
        try:
            if remaining is not None and remaining <= 0:
                raise subprocess.TimeoutExpired("pytest", args.run_budget)
            proc = subprocess.run(
                [sys.executable, "-m", "pytest", "-q", *rels],
                cwd=root / start,
                timeout=remaining,
                env=child_env(os.environ),
            )
        except subprocess.TimeoutExpired:
            print(f"[tests-modules-modifies] budget de temps atteint "
                  f"({args.run_budget} s) : aucun verdict sur la suite "
                  f"{start or 'de la racine'}, la suite lourde la couvre", file=sys.stderr)
            break
        code = code or proc.returncode
    return code


if __name__ == "__main__":
    raise SystemExit(main())
