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

Perimetre : le garde est selectionne par ses `paths` (`scripts/**`) sur la voie
rapide ; une fois selectionne, il suit TOUS les modules de la PR. Aucun fichier
lie : rien a jouer, sortie 0.

Un fichier de test qu'aucune jambe de CI ne collecte (rubrique `unplayed` de
`scripts/tests/baseline_testpaths_inventory.json`, la dette tenue par
`scripts/check_testpaths_coverage.py`) est ECARTE, et le texte le nomme : le
runner n'a pas de quoi le jouer, son rouge ne dirait rien de la PR. Mesure du
29/12 sur #35521 : `prover/test_fleet_bench.py`, `ModuleNotFoundError` sur la
pile LLM, jamais installee en CI.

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
import subprocess
import sys
from pathlib import Path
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

    linked: list[str] = []
    if code:
        linked = linked_tests(select(root, code).selected)

    candidates = set(linked) | set(changed_tests)
    set_aside = sorted(candidates & unplayed_tests(root))
    files = sorted(candidates.difference(set_aside))
    for path in set_aside:
        print(f"[tests-modules-modifies] ecarte, aucune jambe de CI ne le joue : {path}")
    print(f"[tests-modules-modifies] {len(changed)} fichier(s) modifie(s) contre "
          f"{args.base} ; {len(code)} module(s) ; {len(linked)} test(s) lie(s) ; "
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

    proc = subprocess.run(
        [sys.executable, "-m", "pytest", "-q", *files],
        cwd=root,
        env=child_env(os.environ),
    )
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
