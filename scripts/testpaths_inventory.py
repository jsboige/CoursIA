#!/usr/bin/env python3
"""La COUCHE D'INVENTAIRE des testpaths (#26364, tranche T7).

`scripts/check_testpaths_coverage.py` (l'organe) garde la MESURE : il lit
l'arbre du dépôt, les workflows et les fichiers de test. Ce qui se DÉCIDE
là-dessus -- les dossiers de tests qu'aucune déclaration ne surveille, les
basenames de modules portés par deux répertoires, la couverture par fichier,
le ratchet de dette, les périmètres `test-cwd` -- vit ici, dans un module
PUR.

Ce que « pur » veut dire ici, et que
`scripts/tests/test_testpaths_inventory.py` vérifie SUR L'ARBRE SYNTAXTIQUE
du module :

  * aucune lecture de fichier, aucune écriture, aucun appel réseau ;
  * aucune horloge, aucun code de sortie, aucune journalisation ;
  * aucun import du dépôt : le module ne connaît pas l'organe, qui ne
    connaît que lui.

LA RÉPARTITION EST NETTE, et c'est elle qui rend l'extraction possible sans
changer un observable :

  * l'organe MESURE -- il lit l'arbre, les workflows, les fichiers ;
  * le module DÉCIDE -- il reçoit du texte ou des structures déjà lues et
    rend des structures (listes, dicts) ;
  * l'organe IMPRIME -- les lignes que le module a rendues, dans l'ordre
    où le module les a rendues.

Aucune des six fonctions déposées n'est « pure » au sens strict :
`partition_run_blocks` l'est (elle ne lit qu'un texte), les cinq autres
lisent l'arbre ou les workflows. Elles sont donc TOUTES découpées -- l'organe
garde la lecture, le module prend le classement, le triage et le rendu des
lignes, l'organe garde l'impression. Le module ne fait jamais autorité :
`inventory_verdict` ne mesure toujours pas l'arbre, il le reçoit.

LES NOMS HISTORIQUES RESTENT ACCESSIBLES DEPUIS L'ORGANE : les six
fonctions déposées gardent leur signature et leur comportement observable.
`_partition_run_blocks` devient un ALIAS direct vers le module pur ; les
cinq autres sont des enveloppes qui mesurent, délèguent et impriment.

Ce que le module rend :

  * `partition_run_blocks` -- les cibles COUVERTES et les FLOORS d'un
    workflow (un bloc `run: |` qui ne fait que sonder la collecte ne
    couvre pas : c'est le défaut mesuré dans #17250) ;
  * `inventory_verdict` -- les dossiers de tests qu'aucune déclaration ne
    surveille, et les lignes d'inventaire à rendre ;
  * `duplicate_basename_collisions` -- les basenames de modules portés par
    deux répertoires de tests ou plus ;
  * `file_coverage_verdict` -- la couverture par fichier : ce qui est joué,
    ce qui est exclu, ce qui ne l'est pas ;
  * `judge_inventory_against_baseline` -- le verdict du ratchet de dette :
    ce qui est toléré, ce qui rougit ;
  * `verify_test_cwd_verdict` -- les périmètres `test-cwd` déclarés que le
    workflow ne joue plus.
"""

from __future__ import annotations

import posixpath
import re
from pathlib import PurePosixPath
from typing import Any, Mapping, Sequence

__all__ = [
    "BASENAME_EXEMPT",
    "ENTRY_POINT_WORKFLOW",
    "duplicate_basename_collisions",
    "file_coverage_verdict",
    "inventory_verdict",
    "is_covered",
    "judge_inventory_against_baseline",
    "maybe_target",
    "partition_run_blocks",
    "verify_test_cwd_verdict",
]

# Basnames exemptés du sens « duplication » : présents dans la quasi-totalité
# des suites, ils ne créent pas de collision de module pytest -- `conftest.py`
# est spécial-casé par pytest lui-même, `__init__.py` marque un paquet.
BASENAME_EXEMPT = {"__init__.py", "conftest.py"}

# Point d'entrée unique du câblage (#26736) : le run pytest partagé de
# scripts-tests.yml. Il est nommé quand aucun workflow ne cite un fichier du
# répertoire du fichier non joué.
ENTRY_POINT_WORKFLOW = ".github/workflows/scripts-tests.yml"


# --- La coupe des blocs `run:` ---------------------------------------------


def maybe_target(token: str, targets: set[str]) -> None:
    """Ajoute le token s'il ressemble à un chemin relatif.

    Chemin = contient un `/`, finit en `.py`, OU est un token nu sans slash
    ni caractère shell (cas des répertoires racine du dépôt — ex. historique
    GradeBookApp, famille 5 de #14615, devenu dotnet/GradeBookApp au move
    #13751). Les flags (préfixe `-`) et variables (`$`) ne
    sont jamais des cibles.

    Les guillemets de tête et de queue sont retirés AVANT le test de forme :
    le job `adk-contracts` de `scripts-tests.yml` cite ses cibles entre
    guillemets (`"scripts/tests/test_adk_runtime_contracts.py"`), et une
    cible entre guillemets est nonetheless exécutée par la CI — sans ce
    retrait, la cible sortait « NON JOUÉE » alors que la CI la joue (mesure
    du 2026-11-15, revue du coordinateur sur #26759).
    """
    token = token.strip().strip("\"'")
    if token in ("\\",) or token.startswith("-") or "$" in token:
        return
    if "/" in token or token.endswith(".py") or re.fullmatch(r"[A-Za-z0-9_.-]+", token):
        targets.add(token)


def partition_run_blocks(text: str) -> tuple[set[str], set[str]]:
    """Sépare les cibles en (couvertes, floors) selon les blocs `run:` réels.

    Chaque ligne `run: |` initie un nouveau bloc ; la fermeture se base
    sur l'**indentation du `run: |`** : toute ligne indentée **strictement
    plus** que `run: |` appartient au bloc, toute ligne à la même
    indentation ou moins le ferme. On distingue les steps frères en
    s'appuyant strictement sur cette règle YAML — l'implémentation
    d'origine considérait la condition `non indentée`, ce qui fusionnait
    indûment des steps `run: |` frères quand le premier était aligné en
    colonne 0.

    Chaque commande pytest est classée séparément : `--collect-only`
    produit des floors, une exécution produit des cibles couvertes. Les
    continuations shell par antislash sont regroupées avant classement.

    Le défaut mesuré dans #17250 : un step floor `--collect-only`
    satisfaisait verbatim le garde de dérive. La séparation selon le rôle
    du bloc ferme ce défaut sans changer l'API publique.
    """
    covered: set[str] = set()
    floors: set[str] = set()
    block_indent: int | None = None
    pending = ""

    def _classify(command: str) -> None:
        # Ne prendre que les arguments de pytest, pas les messages ou les
        # autres commandes du step. Les continuations sont déjà assemblées.
        if command.lstrip().startswith(("echo ", "printf ")):
            return
        match = re.search(r"(?<![\w./-])pytest(?=\s|$)", command)
        if match:
            args = command[match.end():].split()
        elif "scripts/ci/run_control_tests.py" in command:
            # Ce lanceur dédié exécute lui-même pytest sur ses cibles.
            args = command.split()
        else:
            return
        collect_only = any(
            arg in ("--collect-only", "--pytest-arg=--collect-only")
            for arg in args
        )
        destination = floors if collect_only else covered
        for token in args:
            maybe_target(token, destination)

    def _flush() -> None:
        nonlocal pending, block_indent
        if pending:
            _classify(pending)
        pending = ""
        block_indent = None

    def _indent(line: str) -> int:
        n = 0
        for ch in line:
            if ch == " ":
                n += 1
            elif ch == "\t":
                n += 1
            else:
                break
        return n

    for line in text.splitlines():
        # Détection d'un début de bloc `run: |` à n'importe quelle indentation
        stripped_no_indent = line.lstrip(" \t")
        if stripped_no_indent.startswith("run: |"):
            # Ferme tout bloc en cours avant d'en ouvrir un nouveau
            _flush()
            block_indent = _indent(line)
            continue
        if stripped_no_indent.startswith("run: pytest"):
            _flush()
            _classify(stripped_no_indent[len("run: "):])
            continue
        if block_indent is None:
            # Pas dans un bloc `run: |`
            continue
        # Dans un bloc : ligne vide ou commentaire = neutre
        if not line.strip() or line.lstrip(" \t").startswith("#"):
            continue
        # Vérifie qu'on est encore DANS le bloc : indentation strictement
        # supérieure à celle du `run: |`.
        cur_indent = _indent(line)
        if cur_indent <= block_indent:
            _flush()
            # Traite la ligne courante comme nouveau départ
            stripped = line.lstrip(" \t")
            if stripped.startswith("run: |"):
                block_indent = _indent(line)
            elif stripped.startswith("run: pytest"):
                _classify(stripped[len("run: "):])
            continue
        # Les cibles d'une commande coupée par antislash appartiennent à
        # cette commande seulement, et non à toutes celles du même step.
        fragment = line.strip()
        continued = fragment.endswith("\\")
        pending += " " + (fragment[:-1] if continued else fragment)
        if not continued:
            _classify(pending)
            pending = ""

    _flush()
    return covered, floors


def is_covered(testpath: str, covered_dirs: Sequence[str]) -> bool:
    """Un testpath est couvert si une cible-dossier lui est égale ou ancêtre."""
    return any(
        testpath == c or testpath.startswith(c + "/") for c in covered_dirs
    )


# --- L'inventaire des dossiers de tests -------------------------------------


def inventory_verdict(
    discovered_dirs: Sequence[str],
    testpaths: Sequence[str],
    excluded: Mapping[str, str],
    workflow_coverage: Mapping[str, Sequence[str]],
    workflow_test_cwd: Mapping[str, Sequence[str]],
    strict: bool,
) -> dict[str, Any]:
    """Liste les dossiers de tests qu'aucune déclaration ne surveille.

    Un dossier est surveillé s'il est un testpath déclaré, contenu dans un
    testpath déclaré, CI-EXCLUDED, ou joué par un workflow — cible-dossier de
    `WORKFLOW_COVERAGE` ou périmètre `test-cwd` de `WORKFLOW_TEST_CWD`. Les
    trois sources comptent : un dossier peut n'être couvert que par un workflow
    dédié, et le taire ferait dire à l'inventaire l'inverse de ce qu'il mesure.

    Un dossier dont une cible-FICHIER de `WORKFLOW_COVERAGE` tombe à
    l'intérieur est « partiellement surveillé » : certains de ses tests
    tournent, pas les autres. Il ne sort pas comme trou, mais il n'est pas
    déclaré couvert non plus — la mesure exacte est celle-là.

    L'appelant a déjà MESURÉ l'arbre : `discovered_dirs` est la liste des
    répertoires de tests découverts. Le module ne lit rien, il ne classe que
    ce qu'on lui donne.

    REND {"unwatched": [...], "partial": [...], "lines": [...]} : les lignes
    sont les lignes à imprimer, DANS L'ORDRE — l'organe les rend telles
    quelles, le module décide de ce qui doit être dit.
"""
    folder_targets: list[str] = []
    file_targets: list[str] = []
    for targets in workflow_coverage.values():
        for target in targets:
            (file_targets if target.endswith(".py") else folder_targets).append(target)
    for perimeters in workflow_test_cwd.values():
        folder_targets.extend(perimeters)

    unwatched: list[str] = []
    partial: list[str] = []
    for d in discovered_dirs:
        if any(d == tp or d.startswith(tp + "/") for tp in testpaths):
            continue
        if d in excluded:
            continue
        if is_covered(d, folder_targets):
            continue
        if any(f.startswith(d + "/") for f in file_targets):
            partial.append(d)
            continue
        unwatched.append(d)

    lines: list[str] = [
        "Inventaire des dossiers de tests hors pytest.ini et hors couverture "
        f"workflow : {len(unwatched)} non surveillé(s)"
    ]
    for d in unwatched:
        lines.append(f"  {'FAIL' if strict else 'INFO'} {d}")
    if partial:
        lines.append(
            f"  Partiellement surveillés (une cible-fichier de workflow tombe "
            f"dedans) : {len(partial)}"
        )
        for d in partial:
            lines.append(f"    - {d}")
    if unwatched and not strict:
        lines.append(
            "  (câblage : ajouter le dossier à `testpaths` de pytest.ini, le "
            "déclarer comme cible de `WORKFLOW_COVERAGE` s'il a son workflow "
            "dédié, ou le nommer `# CI-EXCLUDED: <dossier> — <raison>` ; "
            "strict est le défaut depuis #25366 T0, `--advisory` rétrograde, "
            "`--baseline` tolère la dette connue et refuse le nouveau.)"
        )
    # Depuis T4 (#25366), le retour porte TOUJOURS la liste des trous :
    # le drapeau strict ne décide plus de la donnée mais de l'impression
    # (FAIL vs INFO) -- le verdict appartient a main(), qui connait le
    # mode (advisory, baseline, strict).
    return {"unwatched": unwatched, "partial": partial, "lines": lines}


# --- Les basenames dupliques (#25366 T0) ------------------------------------


def duplicate_basename_collisions(
    files_by_dir: Mapping[str, Sequence[str]],
    excluded: Mapping[str, str] | None = None,
) -> dict[str, list[str]]:
    """Basenames de modules portés par >= 2 répertoires de tests découverts.

    Ne voit que les ENFANTS DIRECTS de chaque répertoire découvert : ce sont
    eux qui entrent en collision comme noms de modules top-level quand pytest
    insère chaque répertoire de tests dans sys.path (le défaut `import file
    mismatch` que `--import-mode importlib` absorbe aujourd'hui globalement,
    cf. le commentaire du run partagé dans scripts-tests.yml). Un sous-dossier
    paquet (portant `__init__.py`) résout un nom qualifié et ne collisionne
    pas : il n'est donc pas compté au niveau du parent.

    Critère 3 de #25366 : « basenames dupliqués = 0 entre répertoires
    découverts, `__init__.py` et `conftest.py` exceptés » — cette fonction
    est la mesure de ce critère. T2 tranche chaque copie (copie unique,
    surplus supprimé avec preuve, ou redirection d'import) ; ce sens ne
    préjuge pas de l'équivalence de contenu des copies.

    Paire tolérée quand TOUS ses répertoires portent un marqueur
    CI-EXCLUDED (T1-finale #25366) : même symétrie que le tri des dossiers
    (« les exclusions déclarées comptent comme triées »). Une collision qui
    vit entièrement dans la population déclarée-exclue — deux
    projets-exemple pédagogiques homonymes, par exemple — est connue et
    écrite ; la compter rougirait un critère que le mécanisme dit déjà
    tranché. Une collision MIXTE (un répertoire exclu, un répertoire vivant)
    reste comptée : le répertoire vivant collisionne réellement.

    L'appelant a déjà MESURÉ l'arbre : `files_by_dir` associe à chaque
    répertoire découvert les noms de ses enfants `.py` directs.
"""
    excluded = excluded or {}
    by_basename: dict[str, set[str]] = {}
    for d, names in files_by_dir.items():
        for name in names:
            if name in BASENAME_EXEMPT:
                continue
            by_basename.setdefault(name, set()).add(d)
    return {
        name: sorted(dirs)
        for name, dirs in sorted(by_basename.items())
        if len(dirs) > 1 and not all(d in excluded for d in dirs)
    }


# --- La couverture par fichier (#26759, #25366 T5) ---------------------------


def _parent_of(rel_posix: str) -> str:
    """Le répertoire parent d'un chemin POSIX, sans toucher au disque.

    `PurePosixPath` fait ici ce que faisait `Path` dans l'organe, sans
    jamais contacter le système de fichiers : `PurePosixPath` ne manipule
    que la chaine.
    """
    return PurePosixPath(rel_posix).parent.as_posix()


def file_coverage_verdict(
    dir_targets: Sequence[tuple[str, str]],
    file_targets: Mapping[str, Sequence[str]],
    test_files: Mapping[str, int],
    excluded: Mapping[str, str],
) -> dict[str, Any]:
    """Couverture par fichier : ce qui est joué, ce qui ne l'est pas.

    Un fichier est JOUÉ si l'un de ces quatre cas se présente :

    - une cible-DOSSIER d'un workflow le contient (pytest collecte
      recursivement le dossier) ;
    - il est une cible-FICHIER d'un workflow ;
    - il est sous un périmètre `test-cwd` (joué depuis son propre cwd --
      matrice ICT) ;
    - il est sous un chemin `CI-EXCLUDED` : DÉCLARÉ exclu, donc connu et
      compte par le cliquet, mais pas joué (le cliquet le dit).

    Le reste est NON JOUÉ : c'est la population invisible que l'EPIC
    nomme. Pour chaque fichier non joué, l'organe nomme la jambe qui
    POURRAIT le prendre (celle qui cite des fichiers du même répertoire),
    ou, a defaut, le point d'entree du cablage.

    L'appelant a déjà MESURÉ : les répertoires joués (`dir_targets`), les
    fichiers cités (`file_targets`), les fichiers de test porteurs d'un item
    collectible (`test_files`). Le module ne lit rien.

    REND {"collected": n, "excluded": n, "unplayed": [...]}.
"""
    # Les workflows qui citent des FICHIERS d'un répertoire : c'est la
    # jambe qui pourrait prendre un fichier voisin non cite.
    legs_by_dir: dict[str, list[str]] = {}
    for target, wfs in file_targets.items():
        legs_by_dir.setdefault(_parent_of(target), []).extend(wfs)

    unplayed: list[dict[str, Any]] = []
    collected = 0
    excluded_count = 0
    for rel, items in test_files.items():
        if any(rel == ex or rel.startswith(ex + "/") for ex in excluded):
            excluded_count += 1
            continue
        leg = None
        for wf, directory in dir_targets:
            if rel.startswith(directory + "/"):
                leg = wf
                break
        if leg is None:
            leg = next((wf for wf in file_targets.get(rel, [])), None)
        if leg is not None:
            collected += 1
            continue
        candidates = sorted(set(legs_by_dir.get(_parent_of(rel), [])))
        unplayed.append({
            "path": rel,
            "items": items,
            "candidates": candidates or [ENTRY_POINT_WORKFLOW],
        })
    return {
        "collected": collected,
        "excluded": excluded_count,
        "unplayed": unplayed,
    }


# --- Le ratchet de la baseline (#25366 T4) ----------------------------------


def judge_inventory_against_baseline(
    unwatched: Sequence[str],
    dupes: Mapping[str, Sequence[str]],
    unplayed: Sequence[str],
    baseline: Mapping[str, Any],
) -> dict[str, Any]:
    """T4 : la dette de la baseline est tolérée, le NOUVEAU rougit.

    - dossier non trié : toléré ssi listé dans la baseline ;
    - basename dupliqué : toléré ssi ses répertoires sur l'arbre sont
      un SOUS-ENSEMBLE de ceux de la baseline — retirer une copie
      (progression T2) verdit, en ajouter une (croissance latérale,
      invisible au simple compte de basenames) rougit ;
    - le sixième sens (convergence CI -> testpaths) n'est PAS baseliné :
      mesuré à zéro sur main (critère 1 tranché en T1), toute récidive
      rougit sans tolérance.

    REND {"failures": [...], "lines": [...]} : les lignes sont les lignes à
    imprimer, DANS L'ORDRE — d'abord les lignes de dette (connue, réduite,
    résorbée), puis, si jamais, le bloc des findings nouveaux. L'organe les
    rend telles quelles ; le module décide de ce qui doit être dit.
"""
    failures: list[str] = []
    lines: list[str] = []

    base_unwatched = set(baseline.get("unwatched", []))
    for d in unwatched:
        if d in base_unwatched:
            lines.append(f"  [baseline] dette connue (tolérée) : {d}")
        else:
            failures.append(
                f"dossier de tests non trié, absent de la baseline : {d}"
            )
    for d in sorted(base_unwatched - set(unwatched)):
        lines.append(f"  [baseline] dette résorbée — régénérer la baseline : {d}")

    base_dupes: dict[str, list[str]] = baseline.get(
        "duplicate_basenames", {}
    )
    for name, dirs in dupes.items():
        if name not in base_dupes:
            failures.append(
                f"basename dupliqué NOUVEAU, absent de la baseline : "
                f"{name} — {', '.join(dirs)}"
            )
            continue
        extra = sorted(set(dirs) - set(base_dupes[name]))
        if extra:
            failures.append(
                f"basename dupliqué en CROISSANCE : {name} porte des "
                f"répertoires absents de la baseline : {', '.join(extra)}"
            )
        else:
            removed = sorted(set(base_dupes[name]) - set(dirs))
            if removed:
                lines.append(
                    f"  [baseline] dette réduite — régénérer la baseline : "
                    f"{name} ({', '.join(removed)} en moins)"
                )
            else:
                lines.append(f"  [baseline] dette connue (tolérée) : {name}")
    for name in sorted(set(base_dupes) - set(dupes.keys())):
        lines.append(f"  [baseline] dette résorbée — régénérer la baseline : {name}")

    base_unplayed = set(baseline.get("unplayed", []))
    for f in unplayed:
        if f in base_unplayed:
            lines.append(f"  [baseline] dette connue (tolérée) : {f}")
        else:
            failures.append(
                "fichier de test non collecté NOUVEAU, absent de la "
                f"baseline : {f}"
            )
    for f in sorted(base_unplayed - set(unplayed)):
        lines.append(f"  [baseline] dette résorbée — régénérer la baseline : {f}")

    if failures:
        lines.append("Ratchet inventaire (#25366 T4) — findings NOUVEAUX :")
        for f in failures:
            lines.append(f"  FAIL {f}")
    elif unwatched or dupes:
        lines.append(
            f"[ok] ratchet : aucun finding nouveau "
            f"({len(unwatched)} dossier(s) non trié(s), "
            f"{len(dupes)} basename(s) dupliqué(s), "
            f"{len(unplayed)} fichier(s) non collecté(s) — dette de "
            "baseline tolérée)"
        )
    return {"failures": failures, "lines": lines}


# --- Les perimetres `test-cwd` (#25366) -------------------------------------


def verify_test_cwd_verdict(
    workflow_texts: Mapping[str, str | None],
    perimeters_by_workflow: Mapping[str, Sequence[str]],
    verbose: bool,
) -> dict[str, Any]:
    """Confronte les périmètres `test-cwd` déclarés au fichier workflow.

    Une entrée de `WORKFLOW_TEST_CWD` est valide si le workflow porte un
    `test-cwd: <dir>` égal au périmètre, ou un couple `test-cwd: <dir>` /
    `test-args: <arg>` de la même entrée de liste dont la jointure normalisée
    donne le périmètre. Les entrées distinctes ne sont jamais croisées.

    L'appelant a déjà MESURÉ : `workflow_texts` associe à chaque workflow
    déclaré le TEXTE de son fichier (`None` si le fichier est absent). Le
    module ne lit rien.

    REND {"problems": [...], "lines": [...]}.
"""
    problems: list[str] = []
    lines: list[str] = []
    for wf_rel, perimeters in perimeters_by_workflow.items():
        text = workflow_texts.get(wf_rel)
        if text is None:
            problems.append(f"workflow déclaré introuvable: {wf_rel}")
            continue
        joints: set[str] = set()
        entry_indent: int | None = None
        fields: dict[str, str] = {}

        def flush_entry() -> None:
            cwd = fields.get("test-cwd")
            if cwd:
                joints.add(posixpath.normpath(cwd))
                arg = fields.get("test-args", "").split()
                if arg and not arg[0].startswith("-"):
                    joints.add(posixpath.normpath(f"{cwd}/{arg[0]}"))

        for line in text.splitlines():
            stripped = line.lstrip(" ")
            if not stripped or stripped.startswith("#"):
                continue
            indent = len(line) - len(stripped)
            if entry_indent is not None and indent <= entry_indent:
                flush_entry()
                fields = {}
                entry_indent = None
            if stripped.startswith("- "):
                entry_indent = indent
                stripped = stripped[2:]
            elif entry_indent is None or indent != entry_indent + 2:
                continue
            match = re.fullmatch(r"(test-cwd|test-args):\s*(.*?)\s*", stripped)
            if match:
                fields[match.group(1)] = match.group(2).strip("\"'")
        flush_entry()
        for perim in perimeters:
            if posixpath.normpath(perim) not in joints:
                problems.append(
                    "périmètre test-cwd déclaré absent du workflow: "
                    f"{wf_rel} -> {perim} (workflow modifié ? mettre à jour "
                    "WORKFLOW_TEST_CWD)"
                )
            elif verbose:
                lines.append(f"  [ok] {wf_rel} joue {perim}")
    return {"problems": problems, "lines": lines}
