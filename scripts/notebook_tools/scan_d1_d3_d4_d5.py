"""Detecteur Phase 1 EPIC #9768 -- degeneration numerique sur commits non-substantiels.

Cible 4 categories documentees dans l'EPIC #9768 (parent issue de l'audit
forensic Phase 0 tranche ICT/IIT, issue #9787) :

  D1  Provenance orpheline
      Un nombre publie dans la prose (cellule markdown ou commentaire) n'est
      PAS reproductible depuis les outputs Jupyter actuellement commits sur
      la meme branche. Cas-type : un mainteneur ecrivant "Phi = 0.69" en prose
      alors que l'execution produit Phi = 0.42, sans mise a jour conjointe.

  D3  Restauration partielle
      Un commit dont le sujet mentionne "restore" / "revert" retablit des
      outputs numeriques QUI DIFFERENT des valeurs d'avant la perte.
      Cas-type : un git checkout sur un commit anterieur suivi d'un commit
      "restore" qui ne pointe pas exactement sur le meme contenu.

  D4  Rename transportant une valeur
      Un rename/move (git log --follow) qui deplace une valeur numerique
      d'un contexte a un autre. Cas-type : un notebook deplace de
      `recherche/` vers `production/` conserve les outputs mais le lecteur
      attend la rigueur de production alors que les resultats etaient
      exploratoires.

  D5  Coquille silencieuse
      Delta numerique IMPORTANT (seuil 20% relatif sur la mediane de sortie)
      sur un diff de source MINUSCULE (e.g. 1 caractere corrige) qui ne leve
      aucune exception mais degrade silencieusement le resultat.
      Cas-type : `np.linspace(0, 1, 100)` -> `np.linspace(0, 1, 10)` change
      la granularite sans prevenir ; `range(100)` -> `range(10)` pareil.

Conception
----------
Le detecteur combine 3 signaux :

  1. **Signature numerique** : mediane + ecart-type + count des nombres
     extraits des outputs Jupyter (texte plain). Toute modification de la
     signature au-dela de 5% entre 2 revisions consecutives est un saut.

  2. **Classification du commit** : `git log --format=%s` permet d'identifier
     les commits "non-substantiels" (prefixe fix/, docs/, chore/, etc.) qui
     ne sont PAS censes modifier les outputs.

  3. **Provenance HEAD** : pour D1, le verdict exige que les nombres cites
     en prose soient presents dans les outputs HEAD avec une tolerance.

Le verdict final est l'union des 4 detecteurs : SAIN si aucun signal,
D1+/D3+/D4+/D5+ si un seul signal, MIXED si plusieurs, INDETERMINE si
donnees insuffisantes (notebook jamais execute, ou <2 revisions).

Couche de detection
-------------------
La couche de DETECTION pure (extraction des nombres, classification des
commits, detecteurs D1/D3/D4/D5, contraction des revisions, mise en forme
texte) vit dans scripts/notebook_tools/d1_d3_d4_d5_detect.py (#26364, tranche
T7). Cet organe garde la LECTURE (git, BlobReader, repertoire), le CLI et la
sortie ; il re-exporte les noms extraits pour que son espace de noms et son
comportement observable restent inchanges.

Note methodologique
-------------------
Ce script ne **declare jamais** ce qu'il faut corriger -- chaque verdict
D1+/D3+/D4+/D5+ est un **point de depart d'investigation**. Un D3+ peut
etre un artefact de git filter-branch, un D5+ peut etre une correction
volontaire documentee ailleurs. Le jugement reste humain / review-bot.

Mode CI
-------
    python scan_d1_d3_d4_d5.py MyIA.AI.Notebooks/IIT/ICT-Series/ --check

Exit 1 si au moins un verdict D1+/D3+/D4+/D5+ (mode CI strict).
Exit 0 sinon (verdict SAIN ou INDETERMINE uniquement).

Conformite harnais
------------------
- Regle F (env repair not bypass) : 0 dependance externe (Python 3.10+ stdlib).
- audit-cross-source-distillation R1 : verdict stdout/JSON, JAMAIS de rapport
  AUDIT-D*.md commite dans l'arbre.
- catalog-pr-hygiene R1 : 0 modification catalogue (le script lit, n'ecrit pas).
- C.1 : 0 erreur volontaire (pas de `raise NotImplementedError` etc.).

Voir aussi
----------
- EPIC #9768 : taxonomie complete de la degeneration
- Issue #9787 (Phase 0 tranche ICT/IIT) : calibration empirique du seuil
- scripts/notebook_tools/forensic_scan.py : orthogonal (cat. A/B/C/D/E execution)
- scripts/notebook_tools/regression_scan.py : orthogonal (axis-2 SOFT markers)
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from dataclasses import asdict
from pathlib import Path
from typing import Iterable, Sequence

# #26364 (tranche T7) : la COUCHE DE DETECTION sort dans
# scripts/notebook_tools/d1_d3_d4_d5_detect.py, un module NEUF et PUR :
# l'organe lit (git, BlobReader, repertoire) et parle au CLI, le module
# decide. Les noms extraits restent accessibles depuis l'organe : rien ne
# change pour les scripts qui l'importent ni pour les tests.
if __package__:
    from .d1_d3_d4_d5_detect import (
        D1_ORPHAN_RATIO_THRESHOLD,
        D1_PROSE_MAX,
        D1_PROSE_MIN,
        D1_PROXIMITY_ABS,
        D1_PROXIMITY_REL,
        MAX_NUMBER_VALUE,
        MEDIAN_FLOOR_FOR_JUMP,
        MIN_NUMBER_VALUE,
        NON_SUBSTANTIAL_PREFIXES,
        REEXEC_MARKERS,
        RELATIVE_JUMP_THRESHOLD,
        RENAME_VERBS,
        RESTORE_VERBS,
        SIGNATURE_CHANGE_THRESHOLD,
        ForensicFinding,
        NotebookForensic,
        NotebookRevision,
        NumericSignature,
        _FR_NUMBER_RE,
        _HTML_TAG_RE,
        _NUMBER_RE,
        _documents_reexecution,
        _extract_numbers_from_html,
        _extract_numbers_from_text,
        _has_rename_verb,
        _has_restore_verb,
        _is_non_substantial,
        build_revisions,
        detect_d1_in_notebook_json,
        detect_d3,
        detect_d4,
        detect_d5,
        extract_output_numbers,
        extract_prose_numbers,
        forensic_verdict,
        parse_git_log,
        render_text,
    )
else:
    # `python -I` (implies `-P` depuis 3.11) et `PYTHONSAFEPATH=1`
    # retirent le dossier du script de `sys.path` : le module voisin
    # serait introuvable. Meme geste que `catalog_technologies.py`.
    _HERE = Path(__file__).resolve().parent
    if str(_HERE) not in sys.path:
        sys.path.insert(0, str(_HERE))
    from d1_d3_d4_d5_detect import (
        D1_ORPHAN_RATIO_THRESHOLD,
        D1_PROSE_MAX,
        D1_PROSE_MIN,
        D1_PROXIMITY_ABS,
        D1_PROXIMITY_REL,
        MAX_NUMBER_VALUE,
        MEDIAN_FLOOR_FOR_JUMP,
        MIN_NUMBER_VALUE,
        NON_SUBSTANTIAL_PREFIXES,
        REEXEC_MARKERS,
        RELATIVE_JUMP_THRESHOLD,
        RENAME_VERBS,
        RESTORE_VERBS,
        SIGNATURE_CHANGE_THRESHOLD,
        ForensicFinding,
        NotebookForensic,
        NotebookRevision,
        NumericSignature,
        _FR_NUMBER_RE,
        _HTML_TAG_RE,
        _NUMBER_RE,
        _documents_reexecution,
        _extract_numbers_from_html,
        _extract_numbers_from_text,
        _has_rename_verb,
        _has_restore_verb,
        _is_non_substantial,
        build_revisions,
        detect_d1_in_notebook_json,
        detect_d3,
        detect_d4,
        detect_d5,
        extract_output_numbers,
        extract_prose_numbers,
        forensic_verdict,
        parse_git_log,
        render_text,
    )


# --------------------------------------------------------------------------- #
#  Git plumbing
# --------------------------------------------------------------------------- #


def _run_git(args: Sequence[str], cwd: str) -> str:
    """Execute une commande git dans cwd, retourne stdout."""
    result = subprocess.run(
        ["git", *args],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
        encoding="utf-8",
        errors="replace",
    )
    if result.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} failed ({result.returncode}): {result.stderr[:300]}"
        )
    return result.stdout


def get_revisions(notebook: str, repo: str) -> list[tuple[str, str]]:
    """Retourne [(sha, subject)] pour un notebook, en suivant les renames."""
    fmt = "%H%x1f%s"  # SHA + subject, separateur unit (0x1f)
    out = _run_git(
        ["log", "--follow", f"--format={fmt}", "--", notebook],
        cwd=repo,
    )
    return parse_git_log(out)


class BlobReader:
    """Lecteur de blobs git adosse a un unique `git cat-file --batch`.

    `git show <sha>:<chemin>` lance un processus git par revision lue. Sur une
    famille de quelques centaines de carnets, ce sont des milliers de
    lancements qui dominent le cout du scan : mesure du 2026-11-26 sur les
    quatre familles de l'inventaire D4 (#24292) = `rc=124` (timeout), l'organe
    n'ayant rien arbitre. `git cat-file --batch` sert **exactement les memes
    blobs** depuis un seul processus ; le travail d'extraction est inchange,
    seule la maniere de le demander a git change.

    Le lecteur n'est pas thread-safe et ne se partage pas entre depots : un
    lecteur par `--repo`, referme par `close()`.
    """

    def __init__(self, cwd: str) -> None:
        self.cwd = cwd
        self._proc = subprocess.Popen(
            ["git", "cat-file", "--batch"],
            cwd=cwd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )

    def read(self, spec: str) -> str:
        """Retourne le contenu texte de `spec` (`<sha>:<chemin>` ou `HEAD:<chemin>`).

        Leve `RuntimeError` si git ne connait pas l'objet -- meme contrat que
        `_run_git`, dont les appelants actuels dependent (un carnet absent a
        une revision donnee est un cas normal, pas une panne).
        """
        stdin, stdout = self._proc.stdin, self._proc.stdout
        if stdin is None or stdout is None:
            raise RuntimeError("git cat-file --batch : flux indisponible")
        stdin.write((spec + "\n").encode("utf-8"))
        stdin.flush()
        header = stdout.readline()
        if not header:
            raise RuntimeError(f"git cat-file --batch : flux ferme sur {spec}")
        tokens = header.decode("utf-8", errors="replace").rstrip("\n").split(" ")
        if len(tokens) != 3:
            # `<spec> missing` / `<spec> ambiguous` : l'objet n'existe pas.
            raise RuntimeError(
                f"git cat-file --batch : {' '.join(tokens)} ({spec})"
            )
        size = int(tokens[2])
        data = stdout.read(size)
        stdout.read(1)  # saut de ligne de fin d'objet
        return data.decode("utf-8", errors="replace")

    def close(self) -> None:
        stdin, stdout = self._proc.stdin, self._proc.stdout
        try:
            if stdin is not None:
                stdin.close()
        finally:
            if stdout is not None:
                stdout.close()
            self._proc.wait(timeout=30)

    def __enter__(self) -> "BlobReader":
        return self

    def __exit__(self, *_exc) -> None:
        self.close()


def read_notebook_at_revision(
    notebook: str, sha: str, repo: str, reader: BlobReader | None = None
) -> str:
    """Retourne le contenu JSON d'un notebook a une revision donnee."""
    if reader is not None:
        return reader.read(f"{sha}:{notebook}")
    return _run_git(["show", f"{sha}:{notebook}"], cwd=repo)


def get_current_outputs(
    notebook: str, repo: str, reader: BlobReader | None = None
) -> str:
    """Retourne le contenu brut de la version actuelle (HEAD) du notebook."""
    if reader is not None:
        return reader.read(f"HEAD:{notebook}")
    return _run_git(["show", f"HEAD:{notebook}"], cwd=repo)


# --------------------------------------------------------------------------- #
#  Detecteurs : enveloppes de lecture et de delegation au noyau pur
# --------------------------------------------------------------------------- #


def detect_d1(
    notebook: str, repo: str, reader: BlobReader | None = None
) -> list[ForensicFinding]:
    """D1 : provenance orpheline (lecture HEAD, decision dans le module pur).

    Un nombre publie dans la prose (cellule markdown) n'est PAS present dans
    les outputs HEAD. Strategie : extraire (a) tous les nombres des cellules
    markdown HEAD, (b) tous les nombres des outputs code HEAD, puis verifier
    que chaque nombre prose a un candidat proche dans outputs ( tolerance 1%
    relatif ou absolu 1e-6).
    """
    try:
        head_json = get_current_outputs(notebook, repo, reader)
    except RuntimeError:
        return []
    return detect_d1_in_notebook_json(head_json)


# --------------------------------------------------------------------------- #
#  Orchestration
# --------------------------------------------------------------------------- #


def _build_revisions(
    notebook: str, repo: str, reader: BlobReader | None = None
) -> list[NotebookRevision]:
    """Construit la liste des NotebookRevision pour un notebook (chrono, ancien->recent).

    get_revisions reflete l'ordre natif de git log (recent -> ancien),
    mais les detecteurs D3/D4/D5 comparent chaque commit a revisions[i-1]
    en supposant que c'est son **predecesseur chronologique** (l'etat herite).
    En ordre recent->ancien, revisions[i-1] est le voisin *plus recent* --
    la derive d'un commit posterieur est alors attribuee a tort a un commit
    anterieur innocent (FP massifs : ~90% sur les familles maturees, EPIC #9768
    Phase 0). On retourne donc la liste en chrono (ancien -> recent) pour que
    revisions[i-1] designe bien le vrai predecesseur. (get_revisions n'a
    qu'un seul appelant : ce point d'etranglement.)

    La lecture de chaque blob reste ici ; la contraction des structures est
    confiee a build_revisions (module pur).
    """
    revs_meta = get_revisions(notebook, repo)
    revs_meta = list(reversed(revs_meta))  # ancien -> recent
    entries: list[tuple[str, str, str | None]] = []
    for sha, subject in revs_meta:
        try:
            nb_json: str | None = read_notebook_at_revision(notebook, sha, repo, reader)
        except RuntimeError:
            nb_json = None
        entries.append((sha, subject, nb_json))
    return build_revisions(entries)


def forensic_scan(
    notebook: str, repo: str, reader: BlobReader | None = None
) -> NotebookForensic:
    """Verdict complet pour un notebook : D1 + D3 + D4 + D5."""
    revs = _build_revisions(notebook, repo, reader)
    findings: list[ForensicFinding] = []
    findings.extend(detect_d1(notebook, repo, reader))
    findings.extend(detect_d3(revs))
    findings.extend(detect_d4(revs))
    findings.extend(detect_d5(revs))
    return forensic_verdict(notebook, len(revs), findings)


def forensic_scan_paths(
    notebooks: Iterable[str], repo: str, reader: BlobReader | None = None
) -> list[NotebookForensic]:
    """Verdict pour une liste de notebooks."""
    return [forensic_scan(nb, repo, reader) for nb in notebooks]


def forensic_scan_directory(
    directory: str, repo: str, reader: BlobReader | None = None
) -> list[NotebookForensic]:
    """Verdict pour tous les notebooks d'un repertoire (recursive).

    Couvre les fichiers *.ipynb. Les sous-repertoires archives (commencant
    par `_` ou nommes `archive`/`_archive`) sont exclus par convention.
    """
    base = Path(repo) / directory
    if not base.exists():
        return []
    notebooks = sorted(
        str(p.relative_to(repo)).replace("\\", "/")
        for p in base.rglob("*.ipynb")
        if not any(part.startswith("_") or part in ("archive", "node_modules")
                   for part in p.relative_to(base).parts)
    )
    return forensic_scan_paths(notebooks, repo, reader)


# --------------------------------------------------------------------------- #
#  CLI
# --------------------------------------------------------------------------- #


def _build_arg_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Detecteur Phase 1 EPIC #9768 : D1/D3/D4/D5 sur notebooks Jupyter."
    )
    p.add_argument(
        "targets",
        nargs="*",
        help="Fichiers .ipynb ou repertoires (recursive). Vide = stdin interactif.",
    )
    p.add_argument(
        "--repo",
        default=".",
        help="Chemin du worktree git (defaut : cwd).",
    )
    p.add_argument(
        "--format",
        choices=["text", "json"],
        default="text",
        help="Format de sortie (defaut : text).",
    )
    p.add_argument(
        "--check",
        action="store_true",
        help="Mode CI : exit 1 si au moins un verdict D1+/D3+/D4+/D5+/MIXED.",
    )
    return p


def main(argv: Iterable[str] | None = None) -> int:
    parser = _build_arg_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)

    if not args.targets:
        parser.error("au moins un fichier .ipynb ou repertoire requis")

    repo = args.repo
    all_results: list[NotebookForensic] = []
    # Un seul `git cat-file --batch` pour tout le run : c'est ce qui remplace
    # le lancement d'un processus git par revision lue (cf. BlobReader).
    with BlobReader(repo) as reader:
        for target in args.targets:
            target_path = Path(repo) / target
            if target_path.is_dir():
                all_results.extend(forensic_scan_directory(target, repo, reader))
            elif target_path.is_file() and target.endswith(".ipynb"):
                all_results.append(forensic_scan(target, repo, reader))
            else:
                print(f"[warn] cible ignoree (pas un .ipynb ni repertoire) : {target}",
                      file=sys.stderr)

    if args.format == "json":
        out = json.dumps(
            [asdict(r) for r in all_results],
            indent=2,
            ensure_ascii=False,
        )
        print(out)
    else:
        print(render_text(all_results))

    if args.check:
        n_pathological = sum(1 for r in all_results if r.is_pathological)
        return 1 if n_pathological > 0 else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
