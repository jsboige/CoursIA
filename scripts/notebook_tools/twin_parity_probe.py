#!/usr/bin/env python3
"""Sonde de joignabilite d'un blob enregistre -- module frere de check_twin_parity.

`check_twin_parity.py` est epingle (plafond de lignes, cliquet de
`scripts/ci/script_size_ceilings.d/`) : la SONDE y vit depuis #11919, et son
cout meritait d'y etre regle. Ce module la porte, comme `twin_parity_base`
porte la decision de no-op d'`--update` : l'organe est INJECTE en parametre
(`organ`), ce module ne l'importe pas -- aucun cycle d'import, aucune double
identite.

Deux sondes, dans cet ordre :

- la sonde **RESTREINTE AU CHEMIN** du carnet
  (`git rev-list --objects --missing=print <commit> -- <chemin>`) : la
  question posee par `--verify-recorded-sha` porte sur UN chemin, pas sur
  tout l'historique ;
- la sonde de **TOUT L'HISTORIQUE** (`git rev-list --objects --missing=print
  <commit>`), qui fait foi : elle est la seule a voir un blob porte par un
  AUTRE chemin (un renommage suivi d'une modification).

Mesures (poste Windows, clone partiel `blob:none`, 2026-12-17, issue #32699) :
`rev-list --objects --missing=print HEAD` = **144 s** pour 263 512 objets ; la
meme commande restreinte au chemin du carnet = **5 s** pour 21 lignes, et elle
liste le blob courant ET le blob anterieur de ce meme chemin -- l'appartenance
se lit de la meme facon. La sonde restreinte est donc un raccourci, jamais un
changement de critere : quand elle ne voit pas le blob, l'organe retombe sur
la sonde de tout l'historique, qui seule fait foi.

Une mesure IMPOSSIBLE (git en erreur) ne rend pas un verdict : elle leve
`MesureIndisponible`. Rendre « non joignable » sur une mesure avortee
produirait un faux MISMATCH -- un rouge de l'organe, alors que rien n'a ete
mesure. L'organe attrape cette exception et rend rc 3 (aucun verdict), comme
il le fait pour une borne de delai depassee.
"""
from __future__ import annotations

from pathlib import Path


class MesureIndisponible(RuntimeError):
    """La mesure de joignabilite n'a pas pu etre faite : aucun verdict."""


def _sha_ensemble(lignes: str) -> set[str]:
    """L'ensemble des SHA d'objets lisibles dans une sortie `rev-list`.

    Chaque ligne est "<sha>", "<sha> <chemin>" ou, pour un objet absent du
    clone partiel, "?<sha>" : l'absence se lit de la meme facon.
    """
    return {ligne.lstrip("?").split(" ", 1)[0]
            for ligne in (lignes or "").splitlines() if ligne.strip()}


def _rev_list(organ, repo_root: Path, commit: str, rel_path: str | None,
              borne: int) -> set[str]:
    """Les objets joignables depuis `commit`, restreints a `rel_path` ou non."""
    args = ["git", "rev-list", "--objects", "--missing=print", commit]
    if rel_path:
        args += ["--", rel_path]
    r = organ._run_git(args, cwd=str(repo_root), timeout=borne)
    if r.returncode != 0:
        raise MesureIndisponible(
            "mesure de joignabilite impossible : "
            f"`{' '.join(args)}` a repondu en erreur (rc {r.returncode}). "
            "Aucun verdict n'est rendu pour ce controle : un blob declare "
            "non joignable sur une mesure avortee serait un faux MISMATCH."
        )
    return _sha_ensemble(r.stdout)


def _memo_chemin(organ, repo_root: Path, commit: str, rel_path: str) -> set[str]:
    """Memo des objets joignables par un chemin, indexe par (depot, commit, chemin)."""
    key = (str(repo_root), commit, rel_path)
    memo = organ._REACHABLE_PATH_OBJECTS
    if key not in memo:
        memo[key] = _rev_list(organ, repo_root, commit, rel_path,
                              organ._GIT_PATH_TIMEOUT_S)
    return memo[key]


def _memo_historique(organ, repo_root: Path, commit: str) -> set[str]:
    """Memo des objets joignables depuis `commit`, indexe par (depot, commit)."""
    key = (str(repo_root), commit)
    memo = organ._REACHABLE_OBJECTS
    if key not in memo:
        memo[key] = _rev_list(organ, repo_root, commit, None,
                              organ._GIT_HISTORY_TIMEOUT_S)
    return memo[key]


def blob_joignable(organ, repo_root: Path, blob_sha: str, ref: str = "HEAD",
                   rel_path: str | None = None) -> bool:
    """Vrai si `blob_sha` est accessible depuis `ref` (= un commit ancetre).

    Discrimination cle du fix #11919 : un squash-merge peut re-hasher le git
    blob SHA d'un notebook sans toucher le contenu didactique. Le recorded
    `python_sha`/`csharp_sha` pointe alors sur un blob qui n'est PLUS ancre
    d'aucun commit accessible (orphelin par squash). Mais un cas distinct --
    metadata-only drift (Sudoku-08/14 BDD, design-gate #9399 critere 2) --
    produit lui aussi un recorded blob SHA divergent de HEAD (le `_git_blob_sha`
    actuel change quand `nb["metadata"]` change, meme si `content_*_sha` est
    preserve). Les deux cas ont la MEME signature sur `rec_X != cur_X`, mais le
    deuxieme n'est PAS un orphelin : son blob reste accessible (il est
    reference par un commit ancetre de HEAD, juste pas le commit HEAD
    lui-meme).

    La discrimination : `git rev-list --objects <ref>` enumere les blobs
    reference par les commits accessibles depuis `<ref>`. Si `blob_sha` y
    figure, c'est un metadata-only drift (pas un orphelin). Sinon, c'est un
    orphelin par squash : le rebaseline doit le corriger.

    `rel_path` restreint la premiere sonde au chemin du carnet : la question
    porte sur UN chemin, et le parcours de tout l'historique coutait 144 s
    sur un clone partiel la ou le chemin coutait 5 s (#32699). Le resultat
    reste le meme : quand la sonde restreinte ne voit pas le blob, la sonde
    de tout l'historique -- seule a voir un blob porte par un autre chemin
    (un renommage suivi d'une modification) -- fait foi.

    Clone partiel : les workflows font leur checkout avec `filter: blob:none`.
    Sans option, `rev-list --objects` y rapatrie un par un chaque blob absent
    de l'historique (mesure du 2026-10-14 : 8 slots sur 10 bloques de 45 min a
    4 h dans ce seul appel). `--missing=print` liste ces blobs sous la forme
    `?<sha>` sans les telecharger ; l'appartenance se lit de la meme facon.
    """
    if not blob_sha or len(blob_sha) != 40:
        return False
    head = organ._run_git(
        ["git", "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"],
        cwd=str(repo_root),
    )
    if head.returncode != 0:
        return False
    commit = head.stdout.strip()
    if rel_path and blob_sha in _memo_chemin(organ, repo_root, commit, rel_path):
        return True
    return blob_sha in _memo_historique(organ, repo_root, commit)
