"""Lecture de blobs git en UN SEUL processus (``git cat-file --batch``).

Un ``git show <ref>:<chemin>`` par fichier coute un processus. L'organe de
couverture du gate d'axiomes lisait 194 workflows de la sorte -- **465 s**
mesurees le 2026-12-17 sur le clone principal -- et la jambe
``Scripts Tests (CPU)`` de la CI se faisait tuer par le watchdog xdist apres
480 s de silence (#32583).

``git cat-file --batch`` lit tous les blobs demandes dans UN processus et UN
flux. Le flux est lu en **BINAIRE** : git annonce les tailles en OCTETS, et
decouper une chaine decodee decale le curseur des que le fichier contient un
caractere multi-octets (les docs du depot sont accentues).

Les noms d'objets sont passes sur l'**entree standard**, pas dans la ligne de
commande : c'est ce qui rend ce chemin immunise contre la conversion de
chemins MSYS de Git Bash, qui transforme
``origin/main:.github/workflows/main-red-legibility.yml``
en ``origin\\main;.github\\...`` quand l'argument passe par l'argv.

Le module ne depend que de la bibliotheque standard : il est importe par un
organe Lean (``scripts/lean/``) comme par un organe CI (``scripts/ci/``).

Usage :
    from git_batch_blobs import git_blob_contents, git_blobs
"""
from __future__ import annotations

import functools
import os
import subprocess
from pathlib import Path


def split_batch(stdout: bytes, expected: int) -> list[str | None]:
    """Decoupe la sortie de `git cat-file --batch` en contenus de blobs.

    Format par entree : `<sha> <type> <taille>\\n<contenu>\\n`. Un objet
    absent produit une ligne d'en-tete SANS taille : le contenu vaut alors
    `None` et rien n'est a consommer dans le flux.

    Le mot de type n'est pas lu : git le traduit selon la locale de la
    machine (mesure : `blob` rendu `sortie` sur une session francaise), et
    un parseur qui attend `blob` echoue sur un depot sain. Seul le dernier
    jeton, numerique, fait foi.

    La liste rendue a toujours `expected` elements : une sortie tronquee
    est completee par `None` (objet absent), jamais raccourcie -- les
    appelants zippent les noms et les contenus.
    """
    chunks: list[str | None] = []
    pos = 0
    for _ in range(expected):
        end = stdout.find(b"\n", pos)
        if end == -1:
            chunks.append(None)
            break
        header = stdout[pos:end]
        pos = end + 1
        parts = header.split()
        if len(parts) < 3 or not parts[-1].isdigit():
            # entree manquante : rien a consommer dans le flux
            chunks.append(None)
            continue
        size = int(parts[-1])
        chunks.append(stdout[pos:pos + size].decode("utf-8", "replace"))
        pos += size + 1  # le contenu est suivi d'un retour a la ligne
    # Le contrat de longueur est tenu : une sortie tronquee ne doit pas
    # faire disparaitre des corps en silence chez les appelants qui
    # zippent les noms et les contenus. Un manque vaut `None`, comme un
    # objet absent.
    while len(chunks) < expected:
        chunks.append(None)
    return chunks


def git_blob_contents(root: Path, specs: list[str]) -> list[str | None]:
    """Contenu de chaque objet nomme par ``specs``, dans l'ordre des specs.

    Un ``spec`` est un nom d'objet git complet : ``<rev>:<chemin>`` pour un
    fichier a une revision, ``<sha>^:<chemin>`` pour la version d'avant un
    commit, ``<sha>`` pour un objet nu. Un objet absent vaut ``None`` -- la
    reponse reste alignee sur les specs.

    Les specs sont envoyees sur l'entree standard : une seule requete, une
    seule reponse, une seule connexion.
    """
    if not specs:
        return []
    requetes = "".join(f"{spec}\n" for spec in specs)
    proc = subprocess.run(
        ["git", "cat-file", "--batch"], cwd=str(root),
        input=requetes.encode("utf-8"), capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"git cat-file en echec : {proc.stderr.decode('utf-8', 'replace').strip()}")
    return split_batch(proc.stdout, len(specs))


def git_blobs(root: Path, ref: str, paths: list[str]) -> dict[str, str]:
    """Contenu des fichiers ``paths`` a la revision ``ref``, en un seul ``git``.

    Un blob absent de la revision est absent du dictionnaire (le fichier
    n'existait pas a cette revision).
    """
    if not paths:
        return {}
    contents = git_blob_contents(root, [f"{ref}:{p}" for p in paths])
    return {path: content for path, content in zip(paths, contents)
            if content is not None}


@functools.lru_cache(maxsize=None)
def git_tree_entries(root: Path, ref: str) -> frozenset[str]:
    """Every path present in the tree of ``ref`` (files AND directories).

    ONE ``git ls-tree -r -t`` replaces one ``git ls-tree`` per probed path:
    the tree of a ref cannot change within a run, so the answer is memoized.
    """
    env = {**os.environ, "MSYS_NO_PATHCONV": "1"}
    proc = subprocess.run(
        # `core.quotePath=false` : `ls-tree` emet des chemins, ils doivent
        # sortir litteralement (le meme drapeau que les autres organes de
        # `scripts/ci/` qui emettent des chemins).
        ["git", "-c", "core.quotePath=false", "ls-tree", "-r", "-t", "--name-only", ref],
        cwd=str(root), capture_output=True, env=env,
    )
    listed = proc.stdout.decode("utf-8", "replace")
    return frozenset(p for p in listed.split("\n") if p)
