#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Temoin de la racination de la livraison du catalogue (issue #26198).

Le defaut
----------
Le cron `catalog-cron.yml` re-racine sa branche de livraison sur
`origin/main` **au debut** du job, puis regenere le catalogue (47 min
mesurees, run 51313007709) avant de pousser. Entre les deux, `main` avance :
la tete poussee est un **frere** de `main`, et la PR de livraison est
evaluee par une fusion a trois branche sur une base perimee. Les fichiers
que **deux acteurs** ecrivent (`_quarto.yml`, `docs/curriculum/*.md` --
le cron d'un cote, les PR de renommage de l'autre) conflit alors sur les
memes lignes, et la livraison ne descend plus sur `main` (echec quotidien
de l'organe de la promesse depuis le 2026-12-20).

Ce test est le temoin de la correction : il construit le scenario, verifie
que la procedure **d'avant** laisse une PR en conflit, puis que la
procedure **d'apres** (`scripts/ci/catalog_delivery_reroot.py`) laisse une
branche qui **contient** `main` comme ancetre -- donc une avancee rapide,
jamais `CONFLICTING`.

Il est rejouable hors ligne :

    python -m pytest scripts/tests/test_catalog_delivery_reroot.py -q
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
REROOT = REPO_ROOT / "scripts" / "ci" / "catalog_delivery_reroot.py"


def _git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(repo),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if check and proc.returncode != 0:
        raise AssertionError(
            f"git {' '.join(args)} -> rc={proc.returncode} : {proc.stderr.strip()}"
        )
    return proc


def _write(repo: Path, path: str, content: str) -> None:
    target = repo / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(content, encoding="utf-8")


def _make_repo(tmp_path: Path, base_quarto: str = "render:\n  - a.txt\n") -> Path:
    """Depot minimal : une branche `main`, une branche de livraison."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "--initial-branch=main")
    _git(repo, "config", "user.name", "test")
    _git(repo, "config", "user.email", "test@example.invalid")

    # Un contenu, et le fichier genere que le cron regenere.
    _write(repo, "a.txt", "contenu\n")
    _write(repo, "_quarto.yml", base_quarto)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "etat initial")

    # La branche de livraison : re-racotee sur main, puis regeneree.
    _git(repo, "checkout", "-B", "chore/catalog-refresh-pending")
    _write(repo, "_quarto.yml", "render:\n  - a.txt\n  - b.txt\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "chore(catalog): regeneration")
    _git(repo, "checkout", "main")
    return repo


def _advance_main_with_rename(repo: Path) -> None:
    """`main` avance et touche le fichier genere -- comme une PR de renommage.

    C'est le geste qui produit le conflit : le renommage edite `render.yml`
    a la main (le fichier genere que le cron possede), sur les memes lignes
    que la regeneration.
    """
    _git(repo, "mv", "a.txt", "b.txt")
    _write(repo, "_quarto.yml", "render:\n  - b.txt\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "renommage + edition du fichier genere")


def _run_reroot(repo: Path, *extra: str) -> tuple[int, dict]:
    proc = subprocess.run(
        [
            sys.executable,
            str(REROOT),
            "--repo",
            str(repo),
            "--main-ref",
            "main",
            "--branch",
            "chore/catalog-refresh-pending",
            "--no-fetch",
            "--no-generators",
            "--json",
            *extra,
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    payload: dict = {}
    if proc.stdout.strip():
        payload = json.loads(proc.stdout.strip().splitlines()[-1])
    return proc.returncode, payload


def _merge_is_clean(repo: Path, branch: str, base: str = "main") -> bool:
    """La branche peut-elle etre fusionnee sans conflit ?"""
    proc = _git(
        repo, "merge-tree", "--write-tree", branch, base, check=False
    )
    return proc.returncode == 0


def test_before_the_fix_the_delivery_conflicts(tmp_path: Path) -> None:
    """La procedure d'avant (re-racine au debut, regenere, pousse) conflicte."""
    repo = _make_repo(tmp_path)
    _advance_main_with_rename(repo)

    assert not _merge_is_clean(repo, "chore/catalog-refresh-pending"), (
        "le scenario ne reproduit plus le defaut : la livraison d'avant "
        "serait deja sans conflit"
    )
    # La tete poussee n'est pas un descendant de main : la PR est en conflit.
    assert _git(
        repo, "merge-base", "--is-ancestor", "main", "chore/catalog-refresh-pending",
        check=False,
    ).returncode != 0


def test_reroot_makes_the_delivery_a_fast_forward(tmp_path: Path) -> None:
    """Apres la racination, la branche contient `main` : plus de conflit."""
    repo = _make_repo(tmp_path)
    _advance_main_with_rename(repo)

    code, payload = _run_reroot(repo)
    assert code == 0, payload
    assert payload.get("action") == "rerooted"
    assert payload.get("conflicts"), "le scenario ne produisait pas de conflit"

    # L'etape de commit du workflow conclut la fusion.
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "chore(catalog): scheduled auto-regenerate")

    assert _git(
        repo, "merge-base", "--is-ancestor", "main", "chore/catalog-refresh-pending",
        check=False,
    ).returncode == 0, "la branche ne contient pas main : la PR resterait en conflit"
    assert _merge_is_clean(repo, "chore/catalog-refresh-pending")

    # Le travail de `main` n'est pas reverti : le renommage est la.
    assert (repo / "b.txt").exists()
    assert not (repo / "a.txt").exists()


def test_reroot_is_idempotent_when_main_did_not_move(tmp_path: Path) -> None:
    """Branche deja a jour : l'organe ne touche a rien et le dit."""
    repo = _make_repo(tmp_path)

    code, payload = _run_reroot(repo)
    assert code == 0, payload
    assert payload.get("action") == "already-current"


def test_reroot_refuses_a_dirty_tree(tmp_path: Path) -> None:
    """L'ordre reel du workflow : une regeneration non commitee fait echouer l'organe.

    Piege mesure le 23/12 (revue de la PR #34212) : appele avant l'etape de
    commit du workflow, l'organe voyait l'arbre sale, git refusait la fusion
    (« local changes would be overwritten »), aucun chemin n'etait en conflit
    -- et l'organe rendait `rerooted` avec le code 0. Un echec sans conflit
    est un echec.
    """
    repo = _make_repo(tmp_path)
    _advance_main_with_rename(repo)

    # La regeneration laisse les fichiers laisses non commites.
    _git(repo, "checkout", "chore/catalog-refresh-pending")
    _write(repo, "_quarto.yml", "render:\n  - a.txt\n  - b.txt\n  - c.txt\n")

    code, payload = _run_reroot(repo)
    assert code == 1, payload
    assert "modifications non commitees" in payload.get("error", "")
    assert payload.get("action") != "rerooted"

    # Aucune fusion n'a ete tentee : pas de `MERGE_HEAD` laisse derriere.
    assert not (repo / ".git" / "MERGE_HEAD").exists()


def test_conflicts_are_resolved_by_hunk(tmp_path: Path) -> None:
    """La resolution se fait par bloc : le travail de `main` hors conflit survit.

    Reprise de la revue de #34212 : notre version du fichier **entier**
    (`git show :2:<chemin>`) perdait les lignes que `main` avait changees
    ailleurs dans le meme fichier ; la resolution par bloc
    (`git merge-file --ours`) les garde.
    """
    base = (
        "render:\n  - a.txt\n"
        "middle:\n  - m1\n  - m2\n  - m3\n  - m4\n"
        "footer:\n  - z\n"
    )
    repo = _make_repo(tmp_path, base_quarto=base)

    # Notre version change le bloc `render` (conflit avec `main`).
    _git(repo, "checkout", "chore/catalog-refresh-pending")
    _write(
        repo,
        "_quarto.yml",
        "render:\n  - a.txt\n  - b.txt\n"
        "middle:\n  - m1\n  - m2\n  - m3\n  - m4\n"
        "footer:\n  - z\n",
    )
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "la livraison change le bloc render")
    _git(repo, "checkout", "main")

    # `main` change le meme bloc (conflit) ET ajoute une ligne dans le bloc
    # `footer` (hors conflit) : elle doit survivre a la resolution.
    _write(
        repo,
        "_quarto.yml",
        "render:\n  - b.txt\n"
        "middle:\n  - m1\n  - m2\n  - m3\n  - m4\n"
        "footer:\n  - z\n  - y\n",
    )
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "main touche le fichier genere")

    code, payload = _run_reroot(repo)
    assert code == 0, payload
    assert payload.get("conflicts"), "le scenario ne produisait pas de conflit"

    merged = (repo / "_quarto.yml").read_text(encoding="utf-8")
    # Le bloc en conflit est pris a notre version...
    assert "render:\n  - a.txt\n  - b.txt\n" in merged
    # ...et la ligne ajoutee par `main` hors conflit est conservee.
    assert "footer:\n  - z\n  - y\n" in merged


def test_reroot_refuses_a_conflict_outside_the_generated_set(tmp_path: Path) -> None:
    """Un conflit hors perimetre genere annule la fusion : fail-CLOSED."""
    repo = _make_repo(tmp_path)
    _write(repo, "notes.md", "notes\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "notes")

    # La branche de livraison touche aussi `notes.md` : sans cela, le
    # changement de `main` se fusionnerait sans conflit.
    _git(repo, "checkout", "chore/catalog-refresh-pending")
    _write(repo, "notes.md", "notes\nrelit par la livraison\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "la livraison relit les notes")
    _git(repo, "checkout", "main")

    # `main` touche le meme fichier, sur les memes lignes.
    _write(repo, "notes.md", "notes\nmodifie par main\n")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-m", "edition de notes")
    _advance_main_with_rename(repo)

    code, payload = _run_reroot(repo)
    assert code == 1, payload
    assert "conflit de fusion hors perimetre genere" in payload.get("error", "")

    # La fusion est annulee : pas de `MERGE_HEAD` laisse derriere.
    assert not (repo / ".git" / "MERGE_HEAD").exists()


def test_les_travaux_du_catalogue_liberent_les_runs_gares() -> None:
    """Une poussee du bot gare les runs de la nouvelle tete (#34401).

    Les deux travaux qui poussent `chore/catalog-refresh-pending` doivent donc
    appeler l'organe de liberation APRES leur poussee, avec le droit de le
    faire. Sans cela la PR de livraison reste bloquee sans check requis : c'est
    ce qui est arrive a #32823 a chaque re-enracinement.
    """
    workflows = REPO_ROOT / ".github" / "workflows"
    for nom in ("catalog-cron.yml", "catalog-delivery-reroot.yml"):
        texte = (workflows / nom).read_text(encoding="utf-8")
        poussee = texte.rfind("push --force-with-lease")
        liberation = texte.rfind("run: python3 scripts/ci/release_parked_runs.py")
        assert poussee != -1, nom
        assert liberation > poussee, f"{nom} : aucune liberation apres la poussee"
        assert "actions: write" in texte, f"{nom} : droit de liberer absent"


if __name__ == "__main__":
    sys.exit(pytest.main([__file__, "-q"]))
