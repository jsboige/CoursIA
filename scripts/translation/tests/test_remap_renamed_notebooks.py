#!/usr/bin/env python3
"""Tests pour scripts/translation/remap_renamed_notebooks.py (#30716).

L'organe fait suivre les deplacements de carnets aux CSV de traductions. Ses
invariants :

- il est **sec par defaut** : sans `--apply`, aucun octet n'est ecrit ;
- un fichier dont le round-trip CSV n'est pas **byte-identique** est refuse,
  et le refus porte sur l'ensemble (`--apply` n'ecrit alors rien) ;
- un orphelin n'est rattache que par une **preuve** : un renommage trouve
  dans l'historique seulement si aucun `cell_id` exploitable ne le contredit,
  ou l'unique carnet courant qui porte tous ses identifiants de cellule (le
  `cell_id` stable nbformat survit a un deplacement) ; en cas d'ambiguite ou
  de correspondance partielle, rien n'est tranche.

Couvre : renommage simple, renommage avec jumeau `_en`, refus sur un
aller-retour non identique (CRLF), rattachement par l'historique, rattachement
par identifiants de cellule, et ambiguite (decoupe de carnet).
stdlib-only, hermetique (tmp_path + dépôt git jetable).
"""

from __future__ import annotations

import csv
import io
import json
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
TRANSLATION_DIR = HERE.parent
sys.path.insert(0, str(TRANSLATION_DIR))

import remap_renamed_notebooks as remap  # noqa: E402

HEADER = ["notebook", "cell_id", "cell_type", "src_lang", "src_hash"]


# ------------------------------------------------------------------ outils


def _notebook(cells: list[tuple[str, str]]) -> str:
    """Carnet JSON dont chaque cellule porte un identifiant stable."""
    payload = {
        "cells": [
            {
                "cell_type": "code",
                "id": cell_id,
                "metadata": {},
                "source": source,
                "outputs": [],
                "execution_count": None,
            }
            for cell_id, source in cells
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    return json.dumps(payload, ensure_ascii=False, indent=1) + "\n"


def _write_csv(path: Path, rows: list[list[str]], lineterminator: str = "\n") -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    buffer = io.StringIO(newline="")
    csv.writer(buffer, lineterminator=lineterminator).writerows(rows)
    with io.open(path, "w", encoding="utf-8", newline="") as handle:
        handle.write(buffer.getvalue())


def _git(repo: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", "-C", str(repo), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=True,
    )
    return result.stdout


def _init_repo(repo: Path) -> None:
    _git(repo, "init", "-q", "-b", "main")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    _git(repo, "config", "commit.gpgsign", "false")


def _commit(repo: Path, message: str) -> str:
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", message)
    return _git(repo, "rev-parse", "HEAD").strip()


def _csv_rows(path: Path) -> list[list[str]]:
    with io.open(path, encoding="utf-8", newline="") as handle:
        return list(csv.reader(io.StringIO(handle.read(), newline="")))


# --------------------------------------------------------------- scenario 1


@pytest.mark.parametrize("mode", ["diff", "historique", "cell_id"])
@pytest.mark.parametrize("suffix", [
    "é",
    pytest.param('é"\t', marks=pytest.mark.skipif(
        sys.platform == "win32", reason="guillemets et tabulations interdits par Windows"
    )),
])
def test_chemins_cites_par_git(tmp_path, capsys, mode, suffix):
    repo = tmp_path
    _init_repo(repo)
    _git(repo, "config", "core.quotePath", "true")
    old = f"Étude{suffix}.ipynb"
    middle = f"Intermédiaire{suffix}.ipynb"
    new = f"Méthode{suffix}.ipynb"
    old_twin = f"Étude{suffix}_en.ipynb"
    new_twin = f"Méthode{suffix}_en.ipynb"
    (repo / old).write_text(_notebook([("id-source", "x = 1")]), encoding="utf-8")
    (repo / old_twin).write_text(_notebook([("id-jumeau", "x = 1")]), encoding="utf-8")
    csv_rel = f"translations/Répertoire/table{suffix}.csv"
    csv_path = repo / csv_rel
    # Un CSV ancien sans identifiant ne peut etre rattache que par l'historique.
    cell_id = "" if mode == "historique" else "id-source"
    row = [old, cell_id, "code", "fr", "hash"]
    _write_csv(csv_path, [HEADER, row])
    base = _commit(repo, "source")
    _git(repo, "mv", "--", old, middle)
    _commit(repo, "premier deplacement")
    _git(repo, "mv", "--", middle, new)
    _commit(repo, "second deplacement")

    args = ["--repo", str(repo), "--json"]
    args += ["--base", base] if mode == "diff" else ["--repair-main"]
    before = csv_path.read_bytes()
    assert remap.main(args) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["per_csv"] == {csv_rel: 1}
    assert report["twin_moves"] == [{"old": old_twin, "new": new_twin}]
    if mode == "diff":
        assert report["renames"] == [{"old": old, "new": new}]
    elif mode == "historique":
        assert report["sources"] == {old: "renommage-historique"}
    else:
        assert report["sources"] == {old: "identifiants-de-cellule (1 ids communs)"}
    assert csv_path.read_bytes() == before
    assert (repo / old_twin).is_file() and not (repo / new_twin).exists()

    assert remap.main([*args, "--apply"]) == 0
    assert _csv_rows(csv_path) == [HEADER, [new, *row[1:]]]
    assert not (repo / old_twin).exists() and (repo / new_twin).is_file()


def test_renommage_simple_les_lignes_csv_suivent(tmp_path):
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_repo(repo)

    (repo / "nb").mkdir()
    (repo / "nb" / "Book.ipynb").write_text(
        _notebook([("c1", "print('a')")]), encoding="utf-8"
    )
    csv_path = repo / "translations" / "demo" / "demo.csv"
    _write_csv(
        csv_path,
        [
            HEADER,
            ["nb/Book.ipynb", "c1", "code", "fr", "h1"],
            ["nb/Book.ipynb", "c2", "code", "fr", "h2"],
        ],
    )
    base = _commit(repo, "base")

    _git(repo, "mv", "nb/Book.ipynb", "nb/Tome.ipynb")
    _commit(repo, "deplacement")

    rc = remap.main(
        [
            "--repo", str(repo),
            "--base", base,
            "--head", "HEAD",
            "--apply",
        ]
    )
    assert rc == 0
    rows = _csv_rows(csv_path)
    assert [row[0] for row in rows[1:]] == ["nb/Tome.ipynb", "nb/Tome.ipynb"]
    # Seule la colonne du chemin bouge : le reste de la ligne est intact.
    assert [row[1] for row in rows[1:]] == ["c1", "c2"]
    assert [row[4] for row in rows[1:]] == ["h1", "h2"]


def test_sans_apply_aucun_octet_n_est_ecrit(tmp_path):
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_repo(repo)
    (repo / "nb").mkdir()
    (repo / "nb" / "Book.ipynb").write_text(
        _notebook([("c1", "print('a')")]), encoding="utf-8"
    )
    csv_path = repo / "translations" / "demo" / "demo.csv"
    _write_csv(
        csv_path,
        [HEADER, ["nb/Book.ipynb", "c1", "code", "fr", "h1"]],
    )
    base = _commit(repo, "base")
    _git(repo, "mv", "nb/Book.ipynb", "nb/Tome.ipynb")
    _commit(repo, "deplacement")

    before = csv_path.read_bytes()
    rc = remap.main(
        ["--repo", str(repo), "--base", base, "--head", "HEAD"]
    )
    assert rc == 0
    assert csv_path.read_bytes() == before


# --------------------------------------------------------------- scenario 2


def test_renommage_avec_jumeau_en_le_jumeau_suit(tmp_path):
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_repo(repo)
    (repo / "nb").mkdir()
    (repo / "nb" / "Book.ipynb").write_text(
        _notebook([("c1", "print('a')")]), encoding="utf-8"
    )
    (repo / "nb" / "Book_en.ipynb").write_text(
        _notebook([("c1", "print('a')")]), encoding="utf-8"
    )
    csv_path = repo / "translations" / "demo" / "demo.csv"
    _write_csv(
        csv_path,
        [HEADER, ["nb/Book.ipynb", "c1", "code", "fr", "h1"]],
    )
    base = _commit(repo, "base")

    _git(repo, "mv", "nb/Book.ipynb", "nb/Tome.ipynb")
    _commit(repo, "deplacement")

    rc = remap.main(
        ["--repo", str(repo), "--base", base, "--head", "HEAD", "--apply"]
    )
    assert rc == 0
    assert _csv_rows(csv_path)[1][0] == "nb/Tome.ipynb"
    # Le jumeau restant en place est deplace par l'organe.
    assert (repo / "nb" / "Tome_en.ipynb").exists()
    assert not (repo / "nb" / "Book_en.ipynb").exists()


# --------------------------------------------------------------- scenario 3


def test_refus_si_le_round_trip_nest_pas_byte_identique(tmp_path):
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_repo(repo)
    (repo / "nb").mkdir()
    (repo / "nb" / "Book.ipynb").write_text(
        _notebook([("c1", "print('a')")]), encoding="utf-8"
    )
    csv_path = repo / "translations" / "demo" / "demo.csv"
    # CRLF : le writer du depot serialise en LF, le round-trip n'est donc pas
    # byte-identique -> l'organe doit refuser, et n'ecrire rien.
    _write_csv(
        csv_path,
        [HEADER, ["nb/Book.ipynb", "c1", "code", "fr", "h1"]],
        lineterminator="\r\n",
    )
    base = _commit(repo, "base")
    _git(repo, "mv", "nb/Book.ipynb", "nb/Tome.ipynb")
    _commit(repo, "deplacement")

    before = csv_path.read_bytes()
    rc = remap.main(
        ["--repo", str(repo), "--base", base, "--head", "HEAD", "--apply"]
    )
    assert rc == 1
    assert csv_path.read_bytes() == before


# --------------------------------------------------------------- mode repair


def _orphan_repo(tmp_path, rename_similarity_break: bool = False) -> tuple[Path, Path]:
    """Dépôt avec un carnet déplacé et un CSV qui pointe encore l'ancien nom."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_repo(repo)
    (repo / "nb").mkdir()
    cells = [("c1", "print('a')"), ("c2", "print('b')")]
    (repo / "nb" / "Book.ipynb").write_text(
        _notebook(cells), encoding="utf-8"
    )
    csv_path = repo / "translations" / "demo" / "demo.csv"
    _write_csv(
        csv_path,
        [
            HEADER,
            ["nb/Book.ipynb", "c1", "code", "fr", "h1"],
            ["nb/Book.ipynb", "c2", "code", "fr", "h2"],
        ],
    )
    _commit(repo, "base")
    _git(repo, "mv", "nb/Book.ipynb", "nb/Tome.ipynb")
    if rename_similarity_break:
        # Le contenu change dans le MEME commit que le deplacement : git
        # n'y voit plus un renommage (similarite trop faible), et seul le
        # lien par identifiants de cellule pourra rattacher l'orphelin.
        payload = json.loads((repo / "nb" / "Tome.ipynb").read_text(encoding="utf-8"))
        for index in range(12):
            payload["cells"].append(
                {
                    "cell_type": "code",
                    "id": f"x{index}",
                    "metadata": {},
                    "source": "x" * 400,
                    "outputs": [],
                    "execution_count": None,
                }
            )
        (repo / "nb" / "Tome.ipynb").write_text(
            json.dumps(payload, ensure_ascii=False, indent=1) + "\n", encoding="utf-8"
        )
    _commit(repo, "deplacement")
    return repo, csv_path


def test_repair_rattache_par_l_historique(tmp_path):
    repo, csv_path = _orphan_repo(tmp_path)
    rc = remap.main(
        ["--repo", str(repo), "--head", "HEAD", "--repair-main", "--apply"]
    )
    assert rc == 0
    assert [row[0] for row in _csv_rows(csv_path)[1:]] == [
        "nb/Tome.ipynb",
        "nb/Tome.ipynb",
    ]


def test_repair_rattache_par_identifiants_de_cellule(tmp_path):
    repo, csv_path = _orphan_repo(tmp_path, rename_similarity_break=True)
    report = remap.run_repair(repo, "HEAD", "translations")
    assert report["orphan_notebooks"] == 1
    assert report["attached_notebooks"] == 1
    assert report["remaining_rows"] == 0
    source = report["sources"]["nb/Book.ipynb"]
    assert source.startswith("identifiants-de-cellule")
    assert "2 ids communs" in source


def test_repair_refuse_l_ambiguite_d_une_decoupe(tmp_path):
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_repo(repo)
    (repo / "nb").mkdir()
    (repo / "nb" / "Book.ipynb").write_text(
        _notebook([("c1", "print('a')"), ("c2", "print('b')")]), encoding="utf-8"
    )
    # Deux carnets distincts portent chacun un identifiant : l'historique
    # Git peut en apparence rattacher Book à Partie1 par similarite, mais
    # la preuve cell_id montre que le carnet a ete decoupe.
    (repo / "nb" / "Partie1.ipynb").write_text(
        _notebook([("c1", "print('a')")]), encoding="utf-8"
    )
    (repo / "nb" / "Partie2.ipynb").write_text(
        _notebook([("c2", "print('b')")]), encoding="utf-8"
    )
    csv_path = repo / "translations" / "demo" / "demo.csv"
    _write_csv(
        csv_path,
        [
            HEADER,
            ["nb/Book.ipynb", "c1", "code", "fr", "h1"],
            ["nb/Book.ipynb", "c2", "code", "fr", "h2"],
        ],
    )
    _commit(repo, "base")
    _git(repo, "rm", "-q", "nb/Book.ipynb")
    _commit(repo, "decoupe")

    report = remap.run_repair(repo, "HEAD", "translations")
    assert report["orphan_notebooks"] == 1
    assert report["attached_notebooks"] == 0
    assert report["remaining_rows"] == 2
    assert "decoupe" in report["unattached"][0]["cause"]


def test_repair_refuse_renommage_historique_avec_ids_partiels(tmp_path):
    """Un R071 git ne peut pas masquer la repartition reelle des cellules."""
    repo = tmp_path / "repo"
    repo.mkdir()
    _init_repo(repo)
    (repo / "nb").mkdir()
    (repo / "nb" / "Book.ipynb").write_text(
        _notebook([(f"c{i}", f"print({i})") for i in range(1, 4)]),
        encoding="utf-8",
    )
    csv_path = repo / "translations" / "demo" / "demo.csv"
    _write_csv(
        csv_path,
        [HEADER] + [
            ["nb/Book.ipynb", f"c{i}", "code", "fr", f"h{i}"]
            for i in range(1, 4)
        ],
    )
    _commit(repo, "base")
    _git(repo, "mv", "nb/Book.ipynb", "nb/Partie1.ipynb")
    (repo / "nb" / "Partie1.ipynb").write_text(
        _notebook([(f"c{i}", f"print({i})") for i in range(1, 3)]),
        encoding="utf-8",
    )
    (repo / "nb" / "Partie2.ipynb").write_text(
        _notebook([("c3", "print(3)")]), encoding="utf-8"
    )
    _commit(repo, "decoupe avec similarite suffisante")

    report = remap.run_repair(repo, "HEAD", "translations")
    assert report["orphan_notebooks"] == 1
    assert report["attached_notebooks"] == 0
    assert report["remaining_rows"] == 3
    assert "decoupe" in report["unattached"][0]["cause"]
    assert csv_path.read_text(encoding="utf-8").count("nb/Book.ipynb") == 3


# ------------------------------------------------------- dedoublonnage des cles


def test_remap_rows_ne_duplique_pas_une_cle_deja_presente():
    """Le re-mappage d'un orphelin vers un chemin deja porte par la meme
    cell_id ne doit pas creer de doublon (garde `check_duplicate_keys`) :
    une seule ligne par cle `(notebook, cell_id)`. Sans hash courant fourni,
    la premiere ligne lue est conservee et la collision est listee (jamais
    une ligne inventee)."""
    rows = [
        HEADER,
        ["nb/Tome.ipynb", "c1", "code", "fr", "h-nouveau"],  # deja au nouveau chemin
        ["nb/Book.ipynb", "c1", "code", "fr", "h-ancien"],   # orphelin a re-mapper
    ]
    out, changed, collisions, dropped = remap.remap_rows(
        rows, {"nb/Book.ipynb": "nb/Tome.ipynb"}
    )
    data = out[1:]
    assert [(r[0], r[1]) for r in data] == [("nb/Tome.ipynb", "c1")]
    assert changed == 1
    assert dropped == 1
    # Le contenu de la ligne lue en premier est conserve...
    assert data[0][4] == "h-nouveau"
    # ...et la collision (src_hash divergents, pas de hash courant) est listee.
    assert len(collisions) == 1
    assert collisions[0]["kept_src_hash"] == "h-nouveau"
    assert collisions[0]["incoming_src_hash"] == "h-ancien"


def test_remap_rows_fusionne_le_contenu_non_vide():
    """Si la ligne presente a un champ de contenu vide et la ligne re-mappee
    le remplit, la fusion conserve la valeur : aucune traduction perdue.
    Sans colonne `src_hash`, les deux lignes sont indistinguishables (meme
    version) : la fusion de champs vides est sûre."""
    header = ["notebook", "cell_id", "text_fr"]
    rows = [
        header,
        ["nb/Tome.ipynb", "c1", ""],          # presente, text_fr vide
        ["nb/Book.ipynb", "c1", "bonjour"],   # orphelin, text_fr rempli
    ]
    out, _changed, collisions, _dropped = remap.remap_rows(
        rows, {"nb/Book.ipynb": "nb/Tome.ipynb"}
    )
    data = out[1:]
    assert [(r[0], r[1]) for r in data] == [("nb/Tome.ipynb", "c1")]
    assert data[0][2] == "bonjour"  # le vide est rempli par la fusion
    assert collisions == []  # meme (absence de) src_hash : pas de collision


def test_remap_rows_le_hash_courant_gagne_orpheline_en_tete():
    """L'orpheline est en tete du fichier et porte le hash courant : elle
    gagne, meme si elle est lue en premier (choix par hash, pas par ordre)."""
    header = ["notebook", "cell_id", "src_hash", "text_fr"]
    rows = [
        header,
        ["nb/Book.ipynb", "c1", "h-fresh", "trad-fresque"],   # orpheline, courante
        ["nb/Tome.ipynb", "c1", "h-stale", "trad-ancienne"],  # presente, stale
    ]
    current = {("nb/Tome.ipynb", "c1"): "h-fresh"}
    out, _changed, collisions, _dropped = remap.remap_rows(
        rows, {"nb/Book.ipynb": "nb/Tome.ipynb"}, current
    )
    data = out[1:]
    assert len(data) == 1
    assert data[0][2] == "h-fresh"
    assert data[0][3] == "trad-fresque"
    assert collisions == []


def test_remap_rows_le_hash_courant_gagne_presente_en_tete():
    """La presente est en tete mais stale : l'orpheline (hash courant) gagne
    quand meme -- c'est exactement le cas que le choix par ordre de lecture
    tranchait mal (72/79)."""
    header = ["notebook", "cell_id", "src_hash", "text_fr"]
    rows = [
        header,
        ["nb/Tome.ipynb", "c1", "h-stale", "trad-ancienne"],  # presente, stale
        ["nb/Book.ipynb", "c1", "h-fresh", "trad-fresque"],   # orpheline, courante
    ]
    current = {("nb/Tome.ipynb", "c1"): "h-fresh"}
    out, _changed, collisions, _dropped = remap.remap_rows(
        rows, {"nb/Book.ipynb": "nb/Tome.ipynb"}, current
    )
    data = out[1:]
    assert len(data) == 1
    assert data[0][2] == "h-fresh"
    assert data[0][3] == "trad-fresque"
    assert collisions == []


def test_remap_rows_collision_listee_quand_aucun_hash_ne_correspond():
    """Ni la presente ni l'orpheline ne porte le hash courant : l'organe
    n'invente pas une ligne, il liste la collision avec sa cause."""
    header = ["notebook", "cell_id", "src_hash", "text_fr"]
    rows = [
        header,
        ["nb/Tome.ipynb", "c1", "h-a", "ta"],
        ["nb/Book.ipynb", "c1", "h-b", "tb"],
    ]
    current = {("nb/Tome.ipynb", "c1"): "h-courant"}
    out, _changed, collisions, _dropped = remap.remap_rows(
        rows, {"nb/Book.ipynb": "nb/Tome.ipynb"}, current
    )
    data = out[1:]
    assert len(data) == 1
    assert len(collisions) == 1
    assert collisions[0]["notebook"] == "nb/Tome.ipynb"
    assert collisions[0]["cell_id"] == "c1"
    assert "hash courant" in collisions[0]["cause"]


def test_remap_rows_pas_de_fusion_cross_hash():
    """Pas de fusion de colonnes entre deux `src_hash` distincts : la presente
    (courante, `text_fr` vide) n'absorbe pas le `text_fr` de l'orpheline au
    hash different."""
    header = ["notebook", "cell_id", "src_hash", "text_fr"]
    rows = [
        header,
        ["nb/Tome.ipynb", "c1", "h-a", ""],          # presente, courante, vide
        ["nb/Book.ipynb", "c1", "h-b", "bonjour"],   # orpheline, hash different
    ]
    current = {("nb/Tome.ipynb", "c1"): "h-a"}
    out, _changed, collisions, _dropped = remap.remap_rows(
        rows, {"nb/Book.ipynb": "nb/Tome.ipynb"}, current
    )
    data = out[1:]
    assert len(data) == 1
    assert data[0][2] == "h-a"
    assert data[0][3] == ""  # PAS rempli par l'orpheline (hash different)
    assert collisions == []
