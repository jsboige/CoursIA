"""Tests du lecteur partage du registre des renommages (#30717).

Quatre proprietes mesurees, une par groupe :

1. **egalite** -- sur le depot courant, les lignes que le lecteur partage rend
   pour le fichier gele sont exactement celles d'une lecture directe de ce
   fichier, quel que soit le nombre de fichiers que porte `rename-ledger.d/` ;
2. **merge serveur** -- deux branches qui creent chacune un fichier different
   dans le repertoire fusionnent sans conflit (`git merge-tree --write-tree`),
   alors que deux branches qui ajoutent chacune une ligne en fin du fichier
   gele conflictent : c'est la classe de conflit que #30717 supprime ;
3. **absorb** -- les lignes ajoutees au fichier gele passent dans le
   repertoire, et le fichier gele est restaure octet pour octet ;
4. **garde** -- une ligne ajoutee au fichier gele fait echouer `check_repo`.
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_rename_ledger as guard  # noqa: E402
import rename_ledger_io as ledger_io  # noqa: E402

HEADER = "ancien\tnouveau\tdate\tlane"
REPO_ROOT = Path(__file__).resolve().parents[3]

ROW_A = ("a/serie-01.ipynb", "a/serie-02.ipynb", "2026-12-01", "lane-A")
ROW_B = ("b/serie-01.ipynb", "b/serie-02.ipynb", "2026-12-02", "lane-B")


def _tsv(*rows: tuple[str, str, str, str]) -> str:
    return "\n".join([HEADER, *("\t".join(row) for row in rows)]) + "\n"


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run(["git", "-C", str(repo), *args],
                          capture_output=True, text=True, encoding="utf-8",
                          check=True)


def _init_repo(repo: Path, frozen_rows: tuple[tuple[str, str, str, str], ...]) -> None:
    repo.mkdir(parents=True, exist_ok=True)
    _git(repo, "init", "-q", "-b", "main")
    _git(repo, "config", "user.email", "t@example.org")
    _git(repo, "config", "user.name", "t")
    frozen = repo / ledger_io.FROZEN_RELPATH
    frozen.parent.mkdir(parents=True, exist_ok=True)
    frozen.write_bytes(_tsv(*frozen_rows).encode("utf-8"))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "base")


def _write_d(repo: Path, name: str,
             rows: tuple[tuple[str, str, str, str], ...] = ()) -> Path:
    path = repo / ledger_io.DIR_RELPATH / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(_tsv(*rows).encode("utf-8"))
    return path


def _merge_tree(repo: Path, branch_a: str, branch_b: str) -> int:
    """Code retour du merge serveur simule, sans driver de fusion custom."""
    r = subprocess.run(
        ["git", "-C", str(repo), "merge-tree", "--write-tree",
         "-X", "no-renames", branch_a, branch_b],
        capture_output=True, text=True, encoding="utf-8")
    return r.returncode


# ---------------------------------------------------------------------------
# 1. Egalite lecteur partage / lecture directe du fichier gele
# ---------------------------------------------------------------------------

def test_shared_reader_equals_direct_parse_of_frozen_file():
    frozen = (REPO_ROOT / ledger_io.FROZEN_RELPATH).read_text(encoding="utf-8")
    expected: list[tuple[str, str, str, str]] = []
    for line in frozen.splitlines():
        parts = line.split("\t")
        if len(parts) < 2 or ledger_io.is_header(parts):
            continue
        parts += [""] * (4 - len(parts))
        expected.append((parts[0], parts[1], parts[2], parts[3]))

    # Le repertoire peut porter des deplacements : la propriete visee est que le
    # fichier gele traverse le lecteur sans perte ni reecriture, pas que le
    # repertoire soit vide (hypothese d'un depot neuf, que tout usage legitime
    # de `rename-ledger.d/` invalide).
    got = [(row.ancien, row.nouveau, row.date, row.lane)
           for row in ledger_io.read_rows(REPO_ROOT)
           if row.source == ledger_io.FROZEN_RELPATH]

    assert got == expected
    assert len(got) == ledger_io.FROZEN_ROW_COUNT


def test_reader_appends_directory_files_sorted_by_name(tmp_path: Path):
    _init_repo(tmp_path, (ROW_A,))
    _write_d(tmp_path, "2026-12-05-b.tsv", (ROW_B,))
    _write_d(tmp_path, "2026-12-04-a.tsv",
             (("c/1.ipynb", "c/2.ipynb", "2026-12-04", "lane-C"),))

    rows = ledger_io.read_rows(tmp_path)

    assert [row.source for row in rows] == [
        ledger_io.FROZEN_RELPATH,
        "docs/reference/rename-ledger.d/2026-12-04-a.tsv",
        "docs/reference/rename-ledger.d/2026-12-05-b.tsv",
    ]
    assert [(row.ancien, row.nouveau) for row in rows] == [
        (ROW_A[0], ROW_A[1]),
        ("c/1.ipynb", "c/2.ipynb"),
        (ROW_B[0], ROW_B[1]),
    ]


# ---------------------------------------------------------------------------
# 2. Merge serveur : fichiers separes = pas de conflit ; fin de fichier = conflit
# ---------------------------------------------------------------------------

def test_two_directory_files_merge_without_conflict(tmp_path: Path):
    _init_repo(tmp_path, (ROW_A,))
    _git(tmp_path, "checkout", "-q", "-b", "base_a")
    _write_d(tmp_path, "2026-12-06-a.tsv", (ROW_B,))
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "a")
    _git(tmp_path, "checkout", "-q", "main")
    _git(tmp_path, "checkout", "-q", "-b", "base_b")
    _write_d(tmp_path, "2026-12-06-b.tsv",
             (("c/1.ipynb", "c/2.ipynb", "2026-12-06", "lane-C"),))
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "b")

    assert _merge_tree(tmp_path, "base_a", "base_b") == 0


def test_two_appends_at_frozen_eof_conflict(tmp_path: Path):
    """Controle NEGATIF : la forme d'avant #30717 conflicte bien."""
    _init_repo(tmp_path, (ROW_A,))
    _git(tmp_path, "checkout", "-q", "-b", "base_a")
    frozen = tmp_path / ledger_io.FROZEN_RELPATH
    with frozen.open("a", encoding="utf-8", newline="") as fh:
        fh.write("\t".join(ROW_B) + "\n")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "a")
    _git(tmp_path, "checkout", "-q", "main")
    _git(tmp_path, "checkout", "-q", "-b", "base_b")
    with frozen.open("a", encoding="utf-8", newline="") as fh:
        fh.write("c/1.ipynb\tc/2.ipynb\t2026-12-06\tlane-C\n")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "b")

    assert _merge_tree(tmp_path, "base_a", "base_b") == 1


# ---------------------------------------------------------------------------
# 3. absorb : deplace les lignes en trop et restaure le fichier gele
# ---------------------------------------------------------------------------

def test_absorb_moves_extra_rows_and_restores_frozen_bytes(tmp_path: Path):
    extra = (("c/1.ipynb", "c/2.ipynb", "2026-12-03", "lane-C"),
             ("d/1.ipynb", "d/2.ipynb", "2026-12-03", "lane-D"))
    _init_repo(tmp_path, (ROW_A, ROW_B, *extra))
    baseline = _tsv(ROW_A, ROW_B)
    frozen = tmp_path / ledger_io.FROZEN_RELPATH

    result = ledger_io.absorb(tmp_path, slug="test-absorb",
                              baseline_text=baseline, date="2026-12-06")

    assert frozen.read_bytes() == baseline.encode("utf-8")
    assert result.baseline_restored
    assert result.moved == list(extra)
    target = tmp_path / ledger_io.DIR_RELPATH / "2026-12-06-test-absorb.tsv"
    assert result.target == target
    assert target.read_text(encoding="utf-8") == _tsv(*extra)
    # la lecture d'ensemble ne perd rien
    assert [(row.ancien, row.nouveau) for row in ledger_io.read_rows(tmp_path)] == [
        (ROW_A[0], ROW_A[1]), (ROW_B[0], ROW_B[1]),
        (extra[0][0], extra[0][1]), (extra[1][0], extra[1][1]),
    ]


def test_absorb_without_extra_rows_writes_nothing(tmp_path: Path):
    baseline = _tsv(ROW_A)
    _init_repo(tmp_path, (ROW_A,))

    result = ledger_io.absorb(tmp_path, slug="rien", baseline_text=baseline)

    assert result.moved == []
    assert result.target is None
    assert not (tmp_path / ledger_io.DIR_RELPATH).exists()


# ---------------------------------------------------------------------------
# 4. Garde : fichier gele + repertoire, base de reference
# ---------------------------------------------------------------------------

def test_guard_rejects_frozen_file_that_gained_a_row(tmp_path: Path):
    _init_repo(tmp_path, (ROW_A, ROW_B))

    code, failures, _notes = guard.check_repo(tmp_path, baseline_count=1)

    assert code == 1
    assert any("absorb" in failure for failure in failures)
    assert any("FROZEN" in failure for failure in failures)


def test_guard_accepts_directory_rows_and_baseline(tmp_path: Path):
    _init_repo(tmp_path, (ROW_A,))
    _write_d(tmp_path, "2026-12-06-a.tsv", (ROW_B,))

    code, failures, _notes = guard.check_repo(tmp_path, baseline_count=1)

    assert code == 0, failures


def test_guard_detects_duplicate_across_frozen_and_directory(tmp_path: Path):
    _init_repo(tmp_path, (ROW_A,))
    _write_d(tmp_path, "2026-12-06-a.tsv",
             ((ROW_A[0], "a/serie-03.ipynb", "2026-12-06", "lane-Z"),))

    code, failures, _notes = guard.check_repo(tmp_path, baseline_count=1)

    assert code == 1
    assert any("cle source dupliquee" in failure for failure in failures)


def test_guard_requires_header_in_each_directory_file(tmp_path: Path):
    _init_repo(tmp_path, (ROW_A,))
    path = tmp_path / ledger_io.DIR_RELPATH / "2026-12-06-sans-entete.tsv"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(("\t".join(ROW_B) + "\n").encode("utf-8"))

    code, failures, _notes = guard.check_repo(tmp_path, baseline_count=1)

    assert code == 1
    assert any("en-tete attendu" in failure for failure in failures)


def test_slug_from_branch_is_filesystem_safe():
    assert ledger_io.slug_from_branch("fix/30717-rename-ledger-dir") == \
        "fix-30717-rename-ledger-dir"
    assert ledger_io.slug_from_branch("  Feat/Ünïcode:**  ") == "feat-n-code"
    assert ledger_io.slug_from_branch("") == "lane"
