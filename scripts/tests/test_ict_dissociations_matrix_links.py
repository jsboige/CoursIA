"""Garde du lot 1 de #35129 : liens et identifiants de la matrice ICT.

Chaque rangée de la section ``## Matrice`` de
``docs/ict/dissociations-matrix.md`` porte un identifiant stable ``D-NNN``
(unique, séquentiel dans l'ordre du document) et un lien relatif vers son
carnet ou son banc ``ict/``. Ce test échoue si un lien ne mène à rien, ou si
un ``D-NNN`` manque ou se répète.
"""
import re
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
MATRIX = REPO_ROOT / "docs" / "ict" / "dissociations-matrix.md"

ROW_RE = re.compile(r"^\| \*\*(D-\d{3})\*\*")
LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")


def _matrix_section(text: str) -> list[str]:
    lines = text.splitlines()
    start = next(i for i, line in enumerate(lines) if line == "## Matrice")
    end = next(i for i, line in enumerate(lines) if line.startswith("## Matrice inversée"))
    return lines[start:end]


def test_every_matrix_row_has_a_unique_sequential_d_id() -> None:
    rows = [line for line in _matrix_section(MATRIX.read_text(encoding="utf-8")) if ROW_RE.match(line)]
    assert rows, "aucune rangée D-NNN trouvée dans la section Matrice"
    ids = [ROW_RE.match(row).group(1) for row in rows]
    expected = [f"D-{n:03d}" for n in range(1, len(rows) + 1)]
    assert ids == expected, f"identifiants non séquentiels ou dupliqués : {ids}"


def test_every_matrix_row_links_to_an_existing_file() -> None:
    broken: list[str] = []
    for line in _matrix_section(MATRIX.read_text(encoding="utf-8")):
        if not ROW_RE.match(line):
            continue
        links = LINK_RE.findall(line)
        assert links, f"rangée sans lien : {line[:80]}"
        for _text, target in links:
            if target.startswith(("http://", "https://", "#")):
                continue
            resolved = (MATRIX.parent / target).resolve()
            if not resolved.exists():
                broken.append(f"{ROW_RE.match(line).group(1)} -> {target}")
    assert not broken, f"liens morts dans la matrice : {broken}"
