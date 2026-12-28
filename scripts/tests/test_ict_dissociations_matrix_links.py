"""Garde du lot 1 de #35129 : liens et identifiants de la matrice ICT.

Chaque rangée de la section ``## Matrice`` de
``docs/ict/dissociations-matrix.md`` porte un identifiant stable ``D-NNN``
(unique, séquentiel dans l'ordre du document) et un lien relatif vers son
carnet ou son banc ``ict/``. Ce test échoue si un lien ne mène à rien, si un
``D-NNN`` manque ou se répète, ou si la première cellule n'est plus
parenthèse équilibrée (garde P2 de la revue Hermes sur #35200).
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


def _first_cell(line: str) -> str:
    """Première cellule d'une rangée de tableau (identifiant historique + lien)."""
    return line.split("|", 2)[1].strip()


def test_first_cell_closes_its_parenthesis_and_carries_the_link() -> None:
    """Garde P2 de la revue Hermes sur #35200.

    L'insertion du lien avait consommé le ``**`` de fermeture de la première
    cellule : la parenthèse du numéro historique restait ouverte et le lien
    glissait dans la colonne Verdict. Une première cellule doit donc être
    parenthèse équilibrée et porter elle-même le lien.
    """
    broken: list[str] = []
    for line in _matrix_section(MATRIX.read_text(encoding="utf-8")):
        if not ROW_RE.match(line):
            continue
        row_id = ROW_RE.match(line).group(1)
        cell = _first_cell(line)
        without_link = LINK_RE.sub("", cell)
        if without_link.count("(") != without_link.count(")"):
            broken.append(f"{row_id} : parenthèses non équilibrées dans {cell!r}")
        elif not LINK_RE.search(cell):
            broken.append(f"{row_id} : le lien n'est pas porté par la première cellule")
    assert not broken, "\n".join(broken)
