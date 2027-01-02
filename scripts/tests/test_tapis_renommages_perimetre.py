"""Le registre des renommages dans la preuve de perimetre (30/12, #34962).

**Le defaut mesure.** Le diff d'une PR porte les noms de fichiers au moment
de la PR ; le perimetre declare (clauses `paths:`) porte les noms au moment
du marqueur. Un carnet renomme entre les deux -- ou dans la meme PR --
donne deux noms pour le meme fichier : la comparaison directe les declare
etrangers, la livraison est notee « tranche », et l'ISSUE RESTE DANS LA
ROTATION pour toujours.

Le cas mesure est celui de #34962 : le carnet
`GameTheory-24-Microstructure-Ordres-Informes-Python.ipynb` a ete renomme
`GameTheory-11g-Microstructure-Ordres-Informes-Python.ipynb` (registre
`docs/reference/rename-ledger.d/2026-12-26-fix-34962-rename-11g.tsv`), le
diff de la PR porte le nom nouveau, le marqueur `[DELIVERED]` porte l'ancien.
La preuve rendue etait fausse alors que le carnet est sur `main`.

**Les temoins** : le registre resout (avant : non couvert ; apres : couvert),
le registre absent ne change rien (fail-CLOSED), la resolution est
transitive, et un **glob** n'est toujours pas tenu pour couvert.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_perimetre as tp
from coordination import tapis_renommages as tr

RACINE = Path(__file__).resolve().parents[2]

ANCIEN = "MyIA.AI.Notebooks/GameTheory/GameTheory-24-Microstructure-Ordres-Informes-Python.ipynb"
NOUVEAU = "MyIA.AI.Notebooks/GameTheory/GameTheory-11g-Microstructure-Ordres-Informes-Python.ipynb"


def _registre(root: Path, lignes: list[str]) -> str:
    """Ecrit un registre de renommages minimal dans `root`."""
    dossier = root / "docs/reference/rename-ledger.d"
    dossier.mkdir(parents=True, exist_ok=True)
    (dossier / "2026-12-26-test.tsv").write_text(
        "\n".join(["ancien\tnouveau\tdate\tlane"] + lignes) + "\n",
        encoding="utf-8")
    return str(root)


def test_le_registre_resout_le_perimetre(tmp_path):
    """Avant : l'entree declaree est MANQUANTE ; apres : elle est COUVERTE."""
    root = _registre(tmp_path, [f"{ANCIEN}\t{NOUVEAU}\t2026-12-26\tmyia-ai-01:CoursIA-2"])

    couverts, partiels, manquants = tp.couverture([NOUVEAU], [ANCIEN], root=root)

    assert couverts == [ANCIEN]
    assert partiels == []
    assert manquants == []


def test_le_registre_resout_dans_l_autre_sens(tmp_path):
    """Le diff porte l'ancien nom, le perimetre le nouveau : meme verdict."""
    root = _registre(tmp_path, [f"{ANCIEN}\t{NOUVEAU}\t2026-12-26\tmyia-ai-01:CoursIA-2"])

    couverts, _, manquants = tp.couverture([ANCIEN], [NOUVEAU], root=root)

    assert couverts == [NOUVEAU]
    assert manquants == []


def test_sans_registre_la_preuve_ne_bouge_pas(tmp_path):
    """Fail-CLOSED : un registre absent ne resout rien, la preuve reste fausse."""
    couverts, _, manquants = tp.couverture([NOUVEAU], [ANCIEN], root=str(tmp_path))

    assert couverts == []
    assert manquants == [ANCIEN]


def test_couvert_par_resout_le_perimetre(tmp_path):
    """L'attribution (nom ancien) est couverte par la tranche (nom nouveau)."""
    root = _registre(tmp_path, [f"{ANCIEN}\t{NOUVEAU}\t2026-12-26\tmyia-ai-01:CoursIA-2"])

    assert tp.couvert_par(ANCIEN, [NOUVEAU], root=root) is True
    assert tp.couvert_par(NOUVEAU, [ANCIEN], root=root) is True


def test_resolution_transitive(tmp_path):
    """A -> B -> C : le nom courant est C, pas B."""
    a = "series/x-01.ipynb"
    b = "series/x-01b.ipynb"
    c = "series/x-01c.ipynb"
    root = _registre(tmp_path, [f"{a}\t{b}\t2026-12-26\tx", f"{b}\t{c}\t2026-12-27\tx"])

    assert tr.resoudre(a, root=root) == c
    assert tp.couverture([c], [a], root=root)[0] == [a]


def test_un_glob_nest_jamais_couvert(tmp_path):
    """Le fail-CLOSED des globs tient : une entree en glob n'est jamais couverte."""
    root = _registre(tmp_path, [f"{ANCIEN}\t{NOUVEAU}\t2026-12-26\tmyia-ai-01:CoursIA-2"])

    assert tp.couvert_par("MyIA.AI.Notebooks/GameTheory/**", [NOUVEAU], root=root) is False


def test_registre_reel_du_depot():
    """Le cas mesure : le registre du depot porte le renommage de #34962."""
    assert tr.resoudre(ANCIEN, root=str(RACINE)) == NOUVEAU
