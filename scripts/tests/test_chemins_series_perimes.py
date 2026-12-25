"""Un carnet ne cite pas `MyIA.AI.Notebooks/<Serie>/` si `<Serie>` est absent de l'arbre (#29498).

Le hub `Complexity/` et `Compression/` a ete deplace sous
`MyIA.AI.Notebooks/SciencesCalcul/Informatique/` (#27390) ; les 11 carnets qui
citaient encore l'ancien chemin sont normalises par la meme PR. Cette
garde generalise le constat : toute reference `MyIA.AI.Notebooks/<Serie>/`
dans un `.ipynb` vers une serie qui n'existe plus dans l'arbre est un
chemin perime (le deplacement d'un hub laisse les references de l'ancienne
emprise pendouillantes).

Portee : les `.ipynb` uniquement. Les fichiers hors carnet qui citent
légitimement l'ancien chemin (journal de renommage `docs/reference/
rename-ledger.tsv`, docs, fixtures de test) sont hors portee par
construction.

Dette connue (allow-list bornee, jamais d'extension silencieuse) :
un carnet Serre100 cite encore `MyIA.AI.Notebooks/Math/`, hub remplace
par `SymbolicAI/Lean/` — dette de la serie Lean, hors perimetre de
#29498. Chaque ligne doit rester VIVE (test dedie) : un chemin repare
sans retrait de la ligne rougit la suite.
"""
import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
REF_RE = re.compile(rb"MyIA\.AI\.Notebooks/([A-Za-z0-9][A-Za-z0-9._-]*)/")

# (chemin relatif du carnet, serie absente citee) — dette connue, bornee.
# `SERRE-02-valeurs-zeta-multiples-finies-Python.ipynb` est sorti de cette liste le
# 03/12 : sa reference a ete reparee sur `main` (fournee Serre100,
# f48e6519b57), et une ligne de dette qui ne correspond plus a rien est
# elle-meme un defaut — le test dedie la signale.
DETTES_CONNUES: list[tuple[str, str]] = [
    ("MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/SERRE-04-lemme-yoneda-categories-finies-Python.ipynb", "Math"),
]


def chemins_series_perimes(root: Path) -> list[tuple[str, str]]:
    """References `MyIA.AI.Notebooks/<Serie>/` cites dans des `.ipynb`
    alors que `<Serie>` n'est pas un dossier de l'arbre.

    Rend la liste des paires `(chemin du carnet relatif a root, serie absente)`.
    """
    perimes: list[tuple[str, str]] = []
    for nb in sorted(root.glob("MyIA.AI.Notebooks/**/*.ipynb")):
        if "_output" in nb.name:
            continue
        data = nb.read_bytes()
        for m in REF_RE.finditer(data):
            serie = m.group(1).decode("ascii")
            if not (root / "MyIA.AI.Notebooks" / serie).is_dir():
                perimes.append((nb.relative_to(root).as_posix(), serie))
    return perimes


def test_aucun_carnet_ne_cite_une_serie_absente():
    perimes = chemins_series_perimes(REPO)
    surprises = [p for p in perimes if p not in DETTES_CONNUES]
    assert surprises == [], (
        "Chemins perimes hors de la dette connue (reparer la reference, "
        "ne pas etendre l'allow-list) :\n" + "\n".join(f"  {c} -> {s}" for c, s in surprises)
    )


def test_controle_positif_chemin_fabrique(tmp_path: Path):
    """Un carnet fabrique citant une serie inexistante est repere.

    `FauxHub` n'est pas cree : l'absence du dossier est le point du test.
    """
    (tmp_path / "MyIA.AI.Notebooks").mkdir(parents=True)
    carnet = tmp_path / "MyIA.AI.Notebooks" / "carnet-test.ipynb"
    carnet.write_text(
        '{"cells": [{"cell_type": "markdown", "source": '
        '"voir MyIA.AI.Notebooks/FauxHub/carnet.ipynb"}], "metadata": {}}',
        encoding="utf-8",
    )
    perimes = chemins_series_perimes(tmp_path)
    assert perimes == [("MyIA.AI.Notebooks/carnet-test.ipynb", "FauxHub")]


def test_dettes_connues_restant_vives():
    """Chaque ligne de la dette connue correspond a une reference encore presente."""
    perimes = set(chemins_series_perimes(REPO))
    mortes = [d for d in DETTES_CONNUES if d not in perimes]
    assert mortes == [], (
        "Lignes de dette connue plus d'actuelles (le chemin a ete repare : "
        "retirer la ligne) :\n" + "\n".join(f"  {c} -> {s}" for c, s in mortes)
    )
