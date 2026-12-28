"""Le découpage de la présélection `cited_paths` divise le COUT, pas le VERDICT.

La passe `_referents` de `scripts/ci/cited_paths_diff.py` rend un ENSEMBLE de
chemins : un fichier est cité si et seulement si son contenu contient l'un des
noms cherchés. Découper le jeu de noms en paquets DISJOINTS et les traiter en
parallèle rend donc EXACTEMENT le même ensemble — l'union des paquets est
l'ensemble de la passe monolithique, par construction.

Ce que ces tests prouvent :

1. **le découpage est disjoint et couvrant** : aucun motif n'est perdu, aucun
   motif n'est dupliqué ;
2. **le verdict ne bouge pas** : la passe découpée rend le MÊME ensemble que
   la passe monolithique, sur un dépôt jetable construit pour l'occasion ;
3. **le témoin mord** : le découpage a lieu (sur le code d'avant, une seule
   passe est lancée) ;
4. **un petit jeu n'est pas découpé** : le coût du découpage ne serait pas
   amorti.

Ce que ces tests ne prouvent pas : que la passe passe sous 540 s sur le
runner de la CI. Cela se mesure sur la base qui décline (8 195 fichiers
perdus, 5 660 noms), pas sur une fixture de test — et c'est ce que la
migration miroir de `twin_pairs.d` (#31742) déclenche. C'est un fait de
production, mesuré à part.
"""

import pathlib
import subprocess
import sys

import pytest

ICI = pathlib.Path(__file__).resolve().parent
CI = ICI.parent
sys.path.insert(0, str(CI))

import cited_paths_diff as CPD  # noqa: E402


# ---------------------------------------------------------------------------
# Outils
# ---------------------------------------------------------------------------

def _depot(tmp_path: pathlib.Path) -> pathlib.Path:
    """Un dépôt jetable suivi par git, avec des surfaces qui citent."""
    root = tmp_path / "depot"
    root.mkdir()
    subprocess.run(["git", "init", "-q"], cwd=str(root), check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"],
                   check=True, capture_output=True)
    subprocess.run(["git", "-C", str(root), "config", "user.email",
                    "test@example.invalid"], check=True, capture_output=True)
    (root / "docs").mkdir()
    (root / "docs").joinpath("page.md").write_text(
        "Voir scripts/outil.py pour le detail.\n", encoding="utf-8")
    (root / "scripts").mkdir()
    (root / "scripts").joinpath("outil.py").write_text("x = 1\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(root), "commit", "-qm", "base"],
                   check=True, capture_output=True)
    return root


def _noms(nb: int) -> list[str]:
    """Un jeu de noms assez grand pour declencher le decoupage."""
    return [f"absent_{i:04d}.yaml" for i in range(nb)] + ["outil.py", "page.md"]


def _passe_monolithique(root: pathlib.Path, noms: list[str]) -> set[str]:
    """La passe d'avant : UN `git grep` pour tous les motifs."""
    globs = [":(glob,icase)**/*" + ext for ext in CPD.SURFACES]
    brut = CPD._grep_f_paquet(root, "HEAD", noms, globs, CPD.threads_grep())
    prefixe = "HEAD:"
    return {p.removeprefix(prefixe) for p in CPD._chemins(brut)}


def _greps_lances(monkeypatch) -> list[list[str]]:
    """Les argv reellement passes a `git grep`, dans l'ordre."""
    vus: list[list[str]] = []

    def _espion(root, *args, stdin=None, codes=(0, 1)):
        vus.append(list(args))
        return b""

    monkeypatch.setattr(CPD, "_git", _espion)
    return vus


# ---------------------------------------------------------------------------
# 1. le decoupage est disjoint et couvrant
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(("nb", "k"), [(0, 4), (1, 4), (7, 4), (64, 8), (1000, 8)])
def test_le_decoupage_est_disjoint_et_couvrant(nb, k):
    """Aucun motif n'est perdu, aucun motif n'est duplique."""
    motifs = [f"m{i}" for i in range(nb)]
    paquets = CPD._paquets(motifs, k)
    reunion = [m for p in paquets for m in p]
    assert len(reunion) == len(set(reunion)), "un motif est duplique entre paquets"
    assert set(reunion) == set(motifs), "un motif est perdu"
    assert len(paquets) <= max(1, min(k, max(nb, 1))), "trop de paquets"


# ---------------------------------------------------------------------------
# 2. le verdict ne bouge pas
# ---------------------------------------------------------------------------

def test_la_passe_decoupee_rend_le_meme_ensemble(tmp_path):
    """La passe decoupee rend le MEME ensemble que la passe monolithique.

    C'est le pari de fond : un fichier est cite des qu'il contient l'un des
    motifs, donc l'union des paquets est l'ensemble exact de la passe
    monolithique. Si les deux ensembles divergeaient, le decoupage changerait
    le verdict de l'organe -- et il serait alors interdit.
    """
    root = _depot(tmp_path)
    noms = _noms(CPD.SEUIL_DECOUPAGE + 10)
    globs = [":(glob,icase)**/*" + ext for ext in CPD.SURFACES]

    monolithique = _passe_monolithique(root, noms)
    decoupee = CPD._grep_f(root, "HEAD", noms, globs)

    assert monolithique, "la fixture doit produire une preselection non vide"
    assert decoupee == monolithique, (
        "le decoupage a change l'ensemble des chemins : le correctif "
        "changerait le verdict, pas seulement le cout"
    )


def test_la_passe_decoupee_trouve_la_surface_citee(tmp_path):
    """Le temoin mord sur le CONTENU : la surface qui cite est trouvee."""
    root = _depot(tmp_path)
    noms = _noms(CPD.SEUIL_DECOUPAGE + 10)
    globs = [":(glob,icase)**/*" + ext for ext in CPD.SURFACES]
    cites = CPD._grep_f(root, "HEAD", noms, globs)
    assert "docs/page.md" in cites, cites
    assert "scripts/outil.py" not in cites, cites


# ---------------------------------------------------------------------------
# 3. le temoin mord : le decoupage a lieu
# ---------------------------------------------------------------------------

def test_le_decoupage_a_lieu(tmp_path, monkeypatch):
    """Sur un jeu de noms large, PLUSIEURS passes sont lancees.

    Sur le code d'avant, une seule passe monolithic est lancee : ce test
    echoue la-bas, et passe ici. C'est la preuve que le decoupage est
    reellement en place -- un test qui ne verrait que le RESULTAT passerait
    aussi bien sans decoupage.
    """
    root = _depot(tmp_path)
    noms = _noms(CPD.SEUIL_DECOUPAGE + 10)
    globs = [":(glob,icase)**/*" + ext for ext in CPD.SURFACES]
    vus = _greps_lances(monkeypatch)
    CPD._grep_f(root, "HEAD", noms, globs)
    greps = [a for a in vus if a and a[0] == "grep"]
    assert len(greps) > 1, (
        f"le decoupage n'a pas eu lieu : une seule passe lancee ({greps})"
    )


def test_un_petit_jeu_de_noms_n_est_pas_decoupe(tmp_path, monkeypatch):
    """En dessous du seuil, une seule passe : le decoupage ne serait pas amorti."""
    root = _depot(tmp_path)
    noms = ["outil.py", "page.md"]
    globs = [":(glob,icase)**/*" + ext for ext in CPD.SURFACES]
    vus = _greps_lances(monkeypatch)
    CPD._grep_f(root, "HEAD", noms, globs)
    greps = [a for a in vus if a and a[0] == "grep"]
    assert len(greps) == 1, greps
