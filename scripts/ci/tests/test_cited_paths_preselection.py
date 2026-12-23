"""La présélection `cited_paths` lit le corpus UNE fois, quel que soit le nombre de noms.

La passe `_referents` de `scripts/ci/cited_paths_diff.py` rend un ENSEMBLE de
chemins : un fichier est retenu si et seulement si son contenu porte l'un des
noms retirés par le diff. `git grep -F` essaie ces noms l'un après l'autre, et
le filtre des carnets les essayait ensuite dans une alternative d'autant de
branches : sur les 5 855 noms de #32023, l'organe dépassait son plafond.

Ce que ces tests prouvent :

1. **le verdict ne bouge pas** : l'ensemble rendu est celui de `git grep -F`,
   nom par nom et tous ensemble, sur un dépôt jetable qui porte les cas durs
   (espaces, accents, noms emboîtés, suffixes emboîtés, nom sans extension,
   lien symbolique, octets nuls) ;
2. **l'index répond comme une recherche de sous-chaîne**, sur des textes et
   des noms tirés au hasard ;
3. **le coût ne suit pas le nombre de noms** : ni les processus git lancés, ni
   les comparaisons faites sur un même contenu ;
4. **ce qui n'est pas cherché est dit** dans la sortie de l'organe.

Ce que ces tests ne prouvent pas : que l'organe passe sous 540 s sur le runner
de la CI. Cela se mesure sur la vraie tête de #32023, pas sur une fixture.
"""

import json
import pathlib
import random
import re
import subprocess
import sys

import pytest

ICI = pathlib.Path(__file__).resolve().parent
CI = ICI.parent
sys.path.insert(0, str(CI))

import check_cited_paths as C  # noqa: E402
import cited_paths_diff as CPD  # noqa: E402


# ---------------------------------------------------------------------------
# Outils
# ---------------------------------------------------------------------------

def _git(root: pathlib.Path, *args: str, stdin: bytes | None = None) -> bytes:
    return subprocess.run(
        ["git", "-C", str(root), "-c", "user.name=Test", "-c",
         "user.email=test@example.invalid", *args],
        input=stdin, check=True, capture_output=True).stdout


#: Contenu de chaque fichier du dépôt jetable. Les cas durs sont nommés.
CONTENUS: dict[str, bytes] = {
    "docs/page.md": "Voir scripts/outil.py pour le détail.\n".encode(),
    "docs/copie.md": "Voir scripts/outil.py pour le détail.\n".encode(),  # même blob
    "docs/MAJUSCULE.MD": b"scripts/outil.py",  # extension en capitales, sans fin de ligne
    "docs/debut.md": b"outil.py ouvre le fichier\r\n",
    "docs/compose.qmd": b"un nom emboite : mon-outil.py\n",  # `outil.py` est dedans
    "docs/compile.md": b"cache/outil.pyc\n",                 # `.py` dans `.pyc`
    "docs/interface.md": b"voir stubs/outil.pyi\n",          # `.py` dans `.pyi`
    "docs/espace.md": b"voir data/mon fichier.txt\n",
    "docs/accent.md": "voir data/été.md et data/resume.md\n".encode(),
    "docs/licence.md": b"Texte dans LICENSE\n",
    "docs/rien.md": b"aucun nom ici, 3.14 et fin.\n",
    "docs/casse.md": b"voir scripts/OUTIL.PY\n",
    "src/binaire.cs": b"\0\0\1 outil.py \0\n",
    "src/preuve.lean": b"-- voir a.py\n",
    "src/court.py": b".py",                                  # plus court que tout nom
    "carnets/c.ipynb": json.dumps(
        {"cells": [{"cell_type": "code", "source": ["open('data/livre.json')"]}]}).encode(),
    "data/hors-surface.txt": b"scripts/outil.py\n",
}

NOMS = ["outil.py", "mon-outil.py", "outil.pyi", "a.py", "livre.json", "mon fichier.txt",
        "été.md", "resume.md", "LICENSE", "absent.yaml", "archive.c++", "resultat-3.14",
        ".gitignore", "detail.md"]


@pytest.fixture(scope="module")
def arbre(tmp_path_factory) -> CPD.Arbre:
    root = tmp_path_factory.mktemp("cited") / "depot"
    root.mkdir()
    _git(root, "init", "-q")
    # Les blobs entrent par l'index : ni la casse du disque ni le droit de
    # créer un lien symbolique n'entrent en jeu.
    for rel, contenu in CONTENUS.items():
        oid = _git(root, "hash-object", "-w", "--stdin", stdin=contenu).decode().strip()
        _git(root, "update-index", "--add", "--cacheinfo", f"100644,{oid},{rel}")
    lien = _git(root, "hash-object", "-w", "--stdin", stdin=b"../scripts/outil.py").decode().strip()
    _git(root, "update-index", "--add", "--cacheinfo", f"120000,{lien},docs/lien.md")
    _git(root, "commit", "-qm", "base")
    return CPD.Arbre(root, "HEAD")


def _reference(arbre: CPD.Arbre, noms: list[str]) -> set[str]:
    """L'ancienne voie : un `git grep -F` pour tous les noms."""
    p = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(arbre.root), "grep", "--no-textconv",
         "-z", "-l", "-F", "-f", "-", "HEAD", "--",
         *(":(glob,icase)**/*" + ext for ext in CPD.SURFACES)],
        input=("\n".join(noms) + "\n").encode(), capture_output=True)
    assert p.returncode in (0, 1) and not p.stderr, p.stderr
    return {c.decode().removeprefix("HEAD:") for c in p.stdout.split(b"\0") if c}


# ---------------------------------------------------------------------------
# 1. le verdict ne bouge pas
# ---------------------------------------------------------------------------

def test_meme_ensemble_que_git_grep_tous_noms_ensemble(arbre):
    attendu = _reference(arbre, NOMS)
    assert {"docs/page.md", "docs/copie.md", "docs/MAJUSCULE.MD", "docs/licence.md",
            "docs/accent.md", "docs/espace.md", "src/binaire.cs"} <= attendu
    assert not {"docs/lien.md", "docs/rien.md", "docs/casse.md", "data/hors-surface.txt"} & attendu
    assert CPD._surfaces_citant(arbre, NOMS) == attendu


@pytest.mark.parametrize("nom", NOMS)
def test_meme_ensemble_que_git_grep_nom_par_nom(arbre, nom):
    assert CPD._surfaces_citant(arbre, [nom]) == _reference(arbre, [nom])


def test_un_nom_emboite_est_vu_dans_le_plus_long(arbre):
    """La présélection est une recherche de sous-chaîne, pas de jeton entier.

    `outil.py` se lit dans `mon-outil.py`, `outil.pyc` et `outil.pyi`. Une
    comparaison de jetons entiers les perdrait, et perdre un référent, c'est
    perdre un constat : le balayeur ne juge que ce qu'on lui donne.
    """
    vus = CPD._surfaces_citant(arbre, ["outil.py", "outil.pyi"])
    assert {"docs/compose.qmd", "docs/compile.md", "docs/interface.md"} <= vus


@pytest.mark.parametrize("noms", [["outil.py", "absent.pyi"], ["absent.py", "outil.pyi"]])
def test_un_suffixe_qui_en_commence_un_autre(arbre, noms):
    """`stubs/outil.pyi` porte `outil.py` comme `outil.pyi`.

    À un point donné, l'expression ne rend qu'un suffixe. Les deux doivent
    être essayés, quel que soit celui du nom cherché.
    """
    vus = CPD._surfaces_citant(arbre, noms)
    assert "docs/interface.md" in vus
    assert vus == _reference(arbre, noms)


# ---------------------------------------------------------------------------
# 2. l'index répond comme une recherche de sous-chaîne
# ---------------------------------------------------------------------------

def test_index_equivalent_a_la_sous_chaine_sur_tirages():
    alea = random.Random(31742)
    lettres = "a.py é"
    vrais = 0
    for _ in range(4000):
        noms = {"".join(alea.choices(lettres, k=alea.randint(2, 5)))
                for _ in range(alea.randint(1, 4))}
        texte = "".join(alea.choices(lettres + "\n", k=alea.randint(0, 40)))
        index = CPD.IndexNoms(noms)
        assert {n.encode() for n in noms} == index.noms | set(index.sans_suffixe)
        attendu = re.search("|".join(re.escape(n) for n in sorted(noms)), texte) is not None
        assert index.cite_texte(texte) == attendu, (noms, texte)
        ancres = {n for n in noms if n.encode() in index.noms}
        assert index.cite(texte.encode()) == any(n in texte for n in ancres), (ancres, texte)
        vrais += attendu
    assert 500 < vrais < 3500, f"le tirage doit porter les deux réponses ({vrais} vraies)"


def test_index_accepte_un_demi_codet_isole():
    """Un carnet JSON peut porter `\\ud83d` seul : ce n'est pas une panne."""
    index = CPD.IndexNoms(["outil.py"])
    assert index.cite_texte("\ud83d outil.py")
    assert not index.cite_texte("\ud83d")


# ---------------------------------------------------------------------------
# 3. le coût ne suit pas le nombre de noms
# ---------------------------------------------------------------------------

def test_le_nombre_de_processus_git_ne_suit_pas_le_nombre_de_noms(arbre, monkeypatch):
    """Le témoin mord : l'ancien découpage lançait une passe par paquet de noms."""
    lances: list[list[str]] = []

    class Espion(subprocess.Popen):
        def __init__(self, argv, *args, **kwargs):
            lances.append(list(argv))
            super().__init__(argv, *args, **kwargs)

    monkeypatch.setattr(subprocess, "Popen", Espion)
    monkeypatch.setattr(CPD, "threads_grep", lambda: 8)
    comptes = {}
    for nb in (1, 100, 3000):
        lances.clear()
        CPD._referents(arbre, ["outil.py"] + [f"absent_{i:04d}.yaml" for i in range(nb)])
        comptes[nb] = (sum("grep" in argv for argv in lances), len(lances))
    assert len(set(comptes.values())) == 1, comptes
    assert comptes[1] == (1, 9), "huit lecteurs du corpus, une passe `-E` sur les carnets"


def test_les_noms_sans_extension_tiennent_en_une_passe(arbre, monkeypatch):
    """Ils gardent `git grep`, mais en une passe, et leur nombre est connu."""
    passes = []
    vrai = CPD._git
    monkeypatch.setattr(CPD, "_git",
                        lambda root, *a, **k: passes.append(a) or vrai(root, *a, **k))
    noms = ["LICENSE"] + [f"SANSPOINT{i}" for i in range(200)]
    assert CPD._surfaces_citant(arbre, noms) == {"docs/licence.md"}
    assert [a[0] for a in passes] == ["grep"]
    assert len(CPD.IndexNoms(noms).sans_suffixe) == 201


def test_les_comparaisons_ne_suivent_pas_le_nombre_de_noms():
    """Sur un même contenu, 5 000 noms coûtent autant de comparaisons que 5."""
    class Compteur(set):
        appels = 0

        def __contains__(self, element):
            Compteur.appels += 1
            return super().__contains__(element)

    contenu = b"voir data/fichier_9999.yaml et scripts/outil.py\n" * 50
    mesures = []
    for nb in (5, 5000):
        index = CPD.IndexNoms(f"absent_{i:04d}.yaml" for i in range(nb))
        index.noms = Compteur(index.noms)
        Compteur.appels = 0
        assert not index.cite(contenu)
        mesures.append(Compteur.appels)
    assert mesures == [50, 50], mesures


# ---------------------------------------------------------------------------
# 4. de bout en bout : le filtre des carnets et la sortie
# ---------------------------------------------------------------------------

@pytest.fixture
def retrait(tmp_path) -> tuple[pathlib.Path, str]:
    """Un diff qui retire trois cibles, dont une hors de l'alphabet des citations."""
    root = tmp_path / "depot"
    (root / "data").mkdir(parents=True)
    (root / "docs").mkdir()
    _git(root, "init", "-q")
    for nom in ("livre.txt", "autre.json", "été.txt"):
        (root / "data" / nom).write_text(nom, encoding="utf-8")
    coupe = {"cell_type": "code", "source": ['p = "../data/li', 'vre.txt"']}
    sortie = {"cell_type": "code", "source": ["x = 1"],
              "outputs": [{"text": ["../data/autre.json"]}]}
    for nom, cellule in (("coupe", coupe), ("sortie", sortie)):
        (root / "docs" / f"{nom}.ipynb").write_text(json.dumps({"cells": [cellule]}),
                                                    encoding="utf-8")
    _git(root, "add", "-A")
    _git(root, "commit", "-qm", "base")
    base = _git(root, "rev-parse", "HEAD").decode().strip()
    _git(root, "rm", "-rq", "data")
    _git(root, "commit", "-qm", "retrait")
    return root, base


def test_le_filtre_des_carnets_est_l_index_pas_une_alternative(retrait):
    """L'alternative de 5 855 branches coûtait plus que `git grep` lui-même."""
    root, base = retrait
    vus = {}

    def scanner(arbre, sources, racine):
        vus.update(arbre.prefiltre_carnets)
        return C._scan_revision(arbre, sources, racine)

    resultat, _ = CPD.scan_diff(root, base, "HEAD", scanner, C.CITED_EXTENSIONS)
    assert set(vus) == {"docs/coupe.ipynb", "docs/sortie.ipynb"}
    assert all(isinstance(filtre, CPD.IndexNoms) for filtre in vus.values())
    # Un nom coupé entre deux lignes de cellule est vu ; une sortie n'est pas une citation.
    assert [(j.source, j.target) for j in resultat.non_resolus] == [
        ("docs/coupe.ipynb", "../data/livre.txt")]


def test_la_sortie_dit_les_noms_et_la_voie_qui_les_cherche(retrait, capsys):
    root, base = retrait
    args = ["--repo-root", str(root), "--base", base]
    assert C.main([*args, "--json"]) == 1
    assert json.loads(capsys.readouterr().out)["preselection"] == {
        "noms": 2, "sans_suffixe": 0, "hors_alphabet": 1}
    assert C.main(args) == 1
    assert ("preselection : 2 noms retires cherches en une lecture, dont 0 sans extension "
            "par git grep ; 1 hors alphabet, non cherches") in capsys.readouterr().out
