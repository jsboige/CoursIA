"""Tests de scripts/ci/check_cited_paths.py (#26793, tranche T3).

L'organe resout les **jetons de chemin cites** hors lien markdown : une
cellule de carnet, un commentaire de code, une table, du texte libre. Le
lien markdown reste le ressort de l'organe des liens ; celui-ci ne compte
que ce que l'autre ne voit pas.

Chaque famille d'exclusion a son temoin, et le fichier porte un **controle
positif qui mord** : sans lui, « aucun jeton casse » serait indiscernable
d'un chemin de detection mort (un scanner qui ne trouve plus rien parce
qu'il ne regarde plus rien rend le meme verdict qu'un depot sain).
"""

import json
import pathlib
import subprocess
import sys

import pytest

ICI = pathlib.Path(__file__).resolve().parent
CI = ICI.parent
sys.path.insert(0, str(CI))

import check_cited_paths as C  # noqa: E402
import check_docs_links as DOCS  # noqa: E402


# ---------------------------------------------------------------------------
# Outils
# ---------------------------------------------------------------------------

def _ecrire(root: pathlib.Path, rel: str, contenu: str) -> pathlib.Path:
    """Ecrit un fichier dans le depot de test et le met sous git."""
    chemin = root / rel
    chemin.parent.mkdir(parents=True, exist_ok=True)
    chemin.write_text(contenu, encoding="utf-8")
    subprocess.run(["git", "-C", str(root), "add", "-A"],
                   check=True, capture_output=True)
    return chemin


def _carnet(cellules: list[str]) -> str:
    """Fabrique un carnet JSON dont les cellules sont des lignes de source."""
    return json.dumps({
        "cells": [{"cell_type": "code", "metadata": {}, "execution_count": None,
                   "outputs": [], "source": [ligne] } for ligne in cellules],
        "metadata": {"kernelspec": {"display_name": "Python 3", "language": "python",
                                    "name": "python3"}},
        "nbformat": 4, "nbformat_minor": 5,
    }, ensure_ascii=False)


@pytest.fixture
def depot(tmp_path, monkeypatch):
    """Un depot jetable, suivi par git, lie a l'oracle des liens.

    `check_docs_links` lit son global `REPO_ROOT` pour savoir si un fichier
    est dans un arbre de test et quels sont les entrees de premier niveau ;
    sans ce rebind, tout fichier d'un depot hors racine serait classe
    « fichier de test » et l'organe ne trouverait plus rien.
    """
    root = tmp_path / "depot"
    (root / "scripts").mkdir(parents=True)
    (root / "docs").mkdir()
    # Un fichier suivi, d'une extension que l'organe ne scanne pas : le
    # depot doit avoir un index non vide, sinon `git ls-files` ne rend rien
    # et l'instrument le prendrait pour une panne (exit 2).
    (root / "LICENSE").write_text("depot de test\n", encoding="utf-8")
    monkeypatch.setattr(DOCS, "REPO_ROOT", root)
    subprocess.run(["git", "init", "-q"], cwd=str(root), check=True,
                   capture_output=True)
    subprocess.run(["git", "-C", str(root), "add", "-A"],
                   check=True, capture_output=True)
    return root


def _cibles(resultat: C.ScanResult) -> set[tuple[str, str]]:
    return {(j.source, j.target) for j in resultat.non_resolus}


def _familles(resultat: C.ScanResult) -> dict[tuple[str, str], str]:
    return {(j.source, j.target): j.famille for j in resultat.jetons if j.famille}


# ---------------------------------------------------------------------------
# Detection
# ---------------------------------------------------------------------------

def test_un_jeton_casse_dans_une_cellule_de_carnet_est_signale(depot):
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent.py"]))
    resultat = C.scan(depot)
    assert ("docs/serie/carnet.ipynb", "scripts/absent.py") in _cibles(resultat)


def test_un_jeton_casse_dans_un_commentaire_de_code_est_signale(depot):
    _ecrire(depot, "scripts/outil.py",
            "# ce module suit docs/absent.md\nx = 1\n")
    resultat = C.scan(depot)
    assert ("scripts/outil.py", "docs/absent.md") in _cibles(resultat)
    surfaces = {j.surface for j in resultat.non_resolus}
    assert surfaces == {C.SURFACE_CODE}


def test_un_jeton_valide_est_resolu(depot):
    _ecrire(depot, "scripts/present.py", "x = 1\n")
    _ecrire(depot, "docs/page.md", "Le script scripts/present.py fait le calcul.\n")
    resultat = C.scan(depot)
    assert ("docs/page.md", "scripts/present.py") not in _cibles(resultat)


def test_le_chemin_resolu_par_l_echelle_des_ancetres(depot):
    """`scripts/x.py` cite depuis une serie designe le `scripts/` de CETTE serie.

    Sans l'echelle des ancetres, la citation serait declaree morte alors que
    le fichier existe dans le sous-dossier de la serie.
    """
    _ecrire(depot, "docs/serie/scripts/local.py", "x = 1\n")
    _ecrire(depot, "docs/serie/page.md", "Voir scripts/local.py pour le detail.\n")
    resultat = C.scan(depot)
    assert ("docs/serie/page.md", "scripts/local.py") not in _cibles(resultat)


def test_un_chemin_ancore_est_resolu_contre_son_fichier(depot):
    _ecrire(depot, "docs/serie/voisin.py", "x = 1\n")
    _ecrire(depot, "docs/serie/page.md", "Voir ./voisin.py pour le detail.\n")
    resultat = C.scan(depot)
    assert ("docs/serie/page.md", "./voisin.py") not in _cibles(resultat)


def test_le_lien_markdown_n_est_pas_compte_deux_fois(depot):
    """Le lien markdown est le ressort de l'organe des liens, pas celui-ci."""
    _ecrire(depot, "docs/page.md", "Voir [le script](scripts/absent.py).\n")
    resultat = C.scan(depot)
    assert resultat.non_resolus == []
    assert resultat.occurrences == 0


def test_un_bloc_de_code_est_un_exemple_pas_une_citation(depot):
    _ecrire(depot, "docs/page.md",
            "Exemple :\n\n```python\nimport scripts/absent.py\n```\n")
    resultat = C.scan(depot)
    assert resultat.non_resolus == []


def test_un_fichier_non_suivi_par_git_n_est_pas_scanne(depot):
    """Un scratch de lane ne doit pas changer le verdict de l'organe."""
    (depot / "docs" / "brouillon.md").write_text(
        "Voir scripts/absent.py\n", encoding="utf-8")
    resultat = C.scan(depot)
    assert resultat.non_resolus == []


# ---------------------------------------------------------------------------
# Familles d'exclusion -- une par une
# ---------------------------------------------------------------------------

def test_l_arbre_de_test_est_excuse(depot):
    _ecrire(depot, "tests/fixtures/donnee.md", "Voir tests/fixtures/absent.md\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("tests/fixtures/donnee.md",
                                "tests/fixtures/absent.md")] == C.EXCL_ARBRE_DE_TEST


def test_l_outil_embarque_est_excuse(depot):
    _ecrire(depot, "Roo-Code/README.md", "Voir Roo-Code/absent.md\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("Roo-Code/README.md",
                                "Roo-Code/absent.md")] == C.EXCL_OUTIL_EMBARQUE


def test_la_page_generee_est_excusee(depot):
    _ecrire(depot, "docs/genere.md",
            "<!-- FICHIER GENERE -->\nVoir docs/absent.md\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("docs/genere.md",
                                "docs/absent.md")] == C.EXCL_PAGE_GENEREE


def test_une_position_de_sortie_est_excusee(depot):
    _ecrire(depot, "scripts/outil.py",
            "# on ecrit --out results/mesure.json\nx = 1\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("scripts/outil.py",
                                "results/mesure.json")] == C.EXCL_SORTIE


def test_un_prefixe_de_sortie_est_excuse(depot):
    _ecrire(depot, "scripts/outil.py",
            "# le fichier results/mesure.json est conserve tel quel\nx = 1\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("scripts/outil.py",
                                "results/mesure.json")] == C.EXCL_SORTIE_PREFIXE


def test_le_scratch_du_depot_est_excuse(depot):
    """``.tmp/`` est le scratch du depot : un chemin qui y designe une sortie.

    Mesure : ``scripts/ci/heavy_batch.py`` et
    ``scripts/notebook_tools/pyodide_browser_run.py`` citent tous deux un plan
    ou un lot qu'ils ecrivent dans ce scratch -- ces citations n'ont aucune
    chance de resoudre, puisque rien n'y est versionne.
    """
    _ecrire(depot, "scripts/outil.py",
            "# le plan .tmp/plan.json est conserve tel quel\nx = 1\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("scripts/outil.py",
                                ".tmp/plan.json")] == C.EXCL_SORTIE_PREFIXE


def test_un_arbre_tiers_est_excuse(depot):
    """Un premier segment hors de notre arbre designe l'arbre d'un tiers."""
    _ecrire(depot, "docs/page.md", "Voir upstream/docs/absent.md\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("docs/page.md",
                                "upstream/docs/absent.md")] == C.EXCL_ARBRE_TIERS


def test_un_inventaire_externe_est_excuse(depot):
    """Un document qui declare l'inventaire d'un depot tiers est excuse.

    Ses jetons sont **relatifs au repertoire d'execution du depot externe**
    (cas « chemin relatif au repertoire d'execution » du recensement
    #26793) : ils ne peuvent pas resoudre contre notre arbre, et les
    « corriger » fabriquerait une citation vers chez nous.
    """
    _ecrire(depot, "docs/transients/2026-12-07-18220-inventaire.md",
            "> RAPPORT -- 2026-12-07 -- inventaire externe #18220 -- fige\n"
            "> Source : https://github.com/tiers/depot\n"
            "\n"
            "Voir scripts/absent.py dans le depot externe.\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    assert _familles(resultat)[("docs/transients/2026-12-07-18220-inventaire.md",
                                "scripts/absent.py")] == C.EXCL_INVENTAIRE_EXTERNE


def test_un_document_sans_marqueur_d_inventaire_n_est_pas_excuse(depot):
    """Le marqueur d'en-tete est la condition : sans lui, la citation mord."""
    _ecrire(depot, "docs/page.md", "Voir scripts/absent.py pour le detail.\n")
    resultat = C.scan(depot)
    assert ("docs/page.md", "scripts/absent.py") in _cibles(resultat)
    assert _familles(resultat).get(
        ("docs/page.md", "scripts/absent.py")) != C.EXCL_INVENTAIRE_EXTERNE


def test_un_marqueur_hors_en_tete_n_est_pas_une_declaration(depot):
    """La declaration vit dans le bloc d'en-tete (12 premieres lignes).

    Une mention du marqueur plus bas dans le corps n'est pas une
    declaration d'inventaire : la citation reste visible.
    """
    remplissage = "\n".join(f"ligne {i}" for i in range(1, 13))
    _ecrire(depot, "docs/page.md",
            remplissage + "\ninventaire externe #99999\nVoir scripts/absent.py.\n")
    resultat = C.scan(depot)
    assert ("docs/page.md", "scripts/absent.py") in _cibles(resultat)


def test_un_gabarit_illustratif_est_excuse(depot):
    """Un nom generique (colonne « Exemple ») est un gabarit, pas une citation.

    Le recensement de #26793 classe « nom generique : foo.py,
    new_topic.ipynb » en exclusion ; l'exemple canonique est
    `notebook.ipynb` cite par `.claude/agents/notebook-validator.md`.
    """
    _ecrire(depot, "docs/page.md",
            "Un exemple de carnet : MyIA.AI.Notebooks/ML/notebook.ipynb\n"
            "Un gabarit : scripts/foo.py\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    familles = _familles(resultat)
    assert familles[("docs/page.md",
                     "MyIA.AI.Notebooks/ML/notebook.ipynb")] == C.EXCL_GABARIT_ILLUSTRATIF
    assert familles[("docs/page.md", "scripts/foo.py")] == C.EXCL_GABARIT_ILLUSTRATIF


def test_le_gabarit_ne_mord_pas_sur_un_vrai_fichier():
    """La famille ne doit pas avaler les vrais noms de fichiers."""
    assert not C._est_gabarit_illustratif("scripts/test_notebook_integrity.py")
    assert not C._est_gabarit_illustratif("MyIA.AI.Notebooks/ML/QC-01.ipynb")
    assert C._est_gabarit_illustratif("new_topic.ipynb")
    assert C._est_gabarit_illustratif("FOO.py")


def test_un_chemin_local_non_versionne_est_excuse(depot):
    """Un chemin propre a une machine, gitignore par construction, est excuse.

    Mesure : `.gitignore` couvre `.claude/settings.local.json` ; le
    recensement de #26793 couvre `.claude/local/...`. Ces cibles ne sont
    pas verifiables en CI.
    """
    _ecrire(depot, "scripts/outil.py",
            "# la configuration .claude/settings.local.json est locale\n"
            "# .claude/local/arbitrations-user.md est propre a la machine\n"
            "x = 1\n")
    resultat = C.scan(depot)
    assert _cibles(resultat) == set()
    familles = _familles(resultat)
    assert familles[("scripts/outil.py",
                     ".claude/settings.local.json")] == C.EXCL_LOCAL_NON_VERSIONNE
    assert familles[("scripts/outil.py",
                     ".claude/local/arbitrations-user.md")] == C.EXCL_LOCAL_NON_VERSIONNE


# ---------------------------------------------------------------------------
# Controle positif qui mord
# ---------------------------------------------------------------------------

def test_le_controle_positif_mord_quand_le_compte_diffe(depot, capsys):
    """Un jeton casse non annonce doit faire echouer l'organe.

    C'est le temoin qui distingue « le depot est sain » de « le scan ne
    regarde plus rien ».
    """
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent.py"]))
    assert C.main(["--repo-root", str(depot), "--expect-broken", "1"]) == 0
    assert C.main(["--repo-root", str(depot), "--expect-broken", "0"]) == 1


def test_le_controle_positif_mord_si_la_detection_devient_morte(depot):
    """Une detection qui ne trouve plus rien doit faire echouer l'organe.

    Le depot est ici **sain** (aucun jeton casse) : `--expect-broken 1`
    doit donc echouer. C'est le versant du temoin : il mord sur un scan
    vivant, pas sur un scan mort.
    """
    _ecrire(depot, "scripts/present.py", "x = 1\n")
    assert C.main(["--repo-root", str(depot), "--expect-broken", "1"]) == 1


def test_un_scan_vide_est_une_erreur_d_instrument(tmp_path, capsys):
    """Un depot que l'instrument ne lit pas ne peut pas rendre « sain ».

    Le mutant `tracked_files -> []` laissait la suite verte : l'organe
    rendait « 0 non resolus » sur un depot qu'il n'avait pas lu, et le
    controle positif declarait « conforme ». Un scan vide est une panne
    d'instrument (exit 2), pas un verdict.
    """
    # Un depot git sans fichier suivi : `git ls-files` ne rend rien.
    vide = tmp_path / "vide"
    vide.mkdir()
    subprocess.run(["git", "init", "-q"], cwd=str(vide), check=True,
                   capture_output=True)
    assert C.main(["--repo-root", str(vide)]) == 2
    # Une racine qui n'est pas un depot : `git ls-files` echoue.
    assert C.main(["--repo-root", str(tmp_path / "absent")]) == 2
    # La panne se dit sur stderr : un exit 2 sans explication serait lu
    # comme un verdict manquant.
    assert "instrument" in capsys.readouterr().err


def test_le_controle_positif_mord_quand_un_jeton_remplace_un_autre(depot, tmp_path):
    """Le cardinal seul n'est pas une preuve.

    La baseline est figee sur deux jetons ; on remplace l'un des deux par un
    jeton nouveau. Le total reste 2, mais l'un des deux n'est pas connu :
    le controle positif doit donc echouer quand meme.
    """
    base = tmp_path / "baseline.json"
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent.py"]))
    _ecrire(depot, "docs/serie/carnet2.ipynb", _carnet(["voir scripts/absent2.py"]))
    assert C.main(["--repo-root", str(depot), "--baseline", str(base),
                   "--write-baseline"]) == 0
    # Le jeton de `carnet.ipynb` pointe ailleurs : un disparu, un nouveau.
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent3.py"]))
    assert C.main(["--repo-root", str(depot), "--baseline", str(base),
                   "--expect-broken", "2"]) == 1
    # Sans nouveau jeton, le meme compte passe : on remet l'etat initial.
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent.py"]))
    assert C.main(["--repo-root", str(depot), "--baseline", str(base),
                   "--expect-broken", "2"]) == 0


def test_un_jeton_hors_baseline_est_un_rc_1(depot, tmp_path):
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent.py"]))
    base = tmp_path / "baseline.json"
    assert C.main(["--repo-root", str(depot), "--baseline", str(base)]) == 1


def test_un_jeton_connu_est_absorbe_par_la_baseline(depot, tmp_path):
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent.py"]))
    base = tmp_path / "baseline.json"
    resultat = C.scan(depot)
    C.ecrire_baseline(resultat, base)
    assert C.main(["--repo-root", str(depot), "--baseline", str(base)]) == 0


def test_le_json_expose_le_compte_et_les_jetons(depot, capsys):
    _ecrire(depot, "docs/serie/carnet.ipynb", _carnet(["voir scripts/absent.py"]))
    assert C.main(["--repo-root", str(depot), "--json"]) == 1
    charge = json.loads(capsys.readouterr().out)
    assert charge["non_resolus"] == 1
    assert charge["jetons"][0]["target"] == "scripts/absent.py"
    assert charge["par_surface"] == {C.SURFACE_NOTEBOOK: 1}


def test_lexique_relatif_explicite_sans_modifier_le_scan_historique():
    text = '../direct.cs ../../direct.cs ./sub/file.py plain/file.py'
    assert [m.group(1) for m in C.EXPLICIT_CITED_PATH_PATTERN.finditer(text)] == [
        '../direct.cs', '../../direct.cs', './sub/file.py']
    assert [m.group(1) for m in C.CITED_PATH_PATTERN.finditer(text)] == [
        './sub/file.py', 'plain/file.py']
    assert not C.EXPLICIT_CITED_PATH_PATTERN.search('../direct.exe')
    assert not C.EXPLICIT_CITED_PATH_PATTERN.search('x../direct.cs')


def test_chemins_racine_par_segments_python():
    motif = C.CITED_PATH_PATTERN
    source = (
        'COMPRESSION = RACINE / "MyIA.AI.Notebooks" / "Compression"'
        ' / "symbol_codec_bridge.py"\n'
        'AUTRE = Path.cwd() / "docs" / "reference" / "guide.md"\n'
        'QUATRIEME = Path(repo, "scripts", "ci", "organ.py")\n'
        'NOUVEAU = RACINE / "MyIA.AI.Notebooks" / "SciencesCalcul"'
        ' / "Informatique" / "Compression" / "symbol_codec_bridge.py"\n'
    )
    cites = [c for par_ligne in C.citations_cellule_code(source, motif, "python")
             for c in par_ligne]
    assert [cible for _, cible in cites] == [
        "MyIA.AI.Notebooks/Compression/symbol_codec_bridge.py",
        "docs/reference/guide.md",
        "scripts/ci/organ.py",
        "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/symbol_codec_bridge.py",
    ]


def test_chemins_racine_par_segments_csharp():
    motif = C.CITED_PATH_PATTERN
    source = (
        'var p = Path.Combine(cwd, "MyIA.AI.Notebooks", "Compression",'
        ' "symbol_codec_bridge.py");\n'
        'var q = System.IO.Path.Combine(Path.GetFullPath("."),'
        ' "docs", "reference", "guide.md");\n'
        'var r = Path.Combine("..", "data", "livre.txt");\n'
    )
    cites = [c for par_ligne in C.citations_cellule_code(source, motif, "c#")
             for c in par_ligne]
    assert [cible for _, cible in cites] == [
        "MyIA.AI.Notebooks/Compression/symbol_codec_bridge.py",
        "docs/reference/guide.md",
        "../data/livre.txt",
    ]


def test_chemins_racine_ignores_tiers_et_noms_nus():
    motif = C.CITED_PATH_PATTERN
    source = (
        'TIERS = RACINE / "thirdparty" / "lib" / "foo.py"\n'
        'NU = RACINE / "juste-un-nom"\n'
        'COURT = Path(repo, "docs")\n'
        'var p = Path.Combine(cwd, "thirdparty", "foo.py");\n'
    )
    cites = [c for par_ligne in C.citations_cellule_code(source, motif, "python")
             for c in par_ligne]
    assert cites == []
    cites_cs = [c for par_ligne in C.citations_cellule_code(source, motif, "c#")
                for c in par_ligne]
    assert cites_cs == []


def test_chemin_racine_mort_signale_dans_un_carnet(depot):
    _ecrire(depot, "MyIA.AI.Notebooks/Compression/symbol_codec_bridge.py", "x = 1\n")
    code = ('COMPRESSION = RACINE / "MyIA.AI.Notebooks" / "Compression"'
            ' / "symbol_codec_bridge.py"')
    _ecrire(depot, "cours/book.ipynb", _carnet([code]))
    resultat = C.scan(depot)
    assert [j.target for j in resultat.jetons] == [
        "MyIA.AI.Notebooks/Compression/symbol_codec_bridge.py"]
    assert resultat.non_resolus == []
    # Deplace : la meme ligne devient un jeton non resolu, car le jeton
    # racine ne se resout qu'a la racine du depot.
    (depot / "MyIA.AI.Notebooks" / "Compression").rename(
        depot / "MyIA.AI.Notebooks" / "Compression2")
    resultat = C.scan(depot)
    assert [j.target for j in resultat.non_resolus] == [
        "MyIA.AI.Notebooks/Compression/symbol_codec_bridge.py"]


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))


def test_chemins_assembles_seulement_dans_les_appels_litteraux(depot):
    cible = '../data/livre.txt'
    pseudo = 'Path("..", "data", "faux.txt")'
    code = '\n'.join([
        'p = Path("..", "data", "livre.txt")',
        'var q = Path.GetFullPath(Path.Combine(',
        '    "..", "data", "livre.txt"));',
        'r = Path("../data/entier.txt")',
        's = Path(".", "direct.py")',
        f'# {pseudo}', f'// {pseudo}', f'/*\n{pseudo}\n*/',
        f"exemple = '{pseudo}'", f"prose = '''\n{pseudo}\n'''",
        'var v = @"Path.Combine("".."", ""data"", ""faux.txt"")";',
        'var t = """\nPath.Combine("..", "data", "faux.txt")\n""";',
        'p = Path("..", variable, "inconnu.txt")',
        'p = Path("..", "data", "prefixe.txt" + ext)',
        'p = AnotherPath("..", "data", "autre.txt")',
        'p = Path("data", "sans-ancre.txt")',
        'p = Path("..", "archive.zip")',
    ])
    cells = [{'cell_type': 'markdown', 'source': [pseudo + '\n', '\n']},
             {'cell_type': 'code', 'source': [code[:12], code[12:]]},
             {'cell_type': 'raw', 'source': pseudo}]
    _ecrire(depot, 'cours/book.ipynb', json.dumps({'cells': cells}))
    _ecrire(depot, 'docs/exemple.md', pseudo)
    _ecrire(depot, 'outil.py', '# ' + pseudo)
    resultat = C.scan(depot)
    assert [(t.line, t.target) for t in resultat.non_resolus] == [
        (3, cible), (4, cible), (6, '../data/entier.txt'), (7, './direct.py')]
    assert resultat.occurrences == 4


def test_noms_qualifies_et_positions_dans_les_cellules(depot):
    src = ('""""""\r\n'
           'é = 7 // 2; p = pathlib.Path(\r\n'
           '    "..", "corpus", "vrai.txt",\r\n)\r\n'
           'x = Path("..", "a.py"); y = "../corpus/b.py"; z = Path("..", "c.py")')
    cells = [{'cell_type': 'code', 'source': src},
             {'cell_type': 'code', 'source': 'var a = System.IO.Path.Combine(".", "c.cs");',
              'metadata': {'polyglot_notebook': {'kernelName': 'csharp'}}},
             {'cell_type': 'code', 'source': 'let a = Path("..", "exemple.txt");',
              'metadata': {'polyglot_notebook': {'kernelName': 'javascript'}}}]
    _ecrire(depot, 'cours/book.ipynb', json.dumps({'cells': cells}))
    assert [(j.line, j.target) for j in C.scan(depot).non_resolus] == [
        (2, '../corpus/vrai.txt'), (5, '../a.py'), (5, '../corpus/b.py'),
        (5, '../c.py'), (6, './c.cs')]


def _version(root, message):
    subprocess.run(["git", "-C", str(root), "-c", "user.name=Test", "-c",
                    "user.email=test@example.invalid", "commit", "-qam", message], check=True)
    return subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"],
                                   encoding="ascii").strip()


def test_diff_distingue_nouveau_ancien_et_baseline(depot, capsys):
    _ecrire(depot, "docs/guide.md", "Ancienne dette : scripts/ancien.py")
    _ecrire(depot, "scripts/tests/baseline_cited_paths.json", json.dumps({
        "jetons_non_resolus": [{"source": "docs/guide.md", "target": "scripts/connu.py"}]}))
    base = _version(depot, "base")
    _ecrire(depot, "docs/guide.md", "scripts/ancien.py scripts/connu.py scripts/nouveau.py")
    _version(depot, "trois citations")
    assert C.main(["--repo-root", str(depot), "--base", base, "--json"]) == 1
    assert [j["target"] for j in json.loads(capsys.readouterr().out)["jetons"]] == ["scripts/nouveau.py"]


def test_diff_deplacement_source_et_retour_apres_correction(depot, capsys):
    _ecrire(depot, "cours/data/corpus.txt", "abc")
    texte = _carnet(['texte = Path("./data/corpus.txt")', 'autre = Path("./data/ancien.txt")'])
    p = _ecrire(depot, "cours/ancien.ipynb", json.dumps(json.loads(texte), indent=2))
    base = _version(depot, "base")
    dest = depot / "cours" / "plus" / "nouveau.ipynb"
    dest.parent.mkdir()
    subprocess.run(["git", "-C", str(depot), "mv", str(p), str(dest)], check=True)
    _version(depot, "déplacement sans correction")
    args = ["--repo-root", str(depot), "--base", base, "--json"]
    assert C.main(args) == 1
    assert [j["target"] for j in json.loads(capsys.readouterr().out)["jetons"]] == ["./data/corpus.txt"]
    _ecrire(depot, "cours/plus/nouveau.ipynb", dest.read_text().replace("./data/corpus", "../data/corpus"))
    _version(depot, "citation réparée")
    assert C.main(args) == 0


def test_diff_cible_seule_et_ancrage_de_repli(depot, capsys):
    for source in ("docs/guide.md", "cours/guide.md"):
        _ecrire(depot, source, "Consulter data/corpus.txt puis data/ancienne.txt.")
    _ecrire(depot, "data/corpus.txt", "ancien")
    _ecrire(depot, "cours/data/corpus.txt", "cible de repli")
    base = _version(depot, "base")
    subprocess.run(["git", "-C", str(depot), "mv", "data/corpus.txt", "data/neuf.txt"], check=True)
    _version(depot, "renommer uniquement la cible")
    assert C.main(["--repo-root", str(depot), "--base", base, "--json"]) == 1
    assert [(j["source"], j["target"]) for j in json.loads(capsys.readouterr().out)["jetons"]] == [
        ("docs/guide.md", "data/corpus.txt")]


def test_diff_cible_supprimee_et_carnet_encode_ou_fragmente(depot, capsys):
    _ecrire(depot, "data/livre.txt", "livre")
    for nom, sources in [("echappe", ['p = Path("../data/livre.txt")']),
                         ("fragmente", ['p = Path("..", "data", "li', 'vre.txt")']),
                         ("barre", ['p = Path("../data/li', 'vre.txt")']),
                         ("guillemet", ['p = Path("..", "data", "li', 'vre.txt")'])]:
        texte = json.dumps({"cells": [{"cell_type": "code", "source": sources}]})
        if nom == "echappe":
            texte = texte.replace("livre", r"li\u0076re")
        elif nom == "barre":
            texte = texte.replace("data/li", r"data\u002Fli")
        elif nom == "guillemet":
            texte = texte.replace(r'\"li', r"\u0022li")
        _ecrire(depot, f"cours/{nom}.ipynb", texte)
    base = _version(depot, "base")
    (depot / "data/livre.txt").unlink()
    _version(depot, "supprimer le dernier fichier du dossier")
    assert C.main(["--repo-root", str(depot), "--base", base, "--json"]) == 1
    assert {j["source"] for j in json.loads(capsys.readouterr().out)["jetons"]} == {
        "cours/echappe.ipynb", "cours/fragmente.ipynb", "cours/barre.ipynb", "cours/guillemet.ipynb"}


def test_diff_vide_base_inconnue_et_interdiction_baseline_partielle(depot, tmp_path):
    base = _version(depot, "base")
    dest = tmp_path / "baseline.json"
    assert C.main(["--repo-root", str(depot), "--base", base]) == 0
    assert C.main(["--repo-root", str(depot), "--base", "revision-inconnue"]) == 2
    with pytest.raises(SystemExit):
        C.main(["--repo-root", str(depot), "--base", base, "--write-baseline", "--baseline", str(dest)])
    assert not dest.exists()


def test_diff_tete_figee_et_merge_base_divergente(depot, capsys):
    _ecrire(depot, "docs/guide.md", "Guide")
    base = _version(depot, "base commune")
    _ecrire(depot, "docs/guide.md", "Voir ./data/absent.py")
    tete = _version(depot, "tête de la PR")
    subprocess.run(["git", "-C", str(depot), "switch", "-q", "--detach", base], check=True)
    _ecrire(depot, "docs/guide.md", "Voir ./data/absent.py")
    _ecrire(depot, "docs/data/absent.py", "# cible propre à main")
    base_avancee = _version(depot, "main désormais distinct")
    assert C.main(["--repo-root", str(depot), "--base", base_avancee, "--head", tete, "--json"]) == 1
    assert [j["target"] for j in json.loads(capsys.readouterr().out)["jetons"]] == ["./data/absent.py"]
    assert C.main(["--repo-root", str(depot), "--base", base_avancee, "--head", "absente"]) == 2


def test_diff_perte_de_cible_via_un_lien_symbolique(depot, capsys):
    _ecrire(depot, "docs/guide.md", "Voir ../data/alias.txt")
    _ecrire(depot, "data/cible.bin", "valeur")
    try:
        (depot / "data/alias.txt").symlink_to("cible.bin")
    except OSError:
        pytest.skip("création de liens symboliques indisponible")
    subprocess.run(["git", "-C", str(depot), "add", "-A"], check=True)
    base = _version(depot, "alias valide")
    (depot / "data/cible.bin").unlink()
    _version(depot, "alias pendant")
    assert C.main(["--repo-root", str(depot), "--base", base, "--json"]) == 1
    assert [j["target"] for j in json.loads(capsys.readouterr().out)["jetons"]] == ["../data/alias.txt"]


def _deplacer_et_reecrire(depot: pathlib.Path, source: str, cible: str) -> None:
    """Deplace un fichier ET reecrit son contenu au-dela du seuil de similarite.

    `git diff -M` (seuil 50 %) doit alors voir une suppression et une
    addition, et non un renommage : c'est exactement le cas ou l'origine
    d'un jeton casse n'est plus relisible dans l'arbre de base.
    """
    subprocess.run(["git", "-C", str(depot), "mv", source, cible], check=True)
    corps = ("Ce document a ete reecrit de fond en comble pour la mesure. " * 20
             + "La reference scripts/absent.py reste citee dans la conclusion finale.\n")
    (depot / cible).write_text(corps, encoding="utf-8")
    subprocess.run(["git", "-C", str(depot), "add", "-A"], check=True, capture_output=True)


def test_diff_dette_heritee_apres_deplacement_source_reecrit(depot, capsys):
    """Une dette anterieure ne devient pas une offense quand la source bouge.

    Le fichier cite est deplace ET reecrit : git ne detecte pas le
    renommage, l'origine du jeton casse est le nom de tete, absent de
    l'arbre de base. La baseline est indexee par (source, cible) : sans
    remede, la dette que la PR n'a pas creee est comptee comme nouvelle.
    """
    _ecrire(depot, "docs/guide.md", "Consulter scripts/absent.py pour le detail.\n")
    _ecrire(depot, "scripts/tests/baseline_cited_paths.json", json.dumps({
        "jetons_non_resolus": [{"source": "docs/guide.md", "target": "scripts/absent.py"}]}))
    base = _version(depot, "base avec dette")
    _deplacer_et_reecrire(depot, "docs/guide.md", "docs/nouveau.md")
    _version(depot, "source deplacee et reecrite")
    # Temoin : git ne voit pas de renommage (c'est la condition du cas).
    # `-M` nomme aussi un renommage PARTIEL (`R087`) : la condition du cas
    # est l'absence de TOUT renommage, pas l'absence de `R100` seul.
    # `git diff --name-status` EMET des chemins : le citement est desactive
    # (`core.quotePath=false`), sinon un chemin non ASCII sort cite et
    # l'organe de quoting le refuse (invariant `quote_path_lint`).
    det = subprocess.check_output(
        ["git", "-C", str(depot), "-c", "core.quotePath=false",
         "diff", "--name-status", "-M", base, "HEAD"],
        encoding="utf-8")
    assert not any(l.startswith("R") for l in det.splitlines()), det
    assert "docs/nouveau.md" in det
    assert C.main(["--repo-root", str(depot), "--base", base, "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["jetons"] == []


def test_diff_nouvelle_citation_cassee_reste_rouge_apres_deplacement(depot, capsys):
    """Le remede du cas precedent n'absorbe que la dette deja presente.

    Une cible absente de l'arbre de base est une offense reelle : elle doit
    rester rouge, citee, meme quand la source a ete deplacee et reecrite.
    """
    _ecrire(depot, "docs/guide.md", "Consulter scripts/absent.py pour le detail.\n")
    _ecrire(depot, "scripts/tests/baseline_cited_paths.json", json.dumps({
        "jetons_non_resolus": [{"source": "docs/guide.md", "target": "scripts/absent.py"}]}))
    base = _version(depot, "base avec dette")
    _deplacer_et_reecrire(depot, "docs/guide.md", "docs/nouveau.md")
    (depot / "docs/nouveau.md").write_text(
        "Consulter scripts/absent.py et scripts/encore_absent.py pour le detail.\n", encoding="utf-8")
    _version(depot, "nouvelle citation cassee")
    assert C.main(["--repo-root", str(depot), "--base", base, "--json"]) == 1
    assert [j["target"] for j in json.loads(capsys.readouterr().out)["jetons"]] == [
        "scripts/encore_absent.py"]


def test_le_parallelisme_du_grep_ne_change_pas_le_verdict(depot, monkeypatch):
    """Le nombre de threads de la passe `git grep` ne change QUE le cout.

    `cited_paths_diff.threads_grep()` est lu a chaque appel, dans `_grep` et
    dans `_surfaces_citant` ; le test le rebind par une fonction pour prouver
    que le parallelisme n'altere ni l'ensemble des referents ni l'ordre
    d'agregation du verdict. Le temoin doit trouver des referents : sans
    cela, un organe aveugle rendrait le meme ensemble vide a tous les
    nombres de threads et le test serait vert pour une mauvaise raison.
    """
    _ecrire(depot, "docs/guide.md", "Voir scripts/absent.py et scripts/absent2.py.\n")
    _ecrire(depot, "cours/notes.py", "# scripts/absent.py\n")
    _ecrire(depot, "cours/autre.py", "# scripts/absent2.py\n")
    _version(depot, "base")

    arbre = C.DIFF.Arbre(str(depot), "HEAD")
    noms = {"absent.py", "absent2.py"}
    reference = C.DIFF._referents(arbre, noms)

    vues = []
    for threads in (1, 2, 8):
        monkeypatch.setattr(C.DIFF, "threads_grep", lambda n=threads: n)
        vues.append(C.DIFF._referents(arbre, noms))

    assert vues[0] == vues[1] == vues[2] == reference
    assert reference, "le temoin doit trouver des referents : sinon il ne mord pas"
    assert C.DIFF.threads_grep() >= 1, "l'organe ne doit jamais rendre moins d'un thread"
