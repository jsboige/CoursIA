"""Tests de `check_python_orphans` (#29031) -- modules Python invisibles.

L'organe mesure une classe : un module `.py` d'une serie qu'aucun carnet ne
rend visible. Les tests couvrent les REGLES de resolution (c'est la qu'ils
se jouent) et les deux controles exiges par l'issue :

- **controle positif** : un module volontairement non expose est signale ;
- **controle negatif** : `cooperative_games`, importe par plusieurs carnets
  de la serie GameTheory, n'est PAS signale.

Le reste des tests joue sur un ARBRE SYNTHETIQUE (`tmp_path`), donc sans
reseau et sans dependre de l'etat du depot.

Aucun litteral de ce fichier ne contient de saut de ligne : les sources des
cellules de carnet sont ecrites en une seule ligne, ce qui evite la
confusion entre le saut de ligne du SOURCE et celui du litteral.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_python_orphans as cpo


def _ecrire(racine: Path, chemin: str, contenu: str) -> None:
    p = racine / chemin
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(contenu, encoding="utf-8")


def _carnet(racine: Path, chemin: str, sources: list[str]) -> None:
    cellules = [
        {
            "cell_type": "code",
            "execution_count": 1,
            "metadata": {},
            "outputs": [],
            "source": src,
        }
        for src in sources
    ]
    _ecrire(
        racine,
        chemin,
        json.dumps(
            {
                "cells": cellules,
                "metadata": {},
                "nbformat": 4,
                "nbformat_minor": 5,
            }
        ),
    )


def _arbre(tmp_path: Path) -> Path:
    racine = tmp_path / "depot"
    racine.mkdir(parents=True, exist_ok=True)
    return racine


def test_un_module_importe_par_un_carnet_n_est_pas_signale(tmp_path):
    """Regle 0 : ce que le carnet expose n'est pas un orphelin."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
            ["from visible import demo"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/visible.py",
            "def demo(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/visible.py" in rapport["exposes"]
    assert rapport["orphelins_total"] == 0


def test_table_d_import_dynamique_ne_compte_que_la_colonne_chargee(tmp_path):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _carnet(racine, f"{serie}/Carnet.ipynb", ["import pont"])
    _ecrire(racine, f"{serie}/pont.py", '''import importlib
TABLE: list[tuple[str, str]] = [("leurre", "charge")]
AUTRE = [("faux", "non_charge")]
REBIND = [("alias", "variable_remplacee")]
def installer():
    for alias, cible in TABLE:
        importlib.import_module(cible)
    for alias, cible in AUTRE:
        print(cible)
    for alias, cible in REBIND:
        cible = "charge"
        importlib.import_module(cible)
''')
    for nom in ("leurre", "charge", "faux", "non_charge", "variable_remplacee"):
        _ecrire(racine, f"{serie}/{nom}.py", "")
    rapport = cpo.analyser(racine)
    assert f"{serie}/charge.py" in rapport["exposes"]
    for nom in ("leurre", "faux", "non_charge", "variable_remplacee"):
        assert f"{serie}/{nom}.py" in rapport["orphelins_non_couverts"]


@pytest.mark.parametrize("liaison", [
    "cible = 'autre'",
    "import os as cible",
    "from os import path as cible",
    "def cible(): pass",
    "async def cible(): pass",
    "class cible: pass",
    "try:\n            pass\n        except Exception as cible:\n            pass",
])
def test_table_dynamique_ignore_variable_reaffectee(liaison):
    from dependances.python_orphans_imports import _imports_de_sources

    source = (
        'import importlib\nTABLE = [("alias", "fantome")]\n'
        'def installer():\n    for alias, cible in TABLE:\n'
        f'        {liaison}\n        importlib.import_module(cible)\n'
    )
    modules = [item.module for item in _imports_de_sources([source])]
    assert "importlib" in modules
    assert "fantome" not in modules


@pytest.mark.parametrize("signature, affectation", [
    ("TABLE", ""),
    ("", "TABLE = []\n    "),
])
def test_table_dynamique_ignore_table_locale(signature, affectation):
    from dependances.python_orphans_imports import _imports_de_sources

    source = (
        'import importlib\nTABLE = [("alias", "fantome")]\n'
        f'def installer({signature}):\n    {affectation}'
        'for alias, cible in TABLE:\n        importlib.import_module(cible)\n'
    )
    modules = [item.module for item in _imports_de_sources([source])]
    assert "importlib" in modules
    assert "fantome" not in modules


def test_filtre_serie_conserve_les_racines_et_chemins_inter_series(tmp_path):
    """Le filtre porte sur le resultat, pas sur le graphe de visibilite."""
    racine = _arbre(tmp_path)
    cible = "MyIA.AI.Notebooks/Cible"
    autre = "MyIA.AI.Notebooks/Autre"
    _ecrire(racine, f"{cible}/visible.py", "")
    _ecrire(racine, f"{cible}/absent.py", "")
    _ecrire(racine, f"{autre}/relais.py", "import visible")
    _carnet(racine, f"{autre}/Carnet.ipynb", ["import relais"])
    global_ = cpo.analyser(racine)
    filtre = cpo.analyser(racine, series="Cible")
    assert f"{cible}/visible.py" in global_["exposes"]
    assert filtre["exposes"] == [f"{cible}/visible.py"]
    assert filtre["orphelins_non_couverts"] == [f"{cible}/absent.py"]
    assert filtre["modules_univers"] == 2
    assert filtre["modules_exposes"] == 1


def test_magic_matplotlib_ne_masque_pas_imports(tmp_path):
    """Deux imports reels restent visibles apres une magic d'affichage."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
            ["%matplotlib inline\nimport premier\nfrom second import demo"])
    for nom in ("premier", "second", "cache"):
        _ecrire(racine, f"MyIA.AI.Notebooks/Serie/{nom}.py", "def demo(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/premier.py" in rapport["exposes"]
    assert "MyIA.AI.Notebooks/Serie/second.py" in rapport["exposes"]
    assert rapport["orphelins_non_couverts"] == ["MyIA.AI.Notebooks/Serie/cache.py"]


@pytest.mark.parametrize("exemple", [
    "",
    'texte = """\n#!csharp\nimport cache\n"""\n',
], ids=["imports-seuls", "selecteur-dans-chaine"])
def test_preambule_autoreload_conserve_le_rapport_des_imports(tmp_path, exemple):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    carnet = f"{serie}/Carnet.ipynb"
    imports = exemple + "import premier\nfrom second import demo"
    for nom in ("premier", "second", "cache"):
        _ecrire(racine, f"{serie}/{nom}.py", "def demo(): return 1")
    _carnet(racine, carnet, [imports])
    temoin = cpo.analyser(racine)

    _carnet(racine, carnet, [
        "# Recharger les modules locaux\n%load_ext autoreload\n%autoreload 2\n" + imports
    ])
    rapport = cpo.analyser(racine)
    assert rapport == temoin
    assert rapport["exposes"] == [f"{serie}/premier.py", f"{serie}/second.py"]
    assert rapport["orphelins_non_couverts"] == [f"{serie}/cache.py"]


@pytest.mark.parametrize("source", [
    "%load_ext autoreload\n%autoreload 1\nimport faux",
    "%autoreload 2\nimport faux",
    "%load_ext autoreload\nimport faux",
    "x = 1\n%load_ext autoreload\n%autoreload 2\nimport faux",
    "%%bash\n%load_ext autoreload\n%autoreload 2\nimport faux",
    "#!csharp\n%load_ext autoreload\n%autoreload 2\nimport faux",
    "%load_ext autoreload\n%autoreload 2\n#!csharp\nimport faux",
    'texte = """\n%load_ext autoreload\n%autoreload 2\nimport faux\n"""',
], ids=["autre-mode", "sans-extension", "sans-mode", "apres-code", "shell",
        "selecteur-csharp-initial", "selecteur-csharp-apres", "chaine"])
def test_directives_hors_preambule_ne_creent_pas_d_import(tmp_path, source):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _carnet(racine, f"{serie}/Carnet.ipynb", [source, "import voisin"])
    for nom in ("faux", "voisin"):
        _ecrire(racine, f"{serie}/{nom}.py", "")
    rapport = cpo.analyser(racine)
    assert rapport["exposes"] == [f"{serie}/voisin.py"]
    assert rapport["orphelins_non_couverts"] == [f"{serie}/faux.py"]


@pytest.mark.parametrize(("kernelspec", "metadata_cellule"), [
    ({"name": ".net-csharp", "language": "C#", "display_name": ".NET (C#)"}, {}),
    ({"name": "python3", "language": "python", "display_name": "Python"},
     {"polyglot_notebook": {"kernelName": "csharp"}}),
], ids=["noyau-csharp", "cellule-polyglotte-csharp"])
def test_preambule_des_cellules_non_python_est_ignore(tmp_path, kernelspec, metadata_cellule):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    cellule = {"cell_type": "code", "id": "temoin", "metadata": metadata_cellule,
               "execution_count": None, "outputs": [],
               "source": "%load_ext autoreload\n%autoreload 2\nimport faux"}
    carnet = {"nbformat": 4, "nbformat_minor": 5,
              "metadata": {"kernelspec": kernelspec}, "cells": [cellule]}
    _ecrire(racine, f"{serie}/Carnet.ipynb", json.dumps(carnet))
    _ecrire(racine, f"{serie}/faux.py", "")
    rapport = cpo.analyser(racine)
    assert rapport["exposes"] == []
    assert rapport["orphelins_non_couverts"] == [f"{serie}/faux.py"]


def test_le_preambule_ipython_ne_valide_pas_un_import_transitif_dans_un_module(tmp_path):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _carnet(racine, f"{serie}/Carnet.ipynb", ["import visible"])
    _ecrire(racine, f"{serie}/visible.py", "%load_ext autoreload\n%autoreload 2\nimport faux")
    _ecrire(racine, f"{serie}/faux.py", "")
    rapport = cpo.analyser(racine)
    assert rapport["exposes"] == [f"{serie}/visible.py"]
    assert rapport["orphelins_non_couverts"] == [f"{serie}/faux.py"]


def test_magic_dans_chaine_et_cellule_shell_ne_sont_pas_du_python():
    """Ne jamais inventer un import dans une chaine ou une cellule shell."""
    sources = [
        'texte = """\n%matplotlib inline\nimport faux\n"""',
        '%%bash\n%matplotlib inline\nimport faux_shell',
    ]
    assert cpo._imports_de_sources(sources) == []


def test_un_module_non_importe_est_signale(tmp_path):
    """Le cas nominal : un module que rien n'atteint est signale."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/cache.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert rapport["orphelins_non_couverts"] == [
        "MyIA.AI.Notebooks/Serie/cache.py"
    ]
    assert rapport["orphelins_fond"] == []
    assert rapport["orphelins_total"] == 1


def test_un_module_atteint_par_un_test_seul_est_classe_fond(tmp_path):
    """Regle `fond` : verifie, mais vu par personne -- distingue du non couvert.

    Le test vit HORS de `scripts/` : un test de l'outillage du depot
    classerait son module en SUPPORT (exclu), ce qui est une autre classe.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/morceau.py", "def f(): return 1")
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/tests/test_morceau.py",
            "from morceau import f")
    rapport = cpo.analyser(racine)
    assert rapport["orphelins_fond"] == [
        "MyIA.AI.Notebooks/Serie/morceau.py"
    ]
    assert rapport["orphelins_non_couverts"] == []


def test_un_module_atteint_par_l_outillage_est_du_support(tmp_path):
    """Regle `support` : le code d'outillage n'est pas un orphelin."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/outil.py", "def f(): return 1")
    _ecrire(racine, "scripts/outillage/outil.py", "from outil import f")
    rapport = cpo.analyser(racine)
    assert rapport["modules_support_exclus"] == 1
    assert rapport["orphelins_total"] == 0


def test_import_qualifie_execute_les_paquets_parents(tmp_path):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _carnet(racine, f"{serie}/Carnet.ipynb", ["from app.sous.service import demo"])
    for chemin, source in {
        "app/__init__.py": "import dependance",
        "app/sous/__init__.py": "",
        "app/sous/service.py": "def demo(): return 1",
        "dependance.py": "",
        "autre/__init__.py": "",
    }.items():
        _ecrire(racine, f"{serie}/{chemin}", source)
    rapport = cpo.analyser(racine)
    assert set(rapport["exposes"]) == {
        f"{serie}/app/__init__.py", f"{serie}/app/sous/__init__.py",
        f"{serie}/app/sous/service.py", f"{serie}/dependance.py",
    }
    assert rapport["orphelins_non_couverts"] == [f"{serie}/autre/__init__.py"]


def test_une_serie_a_deux_niveux_est_resolue(tmp_path):
    """Regle 1 : `IIT/ICT-Series` -- la chaine des ancres va jusqu'a la racine.

    Une ancre arretee au premier niveau ne resoudrait jamais le paquet
    `ict` : la chaine des ancres va jusqu'a la racine des notebooks.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/IIT/ICT-Series/Carnet.ipynb",
            ["from ict import spectral"])
    _ecrire(racine, "MyIA.AI.Notebooks/IIT/ICT-Series/ict/__init__.py", "")
    _ecrire(racine, "MyIA.AI.Notebooks/IIT/ICT-Series/ict/spectral.py",
            "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/IIT/ICT-Series/ict/__init__.py" in (
        rapport["exposes"]
    )
    assert "MyIA.AI.Notebooks/IIT/ICT-Series/ict/spectral.py" in (
        rapport["exposes"]
    )


def test_un_nom_ambigu_ne_resout_pas_vers_toute_l_arborescence(tmp_path):
    """Regle 1, MESURE DE PRECISION : l'ancre exacte prime sur le repli.

    Deux series portent un module `helper`. Le carnet de `SerieA` vit dans
    un sous-repertoire : il doit resoudre `helper` vers SON ancetre
    (`SerieA/helper.py`), et non vers tous les `helper` de l'arbre.

    Sans la chaine des ancres, la resolution bascule sur le repli par NOM,
    qui est CONSERVATEUR : les deux `helper` seraient declares visibles, et
    `SerieB/helper.py` disparaitrait de la liste des orphelins. C'est donc
    ce temoin-la qui isole la regle 1.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/SerieA/docs/Carnet.ipynb",
            ["from helper import f"])
    _ecrire(racine, "MyIA.AI.Notebooks/SerieA/helper.py", "def f(): return 1")
    _ecrire(racine, "MyIA.AI.Notebooks/SerieB/helper.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/SerieA/helper.py" in rapport["exposes"]
    assert "MyIA.AI.Notebooks/SerieB/helper.py" not in rapport["exposes"]
    assert "MyIA.AI.Notebooks/SerieB/helper.py" in (
        rapport["orphelins_non_couverts"]
    )


def test_la_transitivite_est_suivie(tmp_path):
    """Un module atteint par un module atteint reste atteint."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/a.py", "import b")
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/b.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/b.py" in rapport["exposes"]


def test_un_import_relatif_est_resolu(tmp_path):
    """`from .frere import g` se resout depuis le PAQUET de l'importeur."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/a.py", "from .frere import g")
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/frere.py", "def g(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/frere.py" in rapport["exposes"]


def test_le_repli_par_nom_trouve_un_module_hors_chemin(tmp_path):
    """Regle 2 : les carnets calculent des racines a `sys.path` (indecidables).

    Le repli resout l'import par son NOM dans tout l'arbre des notebooks.
    C'est un repli CONSERVATEUR : il sous-signale plutot que de crier au
    loup.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
            ["from helpers.genai_helpers import une_aide"])
    _ecrire(racine,
            "MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py",
            "def une_aide(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/GenAI/shared/helpers/genai_helpers.py" in (
        rapport["exposes"]
    )


def test_une_cellule_illisible_ne_fait_perdre_les_autres(tmp_path):
    """Une cellule qui ne parse pas n'annule pas les imports voisins."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
            ["%%%", "from visible import demo"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/visible.py",
            "def demo(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/visible.py" in rapport["exposes"]


def test_un_carnet_illisible_est_signale_comme_tel(tmp_path):
    """Un carnet illisible est RENDE, pas lu comme un carnet vide."""
    racine = _arbre(tmp_path)
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", "pas du json")
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Autre.ipynb", ["print(1)"])
    rapport = cpo.analyser(racine)
    assert rapport["carnets_illisibles"] == [
        "MyIA.AI.Notebooks/Serie/Carnet.ipynb"
    ]
    assert rapport["carnets_lus"] == 1


def test_le_filtre_de_serie_ne_melange_pas_les_series(tmp_path):
    """`--series` restreint l'univers ET les carnets."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/a.py", "def f(): return 1")
    _ecrire(racine, "MyIA.AI.Notebooks/Autre/b.py", "def f(): return 1")
    rapport = cpo.analyser(racine, "Serie")
    assert rapport["modules_univers"] == 1
    assert rapport["orphelins_total"] == 0


def test_le_rapport_json_est_exploitable_et_strict_bloque(tmp_path, capsys):
    """`--json` produit une charge exploitable ; `--strict` fait rougir."""
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["print(1)"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/cache.py", "def f(): return 1")
    rc = cpo.main(["--root", str(racine), "--json"])
    charge = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert charge["orphelins_total"] == 1
    assert charge["orphelins_non_couverts"] == [
        "MyIA.AI.Notebooks/Serie/cache.py"
    ]
    rc = cpo.main(["--root", str(racine), "--json", "--strict"])
    capsys.readouterr()
    assert rc == 1


def test_le_controle_negatif_de_l_issue_ne_signale_pas_cooperative_games():
    """CONTROLE NEGATIF (depot reel) : `cooperative_games` est expose.

    Le paquet est importe par plusieurs carnets de la serie GameTheory.
    L'organe ne doit PAS le signaler -- c'est le controle negatif naturel
    de l'issue.

    Ce test joue sur l'arbre REEL du depot (census de la serie GameTheory) ;
    il est le SEUL test qui depende de l'etat du depot.
    """
    racine = Path(__file__).resolve().parents[3]
    if not (racine / "MyIA.AI.Notebooks").is_dir():
        pytest.skip("pas un checkout du depot")
    rapport = cpo.analyser(racine, "GameTheory")
    orphelins = set(rapport["orphelins_fond"]) | set(
        rapport["orphelins_non_couverts"]
    )
    assert (
        "MyIA.AI.Notebooks/GameTheory/cooperative_games/__init__.py"
        not in orphelins
    )


def test_un_module_charge_par_importlib_est_expose(tmp_path):
    """Regle 4 : `spec_from_file_location("coeur", "coeur.py")` expose `coeur`.

    Le carnet ne fait pas `import coeur` : il charge le fichier par son
    chemin. Sans la regle 4, `coeur.py` serait declare invisible.
    """
    racine = _arbre(tmp_path)
    _carnet(
        racine,
        "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
        [
            "import importlib.util",
            "_spec = importlib.util.spec_from_file_location('coeur', 'coeur.py')",
        ],
    )
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/coeur.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/coeur.py" in rapport["exposes"]
    assert rapport["orphelins_total"] == 0


def test_un_litteral_cite_dans_un_message_n_est_pas_une_exposition(tmp_path):
    """CONTROLE NEGATIF de la regle 4 : une citation n'est pas un chargement.

    Le carnet nomme `calcul.py` dans un message d'erreur, sans
    aucun idiome de chargement. Le module reste invisible : l'organe ne
    confond pas « le carnet parle de ce fichier » avec « le carnet
    l'execute ». (Un module sous `data/` servirait mal ce controle : il est
    classe support par la regle #29128 -- cf.
    `test_un_generateur_sous_data_est_du_support`.)
    """
    racine = _arbre(tmp_path)
    _carnet(
        racine,
        "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
        ["raise FileNotFoundError('voir calcul.py')"],
    )
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/calcul.py",
            "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/calcul.py" in (
        rapport["orphelins_non_couverts"]
    )


def test_une_cellule_magic_run_expose_le_script(tmp_path):
    """Regle 4, voie TEXTE : `%run data/generateur.py` execute le fichier.

    La cellule ne parse pas en Python ; le magic est lu en texte. C'est le
    seul cas ou l'organe lit autre chose que des imports.
    """
    racine = _arbre(tmp_path)
    _carnet(
        racine,
        "MyIA.AI.Notebooks/Serie/Carnet.ipynb",
        ["%run data/generateur.py"],
    )
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/data/generateur.py",
            "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/data/generateur.py" in rapport["exposes"]


def test_un_litteral_ambigu_ne_resout_pas_tous_les_homonymes(tmp_path):
    """Regle 4, precision : un nom de fichier ambigu ne resout rien.

    Deux series portent un `coeur.py` charge par chemin. Le repli par nom
    ne doit pas declarer les DEUX visibles : sans non-ambiguite, il ne
    resout rien, et les deux restent signales (l'organe sous-signale
    plutot que d'absoudre a tort).
    """
    racine = _arbre(tmp_path)
    _carnet(
        racine,
        "MyIA.AI.Notebooks/SerieA/Carnet.ipynb",
        ["import importlib.util",
         "_s = importlib.util.spec_from_file_location('coeur', 'coeur.py')"],
    )
    _ecrire(racine, "MyIA.AI.Notebooks/SerieA/coeur.py", "def f(): return 1")
    _ecrire(racine, "MyIA.AI.Notebooks/SerieB/coeur.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    # L'ancre exacte du carnet resout SerieA, et seulement elle.
    assert "MyIA.AI.Notebooks/SerieA/coeur.py" in rapport["exposes"]
    assert "MyIA.AI.Notebooks/SerieB/coeur.py" not in rapport["exposes"]


def test_un_chargement_litteral_se_transmet_comme_un_import(tmp_path):
    """Regle 4, voie transitive : `a.py` lance `b.py`, `b.py` devient vu.

    Le comparateur `run_comparison.py` est charge par un carnet puis lance
    l'adaptateur `pymc_voi.py` par `subprocess` avec un chemin litteral :
    la visibilite se transmet comme celle d'un import.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(
        racine,
        "MyIA.AI.Notebooks/Serie/a.py",
        "import subprocess, sys\n"
        "def run():\n"
        "    return subprocess.run([sys.executable, 'b.py'])\n",
    )
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/b.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/a.py" in rapport["exposes"]
    assert "MyIA.AI.Notebooks/Serie/b.py" in rapport["exposes"]


def test_un_helper_local_qui_lance_subprocess_expose_son_argument(tmp_path):
    """Regle 4, un saut : un module qui passe par `run_cmd(...)` autour de
    `subprocess.run` charge bien le script qu'il nomme.

    Mesure fondatrice : `Probas/DecisionTheory/voi/run_comparison.py` lance
    `pymc_voi.py` par `run_cmd`, jamais par `subprocess` direct.
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(
        racine,
        "MyIA.AI.Notebooks/Serie/a.py",
        "import subprocess, sys\n"
        "def run_cmd(cmd):\n"
        "    return subprocess.run(cmd)\n"
        "def compare():\n"
        "    return run_cmd([sys.executable, 'b.py'])\n",
    )
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/b.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/b.py" in rapport["exposes"]


def test_un_litteral_d_une_autre_fonction_n_est_pas_un_chargement(tmp_path):
    """Regle 4 bornee a l'UNITE dans un fichier `.py`.

    Un module qui appelle `subprocess` ici et cite `b.py` dans un message
    la-bas ne charge pas `b.py` : le garde s'applique par fonction, pas par
    fichier (meme exigence que la cellule d'un carnet).
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import a"])
    _ecrire(
        racine,
        "MyIA.AI.Notebooks/Serie/a.py",
        "import subprocess\n"
        "def run():\n"
        "    return subprocess.run(['ls'])\n"
        "def message():\n"
        "    return 'voir b.py'\n",
    )
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/b.py", "def f(): return 1")
    rapport = cpo.analyser(racine)
    assert "MyIA.AI.Notebooks/Serie/a.py" in rapport["exposes"]
    assert "MyIA.AI.Notebooks/Serie/b.py" in rapport["orphelins_non_couverts"]


def test_une_cellule_non_python_qui_lance_un_script_l_expose(tmp_path):
    """Regle 4 hors Python (#29128) : une cellule C# qui COMPOSE un chemin et
    LANCE un processus execute le script qu'elle nomme.

    Mesure fondatrice : `Search/Part4-Metaheuristics/MGS-07-TSP-CSharp.ipynb`
    cellule 29 -- `Path.Combine(dir, "mgs_tsp_gateway_driver.py")`, garde
    `File.Exists`, puis `new ProcessStartInfo` / `Process.Start`. La cellule
    ne parse pas en Python : le nom est lu en TEXTE.
    """
    racine = _arbre(tmp_path)
    cellule_csharp = (
        'using System.Diagnostics;\n'
        'using System.IO;\n'
        'string dir = Directory.GetCurrentDirectory();\n'
        'string candidate = Path.Combine(dir, "mgs_tsp_gateway_driver.py");\n'
        'if (!File.Exists(candidate)) throw new FileNotFoundException('
        '"mgs_tsp_gateway_driver.py introuvable");\n'
        'var psi = new ProcessStartInfo { FileName = "python", '
        'Arguments = candidate };\n'
        'using (var proc = Process.Start(psi)) { proc.WaitForExit(); }\n'
    )
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", [cellule_csharp])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/mgs_tsp_gateway_driver.py",
            "def run(payload): return payload")
    rapport = cpo.analyser(racine)
    assert ("MyIA.AI.Notebooks/Serie/mgs_tsp_gateway_driver.py"
            in rapport["exposes"])
    assert rapport["orphelins_total"] == 0


def test_une_cellule_non_python_qui_cite_le_nom_dans_une_exception_ne_l_expose_pas(
        tmp_path):
    """Le pendant negatif de la regle 4 hors Python : sans idiome de
    composition ou de lancement, le nom reste une citation.

    Un garde (`File.Exists`) et un message (`FileNotFoundException`) ne
    chargent rien -- meme distinction que `open` en Python.
    """
    racine = _arbre(tmp_path)
    cellule_csharp = (
        'using System.IO;\n'
        'if (!File.Exists("driver.py")) '
        'throw new FileNotFoundException("driver.py introuvable");\n'
    )
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", [cellule_csharp])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/driver.py",
            "def run(payload): return payload")
    rapport = cpo.analyser(racine)
    assert ("MyIA.AI.Notebooks/Serie/driver.py"
            in rapport["orphelins_non_couverts"])


def test_un_generateur_sous_data_est_du_support(tmp_path):
    """`**/data/**` est exclu de l'univers (#29128) : un repertoire de
    donnees porte des fixtures et leurs generateurs, du support par
    definition.

    Mesure du 2026-12-05 : les deux seuls `.py` suivis sous un `data/` sont
    des generateurs (`generer_demandes_credit.py`,
    `frontieres-learned-inputs/generate_inputs.py`).
    """
    racine = _arbre(tmp_path)
    _carnet(racine, "MyIA.AI.Notebooks/Serie/Carnet.ipynb", ["import serie"])
    _ecrire(racine, "MyIA.AI.Notebooks/Serie/serie.py", "def f(): return 1")
    _ecrire(racine,
            "MyIA.AI.Notebooks/Serie/data/generate_inputs.py",
            "def main(): pass")
    rapport = cpo.analyser(racine)
    assert rapport["orphelins_total"] == 0
    assert all("generate_inputs.py" not in p
               for p in rapport["orphelins_non_couverts"]
               + rapport["orphelins_fond"])
    # Le generateur reste dans l'univers -- il est seulement classe support.
    assert rapport["modules_support_exclus"] >= 1



def _oversight(tmp_path: Path, cellule: str, dossier_carnet: str) -> dict:
    """Un generateur declare, son lecteur de cles, et un carnet."""
    racine = _arbre(tmp_path)
    securite = "MyIA.AI.Notebooks/GenAI/Security"
    _carnet(racine, f"{securite}/{dossier_carnet}/Carnet.ipynb", [cellule])
    _ecrire(racine, f"{securite}/Oversight/oversight_llm_cachegen.py",
            "from cles import charge")
    _ecrire(racine, f"{securite}/Oversight/cles.py", "def charge(): pass")
    return cpo.analyser(racine)


def test_un_generateur_declare_dont_la_sortie_est_lue_est_du_support(tmp_path):
    rapport = _oversight(
        tmp_path, 'open("oversight-nim-llm-cache.json")', "Oversight")
    assert rapport["orphelins_total"] == 0
    # Ces chemins désignent l'arbre synthétique sous tmp_path, pas le dépôt :
    # valeurs attendues d'une comparaison, pas des lectures du dépôt
    # (la garde census_test_reads_outside_filter ne les signale plus, #34920).
    assert rapport["supports_declares"] == [
        "MyIA.AI.Notebooks/GenAI/Security/Oversight/cles.py",
        "MyIA.AI.Notebooks/GenAI/Security/Oversight/oversight_llm_cachegen.py",
    ]


@pytest.mark.parametrize("cellule, dossier", [
    ('open("autre-cache.json")', "Oversight"),
    ('open("oversight-nim-llm-cache.json")', "Ailleurs"),
])
def test_une_declaration_non_verifiee_ne_masque_rien(tmp_path, cellule, dossier):
    """La sortie n'est plus lue, ou lue hors du dossier : le signalement
    revient, declaration ou pas."""
    rapport = _oversight(tmp_path, cellule, dossier)
    assert rapport["orphelins_total"] == 2
    assert rapport["supports_declares"] == []


def test_les_entrees_applicatives_declarees_sont_des_racines(tmp_path):
    racine = _arbre(tmp_path)
    projet = "MyIA.AI.Notebooks/cross-series/matching-cv"
    autre = "MyIA.AI.Notebooks/cross-series/autre"
    _ecrire(racine, f"{projet}/main.py", "import moteur")
    _ecrire(racine, f"{projet}/moteur.py", "import noyau")
    _ecrire(racine, f"{projet}/noyau.py", "pass")
    _ecrire(racine, f"{projet}/scripts/fairness_report.py", "import mesure")
    _ecrire(racine, f"{projet}/mesure.py", "pass")
    _ecrire(racine, f"{autre}/main.py", "pass")

    rapport = cpo.analyser(racine, "cross-series")
    assert rapport["exposes"] == [
        f"{projet}/{nom}.py" for nom in ("main", "mesure", "moteur", "noyau")
    ]
    assert rapport["orphelins_non_couverts"] == [f"{autre}/main.py"]
    assert rapport["entrees_applicatives"] == [
        f"{projet}/main.py", f"{projet}/scripts/fairness_report.py"
    ]
    assert cpo.analyser(racine, "autre")["entrees_applicatives"] == []


def test_prevol_colab_documente_est_une_entree(tmp_path):
    racine = _arbre(tmp_path)
    dossier = "MyIA.AI.Notebooks/GenAI/shared/helpers"
    _ecrire(racine, f"{dossier}/colab_preflight.py", "import genai_helpers")
    _ecrire(racine, f"{dossier}/genai_helpers.py", "pass")
    _ecrire(racine, f"{dossier}/autre.py", "pass")

    rapport = cpo.analyser(racine, "GenAI")
    assert f"{dossier}/colab_preflight.py" in rapport["entrees_applicatives"]
    assert f"{dossier}/genai_helpers.py" in rapport["exposes"]
    assert f"{dossier}/autre.py" in rapport["orphelins_non_couverts"]


def test_lanceur_prover_documente_est_une_entree(tmp_path):
    racine = _arbre(tmp_path)
    projet = "MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests"
    _ecrire(racine, f"{projet}/run_prover_bg.py", "from prover import moteur")
    _ecrire(racine, f"{projet}/prover/__init__.py", "")
    _ecrire(racine, f"{projet}/prover/moteur.py", "pass")
    _ecrire(racine, f"{projet}/autre.py", "pass")

    rapport = cpo.analyser(racine, "SymbolicAI")
    assert f"{projet}/run_prover_bg.py" in rapport["entrees_applicatives"]
    assert f"{projet}/prover/moteur.py" in rapport["exposes"]
    assert f"{projet}/autre.py" in rapport["orphelins_non_couverts"]


# --- Regle 7 : les instruments DECLARES par une serie (#29128) ------------

def _manifeste(racine: Path, chemin: str, corps: str) -> None:
    _ecrire(racine, chemin, corps)


def test_un_instrument_declare_n_est_pas_signale(tmp_path):
    """Regle 7 : l'instrument declare par la serie sort du signalement."""
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _carnet(racine, f"{serie}/Carnet.ipynb", ["from visible import demo"])
    _ecrire(racine, f"{serie}/visible.py", "def demo(): return 1")
    _ecrire(racine, f"{serie}/instrument.py", "pass")
    _manifeste(racine, f"{serie}/ORPHELINS-DECLARES.yaml",
               "serie: Serie\n"
               "declarations:\n"
               "  - module: MyIA.AI.Notebooks/Serie/instrument.py\n"
               "    raison: instrument de protocole, resultats publies hors carnet\n")

    rapport = cpo.analyser(racine)
    assert f"{serie}/instrument.py" in rapport["instruments_declares"]
    assert f"{serie}/instrument.py" not in rapport["orphelins_non_couverts"]
    assert f"{serie}/instrument.py" not in rapport["orphelins_fond"]
    assert rapport["orphelins_total"] == 0
    assert rapport["declarations_refusees"] == []


def test_une_declaration_sans_raison_est_refusee(tmp_path):
    """Pas de raison, pas de declaration : le module reste signale."""
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _ecrire(racine, f"{serie}/instrument.py", "pass")
    _manifeste(racine, f"{serie}/ORPHELINS-DECLARES.yaml",
               "serie: Serie\n"
               "declarations:\n"
               "  - module: MyIA.AI.Notebooks/Serie/instrument.py\n")

    rapport = cpo.analyser(racine)
    assert f"{serie}/instrument.py" in rapport["orphelins_non_couverts"]
    assert rapport["instruments_declares"] == []
    assert len(rapport["declarations_refusees"]) == 1
    assert "raison" in rapport["declarations_refusees"][0]["motif"]


def test_une_declaration_ancree_sur_un_fichier_absent_est_annulee(tmp_path):
    """L'ancrage disparu annule la declaration : le module revient."""
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _ecrire(racine, f"{serie}/instrument.py", "pass")
    _manifeste(racine, f"{serie}/ORPHELINS-DECLARES.yaml",
               "serie: Serie\n"
               "declarations:\n"
               "  - module: MyIA.AI.Notebooks/Serie/instrument.py\n"
               "    raison: instrument de protocole\n"
               "    ancrage: docs/serie/protocole.md\n")

    rapport = cpo.analyser(racine)
    assert f"{serie}/instrument.py" in rapport["orphelins_non_couverts"]
    assert rapport["instruments_declares"] == []
    assert len(rapport["declarations_refusees"]) == 1
    assert "ancrage" in rapport["declarations_refusees"][0]["motif"]


def test_une_declaration_ancree_sur_un_fichier_present_est_honoree(tmp_path):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _ecrire(racine, f"{serie}/instrument.py", "pass")
    _ecrire(racine, "docs/serie/protocole.md", "protocole")
    _manifeste(racine, f"{serie}/ORPHELINS-DECLARES.yaml",
               "serie: Serie\n"
               "declarations:\n"
               "  - module: MyIA.AI.Notebooks/Serie/instrument.py\n"
               "    raison: instrument de protocole\n"
               "    ancrage: docs/serie/protocole.md\n")

    rapport = cpo.analyser(racine)
    assert rapport["instruments_declares"] == [
        f"{serie}/instrument.py"]
    assert rapport["declarations_refusees"] == []


def test_une_declaration_portant_sur_un_module_absent_est_perimee(tmp_path):
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _ecrire(racine, f"{serie}/autre.py", "pass")
    _manifeste(racine, f"{serie}/ORPHELINS-DECLARES.yaml",
               "serie: Serie\n"
               "declarations:\n"
               "  - module: MyIA.AI.Notebooks/Serie/disparu.py\n"
               "    raison: instrument de protocole\n")

    rapport = cpo.analyser(racine)
    assert rapport["declarations_perimees"] == [
        f"{serie}/disparu.py"]


def test_le_rapport_texte_nomme_les_trois_comptes_de_la_regle_7(tmp_path):
    """Le rapport texte dit ce que dit le rapport JSON : une declaration

    refusee ou perimee y est lisible, pas seulement dans le JSON.
    """
    racine = _arbre(tmp_path)
    serie = "MyIA.AI.Notebooks/Serie"
    _ecrire(racine, f"{serie}/instrument.py", "pass")
    _ecrire(racine, f"{serie}/cache.py", "pass")
    _manifeste(racine, f"{serie}/ORPHELINS-DECLARES.yaml",
               "serie: Serie\n"
               "declarations:\n"
               f"  - module: {serie}/instrument.py\n"
               "    raison: instrument de protocole\n"
               f"  - module: {serie}/cache.py\n"
               f"  - module: {serie}/disparu.py\n"
               "    raison: instrument de protocole\n")

    texte = cpo._texte(cpo.analyser(racine), top=30)
    assert "instruments declares  : 1" in texte
    assert "declarations refusees : 1" in texte
    assert "declarations perimees : 1" in texte
