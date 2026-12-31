"""Tests de la COUCHE DE CLASSIFICATION des lignes de code (#26364, T7).

Le module sous test est ``scripts/notebook_tools/comment_density_classify.py`` :
la PARTIE PURE de ``scripts/notebook_tools/check_code_comment_density.py``,
extraite de l'organe (#26364, tranche T7). Le module classe chaque ligne
physique d'une cellule (CODE, COMMENT, STRING_CONT, BLANK, EXCLUDED), rend le
COMPTE des lignes de code et de commentaire, et rend le VERDICT du ratchet.

Il ne parle a PERSONNE : ni reseau, ni disque, ni horloge, ni journal. Il
recoit des lignes de code deja lues et rend des comptes et des verdicts.
L'organe garde la lecture des carnets, les statistiques et les effets.

Quatre familles de tests vivent ici :

- les tests de PURETE : le module ne lit rien, n'ecrit rien, ne parle a
  personne (verifie sur son ARBRE SYNTAXTIQUE, pas sur une impression) ;
- les tests de CLASSIFICATION : Python ET C#, chaines, commentaires
  multi-lignes, verbatim, interpolation, directives ;
- les tests de COMPTE et de VERDICT ;
- les tests de COUTURE : l'organe rend exactement ce que le module rend, et
  les symboles qu'il republie sont BIENTOT le module -- une seule definition,
  deux consommateurs.

Run: python -m pytest scripts/tests/test_comment_density_classify.py
"""
from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPTS_DIR = HERE.parent
OUTILS_DIR = SCRIPTS_DIR / "notebook_tools"
MODULE_PATH = OUTILS_DIR / "comment_density_classify.py"
ORGAN_PATH = OUTILS_DIR / "check_code_comment_density.py"

# Le module pur est charge comme l'organe le charge : une seule instance, un
# seul espace de branchement.
if str(OUTILS_DIR) not in sys.path:
    sys.path.insert(0, str(OUTILS_DIR))

import comment_density_classify as cdc  # noqa: E402
import check_code_comment_density as organ  # noqa: E402


def _arbre_du_module() -> ast.Module:
    """L'arbre syntaxique du module : la source de verite de la purete."""
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Purete : le module ne parle a PERSONNE.
# ---------------------------------------------------------------------------

#: Modules qui ouvrent une porte sur le monde exterieur. ``io`` n'y est pas :
#: le module s'en sert pour ``io.StringIO``, un tampon EN MEMOIRE qui
#: alimente le tokenizer -- il n'ouvre aucun fichier.
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "datetime", "socket", "urllib",
    "requests", "http", "logging", "pathlib", "shutil", "tempfile",
    "threading", "concurrent", "asyncio", "json", "csv", "pickle",
}


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni disque, ni horloge, ni journal -- sur l'ARBRE SYNTAXTIQUE.

    Une impression de lecture ne prouve rien : c'est l'arbre qui dit ce que
    le module importe reellement.
    """
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                assert racine not in MODULES_INTERDITS, (
                    f"le module de classification importe {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in MODULES_INTERDITS, (
                f"le module de classification importe depuis {noeud.module}")


def test_le_module_n_importe_que_la_bibliotheque_standard():
    """La surface d'import du module est minime et explicite."""
    racines = set()
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            racines.update(a.name.split(".")[0] for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            racines.add((noeud.module or "").split(".")[0])
    # ``difflib`` est venue avec l'identification des CELLULES AJOUTEES
    # (``added_cells``) : c'est de la bibliotheque standard, sans porte sur
    # le monde exterieur (elle n'ouvre ni fichier ni reseau).
    assert racines <= {"__future__", "difflib", "io", "re", "tokenize"}, racines


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il ne fait que classer des lignes."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, f"le module de classification lit l'horloge ({nom}())"


def test_le_module_ne_lit_pas_le_disque_n_ecrit_pas_de_sortie():
    """Ni fichier ouvert, ni sortie ecrite : le module ne parle a PERSONNE."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "print", "sleep", "exit", "open", "read_text", "write_text",
                "read_bytes", "write_bytes", "system", "run", "Popen",
                "getLogger",
            }, f"le module de classification appelle {nom}()"


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_code_comment_density" not in alias.name
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_code_comment_density" not in (noeud.module or "")


def test_io_ne_sert_qu_au_tampon_du_tokenizer():
    """``io`` n'est la que pour le tampon EN MEMOIRE qui alimente le
    tokenizer -- il n'ouvre aucun fichier."""
    usages = {noeud.attr for noeud in ast.walk(_arbre_du_module())
              if isinstance(noeud, ast.Attribute)
              and isinstance(noeud.value, ast.Name)
              and noeud.value.id == "io"}
    assert usages <= {"StringIO"}, usages


# ---------------------------------------------------------------------------
# Classification Python.
# ---------------------------------------------------------------------------

def test_python_un_dans_une_chaine_n_est_pas_un_commentaire():
    classes = cdc.classify_python('s = "a # b"\nx = 1  # fin de ligne\n'
                                  '# ligne entiere\n')
    assert classes == [cdc.CODE, cdc.COMMENT, cdc.COMMENT]


def test_python_un_commentaire_de_fin_de_ligne_compte():
    """La ligne porte COMMENT meme si elle porte aussi du code."""
    classes = cdc.classify_python("x = 1  # invariant : x positif\n")
    assert classes == [cdc.COMMENT]


def test_python_interieur_de_docstring_ni_code_ni_commentaire():
    classes = cdc.classify_python('"""\ndocstring ligne interieure\n"""\n')
    assert classes == [cdc.CODE, cdc.STRING_CONT, cdc.STRING_CONT]


def test_python_magies_et_directives_exclues():
    classes = cdc.classify_python('%matplotlib inline\n!pip install x\n'
                                  '#r "NuGet: X, 1.0"\n#!csharp\nz = 1\n')
    assert classes == [cdc.EXCLUDED, cdc.EXCLUDED, cdc.EXCLUDED,
                       cdc.EXCLUDED, cdc.CODE]


def test_python_ligne_vide_est_blank():
    classes = cdc.classify_python("\n   \nx = 1\n")
    assert classes == [cdc.BLANK, cdc.BLANK, cdc.CODE]


def test_python_repli_announced_quand_le_tokenizer_echoue():
    """Le repli s'ANNONCE : la mesure approchee se dit, elle ne se cache pas.

    Une cellule qui n'est pas du Python fait echouer le tokenizer : le module
    ne leve pas, il degrade, et il previent l'appelant par la liste
    ``degraded`.
    """
    degrade: list = []
    classes = cdc.classify_python('verbeux = 1 if (else 0\n', degraded=degrade)
    assert degrade == ["python_tokenize"]
    assert classes == [cdc.CODE]


def test_python_repli_un_dans_une_chaine_reste_du_code():
    classes = cdc.classify_python('verbeux = 1 if (else 0\n'
                                  's = "cle # valeur"\n')
    assert classes[1] == cdc.CODE


def test_python_repli_interieur_de_docstring_est_string_cont():
    classes = cdc.classify_python('x = (1,\n"""\ndocstring\n"""\n')
    assert classes == [cdc.CODE, cdc.CODE, cdc.STRING_CONT, cdc.STRING_CONT]


def test_python_sans_repli_ne_degrade_pas():
    degrade: list = []
    cdc.classify_python("z = 1\n", degraded=degrade)
    assert degrade == []


# ---------------------------------------------------------------------------
# Classification C# / F#.
# ---------------------------------------------------------------------------

def test_csharp_un_dans_une_chaine_n_est_pas_un_commentaire():
    classes = cdc.classify_csharp('var s = "# pas un commentaire";\n'
                                  'var t = 1; // fin de ligne\n'
                                  '// ligne entiere\n')
    assert classes == [cdc.CODE, cdc.COMMENT, cdc.COMMENT]


def test_csharp_un_double_slash_dans_une_url_n_est_pas_un_commentaire():
    classes = cdc.classify_csharp('var u = "https://exemple.fr";\n')
    assert classes == [cdc.CODE]


def test_csharp_verbatim_multi_lignes():
    """Un verbatim ``@"..."`` porte son interieur en STRING_CONT."""
    classes = cdc.classify_csharp('var q = @"verbatim\ninterieur\n";\n'
                                  'var z = q.Length;\n')
    assert classes == [cdc.CODE, cdc.STRING_CONT, cdc.STRING_CONT, cdc.CODE]


def test_csharp_chaine_interpolee():
    """Le contenu entre accolades d'une chaine interpolee n'est pas du code."""
    classes = cdc.classify_csharp('var m = $"total: {a + b} sur {n}";\n')
    assert classes == [cdc.CODE]


def test_csharp_commentaire_de_bloc_multi_lignes():
    classes = cdc.classify_csharp('/* bloc\nsuite */ var a = 1;\n')
    assert classes == [cdc.COMMENT, cdc.COMMENT]


def test_csharp_directives_preprocesseur_exclues():
    """``#region`` et ``#endregion`` sont des DIRECTIVES, pas des commentaires."""
    classes = cdc.classify_csharp("#region Calcul\n#endregion\n")
    assert classes == [cdc.EXCLUDED, cdc.EXCLUDED]


def test_csharp_pragma_et_warning_exclus():
    classes = cdc.classify_csharp('#pragma warning disable CS0168\n'
                                  '#warning "attention"\n')
    assert classes == [cdc.EXCLUDED, cdc.EXCLUDED]


def test_fsharp_commentaire_de_ligne():
    classes = cdc.classify_csharp("let x = 1 // commentaire F#\n", fsharp=True)
    assert classes == [cdc.COMMENT]


def test_csharp_ligne_vide_est_blank():
    classes = cdc.classify_csharp("\nvar a = 1;\n")
    assert classes == [cdc.BLANK, cdc.CODE]


# ---------------------------------------------------------------------------
# Comptes par classe.
# ---------------------------------------------------------------------------

def test_le_commentaire_de_fin_de_ligne_compte_des_deux_cotes():
    """Une ligne a commentaire de fin de ligne compte AU NUMERATEUR et reste
    une ligne de CODE au denominateur : sans cela, un carnet dont chaque
    ligne porterait un commentaire reduirait le denominateur a zero et
    echapperait au garde par construction."""
    src = "x = 1  # note\n"
    classes = cdc.classify_python(src)
    assert cdc.count_lines(src, classes, "python") == {"code": 1, "comment": 1}


def test_une_ligne_entiere_commentaire_ne_compte_qu_au_numerateur():
    src = "# commentaire\nx = 1\n"
    classes = cdc.classify_python(src)
    assert cdc.count_lines(src, classes, "python") == {"code": 1, "comment": 1}


def test_le_compte_ignore_les_lignes_vides_et_exclues():
    src = "\n%matplotlib inline\nx = 1\n"
    classes = cdc.classify_python(src)
    assert cdc.count_lines(src, classes, "python") == {"code": 1, "comment": 0}


def test_le_compte_csharp_compte_le_commentaire_de_fin_de_ligne():
    src = 'var a = 1; // note\nvar b = 2;\n'
    classes = cdc.classify_csharp(src)
    assert cdc.count_lines(src, classes, "csharp") == {"code": 2, "comment": 1}


# ---------------------------------------------------------------------------
# Verdicts.
# ---------------------------------------------------------------------------

def _stats(code: int, comm: int) -> dict:
    return {"code_lines": code, "comment_lines": comm,
            "density": comm / code if code else None}


def test_verdict_un_carnet_ajoute_sous_le_seuil_rouge():
    v = cdc.verdict(None, _stats(100, 2))
    assert v["verdict"] == "RED"
    assert v["reason"] == "carnet ajoute sous le seuil"


def test_verdict_un_carnet_ajoute_au_dessus_du_seuil_est_vert():
    assert cdc.verdict(None, _stats(100, 8))["verdict"] == "OK"


def test_verdict_moins_de_quarante_lignes_non_juge():
    v = cdc.verdict(None, _stats(30, 0))
    assert v["verdict"] == "NOT_JUDGED"
    assert "30 lignes de code < 40" in v["reason"]


def test_verdict_une_modification_qui_passe_sous_le_seuil_rouge():
    v = cdc.verdict(_stats(100, 10), _stats(100, 2))
    assert v["verdict"] == "RED"
    assert "sous le seuil" in v["reason"]


def test_verdict_la_dette_heritee_reste_advisory():
    """Le stock de main n'est jamais juge : deja sous le seuil a la base, la
    modification qui y reste est ALREADY_BELOW, jamais RED."""
    v = cdc.verdict(_stats(100, 1), _stats(100, 2))
    assert v["verdict"] == "ALREADY_BELOW"


def test_verdict_une_base_sans_code_avec_tete_polyglotte_le_dit():
    """Le motif distingue « la PR l'introduit » d'une remesure IMPOSSIBLE."""
    v = cdc.verdict(_stats(0, 0), _stats(100, 2),
                    {"status": "skipped", "reason": "tete polyglotte"})
    assert v["verdict"] == "RED"
    assert "remesure de la base impossible" in v["reason"]
    assert "base sans code" not in v["reason"]


# ---------------------------------------------------------------------------
# Couture avec l'organe.
# ---------------------------------------------------------------------------

def test_l_organe_republie_les_symboles_du_module():
    """Une SEULE definition, deux consommateurs : l'organe REPARTIT les
    symboles du module, il ne les recopie pas."""
    for nom in ("CODE", "COMMENT", "STRING_CONT", "BLANK", "EXCLUDED",
                "MIN_DENSITY", "MIN_CODE_LINES"):
        assert getattr(organ, nom) is getattr(cdc, nom), nom
    for nom in ("classify_python", "classify_csharp", "verdict"):
        assert getattr(organ, nom) is getattr(cdc, nom), nom


def test_l_organe_compte_ce_que_le_module_compte():
    """Les statistiques de l'organe sont celles du module : meme source,
    meme compte, aucun ecart possible."""
    src = "\n".join([f"x{i} = {i}  # etape {i}" for i in range(20)]) + "\n"
    classes = cdc.classify_python(src)
    compte = cdc.count_lines(src, classes, "python")
    stats = organ.notebook_stats({
        "cells": [{"cell_type": "code", "execution_count": 1, "metadata": {},
                   "outputs": [], "source": src.splitlines(True)}],
        "metadata": {"kernelspec": {"name": "python3",
                                    "display_name": "python3"}},
        "nbformat": 4, "nbformat_minor": 5,
    })
    assert stats["code_lines"] == compte["code"]
    assert stats["comment_lines"] == compte["comment"]
    assert stats["per_language"]["python"]["code"] == compte["code"]
    assert stats["per_language"]["python"]["comment"] == compte["comment"]


def test_le_module_est_importable_seul():
    """Le module se charge SEUL, dans un interpreteur neuf : il ne doit rien
    emprunter a l'organe, et l'organe ne doit rien lui prêter."""
    programme = chr(10).join([
        "import sys",
        "sys.path.insert(0, %r)" % str(OUTILS_DIR),
        "import comment_density_classify as m",
        "print(m.classify_python('x = 1  # note" + chr(92) + "n'))",
    ])
    resultat = subprocess.run([sys.executable, "-c", programme],
                              capture_output=True, text=True, encoding="utf-8",
                              errors="replace")
    assert resultat.returncode == 0, resultat.stderr
    assert "COMMENT" in resultat.stdout, resultat.stdout
