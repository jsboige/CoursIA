#!/usr/bin/env python3
"""Tests du MODE STRICT de l'inventaire des noms de carnets (#31801).

Ce module est distinct de `test_inventory_notebook_names.py` : il porte le
jeu de tests du mode strict (prefixe de serie, padding, casse du suffixe de
noyau) et les exemptions declarees. La separation tient les deux modules
sous le plafond de 800 lignes du cliquet de taille des scripts (#26364).
"""
import contextlib
import functools
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = subprocess.check_output(
    ["git", "rev-parse", "--show-toplevel"],
    cwd=os.path.dirname(os.path.abspath(__file__)) + "/../..",
    text=True,
    encoding="utf-8",
).strip()


def run(cmd, **kw):
    """Lance un sous-process avec cwd=repo root."""
    return subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True,
                         encoding="utf-8", errors="replace", **kw)


def _git(repo, *args):
    """git dans un depot temporaire (cwd=repo)."""
    return subprocess.run(["git"] + list(args), cwd=repo, capture_output=True,
                          text=True, encoding="utf-8", errors="replace")


def _notebook_json(kernelspec="python3"):
    """Carnet minimal : le kernelspec est ce que l'inventaire mesure."""
    return json.dumps({
        "cells": [],
        "metadata": {"kernelspec": {"name": kernelspec,
                                    "display_name": "Python 3",
                                    "language": "python"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }, ensure_ascii=False, indent=1)


# --------------------------------------------------------------- mode strict (#31801)
#
# Le mode strict exige prefixe de serie + padding >= 2 chiffres + suffixe de
# noyau a la casse canonique. Il REUSAGE les organes natifs : c'est ce que
# ces tests verifient (par prefixed), pas une grammaire reecrite.
#
# Corpus FIGE (revue de #29127) : les tests ne mesurent JAMAIS `origin/main`
# au moment de l'execution -- une PR sans rapport qui ajoute un nom de carnet
# ferait rougir les PRs SUIVANTES, jamais celle qui l'a introduit.


@functools.lru_cache(maxsize=1)
def _load_strict_module():
    """Charge inventory_names_strict.py comme module (test unitaire direct)."""
    import importlib.util
    if REPO_ROOT not in sys.path:
        sys.path.insert(0, REPO_ROOT)
    script = os.path.join(REPO_ROOT,
                          "scripts/notebook_tools/inventory_names_strict.py")
    spec = importlib.util.spec_from_file_location(
        "inventory_names_strict_under_test", script)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@functools.lru_cache(maxsize=1)
def _load_inventory_module():
    """Charge l'organe d'inventaire une fois pour ses appels en processus."""
    import importlib.util
    if REPO_ROOT not in sys.path:
        sys.path.insert(0, REPO_ROOT)
    script = os.path.join(REPO_ROOT,
                          "scripts/notebook_tools/inventory_notebook_names.py")
    spec = importlib.util.spec_from_file_location(
        "inventory_notebook_names_for_strict_tests", script)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_le_mode_strict_refuse_les_deux_exemples_de_l_issue():
    """#31801 — les deux exemples NOMMES par l'issue.

    `2.1-Workflow-ML.ipynb` sort non conforme (ni prefixe de serie, ni
    suffixe de noyau) ; `PyDS-01-Python_pour_la_Data_Science-Python.ipynb`
    sort conforme (prefixe + numero paddé + suffixe a la casse canonique).
    """
    strict = _load_strict_module()
    ecarts = strict.strict_gaps("2.1-Workflow-ML.ipynb")
    assert strict.GAP_PREFIX in ecarts, \
        "2.1-Workflow-ML.ipynb doit manquer de prefixe de serie : %r" % (ecarts,)
    assert strict.GAP_SUFFIX in ecarts, \
        "2.1-Workflow-ML.ipynb doit manquer de suffixe de noyau : %r" % (ecarts,)
    conformes = strict.strict_gaps("PyDS-01-Python_pour_la_Data_Science-Python.ipynb")
    assert conformes == [], \
        "PyDS-01-Python_pour_la_Data_Science-Python.ipynb doit etre conforme : %r" % (conformes,)


def test_le_mode_strict_reutilise_la_lecture_du_garde_de_zero_pad():
    """Le padding est juge par le MEME parseur que le garde de zero-pad.

    Le garde `check_series_zero_pad.py` lit `parse_name(...).number` et
    signale un nombre d'un seul chiffre (#15489 : `GameTheory-3a` livre
    `number="3"`). Le mode strict doit lire exactement la meme chose : la
    lettre d'accretion ne sauve pas le padding, et un nombre paddé n'est pas
    signale.
    """
    strict = _load_strict_module()
    assert strict.GAP_PADDING in strict.strict_gaps("GameTheory-3a-Nash-Python.ipynb"), \
        "GameTheory-3a : un chiffre, le padding manque (comme chez le garde)"
    assert strict.GAP_PADDING not in strict.strict_gaps("GameTheory-04c-Nash-Python.ipynb"), \
        "GameTheory-04c : deux chiffres, le padding est la"


def test_le_mode_strict_signale_la_casse_du_suffixe_de_noyau():
    """La casse est jugee par le garde de casse (`KERNEL_CANONICAL`)."""
    strict = _load_strict_module()
    assert strict.GAP_SUFFIX_CASE in strict.strict_gaps("Search-01-Foo-Csharp.ipynb"), \
        "-Csharp est hors casse canonique"
    assert strict.GAP_SUFFIX_CASE not in strict.strict_gaps("Search-01-Foo-CSharp.ipynb"), \
        "-CSharp est la casse canonique"
    assert strict.GAP_SUFFIX not in strict.strict_gaps("Search-01-Foo-CSharp.ipynb"), \
        "-CSharp est un suffixe de noyau present"


def test_le_mode_strict_accepte_le_suffixe_de_langue_apres_le_noyau():
    """Format cible : `...-<Noyau>[_<langue>]`.

    Le jumeau traduit garde les exigences du canon : seul le suffixe de langue
    final est tolere, le noyau reste requis et sa casse reste jugee.
    """
    strict = _load_strict_module()
    for lang in ("en", "es", "zh"):
        nom = "CaseStudy-01-barbie-schreck-Python_%s.ipynb" % lang
        assert strict.strict_gaps(nom) == [], nom
    assert strict.strict_gaps("Search-01-Foo-Lean-Python_en.ipynb") == []
    assert strict.strict_gaps("Search-01-Foo_en.ipynb") == [strict.GAP_SUFFIX]
    assert strict.strict_gaps("Search-01-Foo-Csharp_en.ipynb") == [
        strict.GAP_SUFFIX_CASE]
    assert strict.strict_gaps("Search-01-Foo-Python_ml.ipynb") == [
        strict.GAP_SUFFIX], "`_ml` n'est pas une langue"


def test_la_largeur_suit_le_plus_grand_numero_pas_le_nombre_de_carnets():
    """#31810 -- plus de 100 carnets, numeros sous 100 : deux chiffres suffisent.

    Cas mesure sur ICT et GameTheory : jumeaux de noyau et traductions font
    depasser 100 carnets a une serie dont le numero maximal reste a deux
    chiffres.
    """
    strict = _load_strict_module()
    chemins = [
        "MyIA.AI.Notebooks/S/Serie-%02d-Sujet%d-Python.ipynb" % (n, i)
        for n in range(1, 50) for i in range(3)
    ]
    assert len(chemins) > 100
    largeurs = strict.series_widths(chemins)
    assert largeurs == {"Serie": strict.WIDTH_DEFAULT}, largeurs
    resume = strict.strict_summary(
        [{"path": c, "classification": "canonical"} for c in chemins])
    assert resume["by_gap"][strict.GAP_PADDING] == 0, resume["by_gap"]


def test_la_largeur_passe_a_trois_des_qu_un_numero_atteint_100():
    """#31810 -- le numero 100 exige trois chiffres, meme dans une petite serie.

    La largeur est celle de la serie : les autres carnets du meme prefixe
    doivent alors porter trois chiffres. Une serie voisine n'est pas touchee.
    """
    strict = _load_strict_module()
    chemins = [
        "MyIA.AI.Notebooks/S/Serie-99-Avant-Python.ipynb",
        "MyIA.AI.Notebooks/S/Serie-100-Seuil-Python.ipynb",
        "MyIA.AI.Notebooks/T/Autre-07-Voisine-Python.ipynb",
    ]
    largeurs = strict.series_widths(chemins)
    assert largeurs == {"Serie": strict.WIDTH_WIDE,
                        "Autre": strict.WIDTH_DEFAULT}, largeurs
    resume = strict.strict_summary(
        [{"path": c, "classification": "canonical"} for c in chemins])
    ecarts = {e["path"]: e["gaps"] for e in resume["off_canon_entries"]}
    assert ecarts == {chemins[0]: [strict.GAP_PADDING]}, ecarts


def _repo_strict(carnets, registre=None):
    """Depot jetable : carnets minimaux + registre d'exemptions optionnel."""
    repo = tempfile.mkdtemp(prefix="inv-strict-")
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    for rel, contenu in carnets.items():
        chemin = os.path.join(repo, *rel.split("/"))
        os.makedirs(os.path.dirname(chemin), exist_ok=True)
        with open(chemin, "w", encoding="utf-8") as f:
            f.write(contenu)
    if registre is not None:
        _ecrire_registre(repo, registre)
    _git(repo, "add", "-A")
    commit = _git(repo, "commit", "-qm", "corpus strict")
    assert commit.returncode == 0, "commit du corpus strict : %s" % commit.stderr
    return repo


def _ecrire_registre(repo, registre):
    """Ecrit le registre d'exemptions dans le depot jetable."""
    chemin = os.path.join(repo, "scripts", "notebook_tools",
                          "naming_canon_exceptions.json")
    os.makedirs(os.path.dirname(chemin), exist_ok=True)
    texte = registre if isinstance(registre, str) else json.dumps(
        registre, ensure_ascii=False, indent=2)
    with open(chemin, "w", encoding="utf-8") as f:
        f.write(texte)


def _strict_at(repo, ref="HEAD"):
    """Lance l'instrument en mode strict sur `ref` (cwd=repo)."""
    args = ["inventory_notebook_names.py", "--base", ref, "--strict", "--json"]
    sortie = io.StringIO()
    erreurs = io.StringIO()
    ancien_cwd = os.getcwd()
    ancien_argv = sys.argv
    try:
        os.chdir(repo)
        sys.argv = args
        with contextlib.redirect_stdout(sortie), \
                contextlib.redirect_stderr(erreurs):
            rc = _load_inventory_module().main()
    finally:
        sys.argv = ancien_argv
        os.chdir(ancien_cwd)
    return subprocess.CompletedProcess(
        args, rc, sortie.getvalue(), erreurs.getvalue())


_CARNETS_STRICT = {
    "MyIA.AI.Notebooks/GameTheory/GameTheory-04-Nash-Python.ipynb":
        _notebook_json("python3"),
    "MyIA.AI.Notebooks/GameTheory/GameTheory-5-Mixed-Python.ipynb":
        _notebook_json("python3"),
    # Depot jetable : le chemin du corpus FIGE ne doit pas etre un chemin reel
    # du depot. Renomme sur main (#27170), il devenait un consommateur orphelin
    # pour `check_extraction_orphans.py` ; seul le NOM est l'exemple de #31801.
    "MyIA.AI.Notebooks/Fixtures/Cours-ML/2.1-Workflow-ML.ipynb":
        _notebook_json("python3"),
    "MyIA.AI.Notebooks/Search/Part1-Foundations/Search-01-Foo-Csharp.ipynb":
        _notebook_json("python3"),
}


def test_le_mode_strict_compte_par_ecart_et_publie_par_serie():
    """Le mode strict COMPTE les ecarts et les PUBLIE par serie.

    Corpus fige de quatre carnets : un conforme, un sans padding, un sans
    prefixe ni suffixe, un a la mauvaise casse de suffixe.
    """
    repo = _repo_strict(_CARNETS_STRICT)
    try:
        r = _strict_at(repo, "HEAD")
        assert r.returncode == 0, "mode strict en echec : %s%s" % (r.stdout, r.stderr)
        strict = json.loads(r.stdout)["strict"]
        assert strict["total"] == 4, "denominateur : %r" % strict["total"]
        assert strict["off_canon"] == 3, "hors canon : %r" % strict["off_canon"]
        assert strict["conforme"] == 1, "conformes : %r" % strict["conforme"]
        assert strict["by_gap"] == {"padding": 1, "prefix": 1, "suffix": 1,
                                    "suffix_case": 1}, \
            "decompte par ecart : %r" % (strict["by_gap"],)
        # Publication par serie (le repertoire : l'unite de renommage).
        par_serie = strict["by_series"]
        assert par_serie["MyIA.AI.Notebooks/GameTheory"]["off_canon"] == 1, \
            "serie GameTheory : %r" % (par_serie,)
        assert par_serie["MyIA.AI.Notebooks/GameTheory"]["total"] == 2, \
            "serie GameTheory : %r" % (par_serie,)
        # Publication par prefixe de serie (la serie au sens du renommage).
        assert strict["by_prefix"]["GameTheory"]["off_canon"] == 1, \
            "prefixe GameTheory : %r" % (strict["by_prefix"],)
        assert strict["by_prefix"]["(sans prefixe)"]["off_canon"] == 1, \
            "les carnets sans prefixe sont COMPTES, pas absents : %r" % (
                strict["by_prefix"],)
        # Chaque non conforme nomme SES ecarts.
        ecarts = {e["path"]: e["gaps"]
                  for e in strict["off_canon_entries"]}
        assert ecarts["MyIA.AI.Notebooks/Fixtures/Cours-ML/2.1-Workflow-ML.ipynb"] \
            == ["prefix", "suffix"], "ecarts nommes : %r" % (ecarts,)
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_les_exemptions_declarees_sont_publiees_avec_leur_motif():
    """Une exemption est COMPTE et PUBLIEE (chemin + motif) : jamais muette."""
    carnets = dict(_CARNETS_STRICT)
    carnets["scripts/notebook_tools/probes/dotnet-restore-bug-17361.ipynb"] = \
        _notebook_json("python3")
    registre = {
        "exceptions": [
            {"path_glob": "scripts/notebook_tools/probes/*",
             "note": "sonde d'outillage, hors corpus pedagogique"},
        ],
    }
    repo = _repo_strict(carnets, registre)
    try:
        r = _strict_at(repo, "HEAD")
        assert r.returncode == 0, "mode strict en echec : %s%s" % (r.stdout, r.stderr)
        strict = json.loads(r.stdout)["strict"]
        exemptes = {e["path"]: e for e in strict["exempted"]}
        cible = "scripts/notebook_tools/probes/dotnet-restore-bug-17361.ipynb"
        assert cible in exemptes, "la sonde doit etre exemptee : %r" % (exemptes,)
        assert "hors corpus" in exemptes[cible]["note"], \
            "le motif de l'exemption doit etre publie : %r" % (exemptes[cible],)
        assert exemptes[cible]["source"] == "registre", \
            "la source de l'exemption doit etre publiee : %r" % (exemptes[cible],)
        # L'exemption n'est pas un skip silencieux : elle est COMPTEE, et le
        # carnet ne compte pas parmi les non conformes.
        assert strict["total"] == 5, "denominateur : %r" % strict["total"]
        assert strict["judged"] == 4, "juge : %r" % strict["judged"]
        assert strict["off_canon"] == 3, "hors canon : %r" % strict["off_canon"]
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_un_registre_non_motive_fait_echouer_l_organe():
    """Une exemption sans motif fait ECHOUER l'organe (jamais un skip)."""
    registre = {"exceptions": [{"path_glob": "scripts/notebook_tools/probes/*"}]}
    repo = _repo_strict(_CARNETS_STRICT, registre)
    try:
        r = _strict_at(repo, "HEAD")
        assert r.returncode == 2, \
            "un registre non motive doit faire echouer (rc=2), pas passer : rc=%s" % r.returncode
        assert "registre d'exemptions" in r.stderr, \
            "le motif de l'echec doit etre dit : %r" % r.stderr
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_le_registre_est_lu_dans_la_revision_mesuree():
    """La mesure est une fonction de la REVISION : le registre se lit au meme point.

    Revision 1 : les carnets, sans registre -> aucune exemption (fail-closed).
    Revision 2 : le registre arrive -> l'exemption devient visible.
    """
    carnets = dict(_CARNETS_STRICT)
    carnets["scripts/notebook_tools/probes/dotnet-restore-bug-17361.ipynb"] = \
        _notebook_json("python3")
    registre = {
        "exceptions": [
            {"path_glob": "scripts/notebook_tools/probes/*",
             "note": "sonde d'outillage, hors corpus pedagogique"},
        ],
    }
    repo = _repo_strict(carnets)
    try:
        r1 = _strict_at(repo, "HEAD")
        assert r1.returncode == 0, "rev1 en echec : %s%s" % (r1.stdout, r1.stderr)
        strict1 = json.loads(r1.stdout)["strict"]
        assert strict1["exempted"] == [], \
            "sans registre, AUCUNE exemption (fail-closed) : %r" % (strict1["exempted"],)
        assert strict1["off_canon"] == 4, \
            "sans registre, la sonde est comptee : %r" % strict1["off_canon"]
        # Revision 2 : le registre entre dans l'arbre.
        _ecrire_registre(repo, registre)
        _git(repo, "add", "-A")
        commit = _git(repo, "commit", "-qm", "registre")
        assert commit.returncode == 0, commit.stderr
        r2 = _strict_at(repo, "HEAD")
        assert r2.returncode == 0, "rev2 en echec : %s%s" % (r2.stdout, r2.stderr)
        strict2 = json.loads(r2.stdout)["strict"]
        assert len(strict2["exempted"]) == 1, \
            "le registre de la revision mesuree doit s'appliquer : %r" % (
                strict2["exempted"],)
        assert strict2["off_canon"] == 3, \
            "la sonde exemptee sort des non conformes : %r" % strict2["off_canon"]
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_le_mode_strict_est_reproductible():
    """Deux mesures du meme etat donnent le meme JSON (sortie STABLE)."""
    repo = _repo_strict(_CARNETS_STRICT)
    try:
        r1 = _strict_at(repo, "HEAD")
        r2 = _strict_at(repo, "HEAD")
        assert r1.returncode == 0 and r2.returncode == 0
        s1 = json.loads(r1.stdout)["strict"]
        s2 = json.loads(r2.stdout)["strict"]
        assert s1 == s2, "deux mesures doivent etre identiques"
        # Les listes sont triees (sortie stable, pas un ordre de filesystem).
        chemins = [e["path"] for e in s1["off_canon_entries"]]
        assert chemins == sorted(chemins), "les non conformes doivent etre triés : %r" % (
            chemins,)
    finally:
        shutil.rmtree(repo, ignore_errors=True)


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    ko = 0
    for t in tests:
        name = t.__name__
        try:
            t()
            print("  OK   %s" % name)
        except AssertionError as e:
            print("  FAIL %s: %s" % (name, e))
            ko += 1
        except Exception as e:
            print("  ERR  %s: %s" % (name, e))
            ko += 1
    print("")
    print("%s : %d tests, %d echec(s)" % ("ECHEC" if ko else "SUCCES", len(tests), ko))
    sys.exit(1 if ko else 0)
