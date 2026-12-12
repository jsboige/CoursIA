#!/usr/bin/env python3
"""Tests pour inventory_notebook_names.py (W0 #15488).

Couvre les 7 cas demandés par le body #15488 :
  00, base implicite `a`, `b/c`, sous-série, variants multi-kernel,
  exception plateforme, suffix ambigu.

Plus : tests de cohérence de dénombrement et de partage de grammaire.
"""
import functools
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


def test_self_test_returns_zero():
    """Le --self-test interne rend 0 + tous les cas OK."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--self-test"])
    assert r.returncode == 0, "self-test failed: %s" % r.stdout
    assert "SUCCES" in r.stdout, "expected SUCCES, got: %s" % r.stdout
    assert "ECHEC" not in r.stdout, "unexpected ECHEC: %s" % r.stdout


def test_self_test_covers_7_required_cases():
    """Le self-test couvre les 7 cas exigés par le body #15488."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--self-test"])
    required = [
        "00_Introduction",            # 00
        "Foo.ipynb",                  # base implicite `a` (pas d'index)
        "2.3b-Naive-Bayes",           # b/c (accretion lettre)
        "03_Structured_Outputs",      # sous-série (idx=3)
        "-Csharp",                    # variant multi-kernel
        "QuantConnect/projects",      # exception plateforme
        "-Rust",                      # suffix ambigu
    ]
    for needle in required:
        assert needle in r.stdout, "missing required case '%s' in self-test output" % needle


def test_inventory_human_output_origin_main():
    """L'inventaire sur origin/main imprime dénombrement réel + comptages."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--base", "origin/main"])
    assert r.returncode == 0
    assert "denominator=" in r.stdout, "missing denominator line: %s" % r.stdout[:500]
    assert "baseline=" in r.stdout
    assert "conforme" in r.stdout
    assert "rename_proposed" in r.stdout
    assert "exception" in r.stdout
    assert "ambigu" in r.stdout


def test_inventory_json_origin_main():
    """Sortie JSON parseable avec les 4 clés top-level attendues."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--base", "origin/main", "--json"])
    assert r.returncode == 0
    inv = json.loads(r.stdout)
    for key in ("ref", "denominator", "baseline", "by_classification", "entries",
                "instrument"):  # instrument : #29039, identite de la mesure
        assert key in inv, "missing key '%s' in inventory" % key
    assert isinstance(inv["entries"], list)
    for e in inv["entries"][:20]:  # spot-check 20
        for champ in ("reason", "kernel_family", "kernel_lu"):
            assert champ in e, "entry missing '%s': %s" % (champ, e["path"])
    assert inv["denominator"] == inv["baseline"], (
        "denominator %d != baseline %d (delta=%+d) — documenter l'écart"
        % (inv["denominator"], inv["baseline"],
           inv["denominator"] - inv["baseline"])
    )


def test_inventory_excludes_output_artifacts():
    """Les artefacts `_output/` sont exclus (jamais source canonique)."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--base", "origin/main", "--json"])
    inv = json.loads(r.stdout)
    for e in inv["entries"]:
        assert "/_output/" not in e["path"], \
            "_output artifact should be excluded: %s" % e["path"]


def test_inventory_no_silent_absorption():
    """Vérifie qu'aucune entrée n'est classée comme « non conforme » silencieux."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--base", "origin/main", "--json"])
    inv = json.loads(r.stdout)
    classes = {e["classification"] for e in inv["entries"]}
    # Les 4 classes canoniques doivent exister (au moins potentiellement).
    # Si une est vide sur origin/main, c'est un signal à documenter mais
    # pas un KO automatique — d'où le ≥0 ci-dessous.
    for cls in ("conforme", "rename_proposed", "exception", "ambigu"):
        assert cls in inv["by_classification"], "missing class '%s' in counts" % cls
    # Aucune absorption silencieuse : la somme des 4 classes == dénombrement.
    assert sum(inv["by_classification"].values()) == inv["denominator"], (
        "by_classification sum %d != denominator %d — silent absorption?"
        % (sum(inv["by_classification"].values()), inv["denominator"])
    )


def test_inventory_classifies_qc_platform_as_exception():
    """Un notebook sous QuantConnect/projects/ est classifié `exception`."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--base", "origin/main", "--json"])
    inv = json.loads(r.stdout)
    qc_entries = [e for e in inv["entries"]
                  if e["path"].startswith("MyIA.AI.Notebooks/QuantConnect/projects/")]
    if not qc_entries:
        return  # Si origin/main n'a plus de QC projects, on skip.
    for e in qc_entries[:3]:  # spot-check 3
        assert e["classification"] == "exception", \
            "QC platform notebook should be 'exception', got %s for %s" \
            % (e["classification"], e["path"])


def test_inventory_classifies_vendored_as_exception():
    """Les chemins vendored (foundry-lib / _peters / Z3.Linq) sont `exception`."""
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--base", "origin/main", "--json"])
    inv = json.loads(r.stdout)
    vendored = [e for e in inv["entries"]
                if any(h in e["path"] for h in ("foundry-lib", "_peters", "Z3.Linq"))]
    if not vendored:
        return
    for e in vendored[:3]:
        assert e["classification"] == "exception", \
            "vendored should be 'exception', got %s for %s" \
            % (e["classification"], e["path"])


def test_grammar_shared_with_check_duplicate():
    """L'inventaire partage sa grammaire avec check_duplicate_notebook_index.

    Vérifie que `_INDEX_RE` et `index_key` sont importés, pas dupliqués —
    c'est l'exigence explicite du body #15488.
    """
    inv_src = open(os.path.join(REPO_ROOT,
                                "scripts/notebook_tools/inventory_notebook_names.py"),
                   encoding="utf-8").read()
    # L'import doit provenir du voisin, pas redéclaré.
    assert "from scripts.notebook_tools.check_duplicate_notebook_index import" in inv_src, \
        "inventory_notebook_names.py must import grammar from check_duplicate_notebook_index"
    # Aucune redéclaration de _INDEX_RE ou LANG_SUFFIXES.
    assert "_INDEX_RE = re.compile" not in inv_src, \
        "_INDEX_RE must be imported, not redefined"
    assert "LANG_SUFFIXES = " not in inv_src, \
        "LANG_SUFFIXES must be imported, not redefined"


def test_kernelspec_distinct_from_lang_suffix():
    """`kernel inconnu` est distinct de `suffixe absent` — exigence #15488."""
    # Le cas `MGS-26-Equilibrium.ipynb` = nom non parsé (idx=None),
    # kernelspec python3 (connu). Il doit être `ambigu` pour cause d'index,
    # pas pour cause de kernel/suffixe.
    r = run([sys.executable,
             "scripts/notebook_tools/inventory_notebook_names.py",
             "--self-test"])
    # Le self-test doit explicitement montrer ce cas.
    assert "MGS-26-Equilibrium" in r.stdout, \
        "self-test missing MGS-26-Equilibrium case"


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


def _inventory_at(repo, ref):
    """Lance l'instrument sur `ref`, dans le depot `repo` (cwd=repo)."""
    r = subprocess.run(
        [sys.executable,
         os.path.join(REPO_ROOT, "scripts/notebook_tools/inventory_notebook_names.py"),
         "--base", ref, "--json"],
        cwd=repo, capture_output=True, text=True,
        encoding="utf-8", errors="replace")
    assert r.returncode == 0, "inventory failed on %s: %s%s" % (ref, r.stdout, r.stderr)
    return json.loads(r.stdout)


def _repo_two_revisions_with_a_renamed_notebook():
    """Depot jetable : rev1 = carnet `MGS-26-Equilibrium`, rev2 = renomme.

    Le nom est choisi sans index parsable (`MGS-26-...` -> idx=None, cf la
    nomenclature du depot) : c'est le cas ou un kernelspec NON LU fait basculer
    l'entree de `conforme` a `ambigu` (naming : base implicite non verifie).
    """
    repo = tempfile.mkdtemp(prefix="inv-revision-")
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    d = os.path.join(repo, "MyIA.AI.Notebooks", "GenAI", "Texte")
    os.makedirs(d)
    p1 = os.path.join(d, "MGS-26-Equilibrium.ipynb")
    with open(p1, "w", encoding="utf-8") as f:
        f.write(_notebook_json())
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "rev1")
    rev1 = _git(repo, "rev-parse", "HEAD").stdout.strip()
    # rev2 : le carnet est renome -> son chemin disparait de l'ARBRE LOCAL.
    os.replace(p1, os.path.join(d, "MGS-27-Equilibrium.ipynb"))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "rev2")
    rev2 = _git(repo, "rev-parse", "HEAD").stdout.strip()
    return repo, rev1, rev2


def test_inventory_reads_content_in_the_named_revision():
    """#23623 — la mesure est une fonction de la revision seule.

    Un carnet renomme entre deux revisions : l'inventaire de rev1 doit lire
    le kernelspec DANS rev1. Avant le correctif, le contenu etait lu dans
    l'arbre local -> le chemin de rev1 est absent du checkout -> kernel non
    lu -> l'entree tombait en `ambigu` au lieu de `conforme`.
    """
    repo, rev1, _rev2 = _repo_two_revisions_with_a_renamed_notebook()
    try:
        inv = _inventory_at(repo, rev1)
        rel = "MyIA.AI.Notebooks/GenAI/Texte/MGS-26-Equilibrium.ipynb"
        entries = {e["path"]: e for e in inv["entries"]}
        assert rel in entries, \
            "le carnet de rev1 doit figurer dans l'inventaire de rev1 : %s" % sorted(entries)
        e = entries[rel]
        assert e["kernelspec"] == "python3", \
            "kernelspec non lu dans la revision mesuree (lu : %r) — " \
            "le contenu est lu dans l'arbre local, pas dans la revision" % (e["kernelspec"],)
        assert e["classification"] == "conforme", \
            "classement attendu 'conforme', obtenu '%s' (kernel : %r)" \
            % (e["classification"], e["kernelspec"])
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_inventory_is_identical_across_revisions_of_the_same_notebook():
    """#23623 — renomme entre deux revisions : les deux revisions se classent
    de facon identique (le contenu de CHAQUE revision est lu dans SA revision)."""
    repo, rev1, rev2 = _repo_two_revisions_with_a_renamed_notebook()
    try:
        i1 = _inventory_at(repo, rev1)
        i2 = _inventory_at(repo, rev2)
        e1 = {e["path"]: e for e in i1["entries"]}
        e2 = {e["path"]: e for e in i2["entries"]}
        a = e1["MyIA.AI.Notebooks/GenAI/Texte/MGS-26-Equilibrium.ipynb"]
        b = e2["MyIA.AI.Notebooks/GenAI/Texte/MGS-27-Equilibrium.ipynb"]
        assert (a["kernelspec"], a["classification"]) == \
               (b["kernelspec"], b["classification"]) == ("python3", "conforme"), \
            "les deux revisions doivent classer le carnet identiquement : %r vs %r" \
            % (a, b)
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_json_output_is_utf8_even_when_pipe_is_cp1252():
    """#23175 -- `--json` pipe est de l'UTF-8, meme sous page cp1252.

    Le registre anti-entropie consomme cet instrument via subprocess
    (encoding="utf-8", strict). Sous Windows, un stdout pipe herite de la
    page de code locale (cp1252) : sans reconfigure, le premier accent
    d'un chemin casse le decodeur cote consommateur -> INSTRUMENT
    ILLEGIBLE (mesure 2026-11-02 : byte 0xe9 en position 192169).

    PYTHONIOENCODING=cp1252 force la page du pipe sur TOUTE plateforme :
    le temoin mord partout, pas seulement sur les sieges Windows.
    """
    repo = tempfile.mkdtemp(prefix="inv-utf8-")
    try:
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        d = os.path.join(repo, "MyIA.AI.Notebooks", "GameTheory")
        os.makedirs(d)
        # Nom avec accent : c'est lui qui produisait le byte cp1252 dans
        # le JSON emis.
        with open(os.path.join(d, "GT-01-Théorie-Python.ipynb"),
                  "w", encoding="utf-8") as f:
            f.write(_notebook_json())
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "accent")
        env = dict(os.environ, PYTHONIOENCODING="cp1252")
        # bytes bruts : on decode nous-memes, comme le consommateur strict.
        r = subprocess.run(
            [sys.executable,
             os.path.join(REPO_ROOT,
                          "scripts/notebook_tools/inventory_notebook_names.py"),
             "--base", "HEAD", "--json"],
            cwd=repo, capture_output=True, env=env)
        assert r.returncode == 0, r.stderr.decode("utf-8", "replace")
        brut = r.stdout.decode("utf-8")  # UnicodeDecodeError avant correctif
        inv = json.loads(brut)
        assert "é" in brut, "l'accent du chemin a disparu du JSON emis"
        assert inv["by_classification"], "JSON sans contenu"
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def _load_inventory_module():
    """Charge inventory_notebook_names.py comme module (test unitaire direct)."""
    import importlib.util
    script = os.path.join(REPO_ROOT,
                          "scripts/notebook_tools/inventory_notebook_names.py")
    spec = importlib.util.spec_from_file_location(
        "inventory_notebook_names_under_test", script)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_kernel_env_named_coursia_py313_is_known():
    """#5081 — `coursia-py313-argu` (et le prefixe `coursia-py313`) est un
    kernel d'env MESURE et publie du depot, pas un kernel inconnu.

    Mesure fondatrice : la table des kernels de `kernels-runtime.md` publie
    `coursia-py313-argu` (python 3.13.16 / numpy 2.5.2, executable
    `coursia-canonical`) et documente « po-2023 python3 ==
    coursia-py313-argu » — plusieurs noms, un seul environnement. Le carnet
    `Argumentation-08b-Executor-Python.ipynb` (nom canonique, suffixe
    `-python` reconnu, index absent = base implicite) etait classe `ambigu`
    uniquement parce que la liste des prefixes ignorait ce nom — meme classe
    d'artefact que le bloc #23193 (`.net-csharp`, `coursia-ml-training`,
    `pyphi`).

    Controle negatif : un kernel d'env HORS liste (nom reel mais non
    publie) reste `ambigu` — la liste ne s'elargit pas par sympathie,
    seulement par mesure publiee. Avant #29039 le contre-exemple etait
    `gametheory-wsl` ; son nom est depuis publie dans kernels-runtime.md.
    """
    mod = _load_inventory_module()
    #idx=None (base implicite), kernel d'env connu, suffixe reconnu -> conforme.
    assert mod._classify(
        "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/"
        "Argumentation-08b-Executor-Python.ipynb",
        "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/"
        "Argumentation-08b-Executor-Python",
        None, "coursia-py313-argu", "-python", None,
    ) == mod._CLASSIF_CONFORME
    #Prefixe nu, meme famille : connu lui aussi.
    assert mod._kernel_known("coursia-py313")
    #Controle negatif : kernel env-nomme hors liste reste inconnu.
    #29039 : `gametheory-wsl` n'est plus le contre-exemple — son nom est
    # PUBLIE dans `docs/reference/kernels-runtime.md` (mesure du 2026-11-28),
    # donc il est connu. Le contre-exemple devient un nom qui n'existe nulle
    # part dans le depot.
    assert not mod._kernel_known("noyau-fantome-xyz")
    #Et None reste inconnu (jamais enregistre).
    assert not mod._kernel_known(None)


def test_inventory_archive_revision_no_kernelspec_is_not_broken_protocol():
    """#23655 branche 1 : blobs lus, aucun kernelspec -> inventaire publie.

    Une revision d'archives (carnets JSON sans metadata.kernelspec) doit
    produire un inventaire avec kernel None partout et une note sur stderr —
    pas une exception « protocole rompu ». Avant le correctif, la garde
    comptait les kernelspec trouves au lieu des blobs lus : ce cas legitime
    levait a tort.
    """
    repo = tempfile.mkdtemp(prefix="inv-archives-")
    try:
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        d = os.path.join(repo, "MyIA.AI.Notebooks", "GenAI", "Texte")
        os.makedirs(d)
        # Archives : JSON de carnet VALIDE mais sans metadata.kernelspec.
        with open(os.path.join(d, "MGS-26-Equilibrium.ipynb"), "w",
                  encoding="utf-8") as f:
            f.write(json.dumps({"cells": [], "metadata": {}, "nbformat": 4,
                                "nbformat_minor": 5}))
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "archives")
        r = subprocess.run(
            [sys.executable,
             os.path.join(REPO_ROOT,
                          "scripts/notebook_tools/inventory_notebook_names.py"),
             "--base", "HEAD", "--json"],
            cwd=repo, capture_output=True, text=True,
            encoding="utf-8", errors="replace")
        assert r.returncode == 0, \
            "revision d'archives ne doit pas lever : %s%s" % (r.stdout, r.stderr)
        inv = json.loads(r.stdout)
        entries = {e["path"]: e for e in inv["entries"]}
        rel = "MyIA.AI.Notebooks/GenAI/Texte/MGS-26-Equilibrium.ipynb"
        assert rel in entries, \
            "entree absente de l'inventaire : %s" % sorted(entries)
        assert entries[rel]["kernelspec"] is None, \
            "kernel attendu None (archives), obtenu %r" % entries[rel]["kernelspec"]
        assert "revision d'archives" in r.stderr, \
            "note stderr attendue, obtenu : %r" % r.stderr
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_kernelspecs_at_zero_blob_read_still_raises():
    """#23655 branche 2 : zero blob lu -> RuntimeError, quel que soit le motif.

    Des chemins absents de la revision font repondre `<object> missing` a
    cat-file --batch : zero blob lu. C'est l'etat que la garde doit
    attraper (protocole rompu) — le correctif comptant les blobs lus ne
    l'a pas affaiblie.
    """
    mod = _load_inventory_module()
    repo = tempfile.mkdtemp(prefix="inv-zeroblob-")
    old = os.getcwd()
    try:
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        _git(repo, "commit", "-q", "--allow-empty", "-m", "vide")
        # _kernelspecs_at lance git SANS cwd : il herite du processus.
        os.chdir(repo)
        try:
            mod._kernelspecs_at("HEAD", ["inexistant.ipynb"])
        except RuntimeError as e:
            assert "protocole rompu" in str(e), \
                "message inattendu : %s" % e
        else:
            raise AssertionError(
                "zero blob lu doit lever RuntimeError (protocole rompu)")
        finally:
            os.chdir(old)
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_chaque_noyau_local_est_publie_dans_sa_source():
    """#29039 — la table des noyaux d'environnement cite une SOURCE PUBLIEE.

    La table ne s'elargit pas par sympathie : un nom n'y entre que si le
    document cite le publie. Ce test relit chaque source — une source
    renommee ou amputee fait rougir l'instrument au lieu de laisser une
    table fantome.
    """
    mod = _load_inventory_module()
    assert mod._KERNEL_LOCAL, "table des noyaux locaux vide"
    for nom, famille, source in mod._KERNEL_LOCAL:
        chemin = os.path.join(REPO_ROOT, source)
        assert os.path.exists(chemin), \
            "source citee absente du depot : %s (noyau %s)" % (source, nom)
        with open(chemin, encoding="utf-8", errors="replace") as f:
            txt = f.read()
        assert nom in txt, "noyau %s absent de sa source %s" % (nom, source)
        assert mod._kernel_family(nom) == famille, \
            "famille mesuree != famille declaree pour %s" % nom


def test_le_prefixe_le_plus_long_gagne():
    """#29039 — l'appariement se fait par prefixe le plus long.

    `leandojo-v2` est un noyau PYTHON (language_info lue dans son carnet
    porteur) malgre un nom qui commence par `lean` ; `javascript` l'emporte
    sur `java`.
    """
    mod = _load_inventory_module()
    assert mod._kernel_family("leandojo-v2") == "python"
    assert mod._kernel_family("lean4-wsl-conway") == "lean"
    assert mod._kernel_family("javascript") == "javascript"
    assert mod._kernel_family("java") == "java"
    assert mod._kernel_family("python3-lean") == "python"
    assert mod._kernel_family("dotnet-interactive") == "csharp"
    assert mod._kernel_family(".net-csharp") == "csharp"


def test_classify_ex_et_classify_rendent_la_meme_classe():
    """#29039 — la raison ne deraille pas la classe.

    `_classify` (6 arguments, lue par `scripts/ci/creation_budget.py`) rend
    la meme classe que `_classify_ex`, et la raison rendue nomme la cause
    de SA classe. La classe ne depend pas de `kernel_lu` : seul le code de
    la raison distingue « blob lu sans noyau » de « lecture inconnue ».
    """
    mod = _load_inventory_module()
    cas = [
        ("MyIA.AI.Notebooks/GameTheory/GameTheory-13-ImperfectInfo-CFR-Python.ipynb",
         "GameTheory-13-ImperfectInfo-CFR-Python", None, "gametheory-wsl",
         "-python", None),
        ("MyIA.AI.Notebooks/Search/Search-08-JumpPointSearch-Python.ipynb",
         "Search-08-JumpPointSearch-Python", None, "noyau-fantome-xyz",
         "-python", None),
        ("MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced/"
         "SC-7b-ERC20-Lean-Verification-Companion.ipynb",
         "SC-7b-ERC20-Lean-Verification-Companion", "7b", "python3", "", False),
        ("docker-configurations/notebook-runner/witness/witness-rust.ipynb",
         "witness-rust", None, "rust", "", None),
        ("MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-38-SLens-SelfLocation-Python.ipynb",
         "ICT-38-SLens-SelfLocation-Python", None, None, "-python", None),
    ]
    for path, stem, idx, kernel, suffix, zp in cas:
        cls = mod._classify(path, stem, idx, kernel, suffix, zp)
        cls_ex, raison = mod._classify_ex(path, stem, idx, kernel, suffix, zp, True)
        assert cls == cls_ex, \
            "classe divergente pour %s : %s vs %s" % (path, cls, cls_ex)
        code = raison.partition(":")[0]
        assert code in mod._REASON_CODES[cls], \
            "raison %r hors code admis pour la classe %s (%s)" % (raison, cls, path)
        assert raison.isascii(), "raison non ASCII : %r" % raison
        assert ": " in raison, "raison sans separateur : %r" % raison


def _carnet_sans_kernelspec():
    """Carnet sans `metadata.kernelspec` : le noyau est ABSENT, pas inconnu."""
    return json.dumps({
        "cells": [],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }, ensure_ascii=False, indent=1)


@functools.lru_cache(maxsize=1)
def _inventaire_du_corpus_fige():
    """Inventaire d'un corpus FIGÉ, construit une fois par processus.

    #29039 mesurait `origin/main` au moment du test : une PR sans rapport qui
    ajoutait un nom de noyau changeait le résultat et faisait rougir les PRs
    SUIVANTES, jamais celle qui avait introduit le noyau (revue de #29127).
    Le corpus ci-dessous fige les cas que les règles doivent tenir :

      * trois témoins du notebook-runner — noyaux `python3`, `rust`, et aucun
        (`metadata.kernelspec` absent du carnet) — `exception` par chemin ;
      * un noyau de la table (`pyphi`, famille python) — reconnu, `conforme` ;
      * un noyau HORS table, sur nom canonique et sur nom sans index —
        `noyau-inconnu`, le contrôle négatif conservé de #15488.

    Le dépôt jetable est retiré dès la mesure faite : l'inventaire est une
    fonction de la révision (`build_inventory`), rien n'a à le relire.
    """
    carnets = {
        "docker-configurations/notebook-runner/witness/00_Witness-Python.ipynb":
            _notebook_json("python3"),
        "docker-configurations/notebook-runner/witness/01_Witness-Rust.ipynb":
            _notebook_json("rust"),
        "docker-configurations/notebook-runner/witness/02_Witness-SansSpec.ipynb":
            _carnet_sans_kernelspec(),
        "MyIA.AI.Notebooks/GenAI/Texte/00_Noyau-De-La-Table.ipynb":
            _notebook_json("pyphi"),
        "MyIA.AI.Notebooks/GenAI/Texte/10_Noyau-Hors-Table.ipynb":
            _notebook_json("noyau-de-fixture"),
        "MyIA.AI.Notebooks/GenAI/Texte/Noyau-Hors-Table-SansIndex.ipynb":
            _notebook_json("noyau-de-fixture"),
    }
    repo = tempfile.mkdtemp(prefix="inv-corpus-")
    try:
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        for rel, contenu in carnets.items():
            chemin = os.path.join(repo, *rel.split("/"))
            os.makedirs(os.path.dirname(chemin), exist_ok=True)
            with open(chemin, "w", encoding="utf-8") as f:
                f.write(contenu)
        _git(repo, "add", "-A")
        commit = _git(repo, "commit", "-qm", "corpus fige")
        assert commit.returncode == 0, "commit du corpus fige : %s" % commit.stderr
        return _inventory_at(repo, "HEAD")
    finally:
        shutil.rmtree(repo, ignore_errors=True)


def test_les_temoins_du_notebook_runner_sortent_du_corpus():
    """#29039 — les temoins Docker sortent par une REGLE DE CHEMIN.

    Ils témoignent d'un noyau, ils ne sont pas des carnets de cours : le
    corpus pédagogique ne les compte pas, quel que soit leur noyau (connu,
    d'une autre famille, ou absent). Règle explicite, pas déduction.

    Corpus FIGÉ (revue de #29127) : la règle se vérifie sur ses trois cas,
    jamais sur l'état d'`origin/main` au moment du test.
    """
    inv = _inventaire_du_corpus_fige()
    temoins = [e for e in inv["entries"]
               if "docker-configurations/notebook-runner/witness/" in e["path"]]
    assert len(temoins) == 3, \
        "les trois témoins du corpus figé : %r" % [e["path"] for e in temoins]
    assert {e["kernelspec"] for e in temoins} == {"python3", "rust", None}, \
        "les témoins couvrent noyau connu, autre famille et noyau absent : %r" % [
            (e["path"], e["kernelspec"]) for e in temoins]
    for e in temoins:
        assert e["classification"] == "exception", \
            "temoin hors corpus attendu en exception : %s" % e["path"]
        assert e["reason"].partition(":")[0] == "temoin", \
            "raison attendue 'temoin', obtenu %r (%s)" % (e["reason"], e["path"])


def test_la_table_reconnait_ses_noyaux_et_rejette_les_autres():
    """#29039 — la table dit le noyau : connu, ou nommément inconnu.

    Un carnet dont le noyau est LU mais absent de la table reste `ambigu`
    (contrôle négatif conservé de #15488) : l'état est légitime, c'est la
    TABLE qui serait alors en dette. Le corpus figé porte les deux côtés —
    un noyau de la table reconnu avec sa famille, un noyau hors table laissé
    `noyau-inconnu` sur nom canonique ET sur nom sans index.

    La dette de la table sur l'arbre vivant ne se lit plus ici (revue de
    #29127 : mesurer `origin/main` au moment du test faisait tomber le rouge
    sur des PRs sans rapport) mais au registre anti-entropie, entrée
    `padding-nommage`, dont la référence compte les `ambigu` en sens
    descendant.
    """
    inv = _inventaire_du_corpus_fige()
    par_chemin = {e["path"]: e for e in inv["entries"]}
    connu = par_chemin["MyIA.AI.Notebooks/GenAI/Texte/00_Noyau-De-La-Table.ipynb"]
    assert connu["classification"] == "conforme", connu
    assert connu["kernel_family"] == "python", connu
    assert connu["reason"].partition(":")[0] == "nom-canonique", connu
    inconnus = sorted(e["path"] for e in inv["entries"]
                      if e["reason"].partition(":")[0] == "noyau-inconnu")
    assert inconnus == [
        "MyIA.AI.Notebooks/GenAI/Texte/10_Noyau-Hors-Table.ipynb",
        "MyIA.AI.Notebooks/GenAI/Texte/Noyau-Hors-Table-SansIndex.ipynb",
    ], "seuls les noyaux hors table restent inconnus : %r" % inconnus
    for e in inv["entries"]:
        if e["path"] in inconnus:
            assert e["classification"] == "ambigu", e
            assert e["kernel_lu"] is True, \
                "le contrôle négatif suppose le blob LU : %s" % e["path"]


def test_chaque_entree_nomme_sa_raison():
    """#29039 — toute entrée porte une raison lisible de sa classe.

    L'acceptation du grain demande que chaque `ambigu` restant soit NOMMÉ
    avec sa raison ; la règle tenue ici est plus large : toute entrée. Le
    corpus figé en porte dans trois classes (`conforme`, `exception`,
    `ambigu`), chacune avec son code de raison.
    """
    inv = _inventaire_du_corpus_fige()
    mod = _load_inventory_module()
    assert inv["entries"], "inventaire vide"
    classes = {e["classification"] for e in inv["entries"]}
    assert classes == {"conforme", "exception", "ambigu"}, classes
    for e in inv["entries"]:
        raison = e.get("reason") or ""
        assert raison, "entree sans raison : %s" % e["path"]
        assert raison.isascii(), "raison non ASCII : %r (%s)" % (raison, e["path"])
        assert ": " in raison, "raison sans separateur : %r" % raison
        code = raison.partition(":")[0]
        assert code in mod._REASON_CODES[e["classification"]], \
            "raison %r hors code admis pour %s (%s)" \
            % (raison, e["classification"], e["path"])
        assert e["kernel_lu"] is True, \
            "blob non lu dans la revision mesuree : %s" % e["path"]


def test_l_instrument_publie_son_identite():
    """#29039 — la mesure porte l'identite de l'instrument qui l'a produite.

    Une mesure ne se compare a une autre qu'a instrument identique. Un
    script MODIFIE non commite n'est pas le script de son commit :
    l'identite est alors inconnue (`None`), jamais celle d'un commit dont
    le code n'est pas celui qui tourne.

    L'identite est celle du checkout qui EXECUTE l'instrument (resolue par
    `git -C <racine du depot>`), pas de la revision mesurée : la mesure
    porte donc sur le corpus figé (six carnets). Même identité publiée, sans
    lire mille carnets ni dépendre d'une reference absente de certains
    clones (revue de #29127).
    """
    inst = _inventaire_du_corpus_fige()["instrument"]
    assert inst["path"] == "scripts/notebook_tools/inventory_notebook_names.py"
    assert inst["commit"], "aucun commit d'identite porte"
    assert inst["blob"], "aucune empreinte de contenu portee"
    assert inst["grammar"]["path"] == "scripts/notebook_tools/naming_canon.py"
    if inst["dirty"]:
        assert inst["identity"] is None, \
            "un instrument modifie non commite ne peut pas porter d'identite"
    else:
        assert inst["identity"] == "%s@%s" % (inst["path"], inst["commit"])
        blob_commite = _git(REPO_ROOT, "rev-parse",
                            "%s:%s" % (inst["commit"], inst["path"])).stdout.strip()
        assert inst["blob"] == blob_commite, \
            "l'empreinte du contenu ne correspond pas au blob committe"


# --------------------------------------------------------------- mode strict (#31801)
#
# Le mode strict exige prefixe de serie + padding >= 2 chiffres + suffixe de
# noyau a la casse canonique. Il REUSAGE les organes natifs : c'est ce que
# ces tests verifient (par prefixed), pas une grammaire reecrite.
#
# Corpus FIGE (revue de #29127) : les tests ne mesurent JAMAIS `origin/main`
# au moment de l'execution -- une PR sans rapport qui ajoute un nom de carnet
# ferait rougir les PRs SUIVANTES, jamais celle qui l'a introduit.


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
    return subprocess.run(
        [sys.executable,
         os.path.join(REPO_ROOT, "scripts/notebook_tools/inventory_notebook_names.py"),
         "--base", ref, "--strict", "--json"],
        cwd=repo, capture_output=True, text=True,
        encoding="utf-8", errors="replace")


_CARNETS_STRICT = {
    "MyIA.AI.Notebooks/GameTheory/GameTheory-04-Nash-Python.ipynb":
        _notebook_json("python3"),
    "MyIA.AI.Notebooks/GameTheory/GameTheory-5-Mixed-Python.ipynb":
        _notebook_json("python3"),
    "MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.1-Workflow-ML.ipynb":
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
        assert ecarts["MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/2.1-Workflow-ML.ipynb"] \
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
