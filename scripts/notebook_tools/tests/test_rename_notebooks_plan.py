#!/usr/bin/env python3
"""Tests de la couche de PLAN du renommage (#26364, tranche T7).

Le module `scripts/notebook_tools/nommage/rename_notebooks_plan.py` est PUR : il ne
lit aucun fichier, n'ecrit rien, ne rend aucun code de sortie et ne lit pas
l'horloge. Ces tests couvrent :

  - le NOYAU DU NOM : la cible canonique et sa conformite ;
  - la LECTURE DU NOYAU d'un carnet deja charge ;
  - les FORMES DE REFERENCE et les MOTIFS de relecture ;
  - la TABLE DE PROPOSITION ;
  - le VERDICT DE RELECTURE d'un fichier dont le texte a ete relu ;
  - la PURETE du module, verifiee sur son ARBRE SYNTAXTIQUE, avec son temoin
    NEGATIF : sans lui, le test de purete ne distinguerait pas « une seule
    occurrence » d'un « detecteur aveugle ».
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

_OUTILS = Path(__file__).resolve().parent.parent
if str(_OUTILS) not in sys.path:
    sys.path.insert(0, str(_OUTILS))

import rename_notebooks as rn  # noqa: E402
from nommage import rename_notebooks_plan as plan  # noqa: E402
from nommage import naming_canon as nc  # noqa: E402

MODULE_PATH = _OUTILS / "nommage" / "rename_notebooks_plan.py"


def _nb(kernelspec: str = "python3", cells: list | None = None) -> dict:
    """Un carnet minimal, deja charge."""
    return {
        "cells": cells or [],
        "nbformat": 4,
        "nbformat_minor": 5,
        "metadata": {"kernelspec": {"name": kernelspec,
                                    "display_name": kernelspec}},
    }


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "metadata": {},
            "source": source.splitlines(keepends=True)}


def _code(source: str, outputs: list | None = None) -> dict:
    return {"cell_type": "code", "execution_count": 1, "metadata": {},
            "outputs": outputs or [], "source": source.splitlines(keepends=True)}


# ---------------------------------------------------------------------------
# Le noyau du nom
# ---------------------------------------------------------------------------

def test_canonical_target_zero_pad_du_numero():
    assert plan.canonical_target("ML-7-Recommendation", "python") == \
        "ML-07-Recommendation-Python.ipynb"


def test_canonical_target_accepte_l_extension():
    assert plan.canonical_target("ML-7-Recommendation.ipynb", "python") == \
        plan.canonical_target("ML-7-Recommendation", "python")


def test_canonical_target_passe_la_lettre():
    assert plan.canonical_target("ML-7b-Recommendation", "python") == \
        "ML-07b-Recommendation-Python.ipynb"


def test_canonical_target_hors_grammaire_ajoute_le_suffixe():
    assert plan.canonical_target("Diagnostic-Medical", "python") == \
        "Diagnostic-Medical-Python.ipynb"


def test_canonical_target_est_idempotent():
    """Passer deux fois ne rajoute pas un second suffixe (#19157)."""
    once = plan.canonical_target("Diagnostic-Medical", "python")
    assert plan.canonical_target(once, "python") == once


def test_canonical_target_retire_le_suffixe_final():
    assert plan.canonical_target("Diagnostic-Medical-Python", "python") == \
        "Diagnostic-Medical-Python.ipynb"


def test_canonical_target_resorbe_la_queue_legacy_lean():
    assert plan.canonical_target("Lean-01-Intro-Native", "lean") == \
        "Lean-01-Intro-Lean.ipynb"


def test_canonical_target_retire_l_infixe_lean_redondant():
    assert plan.canonical_target("Lean-01-Lean-Intro", "lean") == \
        "Lean-01-Intro-Lean.ipynb"


def test_canonical_target_garde_la_part():
    assert plan.canonical_target("S-01-Intro-Part2", "python") == \
        "S-01-Intro-Part2-Python.ipynb"


def test_canonical_target_accretion_garde_le_zero_pad_du_dossier():
    assert plan.canonical_target("Audio-02-8-Expressive-TTS", "python") == \
        "Audio-02-8-Expressive-TTS-Python.ipynb"


def test_canonical_target_accretion_pad_ordinal():
    assert plan.canonical_target("Audio-02-8-Expressive-TTS", "python",
                                 pad_ordinal=True) == \
        "Audio-02-08-Expressive-TTS-Python.ipynb"


def test_canonical_target_accretion_sans_pad_ordinal_ne_change_rien():
    assert plan.canonical_target("Audio-02-8-Expressive-TTS", "python") == \
        plan.canonical_target("Audio-02-8-Expressive-TTS", "python",
                              pad_ordinal=False)


def test_canonical_target_garde_les_espaces_du_titre():
    assert plan.canonical_target("ML-7-Foo Bar", "python") == \
        "ML-07-Foo Bar-Python.ipynb"


def test_canonical_target_ignore_la_casse_de_l_extension():
    assert plan.canonical_target("ML-7-X.IPYNB", "python") == \
        "ML-07-X-Python.ipynb"


def test_canonical_target_suffixe_lean_python():
    assert plan.canonical_target("ML-7-X", "lean-python") == \
        "ML-07-X-Lean-Python.ipynb"


def test_target_violation_accepte_une_cible_canonique():
    assert plan.target_violation("ML-07-Recommendation-Python.ipynb") is None


def test_target_violation_refuse_une_cible_hors_grammaire():
    assert plan.target_violation("Recommendation-Python.ipynb") is not None


def test_target_violation_signale_le_noyau_en_infixe():
    assert plan.target_violation("ML-07-Lean-Intro-Python.ipynb") == \
        "mot de noyau en infixe du titre"


def test_target_violation_accepte_un_chemin_complet():
    """Un chemin complet ne doit pas etre lu comme un nom hors grammaire."""
    assert plan.target_violation("A/B/ML-07-Intro-Python.ipynb") is None


def test_target_violation_accepte_un_chemin_windows():
    assert plan.target_violation("A\\B\\ML-07-Intro-Python.ipynb") is None


# ---------------------------------------------------------------------------
# La lecture du noyau d'un carnet deja charge
# ---------------------------------------------------------------------------

def test_kernel_of_lit_le_kernelspec():
    assert plan.kernel_of(_nb("python3")) == "python3"


def test_kernel_of_sans_metadata():
    assert plan.kernel_of({}) is None


def test_kernel_of_nom_non_textuel():
    assert plan.kernel_of({"metadata": {"kernelspec": {"name": 42}}}) is None


def test_kernel_to_suffix_table_des_noyaux():
    assert plan.kernel_to_suffix("python3") == "python"
    assert plan.kernel_to_suffix("lean4-wsl") == "lean"
    assert plan.kernel_to_suffix(".net-csharp") == "csharp"
    assert plan.kernel_to_suffix("rust") == "rust"


def test_kernel_to_suffix_noyau_hors_table():
    assert plan.kernel_to_suffix("julia") is None


def test_kernel_to_suffix_entree_vide():
    assert plan.kernel_to_suffix("") is None
    assert plan.kernel_to_suffix(None) is None


def test_lean_drive_proof_trouve_le_temoin():
    nb = _nb("python3", [_code("run_lake(build)")])
    assert plan.lean_drive_proof(nb) is not None
    assert plan.lean_drive_proof(nb)[0] == 0


def test_lean_drive_proof_absent():
    assert plan.lean_drive_proof(_nb("python3", [_code("print(1)")])) is None


def test_lean_drive_proof_ignore_les_cellules_markdown():
    nb = _nb("python3", [_md("run_lake(build) ci")])
    assert plan.lean_drive_proof(nb) is None


def test_is_excluded_nom_exclu():
    assert plan.is_excluded("research.ipynb") is True


def test_is_excluded_dossier_exclu():
    assert plan.is_excluded("A/_archive/B.ipynb") is True


def test_is_excluded_suffixe_de_sortie():
    assert plan.is_excluded("A/B_output.ipynb") is True


def test_is_excluded_catalogue_generere():
    assert plan.is_excluded("A/COURSE_CATALOG.generated.md") is True


def test_is_excluded_nom_ordinaire():
    assert plan.is_excluded("A/B.ipynb") is False


# ---------------------------------------------------------------------------
# Les formes de reference et les motifs
# ---------------------------------------------------------------------------

def test_ref_forms_construit_les_formes():
    formes = plan.ref_forms("A/ML-7-X.ipynb", "A/ML-07-X-Python.ipynb")
    assert formes.full == "A/ML-7-X.ipynb"
    assert formes.filename == "ML-7-X.ipynb"
    assert formes.stem == "ML-7-X"
    assert formes.abbrev == "ML-7"


def test_ref_forms_abrege_sans_prefixe():
    """Sans identifiant de serie, l'abregee EST le stem."""
    formes = plan.ref_forms("README.md", "README.md")
    assert formes.abbrev == "README.md"


def test_build_patterns_ordonne_par_longueur_decroissante():
    formes = [plan.ref_forms("A/ML-7-X.ipynb", "A/ML-07-X-Python.ipynb")]
    motifs = plan.build_patterns(formes)
    assert [m[2] for m in motifs] == ["A/ML-7-X.ipynb", "ML-7-X.ipynb", "ML-7-X"]


def test_build_patterns_ne_forme_pas_le_mot_nu():
    """L'abregee nue `Prefixe-NN` est un identifiant de serie : la reecrire
    fabriquerait « S-01-Python » dans chaque mention de serie."""
    formes = [plan.ref_forms("A/ML-7-X.ipynb", "A/ML-07-X-Python.ipynb")]
    anciens = [m[2] for m in plan.build_patterns(formes)]
    assert "ML-7" not in anciens


def test_build_patterns_porte_le_suffixe_de_l_abregee():
    formes = [plan.ref_forms("A/ML-7-X-Python.ipynb", "A/ML-07-X-Python.ipynb")]
    anciens = [m[2] for m in plan.build_patterns(formes)]
    assert "ML-7-Python" in anciens


def test_build_patterns_ne_touche_pas_un_dossier():
    """La forme NUE ne doit pas reconnaitre un composant de dossier (D1)."""
    formes = [plan.ref_forms("A/ML-7-X.ipynb", "A/ML-07-X-Python.ipynb")]
    brut = "Dossier/ML-7-X/"
    for _f, motif, _ancien, _nouveau in plan.build_patterns(formes):
        assert motif.search(brut) is None


def test_build_patterns_liste_vide():
    assert plan.build_patterns([]) == []


def test_scan_context_prefiltre_sur_les_litteraux():
    formes = [plan.ref_forms("A/ML-7-X.ipynb", "A/ML-07-X-Python.ipynb")]
    ctx = plan.build_scan_context(formes)
    assert ctx.pre.search("ML-7-X.ipynb") is not None
    assert ctx.pre.search("rien du tout") is None


def test_scan_context_sans_forme():
    ctx = plan.build_scan_context([])
    assert ctx.pats == []
    assert ctx.det_pats == []
    assert ctx.dir_change == []


# ---------------------------------------------------------------------------
# La table de proposition
# ---------------------------------------------------------------------------

def _table(entries: list) -> str:
    return plan.propose_table(entries)


def test_propose_table_renommage():
    table = _table([plan.NotebookEntry("A/ML-7-X.ipynb", _nb())])
    assert "RENOMMAGE" in table
    assert "ML-07-X-Python.ipynb" in table


def test_propose_table_conforme():
    table = _table([plan.NotebookEntry("A/ML-07-X-Python.ipynb", _nb())])
    assert "CONFORME" in table
    assert "RENOMMAGE" not in table


def test_propose_table_noyau_hors_table():
    table = _table([plan.NotebookEntry("A/ML-7-X.ipynb", _nb("julia"))])
    assert "A TRANCHER" in table
    assert "noyau hors table" in table


def test_propose_table_notebook_illisible():
    table = _table([plan.NotebookEntry("A/ML-7-X.ipynb", illisible=True)])
    assert "A TRANCHER" in table
    assert "notebook illisible" in table


def test_propose_table_exclu():
    table = _table([plan.NotebookEntry("A/research.ipynb", exclu=True)])
    assert "EXCLU" in table


def test_propose_table_cible_non_canonique():
    """Un titre qui porte un noyau en infixe donne une cible non canonique."""
    table = _table([plan.NotebookEntry("A/ML-7-Lean-X.ipynb", _nb())])
    assert "A TRANCHER" in table
    assert "cible non canonique" in table


def test_propose_table_preuve_de_pilotage_lean():
    nb = _nb("python3", [_code("run_lake(build)")])
    table = _table([plan.NotebookEntry("A/ML-7-X.ipynb", nb)])
    assert "Lean-Python" in table
    assert "cell 0" in table


def test_propose_table_collision():
    """Deux carnets dont la cible est la MEME : le second est a trancher."""
    table = _table([
        plan.NotebookEntry("A/ML-7-X.ipynb", _nb()),
        plan.NotebookEntry("A/ML-07-X.ipynb", _nb()),
    ])
    assert "collision avec" in table


def test_propose_table_padding_d_ordinal():
    """Au-dela de 9 dans la meme serie, l'ordinal est padde."""
    entries = [
        plan.NotebookEntry("A/Aud-02-1-X.ipynb", _nb()),
        plan.NotebookEntry("A/Aud-02-10-Y.ipynb", _nb()),
    ]
    table = _table(entries)
    assert "padding d'ordinal" in table


def test_propose_table_sans_entree():
    assert _table([]).startswith("| Actuel |")


def test_propose_table_entree_sans_noyau():
    """Une entree sans carnet et sans marque d'etat est un carnet illisible."""
    table = _table([plan.NotebookEntry("A/ML-7-X.ipynb")])
    assert "notebook illisible" in table


# ---------------------------------------------------------------------------
# Le verdict de relecture d'un fichier
# ---------------------------------------------------------------------------

def _ctx(old: str = "A/ML-7-X.ipynb", new: str = "A/ML-07-X-Python.ipynb"):
    return plan.build_scan_context([plan.ref_forms(old, new)])


def test_scan_text_reecriture_dans_un_porteur_markdown():
    """Les formes @@filename@@ ET @@stem@@ reconnaissent la meme occurrence :
    le compteur de relectures en compte deux."""
    verdict = plan.scan_text(_ctx(), "C/page.md", "Voir ML-7-X.ipynb ici.")
    assert verdict.rewrites == 2
    assert verdict.path_refused is None
    assert verdict.mixed_refused is False


def test_scan_text_ignore_un_fichier_sans_referent():
    verdict = plan.scan_text(_ctx(), "C/page.md", "rien a voir ici.")
    assert verdict.rewrites == 0
    assert verdict.path_refused is None
    assert verdict.mixed_refused is False


def test_scan_text_refuse_un_melange_de_surfaces():
    """I2 : une cellule de code citee fait refuser le fichier entier."""
    nb = _nb("python3", [_code("x = 'ML-7-X.ipynb'")])
    verdict = plan.scan_text(_ctx(), "A/ML-7-X.ipynb", json.dumps(nb))
    assert verdict.mixed_refused is True
    assert verdict.code_cells


def test_scan_text_signale_les_sorties():
    """I3 : une sortie commitee citee est signalee."""
    nb = _nb("python3", [_md("texte"),
                         _code("x", outputs=[{"output_type": "stream",
                                              "text": "ML-7-X.ipynb"}])])
    verdict = plan.scan_text(_ctx(), "A/ML-7-X.ipynb", json.dumps(nb))
    assert verdict.outputs
    assert verdict.mixed_refused is True


def test_scan_text_signale_une_reference_fragmentee():
    """La source JSON scindee en elements : le nom traverse deux elements."""
    nb = _nb("python3", [{"cell_type": "markdown", "metadata": {},
                          "source": ["ML-7", "-X.ipynb"]}])
    verdict = plan.scan_text(_ctx(), "A/ML-7-X.ipynb", json.dumps(nb))
    assert verdict.fragmented


def test_scan_text_refuse_un_lien_en_contexte_de_chemin():
    """#19154 : un nom employe comme segment de chemin n'est pas reecrivable."""
    ctx = _ctx("A/ML-7-X.ipynb", "B/ML-07-X-Python.ipynb")
    verdict = plan.scan_text(ctx, "C/page.md", "Lien vers /ML-7-X.ipynb")
    assert verdict.path_refused == "ML-7-X.ipynb"
    assert verdict.rewrites == 0


def test_scan_text_refuse_un_lien_resolu():
    """#28490 : un lien relatif qui resout vers l'ancien emplacement."""
    ctx = _ctx("A/README.md", "B/README.md")
    verdict = plan.scan_text(ctx, "C/page.md", "voir ../A/README.md")
    assert verdict.path_refused is not None


def test_scan_text_nom_json_invalide_refuse():
    """Un carnet illisible ET portant un referent est refuse (fail-closed)."""
    verdict = plan.scan_text(_ctx(), "A/ML-7-X.ipynb", "{pas du json ML-7-X")
    assert verdict.mixed_refused is True


def test_scan_text_porteur_vide():
    verdict = plan.scan_text(_ctx(), "C/page.md", "")
    assert verdict.rewrites == 0


# ---------------------------------------------------------------------------
# La PURETE du module (verifiee sur son ARBRE SYNTAXTIQUE)
# ---------------------------------------------------------------------------

MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "replace", "iterdir", "rglob", "glob", "stat",
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "getLogger", "urlopen", "request",
}


def _violations(source: str) -> list[str]:
    """Les fautes de purete d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    fautes.append("import %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append("import %s" % noeud.module)
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append("appel %s()" % nom)
        elif isinstance(noeud, ast.Attribute):
            # un acces porte par un module interdit est un acces interdit :
            # subprocess.run([]) parle a git, open(...) parle au disque
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces %s.%s" % (noeud.value.id, noeud.attr))
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des definitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (
                isinstance(noeud.value, ast.Constant)
                and isinstance(noeud.value.value, str)
            ):
                fautes.append("effet au niveau module (ligne %d)" % noeud.lineno)
        elif not isinstance(
            noeud,
            (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
             ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            fautes.append("noeud inattendu au niveau module (ligne %d)"
                          % noeud.lineno)
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal -- sur l'ARBRE
    SYNTAXTIQUE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """L'organe ne peut pas etre une dependance du module : ce serait une
    boucle (l'organe importe le module, le module importe l'organe)."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name != "rename_notebooks", (
                    "le module importe %s" % alias.name)
                assert not alias.name.startswith("rename_notebooks."), (
                    "le module importe %s" % alias.name)
        if isinstance(noeud, ast.ImportFrom):
            module = noeud.module or ""
            assert module != "rename_notebooks", (
                "le module importe %s" % module)
            assert not module.startswith("rename_notebooks."), (
                "le module importe %s" % module)


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorite : il rend des decisions,
    l'organe rend les codes de sortie."""
    for nom in dir(plan):
        if nom.startswith("_"):
            continue
        objet = getattr(plan, nom)
        if callable(objet) and not isinstance(objet, type):
            assert getattr(objet, "__module__", "") != "sys", nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NEGATIF : le detecteur doit voir une faute quand il y en a une.

    Sans ce temoin, le test de purete ne distingue pas « une seule
    occurrence » d'un « detecteur aveugle ».
    """
    source = (
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert len(fautes) == 5, fautes
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


def test_le_module_est_deterministe():
    """Memes entrees, memes sorties : le module ne tire rien de son
    environnement."""
    assert plan.canonical_target("ML-7-X", "python") == \
        plan.canonical_target("ML-7-X", "python")
    table = plan.propose_table([plan.NotebookEntry("A/ML-7-X.ipynb", _nb())])
    assert table == plan.propose_table([plan.NotebookEntry("A/ML-7-X.ipynb",
                                                           _nb())])


# ---------------------------------------------------------------------------
# L'organe expose les noms extraits
# ---------------------------------------------------------------------------

def test_l_organe_expose_les_noms_extraits():
    """Le comportement observable ne doit changer en rien : l'organe expose
    les noms extraits dans son espace de noms."""
    for nom in ("canonical_target", "build_patterns", "target_violation",
                "ref_forms", "kernel_of", "kernel_to_suffix",
                "lean_drive_proof", "is_excluded"):
        assert getattr(rn, nom) is getattr(plan, nom), nom


def test_l_organe_expose_les_structures():
    for nom in ("Plan", "Row", "RefForms"):
        assert getattr(rn, nom) is getattr(plan, nom), nom


def test_l_organe_expose_les_constantes():
    for nom in ("STEM_RE", "ACCR_RE", "PART_RE", "PYTHON_KERNELS",
                "CSHARP_KERNELS", "LEAN_KERNELS", "RUST_KERNELS",
                "LEAN_LEGACY_TAILS", "LEAN_CLAIM_TAILS",
                "EXCLUDED_BASENAMES", "EXCLUDED_DIR_PARTS",
                "EXCLUDED_NAME_SUFFIXES", "CATALOG_BASENAME_PREFIX",
                "INDEXED_RE", "LEGACY_PREFIX_RE"):
        assert getattr(rn, nom) == getattr(plan, nom), nom


def test_l_organe_ne_grossit_pas():
    """Le module existe pour que l'organe baisse, pas pour le deporter.

    Plafond 1300 -> 1310 pour #32047 point 6 (decision ai-01 01/01) : +5
    lignes nettes dans l'organe (note, rapport, gate), le reste vit dans
    `nommage/rename_notebooks_plan.py`."""
    lignes = len((_OUTILS / "rename_notebooks.py")
                 .read_text(encoding="utf-8").splitlines())
    assert lignes < 1310, "l'organe fait %d lignes" % lignes


# ---------------------------------------------------------------------------
# Les hunks portes par le rebase (#31973, #27170, #31805, #31873)
# ---------------------------------------------------------------------------

def test_stem_re_lit_le_fragment_partage_du_canon():
    """#31973 : `STEM_RE` lit `naming_canon.SERIES_PREFIX_PATTERN`, jamais
    une copie (la copie etait restee au token unique : `QC-Py` refuse)."""
    assert nc.SERIES_PREFIX_PATTERN in plan.STEM_RE.pattern
    m = plan.STEM_RE.match("QC-Py-Cloud-05-X-Python")
    assert m is not None and m.group("prefix") == "QC-Py-Cloud"
    # Un token qui ouvre par un chiffre reste hors du prefixe (#31801).
    m = plan.STEM_RE.match("Audio-04-01-Titre-Python")
    assert m is not None and (m.group("prefix"), m.group("num")) == ("Audio", "04")


def test_prefixe_multi_token_avec_mot_de_noyau_reste_a_trancher():
    """#31973 : la garde de `target_violation` survit au portage -- un mot de
    noyau en infixe d'un prefixe multi-token reste A TRANCHER (review #17801)."""
    assert plan.target_violation("Z3-Python-13-Titre.ipynb") == \
        "mot de noyau en infixe du titre"
    # Un prefixe a tiret SANS mot de noyau reste canonique.
    assert plan.target_violation("QC-Py-05-Foo-Python.ipynb") is None


def test_formes_courtes_des_stems_hors_grammaire_sous_unique_name():
    """#27170 / #31805 : `build_patterns` ouvre les formes courtes des stems
    indexes et a prefixe legacy seulement sous `unique_name`."""
    indexed = plan.ref_forms("S/3.5-Phenomenes.ipynb", "S/3.5-Phenomenes-X.ipynb")
    indexed.unique_name = True
    legacy = plan.ref_forms("S/3D-01-NeRF.ipynb", "S/3D-01-NeRF-X.ipynb")
    legacy.unique_name = True
    generique = plan.ref_forms("S/Introduction.ipynb", "S/Introduction-X.ipynb")
    generique.unique_name = True
    for f in (indexed, legacy):
        anciens = {old for _, _, old, _ in plan.build_patterns([f])}
        assert f.stem in anciens, f.stem
    # #32047 point 6 (decision ai-01 01/01) : un stem hors grammaire
    # MULTI-JETONS a basename unique ouvre nom de fichier ET nom nu ; un
    # stem monojeton (`Introduction`) reste a la forme complete seule.
    anciens = {old for _, _, old, _ in plan.build_patterns([generique])}
    assert generique.stem not in anciens
    assert generique.filename not in anciens
    multi = plan.ref_forms("S/ICT-Life-SubstratCertifie-Python.ipynb",
                           "S/ICT-01b-Life-SubstratCertifie-Python.ipynb")
    multi.unique_name = True
    anciens = {old for _, _, old, _ in plan.build_patterns([multi])}
    assert multi.stem in anciens and multi.filename in anciens
    # Fail-closed : sans la mesure, la forme complete seule.
    indexed.unique_name = False
    anciens = {old for _, _, old, _ in plan.build_patterns([indexed])}
    assert indexed.stem not in anciens


def test_formes_courtes_des_stems_mot_plus_index_sous_unique_name():
    """#31802 : `Fiche4-Triage` ne porte ni identifiant de serie ni index de
    tete. Sous `unique_name`, le nom de fichier s'ouvre ; le stem nu reste
    ferme : il est l'homonyme du dossier du meme nom. Fixture fictive."""
    forme = plan.ref_forms("S/Atelier/Fiche4-Triage.ipynb", "S/Atelier/AT-04-Triage-Python.ipynb")
    forme.unique_name = True
    motifs = plan.build_patterns([forme])
    anciens = {old for _, _, old, _ in motifs}
    assert "Fiche4-Triage.ipynb" in anciens
    assert forme.stem not in anciens
    # Fail-closed : sans la mesure, la forme complete seule.
    forme.unique_name = False
    anciens = {old for _, _, old, _ in plan.build_patterns([forme])}
    assert "Fiche4-Triage.ipynb" not in anciens


def test_point6_stem_hors_grammaire_unique_ouvre_nom_de_fichier_et_nom_nu():
    """#32047 point 6, temoin `ICT-Life-SubstratCertifie` : sans unicite
    mesuree, seule la forme complete ; avec, le nom de fichier et le stem nu
    sont portants, y compris dans un lien relatif."""
    forme = plan.ref_forms(
        "IIT/ICT-Series/ICT-Life-SubstratCertifie-Python.ipynb",
        "IIT/ICT-Series/ICT-01b-Life-SubstratCertifie-Python.ipynb")
    forme.unique_name = False
    anciens = {old for _, _, old, _ in plan.build_patterns([forme])}
    assert forme.stem not in anciens and forme.filename not in anciens
    forme.unique_name = True
    motifs = plan.build_patterns([forme])
    anciens = {old for _, _, old, _ in motifs}
    assert forme.stem in anciens and forme.filename in anciens
    lien = "[Lecture](ICT-Life-SubstratCertifie-Python.ipynb)"
    assert any(motif.search(lien) for _f, motif, _a, _n in motifs)
    prose = f"Le carnet {forme.stem} pose le substrat."
    assert any(motif.search(prose) for _f, motif, _a, _n in motifs)


def test_point6_bare_name_pending_separe_unique_de_non_unique():
    """Le predicat borne le cas : hors grammaire ET non unique. Un stem
    indexe non unique garde ses refus existants, hors de ce predicat."""
    non_unique = plan.ref_forms("S/ICT-Life-SubstratCertifie-Python.ipynb",
                                "S/ICT-01b-Life-SubstratCertifie-Python.ipynb")
    assert plan.bare_name_pending(non_unique) is True
    non_unique.unique_name = True
    assert plan.bare_name_pending(non_unique) is False
    indexed = plan.ref_forms("S/3.5-Phenomenes.ipynb", "S/3.5-Phenomenes-X.ipynb")
    assert plan.bare_name_pending(indexed) is False
    mot_index = plan.ref_forms("S/Fiche4-Triage.ipynb", "S/AT-04-Triage-Python.ipynb")
    assert plan.bare_name_pending(mot_index) is False


def test_stem_mot_plus_index_ne_recoiffe_jamais_un_dossier():
    """Le dossier `Fiche4-Triage` n'est pas renomme : aucun de ses referents
    ne doit bouger, meme termine par le stem (frontiere D1)."""
    forme = plan.ref_forms("S/Ateliers/Fiche4-Triage/Fiche4-Triage.ipynb",
                           "S/Ateliers/Fiche4-Triage/AT-04-Triage-Python.ipynb")
    forme.unique_name = True
    dossier = "Path('../Fiche4-Triage') / 'lignes.csv'"
    for _f, motif, _ancien, _nouveau in plan.build_patterns([forme]):
        assert motif.search(dossier) is None, motif.pattern
    # Le carnet, lui, est bien reconnu dans un lien relatif.
    lien = "[Fiche](Fiche4-Triage.ipynb)"
    assert any(motif.search(lien) for _f, motif, _a, _n in plan.build_patterns([forme]))


def test_word_index_re_lit_index_lettre_d_accretion_et_underscore():
    """La classe lit l'index simple, a lettre d'accretion et separe par `_` ;
    elle ne lit ni l'index de tete (autre classe) ni le mot sans index."""
    for stem in ("Fiche1-Triage", "Fiche12b-Ordre", "Fiche12e-Session",
                 "TP3_intro", "Part2-Foundations"):
        assert plan.WORD_INDEX_RE.match(stem), stem
    for stem in ("3.5-Phenomenes", "Introduction", "ML-7-X", "Fiche", "Atelier-X"):
        assert plan.WORD_INDEX_RE.match(stem) is None, stem


def test_propose_table_filtre_par_prefixe_de_serie():
    """#31873 (c0337) : le filtre `--prefix` vit dans la table, au meme
    endroit que sur l'organe d'un seul tenant -- APRES la lecture du noyau."""
    entrees = [
        plan.NotebookEntry("S/QC-Py-05-Foo-Python.ipynb", _nb()),
        plan.NotebookEntry("S/Other-01-Bar-Python.ipynb", _nb()),
    ]
    table = plan.propose_table(entrees, prefix="QC-Py")
    assert "QC-Py-05-Foo-Python" in table
    assert "Other-01-Bar-Python" not in table
    # Sans filtre, les deux series paraissent.
    both = plan.propose_table(entrees)
    assert "QC-Py-05-Foo-Python" in both and "Other-01-Bar-Python" in both


# ---------------------------------------------------------------------------
# Le contrat de la delegation, verifie par l'equivalence
# ---------------------------------------------------------------------------

def test_propose_table_rend_la_ligne_de_table_attendue():
    """La FORME de la table est un contrat : les gardes la relisent."""
    table = plan.propose_table([plan.NotebookEntry("A/ML-7-X.ipynb", _nb())])
    lignes = table.splitlines()
    assert lignes[0] == "| Actuel | Cible | Noyau | Verdict | Preuve / note |"
    assert lignes[1] == "|---|---|---|---|---|"
    assert lignes[2] == ("| `A/ML-7-X.ipynb` | `A/ML-07-X-Python.ipynb` | python3 |"
                         " RENOMMAGE | — |")


def test_canonical_target_ne_renumerote_jamais():
    """Le numero traverse tel quel : seul le zero-pad est une mise en forme."""
    assert plan.canonical_target("ML-42-X", "python") == "ML-42-X-Python.ipynb"
    assert plan.canonical_target("ML-7-X", "python") == "ML-07-X-Python.ipynb"


def test_l_organe_measure_puis_le_module_decide(tmp_path):
    """Le contrat de la delegation : l'organe mesure, le module decide.

    L'organe mesure les carnets du dossier et passe au module des
    `NotebookEntry` ; le module rend la table. Les deux chemins doivent
    rendre EXACTEMENT la meme chose -- c'est ce que le harnais d'equivalence
    verifie sur l'ensemble des scenarios.
    """
    carnet = _nb()
    (tmp_path / "Serie").mkdir()
    for nom in ("ML-7-X.ipynb", "ML-07-Y.ipynb"):
        (tmp_path / "Serie" / nom).write_text(json.dumps(carnet),
                                              encoding="utf-8")
    table = rn.propose("Serie", repo=tmp_path)
    mesure = [plan.NotebookEntry(rel, carnet)
              for rel in sorted(["Serie/ML-7-X.ipynb", "Serie/ML-07-Y.ipynb"])]
    assert table == plan.propose_table(mesure)
