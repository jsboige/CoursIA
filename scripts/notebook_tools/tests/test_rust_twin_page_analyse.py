"""Tests de la couche d'analyse pure rust_twin_page_analyse.py (motif #26364).

Trois familles :

* le COMPORTEMENT des fonctions deplacees de l'organe ``rust_twin_page.py``
  (layout, faits d'un carnet, assemblage, patchs d'octets, mesures) : ce sont
  les tests d'origine, deplaces ici sans changer leurs assertions ;
* la PURETE du module, verifiee sur l'arbre syntaxique : aucune lecture ni
  ecriture de fichier, aucun reseau, aucune horloge, aucun print, aucun acces
  a l'environnement ;
* l'INTEGRITE de l'organe : il expose les noms deplaces (meme objet, l'import
  ne recree rien) et ne les redefinit pas.

Les tests de comportement ne touchent aucun disque et ne lancent aucun
processus : les carnets sont des dicts construits dans le test (nbformat v4
minimal), les octets bruts sont produits par ``json.dumps``. Les controles de
purete et d'integrite lisent seulement le texte source des deux modules.
"""
from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import rust_twin_page_analyse as analyse  # noqa: E402
import rust_twin_page as organe  # noqa: E402

SOURCE_MODULE = Path(analyse.__file__)
SOURCE_ORGANE = Path(organe.__file__)

FONCTIONS_DEPLACEES = (
    "_add_known_difference",
    "_head_override_blockquote",
    "_patch_nav_bullets",
    "_patch_nav_twin_line",
    "assemble",
    "by_side",
    "cell_text",
    "code_cells",
    "code_indices",
    "code_names",
    "emit_conf",
    "execution_evidence",
    "facts",
    "first_diff",
    "has_csharp_side",
    "head_cell",
    "head_override",
    "identifier_output_text",
    "layout_of",
    "layout_rel",
    "normalize_output_lines",
    "out_text",
    "patch_pair",
    "patch_python_nav",
    "patch_readme",
    "rep",
    "side_text",
    "suggested_timeout",
    "symbols",
    "to_lines",
    "twin_output_text",
    "whole",
    "word_in",
)

CONSTANTES_DEPLACEES = (
    "C_SHARP",
    "CODE_NAME",
    "LAYOUT_SUFFIX",
    "LITERAL",
    "NUM",
    "PYTHONIC",
    "QUALIFIED_PY",
    "RECIT",
    "SELF_REFERENCE",
    "SKIP_SEGMENT",
    "SPAN",
    "TEXT_KEYS",
    "TOKEN",
    "WHOLE_CELL",
)


# ------------------------------------------------------------------ fixtures

def md_cell(src: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "id": "md", "source": analyse.to_lines(src)}


def code_cell(src: str, outputs: list | None = None, exec_count: int | None = None,
              metadata: dict | None = None) -> dict:
    return {"cell_type": "code", "metadata": metadata or {}, "id": "code",
            "execution_count": exec_count, "outputs": outputs or [], "source": analyse.to_lines(src)}


def notebook(cells: list[dict], metadata: dict | None = None) -> dict:
    return {"cells": cells, "metadata": metadata or {"kernelspec": {"name": "rust"}},
            "nbformat": 4, "nbformat_minor": 5}


def nb_bytes(nb: dict) -> bytes:
    return (json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8")


PY_FRONT = "# Titre du carnet\n\n**Navigation** | [Index](../README.md)\n\nTexte d'intro.\n"


def python_twin(output: str = "42\n") -> dict:
    return notebook([
        md_cell(PY_FRONT),
        code_cell("print(42)", outputs=[{"output_type": "stream", "name": "stdout", "text": [output]}]),
        md_cell("Constat : la valeur est 42."),
    ])


def amorce_nb(output: str = "42\n") -> dict:
    return notebook([
        code_cell('println!("{}", 42);',
                  outputs=[{"output_type": "stream", "name": "stdout", "text": [output]}],
                  exec_count=1,
                  metadata={"papermill": {"duration": 0.2}}),
    ], metadata={"kernelspec": {"display_name": "Rust", "language": "rust", "name": "rust"},
                 "language_info": {"name": "rust"},
                 "papermill": {"duration": 0.2, "version": "test"},
                 "coursia": {"id": "amorce-42"}})


PAIR_YAML = """name: TestPage C#
python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
known_differences: []
"""

# Format reel d'une entree de twin_pairs.d : item de liste, cles indentees de 2 espaces
# (PAIR_YAML, a plat, reste la fixture des tests qui attendent l'indentation 0).
PAIR_ENTRY_YAML = """- name: TestPage C#
  python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
  csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
  known_differences: []
"""


# ------------------------------------------------------------------ cellules (tests d'origine, deplaces)

def test_to_lines_convention():
    assert analyse.to_lines("a\nb\n") == ["a\n", "b\n"]
    assert analyse.to_lines("a\nb") == ["a\n", "b"]
    assert analyse.to_lines("") == []
    assert "".join(analyse.to_lines("x\n\ny")) == "x\n\ny"


def test_cell_text_and_code_cells():
    nb = python_twin()
    assert analyse.cell_text(nb["cells"][0]) == PY_FRONT
    assert analyse.code_cells(nb) == [1]
    assert analyse.code_indices(nb["cells"]) == [1]


def test_facts():
    nb = amorce_nb()
    idx, durs, errs = analyse.facts(nb)
    assert idx == [0] and durs == [0.2] and errs == 0


def test_execution_evidence_only_papermill():
    # l'assemblage copie les compteurs de l'amorce : ils ne sont pas une preuve d'execution
    assert not analyse.execution_evidence(analyse.assemble(python_twin(), amorce_nb(), {}))
    nb = analyse.assemble(python_twin(), amorce_nb(), {})
    nb["metadata"]["papermill"] = {"duration": 1.0}
    assert analyse.execution_evidence(nb)


def test_suggested_timeout():
    am = amorce_nb()
    assert analyse.suggested_timeout(am, {}) == 120
    am2 = amorce_nb()
    am2["cells"][0]["metadata"]["papermill"]["duration"] = 100.0
    assert analyse.suggested_timeout(am2, {}) == 900  # min(900, 12 * 100)
    assert analyse.suggested_timeout(am2, {"timeout": 2400}) == 2400


# ------------------------------------------------------------------ assemblage (tests d'origine, deplaces)

def test_rep_unique_and_refusal():
    assert analyse.rep("a X b", "X", "Y") == "a Y b"
    with pytest.raises(AssertionError):
        analyse.rep("a X b X c", "X", "Y")
    with pytest.raises(AssertionError):
        analyse.rep("a b", "X", "Y")


def test_head_override_navigation_line():
    out = analyse.head_override(PY_FRONT, "TestPage", "(jumeau Rust)", "jumeau Python")
    assert out.startswith("# Titre du carnet (jumeau Rust)")
    assert "| [jumeau Python](TestPage-Python.ipynb)" in out
    lines = out.split("\n")
    k = next(i for i, l in enumerate(lines) if "**Kernel**" in l)
    assert lines[k] == "**Kernel** : Rust (evcxr)"


def test_head_override_blockquote():
    src = ("# Titre\n\n> **Navigation.**\n> **Jumeau C#** → [TestPage-CSharp](TestPage-CSharp.ipynb) — le carnet.\n\n"
           "> Suite du bloc.\n\nIntro.\n")
    out = analyse.head_override(src, "TestPage", "(jumeau Rust)", "jumeau Python")
    assert "**Jumeau Python** → [TestPage-Python](TestPage-Python.ipynb)" in out
    assert "**Kernel** : Rust (evcxr)" in out
    assert out.index("**Jumeau C#**") < out.index("**Jumeau Python**") < out.index("**Kernel**")


def test_assemble_python_layout():
    nb = analyse.assemble(python_twin(), amorce_nb(), {2: "Constat : la valeur est 42 (cote Rust)."})
    assert [c["cell_type"] for c in nb["cells"]] == ["markdown", "code", "markdown"]
    assert analyse.cell_text(nb["cells"][1]) == 'println!("{}", 42);'
    assert analyse.cell_text(nb["cells"][2]) == "Constat : la valeur est 42 (cote Rust)."
    assert nb["cells"][1]["execution_count"] == 1
    assert nb["cells"][1]["outputs"][0]["text"] == ["42\n"]
    assert "papermill" not in nb["metadata"]  # les metadonnees d'execution de l'amorce ne traversent pas
    assert nb["nbformat"] == 4 and nb["nbformat_minor"] == 5


def test_assemble_code_rep_and_rep_log():
    log: list[tuple[str, str]] = []
    nb = analyse.assemble(python_twin(), amorce_nb(), {}, {1: [("println!", "eprintln!")]}, rep_log=log)
    assert analyse.cell_text(nb["cells"][1]) == 'eprintln!("{}", 42);'
    assert log == [("println!", "eprintln!")]
    # `rep` exige une occurrence UNIQUE : un texte absent de la cellule est refuse. Le "4"
    # d'origine y figure une seule fois (dans 42) et serait donc accepte ; "43" est absent.
    with pytest.raises(AssertionError):
        analyse.assemble(python_twin(), amorce_nb(), {}, {1: [("43", "44")]})


def test_assemble_refusals():
    lay = python_twin()
    am = amorce_nb()
    am["cells"].append(code_cell("x"))
    with pytest.raises(SystemExit):
        analyse.assemble(lay, am, {})
    raw = python_twin()
    raw["cells"][0]["cell_type"] = "raw"
    with pytest.raises(SystemExit):
        analyse.assemble(raw, amorce_nb(), {})


def test_layout_refusal():
    with pytest.raises(SystemExit):
        analyse.layout_of({"layout": "fsharp"})


def test_head_cell_python_default_and_csharp_refusal():
    spec = {"series": "s", "stem": "TestPage"}
    ov = analyse.head_cell(spec, python_twin(), {})
    assert 0 in ov and "Kernel" in ov[0]
    with pytest.raises(SystemExit):
        analyse.head_cell({"series": "s", "stem": "T", "layout": "csharp"}, python_twin(), {})


# ------------------------------------------------------------------ mesures (tests d'origine, deplaces)

def test_whole():
    w = analyse.whole(3, "m1", "desc")
    assert w["id"] == "m1" and w["reference"] == "python" and w["tolerance"] == 0
    assert set(w["sides"]) == {"python", "rust"}
    assert w["sides"]["python"]["cell"] == 3


def test_by_side_reference_order():
    m = analyse.by_side("m", "d", rs=7, cs=5, py=3)
    assert m["reference"] == "csharp"
    assert m["sides"]["rust"]["cell"] == 7
    assert m["sides"]["python"]["pattern"] == analyse.WHOLE_CELL
    assert m["sides"]["python"]["transform"] == "text_lf"
    m2 = analyse.by_side("m", "d", rs=7, py=3)
    assert m2["reference"] == "python"
    m3 = analyse.by_side("m", "d", rs=7)
    assert m3["reference"] == "rust" and set(m3["sides"]) == {"rust"}


def test_by_side_absent_sides():
    # Cote absent SANS rang : l'absence n'est pas localisee (pas de `cell`). Avec un rang,
    # l'organe controle l'absence dans cette cellule et `cell` est porte (cf. m2, format reel).
    m = analyse.by_side("m", "d", rs=7, py_absent="figure du carnet Python")
    assert m["sides"]["python"] == {"absent": "figure du carnet Python"}
    m2 = analyse.by_side("m", "d", rs=7, py=3, py_absent="x", py_pattern=r"x")
    assert m2["sides"]["python"] == {"absent": "x", "cell": 3}
    with pytest.raises(AssertionError):
        analyse.by_side("m", "d", rs=None)


def test_by_side_motif_par_cote_et_tolerance():
    m = analyse.by_side("m", "d", rs=7, cs=5, py=3, py_pattern=r"(?s)^somme = (.*)$", rs_pattern=r"x",
                        tol=0.5)
    assert m["tolerance"] == 0.5
    assert m["sides"]["python"]["pattern"] == r"(?s)^somme = (.*)$"
    assert m["sides"]["rust"]["pattern"] == "x"
    assert m["sides"]["csharp"]["pattern"] == analyse.WHOLE_CELL  # sans motif propre : le motif commun


# ------------------------------------------------------------------ emit_conf (tests d'origine, deplaces)

def test_emit_conf_with_and_without_csharp():
    spec = {"series": "S", "stem": "T", "conf_name": "T C#", "conf_family": "GameTheory/S"}
    meas = [analyse.whole(1, "m1", "desc"), analyse.by_side("m2", "d", rs=2, cs=1, py=0, tol=0.5)]
    out = analyse.emit_conf(spec, meas)
    assert "- name: \"T C#\"" in out
    assert "  csharp: S/T-CSharp.ipynb" in out
    assert "  python: S/T-Python.ipynb" in out and "  rust: S/T-Rust.ipynb" in out
    assert "      tolerance: 0.5" in out
    assert out.count("    - id:") == 2
    out2 = analyse.emit_conf(spec, [analyse.whole(1, "m1", "d")])
    assert "csharp:" not in out2


# ------------------------------------------------------------------ patchs d'octets (tests d'origine, deplaces)

def test_patch_python_nav_line():
    raw = nb_bytes(python_twin())
    out = analyse.patch_python_nav(raw, "TestPage", "jumeau Rust")
    assert b" | [jumeau Rust](TestPage-Rust.ipynb)" in out
    with pytest.raises(AssertionError):  # lien deja present : rejeu refuse
        analyse.patch_python_nav(out, "TestPage", "jumeau Rust")


def test_patch_python_nav_bullets():
    nb = notebook([code_cell("x"), md_cell("## Navigation\n\n- [Index](../README.md)\n")])
    out = analyse.patch_python_nav(nb_bytes(nb), "TestPage", "jumeau Rust")
    assert b"- Jumeau Rust : [TestPage-Rust.ipynb](TestPage-Rust.ipynb)" in out


def test_patch_python_nav_twin_line():
    src = "> **Navigation.**\n> **Jumeau C#** → [TestPage-CSharp](TestPage-CSharp.ipynb) — le carnet.\n"
    nb = notebook([md_cell(src), code_cell("x")])
    out = analyse.patch_python_nav(nb_bytes(nb), "TestPage", "jumeau Rust")
    assert b"**Jumeau Rust**" in out and b"TestPage-Rust.ipynb" in out
    text = out.decode("utf-8")
    assert text.index("Jumeau C#") < text.index("Jumeau Rust")


def test_patch_readme():
    raw = ("| Carnet | Cotes |\n|---|---|\n| [TestPage](TestPage-Python.ipynb) | Python, [C#](TestPage-CSharp.ipynb) |\n"
           ).encode("utf-8")
    out = analyse.patch_readme(raw, "TestPage", "Rust")
    assert out.decode("utf-8").count("TestPage-Rust.ipynb") == 1
    assert "[Rust](TestPage-Rust.ipynb) |" in out.decode("utf-8")


def test_patch_pair_creates_rust_and_difference():
    out = analyse.patch_pair(PAIR_ENTRY_YAML.encode("utf-8"), "MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb",
                             "difference connue, assez longue pour compter.")
    text = out.decode("utf-8")
    assert "  rust: MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb" in text
    assert '  - "difference connue, assez longue pour compter."' in text
    again = analyse.patch_pair(out, "MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb", "autre")
    assert again == out  # idempotent


def test_patch_pair_anchor_ignore_le_bloc_engines():
    """Le bloc `engines:` porte des cles `python:`/`csharp:` plus indentees.

    L'ancre est la cle de **premier niveau** : sans cela, l'ancrage echouait
    sur toute entree de paire portant un bloc `engines:` (forme des triplets).
    """
    yaml = """- name: TestPage
  python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
  csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
  engines:
    python: {engine: "Z3", entry: "z3-solver"}
    csharp: {engine: "Z3", entry: "NuGet Microsoft.Z3"}
  known_differences: []
"""
    out = analyse.patch_pair(yaml.encode("utf-8"), "MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb",
                             "difference connue, assez longue pour compter.")
    lines = out.decode("utf-8").split("\n")
    i = next(k for k, l in enumerate(lines) if l.startswith("  csharp: MyIA"))
    assert lines[i + 1] == "  rust: MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb"
    assert any(l.startswith("    csharp: {engine:") for l in lines)  # bloc engines intact
    assert out == analyse.patch_pair(out, "MyIA.AI.Notebooks/GameTheory/S/TestPage-Rust.ipynb", "autre")


def test_patch_pair_ajoute_l_entree_engines_rust():
    """Le schema du registre (#34219) exige `engine` et `entry` pour chaque cote declare.

    L'entree `engines.rust` est donc ecrite dans le bloc `engines:` du registre.
    """
    yaml = """- name: TestPage
  python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
  csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
  engines:
    python: {engine: "Z3", entry: "z3-solver"}
    csharp: {engine: "Z3", entry: "NuGet Microsoft.Z3"}
  known_differences: []
"""
    rust = {"engine": "Z3", "entry": "crate `z3`"}
    out = analyse.patch_pair(yaml.encode("utf-8"), "x/Rust.ipynb", "difference connue.", rust)
    lines = out.decode("utf-8").split("\n")
    i = next(k for k, l in enumerate(lines) if l.startswith("    csharp: {engine:"))
    assert lines[i + 1] == '    rust: {"engine": "Z3", "entry": "crate `z3`"}'
    assert out == analyse.patch_pair(out, "x/Rust.ipynb", "difference connue.", rust)


def test_patch_pair_ajoute_engines_rust_sous_des_sous_cles_indentees_de_quatre():
    """Fiche reelle du registre : `engines:` porte ses sous-cles a quatre espaces
    (41 fiches sur 179 mesurees le 2026-01-01) ; l'indentation se lit sur le bloc,
    elle ne se suppose pas a `base + 2` (#36429)."""
    yaml = """- name: TestPage
  python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
  csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
  engines:
      python: {engine: "code du carnet", entry: "bibliotheque standard Python seule"}
      csharp: {engine: "code du carnet", entry: ".NET seul : aucun paquet NuGet"}
  implementation_independence: independent-rewrite
  known_differences: []
"""
    rust = {"engine": "bibliotheque standard Rust",
            "entry": "implementation ecrite dans le carnet (aucun moteur externe)"}
    out = analyse.patch_pair(yaml.encode("utf-8"), "x/Rust.ipynb", "difference connue.", rust)
    lines = out.decode("utf-8").split("\n")
    i = next(k for k, l in enumerate(lines) if l.startswith("      csharp: {engine:"))
    assert lines[i + 1] == '      rust: {"engine": "bibliotheque standard Rust", ' \
                             '"entry": "implementation ecrite dans le carnet (aucun moteur externe)"}'
    assert lines[i + 2] == "  implementation_independence: independent-rewrite"
    assert out == analyse.patch_pair(out, "x/Rust.ipynb", "difference connue.", rust)


def test_patch_pair_ecrit_engines_rust_apres_des_enfants_en_forme_bloc():
    """Fiche reelle du registre : les enfants de `engines:` sont en FORME BLOC
    (`python:` suivi de `engine:` et `entry:` sur deux lignes) — 3 fiches du
    registre mesurees le 2027-01-01 (`dt-7b-bandits.yaml`,
    `analyse-14b-lire-ecoulement-c.yaml`, `lean-10-leandojo-lean-c.yaml`).

    L'entree `engines.rust` se place APRES le bloc, a l'indentation des enfants :
    l'ecrire sur la ligne qui suit la cle `csharp:` la glisse DANS ce cote, et le
    registre devient illisible par YAML (`expected <block end>`) (#36429)."""
    yaml_fiche = """- name: TestPage
  python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
  csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
  engines:
    python:
      engine: "PyMC (NUTS) + NumPy"
      entry: "pm.Model + pm.sample"
    csharp:
      engine: "Microsoft Infer.NET (Microsoft.ML.Probabilistic)"
      entry: "new InferenceEngine() et Variable.Beta"
  implementation_independence: distinct-engines
  known_differences: []
"""
    rust = {"engine": "code du carnet", "entry": "noyau rust (evcxr) : bibliotheque standard seule"}
    out = analyse.patch_pair(yaml_fiche.encode("utf-8"), "x/Rust.ipynb", "difference connue.", rust)
    text = out.decode("utf-8")
    item = yaml.safe_load(text)[0]
    assert item["engines"]["rust"] == rust
    assert set(item["engines"]["csharp"]) == {"engine", "entry"}
    assert item["engines"]["csharp"]["engine"] == "Microsoft Infer.NET (Microsoft.ML.Probabilistic)"
    lignes = text.split("\n")
    i = lignes.index('    rust: {"engine": "code du carnet", '
                     '"entry": "noyau rust (evcxr) : bibliotheque standard seule"}')
    assert lignes[i - 1] == '      entry: "new InferenceEngine() et Variable.Beta"'
    assert out == analyse.patch_pair(out, "x/Rust.ipynb", "difference connue.", rust)


def test_patch_pair_engines_indent_plus_profond():
    """Registre dont les enfants de `engines:` sont plus profonds que `base + 2`.

    L'ancrage de l'entree `engines.rust` ne doit pas dependre de l'indentation
    **attendue** : un registre ecrit par un autre outil (ici 6 espaces pour des
    enfants de `engines:` a 2 espaces) faisait omissionner l'entree en silence,
    et l'attestation de parite echouait alors en `SCHEMA ERROR`
    (mesure du 01/01/2027, portage Rust GROTH-13, PR #36493).

    Temoin repris TEL QUEL de la PR #36495 (lane myia-ai-01:CoursIA-2), cedee
    a la lane porteuse de #36447 apres fermeture de #36495 comme redondante ;
    il passe tel quel sur cette tete (`1 passed`, replique isolee).
    """
    yaml = """- name: TestPage
  python: MyIA.AI.Notebooks/GameTheory/S/TestPage-Python.ipynb
  csharp: MyIA.AI.Notebooks/GameTheory/S/TestPage-CSharp.ipynb
  engines:
      python: {engine: "code du carnet", entry: "bibliotheque standard Python seule"}
      csharp: {engine: "code du carnet", entry: ".NET seul : aucun paquet NuGet"}
  implementation_independence: independent-rewrite
  known_differences: []
"""
    rust = {"engine": "code du carnet", "entry": "noyau rust (evcxr) : bibliotheque standard seule"}
    out = analyse.patch_pair(yaml.encode("utf-8"), "x/Rust.ipynb", "difference connue.", rust)
    text = out.decode("utf-8")
    assert ('      rust: {"engine": "code du carnet", '
            '"entry": "noyau rust (evcxr) : bibliotheque standard seule"}') in text
    assert "  rust: x/Rust.ipynb" in text
    assert out == analyse.patch_pair(out, "x/Rust.ipynb", "difference connue.", rust)


def test_patch_pair_appends_to_block_list():
    yaml = PAIR_YAML.replace("known_differences: []", "known_differences:\n  - \"premiere difference\"")
    out = analyse.patch_pair(yaml.encode("utf-8"), "x/Rust.ipynb", "seconde")
    items = [l for l in out.decode("utf-8").split("\n") if l.strip().startswith("- ")]
    assert items == ['  - "premiere difference"', '  - "seconde"']


# ------------------------------------------------------------------ layout, faits : complements

def test_layout_rel_et_has_csharp_side():
    assert analyse.layout_of({}) == "python"  # defaut
    assert analyse.layout_rel({"series": "s", "stem": "T"}) == "s/T-Python.ipynb"
    assert analyse.layout_rel({"series": "s", "stem": "T", "layout": "csharp"}) == "s/T-CSharp.ipynb"
    assert not analyse.has_csharp_side({"series": "s"}, [analyse.whole(1, "m", "d")])
    assert analyse.has_csharp_side({"series": "s", "layout": "csharp"}, [])
    assert analyse.has_csharp_side({"series": "s"}, [analyse.by_side("m", "d", rs=1, cs=0)])


def test_refus_de_la_couche_pure_levent_systemexit_avec_le_motif():
    # l'organe d'origine appelait sys.exit : la couche pure leve la meme SystemExit,
    # avec le meme motif (le code de sortie reste 1, le message part sur stderr).
    with pytest.raises(SystemExit) as exc:
        analyse.layout_of({"layout": "fsharp"})
    assert str(exc.value) == "REFUS : layout inconnu 'fsharp' (attendu : python ou csharp)"
    lay = python_twin()
    am = amorce_nb()
    am["cells"].append(code_cell("x"))
    with pytest.raises(SystemExit) as exc:
        analyse.assemble(lay, am, {})
    assert str(exc.value) == "REFUS : 1 cellules code du carnet de layout contre 2 dans l'amorce"
    raw = python_twin()
    raw["cells"][0]["cell_type"] = "raw"
    with pytest.raises(SystemExit) as exc:
        analyse.assemble(raw, amorce_nb(), {})
    assert str(exc.value) == "REFUS : type de cellule non prevu a l'index 0 : raw"
    with pytest.raises(SystemExit) as exc:
        analyse.head_cell({"series": "s", "stem": "T", "layout": "csharp"}, python_twin(), {})
    assert "layout csharp sans overrides[0]" in str(exc.value)


def test_assemble_ids_neufs_et_cellule_zero_fournie_par_la_spec():
    nb = analyse.assemble(python_twin(), amorce_nb(), {0: "# Titre Rust donne par la spec\n"})
    ids = [c["id"] for c in nb["cells"]]
    assert len(set(ids)) == 3 and all(len(i) == 8 for i in ids)
    assert analyse.cell_text(nb["cells"][0]) == "# Titre Rust donne par la spec\n"
    # head_cell : la cellule 0 fournie par la spec n'est pas ecrasee
    assert analyse.head_cell({"series": "s", "stem": "T"}, python_twin(), {0: "donnee"}) == {0: "donnee"}
    # les metadonnees de l'amorce traversent, moins papermill
    am = amorce_nb()
    am["metadata"]["kernelspec"]["display_name"] = "Rust"
    nb2 = analyse.assemble(python_twin(), am, {})
    assert nb2["metadata"]["kernelspec"]["display_name"] == "Rust" and "coursia" in nb2["metadata"]
    assert am["metadata"]["papermill"] == {"duration": 0.2, "version": "test"}  # l'amorce n'est pas modifiee


def test_facts_compte_les_erreurs_et_les_durees_absentes():
    nb = amorce_nb()
    nb["cells"].append(code_cell("err", outputs=[{"output_type": "error", "ename": "E", "evalue": "x"}]))
    idx, durs, errs = analyse.facts(nb)
    assert idx == [0, 1] and durs == [0.2, None] and errs == 1


# ------------------------------------------------------------------ sorties et noms de code : complements

def test_out_text_et_identifier_output_text():
    cell = code_cell("let solve = Solve();", outputs=[
        {"output_type": "stream", "name": "stdout", "text": ["LinearSumAssignment\n"]},
        {"output_type": "display_data",
         "data": {"image/svg+xml": "<svg/>", "text/plain": ["x"]}},
    ])
    # out_text : text, text/plain, text/html ; le SVG n'y entre pas
    assert analyse.out_text(cell) == "LinearSumAssignment\n\nx"
    # identifier_output_text : les mimes et le SVG compris (cle str ou liste)
    assert analyse.identifier_output_text(cell) == "LinearSumAssignment\n\nx\n<svg/>"


def test_symbols_code_names_word_in():
    corpus = 'let linear_sum_assignment = solveLS(); // LinearSumAssignment\nlet s = "QuikGraph dans une chaine";\n'
    code = analyse.symbols(corpus)
    assert "LinearSumAssignment" not in code and "QuikGraph" not in code  # commentaire et litteraux retires
    assert "solveLS" in code
    assert analyse.code_names(code) == {"linear_sum_assignment", "solveLS"}
    assert analyse.code_names("let let_value = 1;") == {"let_value"}  # `let` : pas un nom de code
    assert analyse.word_in("solveLS", code)
    assert not analyse.word_in("solve", "let x = resolve();")


def test_side_text_et_normalisation_des_lignes():
    nb = python_twin()
    assert analyse.side_text(nb) == "\n" + PY_FRONT + "\n42\n\nprint(42)\n\nConstat : la valeur est 42."
    assert analyse.normalize_output_lines("a \r\nb\r\n") == ["a", "b", ""]
    assert analyse.first_diff(["a", "b"], ["a", "c"]).startswith("ligne 2 :")
    assert "longueurs differentes (2 contre 3)" in analyse.first_diff(["a", "b"], ["a", "b", "c"])
    assert analyse.first_diff(["a"], ["a"]) == ""


def test_twin_output_text_sortie_non_textuelle_et_erreur():
    cell = code_cell("x", outputs=[
        {"output_type": "display_data", "data": {"image/png": "iVBOR"}},
        {"output_type": "error", "ename": "Error", "evalue": "panique"},
        {"output_type": "stream", "name": "stdout", "text": ["fin\r\n"]},
    ])
    assert analyse.twin_output_text(cell) == "<sortie ['image/png']>\n<ERREUR Error: panique>\nfin\n"


# ------------------------------------------------------------------ patchs d'octets : complements

def test_patch_nav_bullets_derivee_du_csharp_et_puce_imposee():
    src = ("## Navigation\n\n- [Index](../README.md)\n"
           "- Version C# : [TestPage-CSharp.ipynb](TestPage-CSharp.ipynb)\n")
    raw = nb_bytes(notebook([code_cell("x"), md_cell(src)]))
    out = analyse._patch_nav_bullets(raw, "TestPage", None).decode("utf-8")
    # puce derivee de la puce « Version C# » : libelle C# -> Rust, cible -CSharp -> -Rust
    # (comportement d'origine : le texte du lien garde son nom de fichier C#)
    assert "- Version Rust : [TestPage-CSharp.ipynb](TestPage-Rust.ipynb)" in out
    json.loads(out)  # le carnet reste du JSON valide
    bullet = "- Twin Rust : [{stem}-Rust.ipynb]({stem}-Rust.ipynb)"
    out2 = analyse._patch_nav_bullets(raw, "TestPage", bullet).decode("utf-8")
    assert "- Twin Rust : [TestPage-Rust.ipynb](TestPage-Rust.ipynb)" in out2
    # les deux puces d'origine restent, la puce du jumeau s'ajoute en derniere position
    assert "- [Index](../README.md)" in out and "- [Index](../README.md)" in out2
    assert out.count("- ") == 3 and out2.count("- ") == 3


def test_patch_nav_twin_line_puce_imposee_et_dernier_element():
    src = ("> **Navigation.**\n> **Jumeau C#** → [TestPage-CSharp](TestPage-CSharp.ipynb)\n"
           "> Autre ligne.\n")
    raw = nb_bytes(notebook([md_cell(src), code_cell("x")]))
    out = analyse._patch_nav_twin_line(raw, "TestPage", "> **Jumeau Rust** → [{stem}-Rust]({stem}-Rust.ipynb)")
    assert "> **Jumeau Rust** → [TestPage-Rust](TestPage-Rust.ipynb)" in out.decode("utf-8")
    json.loads(out)  # le carnet reste du JSON valide
    # la ligne Jumeau C# en DERNIER element de la liste source : la virgule finale se pose sur elle
    src_last = "> **Navigation.**\n> **Jumeau C#** → [TestPage-CSharp](TestPage-CSharp.ipynb)\n"
    out_last = analyse.patch_python_nav(nb_bytes(notebook([md_cell(src_last), code_cell("x")])),
                                        "TestPage", "jumeau Rust")
    assert "**Jumeau Rust**" in out_last.decode("utf-8")
    json.loads(out_last)
    with pytest.raises(AssertionError):  # lien Rust deja present : rejeu refuse
        analyse.patch_python_nav(out_last, "TestPage", "jumeau Rust")


def test_patch_readme_choisit_la_ligne_du_carnet():
    raw = ("| Carnet | Cotes | Description |\n|---|---|---|\n"
           "| [TestPage](TestPage-Python.ipynb) | Python | voir [C#](TestPage-CSharp.ipynb) |\n"
           "| Autre | x | compare a [TestPage](TestPage-Python.ipynb) |\n").encode("utf-8")
    lines = analyse.patch_readme(raw, "TestPage", "Rust").decode("utf-8").split("\n")
    # la ligne du carnet est celle ou le lien vient en premier, pas la ligne qui ne fait que le citer
    assert "[Rust](TestPage-Rust.ipynb) |" in lines[2]
    assert "TestPage-Rust.ipynb" not in lines[3]


def test_patch_readme_puce_de_liste():
    # forme ML/ApprentissageProfond (ex-03-Deep-Learning, #34872) : la puce porte
    # le lien Python en premier, le lien Rust est insere apres lui, meme forme
    # ` · [Rust](...)` que le tableau.
    raw = ("- **DL-00c** — [DL-00c-Le-Neurone-Formel-Python](DL-00c-Le-Neurone-Formel-Python.ipynb) — le neurone formel.\n"
           "- **DL-01** — [Autre](Autre-Python.ipynb) — suivant.\n").encode("utf-8")
    out = analyse.patch_readme(raw, "DL-00c-Le-Neurone-Formel", "Rust").decode("utf-8")
    lines = out.split("\n")
    assert "[Rust](DL-00c-Le-Neurone-Formel-Rust.ipynb)" in lines[0]
    assert lines[0].index("DL-00c-Le-Neurone-Formel-Python.ipynb)") < lines[0].index("DL-00c-Le-Neurone-Formel-Rust.ipynb)")
    assert lines[1] == "- **DL-01** — [Autre](Autre-Python.ipynb) — suivant."  # reste du README intact
    assert out.count("DL-00c-Le-Neurone-Formel-Rust.ipynb") == 1


def test_patch_readme_puce_indentee_etoile():
    raw = "  * [TestPage](TestPage-Python.ipynb) — description.\n".encode("utf-8")
    out = analyse.patch_readme(raw, "TestPage", "Rust").decode("utf-8")
    assert out == "  * [TestPage](TestPage-Python.ipynb) · [Rust](TestPage-Rust.ipynb) — description.\n"


def test_patch_readme_puce_citation_ne_pas_patrotee():
    # une puce qui ne fait que citer le carnet ne recoit pas le lien Rust.
    raw = ("- [TestPage](TestPage-Python.ipynb) — le carnet.\n"
           "- voir aussi [TestPage](TestPage-Python.ipynb) en description.\n").encode("utf-8")
    lines = analyse.patch_readme(raw, "TestPage", "Rust").decode("utf-8").split("\n")
    assert "[Rust](TestPage-Rust.ipynb)" in lines[0]
    assert "TestPage-Rust.ipynb" not in lines[1]


def test_patch_readme_refuse_ligne_de_prose_et_rejeu():
    # une ligne de prose (ni tableau, ni puce) n'est pas une ligne de carnet.
    with pytest.raises(AssertionError):
        analyse.patch_readme("[TestPage](TestPage-Python.ipynb) en prose.\n".encode("utf-8"), "TestPage", "Rust")
    # rejeu : le lien Rust deja present est refuse, jamais insere deux fois.
    raw = "- [TestPage](TestPage-Python.ipynb) — le carnet.\n".encode("utf-8")
    with pytest.raises(AssertionError):
        analyse.patch_readme(analyse.patch_readme(raw, "TestPage", "Rust"), "TestPage", "Rust")


def test_add_known_difference_cree_le_bloc_et_refuse_un_flux_non_vide():
    lines = ["- name: T C#", "  python: S/T-Python.ipynb", "  rust: S/T-Rust.ipynb"]
    out = analyse._add_known_difference(lines, "une difference").decode("utf-8")
    assert out.split("\n") == ["- name: T C#", "  python: S/T-Python.ipynb", "  rust: S/T-Rust.ipynb",
                               "  known_differences:", '    - "une difference"']
    # liste en flux non vide : le bloc n'est pas reecrit a l'aveugle
    with pytest.raises(AssertionError):
        analyse._add_known_difference(["- name: x", "  known_differences: [a]"], "b")
    with pytest.raises(AssertionError):
        analyse._add_known_difference(["- name: x", "  known_differences:", "  known_differences:"], "b")


def test_patch_pair_refuse_sans_ancre():
    """Sans cote de premier niveau, l'echec doit nommer la cause : un message
    explicite, pas une assertion sur une liste vide (P3-3)."""
    with pytest.raises(ValueError, match="aucune cle de premier niveau"):
        analyse.patch_pair(b"name: x\n", "S/T-Rust.ipynb", "difference")


# --- purete : controle sur l'arbre syntaxique ------------------------------

MODULES_INTERDITS = {
    "os", "sys", "pathlib", "subprocess", "importlib", "shutil", "tempfile", "time", "datetime",
    "random", "logging", "socket", "urllib", "requests", "io", "builtins", "signal", "threading",
    "multiprocessing",
}
MODULES_PERMIS = {"re", "json", "uuid"}
APPELS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "compile", "__import__", "exit", "quit", "breakpoint",
}
ATTRIBUTS_INTERDITS = (
    "environ", "getenv", "system", "popen", "remove", "unlink", "write_text", "write_bytes",
    "read_text", "read_bytes", "argv", "stdout", "stderr", "exit", "listdir", "iterdir", "exists",
)


def _arbre_module():
    return ast.parse(SOURCE_MODULE.read_text(encoding="utf-8"))


def test_aucun_import_interdit_dans_le_module():
    for node in ast.walk(_arbre_module()):
        if isinstance(node, ast.Import):
            for alias in node.names:
                racine = alias.name.split(".")[0]
                assert racine in MODULES_PERMIS, alias.name
                assert racine not in MODULES_INTERDITS, alias.name
        if isinstance(node, ast.ImportFrom):
            racine = (node.module or "").split(".")[0]
            assert node.level == 0, "import relatif interdit"
            assert racine in MODULES_PERMIS | {"__future__"}, node.module


def test_aucun_appel_interdit_dans_le_module():
    for node in ast.walk(_arbre_module()):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in APPELS_INTERDITS, node.func.id


def test_le_module_n_ouvre_rien_et_n_a_pas_de_point_d_entree():
    arbre = _arbre_module()
    for node in ast.walk(arbre):
        assert not isinstance(node, ast.With), "bloc with (E/S) interdit"
        assert not isinstance(node, ast.AsyncWith), "bloc async with interdit"
        if isinstance(node, ast.Attribute):
            assert node.attr not in ATTRIBUTS_INTERDITS, node.attr
    for node in arbre.body:
        if isinstance(node, ast.If):
            assert not isinstance(node.test, ast.Compare), "garde __main__ interdite"


def test_le_module_ne_reference_aucune_horloge_ni_systeme():
    noms = {node.id for node in ast.walk(_arbre_module()) if isinstance(node, ast.Name)}
    for interdit in ("time", "datetime", "monotonic", "perf_counter", "now", "sys", "os", "Path"):
        assert interdit not in noms


# --- l'organe ne redefinit pas ce qui est deplace --------------------------

def _noms_toplevel(source: str) -> tuple[set[str], set[str]]:
    """(fonctions de niveau module, constantes de niveau module)."""
    arbre = ast.parse(source)
    fonctions = {node.name for node in arbre.body if isinstance(node, ast.FunctionDef)}
    constantes: set[str] = set()
    for node in arbre.body:
        if isinstance(node, ast.Assign):
            constantes.update(t.id for t in node.targets if isinstance(t, ast.Name))
    return fonctions, constantes


def test_l_organe_ne_redefinit_rien_de_ce_qui_est_deplace():
    fonctions, constantes = _noms_toplevel(SOURCE_ORGANE.read_text(encoding="utf-8"))
    assert not set(FONCTIONS_DEPLACEES) & fonctions
    assert not set(CONSTANTES_DEPLACEES) & constantes


def test_l_organe_garde_ses_fonctions_impures():
    fonctions, _ = _noms_toplevel(SOURCE_ORGANE.read_text(encoding="utf-8"))
    for nom in ("load_spec_module", "load_spec", "nb_load", "build", "patch_fence", "fence_twins",
                "registries", "dryrun", "build_amorce", "split_amorce", "amorce_state", "acquire_lock",
                "release_lock", "check_spec", "check_identifiers", "compare_sides", "inspect", "main"):
        assert nom in fonctions, nom


def test_le_module_pur_definit_exactement_les_fonctions_deplacees():
    fonctions, constantes = _noms_toplevel(SOURCE_MODULE.read_text(encoding="utf-8"))
    assert fonctions == set(FONCTIONS_DEPLACEES), sorted(fonctions ^ set(FONCTIONS_DEPLACEES))
    assert set(CONSTANTES_DEPLACEES) <= constantes


def test_l_organe_importe_le_module_pur_et_expose_les_memes_objets():
    arbre = ast.parse(SOURCE_ORGANE.read_text(encoding="utf-8"))
    noms_importes: set[str] = set()
    for node in arbre.body:
        if isinstance(node, ast.ImportFrom) and node.module == "rust_twin_page_analyse":
            noms_importes.update(alias.name for alias in node.names)
    assert set(FONCTIONS_DEPLACEES + CONSTANTES_DEPLACEES) <= noms_importes
    for nom in FONCTIONS_DEPLACEES + CONSTANTES_DEPLACEES:
        assert hasattr(organe, nom), nom
        assert getattr(organe, nom) is getattr(analyse, nom), nom


def test_les_specifications_importent_toujours_leurs_aides_depuis_l_organe():
    # les modules de specification font `from rust_twin_page import rep, whole, by_side`
    for nom in ("rep", "whole", "by_side", "to_lines", "assemble", "emit_conf"):
        assert getattr(organe, nom) is getattr(analyse, nom)
