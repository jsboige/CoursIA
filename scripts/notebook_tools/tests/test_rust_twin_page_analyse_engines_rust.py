"""Ancrage de l'entree ``engines.rust`` dans une fiche du registre (#36429).

Ces trois temoins sont separes de ``test_rust_twin_page_analyse.py`` : ce
fichier portait 813 lignes apres leur ajout, au-dela du plafond des 800 lignes
que fixe le cliquet de taille des scripts (#26364,
``scripts/tests/test_script_size_ratchet.py``). Le code neuf est sorti dans ce
module plutot que d'elever le plafond.

Ils lisent la meme fonction, ``rust_twin_page_analyse.patch_pair`` : l'entree
``engines.rust`` s'ecrit a l'indentation lue sur le bloc ``engines:`` et apres
ses enfants, quelle que soit la forme de ce bloc (sous-cles en ligne a quatre
espaces, enfants en forme bloc, indentation plus profonde que ``base + 2``).

Aucun disque ni processus : les fiches sont des chaines construites dans le
test.
"""
from __future__ import annotations

import sys
from pathlib import Path

import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import rust_twin_page_analyse as analyse  # noqa: E402


def test_patch_pair_ajoute_engines_rust_sous_des_sous_cles_indentees_de_quatre():
    """Fiche reelle du registre : `engines:` porte ses sous-cles a quatre espaces
    (41 fiches sur 179 mesurees le 2027-01-01) ; l'indentation se lit sur le bloc,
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
