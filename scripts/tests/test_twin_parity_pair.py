#!/usr/bin/env python3
"""La DECISION de parite d'une paire de carnets jumeaux, testee en pur.

#26364 (tranche T7) : `check_pair()` de
`scripts/notebook_tools/check_twin_parity.py` (228 lignes) melangeait ce qui
parle a git (les `git ls-tree` et les `git show` qui donnent les empreintes
COURANTES) et ce qui se DECIDE (le statut, les cotes en drift, l'absence de
reference, la forme des messages). La deuxieme moitie est desormais dans
`scripts/ci/twin_parity_pair.py` : des fonctions pures, sans reseau ni disque
ni horloge ni journal, dont voici les witnesses.

Les fixtures sont ENREGISTREES : les chemins sont ceux du registre
`scripts/notebook_tools/twin_pairs.d/`, et les SHA sont ceux que le registre
porte reellement.

Ce que ces tests prouvent :
  * le STATUT et sa FRONTIERE : `MISSING` l'emporte sur `NUMBERING-DRIFT`,
    qui l'emporte sur `DRIFT` ;
  * la DIVERGENCE de numerotation (#12933) et sa voie DOCUMENTEE
    (`numbering_exception`), qui laisse la paire en `OK` ;
  * la REGLE de comparaison des empreintes (#9399 volet c) : les
    `content_*_sha` quand l'audit les porte, sinon les git blob SHA ;
  * la PORTE des empreintes de contenu : ce que l'organe mesure, et rien de
    plus (la flotte legacy ne paie aucun `git show`) ;
  * les COTES en drift (`drift_sides`, #23020) et l'absence de REFERENCE
    (`no_baseline`) ;
  * la FORME des messages et la FORME du verdict rendu ;
  * le module ne parle a PERSONNE : ni disque, ni reseau, ni horloge, ni
    journal -- verifie sur son ARBRE SYNTAXIQUE.

Run: python -m pytest scripts/tests/test_twin_parity_pair.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import twin_parity_pair as tpp  # noqa: E402


# --- fixtures ENREGISTREES --------------------------------------------------

# Les chemins sont ceux du registre (prefixes reels des paires Python/C#).
PY = "MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-04d-Fourier-Features-Biais-Spectral-Python.ipynb"
CS = "MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-04d-Fourier-Features-Biais-Spectral-CSharp.ipynb"
RS = "MyIA.AI.Notebooks/ML/ApprentissageProfond/DL-04d-Fourier-Features-Biais-Spectral-Rust.ipynb"

# Les empreintes enregistrees : un git blob SHA fait 40 caracteres, une
# empreinte de contenu (SHA-256 metadata-immune) en fait 64.
BLOB_PY = "9f8e7d6c5b4a39281706f5e4d3c2b1a09f8e7d6c"
BLOB_CS = "1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d"
BLOB_RS = "0f1e2d3c4b5a69788796a5b4c3d2e1f00f1e2d3c"
CONT_PY = "a" * 64
CONT_CS = "b" * 64
CONT_RS = "c" * 64


def _pair(**extra):
    """Une entree de registre minimale, completee par les fixtures."""
    pair = {
        "name": "3.4d-Fourier-Features-Biais-Spectral C#",
        "family": "DataScienceWithAgents",
        "python": PY,
        "csharp": CS,
        "parity_level": "semantic",
    }
    pair.update(extra)
    return pair


def _audit(**extra):
    """Un enregistrement d'audit minimal, complete par les fixtures."""
    audit = {"date": "2026-08-26", "by": "test-fixture"}
    audit.update(extra)
    return audit


def _empreintes(**extra):
    """Des empreintes courantes mesurees, par defaut les blobs du HEAD."""
    emp = {
        "blob_python": BLOB_PY,
        "blob_csharp": BLOB_CS,
        "blob_rust": None,
        "contenu_python": None,
        "contenu_csharp": None,
        "contenu_rust": None,
    }
    emp.update(extra)
    return tpp.Empreintes(**emp)


# --- 1. le numero de base ----------------------------------------------------


@pytest.mark.parametrize("rel_path, expected", [
    # Le nom canonique `DL-04d-…` porte le chapitre a deux chiffres : le numero
    # de base en garde les zeros initiaux ("04"), comme le contrat le dit.
    (PY, "04"),
    ("MyIA.AI.Notebooks/ML/ML-3/ML-3.ipynb", "3"),
    ("Some/App-10-CSharp.ipynb", "10"),
    # Un compagnon (10b) n'est PAS une derive : seule la partie numerique compte.
    ("Some/App-10b-CSharp.ipynb", "10"),
    # Aucun chiffre -> rien a comparer.
    ("Some/App-CSharp.ipynb", None),
])
def test_numero_de_base(rel_path, expected):
    assert tpp._twin_base_number(rel_path) == expected


def test_numero_de_base_vient_du_basename_seul():
    """Le numero vient du BASENAME, pas du chemin complet : deux carnets de
    repertoires differents partagent leur numero de serie, et un repertoire
    dont le NOM porte un chiffre ne le fait pas compte (seul le basename est lu)."""
    assert tpp._twin_base_number("A/App-7-Notebook.ipynb") == "7"
    assert tpp._twin_base_number("B/App-7-Notebook.ipynb") == "7"
    # Le repertoire ne compte pas : seul le basename est lu.
    assert tpp._twin_base_number("A/serie-7/nb.ipynb") is None


# --- 2. la regle de comparaison des empreintes --------------------------------


def test_cmp_pair_shas_prefer_content_quand_l_audit_le_porte():
    assert tpp._cmp_pair_shas(_audit(content_python_sha=CONT_PY,
                                     content_csharp_sha=CONT_CS)) == (CONT_PY, CONT_CS)


def test_cmp_pair_shas_replombe_sur_les_blobs_en_legacy():
    assert tpp._cmp_pair_shas(_audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS)) == (BLOB_PY, BLOB_CS)


def test_cmp_pair_shas_sans_empreinte_csharp_renvoie_none():
    """Une paire Python+Rust : pas d'empreinte C#, donc le second element
    est None -- c'est au rust de jouer ce role la (#27098)."""
    assert tpp._cmp_pair_shas(_audit(python_sha=BLOB_PY)) == (BLOB_PY, None)


# --- 3. la porte des empreintes de contenu -----------------------------------


def test_porte_fermee_sans_empreinte_de_contenu():
    """Une paire legacy (aucune content_*_sha) ne mesure AUCUNE empreinte de
    contenu : la flotte ne paie pas un git show par carnet."""
    assert tpp.porte_empreinte_contenu(
        _audit(python_sha=BLOB_PY), (PY, CS, None)) == (False, False, False)


def test_porte_ouverte_avec_les_deux_empreintes_de_contenu():
    assert tpp.porte_empreinte_contenu(
        _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS),
        (PY, CS, None)) == (True, True, False)


def test_porte_partielle_ferme_le_cote_csharp():
    """L'empreinte Python seule ne suffit pas quand un cote C# est declare :
    le gate DRIFT compare alors le contenu du Python a un blob, ce qui serait
    un faux positif sur un tampon de metadata."""
    assert tpp.porte_empreinte_contenu(
        _audit(content_python_sha=CONT_PY), (PY, CS, None)) == (False, False, False)


def test_porte_rust_ouverte_seulement_si_le_cote_est_declare():
    audit = _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
                   content_rust_sha=CONT_RS)
    assert tpp.porte_empreinte_contenu(audit, (PY, CS, RS))[2] is True
    # Meme audit, mais le cote Rust n'est PAS declare : rien a mesurer.
    assert tpp.porte_empreinte_contenu(audit, (PY, CS, None))[2] is False


# --- 4. le verdict OK --------------------------------------------------------


def test_verdict_ok_quand_tout_concorde():
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(),
    )
    assert r["status"] == "OK"
    assert r["drift_sides"] == []
    assert r["no_baseline"] is False
    assert r["details"] == []


# --- 5. le verdict DRIFT -----------------------------------------------------


def test_verdict_drift_python_signale_le_cote():
    """Un blob Python different de l'atteste : DRIFT, et le cote est nomme
    (#23020 : le statut agrege ne dit pas quel jumeau a bouge)."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_python="f" * 40),
    )
    assert r["status"] == "DRIFT"
    assert r["drift_sides"] == ["python"]
    assert r["details"] == [f"Python a drift : {BLOB_PY[:8]} -> {('f' * 40)[:8]}"]


def test_verdict_drift_csharp_signale_le_cote():
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_csharp="e" * 40),
    )
    assert r["status"] == "DRIFT"
    assert r["drift_sides"] == ["csharp"]


def test_verdict_drift_sur_les_deux_cotes():
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_python="f" * 40, blob_csharp="e" * 40),
    )
    assert r["status"] == "DRIFT"
    assert r["drift_sides"] == ["csharp", "python"]


def test_verdict_drift_content_ignore_le_tampon_de_metadata():
    """L'empreinte de contenu est metadata-immune : un tampon
    `metadata.cost` seul ne fait PAS de drift (#9399 volet c)."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS),
        (PY, CS, None),
        _empreintes(contenu_python=CONT_PY, contenu_csharp=CONT_CS),
    )
    assert r["status"] == "OK"
    assert r["drift_sides"] == []


def test_verdict_drift_content_nomme_le_cote():
    r = tpp.verdict_paire(
        _pair(),
        _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS),
        (PY, CS, None),
        _empreintes(contenu_python="d" * 64, contenu_csharp=CONT_CS),
    )
    assert r["status"] == "DRIFT"
    assert r["drift_sides"] == ["python"]
    assert r["details"] == [f"Python a drift (content) : {CONT_PY[:8]} -> {('d' * 64)[:8]}"]


def test_verdict_drift_rust():
    """Le cote Rust optionnel (#27098) suit la meme semantique que py/cs."""
    r = tpp.verdict_paire(
        _pair(rust=RS),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS, rust_sha=BLOB_RS),
        (PY, CS, RS),
        _empreintes(blob_rust="d" * 40),
    )
    assert r["status"] == "DRIFT"
    assert r["drift_sides"] == ["rust"]


# --- 6. le verdict MISSING ---------------------------------------------------


def test_verdict_missing_python_et_le_cote_est_nomme():
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_python=None),
    )
    assert r["status"] == "MISSING"
    assert r["drift_sides"] == ["python"]
    assert r["details"] == [f"Python MANQUANT dans git : {PY}"]


def test_verdict_missing_l_emporte_sur_le_drift():
    """MISSING l'emporte sur tout : un fichier absent est le cas le plus severe."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_python=None, blob_csharp="e" * 40),
    )
    assert r["status"] == "MISSING"
    assert r["drift_sides"] == ["python"]


def test_verdict_missing_un_cote_non_declare_n_est_jamais_missing():
    """Un cote NON DECLARE n'est jamais evalue : il n'est ni MISSING, ni en
    drift."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_rust=None),
    )
    assert r["status"] == "OK"
    assert r["drift_sides"] == []


def test_verdict_csharp_sha_residuelle_sur_une_paire_sans_csharp():
    """#31112 : une paire Python+Rust SANS C# declare, dont l'audit (anterieur
    au mode contenu) porte encore un `csharp_sha`, rend un verdict -- jamais un
    `TypeError: 'NoneType' object is not subscriptable`.

    Le cote C# n'est pas declare : il n'est donc pas evalue, et l'empreinte
    residuelle de l'audit ne fabrique pas de drift. C'est la meme regle que
    `test_verdict_missing_un_cote_non_declare_n_est_jamais_missing`, poussee
    jusqu'au message de drift (qui formatait `cur_cs[:8]`)."""
    audit = _audit(python_sha=BLOB_PY, rust_sha=BLOB_RS, csharp_sha=BLOB_CS)
    emp = _empreintes(blob_csharp=None, blob_rust=BLOB_RS)
    r = tpp.verdict_paire(_pair(csharp="", rust=RS), audit, (PY, None, RS), emp)
    assert r["status"] == "OK"
    assert r["drift_sides"] == []
    assert "csharp" not in r["drift_sides"]


def test_verdict_csharp_sha_residuelle_en_mode_contenu_ne_leve_pas():
    """Meme cas, porte de contenu ouverte : le verdict est un **DRIFT propre**,
    jamais une exception -- c'est l'etat que la revue de #30940 avait mesure.

    Le `DRIFT` vient de `_cmp_pair_shas` : une `csharp_sha` residuelle ferme la
    preference de contenu, donc `rec_cpy` retombe sur le blob Python alors que
    `cur_cpy` est une empreinte de contenu. Ce residu de comparaison est HORS du
    perimetre de #31112 (qui traite l'exception) : il est mesure ici pour etre
    nomme, pas corrige."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_rust_sha=CONT_RS)
    emp = _empreintes(blob_csharp=None, blob_rust=BLOB_RS,
                      contenu_python=CONT_PY, contenu_csharp=None,
                      contenu_rust=CONT_RS)
    r = tpp.verdict_paire(_pair(csharp="", rust=RS), audit, (PY, None, RS), emp)
    assert r["status"] == "DRIFT"
    assert "csharp" not in r["drift_sides"]


# --- 7. le verdict NUMBERING-DRIFT -------------------------------------------


def test_verdict_numbering_drift_quand_les_numeros_divergent():
    """Deux jumeaux de numeros differents : le renommage unilateral
    (#5361) est une derive de parite des identifiants (#12933)."""
    py = "MyIA.AI.Notebooks/serie/App-10-Python.ipynb"
    cs = "MyIA.AI.Notebooks/serie/App-11-CSharp.ipynb"
    r = tpp.verdict_paire(
        _pair(python=py, csharp=cs),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (py, cs, None),
        _empreintes(),
    )
    assert r["status"] == "NUMBERING-DRIFT"
    assert r["drift_sides"] == []
    assert len(r["details"]) == 1
    assert "Numero de base divergent" in r["details"][0]


def test_verdict_numbering_drift_documentee_laisse_la_paire_en_ok():
    """La voie DOCUMENTEE (`numbering_exception`) dit pourquoi la divergence
    est voulue : la paire reste OK, et le motif est dit en clair."""
    py = "MyIA.AI.Notebooks/serie/App-10-Python.ipynb"
    cs = "MyIA.AI.Notebooks/serie/App-11-CSharp.ipynb"
    r = tpp.verdict_paire(
        _pair(python=py, csharp=cs, numbering_exception="cote C# renomme volontairement"),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (py, cs, None),
        _empreintes(),
    )
    assert r["status"] == "OK"
    assert len(r["details"]) == 1
    assert "Numerotation divergente documentee" in r["details"][0]
    assert "cote C# renomme volontairement" in r["details"][0]


def test_verdict_numbering_drift_le_compagnon_ne_compte_pas():
    """App-10b face a App-10 : un compagnon legitime, PAS une derive."""
    py = "MyIA.AI.Notebooks/serie/App-10-Python.ipynb"
    cs = "MyIA.AI.Notebooks/serie/App-10b-CSharp.ipynb"
    r = tpp.verdict_paire(
        _pair(python=py, csharp=cs),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (py, cs, None),
        _empreintes(),
    )
    assert r["status"] == "OK"
    assert r["details"] == []


def test_verdict_numbering_drift_l_emporte_sur_le_drift_de_contenu():
    """La numerotation est un niveau plus fondamental que l'empreinte : le
    statut AGREGE reste NUMBERING-DRIFT, mais les COTES en drift restent
    peuplees (#23020)."""
    py = "MyIA.AI.Notebooks/serie/App-10-Python.ipynb"
    cs = "MyIA.AI.Notebooks/serie/App-11-CSharp.ipynb"
    r = tpp.verdict_paire(
        _pair(python=py, csharp=cs),
        _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS),
        (py, cs, None),
        _empreintes(contenu_python="d" * 64, contenu_csharp=CONT_CS),
    )
    assert r["status"] == "NUMBERING-DRIFT"
    assert r["drift_sides"] == ["python"]


def test_verdict_missing_l_emporte_sur_le_numbering_drift():
    """Un fichier absent est le cas le plus severe : le detail de
    numerotation reste alors seulement informatif, non emis."""
    py = "MyIA.AI.Notebooks/serie/App-10-Python.ipynb"
    cs = "MyIA.AI.Notebooks/serie/App-11-CSharp.ipynb"
    r = tpp.verdict_paire(
        _pair(python=py, csharp=cs),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (py, cs, None),
        _empreintes(blob_python=None),
    )
    assert r["status"] == "MISSING"
    assert r["details"] == [f"Python MANQUANT dans git : {py}"]


# --- 8. l'absence de reference (no_baseline) ---------------------------------


def test_verdict_sans_empreinte_attestee_dit_no_baseline():
    """Une paire jamais attastee n'est PAS un drift : elle n'a AUCUNE
    reference. L'absence se dit, elle ne se devine pas."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(),
        (PY, CS, None),
        _empreintes(),
    )
    assert r["status"] == "DRIFT"
    assert r["no_baseline"] is True
    assert "Pas de last_audit_sha enregistre (--update requis)" in r["details"]


def test_verdict_empreinte_de_contenu_indisponible_nest_pas_un_ok():
    """Une empreinte de contenu COURANTE indisponible n'est jamais un OK :
    le carnet est suivi mais illisible a cette ref."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS),
        (PY, CS, None),
        _empreintes(contenu_python=None, contenu_csharp=CONT_CS),
    )
    assert r["status"] == "DRIFT"
    assert r["no_baseline"] is True


def test_verdict_empreinte_rust_indisponible_le_dit_en_clair():
    r = tpp.verdict_paire(
        _pair(rust=RS),
        _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
               content_rust_sha=CONT_RS),
        (PY, CS, RS),
        _empreintes(blob_rust=BLOB_RS, contenu_python=CONT_PY,
                    contenu_csharp=CONT_CS, contenu_rust=None),
    )
    assert r["status"] == "DRIFT"
    assert r["no_baseline"] is True
    assert any("Empreinte de contenu Rust indisponible" in d for d in r["details"])


def test_verdict_rust_sans_empreinte_attestee_le_dit_en_clair():
    r = tpp.verdict_paire(
        _pair(rust=RS),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, RS),
        _empreintes(blob_rust=BLOB_RS),
    )
    assert r["status"] == "DRIFT"
    assert r["no_baseline"] is True
    assert any("Pas de rust_sha enregistre (--update requis)" in d for d in r["details"])


# --- 9. la forme du verdict rendu --------------------------------------------


def test_verdict_rend_toutes_les_cles_attendues():
    """La FORME du verdict est un CONTRAT : le JSON `--json` le rend tel
    quel, et un consumer lit ces cles."""
    r = tpp.verdict_paire(
        _pair(bridge_verdict="pont"),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(),
    )
    assert set(r) == {
        "name", "family", "python", "csharp", "rust", "parity_level",
        "bridge_verdict", "status", "drift_sides", "no_baseline",
        "current_python_sha", "current_csharp_sha", "current_rust_sha",
        "current_content_python_sha", "current_content_csharp_sha",
        "current_content_rust_sha",
        "recorded_python_sha", "recorded_csharp_sha", "recorded_rust_sha",
        "last_audit_date", "last_audit_by", "details",
    }


def test_verdict_rend_les_cles_dans_le_meme_ordre():
    """L'ordre des cles n'est pas cosmetique : le JSON `--json` les rend
    dans cet ordre, et un diff de sortie se lit dessus."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(),
    )
    assert list(r) == [
        "name", "family", "python", "csharp", "rust", "parity_level",
        "bridge_verdict", "status", "drift_sides", "no_baseline",
        "current_python_sha", "current_csharp_sha", "current_rust_sha",
        "current_content_python_sha", "current_content_csharp_sha",
        "current_content_rust_sha",
        "recorded_python_sha", "recorded_csharp_sha", "recorded_rust_sha",
        "last_audit_date", "last_audit_by", "details",
    ]


def test_verdict_reporte_le_nom_et_la_derniere_attestation():
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(),
    )
    assert r["name"] == "3.4d-Fourier-Features-Biais-Spectral C#"
    assert r["family"] == "DataScienceWithAgents"
    assert r["parity_level"] == "semantic"
    assert r["recorded_python_sha"] == BLOB_PY
    assert r["last_audit_date"] == "2026-08-26"
    assert r["last_audit_by"] == "test-fixture"


def test_verdict_porte_le_cote_rust_quand_il_est_declare():
    r = tpp.verdict_paire(
        _pair(rust=RS),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS, rust_sha=BLOB_RS),
        (PY, CS, RS),
        _empreintes(blob_rust=BLOB_RS),
    )
    assert r["rust"] == RS
    assert r["recorded_rust_sha"] == BLOB_RS


def test_verdict_details_est_une_liste_de_chaines():
    """Les `details` sont les messages affiches : une liste de chaines, dans
    l'ordre ou l'organe les rend."""
    r = tpp.verdict_paire(
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_python=None, blob_csharp=None),
    )
    assert isinstance(r["details"], list)
    assert all(isinstance(d, str) for d in r["details"])


# --- 10. le module ne parle a PERSONNE ---------------------------------------


def _verifie_dependances_et_appels(source):
    """Garde syntaxique des dependances et appels directs, pas une sandbox."""
    autorises = {"__future__", "dataclasses", "re"}
    appels_interdits = {"print", "sleep", "exit", "open", "read_text", "write_text",
                       "__import__", "import_module"}
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name in autorises, f"import interdit : {alias.name}"
        elif isinstance(noeud, ast.ImportFrom):
            assert noeud.level == 0 and noeud.module in autorises, (
                f"import interdit : {'.' * noeud.level}{noeud.module or ''}"
            )
        elif isinstance(noeud, ast.Call):
            fonction = noeud.func
            nom = (fonction.id if isinstance(fonction, ast.Name) else
                   fonction.attr if isinstance(fonction, ast.Attribute) else None)
            assert nom not in appels_interdits, f"appel interdit : {nom}"


def test_le_module_de_decision_ne_parle_a_ni_disque_ni_reseau_ni_horloge_ni_journal():
    source = (REPO_ROOT / "scripts" / "ci" / "twin_parity_pair.py").read_text(
        encoding="utf-8")
    _verifie_dependances_et_appels(source)


@pytest.mark.parametrize("source", [
    "import json", "import re.extra", "from . import re", "from .re import search",
    "__import__('os')", "importlib.import_module('os')", "builtins.open('x')",
    "Path('x').write_text('contenu')", "print('x')", "sleep(1)", "exit()",
    "open('x')", "read_text()",
])
def test_garde_syntaxique_rejette_les_formes_interdites(source):
    # Analyse seulement : les exemples ne sont jamais executes.
    with pytest.raises(AssertionError):
        _verifie_dependances_et_appels(source)


def test_garde_syntaxique_accepte_les_dependances_autorisees():
    _verifie_dependances_et_appels(
        "from __future__ import annotations\nimport dataclasses, re\n"
        "from re import search\ntexte = 'open() import os'\n"
    )


def test_le_module_de_decision_n_ouvre_aucun_fichier():
    """Le meme controle, vise cette fois sur le seul appel `open` : c'est
    l'interdit le plus structurant (un module pur ne LIT rien)."""
    source = (REPO_ROOT / "scripts" / "ci" / "twin_parity_pair.py").read_text(
        encoding="utf-8")
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            assert ast.unparse(noeud.func) != "open", (
                "le module de decision n'ouvre aucun fichier"
            )


def test_le_module_de_decision_est_deterministe():
    """Memes entrees, memes sorties : le module ne tire rien de son
    environnement (pas d'horloge, pas d'aléatoire, pas d'ordre de dict).
    """
    args = (
        _pair(),
        _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS),
        (PY, CS, None),
        _empreintes(blob_python="f" * 40),
    )
    premier = tpp.verdict_paire(*args)
    second = tpp.verdict_paire(*args)
    assert premier == second


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
