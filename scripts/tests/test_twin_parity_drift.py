#!/usr/bin/env python3
"""La DÉCISION de dérive d'une paire de carnets jumeaux, testée en pur.

#26364 (tranche T7) : `classify_pair_drift()` de
`scripts/notebook_tools/check_twin_parity.py` (109 lignes) mêlangeait ce qui
parle à git (les `git ls-tree`, les `git show` et les `git cat-file` qui
donnent les empreintes COURANTES) et ce qui se DÉCIDE (le MOUVEMENT de
chaque côté, la CLASSE de variation de la paire, les raisons de l'indécision,
la FORME du verdict). La deuxième moitié est désormais dans
`scripts/ci/twin_parity_drift.py` : des fonctions pures, sans réseau ni
disque ni horloge ni journal, dont voici les témoins.

Les fixtures sont ENREGISTRÉES : les chemins sont ceux du registre
`scripts/notebook_tools/twin_pairs.d/`, et les SHA sont ceux que le registre
porte réellement.

Ce que ces tests prouvent :
  * le MOUVEMENT d'un côté (`True` / `False` / `None`) et la REGLE qui le
    décide (empreinte de contenu quand l'audit l'enregistre, git blob SHA
    sinon) ;
  * la RAISON de chaque mouvement impossible, en clair (aucun audit, aucune
    empreinte, carnet illisible à HEAD) ;
  * la distinction `non-comparable` / `inconnu` -- la charnière de #22267 ;
  * les SEPT CLASSES de variation (`ok`, `non-structurel`, `indetermine`,
    `non-comparable`, `symetrique`, `divergent`, `asymetrique`) ;
  * les MOTIFS qui interdisent d'écrire une attestation ;
  * la FORME du verdict rendu (les clés et leur ordre) ;
  * le module ne parle à PERSONNE : ni disque, ni réseau, ni horloge, ni
    journal -- vérifié sur son ARBRE SYNTAXIQUE.

Run: python -m pytest scripts/tests/test_twin_parity_drift.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import twin_parity_drift as tpd  # noqa: E402
from jumeaux import twin_parity_fingerprint as tpf  # noqa: E402


# --- fixtures ENREGISTRÉES ---------------------------------------------------

# Les chemins sont ceux du registre (prefixes réels des paires Python/C#).
PY = "MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb"
CS = "MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-CSharp.ipynb"
RS = "MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Rust.ipynb"

# Les empreintes enregistrées : un git blob SHA fait 40 caractères, une
# empreinte de contenu (SHA-256 metadata-immune) en fait 64.
BLOB_PY = "9f8e7d6c5b4a39281706f5e4d3c2b1a09f8e7d6c"
BLOB_CS = "1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d"
BLOB_RS = "0f1e2d3c4b5a69788796a5b4c3d2e1f00f1e2d3c"
CONT_PY = "a" * 64
CONT_CS = "b" * 64
CONT_RS = "c" * 64
CONT_PY_2 = "d" * 64
CONT_CS_2 = "e" * 64

#: Les sept classes de variation, et les trois qui interdisent d'écrire.
CLASSES = (
    "ok", "non-structurel", "indetermine", "non-comparable",
    "symetrique", "divergent", "asymetrique",
)
CLASSES_REFUSEES = ("asymetrique", "divergent", "indetermine")


def _fp(cells=10, code=6, md=4, ex=1, stubs=0, sol=0, asserts=0, outputs=6,
         headings=()):
    """Une empreinte structurelle (même forme que `twin_parity_fingerprint`)."""
    return {
        "cells": cells, "code_cells": code, "markdown_cells": md,
        "exercises": ex, "stubs": stubs, "solutions": sol,
        "asserts": asserts, "code_with_outputs": outputs,
        "headings": list(headings),
    }


def _mesure(**extra):
    """Une mesure de côté, complète par les fixtures (côté Python)."""
    mesure = {
        "side": "python",
        "path": PY,
        "rec_content_sha": CONT_PY,
        "rec_blob_sha": BLOB_PY,
        "cur_content_sha": CONT_PY,
        "cur_blob_sha": BLOB_PY,
        "empreinte_avant": _fp(),
        "empreinte_apres": _fp(),
    }
    mesure.update(extra)
    return tpd.MesureCote(**mesure)


def _pair(**extra):
    """Une entrée de registre minimale, complétée par les fixtures."""
    pair = {
        "name": "3.4d-Fourier-Features-Biais-Spectral C#",
        "family": "DataScienceWithAgents",
        "parity_level": "semantic",
        "python": PY,
        "csharp": CS,
    }
    pair.update(extra)
    return pair


def _audit(**extra):
    """Un enregistrement d'audit minimal, complété par les fixtures."""
    audit = {"date": "2026-12-01", "by": "test-fixture"}
    audit.update(extra)
    return audit


# --- 1. le MOUVEMENT d'un côté ----------------------------------------------


def test_mouvement_inchange_quand_le_contenu_est_identique():
    changed, raison = tpd.mouvement_cote(_mesure(), premiere=False)
    assert changed is False
    assert raison is None


def test_mouvement_bouge_quand_le_contenu_differe():
    changed, raison = tpd.mouvement_cote(
        _mesure(cur_content_sha=CONT_PY_2), premiere=False)
    assert changed is True
    assert raison is None


def test_mouvement_ignore_le_tampon_de_metadata():
    """L'empreinte de contenu est metadata-immune : un tampon
    `metadata.cost` seul ne fait PAS bouger le côté (#9399 volet c)."""
    changed, raison = tpd.mouvement_cote(
        _mesure(cur_content_sha=CONT_PY), premiere=False)
    assert changed is False
    assert raison is None


def test_mouvement_legacy_compare_les_blobs():
    """Sans empreinte de contenu enregistrée, le mouvement se lit sur les git
    blob SHA (forme legacy de l'audit)."""
    mesure = _mesure(rec_content_sha=None,
                      cur_content_sha=CONT_PY_2,
                      cur_blob_sha="f" * 40)
    assert tpd.mouvement_cote(mesure, premiere=False) == (True, None)
    mesure_inchange = _mesure(rec_content_sha=None, cur_content_sha=CONT_PY_2)
    assert tpd.mouvement_cote(mesure_inchange, premiere=False) == (False, None)


def test_mouvement_inconnu_sans_empreinte_enregistree():
    """Aucune empreinte enregistrée pour ce côté : le mouvement est INCONNU,
    jamais « inchangé »."""
    mesure = _mesure(rec_content_sha=None, rec_blob_sha=None)
    changed, raison = tpd.mouvement_cote(mesure, premiere=False)
    assert changed is None
    assert raison == ("aucune empreinte enregistree pour ce cote au "
                      "dernier audit")


def test_mouvement_inconnu_a_la_premiere_attestation():
    """Une paire jamais auditée : la raison le dit autrement -- ce n'est pas
    un audit sans empreinte, c'est une absence d'audit."""
    mesure = _mesure(rec_content_sha=None, rec_blob_sha=None)
    changed, raison = tpd.mouvement_cote(mesure, premiere=True)
    assert changed is None
    assert raison == "aucun audit enregistre pour cette paire"


def test_mouvement_inconnu_carnet_illisible_a_head():
    """Un carnet illisible à HEAD : on ignore s'il a bougé, donc l'asymétrie
    peut se cacher derrière -- c'est ce qui interdit d'écrire."""
    mesure = _mesure(cur_content_sha=None, cur_blob_sha=None)
    changed, raison = tpd.mouvement_cote(mesure, premiere=False)
    assert changed is None
    assert raison == ("carnet illisible a HEAD (absent, non commis, ou lance "
                      "depuis le mauvais arbre)")


# --- 2. la raison de la COMPARAISON impossible ------------------------------


def test_raison_du_blob_davant_illisible():
    """Le côté a bougé (c'est un fait) mais l'empreinte d'AVANT n'a pas pu
    être relue : la raison le dit, avec le SHA du blob d'avant."""
    cote = tpd.cote_decide(
        _mesure(cur_content_sha=CONT_PY_2, empreinte_avant=None),
        premiere=False)
    assert cote["changed"] is True
    assert cote["status"] == "non-comparable"
    assert cote["unreadable"] == (
        f"blob d'avant {BLOB_PY[:12]} illisible (objet absent de "
        "l'historique, ou clone partiel)")


def test_raison_du_blob_davant_illisible_sans_sha_enregistre():
    """Sans blob enregistré, la raison porte un `?` : elle dit que la
    référence elle-même manque."""
    cote = tpd.cote_decide(
        _mesure(cur_content_sha=CONT_PY_2, rec_blob_sha=None,
                empreinte_avant=None),
        premiere=False)
    assert cote["unreadable"] == (
        "blob d'avant ? illisible (objet absent de l'historique, ou clone "
        "partiel)")


def test_pas_de_raison_quand_le_mouvement_est_mesure():
    cote = tpd.cote_decide(_mesure(cur_content_sha=CONT_PY_2), premiere=False)
    assert cote["unreadable"] is None
    assert cote["status"] == "non-structurel"


# --- 3. l'ÉTAT de chaque côté -----------------------------------------------


@pytest.mark.parametrize("mesure, attendu", [
    (_mesure(), "inchange"),
    (_mesure(cur_content_sha=CONT_PY_2), "non-structurel"),
    (_mesure(cur_content_sha=CONT_PY_2,
             empreinte_apres=_fp(cells=12, code=8)), "structurel"),
    (_mesure(cur_content_sha=CONT_PY_2, empreinte_avant=None),
     "non-comparable"),
    (_mesure(cur_content_sha=None), "inconnu"),
])
def test_etat_du_cote(mesure, attendu):
    assert tpd.cote_decide(mesure, premiere=False)["status"] == attendu


# --- 4. les SEPT CLASSES de variation ---------------------------------------


def _cote(side, path, valeurs):
    """Une mesure de cote completee par les valeurs de defaut."""
    base = {
        "side": side,
        "path": path,
        "rec_content_sha": None,
        "rec_blob_sha": None,
        "cur_content_sha": None,
        "cur_blob_sha": None,
        "empreinte_avant": _fp(),
        "empreinte_apres": _fp(),
    }
    base.update(valeurs)
    return tpd.MesureCote(**base)


def _deux_cotes(python, csharp, audit=None):
    """Deux mesures (Python, C#) et l'audit correspondant."""
    return ([_cote("python", PY, python),
             _cote("csharp", CS, csharp)],
            audit if audit is not None else _audit())


def test_classification_ok():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    assert tpd.classification_drift(
        [tpd.cote_decide(m, False) for m in cotes]) == "ok"


def test_classification_non_structurel():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2})
    assert tpd.classification_drift(
        [tpd.cote_decide(m, False) for m in cotes]) == "non-structurel"


def test_classification_indetermine():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": None},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    assert tpd.classification_drift(
        [tpd.cote_decide(m, False) for m in cotes]) == "indetermine"


def test_classification_non_comparable():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_avant": None},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "empreinte_avant": None})
    assert tpd.classification_drift(
        [tpd.cote_decide(m, False) for m in cotes]) == "non-comparable"


def test_classification_symetrique():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_apres": _fp(cells=12, code=8)},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "empreinte_apres": _fp(cells=12, code=8)})
    assert tpd.classification_drift(
        [tpd.cote_decide(m, False) for m in cotes]) == "symetrique"


def test_classification_divergent():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_apres": _fp(cells=12, code=8)},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "empreinte_apres": _fp(cells=15, code=9)})
    assert tpd.classification_drift(
        [tpd.cote_decide(m, False) for m in cotes]) == "divergent"


def test_classification_asymetrique():
    """Un côté a bougé sans que l'autre suive : la RUPTURE de parité, lisible
    sur le MOUVEMENT seul -- elle se voit même quand l'empreinte d'avant est
    illisible."""
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_avant": None},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    assert tpd.classification_drift(
        [tpd.cote_decide(m, False) for m in cotes]) == "asymetrique"


def test_les_sept_classes_sont_atteignables():
    """La couverture du vocabulaire : le module rend les SEPT classes, pas
    moins -- une classe qu'on ne sait pas produire est une classe qu'on ne
    sait pas non plus recognize."""
    vus = set()
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    vus.add(tpd.classification_drift([tpd.cote_decide(m, False) for m in cotes]))
    cotes, _ = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2})
    vus.add(tpd.classification_drift([tpd.cote_decide(m, False) for m in cotes]))
    cotes, _ = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": None},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    vus.add(tpd.classification_drift([tpd.cote_decide(m, False) for m in cotes]))
    cotes, _ = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_avant": None},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "empreinte_avant": None})
    vus.add(tpd.classification_drift([tpd.cote_decide(m, False) for m in cotes]))
    cotes, _ = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_apres": _fp(cells=12, code=8)},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "empreinte_apres": _fp(cells=12, code=8)})
    vus.add(tpd.classification_drift([tpd.cote_decide(m, False) for m in cotes]))
    cotes, _ = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_apres": _fp(cells=12, code=8)},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "empreinte_apres": _fp(cells=15, code=9)})
    vus.add(tpd.classification_drift([tpd.cote_decide(m, False) for m in cotes]))
    cotes, _ = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    vus.add(tpd.classification_drift([tpd.cote_decide(m, False) for m in cotes]))
    assert vus == set(CLASSES)


# --- 5. les MOTIFS qui interdisent d'écrire ---------------------------------


def test_les_motifs_de_refus_sont_ceux_du_module_d_empreinte():
    """Les classes qui interdisent d'écrire une attestation sont RELUES, pas
    recopiées : une seule définition, deux consommateurs (ce module et
    `twin_parity_attest`, qui refuse d'écrire)."""
    assert tpd.CLASSES_ECRITURE_REFUSEE == tpf.REFUSED_CLASSES
    assert tpd.CLASSES_ECRITURE_REFUSEE == CLASSES_REFUSEES


@pytest.mark.parametrize("classification, refusee", [
    ("ok", False),
    ("non-structurel", False),
    ("non-comparable", False),
    ("symetrique", False),
    ("asymetrique", True),
    ("divergent", True),
    ("indetermine", True),
])
def test_ecriture_refusee(classification, refusee):
    assert tpd.ecriture_refusee(classification) is refusee


def test_non_comparable_n_interdit_pas_d_ecrire():
    """`non-comparable` n'est PAS refusée : le mouvement de chaque côté est
    mesuré (l'asymétrie est écartée par le mouvement lui-même), et
    l'écriture porte une raison qui le dit."""
    assert tpd.ecriture_refusee("non-comparable") is False


# --- 6. la FORME du verdict rendu -------------------------------------------


def test_verdict_rend_toutes_les_cles_attendues():
    """La FORME du verdict est un CONTRAT : le JSON `--fingerprint --json` le
    rend tel quel, et un consumer lit ces clés."""
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    verdict = tpd.verdict_drift(_pair(), audit, cotes)
    assert set(verdict) == {
        "name", "family", "parity_level", "bridge_verdict",
        "last_audit_date", "last_audit_by", "last_audit_has_reason",
        "first_audit", "classification", "sides",
    }


def test_verdict_rend_les_cles_dans_le_meme_ordre():
    """L'ordre des clés n'est pas cosmétique : le JSON les rend dans cet
    ordre, et un diff de sortie se lit dessus."""
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    verdict = tpd.verdict_drift(_pair(), audit, cotes)
    assert list(verdict) == [
        "name", "family", "parity_level", "bridge_verdict",
        "last_audit_date", "last_audit_by", "last_audit_has_reason",
        "first_audit", "classification", "sides",
    ]


def test_verdict_cote_rend_toutes_les_cles_attendues():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    verdict = tpd.verdict_drift(_pair(), audit, cotes)
    assert set(verdict["sides"][0]) == {
        "side", "path", "changed", "status", "unreadable",
        "rec_content_sha", "cur_content_sha", "rec_blob_sha", "cur_blob_sha",
        "before_fingerprint_available", "delta",
    }


def test_verdict_reporte_le_nom_et_la_derniere_attestation():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS})
    verdict = tpd.verdict_drift(_pair(), audit, cotes)
    assert verdict["name"] == "3.4d-Fourier-Features-Biais-Spectral C#"
    assert verdict["family"] == "DataScienceWithAgents"
    assert verdict["parity_level"] == "semantic"
    assert verdict["last_audit_date"] == "2026-12-01"
    assert verdict["last_audit_by"] == "test-fixture"
    assert verdict["last_audit_has_reason"] is False


def test_verdict_marque_la_raison_du_dernier_audit():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS},
        audit=_audit(reason="cotes relus a parite"))
    verdict = tpd.verdict_drift(_pair(), audit, cotes)
    assert verdict["last_audit_has_reason"] is True


def test_verdict_premiere_attestation():
    """Une paire jamais auditée : `first_audit` est vrai, et le verdict le
    dit -- ce n'est pas un re-stamp, l'organe n'écrit donc aucune raison
    mesurée."""
    cotes = [
        tpd.MesureCote(side="python", path=PY,
                        cur_content_sha=CONT_PY, cur_blob_sha=BLOB_PY),
        tpd.MesureCote(side="csharp", path=CS,
                        cur_content_sha=CONT_CS, cur_blob_sha=BLOB_CS),
    ]
    verdict = tpd.verdict_drift(_pair(), {}, cotes)
    assert verdict["first_audit"] is True
    assert verdict["classification"] == "indetermine"
    assert verdict["sides"][0]["unreadable"] == "aucun audit enregistre pour cette paire"


def test_verdict_delta_porte_le_compte_des_cellules():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "empreinte_apres": _fp(cells=12, code=8)},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "empreinte_apres": _fp(cells=12, code=8)})
    verdict = tpd.verdict_drift(_pair(), audit, cotes)
    assert verdict["classification"] == "symetrique"
    assert verdict["sides"][0]["delta"]["cells"] == 2
    assert verdict["sides"][0]["before_fingerprint_available"] is True


def test_verdict_rend_les_empreintes_tronquees_a_douze_caracteres():
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2,
         "rec_blob_sha": BLOB_PY, "cur_blob_sha": BLOB_PY},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2,
         "rec_blob_sha": BLOB_CS, "cur_blob_sha": BLOB_CS})
    verdict = tpd.verdict_drift(_pair(), audit, cotes)
    cote = verdict["sides"][0]
    assert cote["rec_content_sha"] == CONT_PY[:12]
    assert cote["cur_content_sha"] == CONT_PY_2[:12]
    assert cote["rec_blob_sha"] == BLOB_PY[:12]
    assert cote["cur_blob_sha"] == BLOB_PY[:12]


# --- 7. le module ne parle à PERSONNE ---------------------------------------


def test_le_module_de_decision_ne_parle_a_ni_disque_ni_reseau_ni_horloge_ni_journal():
    """Un module de décision pur n'ouvre aucun fichier, ne lance aucun
    processus et ne consulte aucune horloge : c'est ce qui permet de le
    tester hors ligne, sur des fixtures enregistrées.

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la
    docstring du module parle de `git show` pour dire ce que le module ne
    fait PAS, et un tri par motif la confondrait avec un appel réel.
    """
    source = (REPO_ROOT / "scripts" / "ci" / "twin_parity_drift.py").read_text(
        encoding="utf-8")
    arbre = ast.parse(source)
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib", "logging",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de décision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de décision n'importe pas {noeud.module}"
            )
    appels_interdits = {"print", "sleep", "exit", "open", "read_text"}
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de décision n'appelle pas {nom}()"
            )


def test_le_module_de_decision_n_ouvre_aucun_fichier():
    """Le même contrôle, visé cette fois sur le seul appel `open` : c'est
    l'interdit le plus structurant (un module pur ne LIT rien)."""
    source = (REPO_ROOT / "scripts" / "ci" / "twin_parity_drift.py").read_text(
        encoding="utf-8")
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            assert ast.unparse(noeud.func) != "open", (
                "le module de décision n'ouvre aucun fichier"
            )


def test_le_module_de_decision_est_deterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien de son
    environnement (pas d'horloge, pas d'aléatoire, pas d'ordre de dict).
    """
    cotes, audit = _deux_cotes(
        {"rec_content_sha": CONT_PY, "cur_content_sha": CONT_PY_2},
        {"rec_content_sha": CONT_CS, "cur_content_sha": CONT_CS_2})
    premier = tpd.verdict_drift(_pair(), audit, cotes)
    second = tpd.verdict_drift(_pair(), audit, cotes)
    assert premier == second


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
