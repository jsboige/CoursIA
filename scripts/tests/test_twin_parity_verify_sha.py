#!/usr/bin/env python3
"""La DECISION de la verification du SHA enregistre, testee en pur.

#26364 (tranche T7) : `verify_recorded_sha()` de
`scripts/notebook_tools/check_twin_parity.py` (165 lignes) melangeait ce qui
parle a git (les `git ls-tree` qui donnent les blob SHA, les `git show` qui
donnent l'empreinte de contenu, le `git rev-list` qui dit si le blob
ENATTESTE est encore joignable) et ce qui se DECIDE (le statut, la tolerance
metadata-only, la porte de la sonde, la forme des messages, la forme du
verdict). La deuxieme moitie est desormais dans
`scripts/ci/twin_parity_verify_sha.py` : des fonctions pures, sans reseau ni
disque ni horloge ni journal, dont voici les witnesses.

Les fixtures sont ENREGISTREES : les chemins sont ceux du registre
`scripts/notebook_tools/twin_pairs.d/`, et les SHA sont des empreintes de
forme reelle (40 caracteres pour un blob git, 64 pour une empreinte de
contenu).

Ce que ces tests prouvent :
  * le STATUT de la verification et sa FRONTIERE (`OK` / `MISMATCH` /
    `NO_AUDIT`) ;
  * la TOLERANCE metadata-only (#20228) : un blob qui a bouge sans que le
    contenu ait bouge n'est PAS un desaccord -- et un orphelin par squash
    reste un desaccord ;
  * la PORTE de la sonde de joignabilite : elle n'est posee que la ou elle
    peut apprendre quelque chose ;
  * la FORME des messages, dont les deux raisons d'une empreinte
    indisponible (absent de git / contenu illisible) ;
  * la MIGRATION PROGRESSIVE : un `content_*_sha` absent est saute, pas
    compare ;
  * la FORME du verdict rendu (les cles et leur ordre) ;
  * la COUTURE : l'organe rend exactement ce que le module rend ;
  * le module ne parle a PERSONNE : ni disque, ni reseau, ni horloge, ni
    journal -- verifie sur son ARBRE SYNTAXIQUE.

Run: python -m pytest scripts/tests/test_twin_parity_verify_sha.py
"""
from __future__ import annotations

import ast
import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

import twin_parity_verify_sha as tv  # noqa: E402

#: Les chemins sont ceux du registre (prefixes reels des paires Python/C#).
PY = "MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb"
CS = "MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-CSharp.ipynb"
RS = "MyIA.AI.Notebooks/ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Rust.ipynb"

#: Les empreintes enregistrees : un git blob SHA fait 40 caracteres, une
#: empreinte de contenu (SHA-256 metadata-immune) en fait 64.
BLOB_PY = "9f8e7d6c5b4a39281706f5e4d3c2b1a09f8e7d6c"
BLOB_CS = "1a2b3c4d5e6f708192a3b4c5d6e7f8091a2b3c4d"
BLOB_RS = "0f1e2d3c4b5a69788796a5b4c3d2e1f00f1e2d3c"
CONT_PY = "a" * 64
CONT_CS = "b" * 64
CONT_RS = "c" * 64

COTES = (PY, CS, None)
COTES_RS = (PY, CS, RS)


def _pair(**extra) -> dict:
    """Une entree de registre minimale, completee par les fixtures."""
    pair = {
        "name": "3.4d-Fourier-Features-Biais-Spectral C#",
        "family": "ML/DataScienceWithAgents/03-Deep-Learning",
        "python": PY,
        "csharp": CS,
        "parity_level": "semantic",
    }
    pair.update(extra)
    return pair


def _audit(**extra) -> dict:
    """Un enregistrement d'audit minimal, complete par les fixtures."""
    audit = {"date": "2026-12-11", "by": "test-fixture"}
    audit.update(extra)
    return audit


def _mesures(**extra) -> tv.Mesures:
    """Des mesures courantes, par defaut les blobs et le contenu du HEAD."""
    mesures = {
        "blob_python": BLOB_PY,
        "blob_csharp": BLOB_CS,
        "blob_rust": None,
        "contenu_python": CONT_PY,
        "contenu_csharp": CONT_CS,
        "contenu_rust": None,
    }
    mesures.update(extra)
    return tv.Mesures(**mesures)


def _ancetres(**extra) -> tv.Ancetres:
    """Des faits de joignabilite, par defaut aucune sonde posee."""
    ancetres = {"python": None, "csharp": None, "rust": None}
    ancetres.update(extra)
    return tv.Ancetres(**ancetres)


def _verdict(audit=None, cotes=COTES, mesures=None, ancetres=None) -> dict:
    """Le verdict rendu par le module pur, pour un audit et des mesures."""
    if audit is None:
        audit = _audit(
            python_sha=BLOB_PY, csharp_sha=BLOB_CS,
            content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
        )
    if mesures is None:
        mesures = _mesures()
    elif isinstance(mesures, dict):
        mesures = _mesures(**mesures)
    if ancetres is None:
        ancetres = _ancetres()
    elif isinstance(ancetres, dict):
        ancetres = _ancetres(**ancetres)
    return tv.verdict_sha_enregistre(
        _pair(),
        audit,
        cotes,
        mesures,
        ancetres,
    )


# --- 1. le module ne parle a PERSONNE ---------------------------------------


def _arbre_du_module() -> ast.Module:
    source = (REPO_ROOT / "scripts" / "ci" / "twin_parity_verify_sha.py").read_text(
        encoding="utf-8")
    return ast.parse(source)


def test_le_module_de_decision_ne_parle_a_ni_disque_ni_reseau_ni_horloge_ni_journal():
    """Un module de decision pur n'ouvre aucun fichier, ne lance aucun
    processus et ne consulte aucune horloge : c'est ce qui permet de le
    tester hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la
    docstring du module parle de `git show` pour dire ce que le module ne
    fait PAS, et un tri par motif la confondrait avec un appel reel.
    """
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib", "logging",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}"
            )
    appels_interdits = {"print", "sleep", "exit", "open", "read_text"}
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()"
            )


def test_le_module_de_decision_n_ouvre_aucun_fichier():
    """Le meme controle, vise cette fois sur le seul appel `open` : c'est
    l'interdit le plus structurant (un module pur ne LIT rien)."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            assert ast.unparse(noeud.func) != "open", (
                "le module de decision n'ouvre aucun fichier"
            )


def test_le_module_de_decision_est_deterministe():
    """Memes entrees, memes sorties : le module ne tire rien de son
    environnement (pas d'horloge, pas d'aléatoire, pas d'ordre de dict).
    """
    audit = _audit(
        python_sha=BLOB_PY, csharp_sha=BLOB_CS,
        content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
    )
    args = (_pair(), audit, COTES, _mesures(), _ancetres())
    premier = tv.verdict_sha_enregistre(*args)
    second = tv.verdict_sha_enregistre(*args)
    assert premier == second


def test_le_module_de_decision_ne_depend_pas_de_l_organe():
    """Le module ne se relit pas lui-meme : la fleche est a sens unique."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_twin_parity" not in alias.name, (
                    "le module de decision ne doit pas importer l'organe"
                )
        elif isinstance(noeud, ast.ImportFrom):
            assert "check_twin_parity" not in (noeud.module or ""), (
                "le module de decision ne doit pas importer l'organe"
            )


# --- 2. la porte de la sonde de joignabilite --------------------------------


def test_la_porte_est_fermee_sans_empreinte_de_contenu():
    """Une paire legacy (aucune content_*_sha) n'a RIEN a sonder : le
    contenu enregistre n'existe pas, la sonde n'apprendrait rien."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS)
    assert tv.porte_sonde_ancetre(audit, _mesures()) == (False, False, False)


def test_la_porte_est_ouverte_quand_le_contenu_egale_le_contenu_courant():
    """Le contenu enregistre egale le contenu courant : c'est le SEUL cas ou
    la sonde peut apprendre quelque chose (le blob a-t-il bouge ?)."""
    audit = _audit(
        python_sha=BLOB_PY, csharp_sha=BLOB_CS,
        content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
    )
    assert tv.porte_sonde_ancetre(audit, _mesures()) == (True, True, False)


def test_la_porte_est_fermee_quand_le_contenu_a_bouge():
    """Le contenu a bouge (fix de prose, re-execution) : ce n'est pas une derive
    de metadata, la sonde est inutile -- et elle coute un `git rev-list` sur
    tout l'historique."""
    audit = _audit(
        python_sha=BLOB_PY, csharp_sha=BLOB_CS,
        content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
    )
    mesures = _mesures(contenu_python="d" * 64)
    porte = tv.porte_sonde_ancetre(audit, mesures)
    assert porte[0] is False
    assert porte[1] is True


def test_la_porte_est_fermee_sans_blob_enregistre():
    """Le contenu est identique mais le blob n'est pas enregistre : la sonde
    n'a rien a interroger."""
    audit = _audit(content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    assert tv.porte_sonde_ancetre(audit, _mesures()) == (False, False, False)


def test_la_porte_couvre_le_cote_rust_quand_il_est_atteste():
    """Le cote rust optionnel (#27098) se sonde comme les autres, quand le
    registre porte son empreinte."""
    audit = _audit(
        python_sha=BLOB_PY, csharp_sha=BLOB_CS, rust_sha=BLOB_RS,
        content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
        content_rust_sha=CONT_RS,
    )
    mesures = _mesures(blob_rust=BLOB_RS, contenu_rust=CONT_RS)
    assert tv.porte_sonde_ancetre(audit, mesures) == (True, True, True)


# --- 3. le statut NO_AUDIT ---------------------------------------------------


def test_le_verdict_sans_audit_a_la_forme_du_contrat():
    """Une paire jamais attustee : trois cles, pas davantage. Le mode
    `--verify-recorded-sha` rend ces objets tels quels dans son JSON -- une
    cle de plus changerait la sortie."""
    verdict = tv.verdict_sans_audit(_pair())
    assert set(verdict) == {"name", "status", "mismatches"}
    assert verdict["status"] == "NO_AUDIT"
    assert verdict["mismatches"] == []
    assert verdict["name"] == "3.4d-Fourier-Features-Biais-Spectral C#"


def test_le_verdict_sans_audit_n_est_pas_un_desaccord():
    """NO_AUDIT n'est pas MISMATCH : c'est une absence de reference, pas un
    desaccord. Le gate --check ne doit pas rougir dessus."""
    assert tv.verdict_sans_audit(_pair())["status"] != "MISMATCH"


# --- 4. le statut OK --------------------------------------------------------


def test_le_verdict_est_ok_quand_tout_concorde():
    verdict = _verdict()
    assert verdict["status"] == "OK"
    assert verdict["mismatches"] == []
    assert verdict["metadata_only_sha"] == []


def test_le_verdict_ok_n_ignore_pas_le_cote_rust_non_declare():
    """Une paire sans cote rust : le registre porte ne porte pas d'empreinte
    rust, et c'est sans consequence."""
    verdict = _verdict(cotes=COTES)
    assert verdict["current_rust_sha"] is None
    assert verdict["recorded_rust_sha"] is None
    assert verdict["status"] == "OK"


# --- 5. les desaccords de blob SHA ------------------------------------------


def test_un_blob_python_divergent_est_un_desaccord():
    """Le blob enregistre ne correspond plus au blob courant : c'est le
    desaccord le plus direct, et le message dit les DEUX valeurs."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(blob_python="f" * 40)
    verdict = _verdict(audit=audit, mesures=mesures)
    assert verdict["status"] == "MISMATCH"
    assert verdict["mismatches"] == [
        f"python_sha: recorded={BLOB_PY[:12]} calculated={('f' * 40)[:12]}"
    ]


def test_un_blob_csharp_divergent_est_un_desaccord():
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(blob_csharp="e" * 40)
    verdict = _verdict(audit=audit, mesures=mesures)
    assert verdict["status"] == "MISMATCH"
    assert verdict["mismatches"] == [
        f"csharp_sha: recorded={BLOB_CS[:12]} calculated={('e' * 40)[:12]}"
    ]


def test_un_blob_rust_divergent_est_un_desaccord():
    """Le cote rust optionnel (#27098) : meme semantique que py/cs."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS, rust_sha=BLOB_RS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
                   content_rust_sha=CONT_RS)
    mesures = _mesures(blob_rust="f" * 40, contenu_rust=CONT_RS)
    verdict = _verdict(audit=audit, cotes=COTES_RS, mesures=mesures)
    lignes = {m.split(":", 1)[0]: m for m in verdict["mismatches"]}
    assert set(lignes) == {"rust_sha"}


# --- 6. les desaccords de contenu -------------------------------------------


def test_un_contenu_python_divergent_est_un_desaccord():
    """Le contenu a bouge : c'est une derive REELLE (fix de prose,
    re-execution), jamais une derive de metadata."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(contenu_python="d" * 64)
    verdict = _verdict(audit=audit, mesures=mesures)
    assert verdict["status"] == "MISMATCH"
    assert verdict["mismatches"] == [
        f"content_python_sha: recorded={CONT_PY[:12]} "
        f"calculated={('d' * 64)[:12]}"
    ]


def test_un_contenu_csharp_divergent_est_un_desaccord():
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(contenu_csharp="d" * 64)
    verdict = _verdict(audit=audit, mesures=mesures)
    assert verdict["status"] == "MISMATCH"
    assert len(verdict["mismatches"]) == 1
    assert verdict["mismatches"][0].startswith("content_csharp_sha:")


def test_un_contenu_rust_divergent_est_un_desaccord():
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS, rust_sha=BLOB_RS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
                   content_rust_sha=CONT_RS)
    mesures = _mesures(blob_rust=BLOB_RS, contenu_rust="d" * 64)
    verdict = _verdict(audit=audit, cotes=COTES_RS, mesures=mesures)
    lignes = {m.split(":", 1)[0]: m for m in verdict["mismatches"]}
    assert set(lignes) == {"content_rust_sha"}


# --- 7. la tolerance metadata-only (#20228) ---------------------------------


def test_le_drift_metadata_only_n_est_pas_un_desaccord():
    """Le blob a bouge sans que le contenu ait bouge (tampon `nb["metadata"]`
    pose ou retire) : le design exige que ce cas NE fasse PAS rougir le gate
    (#9399 critere 2 -- faux positifs Sudoku-08/14 BDD du 2026-08-04)."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(blob_python="f" * 40)
    ancetres = _ancetres(python=True)
    verdict = _verdict(audit=audit, mesures=mesures, ancetres=ancetres)
    assert verdict["status"] == "OK"
    assert verdict["mismatches"] == []
    assert verdict["metadata_only_sha"] == ["python_sha"]


def test_le_drift_metadata_only_exige_que_le_blob_soit_joignable():
    """Un orphelin par squash (#11919) a le MEME contenu mais un blob qui
    n'est plus joignable : ce n'est PAS une derive de metadata, c'est un
    desaccord a rebaseline."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(blob_python="f" * 40)
    verdict = _verdict(audit=audit, mesures=mesures,
                       ancetres=_ancetres(python=False))
    assert verdict["status"] == "MISMATCH"
    assert verdict["metadata_only_sha"] == []
    assert len(verdict["mismatches"]) == 1


def test_le_drift_metadata_only_ne_s_attribue_pas_si_la_sonde_n_est_pas_posee():
    """La sonde n'a pas ete posee (la porte etait fermee) : le fait est
    INCONNU, il ne vaut pas « joignable » -- le desaccord reste un desaccord."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(blob_python="f" * 40)
    verdict = _verdict(audit=audit, mesures=mesures,
                       ancetres=_ancetres(python=None))
    assert verdict["status"] == "MISMATCH"
    assert verdict["metadata_only_sha"] == []


def test_le_drift_metadata_only_du_cote_rust_est_trace():
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS, rust_sha=BLOB_RS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS,
                   content_rust_sha=CONT_RS)
    mesures = _mesures(contenu_rust=CONT_RS, blob_rust="e" * 40)
    verdict = _verdict(audit=audit, cotes=COTES_RS, mesures=mesures,
                       ancetres=_ancetres(rust=True))
    assert verdict["status"] == "OK"
    assert verdict["metadata_only_sha"] == ["rust_sha"]


# --- 8. les deux raisons d'une empreinte indisponible ------------------------


def test_un_carnet_absent_de_git_est_dit_absent_de_git():
    """Le carnet n'est plus dans git : le diagnostic doit le dire, et il ne
    doit pas lever TypeError en formatant un None (#28276)."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(blob_python=None, contenu_python=None)
    verdict = _verdict(audit=audit, mesures=mesures)
    lignes = {m.split(":", 1)[0]: m for m in verdict["mismatches"]}
    assert set(lignes) == {"python_sha", "content_python_sha"}
    for ligne in lignes.values():
        assert "absent de git" in ligne


def test_un_carnet_present_mais_illisible_est_dit_illisible():
    """Le carnet est dans git mais n'est plus un notebook : c'est le CONTENU
    qui manque, pas le blob. Les deux indisponibilites n'appellent pas le meme
    geste (restaurer un chemin, ou re-executer un carnet)."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS,
                   content_python_sha=CONT_PY, content_csharp_sha=CONT_CS)
    mesures = _mesures(blob_python="f" * 40, contenu_python=None)
    verdict = _verdict(audit=audit, mesures=mesures)
    lignes = {m.split(":", 1)[0]: m for m in verdict["mismatches"]}
    assert "absent de git" not in lignes["content_python_sha"]
    assert "illisible" in lignes["content_python_sha"]


def test_une_empreinte_indisponible_ne_leve_pas():
    """Toutes les empreintes a None : le verdict se rend quand meme (le
    mode --verify-recorded-sha evalue TOUTES les paires d'une liste en
    comprehension : une seule qui leve fait tomber le mode entier)."""
    mesures = _mesures(blob_python=None, blob_csharp=None,
                       contenu_python=None, contenu_csharp=None)
    verdict = _verdict(mesures=mesures)
    assert verdict["status"] == "MISMATCH"
    assert verdict["current_python_sha"] is None


# --- 9. la migration progressive (#9399 volet c) -----------------------------


def test_un_contenu_non_enregistre_est_saute():
    """Une paire legacy (pas de content_*_sha) : on ne compare pas ce qu'on
    ne peut pas comparer -- sinon un faux positif de masse (doctrine
    rename-aware #9473)."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS)
    verdict = _verdict(audit=audit)
    assert verdict["status"] == "OK"
    assert verdict["mismatches"] == []


def test_un_contenu_non_enregistre_et_un_blob_divergent_reste_un_desaccord():
    """Le contenu non enregistre est saute, mais le blob divergent reste un
    desaccord : le saut porte sur le contenu, pas sur tout."""
    audit = _audit(python_sha=BLOB_PY, csharp_sha=BLOB_CS)
    mesures = _mesures(blob_python="f" * 40)
    verdict = _verdict(audit=audit, mesures=mesures)
    assert verdict["status"] == "MISMATCH"
    assert len(verdict["mismatches"]) == 1
    assert verdict["mismatches"][0].startswith("python_sha:")


# --- 10. la forme du verdict rendu ------------------------------------------


def test_le_verdict_rend_toutes_les_cles_attendues():
    """La FORME du verdict est un CONTRAT : le JSON `--json` le rend tel
    quel, et un consumer lit ces cles."""
    assert set(_verdict()) == {
        "name", "family", "parity_level", "status", "mismatches",
        "metadata_only_sha", "current_python_sha", "current_csharp_sha",
        "current_rust_sha", "current_content_python_sha",
        "current_content_csharp_sha", "current_content_rust_sha",
        "recorded_python_sha", "recorded_csharp_sha", "recorded_rust_sha",
        "recorded_content_python_sha", "recorded_content_csharp_sha",
        "recorded_content_rust_sha",
    }


def test_le_verdict_rend_les_cles_dans_le_meme_ordre():
    """L'ordre des cles n'est pas cosmetique : le JSON `--json` les rend
    dans cet ordre, et un diff de sortie se lit dessus."""
    assert list(_verdict()) == [
        "name", "family", "parity_level", "status", "mismatches",
        "metadata_only_sha", "current_python_sha", "current_csharp_sha",
        "current_rust_sha", "current_content_python_sha",
        "current_content_csharp_sha", "current_content_rust_sha",
        "recorded_python_sha", "recorded_csharp_sha", "recorded_rust_sha",
        "recorded_content_python_sha", "recorded_content_csharp_sha",
        "recorded_content_rust_sha",
    ]


def test_le_verdict_reporte_le_nom_et_la_derniere_attestation():
    verdict = _verdict()
    assert verdict["name"] == "3.4d-Fourier-Features-Biais-Spectral C#"
    assert verdict["family"] == "ML/DataScienceWithAgents/03-Deep-Learning"
    assert verdict["parity_level"] == "semantic"
    assert verdict["recorded_python_sha"] == BLOB_PY
    assert verdict["current_python_sha"] == BLOB_PY
    assert verdict["recorded_content_python_sha"] == CONT_PY
    assert verdict["current_content_python_sha"] == CONT_PY


def test_le_verdict_mismatches_est_une_liste_de_chaines():
    """Les `mismatches` sont les messages affiches : une liste de chaines,
    dans l'ordre ou l'organe les rend."""
    verdict = _verdict(mesures={"blob_python": "f" * 40})
    assert isinstance(verdict["mismatches"], list)
    assert all(isinstance(m, str) for m in verdict["mismatches"])


def test_le_verdict_tranche_le_prefixe_des_empreintes():
    """Le message porte un prefixe d'empreinte, pas le SHA complet (40 ou 64
    caracteres noieraient la sortie)."""
    verdict = _verdict(mesures={"blob_python": "f" * 40})
    message = verdict["mismatches"][0]
    assert f"recorded={BLOB_PY[:12]}" in message
    assert BLOB_PY not in message


# --- 11. la couture : l'organe rend ce que le module rend --------------------


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["git", "-c", "user.name=test", "-c", "user.email=test@example.com",
         *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=str(repo), check=True,
    )


_MINIMAL_NB = '{"cells": [], "metadata": {}, "nbformat": 4, "nbformat_minor": 5}'


def _make_repo(tmp_path: Path, files: dict[str, str]) -> Path:
    repo = tmp_path / "mini_repo"
    repo.mkdir()
    _git(repo, "init", "-q")
    for rel, content in files.items():
        f = repo / rel
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(content, encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "fixture")
    return repo


def test_l_organe_rend_exactement_le_verdict_du_module(tmp_path):
    """La COUTURE : l'organe mesure, le module decide, et l'organe rend
    l'objet du module sans le retoucher. Un ecart ici serait un ecart de
    CONTRAT (le JSON `--json` est consomme tel quel)."""
    import check_twin_parity as ctp

    repo = _make_repo(tmp_path, {
        "nb/py-10.ipynb": _MINIMAL_NB,
        "nb/cs-10.ipynb": _MINIMAL_NB,
    })
    pair = {
        "name": "P-10", "family": "Fixture",
        "python": "nb/py-10.ipynb", "csharp": "nb/cs-10.ipynb",
        "parity_level": "surface",
    }
    audit, _, _ = ctp.update_pair(repo, pair, by="t")
    pair["last_audit"] = audit

    rendu = ctp.verify_recorded_sha(repo, pair)

    # Le module pur, nourri des MEMES mesures, rend le MEME verdict.
    py, cs, ru = ctp.twin_parity_base.cotes_declarees(pair)
    mesures = tv.Mesures(
        blob_python=ctp._git_blob_sha(repo, py),
        blob_csharp=ctp._git_blob_sha(repo, cs),
        blob_rust=None,
        contenu_python=ctp._content_sha(repo, py),
        contenu_csharp=ctp._content_sha(repo, cs),
        contenu_rust=None,
    )
    expected = tv.verdict_sha_enregistre(
        pair, audit, (py, cs, ru), mesures, tv.Ancetres())
    assert rendu == expected
    assert rendu["status"] == "OK"


def test_l_organe_ne_measure_pas_une_paire_sans_attestation(tmp_path):
    """Une paire jamais attustee : le verdict NO_AUDIT est rendu SANS
    mesurer quoi que ce soit (pas un `git show` pour comparer a rien)."""
    import check_twin_parity as ctp

    repo = _make_repo(tmp_path, {
        "nb/py-10.ipynb": _MINIMAL_NB,
        "nb/cs-10.ipynb": _MINIMAL_NB,
    })
    pair = {
        "name": "P-10", "family": "Fixture",
        "python": "nb/py-10.ipynb", "csharp": "nb/cs-10.ipynb",
        "parity_level": "surface",
    }
    rendu = ctp.verify_recorded_sha(repo, pair)
    assert rendu["status"] == "NO_AUDIT"
    assert rendu == tv.verdict_sans_audit(pair)


def test_l_organe_pose_la_sonde_de_joignabilite_seulement_ou_elle_porte(tmp_path):
    """La PORTE est une decision du module pur : l'organe ne pose la sonde
    (un `git rev-list --objects` sur tout l'historique) que la ou elle peut
    apprendre quelque chose."""
    import check_twin_parity as ctp

    repo = _make_repo(tmp_path, {
        "nb/py-10.ipynb": _MINIMAL_NB,
        "nb/cs-10.ipynb": _MINIMAL_NB,
    })
    pair = {
        "name": "P-10", "family": "Fixture",
        "python": "nb/py-10.ipynb", "csharp": "nb/cs-10.ipynb",
        "parity_level": "surface",
    }
    audit, _, _ = ctp.update_pair(repo, pair, by="t")
    pair["last_audit"] = audit

    poses: list[str] = []
    reel = ctp._blob_ancestor_in

    def espion(repo_root, blob_sha, ref="HEAD", rel_path=None):
        poses.append(blob_sha)
        return reel(repo_root, blob_sha, ref, rel_path=rel_path)

    ctp._blob_ancestor_in = espion
    try:
        ctp.verify_recorded_sha(repo, pair)
    finally:
        ctp._blob_ancestor_in = reel

    # Le contenu enregistre egale le contenu courant : la porte est ouverte,
    # et la sonde porte sur le blob ENATTESTE.
    assert len(poses) == 2
    assert audit["python_sha"] in poses
    assert audit["csharp_sha"] in poses


def test_l_organe_ne_pose_la_sonde_pour_une_paire_legacy(tmp_path):
    """Paire legacy (aucune content_*_sha) : la porte est fermee, la sonde
    n'est pas posee -- un `git rev-list` de moins sur l'historique entier."""
    import check_twin_parity as ctp

    repo = _make_repo(tmp_path, {
        "nb/py-10.ipynb": _MINIMAL_NB,
        "nb/cs-10.ipynb": _MINIMAL_NB,
    })
    pair = {
        "name": "P-10", "family": "Fixture",
        "python": "nb/py-10.ipynb", "csharp": "nb/cs-10.ipynb",
        "parity_level": "surface",
        "last_audit": {"date": "2026-12-11", "by": "t",
                       "python_sha": ctp._git_blob_sha(repo, "nb/py-10.ipynb"),
                       "csharp_sha": ctp._git_blob_sha(repo, "nb/cs-10.ipynb")},
    }
    poses: list[str] = []
    reel = ctp._blob_ancestor_in

    def espion(repo_root, blob_sha, ref="HEAD", rel_path=None):
        poses.append(blob_sha)
        return reel(repo_root, blob_sha, ref, rel_path=rel_path)

    ctp._blob_ancestor_in = espion
    try:
        verdict = ctp.verify_recorded_sha(repo, pair)
    finally:
        ctp._blob_ancestor_in = reel

    assert poses == []
    assert verdict["status"] == "OK"


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
