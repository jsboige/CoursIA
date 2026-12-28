#!/usr/bin/env python3
"""Tests unitaires du module PUR de RÉSOLUTION du `runs-on` (#26364, T7).

La RÉSOLUTION d'un `runs-on` est une fonction pure : elle reçoit une valeur
déjà lue (une chaîne, une liste, un mapping, ou None) et rend une structure.
Ce fichier teste ce contrat, cas par cas, sur les CINQ fonctions sorties de
l'organe `scripts/ci/check_self_hosted_runner_policy.py` :

* `_runner_selection` -- la sélection STATIQUE (scalaire, liste, matrice) ;
* `_split_top_level` -- la découpe de l'expression, hors guillemets et au
  niveau des parenthèses nul ;
* `_starts_with_accepted_guard` -- la garde même-dépôt en tête de condition ;
* `_hybrid_runs_on` -- la FORME HYBRIDE auditée (une jambe + un repli) ;
* `_chain_runs_on` -- la FORME CHAÎNÉE auditée (deux jambes + un repli).

Le fichier vérifie aussi la FRONTIÈRE du module sur son ARBRE SYNTAXTIQUE
(aucun import d'I/O, de réseau ou d'horloge, aucun appel d'I/O, aucun import
de l'organe) -- avec un TÉMOIN NÉGATIF qui prouve que le détecteur mord --
et la DÉLÉGATION de l'organe (les cinq noms et le vocabulaire viennent du
module, pas d'une copie).

Run : python -m pytest scripts/tests/test_self_hosted_runs_on.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import check_self_hosted_runner_policy as policy  # noqa: E402
import self_hosted_runs_on as resolution  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]
MODULE_PUR = CI_DIR / "self_hosted_runs_on.py"
ORGANE = CI_DIR / "check_self_hosted_runner_policy.py"

#: La marque d'une expression GitHub Actions.
DOLLAR = chr(36)

#: Les gardes énumérées, relues telles quelles.
SAME = "github.event.pull_request.head.repo.full_name == github.repository"
UNIVERSEL = (
    "github.event.pull_request.head.repo.full_name == null "
    "|| github.event.pull_request.head.repo.full_name == github.repository"
)
DEBORDEMENT = SAME + " && vars.CI_OVERFLOW_LOCAL == 'true'"
LOURDE = SAME + " && vars.CI_HEAVY_PERSISTENT == 'true'"
POUSSE = "github.event_name == 'push'"
LOT = (
    "github.event_name == 'workflow_dispatch' "
    "&& startsWith(github.ref, 'refs/heads/lot/')"
)

#: Les jeux de labels, en JSON, tels que le workflow les ecrit.
WAITER = '["self-hosted","coursia-waiter"]'
LINUX = '["self-hosted","coursia-ephemeral","coursia-linux"]'
MAIN = '["self-hosted","coursia-main","coursia-linux"]'
LOURDE_L = '["self-hosted","coursia-persistent","coursia-linux"]'
POOL_PR = '["self-hosted","coursia-ephemeral","coursia-linux"]'


def _hybride(garde: str, labels: str, repli: str = "'ubuntu-latest'") -> str:
    return (DOLLAR + "{{ (" + garde + ") && fromJSON('" + labels + "') || "
            + repli + " }}")


def _chaine(*morceaux: str) -> str:
    return DOLLAR + "{{ " + " || ".join(morceaux) + " }}"


def _jambe(garde: str, labels: str) -> str:
    return "(" + garde + ") && fromJSON('" + labels + "')"


# ---------------------------------------------------------------------------
# 1. la sélection STATIQUE : _runner_selection
# ---------------------------------------------------------------------------


def test_un_runs_on_heberge_est_refuse():
    assert resolution._runner_selection("ubuntu-latest") == (
        False, None, {"ubuntu-latest"}, None)


def test_un_runs_on_auto_heberge_est_admis():
    assert resolution._runner_selection("self-hosted") == (
        True, None, {"self-hosted"}, None)


def test_la_casse_du_label_est_normalisee():
    est_local, groupe, labels, erreur = resolution._runner_selection("Ubuntu-Latest")
    assert (est_local, groupe, erreur) == (False, None, None)
    assert labels == {"ubuntu-latest"}


def test_une_liste_hebergee_entiere_est_refusee():
    assert resolution._runner_selection(["ubuntu-latest", "ubuntu-24.04"]) == (
        False, None, {"ubuntu-latest", "ubuntu-24.04"}, None)


def test_une_liste_qui_contient_un_label_autonome_est_auto_hebergee():
    est_local, groupe, labels, erreur = resolution._runner_selection(
        ["ubuntu-latest", "coursia-linux"])
    assert (est_local, groupe, erreur) == (True, None, None)
    assert labels == {"ubuntu-latest", "coursia-linux"}


def test_une_liste_vide_est_une_erreur_nommee():
    assert resolution._runner_selection([]) == (
        False, None, set(), "runs-on list must contain labels")


def test_une_liste_qui_mele_texte_et_autre_est_une_erreur_nommee():
    assert resolution._runner_selection(["a", 1]) == (
        False, None, set(), "runs-on list must contain labels")


def test_un_groupe_de_runner_est_auto_heberge_par_defaut():
    assert resolution._runner_selection({"group": "paris"}) == (
        True, "paris", set(), None)


def test_un_mapping_avec_un_seul_label_est_auto_heberge():
    assert resolution._runner_selection({"labels": "coursia-linux"}) == (
        True, None, {"coursia-linux"}, None)


def test_un_mapping_groupe_et_labels_rend_les_deux():
    est_local, groupe, labels, erreur = resolution._runner_selection(
        {"group": "paris", "labels": ["coursia-linux"]})
    assert (est_local, groupe, labels, erreur) == (
        True, "paris", {"coursia-linux"}, None)


def test_un_groupe_avec_des_labels_vides_reste_admis():
    assert resolution._runner_selection({"group": "paris", "labels": []}) == (
        True, "paris", set(), None)


def test_un_mapping_sans_groupe_ni_labels_est_une_erreur_nommee():
    assert resolution._runner_selection({}) == (
        False, None, set(), "runs-on mapping needs group or labels")


def test_un_groupe_qui_n_est_pas_une_chaine_est_une_erreur_nommee():
    assert resolution._runner_selection({"group": 7}) == (
        False, None, set(), "runner group must be a string")


def test_des_labels_qui_ne_sont_pas_une_chaine_ni_une_liste_sont_une_erreur():
    assert resolution._runner_selection({"labels": 7}) == (
        False, None, set(), "runner labels must be a string or list")


def test_une_liste_de_labels_vide_sans_groupe_est_une_erreur_nommee():
    assert resolution._runner_selection({"labels": []}) == (
        False, None, set(), "runner labels must be a string or list")


def test_un_type_non_supporte_est_une_erreur_nommee():
    assert resolution._runner_selection(None) == (
        False, None, set(), "runs-on has an unsupported type")
    assert resolution._runner_selection(42) == (
        False, None, set(), "runs-on has an unsupported type")


# ---------------------------------------------------------------------------
# 2. la découpe de l'expression : _split_top_level
# ---------------------------------------------------------------------------


def test_la_decoupe_separe_au_niveau_de_surface():
    assert resolution._split_top_level("a || b || c", "||") == [
        "a ", " b ", " c"]


def test_la_decoupe_ignore_le_separateur_entre_parentheses():
    assert resolution._split_top_level("(a || b) || c", "||") == [
        "(a || b) ", " c"]


def test_la_decoupe_ignore_le_separateur_dans_les_guillemets():
    assert resolution._split_top_level("a '||' b", "||") == ["a '||' b"]


def test_la_decoupe_ignore_le_separateur_dans_les_guillemets_doubles():
    assert resolution._split_top_level('a || "b || c" || d', "||") == [
        "a ", ' "b || c" ', " d"]


def test_une_parenthese_fermee_en_trop_renvoie_none():
    assert resolution._split_top_level("a) || b", "||") is None


def test_un_guillemet_ouvert_renvoie_none():
    assert resolution._split_top_level("a 'b || c", "||") is None


def test_un_separateur_absent_renvoie_un_seul_morceau():
    assert resolution._split_top_level("abc", "||") == ["abc"]


# ---------------------------------------------------------------------------
# 3. la garde en tête de condition : _starts_with_accepted_guard
# ---------------------------------------------------------------------------


def test_la_garde_meme_depot_directe_est_admise():
    assert resolution._starts_with_accepted_guard(SAME) is True


def test_la_garde_universelle_directe_est_admise():
    assert resolution._starts_with_accepted_guard(UNIVERSEL) is True


def test_la_garde_meme_depot_parenthesee_est_admise():
    assert resolution._starts_with_accepted_guard("(" + SAME + ")") is True


def test_la_garde_universelle_parenthesee_est_admise():
    assert resolution._starts_with_accepted_guard("(" + UNIVERSEL + ")") is True


def test_la_garde_suivie_d_un_predicat_de_selection_est_admise():
    assert resolution._starts_with_accepted_guard(
        SAME + " && github.event_name == 'pull_request'") is True


def test_la_garde_suivie_d_un_dislributif_est_refusee():
    """Le `||` laisse la garde tomber : la condition doit être refusée."""
    assert resolution._starts_with_accepted_guard(SAME + " || always()") is False


def test_la_garde_universelle_nue_suivie_d_un_dislributif_est_refusee():
    assert resolution._starts_with_accepted_guard(UNIVERSEL + " || always()") is False


def test_une_condition_vide_est_refusee():
    assert resolution._starts_with_accepted_guard("") is False


def test_une_condition_qui_ne_commence_pas_par_une_garde_est_refusee():
    assert resolution._starts_with_accepted_guard("github.event_name == 'push'") is False


# ---------------------------------------------------------------------------
# 4. la forme HYBRIDE auditée : _hybrid_runs_on
# ---------------------------------------------------------------------------


def test_la_forme_hybride_waiter_est_auditee():
    rendu = resolution._hybrid_runs_on(_hybride(SAME, WAITER))
    assert rendu is not None
    assert rendu["labels"] == {"self-hosted", "coursia-waiter"}
    assert rendu["guard"] == SAME
    assert rendu["fallback_labels"] is None
    assert rendu["fallback_self_hosted"] is False


def test_la_forme_hybride_linux_est_auditee():
    rendu = resolution._hybrid_runs_on(_hybride(SAME, LINUX))
    assert rendu is not None
    assert rendu["labels"] == {"self-hosted", "coursia-ephemeral", "coursia-linux"}


def test_la_forme_hybride_de_debordement_est_auditee():
    rendu = resolution._hybrid_runs_on(_hybride(DEBORDEMENT, LINUX))
    assert rendu is not None
    assert rendu["guard"] == DEBORDEMENT
    assert rendu["labels"] == {"self-hosted", "coursia-ephemeral", "coursia-linux"}


def test_la_forme_push_du_slot_reserve_est_auditee_avec_son_repli_pr():
    rendu = resolution._hybrid_runs_on(
        _hybride(POUSSE, MAIN, repli="fromJSON('" + POOL_PR + "')"))
    assert rendu is not None
    assert rendu["labels"] == {"self-hosted", "coursia-main", "coursia-linux"}
    assert rendu["fallback_labels"] == {
        "self-hosted", "coursia-ephemeral", "coursia-linux"}
    assert rendu["fallback_self_hosted"] is True


def test_le_repli_heberge_pinne_est_admis():
    rendu = resolution._hybrid_runs_on(
        _hybride(SAME, LINUX, repli="'ubuntu-24.04'"))
    assert rendu is not None
    assert rendu["fallback_labels"] is None


def test_un_repli_heberge_non_enumere_est_refuse():
    assert resolution._hybrid_runs_on(
        _hybride(SAME, LINUX, repli="'windows-latest'")) is None


def test_un_jeu_de_labels_hors_enumeration_est_refuse():
    assert resolution._hybrid_runs_on(_hybride(SAME, MAIN)) is None


def test_un_repli_auto_heberge_hors_enumeration_est_refuse():
    assert resolution._hybrid_runs_on(
        _hybride(POUSSE, MAIN, repli="fromJSON('" + WAITER + "')")) is None


def test_une_forme_hybride_qui_n_est_pas_une_expression_est_refusee():
    assert resolution._hybrid_runs_on("ubuntu-latest") is None
    assert resolution._hybrid_runs_on("") is None


def test_une_forme_hybride_qui_n_est_pas_une_chaine_est_refusee():
    assert resolution._hybrid_runs_on(None) is None
    assert resolution._hybrid_runs_on(["ubuntu-latest"]) is None


def test_un_json_invalide_dans_une_forme_hybride_est_refuse():
    assert resolution._hybrid_runs_on(_hybride(SAME, "pas-du-json")) is None


# ---------------------------------------------------------------------------
# 5. la forme CHAÎNÉE auditée : _chain_runs_on
# ---------------------------------------------------------------------------


def test_la_chaine_a_deux_jambes_et_repli_heberge_est_auditee():
    rendu = resolution._chain_runs_on(_chaine(
        _jambe(POUSSE, MAIN),
        _jambe(DEBORDEMENT, LINUX),
        "'ubuntu-latest'"))
    assert rendu is not None
    assert [leg["guard"] for leg in rendu["legs"]] == [POUSSE, DEBORDEMENT]
    assert rendu["fallback"] == "ubuntu-latest"
    assert rendu["fallback_labels"] is None
    assert rendu["fallback_self_hosted"] is False
    assert rendu["operator_gated"] is False


def test_la_chaine_a_repli_auto_heberge_est_auditee():
    rendu = resolution._chain_runs_on(_chaine(
        _jambe(POUSSE, MAIN),
        _jambe(DEBORDEMENT, LINUX),
        "fromJSON('" + POOL_PR + "')"))
    assert rendu is not None
    assert rendu["fallback"] is None
    assert rendu["fallback_labels"] == {
        "self-hosted", "coursia-ephemeral", "coursia-linux"}
    assert rendu["fallback_self_hosted"] is True


def test_la_chaine_avec_la_garde_des_lots_est_auditee():
    """La garde des lots (`workflow_dispatch` sur `lot/*`) est admise pour
    le jeu reserve, comme la garde `push`."""
    rendu = resolution._chain_runs_on(_chaine(
        _jambe(POUSSE, MAIN),
        _jambe(LOT, MAIN),
        _jambe(DEBORDEMENT, LINUX),
        "fromJSON('" + POOL_PR + "')"))
    assert rendu is not None
    assert [leg["guard"] for leg in rendu["legs"]] == [POUSSE, LOT, DEBORDEMENT]
    assert rendu["legs"][1]["labels"] == {
        "self-hosted", "coursia-main", "coursia-linux"}
    assert rendu["fallback_labels"] == {
        "self-hosted", "coursia-ephemeral", "coursia-linux"}


def test_la_garde_des_lots_sans_le_filtre_lot_est_refusee():
    """Meme expression sans le filtre `lot/` : refusee (litteral exact)."""
    sans_filtre = (
        "github.event_name == 'workflow_dispatch' "
        "&& startsWith(github.ref, 'refs/heads/')"
    )
    assert resolution._chain_runs_on(_chaine(
        _jambe(POUSSE, MAIN),
        _jambe(sans_filtre, MAIN),
        "fromJSON('" + POOL_PR + "')")) is None


def test_un_workflow_dispatch_nu_est_refuse():
    """`workflow_dispatch` seul n'est pas une garde admise."""
    assert resolution._chain_runs_on(_chaine(
        _jambe(POUSSE, MAIN),
        _jambe("github.event_name == 'workflow_dispatch'", MAIN),
        "fromJSON('" + POOL_PR + "')")) is None


def test_le_filtre_lot_sans_workflow_dispatch_est_refuse():
    """Le filtre `lot/*` seul n'est pas une garde admise."""
    assert resolution._chain_runs_on(_chaine(
        _jambe(POUSSE, MAIN),
        _jambe("startsWith(github.ref, 'refs/heads/lot/')", MAIN),
        "fromJSON('" + POOL_PR + "')")) is None


def test_la_chaine_100_pour_cent_actionnee_par_un_operateur_est_signalee():
    rendu = resolution._chain_runs_on(_chaine(
        _jambe(DEBORDEMENT, LINUX),
        _jambe(LOURDE, LOURDE_L),
        "'ubuntu-latest'"))
    assert rendu is not None
    assert rendu["operator_gated"] is True


def test_une_forme_a_une_seule_jambe_est_la_forme_hybride_pas_une_chaine():
    assert resolution._chain_runs_on(_hybride(SAME, LINUX)) is None


def test_une_chaine_avec_une_garde_non_enumernee_est_refusee():
    assert resolution._chain_runs_on(_chaine(
        _jambe(SAME, LINUX),
        _jambe(DEBORDEMENT, LINUX),
        "'ubuntu-latest'")) is None


def test_une_chaine_avec_un_repli_au_milieu_est_refusee():
    assert resolution._chain_runs_on(_chaine(
        _jambe(POUSSE, MAIN),
        "'ubuntu-latest'",
        _jambe(DEBORDEMENT, LINUX))) is None


def test_une_chaine_avec_des_labels_de_jambe_non_admis_est_refusee():
    assert resolution._chain_runs_on(_chaine(
        _jambe(DEBORDEMENT, MAIN),
        _jambe(POUSSE, MAIN),
        "'ubuntu-latest'")) is None


def test_une_chaine_qui_n_est_pas_une_expression_est_refusee():
    assert resolution._chain_runs_on("ubuntu-latest") is None
    assert resolution._chain_runs_on(None) is None
    assert resolution._chain_runs_on("") is None


# ---------------------------------------------------------------------------
# 6. la frontière du module, sur son ARBRE SYNTAXTIQUE
# ---------------------------------------------------------------------------

#: Les seuls imports que le module a le droit de faire : le `__future__`,
#: le decorateur de classe, les annotations, et les DEUX parsing purs
#: qu'il utilise (`json.loads` sur un litteral, `re.compile` sur un motif).
IMPORTS_AUTORISES = {"__future__", "json", "re", "typing"}
#: Les modules qui parlent au monde : aucun n'a le droit d'entrer ici.
MODULES_INTERDITS = {
    "os", "subprocess", "sys", "time", "datetime", "socket", "requests",
    "urllib", "http", "logging", "pathlib", "shutil", "tempfile", "sqlite3",
    "pickle", "ctypes", "multiprocessing", "io", "shelve",
}
#: Les appels qui parlent a quelqu'un : aucun n'a le droit d'être appele.
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "exit", "quit",
}


def _violations(source: str) -> list[str]:
    """Tout ce qui romprait la purete du module, lu sur l'AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine not in IMPORTS_AUTORISES:
                    fautes.append("import %s" % alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_AUTORISES:
                fautes.append("import %s" % (noeud.module or "."))
        elif isinstance(noeud, ast.Call):
            called = noeud.func
            if isinstance(called, ast.Name) and called.id in APPELS_INTERDITS:
                fautes.append("appel %s()" % called.id)
        elif isinstance(noeud, ast.Attribute):
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces %s.%s" % (noeud.value.id, noeud.attr))
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des definitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (isinstance(noeud.value, ast.Constant)
                    and isinstance(noeud.value.value, str)):
                fautes.append("effet au niveau module (ligne %d)" % noeud.lineno)
        elif not isinstance(noeud, (ast.Import, ast.ImportFrom, ast.Assign,
                                    ast.AnnAssign, ast.FunctionDef,
                                    ast.AsyncFunctionDef, ast.ClassDef)):
            fautes.append("noeud inattendu au niveau module (ligne %d)"
                          % noeud.lineno)
    return fautes


def test_le_module_n_importe_que_des_formes_pures():
    """La frontière tient par les IMPORTS : le module ne peut pas lire le
    disque, le réseau ou l'horloge sans importer un module de systeme."""
    fautes = _violations(MODULE_PUR.read_text(encoding="utf-8"))
    assert not fautes, (
        "le module de resolution n'est plus pur : %s" % ", ".join(fautes))


def test_le_module_n_importe_jamais_l_organe():
    """L'organe ne peut pas être une dependance du module : ce serait une
    boucle (l'organe importe le module, le module importerait l'organe).

    La règle porte sur les IMPORTS, lus sur l'AST : une mention de l'organe
    dans la prose du module est legitime, une importation ne l'est pas.
    """
    arbre = ast.parse(MODULE_PUR.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "check_self_hosted_runner_policy" not in alias.name, (
                    "le module importe %s" % alias.name)
        if isinstance(noeud, ast.ImportFrom):
            assert "check_self_hosted_runner_policy" not in (noeud.module or ""), (
                "le module importe %s" % noeud.module)


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.

    Sans ce témoin, le test precedent ne distingue pas « une seule
    occurrence » de « détecteur aveugle ».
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
    assert "appel print()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 7)" in fautes


# ---------------------------------------------------------------------------
# 7. la delegation de l'organe au module
# ---------------------------------------------------------------------------

#: Les CINQ noms que l'organe expose et que la résolution porte.
NOMS_RESOLUTION = (
    "_runner_selection",
    "_hybrid_runs_on",
    "_split_top_level",
    "_chain_runs_on",
    "_starts_with_accepted_guard",
)


def test_l_organe_expose_les_cinq_noms_de_la_resolution():
    for nom in NOMS_RESOLUTION:
        assert hasattr(policy, nom), nom


def test_l_organe_delegue_les_cinq_noms_au_module():
    """La surface des appelants d'AVANT est intacte, et elle pointe sur le
    module : les MÊMES objets, pas une copie."""
    for nom in NOMS_RESOLUTION:
        assert getattr(policy, nom) is getattr(resolution, nom), nom


def test_l_organe_delegue_le_vocabulaire_de_la_resolution():
    """Une seule écriture, deux surfaces : le vocabulaire est porte par le
    module et RELU par l'organe."""
    assert policy.HYBRID_RUNS_ON_GUARD_LABEL_SETS is (
        resolution.HYBRID_RUNS_ON_GUARD_LABEL_SETS)
    assert policy.CHAIN_LEG_LABEL_SETS is resolution.CHAIN_LEG_LABEL_SETS
    assert policy.GITHUB_HOSTED_LABELS is resolution.GITHUB_HOSTED_LABELS
    assert policy.ACCEPTED_SAME_REPO_GUARDS is resolution.ACCEPTED_SAME_REPO_GUARDS


def test_l_organe_ne_redeclare_plus_les_cinq_fonctions():
    """L'organe ne garde pas de copie : il DÉLÈGUE.

    Ce test echoue si l'organe redeclare une des cinq fonctions -- elle
    rapporterait alors autre chose que le module.
    """
    source = ORGANE.read_text(encoding="utf-8")
    for nom in NOMS_RESOLUTION:
        assert ("def " + nom + "(") not in source, (
            "l'organe redeclare encore la resolution : " + nom)


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
