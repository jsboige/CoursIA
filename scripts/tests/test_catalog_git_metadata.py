#!/usr/bin/env python3
"""Tests de la couche de DECISION des metadonnees Git du catalogue (#26364, T7).

`scripts/ci/catalog_git_metadata.py` porte ce qui se DECIDE dans la construction des
metadonnees Git du catalogue : le raccord des renommages, les bornes
d'incarnation, les renommages que rien n'explique, la frontiere de
l'historique coupe et les compteurs que le journal affiche. Ce module ne
parle a PERSONNE -- ni git, ni disque, ni horloge, ni journal -- et ses
tests le montrent sur l'ARBRE SYNTAXTIQUE.

Ce que ces tests prouvent :
  * le module ne parle a personne (imports et appels interdits) ;
  * l'organe APPELLE le module -- il ne se decide plus sur place ;
  * le raccord des renommages suit les renommages EXACTS de git, le
    registre date, et le VETO TEMPOREL (#26198) ;
  * un renommage que rien n'explique reste VISIBLE, et un orphelin n'est
    pas confondu avec un carnet ;
  * l'historique coupe est signale, et une question sans reponse coupe
    tout (fail-closed) ;
  * les compteurs du journal sont ceux que l'organe affiche.

Run: python -m pytest scripts/tests/test_catalog_git_metadata.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import catalog_git_metadata as cgm  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "catalog_git_metadata.py"
ORGAN_PATH = REPO_ROOT / "scripts" / "notebook_tools" / "generate_catalog.py"

RACINE = "MyIA.AI.Notebooks/Serie"
PREFIX = "MyIA.AI.Notebooks/"


def _commit(
    sha: str,
    date: str,
    email: str,
    subject: str,
    added: tuple = (),
    modified: tuple = (),
    deleted: tuple = (),
    renames: tuple = (),
) -> dict:
    """Un commit decoupe par `git log --name-status`."""
    return {
        "sha": sha,
        "date": date,
        "email": email,
        "subject": subject,
        "added": list(added),
        "modified": list(modified),
        "deleted": list(deleted),
        "renames": list(renames),
    }


# --- 1. le module ne parle a personne ---------------------------------------


def test_le_module_de_decision_ne_parle_a_ni_reseau_ni_horloge_ni_journal():
    """Un module de decision pur n'importe ni le reseau, ni l'horloge, ni le
    systeme de fichiers, et n'appelle ni le journal ni la sortie : c'est ce
    qui permet de le tester hors ligne, sur des fixtures enregistrees.

    La lecture se fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte : la
    docstring du module parle de disque et d'horloge pour dire ce que le
    module ne fait PAS, et un tri par motif la confondrait avec un appel
    reel.
    """
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "datetime",
        "os", "sys", "shutil", "pathlib", "logging",
    }
    for noeud in ast.walk(arbre):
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
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "run",
    }
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()"
            )


def test_le_module_de_decision_ne_tient_aucun_etat_global_mutable():
    """Un etat global mutable rendrait le module dependent de l'ordre de ses
    appels : deux passes successives ne rendraient pas la meme chose."""
    mutables = [
        nom for nom, valeur in vars(cgm).items()
        if not nom.startswith("__") and isinstance(valeur, (dict, list, set))
    ]
    assert mutables == [], f"le module tient un etat global mutable : {mutables}"


def test_l_organe_appelle_le_module_de_decision():
    """Le module n'est pas un parallel : l'organe l'appelle.

    Ce test echoue si l'organe redeclare en dur une decision qui vit dans
    le module -- il rapporterait alors un resultat different de celui que
    le module produit.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import catalog_git_metadata as catalog_git" in source
    assert "catalog_git.build_metadata(" in source


def test_l_organe_ne_decide_plus_le_raccord_lui_meme():
    """Les decisions extraites ne sont PLUS dans l'organe : sans cela la
    copie pourrait diverger de l'original, et le cliquet de taille
    (`scripts/ci/script_size_ceilings.d/`) ne bornerait plus rien."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for nom in (
        "_AliasEdge", "_ORDRE_MIN", "_alias_table", "_alias_edges",
        "_alive_paths", "_ledger_exits", "_is_posterior", "_next_edge",
        "_resolve_current_path", "_rename_chain", "_unresolved_renames",
    ):
        assert f"def {nom}" not in source, f"l'organe definit encore {nom}"
        assert f"class {nom}" not in source, f"l'organe definit encore {nom}"


# --- 2. qui existe encore ----------------------------------------------------


def test_les_statuts_vivants_sont_ceux_du_premier_statut_vu():
    """`git log` rend du plus recent au plus ancien : le premier statut vu
    pour un chemin est son statut actuel."""
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: x",
                modified=(f"{RACINE}/x.ipynb",)),
        _commit("b", "2025-01-01", "y@example.org", "feat: x",
                added=(f"{RACINE}/x.ipynb",)),
    ]
    assert cgm.alive_paths(commits) == {f"{RACINE}/x.ipynb"}


def test_un_chemin_renomme_nest_plus_vivant_sous_son_ancien_nom():
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: renomme",
                renames=((f"{RACINE}/vieux.ipynb", f"{RACINE}/neuf.ipynb"),)),
    ]
    assert cgm.alive_paths(commits) == {f"{RACINE}/neuf.ipynb"}


def test_un_chemin_supprime_nest_plus_vivant():
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: supprime",
                deleted=(f"{RACINE}/mort.ipynb",)),
    ]
    assert cgm.alive_paths(commits) == set()



# --- 3. la table d'alias -----------------------------------------------------


def test_le_registre_prime_sur_le_renommage_exact_de_git():
    """Une ligne du registre vaut plus qu'un renommage exact de git : elle
    est la source DECLAREE du lien."""
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: renomme",
                renames=((f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb"),)),
    ]
    table = cgm.alias_table(
        commits, [(f"{RACINE}/x.ipynb", f"{RACINE}/z.ipynb", "2026-01-01")])
    assert table[f"{RACINE}/x.ipynb"] == f"{RACINE}/z.ipynb"


def test_la_table_du_registre_garde_la_derniere_ligne_pour_un_meme_nom():
    commits = []
    table = cgm.alias_table(commits, [
        (f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb", "2026-01-01"),
        (f"{RACINE}/x.ipynb", f"{RACINE}/z.ipynb", "2026-02-01"),
    ])
    assert table[f"{RACINE}/x.ipynb"] == f"{RACINE}/z.ipynb"


def test_la_table_ignore_les_renommages_hors_notebooks():
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: renomme",
                renames=(("scripts/x.py", "scripts/y.py"),)),
    ]
    assert cgm.alias_table(commits, []) == {}


# --- 4. les aretes datees ----------------------------------------------------


def test_l_arete_du_registre_porte_son_rang_dans_le_fichier():
    commits = []
    aretes = cgm.alias_edges(commits, [
        (f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb", "2026-01-01"),
        (f"{RACINE}/y.ipynb", f"{RACINE}/z.ipynb", "2026-02-01"),
    ])
    assert aretes[f"{RACINE}/x.ipynb"] == cgm.AliasEdge(
        f"{RACINE}/y.ipynb", "2026-01-01", 0)
    assert aretes[f"{RACINE}/y.ipynb"] == cgm.AliasEdge(
        f"{RACINE}/z.ipynb", "2026-02-01", 1)


def test_le_renommage_vu_par_git_porte_un_rang_decroissant():
    """Le commit le plus recent est a l'index 0, donc au plus grand rang :
    deux aretes du meme jour restent distinguables."""
    commits = [
        _commit("a", "2026-01-02", "x@example.org", "feat: renomme",
                renames=((f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb"),)),
        _commit("b", "2026-01-01", "x@example.org", "feat: renomme",
                renames=((f"{RACINE}/p.ipynb", f"{RACINE}/q.ipynb"),)),
    ]
    aretes = cgm.alias_edges(commits, [])
    assert aretes[f"{RACINE}/x.ipynb"].order == -1
    assert aretes[f"{RACINE}/p.ipynb"].order == -2


def test_le_registre_prime_sur_le_renommage_vu_par_git():
    commits = [
        _commit("a", "2026-01-02", "x@example.org", "feat: renomme",
                renames=((f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb"),)),
    ]
    aretes = cgm.alias_edges(commits, [
        (f"{RACINE}/x.ipynb", f"{RACINE}/z.ipynb", "2026-01-01"),
    ])
    assert aretes[f"{RACINE}/x.ipynb"].name == f"{RACINE}/z.ipynb"


# --- 5. les sorties declarees par le registre --------------------------------


def test_seules_les_lignes_datees_ferment_une_incarnation():
    sorties = cgm.ledger_exits([
        (f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb", "2026-01-01"),
        (f"{RACINE}/z.ipynb", f"{RACINE}/w.ipynb", ""),
    ])
    assert sorties == {f"{RACINE}/x.ipynb": ["2026-01-01"]}


def test_toutes_les_lignes_d_une_sortie_compotent():
    """Toutes les lignes comptent, y compris celles qu'une ligne plus recente
    a supplantees dans la table d'alias : c'est la sortie qui ferme
    l'incarnation, pas la destination."""
    sorties = cgm.ledger_exits([
        (f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb", "2026-01-01"),
        (f"{RACINE}/x.ipynb", f"{RACINE}/z.ipynb", "2026-05-01"),
    ])
    assert sorties[f"{RACINE}/x.ipynb"] == ["2026-01-01", "2026-05-01"]


# --- 6. la chaine des noms ----------------------------------------------------


def test_la_chaine_ignore_la_casse():
    """Le depot ecrit `-Csharp` et `-CSharp` pour deux noms distincts : la chaine
    doit suivre le lien insensible a la casse."""
    chaine = cgm.rename_chain(
        f"{RACINE}/x-CSharp.ipynb",
        {f"{RACINE}/x-csharp.ipynb".lower(): f"{RACINE}/y.ipynb"},
    )
    assert chaine == [f"{RACINE}/x-CSharp.ipynb", f"{RACINE}/y.ipynb"]


def test_la_chaine_sarrete_sur_un_cycle():
    chaine = cgm.rename_chain(
        f"{RACINE}/x.ipynb",
        {
            f"{RACINE}/x.ipynb".lower(): f"{RACINE}/y.ipynb",
            f"{RACINE}/y.ipynb".lower(): f"{RACINE}/x.ipynb",
        },
    )
    assert chaine == [f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb"]


def test_chaine_preserve_deux_chemins_distincts_par_la_casse():
    ancien = f"{RACINE}/ANALYSE/carnet.ipynb"
    intermediaire = f"{RACINE}/Analyse/carnet.ipynb"
    cible = f"{RACINE}/Analyse/carnet-Lean.ipynb"
    aliases = {intermediaire: cible, ancien: intermediaire}
    assert cgm.rename_chain(ancien, aliases) == [ancien, intermediaire, cible]
    assert cgm.rename_chain(intermediaire, aliases) == [intermediaire, cible]


def test_chaine_refuse_un_repli_ambigu():
    aliases = {"A/x.ipynb": "A/y.ipynb", "a/x.ipynb": "a/z.ipynb"}
    assert cgm.rename_chain("a/X.ipynb", aliases) == ["a/X.ipynb"]


def test_audit_reconnait_le_chemin_exact_malgre_la_collision():
    ancien = f"{RACINE}/ANALYSE/carnet.ipynb"
    intermediaire = f"{RACINE}/Analyse/carnet.ipynb"
    cible = f"{RACINE}/Analyse/carnet-Lean.ipynb"
    commits = [{"added": [cible], "deleted": [intermediaire],
                "modified": [], "renames": [], "date": "2026-12-24"}]
    aliases = {intermediaire: cible, ancien: intermediaire}
    assert cgm.unresolved_renames(commits, aliases, {cible}) == ({}, set())


# --- 7. le veto temporel -----------------------------------------------------


def test_une_date_manquante_laisse_l_arete_s_appliquer():
    """Sans date d'un cote ou de l'autre, on ne peut pas ordonner : l'arete
    s'applique, comme avant #26198."""
    assert cgm.is_posterior(("", 0), ("2026-01-01", 0)) is True
    assert cgm.is_posterior(("2026-01-01", 0), ("", 0)) is True


def test_le_meme_jour_se_tranche_par_le_rang():
    assert cgm.is_posterior(("2026-01-01", 1), ("2026-01-01", 0)) is True
    assert cgm.is_posterior(("2026-01-01", 0), ("2026-01-01", 1)) is False


def test_une_date_plus_recente_est_posterieure():
    assert cgm.is_posterior(("2026-02-01", 0), ("2026-01-01", 5)) is True
    assert cgm.is_posterior(("2026-01-01", 9), ("2026-02-01", 0)) is False


def test_sans_arete_la_table_plate_fait_foi():
    """L'appel d'avant #26198 (l'audit) n'a pas d'aretes : la table plate
    fait foi, sans borne temporelle."""
    arete = cgm.next_edge(
        f"{RACINE}/x.ipynb",
        {f"{RACINE}/x.ipynb": f"{RACINE}/y.ipynb"},
        None,
        ("", cgm.ORDRE_MIN),
    )
    assert arete == cgm.AliasEdge(f"{RACINE}/y.ipynb", "", cgm.ORDRE_MIN)


def test_une_arete_anterieure_a_l_entree_est_vetoee():
    aretes = {
        f"{RACINE}/x.ipynb": cgm.AliasEdge(f"{RACINE}/y.ipynb", "2026-01-01", 0)}
    assert cgm.next_edge(
        f"{RACINE}/x.ipynb", {}, aretes, ("2026-06-01", cgm.ORDRE_MIN)) is None


def test_une_arete_posterieure_a_l_entree_s_applique():
    aretes = {
        f"{RACINE}/x.ipynb": cgm.AliasEdge(f"{RACINE}/y.ipynb", "2026-06-01", 0)}
    arete = cgm.next_edge(
        f"{RACINE}/x.ipynb", {}, aretes, ("2026-01-01", cgm.ORDRE_MIN))
    assert arete == cgm.AliasEdge(f"{RACINE}/y.ipynb", "2026-06-01", 0)


# --- 8. le chemin courant -----------------------------------------------------


def test_la_chaine_suit_le_dernier_maillon_vivant():
    """Un maillon intermediaire disparu ne rompt pas la chaine : c'est son
    dernier maillon vivant qui compte."""
    resolved = cgm.resolve_current_path(
        f"{RACINE}/x.ipynb",
        {f"{RACINE}/x.ipynb": f"{RACINE}/y.ipynb"},
        {f"{RACINE}/y.ipynb"},
    )
    assert resolved == f"{RACINE}/y.ipynb"


def test_un_cycle_rend_none_plutot_qu_un_chemin_invente():
    """Le registre est un graphe : une chaine cyclique rend None, jamais un
    chemin devine."""
    assert cgm.resolve_current_path(
        f"{RACINE}/x.ipynb",
        {
            f"{RACINE}/x.ipynb": f"{RACINE}/y.ipynb",
            f"{RACINE}/y.ipynb": f"{RACINE}/x.ipynb",
        },
        {f"{RACINE}/x.ipynb"},
    ) is None


def test_une_arete_anterieure_a_l_entree_ne_s_applique_pas():
    """Une arete anterieure appartient a une incarnation precedente du meme
    nom : elle ne s'applique pas (#26198)."""
    aretes = {
        f"{RACINE}/x.ipynb": cgm.AliasEdge(f"{RACINE}/y.ipynb", "2026-01-01", 0)}
    resolved = cgm.resolve_current_path(
        f"{RACINE}/x.ipynb",
        {f"{RACINE}/x.ipynb": f"{RACINE}/y.ipynb"},
        {f"{RACINE}/y.ipynb"},
        aretes,
        ("2026-06-01", cgm.ORDRE_MIN),
    )
    assert resolved == f"{RACINE}/x.ipynb"



# --- 9. les renommages que rien n'explique ------------------------------------


def test_un_renommage_connu_du_registre_nest_pas_signale():
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: deplace",
                deleted=(f"{RACINE}/niv.ipynb",),
                added=(f"{RACINE}/niv-a.ipynb",)),
    ]
    table = cgm.alias_table(
        commits, [(f"{RACINE}/niv.ipynb", f"{RACINE}/niv-a.ipynb", "2026-01-01")])
    alive = cgm.alive_paths(commits)
    rattachements, orphelins = cgm.unresolved_renames(commits, table, alive)
    assert rattachements == {}
    assert orphelins == set()


def test_un_renommage_inconnu_est_signale():
    """Le carnet porte le nom nouveau, son historique est sous l'ancien nom,
    et le registre ne dit rien de ce lien : l'etat doit rester VISIBLE."""
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: deplace",
                deleted=(f"{RACINE}/niv.ipynb",),
                added=(f"{RACINE}/niv-a.ipynb",)),
    ]
    table = cgm.alias_table(commits, [])
    alive = cgm.alive_paths(commits)
    rattachements, orphelins = cgm.unresolved_renames(commits, table, alive)
    assert rattachements == {f"{RACINE}/niv-a.ipynb": f"{RACINE}/niv-a.ipynb"}
    assert orphelins == set()


def test_un_orphelin_n_a_aucun_carnet_actuel():
    """Aucun carnet actuel n'est identifiable : le registre ne dit pas par
    quel nom le carnet a ete renomme."""
    commits = [
        _commit("a", "2026-01-02", "x@example.org", "feat: supprime",
                deleted=(f"{RACINE}/niv-a.ipynb",)),
        _commit("b", "2026-01-01", "x@example.org", "feat: deplace",
                deleted=(f"{RACINE}/niv.ipynb",),
                added=(f"{RACINE}/niv-a.ipynb",)),
    ]
    table = cgm.alias_table(commits, [])
    alive = cgm.alive_paths(commits)
    rattachements, orphelins = cgm.unresolved_renames(commits, table, alive)
    assert rattachements == {}
    assert orphelins == {f"{RACINE}/niv-a.ipynb"}


# --- 10. les bornes d'incarnation --------------------------------------------


def test_le_marque_est_le_plus_proche_ajout():
    """Le plus proche `A` au sens du temps : le plus PETIT index parmi
    les `A` d'index >= celui du commit."""
    commits = [
        _commit("a", "2026-01-02", "x@example.org", "feat: x",
                added=(f"{RACINE}/x.ipynb",)),
        _commit("b", "2026-01-01", "x@example.org", "feat: x",
                modified=(f"{RACINE}/x.ipynb",)),
    ]
    frontieres = {f"{RACINE}/x.ipynb": [(0, "A"), (1, "M")]}
    assert cgm.entry_mark(
        f"{RACINE}/x.ipynb", 0, commits, frontieres) == ("2026-01-02", cgm.ORDRE_MIN)
    # Un commit plus ANCIEN que l'ajout connu n'a pas de marque : rien ne
    # dit quand l'incarnation a commence.
    assert cgm.entry_mark(
        f"{RACINE}/x.ipynb", 1, commits, frontieres) == ("", cgm.ORDRE_MIN)


def test_sans_ajout_le_marque_est_vide():
    """Un chemin vu pour la premiere fois sur un `M` n'a pas de date :
    toute arete s'applique comme avant #26198."""
    commits = [
        _commit("a", "2026-01-02", "x@example.org", "feat: x",
                modified=(f"{RACINE}/x.ipynb",)),
    ]
    frontieres = {f"{RACINE}/x.ipynb": [(0, "M")]}
    assert cgm.entry_mark(
        f"{RACINE}/x.ipynb", 0, commits, frontieres) == ("", cgm.ORDRE_MIN)


def test_une_sortie_du_registre_ferme_l_incarnation():
    """Une ligne du registre qui fait sortir un chemin ferme son incarnation,
    meme quand git n'y voit qu'un `M` (#26198)."""
    commits = [
        _commit("a", "2026-01-01", "x@example.org", "feat: x",
                modified=(f"{RACINE}/x.ipynb",)),
    ]
    sorties = {f"{RACINE}/x.ipynb": ["2026-06-01"]}
    assert cgm.incarnation_ended(
        f"{RACINE}/x.ipynb", 0, commits, {}, sorties) is True


def test_un_renommage_ferme_l_incarnation():
    commits = [
        _commit("a", "2026-01-02", "x@example.org", "feat: renomme",
                renames=((f"{RACINE}/x.ipynb", f"{RACINE}/y.ipynb"),)),
        _commit("b", "2026-01-01", "x@example.org", "feat: x",
                added=(f"{RACINE}/x.ipynb",)),
    ]
    frontieres = {f"{RACINE}/x.ipynb": [(0, "R"), (1, "A")]}
    assert cgm.incarnation_ended(
        f"{RACINE}/x.ipynb", 1, commits, frontieres, {}) is True


def test_une_incarnation_vivante_ne_se_termine_pas():
    commits = [
        _commit("a", "2026-01-02", "x@example.org", "feat: x",
                modified=(f"{RACINE}/x.ipynb",)),
    ]
    assert cgm.incarnation_ended(
        f"{RACINE}/x.ipynb", 0, commits, {}, {}) is False


# --- 11. le catalogue rendu ---------------------------------------------------


def test_le_catalogue_compte_revisions_auteurs_et_dates():
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: nb (#123)",
                modified=(f"{RACINE}/n.ipynb",)),
        _commit("b", "2026-09-01", "autre@example.org", "feat: nb (#99)",
                modified=(f"{RACINE}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    entree = rapport.metadata["Serie/n.ipynb"]
    assert entree["revisions"] == 2
    assert entree["authors"] == 2
    assert entree["first_commit"] == "2026-09-01", (
        "le plus ancien commit date la creation")
    assert entree["last_validation"] == "2026-09-13"
    assert entree["last_validator"] == "dev@example.org"
    assert entree["issues_prs"] == ["#123"]


def test_le_catalogue_ne_porte_aucune_cle_interne():
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: nb (#123)",
                modified=(f"{RACINE}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    entree = rapport.metadata["Serie/n.ipynb"]
    assert not [cle for cle in entree if cle.startswith("_")]
    assert list(entree) == [
        "last_validation", "last_validator", "issues_prs", "revisions",
        "first_commit", "authors", "history_truncated",
    ]


def test_les_issues_sont_limitees_a_cinq():
    commits = [
        _commit("a", "2026-09-13", "dev@example.org",
                "feat: (#1) (#2) (#3) (#4) (#5) (#6) (#7)",
                modified=(f"{RACINE}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    assert rapport.metadata["Serie/n.ipynb"]["issues_prs"] == [
        "#1", "#2", "#3", "#4", "#5"]


def test_un_chemin_hors_perimetre_est_ignore():
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: nb (#123)",
                modified=("scripts/hors_perimetre.py",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    assert rapport.metadata == {}


def test_un_renommage_exact_raccorde_l_historique():
    """`R100` : l'ancien nom disparait du catalogue, et son historique
    revient au nom courant."""
    commits = [
        _commit("c", "2026-11-09", "dev@example.org", "feat: renomme (#500)",
                renames=((f"{RACINE}/ancien.ipynb", f"{RACINE}/neuf.ipynb"),)),
        _commit("b", "2026-09-01", "autre@example.org", "feat: creation (#99)",
                added=(f"{RACINE}/ancien.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    assert set(rapport.metadata) == {"Serie/neuf.ipynb"}
    entree = rapport.metadata["Serie/neuf.ipynb"]
    assert entree["revisions"] == 2
    assert entree["first_commit"] == "2026-09-01"
    assert entree["last_validation"] == "2026-11-09"
    assert rapport.raccordes == 1


def test_un_renommage_non_raccorde_est_signale():
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: deplace (#123)",
                deleted=(f"{RACINE}/niv.ipynb",),
                added=(f"{RACINE}/niv-a.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    entree = rapport.metadata["Serie/niv-a.ipynb"]
    assert entree["history_unresolved_rename"] is True
    assert rapport.non_resolus == {f"{RACINE}/niv-a.ipynb"}


def test_un_historique_coupe_est_signale():
    """Un carnet dont le PROPRE plus vieux commit est une frontiere de greffe
    a un historique coupe : faute d'objets, pas faute de commits."""
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: nb (#123)",
                modified=(f"{RACINE}/n.ipynb",)),
        _commit("b", "2026-09-01", "autre@example.org", "feat: nb (#99)",
                modified=(f"{RACINE}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts={"b"}, prefix=PREFIX)
    assert rapport.metadata["Serie/n.ipynb"]["history_truncated"] is True
    assert rapport.truncated_count == 1


def test_une_greffe_inconnue_coupe_tout():
    """La question impossible est traitee comme coupe -- fail-closed."""
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: nb (#123)",
                modified=(f"{RACINE}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=None, prefix=PREFIX)
    assert rapport.metadata["Serie/n.ipynb"]["history_truncated"] is True
    assert rapport.truncated_count == 1


def test_un_historique_complet_nest_pas_coupe():
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: nb (#123)",
                modified=(f"{RACINE}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    assert rapport.metadata["Serie/n.ipynb"]["history_truncated"] is False
    assert rapport.truncated_count == 0


def test_le_rapport_rend_les_compteurs_du_journal():
    commits = [
        _commit("a", "2026-09-13", "dev@example.org", "feat: deplace (#123)",
                deleted=(f"{RACINE}/niv.ipynb",),
                added=(f"{RACINE}/niv-a.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits, ledger_rows=[], grafts=set(), prefix=PREFIX)
    assert rapport.truncated_count == 0
    assert rapport.raccordes == 0
    assert len(rapport.non_resolus) == 1
    assert rapport.orphelins == set()


def test_une_passe_sans_commit_ne_rend_rien():
    rapport = cgm.build_metadata(
        [], ledger_rows=[], grafts=set(), prefix=PREFIX)
    assert rapport.metadata == {}
    assert rapport.truncated_count == 0
    assert rapport.raccordes == 0
    assert rapport.non_resolus == set()
    assert rapport.orphelins == set()


# --- 12. les deplacements de DOSSIER declares par le registre ----------------
#
# Le registre dit "ce dossier a change de place". La passe de production ne
# voit que les renommages EXACTS (`-M100%`) : un deplacement de dossier y
# apparait comme une suppression et un ajout, et l'historique reste sous
# l'ancien nom. La ligne du registre doit donc VALOIR pour chaque carnet
# qui vivait sous l'ancien dossier (#26198).

RACINE_OLD = "MyIA.AI.Notebooks/Serie/ancien"
RACINE_NEW = "MyIA.AI.Notebooks/Serie/neuf"


def _commits_de_dossier():
    """Un deplacement de dossier vu comme `D` + `A`, comme la passe le voit."""
    return [
        _commit("a", "2026-11-09", "dev@example.org", "feat: deplace le dossier (#500)",
                deleted=(f"{RACINE_OLD}/n.ipynb",),
                added=(f"{RACINE_NEW}/n.ipynb",)),
        _commit("b", "2026-09-01", "autre@example.org", "feat: creation (#99)",
                added=(f"{RACINE_OLD}/n.ipynb",)),
    ]


def test_une_ligne_de_dossier_du_registre_est_etendue_aux_carnets_du_dossier():
    commits = _commits_de_dossier()
    rapport = cgm.build_metadata(
        commits,
        ledger_rows=[(RACINE_OLD, RACINE_NEW, "2026-11-09")],
        grafts=set(), prefix=PREFIX)
    assert set(rapport.metadata) == {"Serie/neuf/n.ipynb"}
    entree = rapport.metadata["Serie/neuf/n.ipynb"]
    assert entree["revisions"] == 2
    assert entree["first_commit"] == "2026-09-01"
    # Deux raccords pour un seul commit : le deplacement apparait comme une
    # suppression ET un ajout, et les deux evenements sont reconnected.
    assert rapport.raccordes == 2


def test_sans_la_ligne_de_dossier_le_raccord_n_existe_pas():
    """Le controle : sans la ligne, l'historique reste sous l'ancien nom."""
    rapport = cgm.build_metadata(
        _commits_de_dossier(), ledger_rows=[], grafts=set(), prefix=PREFIX)
    assert set(rapport.metadata) == {"Serie/ancien/n.ipynb", "Serie/neuf/n.ipynb"}
    assert rapport.metadata["Serie/neuf/n.ipynb"]["revisions"] == 1


def test_une_ligne_de_dossier_ignore_un_carnet_qui_n_a_pas_change_de_place():
    """La cible doit avoir existe : on ne declare pas un carnet fantome."""
    commits = _commits_de_dossier()
    rapport = cgm.build_metadata(
        commits,
        ledger_rows=[(RACINE_OLD, "MyIA.AI.Notebooks/Serie/inexistant", "2026-11-09")],
        grafts=set(), prefix=PREFIX)
    assert set(rapport.metadata) == {"Serie/ancien/n.ipynb", "Serie/neuf/n.ipynb"}


def test_un_deplacement_vers_un_dossier_mort_ne_s_applique_pas():
    """La cible doit VIVRE : un dossier supprime ne peut pas recevoir
    l'historique d'un carnet."""
    commits = [
        _commit("z", "2026-11-10", "dev@example.org", "feat: supprime (#501)",
                deleted=(f"{RACINE_NEW}/n.ipynb",)),
        _commit("a", "2026-11-09", "dev@example.org", "feat: deplace (#500)",
                deleted=(f"{RACINE_OLD}/n.ipynb",),
                added=(f"{RACINE_NEW}/n.ipynb",)),
        _commit("c", "2026-09-01", "autre@example.org", "feat: creation (#99)",
                added=(f"{RACINE_OLD}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits,
        ledger_rows=[(RACINE_OLD, RACINE_NEW, "2026-11-09")],
        grafts=set(), prefix=PREFIX)
    # Le carnet garde SON propre historique : ni la creation de l'ancien nom,
    # ni le deplacement ne se reportent sur le nom nouveau.
    assert rapport.metadata["Serie/neuf/n.ipynb"]["revisions"] == 2
    assert rapport.metadata["Serie/neuf/n.ipynb"]["first_commit"] == "2026-11-09"
    assert rapport.raccordes == 0


def test_une_ligne_de_fichier_n_est_pas_traitee_comme_un_deplacement_de_dossier():
    """Une ligne de carnet reste une ligne de carnet : elle ne s'etend pas
    aux autres fichiers du dossier."""
    commits = [
        _commit("a", "2026-11-09", "dev@example.org", "feat: renomme (#500)",
                deleted=(f"{RACINE_OLD}/n.ipynb",),
                added=(f"{RACINE_NEW}/n.ipynb",)),
        _commit("b", "2026-09-01", "autre@example.org", "feat: creation (#99)",
                added=(f"{RACINE_OLD}/n.ipynb",)),
    ]
    rapport = cgm.build_metadata(
        commits,
        ledger_rows=[(f"{RACINE_OLD}/n.ipynb", f"{RACINE_NEW}/n.ipynb", "2026-11-09")],
        grafts=set(), prefix=PREFIX)
    assert set(rapport.metadata) == {"Serie/neuf/n.ipynb"}
    assert rapport.metadata["Serie/neuf/n.ipynb"]["revisions"] == 2


def test_le_deplacement_de_dossier_est_derive_des_chemins_vus_par_git():
    commits = _commits_de_dossier()
    deplacements = cgm.directory_moves(
        commits, [(RACINE_OLD, RACINE_NEW, "2026-11-09")])
    assert deplacements == [
        (f"{RACINE_OLD}/n.ipynb", f"{RACINE_NEW}/n.ipynb", "2026-11-09", 0),
    ]


def test_une_ligne_de_fichier_ne_produit_aucun_deplacement_de_dossier():
    commits = _commits_de_dossier()
    assert cgm.directory_moves(
        commits, [(f"{RACINE_OLD}/n.ipynb", f"{RACINE_NEW}/n.ipynb", "2026-11-09")]
    ) == []


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
