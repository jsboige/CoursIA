#!/usr/bin/env python3
"""T7 (#26364) -- la LECTURE de la clause `paths:`, en module pur.

La lecture de la clause `paths:` d'un marqueur de claim vivait dans l'organe
(`scripts/coordination/claim_grammar.py`). La tranche T7 sort cette COUCHE DE
LECTURE -- la lecture de la clause, l'appariement des motifs, l'algèbre des
périmètres -- dans un module NEUF et PUR
(`scripts/coordination/claim_scope.py`), et ne laisse à l'organe que les
EFFETS : la marche de l'arbre suivi, la mesure du monde, l'émission des
verdicts.

Ce fichier prouve trois choses :

  1. la PURETÉ du module, sur son ARBRE SYNTAXTIQUE : aucun import hors
     `os`/`re`/`fnmatch`/`typing`, aucun appel d'I/O, aucun module interdit,
     aucun effet de bord au niveau module, et -- surtout -- AUCUN import de
     l'organe ;
  2. que l'organe EXPOSE toujours les quatre noms visés (des tests
     existants les appellent) et que ce sont ceux du module pur -- la
     scission est invisible depuis l'extérieur ;
  3. le comportement des quatre fonctions, cas nominaux, bords, fail-closed,
     entrées absentes ou vides, groupes d'accolades et motifs globs.

Run: python -m pytest scripts/tests/test_claim_scope.py -q
"""
from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
REPO = SCRIPTS.parent
MODULE_PUR = SCRIPTS / "coordination" / "claim_scope.py"
ORGANE = SCRIPTS / "coordination" / "claim_grammar.py"

# Le module pur est chargé EN PREMIER : l'organe fait
# `from claim_scope import ...`, et il doit trouver CETTE instance (une seule
# pour les deux). Si une autre suite l'a déjà importé, on réutilise cette
# instance -- sinon l'organe et le test ne parleraient pas du même objet.
if "claim_scope" in sys.modules:
    cs = sys.modules["claim_scope"]
else:
    _SPEC_PUR = importlib.util.spec_from_file_location("claim_scope", MODULE_PUR)
    cs = importlib.util.module_from_spec(_SPEC_PUR)
    sys.modules.setdefault("claim_scope", cs)
    _SPEC_PUR.loader.exec_module(cs)

_SPEC_ORGANE = importlib.util.spec_from_file_location("claim_grammar", ORGANE)
cg = importlib.util.module_from_spec(_SPEC_ORGANE)
sys.modules.setdefault("claim_grammar", cg)
_SPEC_ORGANE.loader.exec_module(cg)

QUATRE = (
    "_filter_by_claim_scope",
    "_extract_paths_clause",
    "_unparseable_scope_in",
    "_scope_is_creation",
)

MARQUEUR = "[CLAIMED] lane myia-po-2024:CoursIA -- "
SUIVI = [
    "scripts/check_lane_claim.py",
    "README.md",
    "docs/guide.md",
]


# --- la PURETÉ, vérifiée sur l'arbre syntaxique ----------------------------

IMPORTS_AUTORISES = {"__future__", "os", "re", "fnmatch", "functools", "typing"}
MODULES_INTERDITS = {
    "subprocess", "socket", "requests", "urllib", "http", "logging",
    "shutil", "tempfile", "sqlite3", "pickle", "ctypes", "multiprocessing",
    "time", "datetime", "json", "pathlib",
}
APPELS_INTERDITS = {
    "print", "open", "input", "exec", "eval", "compile", "__import__",
    "breakpoint", "exit", "quit",
}
# `os` est autorisé (le module normalise les chemins) -- mais PAS pour
# toucher au disque, au système ni à l'environnement.
OS_INTERDITS = {
    "system", "popen", "remove", "unlink", "rmdir", "removedirs",
    "makedirs", "mkdir", "walk", "listdir", "scandir", "environ",
    "getcwd", "chdir", "rename", "replace", "symlink", "link", "chmod",
    "chown", "truncate", "write",
}


def _violations(source: str) -> list[str]:
    """Tout ce qui romprait la pureté du module, lu sur l'AST."""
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
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id == "os"
                    and noeud.attr in OS_INTERDITS):
                fautes.append("acces os.%s" % noeud.attr)
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des définitions, des imports et des affectations.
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


def test_le_module_pur_n_importe_que_des_modules_purs():
    """La frontière tient par les IMPORTS : sans module de système de
    fichiers, le module ne peut pas lire le disque."""
    fautes = _violations(MODULE_PUR.read_text(encoding="utf-8"))
    assert not fautes, "le module pur n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_pur_n_importe_jamais_l_organe():
    """L'organe ne peut pas être une dépendance du module pur : ce serait
    une boucle (l'organe importe le module, le module importerait l'organe)."""
    arbre = ast.parse(MODULE_PUR.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "claim_grammar" not in alias.name, (
                    "le module pur importe %s" % alias.name)
        if isinstance(noeud, ast.ImportFrom):
            assert "claim_grammar" not in (noeud.module or ""), (
                "le module pur importe %s" % noeud.module)


def test_le_module_pur_ne_tient_aucun_effet_de_bord():
    """Pas d'écriture, pas de lecture, pas de réseau : le module calcule,
    il ne fait pas d'effet."""
    source = MODULE_PUR.read_text(encoding="utf-8")
    assert "subprocess" not in source
    assert "import requests" not in source
    assert "import urllib" not in source
    fautes = [f for f in _violations(source)
              if f.startswith("acces os.") or f.startswith("acces subprocess")]
    assert not fautes, fautes


def test_le_detecteur_de_purete_mord():
    """TÉMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.
    Sans ce témoin, le test précédent ne distingue pas « une seule occurrence »
    de « détecteur aveugle »."""
    source = (
        "import subprocess\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "    os.system('rm -rf /')\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert len(fautes) == 6, fautes
    assert "import subprocess" in fautes
    assert "appel open()" in fautes
    assert "appel print()" in fautes
    assert "acces subprocess.run" in fautes
    assert "effet au niveau module (ligne 8)" in fautes
    assert "acces os.system" in fautes


def test_les_quatre_fonctions_visees_sont_dans_le_module_pur():
    """Les quatre fonctions de la tranche sont ici, et nulle part ailleurs."""
    for nom in QUATRE:
        assert hasattr(cs, nom), nom
        assert callable(getattr(cs, nom)), nom


def test_l_organe_expose_les_quatre_fonctions():
    """Des tests existants appellent `cg._filter_by_claim_scope` et
    `cg._extract_paths_clause` : l'organe doit donc les exposer toujours --
    et ce sont celles du module pur, pas des copies."""
    for nom in QUATRE:
        assert hasattr(cg, nom), nom
        assert getattr(cg, nom) is getattr(cs, nom), nom


# --- `_extract_paths_clause` : la lecture de la clause --------------------


def test_clause_nominale():
    """Deux globs séparés par une virgule : la clause est lue telle quelle."""
    assert cs._extract_paths_clause(MARQUEUR + "paths: a/**, b/**") == ["a/**", "b/**"]


def test_clause_absente():
    """Pas de clause `paths:` : None -- le marqueur est EPIC-WIDE."""
    assert cs._extract_paths_clause(MARQUEUR + "rien du tout") is None


def test_clause_sur_texte_vide_ou_none():
    """Une entrée absente ou vide ne lève rien : elle rend None."""
    assert cs._extract_paths_clause(None) is None
    assert cs._extract_paths_clause("") is None
    assert cs._extract_paths_clause("   ") is None


def test_groupes_d_accolades_deployes():
    """#10597 -- `search-{6,8,9}-*.yaml` devient trois globs matchables."""
    assert cs._extract_paths_clause(
        MARQUEUR + "paths: search-{6,8,9}-*.yaml"
    ) == ["search-6-*.yaml", "search-8-*.yaml", "search-9-*.yaml"]


def test_accolades_non_fermees_laissees_telles_que():
    """#10597 -- une accolade non fermée reste un RÉSIDU : le témoin
    `_unparseable_scope_in` la signalera (fail-closed, epic-wide)."""
    lus = cs._extract_paths_clause(MARQUEUR + "paths: foo-{a,b-*.yaml")
    assert lus == ["foo-{a,b-*.yaml"]
    assert cs._unparseable_scope_in(lus) == ["foo-{a,b-*.yaml"]


def test_suffixe_d_annotation_tronque():
    """#10958 -- ` -- <horodatage>` n'est pas un glob : il est tronqué."""
    assert cs._extract_paths_clause(
        MARQUEUR + "paths: a/** -- 2026-08-11T18:10Z"
    ) == ["a/**"]


def test_tiret_interne_survit():
    """Le tiret interne (sans espaces) n'est pas un séparateur."""
    assert cs._extract_paths_clause(MARQUEUR + "paths: foo--bar.py") == ["foo--bar.py"]


def test_annotation_parenthetique_tronquee():
    """#12052 -- ` (Phase 2)` est de la prose, pas un glob."""
    assert cs._extract_paths_clause(MARQUEUR + "paths: a/** (Phase 2)") == ["a/**"]


def test_wrappers_retires():
    """#23720 -- backticks, guillemets et double emballage : le jeton nu."""
    assert cs._extract_paths_clause(MARQUEUR + "paths: `a/b.py`") == ["a/b.py"]
    assert cs._extract_paths_clause(MARQUEUR + "paths: \"a/b.py\"") == ["a/b.py"]
    assert cs._extract_paths_clause(MARQUEUR + "paths: 'a/b.py'") == ["a/b.py"]
    assert cs._extract_paths_clause(MARQUEUR + "paths: ``a/b.py``") == ["a/b.py"]


def test_apostrophe_interne_intacte():
    """Une apostrophe AU MILIEU d'un nom de fichier est un caractère du nom,
    pas une décoration : elle reste."""
    assert cs._extract_paths_clause(MARQUEUR + "paths: it's/a.py") == ["it's/a.py"]


def test_derniere_occurrence_gagne():
    """#23720 -- la clause canonique est le segment final de la ligne."""
    assert cs._extract_paths_clause(
        MARQUEUR + "paths: vieux/** -- paths: bon/**"
    ) == ["bon/**"]


def test_virgule_parasite_ignoree():
    """Un fragment vide entre deux virgules est retiré."""
    assert cs._extract_paths_clause(MARQUEUR + "paths: a, , b") == ["a", "b"]


def test_espaces_autour_du_glob():
    """Les espaces autour du glob sont de la mise en forme, pas du scope."""
    assert cs._extract_paths_clause(MARQUEUR + "paths:   a/**   ") == ["a/**"]


# --- `_unparseable_scope_in` : le témoin des résidus -----------------------


def test_temoin_vide_sur_none_ou_liste_vide():
    """Pas de clause, pas de témoin : le vide est le vide."""
    assert cs._unparseable_scope_in(None) == []
    assert cs._unparseable_scope_in([]) == []


def test_residue_d_accolades_signale():
    """#10597 -- une accolade résiduelle est un motif que fnmatch ne matchera
    jamais : le témoin la signale."""
    assert cs._unparseable_scope_in(["a/{b"]) == ["a/{b"]
    assert cs._unparseable_scope_in(["a/b}"]) == ["a/b}"]


def test_fragment_de_prose_signale():
    """#12052 -- un fragment sans slash ni métacaractère est de la prose."""
    assert cs._unparseable_scope_in(["tranche A)"]) == ["tranche A)"]
    assert cs._unparseable_scope_in(["a/**", "tranche A)"]) == ["tranche A)"]


def test_mot_nu_suivi_a_la_racine_accepte():
    """#19435 -- un mot nu qui est un fichier suivi de la racine est un glob
    bien formé (fnmatch le compare au nom littéral)."""
    assert cs._unparseable_scope_in(["_quarto.yml"], ["_quarto.yml"]) == []


def test_mot_nu_sans_arbre_suivi_reste_residue():
    """Hors d'un dépôt suivi, le même mot nu reste un résidu : fail-CLOSED."""
    assert cs._unparseable_scope_in(["_quarto.yml"], None) == ["_quarto.yml"]


# --- `_scope_is_creation` : le témoin des périmètres à créer -------------


def test_perimetre_absent_ou_arbre_absent():
    """Sans périmètre, ou sans marche de l'arbre suivi, rien n'est creation."""
    assert cs._scope_is_creation(None, SUIVI) is False
    assert cs._scope_is_creation([], SUIVI) is False
    assert cs._scope_is_creation(["scripts/new.py"], None) is False


def test_fichier_existant_pas_une_creation():
    """Un fichier déjà suivi n'est pas à créer."""
    assert cs._scope_is_creation(["scripts/check_lane_claim.py"], SUIVI) is False


def test_fichier_absent_dossier_existant_est_une_creation():
    """#21431 -- un fichier qui n'existe pas, dans un dossier qui existe, est
    une tranche en cours : ce n'est pas une claim cassée."""
    assert cs._scope_is_creation(["scripts/new.py"], SUIVI) is True


def test_dossier_absent_reste_une_faute():
    """Un dossier qui n'existe pas est une faute de frappe, pas une création."""
    assert cs._scope_is_creation(["scripts/nowhere/x.py"], SUIVI) is False


def test_glob_avec_prose_reste_une_faute():
    """#27162 -- un glob qui traîne une rationale collée est une claim cassée."""
    assert cs._scope_is_creation(["scripts/new.py ; prose"], SUIVI) is False


# --- `_filter_by_claim_scope` : le filtrage des lanes disjointes ----------


def evenement(**champs):
    """Un événement de claim sous forme de dict : le module pur lit un
    mapping, il n'exige pas la classe `ClaimEvent` de l'organe."""
    base = {"marker": "CLAIMED", "lane": "myia-po-2024:CoursIA"}
    base.update(champs)
    return base


def _autres():
    """Un jeu de lanes : epic-wide, script, doc, morte, inparsable."""
    return {
        "epic": evenement(paths=None),
        "scripts": evenement(paths=["scripts/**"]),
        "docs": evenement(paths=["docs/**"]),
        "mort": evenement(paths=["absent/**"], empty_scope=["absent/**"]),
        "inparse": evenement(paths=["a/{b"], unparseable_scope=["a/{b"]),
    }


def test_sans_portee_declaree_toutes_les_lanes_restent():
    """L'appelant ne déclare aucune portée : on ne peut rien prouver, donc
    on garde tout (héritage du comportement d'avant)."""
    res = cs._filter_by_claim_scope(_autres(), None, None, SUIVI)
    assert sorted(res) == ["docs", "epic", "inparse", "mort", "scripts"]


def test_portees_disjointes_la_lane_est_liberee():
    """#10419 -- deux lanes à portées disjointes ne se bloquent plus."""
    res = cs._filter_by_claim_scope(_autres(), ["docs/**"], None, SUIVI)
    assert sorted(res) == ["docs", "epic", "inparse", "mort"]


def test_portees_intersectees_la_lane_bloque():
    """Une portée qui se recoupe est une vraie collision : la lane reste."""
    res = cs._filter_by_claim_scope(_autres(), ["scripts/**"], None, SUIVI)
    assert sorted(res) == ["epic", "inparse", "mort", "scripts"]


def test_lane_sans_clause_reste_epic_wide():
    """Une lane sans clause `paths:` garde sa sémantique epic-wide."""
    res = cs._filter_by_claim_scope(_autres(), ["docs/**"], None, SUIVI)
    assert "epic" in res


def test_temoin_inparsable_lift_epic_wide():
    """#10597 -- une portée inparsable est levée epic-wide AVANT le test de
    disjonction : elle bloque toujours."""
    res = cs._filter_by_claim_scope(_autres(), ["docs/**"], None, SUIVI)
    assert "inparse" in res


def test_portee_morte_du_litant_leve_epic_wide():
    """#10958 -- une portée entièrement morte est une claim CASSÉE, pas
    permissive : elle est levée epic-wide et bloque toujours."""
    res = cs._filter_by_claim_scope(_autres(), ["docs/**"], None, SUIVI)
    assert "mort" in res


def test_portee_morte_de_l_appelant_fail_closed():
    """#10958, côté appelant -- une portée d'appelant entièrement morte ne
    prouve rien non plus : toutes les lanes restent."""
    res = cs._filter_by_claim_scope(_autres(), ["absent/**"], None, SUIVI)
    assert sorted(res) == ["docs", "epic", "inparse", "mort", "scripts"]


def test_portee_a_creer_comparee_par_motif():
    """#21431 -- une portée de création est comparée PAR MOTIF (l'arbre suivi
    est aveugle à un fichier qui n'existe pas encore) : une lane docs est
    alors libérée."""
    res = cs._filter_by_claim_scope(
        {"docs": evenement(paths=["docs/**"])},
        ["scripts/new.py"], None, SUIVI,
    )
    assert sorted(res) == []


def test_sans_marche_d_arbre_comparaison_par_motif():
    """Sans marche de l'arbre suivi, la comparaison se fait par motif -- et
    une portée qui se recoupe reste une collision."""
    res = cs._filter_by_claim_scope(_autres(), ["scripts/**"], None, None)
    assert sorted(res) == ["epic", "inparse", "mort", "scripts"]


def test_le_scope_vivant_prime():
    """#26657 -- c'est le scope VIVANT de la lane qui verrouille, et c'est
    lui que l'intersection mesure."""
    mine = evenement(paths=["docs/**"], live_paths=["scripts/**"])
    res = cs._filter_by_claim_scope(_autres(), None, mine, SUIVI)
    assert sorted(res) == ["epic", "inparse", "mort", "scripts"]


def test_la_porteuse_de_l_appelant_est_ajoutee_au_scope():
    """Le scope de l'appelant et celui de sa propre claim sont fusionnés."""
    mine = evenement(paths=["docs/**"])
    res = cs._filter_by_claim_scope(_autres(), ["scripts/**"], mine, SUIVI)
    assert sorted(res) == ["docs", "epic", "inparse", "mort", "scripts"]


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
