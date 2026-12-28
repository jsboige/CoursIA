"""Tests du module pur knot_anymoves_search_core.py (#26364, tranche T7).

Couvre trois volets :
  * le COMPORTEMENT des fonctions de recherche deplacees (validite, canon,
    verificateurs Reidemeister, generateurs de voisins, plis, BFS
    bidirectionnel, A* pondere, DFS descente-d'abord, poussee seedee) ;
  * la PURETE du module, controlee sur son arbre syntaxique : aucun acces
    fichier, reseau, horloge, sortie, journalisation ni code de sortie ;
  * le CONTRAT avec l'organe : les fonctions deplacees sont importees, pas
    redefinies, et restent exposees dans son espace de noms.
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(RACINE))

import knot_anymoves_search as organe  # noqa: E402
import knot_anymoves_search_core as core  # noqa: E402

MODULE = RACINE / "knot_anymoves_search_core.py"
ORGANE = RACINE / "knot_anymoves_search.py"

FONCTIONS_DEPLACEES = (
    "bidirectional_bfs", "neighbors", "descent_dfs", "astar",
    "_bigon_up_candidates", "verify_r3_fwd", "verify_bigon_down_any",
    "_rebuild", "verify_kink_down_any", "_kink_up_candidates",
    "_r3_candidates", "wf", "push_chain", "canon", "sub_label2", "folds",
    "verify_any_move", "verify_any_moves", "_ordered_neighbors", "set_at",
    "normalize", "edges", "sub_label", "num_edges_of", "change_crossing",
    "verify_r3",
)

# Temoins kernel de Knots/ReidemeisterAny.lean (paragraphe 5), recopies ici
# pour que le module soit teste sans passer par l'organe.
W_NONFRESH_BIG = (((4, 1, 4, 2), (1, 2, 3, 3)), 4)
W_NONFRESH_SMALL = (((2, 1, 2, 1),), 2)
W_KINK_EMPTY = (((1, 1, 2, 2),), 2)
W_BIGON_PAIR = (((1, 2, 2, 4), (1, 3, 3, 4)), 4)
W_R1_SRC = (((1, 2, 3, 4), (1, 2, 3, 4)), 4)
W_R1_TGT = (((1, 2, 3, 4), (5, 2, 3, 4), (1, 5, 6, 6)), 6)

# Diagramme wf portant un triple R3 consecutif en tete : x=(1,2,3,4),
# y=(5,3,6,7), z=(6,4,8,9) ; les trois croisements restants apparient les
# etiquettes restantes (1,2,5,7,8,9) et portent 10, 11, 12 par paires.
R3_SRC = (
    ((1, 2, 3, 4), (5, 3, 6, 7), (6, 4, 8, 9),
     (1, 2, 10, 11), (5, 7, 10, 11), (8, 9, 12, 12)),
    12,
)
R3_TGT = (
    ((5, 7, 6, 3), (6, 2, 8, 4), (3, 4, 1, 9),
     (1, 2, 10, 11), (5, 7, 10, 11), (8, 9, 12, 12)),
    12,
)
DEUX_CROISEMENTS = (((1, 2, 3, 4), (1, 2, 3, 4)), 4)


# ---------------------------------------------------------------------------
# Predicats de validite et formes canoniques
# ---------------------------------------------------------------------------
class TestPredicats:
    def test_constantes_de_base(self):
        assert core.UNKNOT == ((), 1)
        assert core.EMPTY0 == ((), 0)
        assert core.MOVE_KINDS == ("r1Any", "r2Any", "r3Any")

    def test_edges_et_num_edges(self):
        assert core.edges(()) == []
        assert core.edges(((1, 2, 3, 4), (5, 1, 6, 2))) == \
            [1, 2, 3, 4, 5, 1, 6, 2]
        assert core.num_edges_of(()) == 0
        assert core.num_edges_of(W_R1_TGT[0]) == 6

    def test_wf_valide(self):
        for d in (core.UNKNOT, core.EMPTY0, W_NONFRESH_BIG,
                  W_NONFRESH_SMALL, W_KINK_EMPTY, W_BIGON_PAIR,
                  W_R1_SRC, W_R1_TGT, R3_SRC):
            assert core.wf(d), d

    def test_wf_refuse(self):
        # etiquette hors borne (5 > 4)
        assert not core.wf((((1, 2, 2, 5),), 4))
        # compte 1 != 2 (parite impossible)
        assert not core.wf((((1, 2, 3, 4),), 4))
        # vide avec numEdges > 1
        assert not core.wf(((), 2))
        # numEdges annonce plus grand que les etiquettes presentes
        assert not core.wf((((1, 2, 2, 4), (1, 3, 3, 4)), 6))

    def test_canon_renumeroie_par_premiere_apparition(self):
        assert core.canon(()) == ()
        assert core.canon(((4, 1, 4, 2), (1, 2, 3, 3))) == \
            ((1, 2, 1, 3), (2, 3, 4, 4))
        assert core.canon(((9, 1, 9, 2), (1, 2, 7, 7))) == \
            core.canon(((4, 1, 4, 2), (1, 2, 3, 3)))

    def test_normalize_donne_la_classe_canonique(self):
        assert core.normalize((((4, 1, 4, 2), (1, 2, 3, 3)), 4)) == \
            (((1, 2, 1, 3), (2, 3, 4, 4)), 4)
        assert core.normalize(core.EMPTY0) == ((), 0)

    def test_sub_label_et_sub_label2(self):
        assert core.sub_label((4, 1, 4, 2), 4, 2) == (2, 1, 2, 2)
        assert core.sub_label((1, 2, 3, 4), 9, 7) == (1, 2, 3, 4)
        assert core.sub_label2((4, 1, 4, 2), 4, 1, 2, 3) == (1, 1, 1, 3)
        # x1 prioritaire sur x2
        assert core.sub_label2((4, 2, 4, 2), 4, 1, 2, 3) == (1, 3, 1, 3)

    def test_set_at_et_change_crossing(self):
        assert core.set_at(((1, 2, 3, 4), (5, 6, 7, 8)), 1, (9, 9, 9, 9)) == \
            ((1, 2, 3, 4), (9, 9, 9, 9))
        assert core.set_at(((1, 2, 3, 4), (5, 6, 7, 8)), 0, (9, 9, 9, 9)) == \
            ((9, 9, 9, 9), (5, 6, 7, 8))
        assert core.change_crossing((1, 2, 3, 4)) == (1, 4, 3, 2)
        assert core.change_crossing(core.change_crossing((1, 2, 3, 4))) == \
            (1, 2, 3, 4)


# ---------------------------------------------------------------------------
# Verificateurs Reidemeister (miroirs des definitions Lean)
# ---------------------------------------------------------------------------
class TestVerificateurs:
    def test_kink_down_any(self):
        assert core.verify_kink_down_any(W_NONFRESH_BIG, W_NONFRESH_SMALL)
        assert core.verify_kink_down_any(W_KINK_EMPTY, core.EMPTY0)
        # refus : silhouette de kink absente, longueur fausse, non-wf
        assert not core.verify_kink_down_any((((1, 2, 3, 4),), 4), core.EMPTY0)
        assert not core.verify_kink_down_any(W_NONFRESH_BIG, core.UNKNOT)
        assert not core.verify_kink_down_any((((1, 2, 3, 4),), 4), core.UNKNOT)

    def test_bigon_down_any(self):
        assert core.verify_bigon_down_any(W_BIGON_PAIR, core.EMPTY0)
        # refus : longueur fausse
        assert not core.verify_bigon_down_any((((1, 2, 2, 4),), 4), core.EMPTY0)
        assert not core.verify_bigon_down_any(W_BIGON_PAIR, W_KINK_EMPTY)

    def test_r3_fwd_et_r3(self):
        assert core.verify_r3_fwd(R3_SRC, R3_TGT)
        assert not core.verify_r3_fwd(R3_TGT, R3_SRC)
        assert core.verify_r3(R3_SRC, R3_TGT)
        assert core.verify_r3(R3_TGT, R3_SRC)
        assert not core.verify_r3(R3_SRC, R3_SRC)
        assert not core.verify_r3((((1, 2, 3, 4),), 4), core.UNKNOT)

    def test_any_move_les_trois_genres(self):
        assert core.verify_any_move("r1Any", W_R1_SRC, W_R1_TGT)
        assert core.verify_any_move("r1Any", W_NONFRESH_BIG, W_NONFRESH_SMALL)
        assert core.verify_any_move("r2Any", W_BIGON_PAIR, core.EMPTY0)
        assert core.verify_any_move("r3Any", R3_SRC, R3_TGT)
        assert core.verify_any_move("r3Any", R3_TGT, R3_SRC)
        assert not core.verify_any_move("r1Any", R3_SRC, R3_TGT)

    def test_any_move_genre_inconnu_leve(self):
        with pytest.raises(ValueError, match="r4Any"):
            core.verify_any_move("r4Any", core.UNKNOT, core.UNKNOT)

    def test_any_moves_chaines(self):
        assert core.verify_any_moves([], core.UNKNOT, core.UNKNOT)
        assert not core.verify_any_moves([], core.UNKNOT, core.EMPTY0)
        chaine = [("r1Any", W_NONFRESH_BIG, W_NONFRESH_SMALL)]
        assert core.verify_any_moves(chaine, W_NONFRESH_BIG, W_NONFRESH_SMALL)
        assert not core.verify_any_moves(chaine, W_NONFRESH_SMALL,
                                         W_NONFRESH_SMALL)
        # maillon suivant invalide : la chaine casse
        cassee = [("r1Any", W_NONFRESH_BIG, W_NONFRESH_SMALL),
                  ("r1Any", W_NONFRESH_SMALL, W_NONFRESH_SMALL)]
        assert not core.verify_any_moves(cassee, W_NONFRESH_BIG,
                                         W_NONFRESH_SMALL)


# ---------------------------------------------------------------------------
# Generateurs de voisins
# ---------------------------------------------------------------------------
class TestGenerateurs:
    def test_kink_up_depuis_vide(self):
        candidats = list(core._kink_up_candidates(core.EMPTY0))
        assert candidats == [
            (((1, 1, 2, 2),), 2), (((2, 2, 1, 1),), 2),
            (((1, 1, 2, 2),), 2), (((2, 2, 1, 1),), 2),
        ]
        assert len(list(core._kink_up_candidates(core.UNKNOT))) == 4
        assert len(list(core._kink_up_candidates(W_KINK_EMPTY))) == 8

    def test_bigon_up_depuis_vide_et_non_vide(self):
        assert len(list(core._bigon_up_candidates(core.EMPTY0))) == 24
        candidats = list(core._bigon_up_candidates(W_BIGON_PAIR))
        assert len(candidats) == 8
        for cand in candidats:
            assert len(cand[0]) == 4

    def test_r3_candidates_rend_le_remplacement(self):
        assert list(core._r3_candidates(R3_SRC)) == [R3_TGT]
        assert list(core._r3_candidates(core.UNKNOT)) == []

    def test_neighbors_temoins_descendants(self):
        vides_kink = [cand for _, cand in core.neighbors(W_KINK_EMPTY, 13)]
        vides_bigon = [cand for _, cand in core.neighbors(W_BIGON_PAIR, 13)]
        assert core.EMPTY0 in vides_kink or core.UNKNOT in vides_kink
        assert core.EMPTY0 in vides_bigon or core.UNKNOT in vides_bigon

    def test_neighbors_filtre_par_le_verificateur(self):
        for kind, cand in core.neighbors(W_BIGON_PAIR, 13):
            assert core.wf(cand)
            assert core.verify_any_move(kind, W_BIGON_PAIR, cand)
        ups = [cand for kind, cand in core.neighbors(W_NONFRESH_SMALL, 13)
               if kind == "r1Any"]
        assert ups
        for cand in ups:
            assert core.wf(cand)
            assert core.verify_any_move("r1Any", W_NONFRESH_SMALL, cand)

    def test_neighbors_respecte_la_borne(self):
        for borne in (2, 3, 4):
            for _, cand in core.neighbors(W_BIGON_PAIR, borne):
                assert len(cand[0]) <= borne
        assert [cand for _, cand in core.neighbors(W_BIGON_PAIR, 2)] == \
            [core.EMPTY0]

    def test_neighbors_sans_doublon_canonique(self):
        vus = [core.normalize(cand)
               for _, cand in core.neighbors(W_KINK_EMPTY, 13)]
        assert len(vus) == len(set(vus))

    def test_ordered_neighbors_trie_la_descente_d_abord(self):
        gauche = core._ordered_neighbors(W_BIGON_PAIR, 13)
        assert gauche == sorted(gauche,
                                key=lambda kc: len(kc[1][0]) - 4)
        deltas = [len(cand[0]) - 4 for _, cand in gauche]
        assert deltas == sorted(deltas)
        assert deltas[0] < 0


# ---------------------------------------------------------------------------
# Corpus des plis
# ---------------------------------------------------------------------------
class TestFolds:
    def test_plis_0_1_2(self):
        assert core.folds(DEUX_CROISEMENTS, 0) == [DEUX_CROISEMENTS]
        plis = core.folds(DEUX_CROISEMENTS, 1)
        assert len(plis) == 3
        assert len(set(plis)) == 3
        assert plis[0] == DEUX_CROISEMENTS
        assert plis[1] == (((1, 4, 3, 2), (1, 2, 3, 4)), 4)

    def test_plis_max_changes_deux(self):
        assert len(core.folds(DEUX_CROISEMENTS, 2)) == 4
        assert len(core.folds(W_KINK_EMPTY, 1)) == 2


# ---------------------------------------------------------------------------
# Recherches bornees
# ---------------------------------------------------------------------------
class TestRecherches:
    def test_bfs_trouve_une_descente(self):
        resultat = core.bidirectional_bfs([W_KINK_EMPTY], [core.EMPTY0],
                                           13, 1000)
        assert resultat is not None
        chaine, depart, arrivee = resultat
        assert depart == W_KINK_EMPTY
        assert arrivee == core.EMPTY0
        assert core.verify_any_moves(chaine, depart, arrivee)

    def test_bfs_stats_et_budget(self):
        stats = {}
        resultat = core.bidirectional_bfs([W_KINK_EMPTY], [DEUX_CROISEMENTS],
                                           2, 2, stats=stats)
        assert resultat is None
        assert stats["remaining_budget"] == 0
        assert stats["fwd_states"] >= 1
        assert stats["exhausted"] == 0

    def test_rebuild_sans_rencontre(self):
        assert core._rebuild(None, {}, {}, 0) is None

    def test_astar_trivial_et_chemin(self):
        assert core.astar(core.UNKNOT, [core.UNKNOT], 8, 100) == []
        depart = core.push_chain(3, 0)
        chaine = core.astar(depart, [core.UNKNOT, core.EMPTY0],
                            max(len(depart[0]), 13), 100_000, epsilon=3.0)
        assert chaine is not None
        assert core.verify_any_moves(chaine, depart, chaine[-1][2])

    def test_astar_stats_budget_et_epuisement(self):
        budget = {}
        assert core.astar(W_KINK_EMPTY, [W_BIGON_PAIR], 2, 3,
                          stats=budget) is None
        assert budget["exhausted"] is False
        assert budget["expanded"] >= 3
        epuise = {}
        assert core.astar(W_KINK_EMPTY, [DEUX_CROISEMENTS], 2, 1000,
                          stats=epuise) is None
        assert epuise["exhausted"] is True
        assert epuise["expanded"] == 6

    def test_dfs_trivial_et_chemin(self):
        assert core.descent_dfs(core.UNKNOT, [core.UNKNOT, core.EMPTY0],
                                8, 100) == []
        depart = core.push_chain(3, 0)
        chaine = core.descent_dfs(depart, [core.UNKNOT, core.EMPTY0], 13, 5000)
        assert chaine is not None
        assert core.verify_any_moves(chaine, depart, chaine[-1][2])

    def test_dfs_epuisement_restreint(self):
        stats = {}
        assert core.descent_dfs(W_KINK_EMPTY, [DEUX_CROISEMENTS], 2, 1000,
                                max_up_steps=0, stats=stats) is None
        assert stats["exhausted"] is True
        assert stats["expanded"] == 6


# ---------------------------------------------------------------------------
# Poussee seedee
# ---------------------------------------------------------------------------
class TestPoussee:
    def test_profondeur_zero_est_l_unknot(self):
        assert core.push_chain(0, 0) == core.UNKNOT
        assert core.push_chain(0, 7) == core.UNKNOT

    def test_deterministe_par_graine(self):
        assert core.push_chain(3, 0) == core.push_chain(3, 0)
        assert core.push_chain(3, 0) != core.push_chain(3, 1)

    def test_diagramme_wf_et_taille(self):
        for seed in range(3):
            d = core.push_chain(2, seed)
            assert core.wf(d)
            assert len(d[0]) >= 2


# ---------------------------------------------------------------------------
# Purete sur l'arbre syntaxique
# ---------------------------------------------------------------------------
IMPORTS_AUTORISES = {"__future__", "heapq", "itertools", "random",
                     "collections", "typing"}
ATTRIBUTS_INTERDITS = {
    "read_text", "write_text", "read_bytes", "write_bytes", "open",
    "mkdir", "unlink", "rename", "replace", "glob", "rglob", "iterdir",
    "exists", "is_file", "is_dir", "resolve", "stat", "cwd", "chdir",
    "system", "popen", "run", "Popen", "check_output", "check_call",
    "urlopen", "getenv", "environ", "time", "now", "utcnow", "today",
    "sleep", "log", "debug", "info", "warning", "error", "critical",
    "write", "flush", "print",
}
NOMS_INTERDITS = {
    "open", "print", "input", "eval", "exec", "__import__", "compile",
    "exit", "quit", "SystemExit",
}


def _arbre(chemin: Path) -> ast.Module:
    return ast.parse(chemin.read_text(encoding="utf-8"), filename=str(chemin))


class TestPurete:
    def test_imports_restreints(self):
        racines = set()
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Import):
                racines.update(alias.name.split(".")[0] for alias in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                racines.add((noeud.module or "").split(".")[0])
        assert racines <= IMPORTS_AUTORISES, \
            f"imports hors purete : {sorted(racines - IMPORTS_AUTORISES)}"

    def test_aucun_nom_ni_attribut_d_effet(self):
        fautes = []
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Name) and noeud.id in NOMS_INTERDITS:
                fautes.append(f"nom interdit {noeud.id} ligne {noeud.lineno}")
            if isinstance(noeud, ast.Attribute) and noeud.attr in ATTRIBUTS_INTERDITS:
                fautes.append(f"attribut interdit {noeud.attr} "
                              f"ligne {noeud.lineno}")
        assert not fautes, "\n".join(fautes)

    def test_aucun_acces_au_systeme_ni_horloge(self):
        interdits = {"os", "sys", "subprocess", "pathlib", "time", "datetime",
                     "logging", "socket", "urllib", "requests", "io", "shutil",
                     "tempfile", "uuid", "secrets"}
        trouves = set()
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Import):
                trouves.update(alias.name.split(".")[0] for alias in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                trouves.add((noeud.module or "").split(".")[0])
        assert not (trouves & interdits), \
            f"modules d'effet importes : {sorted(trouves & interdits)}"

    def test_aucune_ecriture_ni_sortie(self):
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Call):
                fonction = noeud.func
                nom = fonction.id if isinstance(fonction, ast.Name) else (
                    fonction.attr if isinstance(fonction, ast.Attribute) else "")
                assert nom not in {"print", "open", "exit", "quit"}, \
                    f"appel interdit {nom} ligne {noeud.lineno}"

    def test_le_module_n_importe_jamais_l_organe(self):
        importes = set()
        for noeud in ast.walk(_arbre(MODULE)):
            if isinstance(noeud, ast.Import):
                importes.update(alias.name for alias in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                importes.add(noeud.module or "")
        assert "knot_anymoves_search" not in importes

    def test_random_seulement_par_graine(self):
        # le seul usage de `random` doit etre un Random(seed) local : aucune
        # source non seedee (random.choice / random.random) ni entree systeme.
        appels = [
            noeud for noeud in ast.walk(_arbre(MODULE))
            if isinstance(noeud, ast.Call)
            and isinstance(noeud.func, ast.Attribute)
            and isinstance(noeud.func.value, ast.Name)
            and noeud.func.value.id == "random"
        ]
        assert appels, "push_chain doit bien utiliser random.Random"
        assert all(appel.func.attr == "Random" for appel in appels)
        assert all(len(appel.args) == 1 for appel in appels)


# ---------------------------------------------------------------------------
# L'organe importe, ne redefinit pas
# ---------------------------------------------------------------------------
class TestOrgane:
    def test_l_organe_ne_redefinit_aucune_fonction_deplacee(self):
        definies = {
            noeud.name for noeud in _arbre(ORGANE).body
            if isinstance(noeud, ast.FunctionDef)
        }
        redefinies = sorted(definies & set(FONCTIONS_DEPLACEES))
        assert not redefinies, (
            "l'organe redefinit une fonction deplacee dans "
            "knot_anymoves_search_core.py : " + ", ".join(redefinies)
        )

    def test_l_organe_expose_les_noms_du_module(self):
        for nom in FONCTIONS_DEPLACEES:
            assert hasattr(core, nom), f"fonction absente du module : {nom}"
            assert hasattr(organe, nom), \
                f"nom absent de l'espace de noms de l'organe : {nom}"
            assert getattr(organe, nom) is getattr(core, nom), \
                f"l'organe n'expose pas l'objet du module pour {nom}"

    def test_l_organe_expose_types_et_constante(self):
        assert organe.Crossing is core.Crossing
        assert organe.Diagram is core.Diagram
        assert organe.MOVE_KINDS is core.MOVE_KINDS
        assert organe.UNKNOT == core.UNKNOT
        assert organe.EMPTY0 == core.EMPTY0

    def test_l_organe_importe_effectivement_du_module(self):
        importes = set()
        for noeud in _arbre(ORGANE).body:
            if isinstance(noeud, ast.ImportFrom):
                if noeud.module == "knot_anymoves_search_core":
                    importes.update(alias.name for alias in noeud.names)
        manquants = sorted(set(FONCTIONS_DEPLACEES) - importes)
        assert not manquants, (
            "l'organe n'importe pas du module : " + ", ".join(manquants)
        )
