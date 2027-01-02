"""Temoins des trois accelerations de la passe ``merge_ready`` (#25510).

Mesure du 22/12, une passe de 22 min 58 s sur 241 PRs :

- 201 PRs jamais approuvees visitees une par une : 10 min 26 s, pour n'en
  fusionner aucune ;
- UNE PR approuvee mais bloquee : 9 min 14 s, presque tout dans l'index de
  pile, construit avant de lire qu'elle etait bloquee ;
- l'arbre combine local, sur une machine saturee : 1 461 s pour deux PRs
  approuvees, deux delais depasses, aucune fusion.

Les gardes, elles, ne bougent pas : chaque temoin de dispense est double du
cas voisin ou la PR garde sa visite ou son test. Aucun reseau.
"""

from __future__ import annotations

import datetime as dt
import json
import subprocess
import sys

import pytest

import install_merge_ready_task as tache
import scripts.tests.test_merge_ready as organ
from scripts.tests.test_merge_ready import ScriptedRunner, run_organ
from scripts.tests.test_merge_ready_priority import (
    HEAD,
    HEAD_MOVED,
    HUMAIN,
    ORG,
    PriorityRunner,
    ServeurPriorite,
    _fusions,
    _index_de_pile_vide,
    _noeud,
    _page,
    _revue,
    _vues,
)


@pytest.fixture(autouse=True)
def index_de_pile(monkeypatch) -> list[int]:
    """Porte STACK injectee (aucun git), et COMPTEE."""
    constructions: list[int] = []

    def construire() -> dict:
        constructions.append(1)
        return _index_de_pile_vide()

    monkeypatch.setattr(ORG.gate, "default_stack_index", construire)
    monkeypatch.setattr(
        ORG, "_PILE_CONSTRUCTION",
        {"evenement": None, "resultat": None, "echeance": None},
        raising=False,
    )
    return constructions


def _lu(pr: int, voix: dict | None = None, *, brouillon: bool = False,
        decision: str | None = None, **kwargs) -> dict:
    """Un noeud portant les deux champs que l'ecart sans visite exige."""
    return {**_noeud(pr, voix, **kwargs),
            "isDraft": brouillon, "reviewDecision": decision}


def _passe(tmp_path, noeuds, approuvees=(), extra=(), **kwargs):
    prs = tuple(n["number"] for n in noeuds)
    runner = PriorityRunner(
        serveur=ServeurPriorite({None: _page(noeuds)}),
        prs=prs, views=_vues(prs, set(approuvees)), **kwargs,
    )
    rc, lignes, _ = run_organ(tmp_path, runner, extra=extra)
    return rc, lignes, runner


def _vues_lues(runner: ScriptedRunner) -> list[int]:
    return [int(c[3]) for c in runner.cmds() if c[:3] == ["gh", "pr", "view"]]


# --- 1. les PRs jamais approuvees : une ligne de journal, aucune visite ---------


def test_une_pr_jamais_approuvee_est_ecartee_sans_visite(tmp_path):
    rc, lignes, runner = _passe(tmp_path, [
        _lu(101), _lu(102, brouillon=True), _lu(103, {HUMAIN: [_revue()]}),
    ], approuvees={103}, extra=("--apply",))

    assert rc == 0
    assert _vues_lues(runner) == [103], "seule la PR approuvee est visitee"
    assert [(r["pr"], r["verdict"], r["reason"]) for r in lignes[1:]] == [
        (101, "skipped", "no-coordinator-approval"), (102, "skipped", "draft"),
    ]
    assert {r["head"] for r in lignes} == {HEAD}
    assert len(_fusions(runner)) == 1


@pytest.mark.parametrize("revue", [
    _revue(etat="CHANGES_REQUESTED"),
    _revue(etat="COMMENTED", corps="VERDICT: CONCERNS\npoint a reprendre"),
], ids=["etat-reel", "verdict-en-corps"])
def test_une_pr_refusee_par_le_coordinateur_a_son_motif(tmp_path, revue):
    """#33864 : la lecture groupee distingue la PR refusee de la PR jamais lue."""
    rc, lignes, runner = _passe(tmp_path, [_lu(101, {HUMAIN: [revue]})], extra=("--apply",))

    assert rc == 0
    assert _vues_lues(runner) == [], "une PR refusee ne se visite pas"
    assert [(r["pr"], r["verdict"], r["reason"]) for r in lignes] == [
        (101, "skipped", "coordinator-changes-requested"),
    ]


@pytest.mark.parametrize("cas, noeud", [
    ("champ-absent", _noeud(101)),
    ("lecture-tronquee", _lu(101, totaux={HUMAIN: 99})),
    ("approuvee-ailleurs", _lu(101, {HUMAIN: [_revue(oid=HEAD_MOVED)]})),
    ("github-la-dit-approuvee", _lu(101, decision="APPROVED")),
])
def test_au_moindre_doute_la_pr_garde_sa_visite(tmp_path, cas, noeud):
    rc, lignes, runner = _passe(tmp_path, [noeud])

    assert rc == 0
    assert _vues_lues(runner) == [101], cas
    assert len(lignes) == 1


def test_une_lecture_groupee_en_panne_n_ecarte_personne(tmp_path):
    serveur = ServeurPriorite({None: _page([_lu(101), _lu(102)])})
    serveur.rc[None] = 1
    runner = PriorityRunner(serveur=serveur, prs=(101, 102), views=_vues((101, 102)))

    rc, lignes, _ = run_organ(tmp_path, runner)

    assert rc == 0
    assert _vues_lues(runner) == [101, 102]
    assert len(lignes) == 2


def test_les_ecartees_passent_apres_toute_pr_qui_demande_une_visite(tmp_path):
    _, lignes, _ = _passe(tmp_path, [
        _lu(101), _lu(102, {HUMAIN: [_revue(oid=HEAD_MOVED)]}),
        _lu(103, {HUMAIN: [_revue()]}),
    ], approuvees={103})

    assert [r["pr"] for r in lignes] == [103, 102, 101]


def test_une_retenue_garde_son_motif(tmp_path):
    (tmp_path / "hold.txt").write_text("101 attendre la relecture\n", encoding="utf-8")
    _, lignes, runner = _passe(
        tmp_path, [_lu(101)], extra=("--hold-file", str(tmp_path / "hold.txt")))

    assert lignes[0]["reason"].startswith("hold:")
    assert _vues_lues(runner) == []


def test_le_bilan_compte_les_ecartees(tmp_path, capsys):
    _passe(tmp_path, [_lu(101), _lu(102)], extra=("--json",))
    assert organ._payload(capsys)["priority"]["set_aside"] == 2

    _passe(tmp_path, [_lu(101), _lu(102)])
    ligne = next(l for l in capsys.readouterr().out.splitlines()
                 if l.startswith("priorite :"))
    assert ligne.endswith("2 ecartee(s) sans visite")


def test_la_requete_demande_les_deux_champs_de_l_ecart():
    assert "isDraft" in ORG.PRIORITE_QUERY
    assert "reviewDecision" in ORG.PRIORITE_QUERY


# --- 2. l'index de pile ne se construit que pour une PR fusionnable --------------


@pytest.mark.parametrize("cas, kwargs, motif", [
    ("bloquee", {"pulls": [{"mergeable_state": "blocked", "head": {"sha": HEAD}}]},
     "mergeable-state:blocked"),
    ("reserve-b0", {"nits_rc": 1}, "b0-organ-blocked"),
])
def test_une_pr_approuvee_mais_bloquee_ne_paie_pas_l_index_de_pile(
    tmp_path, index_de_pile, cas, kwargs, motif
):
    _, lignes, _ = _passe(
        tmp_path, [_lu(103, {HUMAIN: [_revue()]})], approuvees={103}, **kwargs)

    assert lignes[0]["reason"] == motif
    assert lignes[0]["stack"] is None, "un etat non mesure ne se dit pas mesure"
    assert index_de_pile == []


def test_une_pr_fusionnable_passe_toujours_la_porte_de_pile(tmp_path, index_de_pile):
    _, lignes, _ = _passe(
        tmp_path, [_lu(103, {HUMAIN: [_revue()]})], approuvees={103})

    assert lignes[0]["verdict"] == "would-merge"
    assert lignes[0]["stack"] == "measured"
    assert index_de_pile == [1]


# --- 3. un lot vert couvre l'arbre combine local ---------------------------------


def _statut(etat: str = "success", heures: float = 1.0,
            contexte: str = ORG.LOT_CONTEXTE, auteur: str = HUMAIN) -> dict:
    pose = dt.datetime.now(dt.timezone.utc) - dt.timedelta(hours=heures)
    return {"context": contexte, "state": etat, "creator": {"login": auteur},
            "updated_at": pose.strftime("%Y-%m-%dT%H:%M:%SZ")}


#: `premerge_combined_check.py` : pytest coupe a son delai (cas #33172).
DELAI = {"combined_rc": 2,
         "combined_stdout": json.dumps({"verdict": "UNREADABLE", "reason": "timeout",
                                        "output_tail": "test session starts"})}
ROUGE = {"combined_rc": 1,
         "combined_stdout": json.dumps({"verdict": "RED", "failed": ["t.py::test_x"]})}


# Les fixtures se construisent dans le corps du test, pas dans la liste de
# parametrage : celle-ci est evaluee a la collecte, avant que freezeclock
# installe l'horloge gelee, et des `updated_at` poses au moment reel
# deviendraient perimes de 366 jours sous gel (#36374).
@pytest.mark.parametrize("cas, spec, organe, joue, verdict", [
    ("lot-recent", [{}], ROUGE, False, "would-merge"),
    ("lot-ancien-delai", [{"heures": 9}], DELAI, True, "would-merge"),
    ("lot-ancien-rouge", [{"heures": 9}], ROUGE, True, "skipped"),
    ("lot-rouge", [{"etat": "failure"}], DELAI, True, "skipped"),
    ("lot-en-cours", [{"etat": "pending"}], DELAI, True, "skipped"),
    ("autre-contexte", [{"contexte": "PR gate"}], DELAI, True, "skipped"),
    ("aucun-lot", None, DELAI, True, "skipped"),
    ("date-illisible", [{"illisible": True}], DELAI, True, "skipped"),
    ("date-dans-le-futur", [{"heures": -2}], DELAI, True, "skipped"),
    ("pose-par-un-autre", [{"auteur": "github-actions[bot]"}], ROUGE, True, "skipped"),
    ("rouge-apres-un-vert", [{"etat": "failure"}, {"heures": 2}], ROUGE, True, "skipped"),
])
def test_ce_que_le_lot_change_a_l_arbre_combine(
    tmp_path, cas, spec, organe, joue, verdict
):
    if spec is None:
        statuts = []
    else:
        statuts = []
        for kwargs in spec:
            statut = _statut(**{k: v for k, v in kwargs.items()
                                if k != "illisible"})
            if kwargs.get("illisible"):
                statut = {**statut, "updated_at": "hier"}
            statuts.append(statut)
    _, lignes, runner = _passe(
        tmp_path, [_lu(103, {HUMAIN: [_revue()]})], approuvees={103},
        statuts=statuts, **organe)

    joues = [c for c in runner.cmds()
             if len(c) > 1 and "premerge_combined_check.py" in c[1]]
    assert bool(joues) is joue, cas
    assert lignes[0]["verdict"] == verdict, (cas, lignes[0]["reason"])
    if verdict == "skipped":
        assert lignes[0]["reason"].startswith("combined-tree-")


def test_le_lot_joue_tous_les_tests_dont_il_dispense():
    """La dispense suppose que le lot rejoue `INTEGRITY_TESTS`.

    Le lot lance `scripts-tests.yml` : chaque fichier de la liste doit vivre sous un
    dossier de son bloc pytest litteral. Sinon un lot vert dispenserait d'un test
    qu'il n'a pas joue.
    """
    from census_test_reads_outside_filter import parse_pytest_targets
    from premerge_combined_check import INTEGRITY_TESTS

    racine = organ.mr.SCRIPTS_DIR.parent
    texte = (racine / ".github" / "workflows" / "scripts-tests.yml").read_text(
        encoding="utf-8")
    dossiers = tuple(c.rstrip("/") + "/" for c in parse_pytest_targets(texte))
    assert len(dossiers) > 10, "bloc pytest de scripts-tests.yml illisible"
    assert [t for t in INTEGRITY_TESTS
            if not t.startswith(dossiers)] == []


# --- 4. la tache planifiee : priorite normale -------------------------------------


def test_la_passe_reprend_sa_priorite_avant_tout_et_le_journalise(tmp_path, monkeypatch):
    monkeypatch.setattr(tache, "LOG_DIR", tmp_path)
    monkeypatch.setattr(tache, "priorite_normale", lambda: "normale")
    monkeypatch.setattr(tache, "sync_repo", lambda repo: (False, "arret du temoin"))

    assert tache.cmd_run(tmp_path) == 2
    assert "priorite du processus : normale" in next(
        tmp_path.glob("*.log")).read_text(encoding="utf-8")


@pytest.mark.skipif(sys.platform != "win32", reason="priorites Windows")
def test_la_passe_reprend_une_priorite_normale():
    """Processus ne « inferieur a la normale », comme le planificateur le fait."""
    code = (
        "import sys, ctypes; sys.path.insert(0, sys.argv[1]);"
        "import install_merge_ready_task as t;"
        "k = ctypes.WinDLL('kernel32'); k.GetCurrentProcess.restype = ctypes.c_void_p;"
        "k.GetPriorityClass.argtypes = (ctypes.c_void_p,);"
        "p = k.GetCurrentProcess(); avant = k.GetPriorityClass(p);"
        "dit = t.priorite_normale(); print(hex(avant), hex(k.GetPriorityClass(p)), dit)"
    )
    sortie = subprocess.run(
        [sys.executable, "-c", code, str(organ.mr.SCRIPTS_DIR / "coordination")],
        capture_output=True, encoding="utf-8", errors="replace", timeout=120,
        creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS,
    )
    assert sortie.stdout.split() == ["0x4000", "0x20", "normale"], sortie.stderr
