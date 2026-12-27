"""Tests de la ligne de couverture D.7 du tapis simple (#29540, T5).

``scripts/coordination/tapis_couverture.py`` mesure les metriques de D.7
(``docs/reference/tapis-historique.md``) sur les actives non retenues et rend
un verdict par seuil puis un verdict global. Le module est PUR : ni disque, ni
reseau, ni horloge ; il n'importe que ``datetime``, et la decision (attente,
echeance) lui est fournie par ``tapis_simple_decision``.

Ce fichier verifie :

- la PURETE du module sur son arbre syntaxique, avec un temoin negatif ;
- le REJEU des chiffres figes du 30/11 (fixture ``couverture_d7_3011.json``) :
  chaque metrique retombe sur le chiffre publie de D.7, avec son verdict, et la
  ligne de tableau de bord est exactement celle figee, bornee a 240 caracteres ;
- les SEUILS, strictement depasses (egal n'est pas depasse), sur de petits pools ;
- le cas sans active, la concentration absente (non_mesuree, jamais devinee) ;
- le RACCORDEMENT : ``couverture`` porte ``d7``, le texte le rend, et
  ``tirer --dashboard-line`` n'imprime que cette ligne.

Run: python -m pytest scripts/tests/test_tapis_couverture.py -q
"""
from __future__ import annotations

import ast
import json
import sys
from datetime import datetime, timedelta
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
COORDINATION = SCRIPTS / "coordination"
MODULE_PATH = COORDINATION / "tapis_couverture.py"
FIXTURE = TESTS / "fixtures" / "tapis" / "couverture_d7_3011.json"

for _dossier in (SCRIPTS, COORDINATION):
    if str(_dossier) not in sys.path:
        sys.path.insert(0, str(_dossier))

import tapis_couverture as tc  # noqa: E402
import tapis_simple as ts  # noqa: E402
import tapis_simple_decision as decision  # noqa: E402

MAINTENANT = "2026-11-30T08:00:00Z"


# --- la purete, sur l'arbre syntaxique ---------------------------------------

MODULES_AUTORISES = {"__future__", "datetime"}
APPELS_INTERDITS = {
    "open", "print", "exec", "eval", "compile", "__import__", "input", "sleep",
    "system", "run", "Popen", "urlopen", "urlretrieve", "getLogger",
    "read_text", "write_text", "read_bytes", "write_bytes", "mkdir", "unlink",
    "rmtree", "remove", "rename", "listdir", "is_file", "exists", "glob",
    "now", "utcnow", "today", "time", "monotonic", "time_ns",
}


def _violations(arbre: ast.Module) -> list[str]:
    fautes: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] not in MODULES_AUTORISES:
                    fautes.append("import interdit : " + alias.name)
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] not in MODULES_AUTORISES:
                fautes.append("import interdit : " + (noeud.module or ""))
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            base = nom.rsplit(".", 1)[-1]
            if nom in APPELS_INTERDITS or base in APPELS_INTERDITS:
                fautes.append("appel interdit : " + nom + "()")
    return fautes


def test_le_module_est_pur_sur_son_arbre_syntaxique():
    assert _violations(ast.parse(MODULE_PATH.read_text(encoding="utf-8"))) == []


def test_le_controle_de_purete_rougit_sur_un_module_sabote():
    sabote = ast.parse("import os\n\ndef f():\n    open('x')\n    return datetime.now()\n")
    fautes = _violations(sabote)
    assert any("import interdit" in f for f in fautes)
    assert any("appel interdit" in f for f in fautes)


# --- le rejeu des chiffres figes du 30/11 ------------------------------------

def _dataset(fx: dict):
    """Le pool du 30/11 reconstitue depuis la fixture (chiffres de D.7 / C.3)."""
    now = fx["date"]
    d0 = datetime.strptime(now[:10], "%Y-%m-%d").date()

    def jour(j: int) -> str:
        return (d0 - timedelta(days=j)).strftime("%Y-%m-%d")

    pool = fx["pool"]
    servables: list[dict] = []
    par_issue: dict[int, list] = {}
    recentes: dict[int, list] = {}
    nums: list[int] = []
    compteur = {"n": 1000}

    def ajouter(cree: str) -> int:
        compteur["n"] += 1
        num = compteur["n"]
        servables.append({"number": num, "title": f"issue {num}", "createdAt": cree,
                          "updatedAt": cree, "labels_noms": []})
        nums.append(num)
        return num

    for _ in range(pool["recentes_7j"]["issues"]):
        num = ajouter(jour(60) + "T00:00:00Z")
        par_issue[num] = [jour(pool["recentes_7j"]["age_pr_j"]) + "T10:00:00Z", 900000 + num]
    for _ in range(pool["jamais_servies_7j"]["issues"]):
        ajouter(jour(pool["jamais_servies_7j"]["age_creation_j"]) + "T10:00:00Z")
    for cle in ("echues_anciennes", "retard_max"):
        for _ in range(pool[cle]["issues"]):
            num = ajouter(jour(200) + "T00:00:00Z")
            par_issue[num] = [jour(pool[cle]["retard_j"] + 7) + "T12:00:00Z", 900000 + num]
    for _ in range(pool["jeunes"]["issues"]):
        ajouter(jour(pool["jeunes"]["age_creation_j"]) + "T10:00:00Z")

    rep = pool["repetitions_7j"]
    cibles = nums[:rep["distinctes"]]
    quand = jour(1) + "T10:00:00Z"
    k = 0
    for num in cibles:  # une citation par issue distincte
        k += 1
        recentes[900000 + k] = [quand, [num]]
    for j in range(rep["citations"] - rep["distinctes"]):  # puis les repetitions
        k += 1
        recentes[900000 + k] = [quand, [cibles[j % len(cibles)]]]
    return servables, {"par_issue": par_issue, "recentes": recentes}


def test_rejeu_des_chiffres_figes_du_30_11():
    fx = json.loads(FIXTURE.read_text(encoding="utf-8"))
    servables, etat = _dataset(fx)
    r = tc.mesurer(servables, etat, {}, None, fx["date"], fx["concentration"],
                   attente=decision.attente, echeance_de=decision.echeance_de)
    att = fx["attendu"]
    m = r["metriques"]
    assert r["actives"] == att["actives"]
    for nom in ("actives_echues", "avancees_moins_7j", "jamais_servies_7j"):
        for cle in att[nom]:
            assert m[nom][cle] == att[nom][cle], (nom, cle, m[nom][cle])
    assert m["retard_maximal_j"]["valeur"] == att["retard_maximal_j"]["valeur"]
    assert m["retard_maximal_j"]["verdict"] == att["retard_maximal_j"]["verdict"]
    assert r["retard_median_j"] == att["retard_median_j"]
    for cle in ("top1", "top10", "verdict"):
        assert m["concentration_24h"][cle] == att["concentration_24h"][cle]
    for cle in ("valeur", "citations", "distinctes", "part", "verdict"):
        assert m["repetitions_7j"][cle] == att["repetitions_7j"][cle]
    assert r["verdict"] == att["verdict"]
    assert r["rouges"] == att["rouges"] and r["oranges"] == att["oranges"]
    assert r["non_mesurees"] == att["non_mesurees"]
    ligne = tc.ligne(r)
    assert ligne == att["ligne"]
    assert len(ligne) <= tc.BORNE_LIGNE


# --- les seuils, strictement depasses ----------------------------------------

def _issue(n: int, cree: str) -> dict:
    return {"number": n, "title": f"issue {n}", "createdAt": cree,
            "updatedAt": cree, "labels_noms": []}


def _mesurer(actives, concentration=None, par_issue=None, recentes=None):
    etat = {"par_issue": par_issue or {}, "recentes": recentes or {}}
    conc = concentration if concentration is not None else {"top1": 0.0, "top10": 0.0}
    return tc.mesurer(actives, etat, {}, None, MAINTENANT, conc,
                      attente=decision.attente, echeance_de=decision.echeance_de)


def _jour(j: int) -> str:
    return (datetime.strptime(MAINTENANT[:10], "%Y-%m-%d").date()
            - timedelta(days=j)).strftime("%Y-%m-%d")


def test_le_seuil_des_actives_echues_est_strictement_depasse():
    for k, attendu in ((1, "vert"), (2, "orange"), (3, "rouge")):
        actives = [_issue(100 + i, _jour(20) + "T00:00:00Z") for i in range(k)]
        actives += [_issue(200 + i, _jour(1) + "T00:00:00Z") for i in range(10 - k)]
        r = _mesurer(actives)
        assert r["metriques"]["actives_echues"]["verdict"] == attendu, (k, r["metriques"]["actives_echues"])


def test_le_seuil_des_avancees_7j_est_strictement_depasse():
    for k, attendu in ((8, "vert"), (7, "orange"), (5, "rouge")):
        actives = [_issue(100 + i, _jour(60) + "T00:00:00Z") for i in range(10)]
        par_issue = {100 + i: [_jour(3) + "T10:00:00Z", 900 + i] for i in range(k)}
        r = _mesurer(actives, par_issue=par_issue)
        assert r["metriques"]["avancees_moins_7j"]["verdict"] == attendu, (k, r["metriques"]["avancees_moins_7j"])


def test_le_seuil_des_jamais_servies_est_strictement_depasse():
    for k, attendu in ((5, "vert"), (6, "orange"), (16, "rouge")):
        actives = [_issue(100 + i, _jour(20) + "T00:00:00Z") for i in range(k)]
        r = _mesurer(actives)
        assert r["metriques"]["jamais_servies_7j"]["verdict"] == attendu, (k, r["metriques"]["jamais_servies_7j"])


def test_le_seuil_de_concentration_combine_top1_et_top10():
    actives = [_issue(100, _jour(1) + "T00:00:00Z")]
    assert _mesurer(actives, {"top1": 0.10, "top10": 0.40})["metriques"]["concentration_24h"]["verdict"] == "vert"
    assert _mesurer(actives, {"top1": 0.11, "top10": 0.10})["metriques"]["concentration_24h"]["verdict"] == "orange"
    assert _mesurer(actives, {"top1": 0.21, "top10": 0.10})["metriques"]["concentration_24h"]["verdict"] == "rouge"
    assert _mesurer(actives, {"top1": 0.05, "top10": 0.41})["metriques"]["concentration_24h"]["verdict"] == "orange"
    assert _mesurer(actives, {"top1": 0.05, "top10": 0.51})["metriques"]["concentration_24h"]["verdict"] == "rouge"


def test_le_seuil_des_repetitions_7j_est_strictement_depasse():
    actives = [_issue(100 + i, _jour(1) + "T00:00:00Z") for i in range(3)]
    quand = _jour(1) + "T10:00:00Z"
    partage = {900 + k: [quand, [100 + k % 3]] for k in range(6)}  # 6 citations, 3 distinctes
    assert _mesurer(actives, recentes=partage)["metriques"]["repetitions_7j"]["verdict"] == "vert"
    partage[906] = [quand, [100]]  # 7 citations, 3 distinctes : 4/7 = 57 % > 50 %
    r = _mesurer(actives, recentes=partage)
    assert r["metriques"]["repetitions_7j"]["valeur"] == 4
    assert r["metriques"]["repetitions_7j"]["verdict"] == "orange"


def test_sans_active_le_pool_ne_rougit_pas_et_ne_leve_pas():
    r = _mesurer([], {"top1": 0.0, "top10": 0.0})
    assert r["actives"] == 0 and r["verdict"] == "vert"
    assert r["non_mesurees"] == ["tete_bloquee", "tampons_echus_non_relus"]


def test_concentration_absente_est_non_mesuree_jamais_devinee():
    actives = [_issue(100, _jour(1) + "T00:00:00Z")]
    r = _mesurer(actives, {"marque": 1})
    assert r["metriques"]["concentration_24h"]["verdict"] == "non_mesuree"
    assert "concentration_24h" in r["non_mesurees"]
    assert "conc. 24h non mesuree" in tc.ligne(r)


def test_la_ligne_reste_bornee_a_240_meme_sur_des_chiffres_longs():
    actives = [_issue(100 + i, _jour(1200 + i) + "T00:00:00Z") for i in range(9999)]
    r = _mesurer(actives, {"top1": 1.0, "top10": 1.0})
    ligne = tc.ligne(r)
    assert len(ligne) <= tc.BORNE_LIGNE
    assert ligne.startswith("Couverture D.7 [ROUGE] : ")


# --- le raccordement ----------------------------------------------------------

def _faux_lecteur(prs: list[dict]):
    def lire(ordre_, curseur, taille):
        cle = "updatedAt" if ordre_ == "UPDATED_AT" else "createdAt"
        tri = sorted((p for p in prs if p.get("mergedAt")), key=lambda p: p[cle], reverse=True)
        debut = int(curseur or 0)
        page = tri[debut:debut + taille]
        fin = debut + len(page)
        return page, {"hasNextPage": fin < len(tri), "endCursor": str(fin)}
    return lire


def test_le_tirage_porte_d7_et_le_texte_le_rend(tmp_path):
    issues = [_issue(11, "2026-06-01T00:00:00Z")]
    r = ts.tirer(1, issues, tmp_path, _faux_lecteur([]), maintenant=MAINTENANT)
    assert r["couverture"]["d7"]["actives"] == 1
    texte = ts.texte(r)
    assert "Couverture D.7 [ROUGE] :" in texte
    assert texte.count("Couverture D.7") == 1


def test_dashboard_line_n_imprime_que_la_ligne(monkeypatch, tmp_path, capsys):
    monkeypatch.setattr(ts, "lister_issues", lambda: [_issue(11, "2026-01-10T00:00:00Z")])
    monkeypatch.setattr(ts, "store_dir", lambda: tmp_path)
    monkeypatch.setattr(ts, "projet_cible", lambda: None)
    monkeypatch.setattr(ts.tapis_tampon, "decisions_gh", lambda *a, **k: ({}, []))
    monkeypatch.setattr(ts, "lister_prs_ouvertes_gh", list)
    monkeypatch.setattr(ts, "lire_page_gh", lambda *a, **k: ([], {"hasNextPage": False}))
    monkeypatch.setattr(ts, "lister_parents", lambda: {})
    assert ts.main(["tirer", "--dashboard-line"]) == 0
    lignes = [l for l in capsys.readouterr().out.splitlines() if l.strip()]
    assert len(lignes) == 1
    assert lignes[0].startswith("Couverture D.7 [")
    assert len(lignes[0]) <= tc.BORNE_LIGNE
    assert "Tapis simple," not in lignes[0]