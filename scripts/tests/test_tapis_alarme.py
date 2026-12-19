"""Alarme de monoculture (#29540, T3-b) : D.4 point 4 -- seuils top 1 / top 10 /
famille, exclusion des producteurs bonus, et exclusion de l'issue ou de la
famille fautive au tirage suivant jusqu'au retour sous le seuil."""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import tapis_alarme as ta
import tapis_simple as ts

MAINTENANT = "2026-11-30T08:00:00Z"
FUSION = "2026-11-30T01:00:00Z"  # dans la fenetre 24 h de MAINTENANT
APRES = "2026-12-01T09:00:00Z"   # +25 h : la fenetre glissee a vide le compteur


def issue(n: int, cree: str, titre: str = "", labels=()) -> dict:
    return {"number": n, "title": titre or f"issue {n}", "createdAt": cree,
            "updatedAt": cree, "labels_noms": list(labels)}


def pr(n: int, fusion: str | None, titre: str = "x", corps: str = "") -> dict:
    return {"number": n, "title": titre, "body": corps, "mergedAt": fusion,
            "createdAt": fusion or "2026-11-01T00:00:00Z",
            "updatedAt": fusion or "2026-11-01T00:00:00Z",
            "closingIssuesReferences": {"nodes": []}}


def cache(*entrees: list) -> dict:
    """Un cache ``recentes`` : entrees ``[quand, cibles]`` ou ``[quand, cibles, siege]``."""
    return {i: e for i, e in enumerate(entrees)}


# --- denominateur hors bonus --------------------------------------------------

def test_producteurs_bonus_hors_denominateur():
    # 30 fusions normales, une par issue : denom 30 -> top 10 a 33 % (silencieux).
    entrees = []
    for i in range(35):
        siege = "myia-ai-01:vllm" if i < 5 else "myia-po-2023:CoursIA-2"
        cible = 1000 + i if i < 5 else 2000 + i
        entrees.append([FUSION, [cible], siege])
    m = ta.mesurer(cache(*entrees), MAINTENANT, 24)
    assert m["fusions"] == 35 and m["bonus_ecartes"] == 5 and m["hors_bonus"] == 30
    assert m["active"] is False and m["top1"] == 0.033
    # Les fusions bonus ne portent pas les parts : #1000..#1004 absent du top.
    assert all(p["numero"] >= 2000 for p in m["top"])


def test_role_bonus_derive_exclu():
    # Le siege nomme du plan et le role derive (branch ``bonus:*``) tombent ensemble.
    assert ta.est_producteur_bonus("myia-ai-01:nb-coder")
    assert ta.est_producteur_bonus("bonus:vibe")
    assert ta.est_producteur_bonus("myia-po-2028:claudish")
    assert not ta.est_producteur_bonus("myia-po-2023:CoursIA-2")
    assert not ta.est_producteur_bonus(None)


# --- les trois seuils ----------------------------------------------------------

def test_top1_en_alarme():
    entrees = [[FUSION, [42 if k < 3 else 2000 + k], "myia-po-2023:CoursIA-2"]
               for k in range(12)]
    m = ta.mesurer(cache(*entrees), MAINTENANT, 24)
    assert m["active"] is True and m["top1"] == 0.25
    assert m["fautifs"]["issues"][0] == 42 and 42 in m["fautifs"]["issues"]
    assert any("top 1 #42" in motif for motif in m["motifs"])


def test_top10_en_alarme():
    # 10 issues x 2 fusions = 20 : top1 a 10 % (pas au-dessus), top10 a 100 %.
    entrees = [[FUSION, [3000 + k // 2], "myia-po-2023:CoursIA-2"] for k in range(20)]
    m = ta.mesurer(cache(*entrees), MAINTENANT, 24)
    assert m["top1"] == 0.10 and m["active"] is True and m["top10"] == 1.0
    assert sorted(m["fautifs"]["issues"]) == list(range(3000, 3010))
    assert any("top 10" in motif for motif in m["motifs"])


def test_famille_en_alarme():
    parents = {101: 500, 102: 500, 104: 500, 103: 501}
    cibles = [101, 101, 102, 102, 104] + [4000 + k for k in range(15)]
    entrees = [[FUSION, [c], "myia-po-2023:CoursIA-2"] for c in cibles]
    m = ta.mesurer(cache(*entrees), MAINTENANT, 24, parents=parents)
    # Famille 500 : 5 fusions sur 20 = 25 % > 20 % ; #103 (parent 501) hors famille.
    assert m["famille"] == {"parent": 500, "fusions": 5, "part": 0.25}
    assert 500 in m["fautifs"]["familles"]
    assert ta.membres_famille(parents, [500], [101, 102, 103]) == [101, 102]
    assert ta.membres_famille(None, [500], [101]) == []


# --- persistance et exclusion au tirage ----------------------------------------

def _pool():
    return [issue(42, "2026-06-01T00:00:00Z"), issue(43, "2026-06-02T00:00:00Z"),
            issue(44, "2026-06-03T00:00:00Z")]


def _prs_cible_42():
    """40 fusions dans les 24 h, dont 5 sur #42 : top1 = 12,5 % -> alarme ;
    top10 = 35 % reste sous son seuil, la fautif unique est #42."""
    prs = []
    for k in range(40):
        cible = 42 if k < 5 else 2000 + k
        prs.append(pr(900 + k, f"2026-11-29T12:{k:02d}:00Z", titre=f"Docs(nb,#{cible}): x"))
    return prs


def faux_lecteur(prs):
    def lire(ordre_, curseur, taille):
        tri = sorted((p for p in prs if p.get("mergedAt")),
                     key=lambda p: p["updatedAt"], reverse=True)
        debut = int(curseur or 0)
        page = tri[debut:debut + taille]
        return page, {"hasNextPage": debut + len(page) < len(tri),
                      "endCursor": str(debut + len(page))}
    return lire


def test_l_alarme_exclut_l_issue_au_tirage_suivant(tmp_path):
    r1 = ts.tirer(10, _pool(), tmp_path, faux_lecteur(_prs_cible_42()),
                  maintenant=MAINTENANT)
    assert r1["alarme"]["active"] is True
    assert r1["alarme"]["exclues"] == []  # le tirage courant ne s'exclut pas lui-meme
    assert 42 in [g["numero"] for g in r1["grains"]]
    r2 = ts.tirer(10, _pool(), tmp_path, faux_lecteur(_prs_cible_42()),
                  maintenant=MAINTENANT)
    assert r2["alarme"]["exclues"] == [42]
    assert 42 not in [g["numero"] for g in r2["grains"]]
    assert 43 in [g["numero"] for g in r2["grains"]]


def test_le_retour_sous_le_seuil_leve_l_exclusion(tmp_path):
    r1 = ts.tirer(10, _pool(), tmp_path, faux_lecteur(_prs_cible_42()),
                  maintenant=MAINTENANT)
    assert r1["alarme"]["active"] is True
    assert ta.charger(tmp_path)["issues"] == [42]
    # La fenetre glisse : la mesure retombe, mais le tirage courant applique
    # encore l'etat persiste ; c'est le tirage suivant qui voit la liste videe.
    r2 = ts.tirer(10, _pool(), tmp_path, faux_lecteur([]), maintenant=APRES)
    assert r2["alarme"]["active"] is False
    assert r2["alarme"]["exclues"] == [42]
    assert ta.charger(tmp_path) == {"issues": [], "familles": []}
    r3 = ts.tirer(10, _pool(), tmp_path, faux_lecteur([]), maintenant=APRES)
    assert r3["alarme"]["exclues"] == []
    assert 42 in [g["numero"] for g in r3["grains"]]


def test_exclusion_de_famille_au_tirage(tmp_path):
    parents = {42: 500, 43: 500}
    ta.sauver(tmp_path, {"fautifs": {"issues": [], "familles": [500]}}, MAINTENANT)
    r = ts.tirer(10, _pool(), tmp_path, faux_lecteur([]), maintenant=MAINTENANT,
                 parents=parents)
    assert r["alarme"]["exclues"] == [42, 43]
    assert all(g["numero"] == 44 for g in r["grains"])


# --- compatibilites -------------------------------------------------------------

def test_entrees_sans_siege_sont_tolerees():
    entrees = [[FUSION, [7000 + k]] for k in range(3)]  # forme anterieure a T3-b
    m = ta.mesurer(cache(*entrees), MAINTENANT, 24)
    assert m["fusions"] == 3 and m["sieges_inconnus"] == 3
    assert m["bonus_ecartes"] == 0 and m["hors_bonus"] == 3


def test_la_forme_de_concentration_est_conservee():
    etat = ts.historique_vide()
    for k in range(3):
        ts.noter(etat, pr(900 + k, f"2026-11-30T0{k}:00:00Z",
                          titre="Docs(nb,#13410): densite"), MAINTENANT)
    ts.noter(etat, pr(910, "2026-11-29T12:00:00Z", titre="Add(x,#13): a"), MAINTENANT)
    c = ts.concentration(etat, MAINTENANT)
    assert c["fusions"] == 4
    assert c["top"][0] == {"numero": 13410, "fusions": 3, "part": 0.75}


def test_le_texte_porte_l_alarme(tmp_path):
    r = ts.tirer(10, _pool(), tmp_path, faux_lecteur(_prs_cible_42()),
                 maintenant=MAINTENANT)
    texte = ts.texte(r)
    assert "Alarme monoculture" in texte
    assert "#42" in texte