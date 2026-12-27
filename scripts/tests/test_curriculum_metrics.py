"""Tests de l'organe de mesure M1/M2 (issue #34547).

Fixture d'ecole : l'exemple synthetique §3 bis du document
docs/curriculum/metriques-pre-enregistrees.md (6 groupes fictifs).
Aucun identifiant reel n'apparait dans ces tests.
"""

from __future__ import annotations

import io
import json
import sys
from contextlib import redirect_stdout
from datetime import date, datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.curriculum.curriculum_metrics import (  # noqa: E402
    Fenetre,
    calculer,
    calculer_m1,
    calculer_m2,
    fenetres_actives,
    fenetres_civiles,
    main,
    rendre_markdown,
)

COURS = "CoursFictif"
CARNET_X = "Fictif/X.ipynb"


def _rec(groupe: str, created_at: str, carnet: str = CARNET_X, cours: str = COURS) -> dict:
    return {
        "group": groupe,
        "course": cours,
        "notebook": carnet,
        "created_at": created_at,
        "state": "open",
    }


def _fenetres_exemple() -> list[Fenetre]:
    return [
        Fenetre("S1", date(2026, 3, 2), date(2026, 3, 9)),
        Fenetre("S2", date(2026, 3, 9), date(2026, 3, 16)),
        Fenetre("S3", date(2026, 3, 16), date(2026, 3, 23)),
    ]


def _enregistrements_exemple() -> list[dict]:
    return [
        _rec("G1", "2026-03-03T10:00:00Z"),
        _rec("G2", "2026-03-04T10:00:00Z"),
        _rec("G3", "2026-03-05T10:00:00Z"),
        _rec("G4", "2026-03-06T10:00:00Z"),
        _rec("G1", "2026-03-10T10:00:00Z"),
        _rec("G2", "2026-03-11T10:00:00Z"),
        _rec("G5", "2026-03-12T10:00:00Z"),
        _rec("G1", "2026-03-17T10:00:00Z"),
        _rec("G6", "2026-03-18T10:00:00Z"),
    ]


def test_exemple_3bis_m1():
    lignes = calculer_m1(_enregistrements_exemple(), _fenetres_exemple(), 6)
    assert [(l["fenetre"], l["numerateur"], l["denominateur"]) for l in lignes] == [
        ("S1", 4, 6),
        ("S2", 3, 6),
        ("S3", None, None),
    ]
    assert [l["taux"] for l in lignes] == [0.6667, 0.5, None]
    # S3 compte 2 groupes < 3 : la cellule cours x fenetre est masquee
    # (document sections 1 et 4, comme M2).
    assert lignes[2]["masquee"] is True
    assert lignes[0]["masquee"] is False


def test_m1_cellule_sous_seuil_masquee():
    for effectif in (1, 2):
        recs = [_rec(f"G{i}", "2026-03-03T10:00:00Z") for i in range(effectif)]
        (ligne,) = calculer_m1(recs, _fenetres_exemple()[:1], 6)
        assert ligne["numerateur"] is None
        assert ligne["denominateur"] is None
        assert ligne["taux"] is None
        assert ligne["masquee"] is True


def test_exemple_3bis_m2_censure_et_seuil():
    lignes = calculer_m2(_enregistrements_exemple(), _fenetres_exemple())
    # Seule S1 est observable ; S2 et S3 sont censurees (deux dernieres).
    assert [l["fenetre"] for l in lignes] == ["S1"]
    ligne = lignes[0]
    # G3 et G4 decrochent : 2/4, mais 2 < 3 -> non publie (seuil section 1).
    assert ligne["numerateur"] is None
    assert ligne["denominateur"] is None
    assert ligne["masquee"] is True


def test_m2_decrochage_publie_si_seuil_atteint():
    recs = []
    for i in range(1, 6):
        recs.append(_rec(f"G{i}", "2026-03-03T10:00:00Z"))
    recs.append(_rec("G1", "2026-03-10T10:00:00Z"))
    recs.append(_rec("G1", "2026-03-17T10:00:00Z"))
    recs.append(_rec("G1", "2026-03-24T10:00:00Z"))
    fenetres = _fenetres_exemple() + [Fenetre("S4", date(2026, 3, 23), date(2026, 3, 30))]
    lignes = calculer_m2(recs, fenetres)
    s1 = next(l for l in lignes if l["fenetre"] == "S1")
    assert s1["numerateur"] == 4
    assert s1["denominateur"] == 5
    assert s1["taux"] == 0.8
    assert s1["masquee"] is False


def test_suppression_complementaire_une_seule_cellule():
    recs = []
    for i in range(1, 6):
        recs.append(_rec(f"A{i}", "2026-03-03T10:00:00Z", carnet="Fictif/X.ipynb"))
        recs.append(_rec(f"B{i}", "2026-03-03T10:00:00Z", carnet="Fictif/Y.ipynb"))
    recs.append(_rec("Z1", "2026-03-03T10:00:00Z", carnet="Fictif/Z.ipynb"))
    (ligne,) = calculer_m1(recs, _fenetres_exemple()[:1], 11)
    partition = ligne["par_carnet"]
    assert partition["cellules"] == {"Fictif/X.ipynb": 5, "Fictif/Y.ipynb": 5}
    assert partition["masquees"] == ["Fictif/Z.ipynb"]
    # Une seule cellule masquee : le total serait reconstituable par
    # difference -> masque aussi.
    assert partition["total"] is None


def test_suppression_complementaire_deux_cellules():
    recs = []
    for i in range(1, 6):
        recs.append(_rec(f"A{i}", "2026-03-03T10:00:00Z", carnet="Fictif/X.ipynb"))
        recs.append(_rec(f"B{i}", "2026-03-03T10:00:00Z", carnet="Fictif/Y.ipynb"))
    recs.append(_rec("Z1", "2026-03-03T10:00:00Z", carnet="Fictif/Z.ipynb"))
    recs.append(_rec("W1", "2026-03-03T10:00:00Z", carnet="Fictif/W.ipynb"))
    (ligne,) = calculer_m1(recs, _fenetres_exemple()[:1], 12)
    assert ligne["par_carnet"]["masquees"] == ["Fictif/W.ipynb", "Fictif/Z.ipynb"]
    # Deux cellules masquees : le total ne revele aucune cellule seule.
    assert ligne["par_carnet"]["total"] == 12


def test_seance_sans_exercice_exclue_de_m2():
    recs = _enregistrements_exemple()
    lignes = calculer_m2(recs, _fenetres_exemple(), seances_sans_exercice=[(COURS, "S2")])
    # S2 sans exercice : la fenetre suivante de S1 est une seance sans
    # exercice, donc S1 n'entre pas dans la mesure M2.
    assert lignes == []


def test_fenetres_actives_v11():
    recs = []
    for i in range(28):
        recs.append(_rec(f"S17-{i}", "2026-04-27T10:00:00Z"))  # S17
    for i in range(15):
        recs.append(_rec(f"S21-{i}", "2026-05-25T10:00:00Z"))  # S21
    for i in range(22):
        recs.append(_rec(f"S23-{i}", "2026-06-08T10:00:00Z"))  # S23
    recs.append(_rec("seul1", "2026-05-04T10:00:00Z"))  # semaine a 2 groupes
    recs.append(_rec("seul2", "2026-05-04T10:00:00Z"))
    fenetres = fenetres_actives(recs)
    assert [f.etiquette for f in fenetres] == ["A1", "A2", "A3"]


def test_controle_negatif_semaines_civiles():
    """28 rendus en S17, rien ensuite : les semaines civiles donnent
    28 decrochages sur 28 (le controle negatif de l'issue #34547)."""
    recs = [_rec(f"S17-{i}", "2026-04-20T10:00:00Z") for i in range(28)]  # S17
    # Un rendu unique dans chaque semaine suivante : elles existent comme
    # fenetres (sinon S17 serait censuree), sans rattraper les 28 groupes.
    recs.append(_rec("autre-18", "2026-04-27T10:00:00Z"))  # S18
    recs.append(_rec("autre-19", "2026-05-04T10:00:00Z"))  # S19
    recs.append(_rec("autre-20", "2026-05-11T10:00:00Z"))  # S20
    fenetres = fenetres_civiles(_parse(r["created_at"]) for r in recs)
    assert [f.etiquette for f in fenetres] == ["S2026-17", "S2026-18", "S2026-19", "S2026-20"]
    lignes = calculer_m2(recs, fenetres)
    s17 = next(l for l in lignes if l["fenetre"] == "S2026-17")
    assert s17["numerateur"] == 28
    assert s17["denominateur"] == 28
    assert s17["taux"] == 1.0


def test_fenetres_actives_par_cours():
    """2 groupes d'un cours + 2 d'un autre la meme semaine : aucun
    des deux cours n'atteint le seuil de 3 groupes du cours."""
    recs = [
        _rec("C1-a", "2026-04-27T10:00:00Z", cours="C1"),
        _rec("C1-b", "2026-04-27T10:00:00Z", cours="C1"),
        _rec("C2-a", "2026-04-27T10:00:00Z", cours="C2"),
        _rec("C2-b", "2026-04-27T10:00:00Z", cours="C2"),
    ]
    assert fenetres_actives(recs) == []
    recs.append(_rec("C1-c", "2026-04-28T10:00:00Z", cours="C1"))
    fenetres = fenetres_actives(recs)
    assert [(f.etiquette, f.cours) for f in fenetres] == [("A1", "C1")]


def test_dernier_carnet_date_maximale_independant_de_lordre():
    """Le dernier carnet est celui de la date la plus recente, pas le
    dernier lu : ordre inverse du payload, meme distribution."""
    fenetres = _fenetres_exemple() + [Fenetre("S4", date(2026, 3, 23), date(2026, 3, 30))]
    # G2..G5 : rendu S1 (03/03) puis S2 (03/10), puis absents S3 et S4 :
    # decrochage depuis S2 (k = 2). G1 rend aussi en S4 : pas de decrochage.
    # Le payload est inverse : le rendu le plus recent est lu en premier.
    recs = [
        _rec(f"G{i}", "2026-03-10T10:00:00Z", carnet="Fictif/RECENT.ipynb") for i in range(1, 6)
    ] + [
        _rec(f"G{i}", "2026-03-03T10:00:00Z", carnet="Fictif/PREMIER.ipynb") for i in range(1, 6)
    ] + [_rec("G1", "2026-03-24T10:00:00Z", carnet="Fictif/SUITE.ipynb")]
    lignes = calculer_m2(recs, fenetres)
    s2 = next(l for l in lignes if l["fenetre"] == "S2")
    assert s2["numerateur"] == 4
    cellules = s2["dernier_carnet_avant_decrochage"]["cellules"]
    assert cellules == {"Fictif/RECENT.ipynb": 4}


def test_dernier_carnet_egalite_date_lexicographique():
    """A date egale, le chemin lexicographiquement le plus grand gagne."""
    fenetres = _fenetres_exemple() + [Fenetre("S4", date(2026, 3, 23), date(2026, 3, 30))]
    recs = [
        _rec(f"G{i}", "2026-03-03T10:00:00Z", carnet="Fictif/ALPHA.ipynb") for i in range(1, 6)
    ] + [
        _rec(f"G{i}", "2026-03-03T10:00:00Z", carnet="Fictif/ZETA.ipynb") for i in range(1, 6)
    ] + [_rec("G1", "2026-03-24T10:00:00Z", carnet="Fictif/SUITE.ipynb")]
    lignes = calculer_m2(recs, fenetres)
    s1 = next(l for l in lignes if l["fenetre"] == "S1")
    assert s1["dernier_carnet_avant_decrochage"]["cellules"] == {"Fictif/ZETA.ipynb": 4}


def test_fenetres_civiles_annee_dans_etiquette():
    """La semaine 1 de deux annees ISO distinctes porte deux etiquettes."""
    fenetres = fenetres_civiles([_parse("2024-12-30T10:00:00Z"), _parse("2025-12-29T10:00:00Z")])
    assert [f.etiquette for f in fenetres] == ["S2025-01", "S2026-01"]


def _parse(value: str) -> datetime:
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def test_aucun_identifiant_dans_la_sortie():
    recs = [_rec("identifiant-secret-12345", "2026-03-03T10:00:00Z") for _ in range(1)]
    recs += [_rec(f"groupe-opaque-{i}", "2026-03-03T10:00:00Z") for i in range(4)]
    rapport = calculer(recs, _fenetres_exemple(), 6)
    texte = json.dumps(rapport, ensure_ascii=False)
    assert "identifiant-secret-12345" not in texte
    assert "groupe-opaque" not in texte
    assert "login" not in texte.lower()
    assert "identifiant-secret-12345" not in rendre_markdown(rapport)


def test_cli_fixture_json(tmp_path: Path):
    fixture = tmp_path / "fixture.json"
    fixture.write_text(
        json.dumps(
            {
                "groupes_declares": 6,
                "enregistrements": _enregistrements_exemple(),
                "seances_sans_exercice": [],
            }
        ),
        encoding="utf-8",
    )
    sortie = io.StringIO()
    with redirect_stdout(sortie):
        assert main(["--input", str(fixture), "--windows", "civil", "--format", "json"]) == 0
    rapport = json.loads(sortie.getvalue())
    assert rapport["version"] == "v1.1"
    assert rapport["M1"][0]["numerateur"] == 4
    assert rapport["M2"][0]["masquee"] is True
