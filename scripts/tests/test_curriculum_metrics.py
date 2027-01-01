"""Tests de l'organe de mesure M1/M2 (issue #34547).

Fixture d'ecole : l'exemple synthetique §3 bis du document
docs/curriculum/metriques-pre-enregistrees.md (6 groupes fictifs).
Aucun identifiant reel n'apparait dans ces tests.
"""

from __future__ import annotations

import io
import itertools
import json
import subprocess
import sys
from collections import defaultdict
from contextlib import redirect_stdout
from datetime import date, datetime
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from scripts.curriculum import curriculum_metrics as organe  # noqa: E402
from scripts.curriculum.curriculum_metrics import (  # noqa: E402
    Fenetre,
    _publier_repartition,
    calculer,
    calculer_m1,
    calculer_m2,
    fenetres_actives,
    fenetres_civiles,
    main,
    rattacher,
    recuperer_prs,
    rendre_markdown,
    resumer_cohorte,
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


def _reste(ligne: dict, cle: str) -> int:
    """Ce qu'un lecteur obtient en retirant les cellules publiees du total."""
    return ligne["numerateur"] - sum(ligne[cle]["cellules"].values())


@pytest.mark.parametrize("isoles", [1, 2])
def test_cellule_masquee_non_reconstituable_depuis_le_numerateur(isoles: int):
    """6, 5 et 1 (ou 2) groupes : 12 - 6 - 5 donnait la cellule masquee."""
    recs = [_rec("A6", "2026-03-03T10:00:00Z", carnet="Fictif/X.ipynb")]
    for i in range(1, 6):
        recs.append(_rec(f"A{i}", "2026-03-03T10:00:00Z", carnet="Fictif/X.ipynb"))
        recs.append(_rec(f"B{i}", "2026-03-03T10:00:00Z", carnet="Fictif/Y.ipynb"))
    for i in range(isoles):
        recs.append(_rec(f"Z{i}", "2026-03-03T10:00:00Z", carnet="Fictif/Z.ipynb"))
    fenetres = _fenetres_exemple()
    # Deux semaines de rendus par d'autres groupes : S1 devient observable.
    recs += [_rec("T1", "2026-03-10T10:00:00Z"), _rec("T1", "2026-03-17T10:00:00Z")]
    m1 = next(l for l in calculer_m1(recs, fenetres, 20) if l["fenetre"] == "S1")
    (m2,) = calculer_m2(recs, fenetres)
    for ligne, cle in ((m1, "par_carnet"), (m2, "dernier_carnet_avant_decrochage")):
        assert ligne["numerateur"] == 11 + isoles
        assert ligne[cle] == {"cellules": {"Fictif/X.ipynb": 6}, "cellules_omises": True}
        assert _reste(ligne, cle) >= 3


def test_ligne_masquee_quand_tous_les_carnets_valent_deux():
    """8 groupes, deux par carnet : le total de 8 pour quatre carnets sous le
    seuil dit que chacun vaut 2. La ligne ressemble a une ligne sous 3 groupes."""
    recs = [
        _rec(f"G{i}{j}", "2026-03-03T10:00:00Z", carnet=f"Fictif/K{i}.ipynb")
        for i in range(4)
        for j in range(2)
    ]
    # Deux semaines de rendus par un autre groupe : S1 devient observable.
    recs += [_rec("T1", "2026-03-10T10:00:00Z"), _rec("T1", "2026-03-17T10:00:00Z")]
    m1 = next(l for l in calculer_m1(recs, _fenetres_exemple(), 20) if l["fenetre"] == "S1")
    (m2,) = calculer_m2(recs, _fenetres_exemple())
    for ligne, cle in ((m1, "par_carnet"), (m2, "dernier_carnet_avant_decrochage")):
        assert (ligne["numerateur"], ligne["denominateur"], ligne["taux"]) == (None, None, None)
        assert ligne["masquee"] is True
        assert ligne[cle] == {"cellules": {}, "cellules_omises": True}


def test_carnets_omis_jamais_nommes():
    """Deux carnets omis pour un reste de 2 groupes valent 1 chacun : ni leur
    nom ni leur nombre ne doivent sortir."""
    repartition = _publier_repartition({"X": 6, "Y": 5, "Z": 1, "W": 1}, total=13)
    assert repartition == {"cellules": {"X": 6}, "cellules_omises": True}


def test_ex_aequo_omis_ensemble():
    """3, 3 et 1 groupes : garder un des deux carnets a 3 dirait que l'autre
    a ete retire pour couvrir un reste de 1."""
    assert _publier_repartition({"X": 3, "Y": 3, "Z": 1}, total=7) == {"cellules": {}, "cellules_omises": True}


def test_ligne_sous_le_seuil_masquee():
    assert _publier_repartition({"X": 1, "Y": 1}, total=2) is None


def test_repartition_complete_et_recouvrements():
    assert _publier_repartition({"X": 5, "Y": 3}, total=8) == {
        "cellules": {"X": 5, "Y": 3},
        "cellules_omises": False,
    }
    # Des groupes ont rendu plusieurs carnets : la somme depasse le total,
    # la soustraction ne dit rien, les cellules restent publiees.
    assert _publier_repartition({"X": 5, "Y": 4, "Z": 1}, total=6)["cellules"] == {"X": 5, "Y": 4}


@pytest.mark.parametrize(
    ("nb_carnets", "maximum", "recouvrements"),
    [(2, 12, False), (3, 9, False), (4, 6, False), (5, 4, False), (2, 8, True), (3, 6, True), (4, 4, True)],
)
def test_attaque_exhaustive_de_la_repartition(nb_carnets: int, maximum: int, recouvrements: bool):
    """Lecteur qui connait la regle et la liste des carnets proposes.

    Pour chaque sortie possible, on reunit toutes les repartitions qui la
    produisent. Aucune cellule non publiee n'est jamais determinee. Avec
    recouvrements (M1), le total va du plus gros carnet a la somme.
    """
    carnets = [f"K{i}" for i in range(nb_carnets)]
    possibles: dict[tuple | None, set[tuple[int, ...]]] = defaultdict(set)
    lignes = masquees = 0
    for comptes in itertools.product(range(maximum + 1), repeat=nb_carnets):
        cellules = {k: v for k, v in zip(carnets, comptes) if v}
        somme = sum(comptes)
        for total in range(max(comptes), somme + 1) if recouvrements else (somme,):
            sortie = _publier_repartition(cellules, total)
            if total >= 3:
                lignes += 1
                masquees += sortie is None
            cle = None if sortie is None else (total, tuple(sortie["cellules"].items()), sortie["cellules_omises"])
            possibles[cle].add(comptes)
    for cle, origines in possibles.items():
        publiees = dict(cle[1]) if cle else {}
        if cle and not recouvrements:
            reste = cle[0] - sum(publiees.values())
            assert reste == 0 or reste >= 3
        for i, carnet in enumerate(carnets):
            valeurs = {comptes[i] for comptes in origines}
            if carnet in publiees or valeurs == {0}:
                continue
            assert len(valeurs) > 1, (cle, carnet, valeurs)
    # Garde-fou : la regle ne doit pas vider les lignes ordinaires.
    assert masquees <= 0.02 * lignes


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
    """La forme de la cohorte de l'issue #34547 : 28 groupes en S17, rien en
    S18, S19 ni S20, puis 16 des 28 en S21 ou S23. Les semaines civiles
    comptent 28 decrochages sur 28, les semaines actives 12 sur 28."""
    recs = [_rec(f"G{i}", "2026-04-21T10:00:00Z") for i in range(28)]  # S17
    recs += [_rec(f"G{i}", "2026-05-19T10:00:00Z") for i in range(8)]  # S21
    recs += [_rec(f"G{i}", "2026-06-02T10:00:00Z") for i in range(8, 16)]  # S23
    civiles = fenetres_civiles(_parse(r["created_at"]) for r in recs)
    assert [f.etiquette for f in civiles] == [f"S2026-{s}" for s in range(17, 24)]
    s17 = next(l for l in calculer_m2(recs, civiles) if l["fenetre"] == "S2026-17")
    assert (s17["numerateur"], s17["denominateur"], s17["taux"]) == (28, 28, 1.0)
    (a1,) = calculer_m2(recs, fenetres_actives(recs))
    assert (a1["numerateur"], a1["denominateur"]) == (12, 28)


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
    # G1 rend aussi en S2 : il ne decroche pas et ne laisse aucun reste de 1.
    recs = [
        _rec(f"G{i}", "2026-03-03T10:00:00Z", carnet="Fictif/ALPHA.ipynb") for i in range(1, 6)
    ] + [
        _rec(f"G{i}", "2026-03-03T10:00:00Z", carnet="Fictif/ZETA.ipynb") for i in range(1, 6)
    ] + [_rec("G1", "2026-03-10T10:00:00Z", carnet="Fictif/SUITE.ipynb")]
    lignes = calculer_m2(recs, fenetres)
    s1 = next(l for l in lignes if l["fenetre"] == "S1")
    assert s1["dernier_carnet_avant_decrochage"]["cellules"] == {"Fictif/ZETA.ipynb": 4}


def test_fenetres_civiles_annee_dans_etiquette():
    """La semaine 1 de deux annees ISO distinctes porte deux etiquettes."""
    fenetres = fenetres_civiles([_parse("2024-12-30T10:00:00Z"), _parse("2025-12-29T10:00:00Z")])
    etiquettes = [f.etiquette for f in fenetres]
    assert (etiquettes[0], etiquettes[-1]) == ("S2025-01", "S2026-01")
    # Les semaines vides comptent aussi : 52 semaines en 2025, puis S1 2026.
    assert len(etiquettes) == len(set(etiquettes)) == 53
    assert fenetres_civiles([]) == []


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


def test_denominateur_par_cours():
    recs = [_rec(f"G{i}", "2026-03-03T10:00:00Z", cours=c) for c in ("C1", "C2") for i in range(3)]
    lignes = calculer_m1(recs, _fenetres_exemple()[:1], {"C1": 4, "C2": 6})
    assert [(l["cours"], l["denominateur"], l["taux"]) for l in lignes] == [("C1", 4, 0.75), ("C2", 6, 0.5)]


def _noeud(jour: date, compte: str, fork: bool = True) -> dict:
    return {
        "createdAt": f"{jour}T10:00:00Z",
        "mergedAt": None,
        "isCrossRepository": fork,
        "author": {"login": compte},
        "files": {"nodes": [{"path": "A/x.ipynb"}, {"path": "A/README.md"}]},
    }


def _faux_github(monkeypatch: pytest.MonkeyPatch, par_jour: int, plafond: int = 1000) -> list[str]:
    """Remplace GraphQL : `par_jour` PR chaque jour, plafond de recherche compris."""
    requetes: list[str] = []

    def reponse(requete: str, *, q: str, apres: str | None) -> dict:
        requetes.append(q)
        bornes = next(m for m in q.split() if m.startswith("created:"))[len("created:") :]
        debut, fin = (date.fromisoformat(b) for b in bornes.split(".."))
        jours = [date.fromordinal(o) for o in range(debut.toordinal(), fin.toordinal() + 1)]
        noeuds = [_noeud(j, f"compte-{j}-{i}", fork=i > 0) for j in jours for i in range(par_jour)]
        rang = int(apres or 0)
        suite = rang + 50 < min(len(noeuds), plafond)
        return {
            "search": {
                "issueCount": len(noeuds),
                "pageInfo": {"hasNextPage": suite, "endCursor": str(rang + 50)},
                "nodes": noeuds[rang : rang + 50],
            }
        }

    monkeypatch.setattr(organe, "_graphql", reponse)
    return requetes


def test_periode_au_dela_du_plafond_lue_en_entier(monkeypatch: pytest.MonkeyPatch):
    """2 400 PR en 8 jours : une seule recherche n'en rendrait que 1 000."""
    requetes = _faux_github(monkeypatch, par_jour=300)
    prs = recuperer_prs("compte/depot", date(2026, 4, 20), date(2026, 4, 27))
    assert len(prs) == len({pr["group"] for pr in prs}) == 8 * 299  # une PR par jour hors fork
    assert prs[0]["carnets"] == ["A/x.ipynb"]
    assert len({q for q in requetes}) > 1


def test_journee_au_dela_du_plafond_refusee(monkeypatch: pytest.MonkeyPatch):
    _faux_github(monkeypatch, par_jour=1001)
    with pytest.raises(RuntimeError, match="plafond"):
        recuperer_prs("compte/depot", date(2026, 4, 20), date(2026, 4, 21))


def test_corps_de_pr_jamais_demande():
    demande = organe.REQUETE_PR.lower()
    assert "body" not in demande and "title" not in demande


def test_reprise_puis_arret_sur_erreur_github(monkeypatch: pytest.MonkeyPatch):
    essais: list[int] = []

    def echec(args: list[str], **_: object) -> subprocess.CompletedProcess:
        essais.append(1)
        return subprocess.CompletedProcess(args, 1, stdout="", stderr="HTTP 502")

    monkeypatch.setattr(organe.subprocess, "run", echec)
    monkeypatch.setattr(organe.time, "sleep", lambda _: None)
    with pytest.raises(RuntimeError, match="HTTP 502"):
        organe._graphql("query { x }")
    assert len(essais) == 4


def test_reprise_apres_une_erreur_passagere(monkeypatch: pytest.MonkeyPatch):
    reponses = iter([(1, ""), (0, '{"data": {"x": 1}}')])

    def passagere(args: list[str], **_: object) -> subprocess.CompletedProcess:
        code, sortie = next(reponses)
        return subprocess.CompletedProcess(args, code, stdout=sortie, stderr="HTTP 502")

    monkeypatch.setattr(organe.subprocess, "run", passagere)
    monkeypatch.setattr(organe.time, "sleep", lambda _: None)
    assert organe._graphql("query { x }") == {"x": 1}


def test_rattachement_par_chemin_et_par_fork():
    cohorte = {"C1": {"chemins": ["A/"]}, "C2": {"chemins": ["B/", "C/"]}}
    forks = {"C1": {"deux", "seul-c1"}, "C2": {"deux"}}
    date_pr = "2026-04-21T10:00:00Z"
    prs = [
        {"group": "deux", "created_at": date_pr, "state": "open", "carnets": ["A/x.ipynb"]},
        {"group": "deux", "created_at": date_pr, "state": "open", "carnets": ["C/y.ipynb"]},
        {"group": "seul-c1", "created_at": date_pr, "state": "open", "carnets": ["B/z.ipynb"]},
        {"group": "inconnu", "created_at": date_pr, "state": "open", "carnets": ["A/x.ipynb"]},
    ]
    recs = rattacher(prs, cohorte, forks)
    assert [(r["group"], r["course"]) for r in recs] == [("deux", "C1"), ("deux", "C2")]
    # Deux comptes seulement ont une PR : sous le seuil, aucun chiffre.
    assert set(resumer_cohorte(prs, forks).values()) == {None}


def test_plusieurs_cours_reunis_en_une_entree(tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys):
    """Le controle negatif de l'issue par la ligne de commande, sans reseau."""
    forks = {"d/a": {f"g{i}" for i in range(20)}, "d/b": {f"g{i}" for i in range(12, 32)}}
    prs = [
        {"group": f"g{i}", "created_at": f"{jour}T10:00:00Z", "state": "open", "carnets": ["A/x.ipynb"]}
        for jour, groupes in (("2026-04-21", range(28)), ("2026-05-19", range(15)), ("2026-06-02", range(16)))
        for i in groupes
    ]
    monkeypatch.setattr(organe, "recuperer_forks", forks.__getitem__)
    monkeypatch.setattr(organe, "recuperer_prs", lambda *_: prs)
    fichier = tmp_path / "cohorte.json"
    fichier.write_text(json.dumps({"Reunis": {"depots": ["d/a", "d/b"], "chemins": ["A/"]}}), encoding="utf-8")
    s17 = {}
    for mode in ("civil", "active"):
        assert organe.main(["--fetch", "x/y", "--cohorte", str(fichier), "--since", "2026-03-01",
                            "--until", "2026-07-31", "--windows", mode]) == 0
        rapport = json.loads(capsys.readouterr().out)
        assert rapport["groupes_declares"] == {"Reunis": 32}
        s17[mode] = (rapport["M2"][0]["numerateur"], rapport["M2"][0]["denominateur"])
    assert s17 == {"civil": (28, 28), "active": (12, 28)}
