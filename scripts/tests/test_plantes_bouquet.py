"""L'historique d'un carnet, le temps du film et la composition des bouquets."""
import json
import pathlib
import re
import sys

import pytest

BOUQUET = pathlib.Path(__file__).resolve().parents[1] / "plantes" / "bouquet"
sys.path.insert(0, str(BOUQUET))

import histoire  # noqa: E402
import plan as plans  # noqa: E402

PREFIXE = histoire.PREFIXE


class Langue:
    def de(self, chemin: str) -> str:
        return "Python"


def test_un_renommage_garde_la_date_de_naissance():
    etat = histoire.vivants(["@10", "A\ta/x.ipynb", "@20", "R090\ta/x.ipynb\tb/y.ipynb", "@30", "M\tb/y.ipynb"])
    assert etat == {"b/y.ipynb": [10, 20, 30]}


def test_un_carnet_efface_puis_recree_ailleurs_garde_son_histoire():
    etat = histoire.vivants(["@10", "A\ta/x.ipynb", "@20", "D\ta/x.ipynb", "@30", "A\tb/x.ipynb"])
    assert etat == {"b/x.ipynb": [10, 30]}


def test_un_carnet_efface_ne_fleurit_pas():
    assert histoire.vivants(["@10", "A\ta/x.ipynb", "@20", "D\ta/x.ipynb"]) == {}


def test_une_copie_nait_a_sa_propre_date():
    etat = histoire.vivants(["@10", "A\ta/x.ipynb", "@20", "C080\ta/x.ipynb\ta/z.ipynb"])
    assert etat["a/z.ipynb"] == [20] and etat["a/x.ipynb"] == [10]


def test_les_versions_d_une_lecon_se_rejoignent_et_les_archives_sortent():
    etat = {PREFIXE + "S/P1/L-1-Python.ipynb": [3], PREFIXE + "S/P1/L-1-CSharp.ipynb": [5],
            PREFIXE + "S/_archive/L-0.ipynb": [1], PREFIXE + "Autre/L-1-Python.ipynb": [2]}
    carnets = histoire.serie("S", etat, Langue())
    assert [(c["dossier"], c["lecon"], c["ne"]) for c in carnets] == [("P1", "L-1", 3), ("P1", "L-1", 5)]


def test_l_horloge_est_croissante_et_couvre_le_film():
    horloge = plans.Horloge([0, 0, 0, 100, 1000])
    assert horloge.film == sorted(horloge.film)
    assert horloge.film[0] == plans.DEBUT and horloge.film[-1] == pytest.approx(plans.DEBUT + plans.DUREE)
    assert horloge(-5) == horloge.film[0] and horloge(5000) == horloge.film[-1]
    assert horloge.film[2] < horloge(50) < horloge.film[3]


def carnet(partie: str, lecon: str, ne: int) -> dict:
    return {"chemin": f"S/{partie}/{lecon}", "dossier": partie, "lecon": lecon, "langage": "Python", "ne": ne, "touches": []}


def test_une_accretion_pousse_sur_la_hampe_de_son_numero():
    noms = ["CSP-08-Temporal", "CSP-08-Temporal", "CSP-08b-Spatial-RCC8", "CSP-09-Distributed", "App-02-Graph-Validity",
            "App-02-Graph", "App-02-Graph", "S-11b-Deep", "S-11b-Deep-Part2", "Accueil"]
    obtenu = plans.paliers([{"lecon": nom, "t": float(i)} for i, nom in enumerate(noms)])
    assert [(p["nom"], len(p["carnets"]), [(r["nom"], len(r["carnets"])) for r in p["rejets"]], p["t"]) for p in obtenu] == [
        ("CSP-08-Temporal", 2, [("CSP-08b-Spatial-RCC8", 1)], 0.0), ("CSP-09-Distributed", 1, [], 3.0),
        ("App-02-Graph", 2, [("App-02-Graph-Validity", 1)], 4.0), ("S-11b-Deep", 2, [], 7.0), ("Accueil", 1, [], 9.0)]


def test_une_partie_sans_tige_est_signalee():
    with pytest.raises(ValueError, match="sans tige"):
        plans.composer({"tiges": {"P1": {}}}, [carnet("P1", "a", 1), carnet("P2", "b", 2)])


def test_une_tige_sans_carnet_est_signalee():
    with pytest.raises(ValueError, match="sans carnet"):
        plans.composer({"tiges": {"P1": {}, "P9": {}}}, [carnet("P1", "a", 1)])


def test_une_serie_sans_carnet_est_signalee():
    with pytest.raises(ValueError, match="sans carnet"):
        plans.composer({"tiges": {}}, [])


TRAITS = ("encre", "petale", "feuillage", "feuille")
ESPECES = [tuple(re.search(rf'\b{trait}: "([^"]+)"', ligne)[1] for trait in TRAITS)
           for ligne in (BOUQUET.parent / "especes.js").read_text(encoding="utf-8").splitlines() if ligne.lstrip().startswith("{ encre:")]


def espece(tige: dict) -> tuple[str, ...]:
    """Les quatre traits d'une tige ; la composition range les petales sous la cle `espece`."""
    return tuple(tige["espece" if trait == "petale" else trait] for trait in TRAITS)


def test_deux_especes_du_jardin_n_ont_jamais_la_meme_teinte():
    """La couleur suffit a reconnaitre une espece : c'est ce que promet le mode de lecture."""
    assert len(ESPECES) > 1 and len({encre for encre, *_ in ESPECES}) == len(ESPECES)


@pytest.mark.parametrize("fichier", sorted((BOUQUET / "series").glob("*.json")), ids=lambda f: f.stem)
def test_une_espece_par_tige(fichier):
    """Chaque partie d'un bouquet porte une espece entiere du jardin, et jamais celle d'une autre."""
    composition = json.loads(fichier.read_text(encoding="utf-8"))
    tiges = composition["tiges"].values()
    especes = [espece(t) for t in tiges]
    assert set(especes) <= set(ESPECES), "une tige melange les traits de deux especes, ou porte une teinte inconnue"
    assert len(set(especes)) == len(especes), "deux tiges de la meme espece"
    assert sorted(t["rang"] for t in tiges) == list(range(len(tiges))), "un rang par tige, autour du lien"
    assert {t.get("port", "touffe") for t in tiges} <= {"touffe", "epi", "ombelle", "corymbe"}
