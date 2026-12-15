"""Tests pour ``cooperative_games.french_politics_data`` (modele fonde sur les donnees).

Ce module est le **cote donnees** de l'annexe B de ``GameTheory-15`` : il
attribue des sieges a une coalition du NFP a partir des resultats officiels
des legislatives 2024, la ou ``french_politics`` (modele *estime*) les attribue
a partir de facteurs de synergie choisis a la main.

Les tests couvrent quatre choses :

1. **Le chargement** : les compteurs officiels (577 circonscriptions, 180
   sieges NFP, 193 sieges de gauche) et les totaux europeens des quatre listes
   du NFP, confrontes aux chiffres publies par le ministere de l'Interieur.
2. **La regle de siege**, reimplementee **de facon independante** dans ce
   fichier et comparee a celle du module sur un extrait de circunscritions --
   un differentiel entre deux implementations trouve ce qu'aucun test ne voit.
3. **La distinction des scenarios** : les bornes basse et haute du report ne
   doivent pas produire le meme resultat (regression : un dispatch de scenario
   mal ecrit aplatit l'intervalle des valeurs de Shapley).
4. **Le controle de reconciliation** : le modele retrouve les sieges officiels
   du NFP sauf dans une circonscription documentee (liste codee ``REG``).

Run with: pytest tests/test_french_politics_data.py -v
"""

import csv
import json
import sys
from pathlib import Path

import pytest

# Ajoute GameTheory/ au path pour importer le package cooperative_games
sys.path.insert(0, str(Path(__file__).parent.parent))

from cooperative_games.french_politics_data import (  # noqa: E402
    PARTIS,
    _siege_circonscription,
    charger,
    intervalle_shapley,
    valeur_sieges,
    valeurs_coalition,
    valeurs_shapley,
)

DOSSIER_SERIE = Path(__file__).resolve().parents[1]
DOSSIER_DONNEES = DOSSIER_SERIE / "data" / "french_politics_2024"
DOSSIER_TESTS = Path(__file__).resolve().parent / "data"

#: Totaux nationaux des listes europeennes du NFP, publies par le ministere de
#: l'Interieur (resultats definitifs du 9 juin 2024). Ce sont des valeurs
#: **externes** au depot : elles confrontent la donnee derivee a la source.
TOTAUX_EUROPEENS_OFFICIELS = {
    "LFI": 2_448_703,   # « La France insoumise - Union populaire »
    "PS": 3_424_216,    # « Reveiller l'Europe » (PS + Place publique)
    "EELV": 1_361_883,  # « Europe Ecologie » (Les Ecologistes)
    "PCF": 584_067,     # « Gauche unie pour le monde du travail » (PCF)
}


# --------------------------------------------------------------------------- #
#  Helpers : reimplementation independante de la regle de siege               #
# --------------------------------------------------------------------------- #

def _part_restante(row: dict, scenario: str) -> float:
    """Borne de la part des votants du NFP restee au NFP (formules reprises).

    Cette fonction est ecrite **sans** reutiliser le module : c'est le temoin
    independant. Si les deux implementations divergent, l'une des deux est
    fausse -- et le test le dit.
    """
    t1_nfp = int(row["t1_nfp"])
    t2_presents = int(row["t2_presents"])
    if t2_presents == 0 or t1_nfp <= 0:
        return 0.0
    rho = int(row["t2_exprimes"]) / int(row["t1_exprimes"])
    n2 = int(row["t2_candidat_nfp"])
    survivants = rho * t1_nfp
    if survivants <= 0:
        return 0.0
    bas = max(0.0, (n2 - rho * int(row["t1_non_gauche"])) / survivants)
    haut = min(1.0, n2 / survivants)
    if bas > haut:
        bas = haut
    return bas if scenario == "bas" else haut


def _siege_reference(row: dict, coalition: set, scenario: str) -> bool:
    """Regle de siege reimplementee independamment du module."""
    n1 = int(row["t1_nfp"])
    force = 0.0
    parts_eu = {
        "LFI": int(row["eu_lfi"]),
        "PS": int(row["eu_ps"]),
        "EELV": int(row["eu_eelv"]),
        "PCF": int(row["eu_pcf"]),
    }
    total_eu = sum(parts_eu.values())
    liste_commune = n1 - sum(int(row[f"t1_{p.lower()}"]) for p in PARTIS)
    for parti in coalition:
        force += int(row[f"t1_{parti.lower()}"]) + liste_commune * parts_eu[parti] / total_eu
    if force <= 0:
        return False
    if int(row["t2_presents"]) == 0:
        return force > int(row["t1_meilleur_hors_nfp"])
    if n1 <= 0:
        return False
    rho = int(row["t2_exprimes"]) / int(row["t1_exprimes"])
    n2 = int(row["t2_candidat_nfp"])
    part = _part_restante(row, scenario)
    part_nfp = min(1.0, force / n1)
    restants = part * rho * n1
    votes = part_nfp * restants + max(0.0, n2 - restants)
    return votes > int(row["t2_meilleur_adverse"])


def _extrait() -> list:
    """Lignes de l'extrait de test (sous-ensemble faithful du jeu complet)."""
    chemin = DOSSIER_TESTS / "french_politics_2024_excerpt.csv"
    with open(chemin, "r", encoding="utf-8", newline="") as handle:
        return [dict(ligne) for ligne in csv.DictReader(handle)]


@pytest.fixture(scope="module")
def donnees():
    return charger()


@pytest.fixture(scope="module")
def lignes_completes():
    with open(DOSSIER_DONNEES / "elections_2024.csv", "r", encoding="utf-8", newline="") as handle:
        return [dict(ligne) for ligne in csv.DictReader(handle)]


# --------------------------------------------------------------------------- #
#  1. Chargement et confrontation aux chiffres officiels                       #
# --------------------------------------------------------------------------- #

class TestChargement:
    """Ce que le module lit, confronté aux compteurs officiels."""

    def test_nombre_de_circonscriptions(self, donnees):
        assert len(donnees.circonscriptions) == 577

    def test_sieges_nfp_officiels(self, donnees):
        """180 sieges NFP : 148 au second tour + 32 elus des le premier tour."""
        assert donnees.sieges_nfp_officiels == 180

    def test_sieges_gauche_electes(self, donnees):
        """193 sieges de gauche : les 180 du NFP + 13 elus hors NFP."""
        assert donnees.sieges_gauche_electes == 193

    def test_totaux_europeens_conformes_a_la_source(self, donnees):
        """Les scores europeens derives sont ceux publies par le ministere."""
        for parti, attendu in TOTAUX_EUROPEENS_OFFICIELS.items():
            mesure = sum(c.eu_partis[parti] for c in donnees.circonscriptions)
            assert mesure == attendu, f"{parti} : {mesure} != {attendu}"

    def test_diagnostic_du_report(self, donnees):
        """Le transfert net est negatif, et son intervalle ne contient pas zero.

        L'intervalle de confiance a 95 % est entierement sous zero : la baisse
        de la part du bloc NFP entre les deux tours n'est pas imputable au
        hasard d'echantillonnage.
        """
        assert donnees.transfert_net < 0
        assert donnees.transfert_net_ic95[0] < 0
        assert donnees.transfert_net_ic95[1] < 0
        assert donnees.sawtooth is not None
        assert not donnees.sawtooth_dans_intervalle

    def test_limites_declarees(self, donnees):
        """Le module transporte ses propres limites (elles sont lues, pas inventees)."""
        assert len(donnees.limites) >= 6
        assert any("ecologique" in limite for limite in donnees.limites)


# --------------------------------------------------------------------------- #
#  2. Regle de siege : controle croise avec une reimplementation independante #
# --------------------------------------------------------------------------- #

class TestRegleDeSiege:
    """Le module et une reimplementation independante doivent converger."""

    def test_extrait_fidele_au_jeu_complet(self, lignes_completes):
        """L'extrait de test est un sous-ensemble exact du jeu complet."""
        complets = {r["code_circonscription"]: r for r in lignes_completes}
        for ligne in _extrait():
            code = ligne["code_circonscription"]
            assert code in complets, f"{code} absent du jeu complet"
            assert ligne == complets[code], f"{code} differe du jeu complet"

    @pytest.mark.parametrize("scenario", ["bas", "haut"])
    def test_convergence_avec_la_reimplementation(self, donnees, scenario):
        """Meme verdict que l'implementation de reference, sur l'extrait."""
        par_code = donnees.par_code()
        coalitions = [
            set(),
            {"LFI"},
            {"PS"},
            {"EELV"},
            {"PCF"},
            {"LFI", "PS"},
            {"LFI", "EELV", "PCF"},
            set(PARTIS),
        ]
        for ligne in _extrait():
            circ = par_code[ligne["code_circonscription"]]
            for coalition in coalitions:
                attendu = _siege_reference(ligne, coalition, scenario)
                obtenu = _siege_circonscription(circ, frozenset(coalition), scenario)
                assert obtenu == attendu, (
                    f"{ligne['code_circonscription']} {sorted(coalition)} {scenario} : "
                    f"module={obtenu} reference={attendu}"
                )

    def test_monotonie_du_report(self, donnees):
        """Plus la part restee au NFP est forte, moins la coalition etroite gagne.

        C'est la consequence du modele : le report de barrage revient a
        l'unique candidat de gauche, donc il profite aux fronts etroits.
        """
        for coalition in ({"LFI"}, {"PS"}, {"LFI", "PS"}):
            bas = valeur_sieges(donnees, coalition, "bas")
            haut = valeur_sieges(donnees, coalition, "haut")
            assert bas >= haut, f"{sorted(coalition)} : bas={bas} < haut={haut}"

    def test_puissance_du_bloc_complet_independante_du_report(self, donnees):
        """Pour la coalition totale, les deux scenarios coincident.

        Les voix du candidat du NFP au second tour sont **mesurees** : elles
        ne dependent d'aucune hypothese de report.
        """
        assert valeur_sieges(donnees, PARTIS, "bas") == valeur_sieges(donnees, PARTIS, "haut")


# --------------------------------------------------------------------------- #
#  3. Les deux scenarios sont bien distincts (regression)                      #
# --------------------------------------------------------------------------- #

class TestScenariosDistincts:
    """Un dispatch de scenario mal ecrit aplatit l'intervalle : c'est teste."""

    def test_valeurs_de_coalition_differentes(self, donnees):
        bas = valeurs_coalition(donnees, "bas")
        haut = valeurs_coalition(donnees, "haut")
        assert bas != haut

    def test_intervalle_de_shapley_non_degenere(self, donnees):
        """Chaque parti a une fourchette non nulle sur son pouvoir de coalition."""
        intervalle = intervalle_shapley(donnees)
        for parti, (bas, haut) in intervalle.items():
            assert haut > bas, f"{parti} : intervalle degenere ({bas}, {haut})"

    def test_somme_des_shapley_egale_la_valeur_du_bloc(self, donnees):
        """Efficacite de Shapley : la somme des valeurs est la valeur du bloc.

        Le modele fonde sur les donnees donne 179 sieges au bloc complet ;
        c'est le meme total dans les deux scenarios.
        """
        for scenario in ("bas", "haut"):
            valeurs = valeurs_shapley(donnees, scenario)
            total = sum(valeurs.values())
            assert total == pytest.approx(valeur_sieges(donnees, PARTIS, scenario), abs=1e-9)


# --------------------------------------------------------------------------- #
#  4. Reconciliation avec les sieges officiels                                 #
# --------------------------------------------------------------------------- #

class TestReconciliation:
    """Le modele doit retrouver les sieges officiels, sauf cas documente."""

    def test_bloc_complet_contre_officiel(self, donnees):
        """179 sieges modelises pour 180 sieges officiels : un seul ecart."""
        modele = valeur_sieges(donnees, PARTIS, "bas")
        assert modele == 179
        assert donnees.sieges_nfp_officiels == 180

    def test_ecart_unique_et_explique(self, donnees):
        """Le seul ecart est 98703, ou la liste NFP est codee REG au T1.

        98703 est la 3e circonscription de la Polynesie francaise (departement
        987) : le candidat y est porte par une liste regionale (nuance REG),
        donc ses voix de premier tour ne sont pas identifiables comme NFP et le
        modele ne peut pas lui attribuer le siege.
        """
        from cooperative_games.french_politics_data import _siege_circonscription

        ecarts = [
            circ.code
            for circ in donnees.circonscriptions
            if _siege_circonscription(circ, frozenset(PARTIS), "bas") != circ.siege_officiel_nfp
        ]
        assert ecarts == ["98703"]

    def test_circonscription_sans_base_nfp_exclue(self, donnees):
        """La circ 98703 est explicitement marquee comme non identifiable."""
        circ = donnees.par_code()["98703"]
        assert circ.t1_nfp == 0
        assert circ.t1_nfp_identifiable is False
        assert circ.siege_officiel_nfp is True

    def test_candidat_nfp_et_non_somme_de_gauche(self, donnees):
        """Les voix du candidat NFP ne sont pas la somme des voix de gauche.

        Un dissident du NFP presente separement est un **adversaire**, pas un
        renfort : le module compare le candidat a son plus fort adversaire.
        """
        circ = donnees.par_code()["9304"]
        assert circ.t2_candidat_nfp == 19_486
        assert circ.t2_gauche == 19_486 + 8_361
        assert circ.votes_nfp_t2 == 19_486


# --------------------------------------------------------------------------- #
#  5. Provenance : le jeu derive est reproductible                             #
# --------------------------------------------------------------------------- #

class TestProvenance:
    """Les artefacts derives portent leur provenance et restent reproductibles."""

    def test_diagnostic_du_report_present(self):
        with open(DOSSIER_DONNEES / "transfert_ecologique.json", "r", encoding="utf-8") as handle:
            diagnostic = json.load(handle)
        assert diagnostic["methode"]
        assert diagnostic["matrice_transfert"] is None
        assert "n'est pas identifiee" in diagnostic["matrice_transfert_non_identifie"]

    def test_note_de_provenance(self):
        assert (DOSSIER_DONNEES / "SOURCE.md").is_file()

    def test_fichier_derive_deterministe(self):
        """Le generateur est un script unique, versionne, sans donnee en dur."""
        generateur = DOSSIER_SERIE.parents[1] / "scripts" / "notebook_tools" / "build_french_politics_dataset.py"
        assert generateur.is_file()
        contenu = generateur.read_text(encoding="utf-8")
        assert "GRAINE_BOOTSTRAP" in contenu
