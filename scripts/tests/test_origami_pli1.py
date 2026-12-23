"""Temoins du pli 1 de l'Origami (#32605, #32606).

Le classement est **pur** : les temoins n'ont besoin d'aucun reseau. Une
faire de raisonnement qui n'est pas codee ici (`classer`) serait un
jugement, pas une mesure ; chaque regle du protocole a donc son temoin.
"""

from __future__ import annotations

import os
import sys

import pytest

_COORD_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "coordination"
)
if _COORD_DIR not in sys.path:
    sys.path.insert(0, _COORD_DIR)

import origami_pli1 as pli  # noqa: E402


def _faits(**kwargs) -> pli.Faits:
    base = {"numero": 1, "famille": "Portages", "titre": "", "etat": "closed"}
    base.update(kwargs)
    return pli.Faits(**base)


def test_une_pr_fusionnee_donne_la_classe_fusion():
    """Une PR liee ET fusionnee : la livraison est etablie."""
    faits = _faits(prs=[{"numero": 42, "fusionnee": True, "fusion_le": "2026-12-01T00:00:00Z"}])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "fusion"
    assert "PR #42 fusionnee" in verdict["preuves"][0]


def test_une_pr_liee_non_fusionnee_donne_pr_liee():
    """Une PR liee, non fusionnee : l'occurrence est etablie, la livraison non."""
    faits = _faits(prs=[{"numero": 42, "fusionnee": False, "fusion_le": ""}])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "PR liee"
    assert "non fusionnee" in verdict["preuves"][0]


def test_un_dossier_clos_sans_pr_avec_marqueur_donne_decision_sans_code():
    """Une decision portee par le fil, sans code : la classe le dit."""
    faits = _faits(marqueurs=["decision"])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "decision sans code"


def test_un_abandon_prime_sur_tout():
    """L'abandon est une decision explicite : elle l'emporte."""
    faits = _faits(
        marqueurs=["abandon"],
        prs=[{"numero": 42, "fusionnee": True, "fusion_le": "2026-12-01T00:00:00Z"}],
    )

    verdict = pli.classer(faits)

    assert verdict["classe"] == "abandon"


def test_un_doublon_prime_sur_tout():
    """Le doublon est, comme l'abandon, une decision explicite du fil."""
    faits = _faits(marqueurs=["doublon"])

    verdict = pli.classer(faits)

    assert verdict["classe"] == "doublon"


def test_un_marqueur_niege_n_atteste_d_rien():
    """« aucun doublon de section » n'est PAS un doublon.

    Mesure sur le pilote #13934 : son fil dit « aucun doublon de section »,
    et le mot seul suffisait a classer le dossier en doublon -- a l'envers
    de la verite. La negation annule le marqueur.
    """
    corps = ("**Tranche 5 CLOSE -- union saine.** Verification : aucun doublon "
             "de section, les deux contributions coexistent.")

    marqueurs = pli._marqueurs_du_corps(corps)

    assert "doublon" not in marqueurs


def test_un_marqueur_non_niege_est_retenu():
    """La negation annule le marqueur ; son absence le retient."""
    assert "doublon" in pli._marqueurs_du_corps("Ce dossier est un doublon de #12.")
    assert "abandon" in pli._marqueurs_du_corps("Dossier abandonne par la lane.")
    # « pas de doublon » annule le doublon, mais pas l'abandon qui suit.
    marqueurs = pli._marqueurs_du_corps("pas de doublon ici, c'est un abandon")
    assert "doublon" not in marqueurs
    assert "abandon" in marqueurs


def test_le_marqueur_niege_est_ignore_dans_le_classement():
    """Un dossier dont le fil nie le doublon n'est pas classe doublon."""
    faits = _faits(marqueurs=pli._marqueurs_du_corps(
        "Verification : aucun doublon de section, tout est coherent."))

    verdict = pli.classer(faits)

    assert verdict["classe"] != "doublon"


def test_un_dossier_ouvert_donne_occurrence():
    """Un dossier ouvert a la capture est une occurrence, rien de plus."""
    faits = _facts = _faits(etat="open")

    verdict = pli.classer(faits)

    assert verdict["classe"] == "occurrence"


def test_un_defaut_d_appariement_ne_vaut_pas_absence_de_livraison():
    """Regle 1 du protocole : ce qui n'est pas appaire n'est pas 'non livre'.

    Le dossier passe en `inconnu` avec sa raison -- il n'est jamais range
    dans une classe de livraison negative, qui n'existe pas.
    """
    faits = _faits(prs=[], etat="closed", cloture="inconnu",
                   defaut_appariement="PR #42 lue sans reponse")

    verdict = pli.classer(faits)

    assert verdict["classe"] == "inconnu"
    assert "PR #42 lue sans reponse" in verdict["incertitude"][0]


def test_une_observation_sans_changement_coute_zero_analyse():
    """Regle 2 : `inconnu` porte la raison, il ne redemande rien."""
    faits = _faits(prs=[], etat="closed", cloture="inconnu")

    verdict = pli.classer(faits)

    assert verdict["classe"] == "inconnu"
    assert verdict["preuves"] == []
    assert verdict["incertitude"]


def test_la_famille_du_titre_suit_l_ordre_des_motifs():
    """Les cinq motifs du parent, dans l'ordre : la premiere regle gagne."""
    assert pli.famille_du_titre("Portage Rust du jumeau C#") == "Portages"
    assert pli.famille_du_titre("Le workflow CI de la lane") == "Gouvernance"
    assert pli.famille_du_titre("Preuve Lean du theoreme") == "Recherche"
    # Un titre qui porte deux motifs : c'est le PREMIER qui gagne.
    assert pli.famille_du_titre("Portage Rust : le script de lean") == "Portages"
    assert pli.famille_du_titre("Un titre hors de toute famille") is None


def test_un_ecart_de_famille_est_publie():
    """La strate lexicale est provisoire : l'ecart est publie."""
    faits = _faits(famille="Portages", titre="Preuve Lean d'un theoreme")

    ecart = pli.ecart_famille(faits)

    assert ecart["strate"] == "Portages"
    assert ecart["deduite"] == "Recherche"
    assert ecart["ecart"] is True


def test_les_effectifs_rendent_les_denominateurs():
    """Chaque dossier compte dans une classe ; le total reste le total."""
    resultats = [
        {"numero": 1, "famille": "Portages", "classe": "fusion",
         "ecart_famille": {"ecart": False}},
        {"numero": 2, "famille": "Portages", "classe": "fusion",
         "ecart_famille": {"ecart": True}},
        {"numero": 3, "famille": "Recherche", "classe": "inconnu",
         "ecart_famille": {"ecart": False}},
    ]

    compte = pli.effectifs(resultats)

    assert compte["total"] == 3
    assert compte["par_classe"] == {"fusion": 2, "inconnu": 1}
    assert compte["par_famille"]["Portages"]["fusion"] == 2
    assert compte["erreurs_de_classement"] == 1


def test_echantillon_fige_et_pilotes():
    """L'echantillon fige : 62 dossiers (50 clos, 12 ouverts), 5 pilotes."""
    assert len(pli.dossiers()) == 62
    assert len(pli.dossiers(pilotes=True)) == 5
    pilotes = pli.dossiers(pilotes=True)
    assert len({famille for _, famille in pilotes}) == 5
    assert pli.EMPREINTE_CAPTURE == (
        "661fddd4e31265057f0909bc430b5c02d977bc1e539ff70ff29eb05b95b5a958"
    )


def test_auditer_accepte_une_collecte_injectee():
    """L'audit se rejoue sur des faits deja collectes (aucun reseau)."""

    def collecte(numero: int, famille: str) -> pli.Faits:
        return _faits(numero=numero, famille=famille,
                      prs=[{"numero": 7, "fusionnee": True, "fusion_le": "x"}])

    rapport = pli.auditer([(1, "Portages"), (2, "Recherche")], collecter=collecte)

    assert rapport["effectifs"]["total"] == 2
    assert rapport["effectifs"]["par_classe"] == {"fusion": 2}
    assert rapport["echantillon"]["empreinte_capture"] == pli.EMPREINTE_CAPTURE


def test_le_cache_ecrit_la_chaine_de_preuves(tmp_path):
    """Le cache porte les faits observes : la chaine de preuves."""
    cache = tmp_path / "preuves.json"

    def collecte(numero: int, famille: str) -> pli.Faits:
        return _faits(numero=numero, famille=famille, titre=f"dossier {numero}",
                      prs=[{"numero": 7, "fusionnee": True, "fusion_le": "x"}])

    pli.auditer([(1, "Portages")], collecter=collecte, cache=cache)

    assert cache.exists()
    brut = __import__("json").loads(cache.read_text(encoding="utf-8"))
    assert brut["empreinte_capture"] == pli.EMPREINTE_CAPTURE
    assert brut["faits"]["1"]["prs"][0]["numero"] == 7


def test_le_rejeu_sans_reseau_donne_le_meme_verdict(tmp_path):
    """Le rejeu ne touche pas le reseau : il rend le meme verdict.

    C'est la « chaine de preuves rejouable » du parent : une fois les
    faits collectes, l'audit se refait hors ligne. La collecte est ici
    une bombe : si le rejeu la touche, le test tombe. Le cache est
    preserve octet pour octet : le rejeu ne reecrit rien.
    """
    cache = tmp_path / "preuves.json"

    def collecte(numero: int, famille: str) -> pli.Faits:
        return _faits(numero=numero, famille=famille, titre=f"dossier {numero}",
                      prs=[{"numero": 7, "fusionnee": True, "fusion_le": "x"}])

    premier = pli.auditer([(1, "Portages"), (2, "Recherche")],
                          collecter=collecte, cache=cache)
    ecrit = cache.read_bytes()

    def collecte_bombe(numero: int, famille: str) -> pli.Faits:
        raise AssertionError("le rejeu ne doit pas toucher le reseau")

    second = pli.auditer([(1, "Portages"), (2, "Recherche")],
                         collecter=collecte_bombe, cache=cache, depuis_cache=True)

    assert second["dossiers"] == premier["dossiers"]
    assert second["effectifs"] == premier["effectifs"]
    assert cache.read_bytes() == ecrit


def test_un_audit_partiel_conserve_les_autres_entrees_du_cache(tmp_path):
    """Le cache est cumulatif : un tour ne retire pas les preuves d'un autre.

    Un audit restreint a deux cibles (`--pilotes`, `--famille`) ne doit pas
    reecrire le cache avec ces seules entrees : les faits des tours
    precedents restent, meme quand les deux tours ne se recoupent pas.
    """
    cache = tmp_path / "preuves.json"

    def collecte(numero: int, famille: str) -> pli.Faits:
        return _faits(numero=numero, famille=famille, titre=f"dossier {numero}",
                      prs=[{"numero": 7, "fusionnee": True, "fusion_le": "x"}])

    pli.auditer([(1, "Portages"), (2, "Recherche"), (3, "Creation")],
                collecter=collecte, cache=cache)
    # Second tour sur des cibles disjointes : rien n'est relu du cache.
    pli.auditer([(4, "Gouvernance"), (5, "Consolidation")],
                collecter=collecte, cache=cache)

    brut = __import__("json").loads(cache.read_text(encoding="utf-8"))
    assert sorted(brut["faits"], key=int) == ["1", "2", "3", "4", "5"]


def test_un_cache_d_une_autre_capture_est_refuse(tmp_path):
    """Un cache fige sous une autre empreinte decrit un autre echantillon."""
    cache = tmp_path / "preuves.json"
    cache.write_text('{"empreinte_capture": "autre", "faits": {}}', encoding="utf-8")

    with pytest.raises(ValueError, match="empreinte"):
        pli.charger_cache(cache)


def test_un_dossier_absent_du_cache_est_une_erreur(tmp_path):
    """Un dossier absent du cache n'est pas un dossier vide : c'est une erreur."""
    cache = tmp_path / "preuves.json"
    cache.write_text('{"empreinte_capture": "' + pli.EMPREINTE_CAPTURE
                     + '", "faits": {}}', encoding="utf-8")

    try:
        pli.auditer([(1, "Portages")], cache=cache, depuis_cache=True)
    except KeyError as exc:
        assert "absent du cache" in str(exc)
    else:
        raise AssertionError("un dossier absent du cache doit lever")


def test_les_limites_sont_ecrites():
    """Les limites sont ecrites : la classe `fusion` ne dit pas le fond.

    La verifiabilite des effectifs porte sur `rapport["dossiers"]` : chaque
    compte est recomptable par enumeration des dossiers. Ce temoin verifie
    seulement que les limites sont ecrites.
    """
    resultats = [
        {"numero": 1, "famille": "Portages", "classe": "fusion", "etat": "closed",
         "ecart_famille": {"ecart": False}, "incertitude": []},
    ]

    rendues = pli.limites(resultats)

    assert any("bon objet de cette PR" in limite for limite in rendues)
    assert any("taux de reussite" in limite for limite in rendues)


def test_les_limites_separent_les_negatifs_sur_temoins_ouverts():
    """Un negatif sur un temoin ouvert n'est pas une livraison manquee."""
    resultats = [
        {"numero": 1, "famille": "Portages", "classe": "doublon", "etat": "open",
         "ecart_famille": {"ecart": False}, "incertitude": []},
        {"numero": 2, "famille": "Portages", "classe": "fusion", "etat": "closed",
         "ecart_famille": {"ecart": False}, "incertitude": []},
    ]

    rendues = pli.limites(resultats)

    assert any("1 dossier(s) encore ouvert(s)" in limite for limite in rendues)
    assert not any("1 dossier(s)" in limite for limite in pli.limites(resultats[1:]))
