"""Temoins de l'ARBITRAGE I7 (#28831) -- le conteneur de consolidation passe en tete.

Issue : #28831 (plan de remediation de l'organe de defilement, #28114).
Arbitrage du coordinateur (10/12, commentaire 7577449047) : **I7 : (a)** --
dans `tapis_rapide.ordonner`, les conteneurs de CONSOLIDATION sont exemptes
de la composante `conteneur` de la clef de tri ; une consolidation passe en
tete meme quand c'est un conteneur.

Ce que ces temoins portent :

- la **regle du conteneur ordinaire** reste entiere (#26926) : il passe apres
  les grains, il porte sa procedure `--paths` ;
- la **clef** elle-meme porte l'exemption (le module `tapis_tri_service`) ;
- l'**invariant I7** de l'organe de mesure (`tapis_defilement`) tient sur un
  pool ou le conteneur de consolidation est servi -- il etait rompu (le
  conteneur etait repousse en second temps, temoin `17417` sur le pool reel
  du 26/11).

Les deux derniers temoins **echouent sur le code d'avant** l'arbitrage : le
tapis servait alors le conteneur de consolidation en dernier, et l'invariant
I7 etait mesure rompu.
"""
from __future__ import annotations

import sys
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_defilement, tapis_equilibre, tapis_rapide, tapis_tri_service

NOW = datetime(2026, 12, 10, 8, 0, tzinfo=UTC)
LANE = "myia-ai-01:CoursIA-2"


def _etat(n: int, *, visites: int = 0, consolidation: bool = False,
          conteneur: bool = False, claim: bool = False,
          cree: str = "2026-11-01T00:00:00Z") -> tapis_rapide.Etat:
    """Un etat du tapis, construit a la main (aucune lecture reseau)."""
    e = tapis_rapide.Etat(n, f"Grain {n}", [], cree, None, n, conteneur, consolidation)
    e.visites = visites
    e.visites_total = visites
    e.mon_claim = claim
    return e


def test_le_conteneur_de_consolidation_passe_en_tete():
    """TEMOIN : un conteneur de consolidation passe DEVANT un grain ordinaire.

    Avant l'arbitrage, la composante `conteneur` de la clef de tri mettait
    ce conteneur en dernier : le grain ordinaire etait servi avant lui.
    """
    etats = [_etat(8001, consolidation=True, conteneur=True), _etat(8002)]
    file = tapis_rapide.ordonner(etats, LANE, NOW, 8)
    numeros = [int(e.numero) for e in file]
    assert numeros[0] == 8001, (
        f"le conteneur de consolidation passe en tete : {numeros}")
    assert numeros.index(8001) < numeros.index(8002)


def test_un_conteneur_ordinaire_passe_apres_les_grains():
    """La regle du conteneur (#26926) reste entiere pour un conteneur ORDINAIRE.

    L'arbitrage exempte les conteneurs de CONSOLIDATION, pas tous les
    conteneurs : un conteneur ordinaire demande une lecture et un `--paths`,
    il ne prend jamais la place d'un grain.
    """
    etats = [_etat(8101, conteneur=True), _etat(8102)]
    file = tapis_rapide.ordonner(etats, LANE, NOW, 8)
    numeros = [int(e.numero) for e in file]
    assert numeros.index(8102) < numeros.index(8101), (
        f"un conteneur ordinaire passe apres les grains : {numeros}")


def test_la_clef_de_service_exempte_le_conteneur_de_consolidation():
    """La clef porte l'exemption : elle est lisible, elle est nommee.

    La composante `conteneur` vaut `FAUX` pour un conteneur de consolidation
    et `VRAI` pour un conteneur ordinaire.
    """
    conso = {8201}
    grain = _etat(8202)
    conso_conteneur = _etat(8201, consolidation=True, conteneur=True)
    conteneur = _etat(8203, conteneur=True)
    jamais = {8201, 8202, 8203}
    assert tapis_tri_service.clef(conso_conteneur, jamais, conso)[2] is False
    assert tapis_tri_service.clef(conteneur, jamais, conso)[2] is True
    assert tapis_tri_service.clef(grain, jamais, conso)[2] is False
    # La consolidation est reconnue par son label ET par sa famille.
    assert tapis_tri_service.est_consolidation(conso_conteneur, conso) is True
    assert tapis_tri_service.est_consolidation(conteneur, conso) is False


def test_l_invariant_i7_tient_apres_l_arbitrage():
    """TEMOIN de bout en bout : l'organe de mesure ne voit plus de rupture.

    L'organe (`tapis_defilement`) mesure l'ordre **effectivement servi** :
    sur ce pool, la consolidation est en tete et l'invariant I7 tient. Avant
    l'arbitrage, le conteneur etait repousse en second temps et l'invariant
    etait mesure rompu.
    """
    etats = [_etat(8301, consolidation=True, conteneur=True),
             _etat(8302), _etat(8303)]
    r = tapis_defilement.ordre(etats, LANE, NOW, grains=8)
    assert r["file"][0] == 8301, f"la consolidation est servie en tete : {r['file']}"
    assert r["consolidation"]["ok"] is True, (
        f"I7 doit tenir apres l'arbitrage : {r['consolidation']['temoins']}")
    assert r["consolidation"]["temoins"] == []
    assert r["rompu"] is False


def test_le_service_garde_la_part_des_conteneurs():
    """`PART_CONTENEURS` garde son adresse : `tapis_blocs.py` la lit de la.

    La constante a change de module (extraction du service, 10/12) ; elle
    est REEXPORTEE par `tapis_rapide.py`, donc l'adresse lue par
    `tapis_blocs` ne change pas et le quota des conteneurs reste le meme.
    """
    assert tapis_rapide.PART_CONTENEURS == tapis_tri_service.PART_CONTENEURS == 0.25


def test_le_service_ne_change_pas_le_reste_de_l_ordre():
    """Le service extrait est EQUIVALENT : claims, quota, second temps, tri.

    Le contrat d'avant l'extraction : les claims de la lane en tete, une
    issue deja visitee ne prend jamais la place d'une jamais visitee, le
    quota des conteneurs borne leur part, et le reste du tour complete le
    lot. Ces quatre points sont la regle #26926/#27590, ils ne bougent pas.
    """
    etats = [
        _etat(8401, claim=True),          # un claim : en tete
        _etat(8402, visites=3),           # deja visitee
        _etat(8403),                      # jamais visitee
        _etat(8404, conteneur=True),      # conteneur ordinaire
    ]
    file = tapis_rapide.ordonner(etats, LANE, NOW, 8)
    numeros = [int(e.numero) for e in file]
    assert numeros[0] == 8401, "le claim est en tete"
    assert numeros.index(8403) < numeros.index(8402), (
        f"une jamais visitee passe avant une deja visitee : {numeros}")
    assert numeros.index(8403) < numeros.index(8404), (
        f"le conteneur ordinaire ne prend pas la place d'un grain : {numeros}")
    assert numeros.index(8404) < numeros.index(8402), (
        f"l'invariant de couverture prime sur l'ordre de service : {numeros}")


def test_le_niveau_place_deja_la_consolidation_en_tete():
    """Le DIAGNOSTIC d'origine reste vrai : c'est le TRI final qui l'a repoussee.

    L'ordre par niveau (bonus de consolidation, mandat du 18/11) servait deja
    la consolidation en tete ; la rotation n'y change rien. Ce n'est que le
    tri final -- la composante `conteneur` -- qui la repoussait. Le
    diagnostic de la cause reste donc valable, et l'arbitrage le corrige au
    bon endroit.
    """
    etats = [_etat(8501, consolidation=True, conteneur=True), _etat(8502)]
    conso = tapis_equilibre.familles_consolidation(etats)
    niveau_1 = tapis_equilibre.niveau(etats[0], conso, NOW)
    niveau_2 = tapis_equilibre.niveau(etats[1], conso, NOW)
    assert niveau_1 < niveau_2, (
        f"la consolidation a le meilleur niveau : {niveau_1} / {niveau_2}")
    ordre = tapis_equilibre.ordre(etats, list(etats), "graine", NOW, rotation=True)
    assert [int(e.numero) for e in ordre] == [8501, 8502], (
        "l'ordre par niveau sert la consolidation d'abord")
