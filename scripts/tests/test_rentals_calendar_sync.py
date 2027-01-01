"""Tests de ``scripts/rentals/calendar_sync.py`` (issue #20387, données fictives).

Hermétiques : bibliothèque standard et pytest seulement, aucun réseau, aucun
compte. Les deux exports d'exemple livrés avec le module servent de scénario de
référence ; les cas de bord sont construits dans le test.
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import sys
from datetime import datetime, timedelta, timezone, tzinfo
from pathlib import Path
from zoneinfo import ZoneInfoNotFoundError

import pytest

_CHEMIN = Path(__file__).resolve().parents[1] / "rentals" / "calendar_sync.py"
_SPEC = importlib.util.spec_from_file_location("rentals_calendar_sync", _CHEMIN)
cs = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = cs
_SPEC.loader.exec_module(cs)

MARGE = timedelta(minutes=60)


# --- constructions -----------------------------------------------------------


class _FuseauFixe(tzinfo):
    """Fuseau à décalage constant, indépendant de la base IANA du poste."""

    def __init__(self, decalage: timedelta) -> None:
        self._decalage = decalage

    def utcoffset(self, dt: datetime | None) -> timedelta:
        return self._decalage

    def dst(self, dt: datetime | None) -> timedelta:
        return timedelta(0)

    def tzname(self, dt: datetime | None) -> str:
        return "FIXE"


_FUSEAUX = {
    "Fictif/UTC": timezone.utc,
    "Fictif/PlusDeux": _FuseauFixe(timedelta(hours=2)),
}


def _resolveur_fixe(nom: str) -> tzinfo:
    try:
        return _FUSEAUX[nom]
    except KeyError as exc:
        raise ZoneInfoNotFoundError(nom) from exc


def _instant(texte: str) -> datetime:
    return datetime.strptime(texte, "%Y%m%dT%H%M%SZ").replace(tzinfo=timezone.utc)


def evenement(
    uid: str,
    plateforme: str,
    debut: str,
    fin: str,
    nature: str = cs.RESERVATION,
    cree: str | None = None,
    lie_a: str | None = None,
) -> cs.Evenement:
    return cs.Evenement(
        uid,
        plateforme,
        _instant(debut),
        _instant(fin),
        nature,
        None if cree is None else _instant(cree),
        "",
        lie_a,
    )


def vevent(
    uid: str,
    debut: str,
    fin: str | None,
    *,
    stamp: str | None = None,
    cree: str | None = None,
    categories: str | None = None,
    lie_a: str | None = None,
    status: str | None = None,
    summary: str | None = None,
    duree: str | None = None,
    extra: list[str] | None = None,
) -> list[str]:
    lignes = ["BEGIN:VEVENT", f"UID:{uid}"]
    if stamp is not None:
        lignes.append(f"DTSTAMP:{stamp}")
    if cree is not None:
        lignes.append(f"CREATED:{cree}")
    lignes.append(f"DTSTART:{debut}")
    if fin is not None:
        lignes.append(f"DTEND:{fin}")
    if duree is not None:
        lignes.append(f"DURATION:{duree}")
    if summary is not None:
        lignes.append(f"SUMMARY:{summary}")
    if categories is not None:
        lignes.append(f"CATEGORIES:{categories}")
    if lie_a is not None:
        lignes.append(f"RELATED-TO:{lie_a}")
    if status is not None:
        lignes.append(f"STATUS:{status}")
    lignes += extra or []
    lignes.append("END:VEVENT")
    return lignes


def calendrier(*evenements: list[str], crlf: bool = False) -> str:
    fin = "\r\n" if crlf else "\n"
    lignes = ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//Test//FR"]
    for evenement_ics in evenements:
        lignes += evenement_ics
    lignes.append("END:VCALENDAR")
    return fin.join(lignes) + fin


@pytest.fixture(scope="module")
def exemples() -> tuple[cs.Export, cs.Export, list[cs.Evenement]]:
    """Les deux exports fictifs livrés avec le module, et leur fusion."""
    a = cs.lire_fichier_ics(cs.DOSSIER_EXEMPLES / "plateforme-a.ics", "plateforme-a")
    b = cs.lire_fichier_ics(cs.DOSSIER_EXEMPLES / "plateforme-b.ics", "plateforme-b")
    return a, b, cs.fusionner(a.evenements, b.evenements)


def _conflits(
    evenements: list[cs.Evenement], marge: timedelta = MARGE
) -> list[tuple[str, tuple[str, ...]]]:
    return [
        (conflit.nature, tuple(evenement.uid for evenement in conflit.reservations))
        for conflit in cs.conflits(evenements, marge)
    ]


def _plans(evenements: list[cs.Evenement], entrantes: list[cs.Evenement]) -> list[tuple[str, str, tuple[str, ...]]]:
    return [
        (plan.reservation.uid, plan.statut, tuple(cause.uid for cause in plan.causes))
        for plan in cs.plans_de_blocage(evenements, entrantes)
    ]


# --- lecture d'un export -----------------------------------------------------


def test_les_exemples_lisent_reservations_blocages_et_annulations(exemples) -> None:
    a, b, _ = exemples
    assert [(e.uid, e.nature) for e in a.evenements] == [
        ("R-A1", cs.RESERVATION),
        ("R-A2", cs.RESERVATION),
        ("R-A3", cs.RESERVATION),
        ("BLOC-A-B1", cs.BLOCAGE),
        ("BLOC-A-B3", cs.BLOCAGE),
    ]
    assert a.annules == 1
    assert [(e.uid, e.nature) for e in b.evenements] == [
        ("R-B1", cs.RESERVATION),
        ("R-B2", cs.RESERVATION),
        ("R-B3", cs.RESERVATION),
        ("BLOC-B-A2", cs.BLOCAGE),
    ]
    assert b.annules == 0
    premier = a.evenements[0]
    assert (premier.debut, premier.fin, premier.cree) == (
        _instant("20270312T180000Z"),
        _instant("20270315T180000Z"),
        _instant("20270301T143000Z"),
    )
    # SUMMARY replié sur deux lignes, virgules échappées (RFC 5545, section 3.1).
    assert premier.titre == "Reservation A1, fictive, repliee sur deux lignes"
    # Le composant VALARM imbriqué n'est pas lu comme une propriété de l'événement.
    blocage_b1 = a.evenements[3]
    assert (blocage_b1.lie_a, blocage_b1.cree) == ("R-B1", _instant("20270228T110025Z"))


def test_lire_ics_decode_le_texte_echappe() -> None:
    resume = "SUMMARY:Un titre\\, une virgule\\; un point-virgule\\net une ligne"
    export = cs.lire_ics(calendrier(vevent("X", "20270312T180000Z", "20270312T190000Z", extra=[resume])), "p")
    assert export.evenements[0].titre == "Un titre, une virgule; un point-virgule\net une ligne"


def test_lire_ics_accepte_crlf_comme_fin_de_ligne() -> None:
    evenement_ics = vevent("X", "20270312T180000Z", "20270312T190000Z", stamp="20270301T000000Z", summary="Deux\\nmots")
    lf = cs.lire_ics(calendrier(evenement_ics), "p")
    crlf = cs.lire_ics(calendrier(evenement_ics, crlf=True), "p")
    assert lf == crlf
    assert crlf.evenements[0].debut == _instant("20270312T180000Z")


def test_lire_ics_ignore_les_lignes_d_un_composant_imbrique() -> None:
    # Contrôle négatif : lues au premier rang, ces lignes annuleraient l'événement
    # et doubleraient son SUMMARY.
    alarme = ["BEGIN:VALARM", "STATUS:CANCELLED", "SUMMARY:Rappel", "TRIGGER:-PT15M", "END:VALARM"]
    evenement_ics = vevent(
        "X",
        "20270312T180000Z",
        "20270312T190000Z",
        status="CONFIRMED",
        summary="Titre",
        extra=alarme,
    )
    export = cs.lire_ics(calendrier(evenement_ics), "p")
    assert [(e.uid, e.titre) for e in export.evenements] == [("X", "Titre")]
    assert export.annules == 0


@pytest.mark.parametrize(
    "parametres, attendu",
    [
        (";TZID=Fictif/PlusDeux", "20270312T160000Z"),
        (';TZID="Fictif/PlusDeux"', "20270312T160000Z"),
        (";VALUE=DATE-TIME;TZID=Fictif/PlusDeux", "20270312T160000Z"),
    ],
)
def test_lire_ics_convertit_un_fuseau_nomme(parametres: str, attendu: str) -> None:
    lignes = [
        "BEGIN:VEVENT",
        "UID:X",
        f"DTSTART{parametres}:20270312T180000",
        f"DTEND{parametres}:20270312T190000",
        "END:VEVENT",
    ]
    export = cs.lire_ics(calendrier(lignes), "p", resolveur=_resolveur_fixe)
    assert export.evenements[0].debut == _instant(attendu)


def test_lire_ics_suit_l_heure_d_ete_d_un_fuseau_reel() -> None:
    lignes = [
        "BEGIN:VEVENT",
        "UID:X",
        "DTSTART;TZID=Europe/Paris:20270312T180000",
        "DTEND;TZID=Europe/Paris:20270312T190000",
        "END:VEVENT",
    ]
    heure_hiver = cs.lire_ics(calendrier(lignes), "p").evenements[0]
    assert heure_hiver.debut == _instant("20270312T170000Z")
    lignes[2], lignes[3] = "DTSTART;TZID=Europe/Paris:20270712T180000", "DTEND;TZID=Europe/Paris:20270712T190000"
    heure_ete = cs.lire_ics(calendrier(lignes), "p").evenements[0]
    assert heure_ete.debut == _instant("20270712T160000Z")


def test_lire_ics_refuse_une_heure_flottante_sans_fuseau_par_defaut() -> None:
    evenement_ics = vevent("X", "20270312T180000", "20270312T190000")
    with pytest.raises(cs.ErreurIcs, match="heure flottante"):
        cs.lire_ics(calendrier(evenement_ics), "p", resolveur=_resolveur_fixe)
    export = cs.lire_ics(calendrier(evenement_ics), "p", fuseau="Fictif/PlusDeux", resolveur=_resolveur_fixe)
    assert export.evenements[0].debut == _instant("20270312T160000Z")


def test_lire_ics_lit_une_journee_entiere() -> None:
    def journalier(uid: str, fin: str | None) -> cs.Evenement:
        lignes = ["BEGIN:VEVENT", f"UID:{uid}", "DTSTART;VALUE=DATE:20270312"]
        if fin is not None:
            lignes.append(f"DTEND;VALUE=DATE:{fin}")
        lignes.append("END:VEVENT")
        return cs.lire_ics(calendrier(lignes), "p", fuseau="Fictif/UTC", resolveur=_resolveur_fixe).evenements[0]

    bornee = journalier("J", "20270313")
    assert (bornee.debut, bornee.fin) == (_instant("20270312T000000Z"), _instant("20270313T000000Z"))
    # Sans DTEND ni DURATION, une journée entière dure un jour.
    assert journalier("K", None).fin == _instant("20270313T000000Z")


def test_lire_ics_refuse_une_journee_entiere_sans_fuseau_par_defaut() -> None:
    lignes = ["BEGIN:VEVENT", "UID:J", "DTSTART;VALUE=DATE:20270312", "END:VEVENT"]
    with pytest.raises(cs.ErreurIcs, match="journée entière"):
        cs.lire_ics(calendrier(lignes), "p", resolveur=_resolveur_fixe)


@pytest.mark.parametrize(
    "duree, fin",
    [
        ("PT3H30M", "20270312T213000Z"),
        ("P1DT2H", "20270313T200000Z"),
        ("PT45S", "20270312T180045Z"),
        ("P1W", "20270319T180000Z"),
    ],
)
def test_lire_ics_lit_une_duree(duree: str, fin: str) -> None:
    export = cs.lire_ics(calendrier(vevent("X", "20270312T180000Z", None, duree=duree)), "p")
    assert export.evenements[0].fin == _instant(fin)


@pytest.mark.parametrize(
    "propriete",
    ["RRULE:FREQ=DAILY;COUNT=3", "RDATE:20270412T180000Z", "RECURRENCE-ID:20270312T180000Z"],
)
def test_lire_ics_refuse_une_recurrence_plutot_que_de_l_estimer(propriete: str) -> None:
    evenement_ics = vevent("X", "20270312T180000Z", "20270312T190000Z", extra=[propriete])
    with pytest.raises(cs.ErreurIcs, match="récurrence non lue"):
        cs.lire_ics(calendrier(evenement_ics), "p")


def test_lire_ics_ignore_et_compte_les_annules() -> None:
    valide = vevent("V", "20270312T180000Z", "20270312T190000Z")
    annule = vevent("A", "20270312T180000Z", "20270312T190000Z", status="CANCELLED")
    export = cs.lire_ics(calendrier(valide, annule), "p")
    assert [e.uid for e in export.evenements] == ["V"]
    assert export.annules == 1


@pytest.mark.parametrize(
    "lignes, motif",
    [
        (["BEGIN:VEVENT", "DTSTART:20270312T180000Z", "DTEND:20270312T190000Z", "END:VEVENT"], "UID absente"),
        (["BEGIN:VEVENT", "UID:X", "END:VEVENT"], "DTSTART absente"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:20270312T180000Z", "END:VEVENT"], "ni DTEND ni DURATION"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:20270312T180000Z", "DTEND:20270312T180000Z", "END:VEVENT"], "fin antérieure"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:20270312T180000Z", "DTEND:20270312T170000Z", "END:VEVENT"], "fin antérieure"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:20270312T180000Z", "DURATION:-PT1H", "END:VEVENT"], "fin antérieure"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:20270312T180000Z", "DURATION:PT", "END:VEVENT"], "durée attendue"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:20270312T180000Z", "DURATION:1H", "END:VEVENT"], "durée attendue"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:12/03/2027 18:00", "DTEND:20270312T190000Z", "END:VEVENT"], "instant attendu"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART;VALUE=PERIOD:20270312T180000Z/20270312T190000Z", "END:VEVENT"], "PERIOD"),
        (["BEGIN:VEVENT", "UID:X", "DTSTART:20270312T180000Z", "DTSTART:20270312T190000Z", "END:VEVENT"], "propriété répétée"),
        (
            [
                "BEGIN:VEVENT",
                "UID:X",
                "CREATED:20270301T100000Z",
                "CREATED:20270301T100000Z",
                "DTSTART:20270312T180000Z",
                "DTEND:20270312T190000Z",
                "END:VEVENT",
            ],
            "propriété répétée",
        ),
        (["BEGIN:VEVENT", "UID:X", "SUMMARY sans separateur", "DTSTART:20270312T180000Z", "END:VEVENT"], "sans séparateur"),
        (
            [
                "BEGIN:VEVENT",
                "UID:X",
                "DTSTART;TZID=Fictif/Inconnu:20270312T180000",
                "DTEND;TZID=Fictif/Inconnu:20270312T190000",
                "END:VEVENT",
            ],
            "fuseau inconnu",
        ),
    ],
)
def test_lire_ics_refuse_un_evenement_inexploitable(lignes: list[str], motif: str) -> None:
    with pytest.raises(cs.ErreurIcs, match=motif):
        cs.lire_ics(calendrier(lignes), "p", resolveur=_resolveur_fixe)


def test_lire_ics_refuse_un_uid_repete_et_un_evenement_non_ferme() -> None:
    evenement_ics = vevent("X", "20270312T180000Z", "20270312T190000Z")
    with pytest.raises(cs.ErreurIcs, match="UID répété"):
        cs.lire_ics(calendrier(evenement_ics, evenement_ics), "p")
    with pytest.raises(cs.ErreurIcs, match="non fermé"):
        cs.lire_ics(calendrier(evenement_ics[:-1]), "p")


def test_lire_fichier_ics_nomme_le_fichier_absent(tmp_path: Path) -> None:
    with pytest.raises(cs.ErreurIcs, match="inconnu.ics"):
        cs.lire_fichier_ics(tmp_path / "inconnu.ics", "p")


# --- fusion et conflits ------------------------------------------------------


def test_fusionner_trie_le_calendrier_consolide(exemples) -> None:
    a, b, tous = exemples
    assert [e.uid for e in tous] == [
        "BLOC-A-B1",
        "R-B1",
        "R-A1",
        "R-B2",
        "BLOC-B-A2",
        "R-A2",
        "BLOC-A-B3",
        "R-B3",
        "R-A3",
    ]
    # L'ordre des exports ne change pas le calendrier.
    assert cs.fusionner(b.evenements, a.evenements) == tous


def test_le_chevauchement_est_semi_ouvert() -> None:
    rendu = evenement("a", "p", "20270312T180000Z", "20270312T190000Z")
    repris_a_l_heure = evenement("b", "q", "20270312T190000Z", "20270312T200000Z")
    repris_une_seconde_avant = evenement("c", "q", "20270312T185959Z", "20270312T200000Z")
    assert not cs.chevauchent(rendu, repris_a_l_heure)
    assert cs.chevauchent(rendu, repris_une_seconde_avant)


def test_les_exemples_portent_trois_natures_de_conflit(exemples) -> None:
    _, _, tous = exemples
    assert _conflits(tous) == [
        (cs.DOUBLE_RESERVATION, ("R-A1", "R-B2")),
        (cs.MARGE_INSUFFISANTE, ("R-A2", "R-B3")),
        (cs.BLOCAGE_MANQUANT, ("R-A3",)),
    ]


def test_la_marge_ne_change_pas_les_doubles_reservations(exemples) -> None:
    _, _, tous = exemples
    sans_marge = [(cs.DOUBLE_RESERVATION, ("R-A1", "R-B2")), (cs.BLOCAGE_MANQUANT, ("R-A3",))]
    # R-A2 rend le véhicule à 10:00, R-B3 le reprend à 10:30 : 30 min d'écart.
    assert _conflits(tous, timedelta(minutes=30)) == sans_marge
    assert _conflits(tous, timedelta(0)) == sans_marge
    assert _conflits(tous, timedelta(minutes=31)) == [
        (cs.DOUBLE_RESERVATION, ("R-A1", "R-B2")),
        (cs.MARGE_INSUFFISANTE, ("R-A2", "R-B3")),
        (cs.BLOCAGE_MANQUANT, ("R-A3",)),
    ]


def test_une_marge_negative_est_refusee(exemples) -> None:
    _, _, tous = exemples
    with pytest.raises(ValueError, match="négative"):
        cs.conflits(tous, timedelta(minutes=-1))
    with pytest.raises(ValueError, match="négative"):
        cs.plans_de_blocage(tous, [], timedelta(minutes=-1))


def test_deux_reservations_d_une_meme_plateforme_ne_forment_pas_un_conflit() -> None:
    # p1, p2 et q1 se chevauchent tous les trois. q1 forme une double réservation
    # avec p1 et avec p2 ; p1 et p2, même plateforme, n'en forment pas : ce n'est
    # pas à l'assistant de trancher entre deux réservations d'une même plateforme.
    p1 = evenement("p1", "p", "20270312T180000Z", "20270313T180000Z")
    p2 = evenement("p2", "p", "20270312T180000Z", "20270313T180000Z")
    q1 = evenement("q1", "q", "20270312T180000Z", "20270313T180000Z")
    assert _conflits([p1, p2, q1]) == [
        (cs.DOUBLE_RESERVATION, ("p1", "q1")),
        (cs.DOUBLE_RESERVATION, ("p2", "q1")),
    ]


def test_un_meme_uid_sur_deux_plateformes_ne_mele_pas_les_reservations(exemples) -> None:
    _, _, tous = exemples
    # Le UID "42" désigne une réservation différente sur chaque plateforme.
    connus = [e for e in tous if not e.uid.startswith("R-")] + [
        evenement("42", "plateforme-a", "20270410T100000Z", "20270410T180000Z"),
        evenement("42", "plateforme-b", "20270418T100000Z", "20270418T180000Z"),
    ]
    entree = evenement("E", "plateforme-a", "20270418T100000Z", "20270418T180000Z")
    assert _plans(connus, [entree]) == [("E", cs.ALERTE_DOUBLE_RESERVATION, ("42",))]
    delais = {d.plateforme: d for d in cs.mesure_delais(connus).par_reservation}
    assert (delais["plateforme-a"].nature, delais["plateforme-b"].nature) == (cs.MANQUANT, cs.MANQUANT)


def test_un_blocage_lie_qui_ne_couvre_pas_la_reservation_est_signale() -> None:
    reservation = evenement("R", "p", "20270312T180000Z", "20270315T180000Z", cree="20270301T143000Z")
    blocage = evenement("B", "q", "20270312T180000Z", "20270314T180000Z", cs.BLOCAGE, "20270301T143040Z", "R")
    assert _conflits([reservation, blocage]) == [(cs.BLOCAGE_PARTIEL, ("R", "B"))]
    # Le délai se lit quand même : le lien est la trace de l'assistant.
    assert cs.resume_delais(cs.mesure_delais([reservation, blocage]))["nb_assistant"] == 1


# --- appariement et délais ---------------------------------------------------


def test_apparier_distingue_blocage_de_l_assistant_et_blocage_hors_assistant(exemples) -> None:
    _, _, tous = exemples
    apparies = cs.apparier(tous)
    assert {a.reservation.uid: (a.blocage.uid, a.par_assistant) for a in apparies.values()} == {
        "R-B1": ("BLOC-A-B1", True),
        "R-A2": ("BLOC-B-A2", False),
        "R-B3": ("BLOC-A-B3", True),
    }


def test_apparier_ne_devine_pas_quand_deux_reservations_tiennent_dans_le_blocage() -> None:
    blocage = evenement("BLOC", "q", "20270310T080000Z", "20270311T180000Z", cs.BLOCAGE)
    r1 = evenement("R1", "p", "20270310T090000Z", "20270310T120000Z")
    r2 = evenement("R2", "p", "20270310T140000Z", "20270310T170000Z")
    assert cs.apparier([blocage, r1, r2]) == {}


def test_apparier_ne_lie_pas_un_blocage_a_une_reservation_de_sa_plateforme() -> None:
    reservation = evenement("R", "p", "20270312T180000Z", "20270313T180000Z")
    blocage = evenement("B", "p", "20270312T170000Z", "20270313T190000Z", cs.BLOCAGE, lie_a="R")
    assert cs.apparier([reservation, blocage]) == {}


def test_les_delais_des_exemples_se_mesurent_cas_par_cas(exemples) -> None:
    _, _, tous = exemples
    mesure = cs.mesure_delais(tous)
    assert [(d.reservation, d.nature, d.delai) for d in mesure.par_reservation] == [
        ("R-B1", cs.ASSISTANT, timedelta(seconds=25)),
        ("R-A1", cs.DOUBLE, None),
        ("R-B2", cs.DOUBLE, None),
        ("R-A2", cs.HORS_ASSISTANT, timedelta(hours=3, minutes=12)),
        ("R-B3", cs.ASSISTANT, timedelta(seconds=30)),
        ("R-A3", cs.MANQUANT, None),
    ]
    assert cs.resume_delais(mesure) == {
        "nb_reservations": 6,
        "nb_assistant": 2,
        "nb_hors_assistant": 1,
        "nb_manquants": 1,
        "nb_doubles": 2,
        "nb_incertains": 0,
        "nb_incoherents": 0,
        "max_assistant_s": 30,
        "max_hors_assistant_s": 11520,
        "max_tous_s": 11520,
        "mediane_tous_s": 30,
    }


def test_un_delai_incertain_ou_incoherent_ne_s_invente_pas() -> None:
    sans_date = evenement("S", "p", "20270312T180000Z", "20270313T180000Z")
    bloc_sans_date = evenement("BS", "q", "20270312T170000Z", "20270313T190000Z", cs.BLOCAGE, lie_a="S")
    en_retard = evenement("T", "p", "20270314T180000Z", "20270315T180000Z", cree="20270310T090000Z")
    bloc_en_retard = evenement("BT", "q", "20270314T170000Z", "20270315T190000Z", cs.BLOCAGE, "20270310T080000Z", "T")
    mesure = cs.mesure_delais([sans_date, bloc_sans_date, en_retard, bloc_en_retard])
    assert [(d.reservation, d.nature, d.delai) for d in mesure.par_reservation] == [
        ("S", cs.INCERTAIN, None),
        ("T", cs.INCOHERENT, None),
    ]
    assert mesure.delais_mesures() == []
    assert cs.resume_delais(mesure)["max_tous_s"] is None


def test_la_date_de_creation_prime_sur_le_timbre_de_revision() -> None:
    export = cs.lire_ics(
        calendrier(
            vevent("X", "20270312T180000Z", "20270312T190000Z", stamp="20270305T100000Z", cree="20270301T100000Z")
        ),
        "p",
    )
    assert export.evenements[0].cree == _instant("20270301T100000Z")
    sans_creation = cs.lire_ics(
        calendrier(vevent("X", "20270312T180000Z", "20270312T190000Z", stamp="20270305T100000Z")), "p"
    )
    assert sans_creation.evenements[0].cree == _instant("20270305T100000Z")


def test_une_revision_tardive_ne_fausse_pas_le_delai() -> None:
    """Contrôle négatif : le même délai, lu sur le seul ``DTSTAMP``, paraît incohérent."""
    reservation = vevent(
        "R", "20270312T180000Z", "20270313T180000Z", stamp="20270305T100000Z", cree="20270301T100000Z"
    )
    blocage = vevent(
        "B", "20270312T170000Z", "20270313T190000Z", stamp="20270301T100030Z", categories="BLOCAGE", lie_a="R"
    )
    a = cs.lire_ics(calendrier(reservation), "p")
    b = cs.lire_ics(calendrier(blocage), "q")
    (lu,) = cs.mesure_delais(cs.fusionner(a.evenements, b.evenements)).par_reservation
    assert (lu.nature, lu.delai) == (cs.ASSISTANT, timedelta(seconds=30))
    a_sans_creation = cs.lire_ics(calendrier(vevent("R", "20270312T180000Z", "20270313T180000Z", stamp="20270305T100000Z")), "p")
    (relu,) = cs.mesure_delais(cs.fusionner(a_sans_creation.evenements, b.evenements)).par_reservation
    assert (relu.nature, relu.delai) == (cs.INCOHERENT, None)


# --- plans de blocage --------------------------------------------------------


def test_trois_statuts_sur_les_exemples(exemples) -> None:
    _, _, tous = exemples
    entrantes = [
        evenement("E1", "plateforme-a", "20270316T130000Z", "20270317T130000Z"),
        evenement("E2", "plateforme-a", "20270316T123000Z", "20270317T123000Z"),
        evenement("E3", "plateforme-b", "20270313T120000Z", "20270314T120000Z"),
    ]
    assert _plans(tous, entrantes) == [
        ("E1", cs.A_PREPARER, ()),
        ("E2", cs.ALERTE_MARGE, ("R-B2",)),
        ("E3", cs.ALERTE_DOUBLE_RESERVATION, ("R-A1",)),
    ]
    (premier, *_) = cs.plans_de_blocage(tous, entrantes)
    assert premier.fenetre == (_instant("20270316T120000Z"), _instant("20270317T140000Z"))


def test_une_reservation_deja_bloquee_est_reconnue() -> None:
    connue = evenement("R-X", "p", "20270410T100000Z", "20270410T180000Z")
    blocage = evenement("B-X", "q", "20270410T090000Z", "20270410T190000Z", cs.BLOCAGE, lie_a="R-X")
    meme_creneau = evenement("E", "p", "20270410T100000Z", "20270410T180000Z")
    assert _plans([connue, blocage], [meme_creneau]) == [("E", cs.DEJA_BLOQUE, ("B-X",))]
    # Un créneau plus long, que le blocage existant ne couvre plus en entier : à préparer.
    plus_long = evenement("E", "p", "20270410T100000Z", "20270410T183000Z")
    assert _plans([connue, blocage], [plus_long]) == [("E", cs.A_PREPARER, ())]


def test_deux_reservations_simultanees_sont_toutes_deux_en_alerte(exemples) -> None:
    _, _, tous = exemples
    entrantes = [
        evenement("E1", "plateforme-a", "20270402T100000Z", "20270402T180000Z"),
        evenement("E2", "plateforme-b", "20270402T140000Z", "20270402T200000Z"),
    ]
    assert _plans(tous, entrantes) == [
        ("E1", cs.ALERTE_DOUBLE_RESERVATION, ("E2",)),
        ("E2", cs.ALERTE_DOUBLE_RESERVATION, ("E1",)),
    ]


def test_une_alerte_passe_avant_une_marge_insuffisante(exemples) -> None:
    _, _, tous = exemples
    # Le 15/03 de 17:30 à 18:00 : chevauche R-A1 (double réservation).
    entree = evenement("E", "plateforme-b", "20270315T173000Z", "20270315T180000Z")
    assert _plans(tous, [entree]) == [("E", cs.ALERTE_DOUBLE_RESERVATION, ("R-A1",))]


def test_une_entree_qui_n_est_pas_une_reservation_est_refusee(exemples) -> None:
    _, _, tous = exemples
    with pytest.raises(ValueError, match="une entrante est une réservation"):
        cs.plans_de_blocage(tous, [evenement("B", "p", "20270410T100000Z", "20270410T180000Z", cs.BLOCAGE)])


# --- rendu et ligne de commande ----------------------------------------------


@pytest.mark.parametrize(
    "duree, attendu",
    [
        (timedelta(0), "0 s"),
        (timedelta(seconds=25), "25 s"),
        (timedelta(seconds=90), "1 min 30 s"),
        (timedelta(minutes=60), "1 h"),
        (timedelta(hours=3, minutes=12), "3 h 12 min"),
        (timedelta(days=1, hours=2), "1 j 2 h"),
        (timedelta(days=5, hours=4, minutes=10, seconds=3), "5 j 4 h 10 min 3 s"),
    ],
)
def test_formater_duree(duree: timedelta, attendu: str) -> None:
    assert cs.formater_duree(duree) == attendu


def test_le_rapport_machine_rend_les_mesures(exemples) -> None:
    a, b, tous = exemples
    rapport = cs.rapport(tous, MARGE, [a, b])
    assert rapport["run"].startswith("run-")
    assert rapport["marge_min"] == 60
    assert rapport["sources"] == [
        {"plateforme": "plateforme-a", "reservations": 3, "blocages": 2, "annules": 1},
        {"plateforme": "plateforme-b", "reservations": 3, "blocages": 1, "annules": 0},
    ]
    assert [evenement["uid"] for evenement in rapport["calendrier"]] == [e.uid for e in tous]
    assert rapport["conflits"] == [
        {"nature": "DOUBLE_RESERVATION", "reservations": ["R-A1", "R-B2"]},
        {"nature": "MARGE_INSUFFISANTE", "reservations": ["R-A2", "R-B3"]},
        {"nature": "BLOCAGE_MANQUANT", "reservations": ["R-A3"]},
    ]
    delais = rapport["delais"]
    assert delais["nb_reservations"] == 6
    assert [d["secondes"] for d in delais["par_reservation"]] == [25, None, None, 11520, 30, None]
    assert (delais["max_assistant_s"], delais["max_tous_s"], delais["mediane_tous_s"]) == (30, 11520, 30)


def test_cli_audit_imprime_les_mesures_des_exemples(capsys) -> None:
    assert cs.main(["audit"]) == 0
    texte = capsys.readouterr().out
    assert "R-A1 (plateforme-a) x R-B2 (plateforme-b)" in texte
    assert "R-A2 (plateforme-a) / R-B3 (plateforme-b) : ecart 30 min, marge 1 h" in texte
    assert "BLOCAGE_MANQUANT     R-A3 (plateforme-a)" in texte
    assert "R-B3       plateforme-b   ASSISTANT          30 s" in texte
    assert "2 par l'assistant (max 30 s)" in texte
    assert "2 en double reservation" in texte


def test_cli_audit_json_se_lit(capsys) -> None:
    assert cs.main(["audit", "--json", "--marge", "15"]) == 0
    rapport = json.loads(capsys.readouterr().out)
    assert rapport["marge_min"] == 15
    assert [c["nature"] for c in rapport["conflits"]] == ["DOUBLE_RESERVATION", "BLOCAGE_MANQUANT"]


def test_cli_plan_rend_un_statut_par_reservation_entrante(capsys) -> None:
    arguments = [
        "plan",
        "--sur", "plateforme-a",
        "--debut", "2027-04-02T10:00Z",
        "--fin", "2027-04-02T18:00Z",
        "--sur", "plateforme-b",
        "--debut", "2027-04-02T14:00+00:00",
        "--fin", "2027-04-02T20:00+00:00",
    ]
    assert cs.main(arguments) == 0
    texte = capsys.readouterr().out
    assert texte.count("statut : ALERTE_DOUBLE_RESERVATION") == 2
    assert "cause : ENTRANTE-2 (plateforme-b, reservation)" in texte
    assert "cause : ENTRANTE-1 (plateforme-a, reservation)" in texte
    assert cs.main([*arguments, "--json"]) == 0
    plans = json.loads(capsys.readouterr().out)
    assert [(p["uid"], p["statut"]) for p in plans] == [
        ("ENTRANTE-1", "ALERTE_DOUBLE_RESERVATION"),
        ("ENTRANTE-2", "ALERTE_DOUBLE_RESERVATION"),
    ]
    assert plans[0]["fenetre"] == {"debut": "2027-04-02T09:00:00+00:00", "fin": "2027-04-02T19:00:00+00:00"}


def test_cli_plan_lit_deux_autres_exports(capsys, tmp_path: Path) -> None:
    (tmp_path / "p.ics").write_text(calendrier(vevent("R-X", "20270410T100000Z", "20270410T180000Z")), encoding="utf-8")
    blocage = vevent(
        "B-X",
        "20270410T090000Z",
        "20270410T190000Z",
        categories="BLOCAGE",
        lie_a="R-X",
    )
    (tmp_path / "q.ics").write_text(calendrier(blocage), encoding="utf-8")
    arguments = [
        "plan",
        "--a", str(tmp_path / "p.ics"),
        "--b", str(tmp_path / "q.ics"),
        "--plateforme-a", "p",
        "--plateforme-b", "q",
        "--sur", "p",
        "--debut", "2027-04-10T10:00Z",
        "--fin", "2027-04-10T18:00Z",
    ]
    assert cs.main(arguments) == 0
    texte = capsys.readouterr().out
    assert "statut : DEJA_BLOQUE" in texte
    assert "cause : B-X (q, blocage)" in texte


def test_cli_refuse_une_date_sans_fuseau_et_un_fichier_absent(capsys, tmp_path: Path) -> None:
    assert cs.main(["plan", "--sur", "p", "--debut", "2027-03-25T10:00", "--fin", "2027-03-26T10:00Z"]) == 1
    assert "preciser le fuseau" in capsys.readouterr().err
    assert cs.main(["audit", "--a", str(tmp_path / "absent.ics")]) == 1
    assert "absent.ics" in capsys.readouterr().err
    assert cs.main(["audit", "--plateforme-a", "meme", "--plateforme-b", "meme"]) == 1
    assert "noms differents" in capsys.readouterr().err


def test_cli_exige_autant_de_debuts_que_de_fins(capsys) -> None:
    arguments = ["plan", "--sur", "p", "--debut", "2027-03-25T10:00Z", "--fin", "2027-03-26T10:00Z", "--sur", "q"]
    assert cs.main(arguments) == 1
    assert "meme nombre de fois" in capsys.readouterr().err


@pytest.mark.parametrize("arguments", [["--help"], ["audit", "--help"], ["plan", "--help"]])
def test_cli_aide(arguments: list[str], capsys) -> None:
    with pytest.raises(SystemExit) as arret:
        cs.main(arguments)
    assert arret.value.code == 0
    assert "calendar_sync.py" in capsys.readouterr().out


# --- README ------------------------------------------------------------------

_LISIBLE = _CHEMIN.parent / "README.md"


def _blocs(texte: str, langage: str) -> list[str]:
    """Blocs de code d'un langage, tels qu'ils sont ecrits dans le README."""
    return re.findall(r"```" + langage + r"\n(.*?)\n```", texte, flags=re.S)


def _commande(bloc: str) -> tuple[list[str], list[str]]:
    """Mots de la commande d'un bloc console, puis lignes de la sortie affichee."""
    lignes = bloc.split("\n")
    mots: list[str] = []
    for numero, ligne in enumerate(lignes):
        morceau = ligne[2:] if ligne.startswith("$ ") else ligne
        if morceau.endswith("\\"):
            mots += morceau[:-1].split()
            continue
        return mots + morceau.split(), lignes[numero + 1 :]
    raise AssertionError("bloc console sans commande")


def test_les_sorties_affichees_du_readme_sont_celles_de_la_cli(capsys) -> None:
    """Le README montre une sortie par usage documente, et c'est celle de la commande."""
    texte = _LISIBLE.read_text(encoding="utf-8")
    sous_commandes: set[str] = set()
    for bloc in _blocs(texte, "console"):
        commande, attendu = _commande(bloc)
        if commande[1:3] == ["-m", "pytest"]:
            continue
        assert commande[:2] == ["python", "scripts/rentals/calendar_sync.py"], commande
        assert cs.main(commande[2:]) == 0
        capture = capsys.readouterr()
        assert capture.err == ""
        assert capture.out.rstrip("\n").split("\n") == attendu, commande
        sous_commandes.add(commande[2])
    assert sous_commandes == {"audit", "plan"}


def test_le_bloc_python_du_readme_se_lance_depuis_la_racine(capsys) -> None:
    """Le bloc « Depuis Python » s'execute tel qu'ecrit, racine du depot a l'import."""
    texte = _LISIBLE.read_text(encoding="utf-8")
    (bloc,) = _blocs(texte, "python")
    racine = _CHEMIN.parents[2]
    dossier, chemin_import, modules = Path.cwd(), list(sys.path), set(sys.modules)
    sys.path.insert(0, str(racine))
    os.chdir(racine)
    try:
        exec(compile(bloc, str(_LISIBLE), "exec"), {"__name__": "exemple_du_readme"})  # noqa: S102
        capture = capsys.readouterr()
    finally:
        os.chdir(dossier)
        sys.path[:] = chemin_import
        for nom in [nom for nom in sys.modules if nom.startswith("scripts") and nom not in modules]:
            del sys.modules[nom]
    assert capture.err == ""
    assert [ligne.split(" ")[0] for ligne in capture.out.splitlines()] == [
        "DOUBLE_RESERVATION",
        "MARGE_INSUFFISANTE",
        "BLOCAGE_MANQUANT",
        "R-B1",
        "R-A1",
        "R-B2",
        "R-A2",
        "R-B3",
        "R-A3",
    ]
