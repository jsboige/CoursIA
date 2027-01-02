#!/usr/bin/env python3
"""Fusion d'agendas multi-plateformes pour le pipeline de locations (#20387).

Tâche 1 de la spécification v1 (commentaire du 02/12 sur #20387) : un véhicule
est listé sur deux plateformes ; une réservation arrivée sur l'une doit être
bloquée sur l'autre dans le délai le plus court possible.

Cette brique travaille sur des exports iCalendar (``.ics``) FICTIFS : aucun
compte réel, aucune donnée personnelle, aucun accès réseau. Elle ne livre pas
un démonstrateur à la recette -- cette livraison attend l'ACCEPT explicite du
maître d'ouvrage (gate 2 du body de l'issue).

Trois capacités :

* ``lire_ics`` -- lire un export : réservations et blocages d'un véhicule ;
* ``conflits``, ``plans_de_blocage`` -- fusionner deux agendas, détecter les
  doubles réservations, les marges de sécurité non respectées et les blocages
  manquants, et décider du statut du blocage d'une réservation entrante ;
* ``mesure_delais`` -- mesurer, cas par cas, le délai entre une réservation et
  son blocage sur l'autre plateforme.

Conventions d'un export (à confronter aux vrais formats quand les comptes
seront accessibles) :

* ``CATEGORIES`` vaut ``RESERVATION`` (ou est absent) pour une réservation,
  ``BLOCAGE`` pour un créneau bloqué pour une réservation de l'autre
  plateforme ;
* un blocage posé par l'assistant porte ``RELATED-TO:<uid de la réservation>`` ;
  un blocage sans ce lien a été posé hors de l'assistant ;
* la date d'enregistrement d'un événement est ``CREATED`` quand l'export le
  porte, sinon ``DTSTAMP`` : elle sert de date d'arrivée d'une réservation et de
  date de pose d'un blocage. ``DTSTAMP`` date la dernière révision dans le
  magasin de la plateforme : sans ``CREATED``, un événement révisé après coup
  voit sa date d'arrivée se décaler.

Le sous-ensemble du format est lu dans le texte de la norme iCalendar, RFC 5545
(B. Desruisseaux, éd., 2009) : pliage de lignes et échappements (3.1, 3.3.11),
formes d'un instant (3.3.5), durées (3.3.6), journées entières (3.6.1),
``CATEGORIES`` (3.8.1.2), ``STATUS`` (3.8.1.11), ``RELATED-TO`` (3.8.4.5),
``UID`` (3.8.4.7), ``CREATED`` et ``DTSTAMP`` (3.8.7.1, 3.8.7.2).

Non lus, et refusés plutôt qu'estimés : récurrences (``RRULE``, ``RDATE``,
``RECURRENCE-ID``), événement date-heure sans borne de fin, ``UID`` répété
dans un export. Les événements annulés (``STATUS:CANCELLED``) sont ignorés et
comptés.

Usage (sans ``--a`` / ``--b``, les deux exports fictifs de ``examples/`` sont lus) ::

    python scripts/rentals/calendar_sync.py audit [--a F] [--b F] [--marge MIN] [--json]
    python scripts/rentals/calendar_sync.py plan --sur P --debut ISO --fin ISO \
        [--sur P --debut ISO --fin ISO] [--a F] [--b F] [--marge MIN] [--json]
"""

from __future__ import annotations

import argparse
import json
import re
import statistics
import sys
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
from datetime import datetime, time, timedelta, timezone, tzinfo
from pathlib import Path
from zoneinfo import ZoneInfo, ZoneInfoNotFoundError

RESERVATION = "reservation"
BLOCAGE = "blocage"

# Natures d'un conflit entre les deux agendas.
DOUBLE_RESERVATION = "DOUBLE_RESERVATION"
MARGE_INSUFFISANTE = "MARGE_INSUFFISANTE"
BLOCAGE_MANQUANT = "BLOCAGE_MANQUANT"
BLOCAGE_PARTIEL = "BLOCAGE_PARTIEL"

# Statut du blocage d'une réservation entrante, du plus grave au plus calme.
ALERTE_DOUBLE_RESERVATION = "ALERTE_DOUBLE_RESERVATION"
ALERTE_MARGE = "ALERTE_MARGE"
DEJA_BLOQUE = "DEJA_BLOQUE"
A_PREPARER = "A_PREPARER"

# Natures du délai d'une réservation.
ASSISTANT = "ASSISTANT"
HORS_ASSISTANT = "HORS_ASSISTANT"
MANQUANT = "MANQUANT"
DOUBLE = DOUBLE_RESERVATION
INCERTAIN = "INCERTAIN"
INCOHERENT = "INCOHERENT"

MARGE_PAR_DEFAUT = timedelta(hours=1)
DOSSIER_EXEMPLES = Path(__file__).resolve().parent / "examples"

_RESORTS_LIGNE = re.compile(r"\r\n|\r|\n")
_RE_DATE = re.compile(r"\d{8}")
_RE_INSTANT = re.compile(r"(\d{8})T(\d{6})(Z)?")
_RE_DUREE = re.compile(
    r"(?:(?P<semaines>\d+)W)?(?:(?P<jours>\d+)D)?"
    r"(?:T(?:(?P<heures>\d+)H)?(?:(?P<minutes>\d+)M)?(?:(?P<secondes>\d+)S)?)?"
)
_UNIQUES = (
    "UID",
    "DTSTART",
    "DTEND",
    "DURATION",
    "DTSTAMP",
    "CREATED",
    "SUMMARY",
    "STATUS",
    "RELATED-TO",
)
_ECHAPPEMENTS = {"n": "\n", "N": "\n", ",": ",", ";": ";", "\\": "\\"}


class ErreurIcs(ValueError):
    """Export illisible ou hors du sous-ensemble compris."""


# --- modèles -----------------------------------------------------------------


@dataclass(frozen=True)
class Evenement:
    """Un créneau occupé de l'agenda d'un véhicule sur une plateforme.

    ``debut`` et ``fin`` sont des instants conscients de leur fuseau, en UTC ;
    l'intervalle est semi-ouvert ``[debut, fin[``.
    """

    uid: str
    plateforme: str
    debut: datetime
    fin: datetime
    nature: str = RESERVATION
    cree: datetime | None = None
    titre: str = ""
    lie_a: str | None = None

    def __post_init__(self) -> None:
        if not self.uid:
            raise ValueError("un événement porte un UID non vide")
        if not self.plateforme:
            raise ValueError("un événement porte un nom de plateforme non vide")
        for nom, valeur in (("debut", self.debut), ("fin", self.fin), ("cree", self.cree)):
            if valeur is not None and (valeur.tzinfo is None or valeur.utcoffset() is None):
                raise ValueError(f"{nom} doit être un instant conscient de son fuseau")
        if self.fin <= self.debut:
            raise ValueError("fin doit être postérieure à debut")
        if self.nature not in (RESERVATION, BLOCAGE):
            raise ValueError(f"nature inconnue : {self.nature!r}")


@dataclass(frozen=True)
class Export:
    """Contenu lu d'un export ``.ics`` d'une plateforme."""

    plateforme: str
    evenements: tuple[Evenement, ...]
    annules: int


@dataclass(frozen=True)
class Appariement:
    """Un blocage et la réservation de l'autre plateforme qu'il sert."""

    reservation: Evenement
    blocage: Evenement
    par_assistant: bool


@dataclass(frozen=True)
class Conflit:
    """Un écart entre les deux agendas.

    ``nature`` vaut ``DOUBLE_RESERVATION`` (deux réservations qui se
    chevauchent, une par plateforme), ``MARGE_INSUFFISANTE`` (deux réservations
    plus proches que la marge), ``BLOCAGE_MANQUANT`` (une réservation sans
    blocage sur l'autre plateforme) ou ``BLOCAGE_PARTIEL`` (un blocage lié qui
    ne couvre pas toute la réservation).
    """

    nature: str
    reservations: tuple[Evenement, ...]


@dataclass(frozen=True)
class PlanBlocage:
    """Décision préparée pour une réservation entrante.

    ``statut`` vaut ``ALERTE_DOUBLE_RESERVATION``, ``ALERTE_MARGE``,
    ``DEJA_BLOQUE`` ou ``A_PREPARER`` ; ``causes`` nomme les événements qui
    motivent une alerte ou le blocage déjà présent.
    """

    reservation: Evenement
    fenetre: tuple[datetime, datetime]
    statut: str
    causes: tuple[Evenement, ...]


@dataclass(frozen=True)
class Delai:
    """Délai entre l'arrivée d'une réservation et son blocage ailleurs.

    ``nature`` vaut ``ASSISTANT`` (blocage lié à la réservation),
    ``HORS_ASSISTANT`` (blocage sans lien), ``MANQUANT`` (aucun blocage),
    ``DOUBLE_RESERVATION`` (aucun blocage, la réservation chevauche une
    réservation de l'autre plateforme), ``INCERTAIN`` (date d'enregistrement
    manquante) ou ``INCOHERENT`` (blocage enregistré avant la réservation, ou
    réservation révisée après la pose quand l'export ne porte que ``DTSTAMP`` :
    les deux cas ne se distinguent pas).
    ``delai`` vaut ``None`` hors des deux premières natures.
    """

    reservation: str
    plateforme: str
    nature: str
    delai: timedelta | None


@dataclass(frozen=True)
class MesureDelais:
    """Les délais de toutes les réservations, chacune à sa ligne."""

    par_reservation: tuple[Delai, ...]

    def compter(self, nature: str) -> int:
        return sum(1 for delai in self.par_reservation if delai.nature == nature)

    def delais_mesures(self, nature: str | None = None) -> list[timedelta]:
        return [
            delai.delai
            for delai in self.par_reservation
            if delai.delai is not None and (nature is None or delai.nature == nature)
        ]


def _secondes(valeur: timedelta | float) -> int | float:
    brut = valeur.total_seconds() if isinstance(valeur, timedelta) else valeur
    return int(brut) if brut == int(brut) else brut


def resume_delais(mesure: MesureDelais) -> dict[str, int | float | None]:
    """Compteurs et extrêmes de la table des délais (secondes)."""
    tous = mesure.delais_mesures()
    assistant = mesure.delais_mesures(ASSISTANT)
    hors = mesure.delais_mesures(HORS_ASSISTANT)
    return {
        "nb_reservations": len(mesure.par_reservation),
        "nb_assistant": mesure.compter(ASSISTANT),
        "nb_hors_assistant": mesure.compter(HORS_ASSISTANT),
        "nb_manquants": mesure.compter(MANQUANT),
        "nb_doubles": mesure.compter(DOUBLE),
        "nb_incertains": mesure.compter(INCERTAIN),
        "nb_incoherents": mesure.compter(INCOHERENT),
        "max_assistant_s": _secondes(max(assistant)) if assistant else None,
        "max_hors_assistant_s": _secondes(max(hors)) if hors else None,
        "max_tous_s": _secondes(max(tous)) if tous else None,
        "mediane_tous_s": _secondes(statistics.median(d.total_seconds() for d in tous)) if tous else None,
    }


# --- lecture d'un export -----------------------------------------------------


def lire_ics(
    texte: str,
    plateforme: str,
    *,
    fuseau: str | None = None,
    resolveur: Callable[[str], tzinfo] = ZoneInfo,
) -> Export:
    """Lit un export ``.ics`` ; ``fuseau`` décode les heures sans fuseau.

    ``resolveur`` traduit un nom de fuseau (``TZID``) en objet ``tzinfo`` ; le
    résolveur par défaut est la base IANA. Une heure flottante (sans ``Z`` ni
    ``TZID``) est lue dans ``fuseau`` ; sans ``fuseau``, elle est refusée.
    """
    if not plateforme:
        raise ValueError("le nom de la plateforme ne doit pas être vide")
    fuseau_defaut = _fuseau_nomme(fuseau, resolveur) if fuseau is not None else None
    evenements: list[Evenement] = []
    proprietes: list[tuple[str, dict[str, list[str]], str]] | None = None
    profondeur = 0
    annules = 0
    for numero, ligne in enumerate(_deploier(texte), 1):
        contenu = ligne.strip()
        if not contenu:
            continue
        if contenu[:6].upper() == "BEGIN:":
            if contenu[6:].strip().upper() == "VEVENT":
                if proprietes is not None:
                    raise ErreurIcs(f"ligne {numero} : VEVENT imbriqué dans un VEVENT")
                proprietes = []
                profondeur = 1
            elif proprietes is not None:
                profondeur += 1
            continue
        if contenu[:4].upper() == "END:":
            if contenu[4:].strip().upper() == "VEVENT":
                if proprietes is None:
                    raise ErreurIcs(f"ligne {numero} : END:VEVENT sans BEGIN:VEVENT")
                if profondeur != 1:
                    raise ErreurIcs(f"ligne {numero} : composant imbriqué non fermé")
                evenement = _evenement(proprietes, plateforme, fuseau_defaut, resolveur, numero)
                if evenement is None:
                    annules += 1
                else:
                    evenements.append(evenement)
                proprietes = None
            elif proprietes is not None:
                profondeur -= 1
            continue
        if proprietes is None or profondeur != 1:
            continue
        propriete = _propriete(ligne)
        if propriete is None:
            raise ErreurIcs(f"ligne {numero} : ligne de propriété sans séparateur ':'")
        proprietes.append(propriete)
    if proprietes is not None:
        raise ErreurIcs("VEVENT non fermé en fin d'export")
    vus: set[str] = set()
    for evenement in evenements:
        if evenement.uid in vus:
            raise ErreurIcs(f"UID répété dans l'export : {evenement.uid!r}")
        vus.add(evenement.uid)
    return Export(plateforme=plateforme, evenements=tuple(evenements), annules=annules)


def lire_fichier_ics(
    chemin: str | Path,
    plateforme: str,
    *,
    fuseau: str | None = None,
    resolveur: Callable[[str], tzinfo] = ZoneInfo,
) -> Export:
    """Lit un export depuis un fichier (UTF-8, marque d'octet tolérée)."""
    try:
        texte = Path(chemin).read_text(encoding="utf-8-sig")
    except OSError as exc:
        raise ErreurIcs(f"{chemin} : {exc.strerror or exc}") from exc
    return lire_ics(texte, plateforme, fuseau=fuseau, resolveur=resolveur)


def _deploier(texte: str) -> list[str]:
    """Découpe en lignes et replie les continuations (RFC 5545, section 3.1)."""
    lignes: list[str] = []
    for ligne in _RESORTS_LIGNE.split(texte.lstrip("\ufeff")):
        if ligne[:1] in (" ", "\t") and lignes:
            lignes[-1] += ligne[1:]
        else:
            lignes.append(ligne)
    return lignes


def _couper(texte: str, separateur: str) -> list[str]:
    morceaux: list[str] = []
    guillemets = False
    debut = 0
    for position, car in enumerate(texte):
        if car == '"':
            guillemets = not guillemets
        elif car == separateur and not guillemets:
            morceaux.append(texte[debut:position])
            debut = position + 1
    morceaux.append(texte[debut:])
    return morceaux


def _propriete(ligne: str) -> tuple[str, dict[str, list[str]], str] | None:
    guillemets = False
    separation = -1
    for position, car in enumerate(ligne):
        if car == '"':
            guillemets = not guillemets
        elif car == ":" and not guillemets:
            separation = position
            break
    if separation < 0:
        return None
    tete, valeur = ligne[:separation], ligne[separation + 1 :]
    morceaux = _couper(tete, ";")
    parametres: dict[str, list[str]] = {}
    for morceau in morceaux[1:]:
        cle, egale, valeurs = morceau.partition("=")
        if not egale:
            raise ErreurIcs(f"paramètre sans valeur : {morceau.strip()!r}")
        parametres[cle.strip().upper()] = [v.strip().strip('"') for v in _couper(valeurs, ",")]
    return morceaux[0].strip().upper(), parametres, valeur


def _texte(valeur: str) -> str:
    sortie: list[str] = []
    position = 0
    while position < len(valeur):
        car = valeur[position]
        if car == "\\" and position + 1 < len(valeur):
            sortie.append(_ECHAPPEMENTS.get(valeur[position + 1], valeur[position + 1]))
            position += 2
        else:
            sortie.append(car)
            position += 1
    return "".join(sortie)


def _fuseau_nomme(nom: str, resolveur: Callable[[str], tzinfo]) -> tzinfo:
    try:
        return resolveur(nom)
    except ZoneInfoNotFoundError as exc:
        raise ErreurIcs(f"fuseau inconnu : {nom!r}") from exc


def _en_utc(brut: datetime, fuseau: tzinfo | None, origine: str, cas: str) -> datetime:
    if fuseau is None:
        raise ErreurIcs(f"{origine} : {cas} alors qu'aucun fuseau par défaut n'est donné")
    return brut.replace(tzinfo=fuseau).astimezone(timezone.utc)


def _instant(
    valeur: str,
    parametres: dict[str, list[str]],
    fuseau: tzinfo | None,
    resolveur: Callable[[str], tzinfo],
    origine: str,
) -> datetime:
    valeur = valeur.strip()
    types = [valeur_type.upper() for valeur_type in parametres.get("VALUE", ())]
    if "PERIOD" in types:
        raise ErreurIcs(f"{origine} : type PERIOD non lu")
    if "DATE" in types:
        if not _RE_DATE.fullmatch(valeur):
            raise ErreurIcs(f"{origine} : date attendue au format AAAAMMJJ, lu {valeur!r}")
        jour = datetime.strptime(valeur, "%Y%m%d").date()
        return _en_utc(datetime.combine(jour, time.min), fuseau, origine, "date de journée entière sans fuseau")
    trouve = _RE_INSTANT.fullmatch(valeur)
    if trouve is None:
        raise ErreurIcs(f"{origine} : instant attendu au format AAAAMMJJTHHMMSS, suivi ou non de Z, lu {valeur!r}")
    brut = datetime.strptime(trouve.group(1) + trouve.group(2), "%Y%m%d%H%M%S")
    if trouve.group(3):
        return brut.replace(tzinfo=timezone.utc)
    if "TZID" in parametres:
        nomme = _fuseau_nomme(parametres["TZID"][0], resolveur)
        return brut.replace(tzinfo=nomme).astimezone(timezone.utc)
    return _en_utc(brut, fuseau, origine, "heure flottante")


def _duree(valeur: str, origine: str) -> timedelta:
    texte = valeur.strip()
    negatif = texte[:1] == "-"
    if texte[:1] in ("+", "-"):
        texte = texte[1:]
    trouve = _RE_DUREE.fullmatch(texte[1:]) if texte[:1] == "P" else None
    if trouve is None or texte[1:] in ("", "T"):
        raise ErreurIcs(f"{origine} : durée attendue au format ISO 8601 (P1DT2H30M), lu {valeur!r}")
    parties = {cle: int(nb) for cle, nb in trouve.groupdict().items() if nb}
    duree = timedelta(
        weeks=parties.get("semaines", 0),
        days=parties.get("jours", 0),
        hours=parties.get("heures", 0),
        minutes=parties.get("minutes", 0),
        seconds=parties.get("secondes", 0),
    )
    if not duree:
        raise ErreurIcs(f"{origine} : durée nulle, lu {valeur!r}")
    return -duree if negatif else duree


def _est_journee_entiere(parametres: dict[str, list[str]]) -> bool:
    return "DATE" in [valeur.upper() for valeur in parametres.get("VALUE", ())]


def _evenement(
    proprietes: Sequence[tuple[str, dict[str, list[str]], str]],
    plateforme: str,
    fuseau: tzinfo | None,
    resolveur: Callable[[str], tzinfo],
    numero: int,
) -> Evenement | None:
    origine = f"événement fermé ligne {numero}"
    champs: dict[str, list[tuple[dict[str, list[str]], str]]] = {}
    for nom, parametres, valeur in proprietes:
        champs.setdefault(nom, []).append((parametres, valeur))
    refuses = [nom for nom in ("RRULE", "RDATE", "RECURRENCE-ID") if nom in champs]
    if refuses:
        raise ErreurIcs(
            f"{origine} : récurrence non lue ({', '.join(refuses)}) ; "
            "exporter chaque réservation comme un événement unique"
        )
    repetes = [nom for nom in _UNIQUES if len(champs.get(nom, ())) > 1]
    if repetes:
        raise ErreurIcs(f"{origine} : propriété répétée ({', '.join(repetes)})")
    if any(valeur.strip().upper() == "CANCELLED" for _, valeur in champs.get("STATUS", ())):
        return None
    for obligatoire in ("UID", "DTSTART"):
        if obligatoire not in champs:
            raise ErreurIcs(f"{origine} : propriété {obligatoire} absente")
    uid = _texte(champs["UID"][0][1]).strip()
    if not uid:
        raise ErreurIcs(f"{origine} : UID vide")
    parametres_debut, valeur_debut = champs["DTSTART"][0]
    debut = _instant(valeur_debut, parametres_debut, fuseau, resolveur, f"{origine} DTSTART")
    if "DTEND" in champs:
        parametres_fin, valeur_fin = champs["DTEND"][0]
        fin = _instant(valeur_fin, parametres_fin, fuseau, resolveur, f"{origine} DTEND")
    elif "DURATION" in champs:
        fin = debut + _duree(champs["DURATION"][0][1], f"{origine} DURATION")
    elif _est_journee_entiere(parametres_debut):
        fin = debut + timedelta(days=1)
    else:
        raise ErreurIcs(f"{origine} : ni DTEND ni DURATION ; un événement sans borne de fin ne se mesure pas")
    if fin <= debut:
        raise ErreurIcs(f"{origine} : fin antérieure ou égale au début ({debut.isoformat()} -> {fin.isoformat()})")
    categories = [
        _texte(categorie.strip()).upper()
        for _, valeur in champs.get("CATEGORIES", ())
        for categorie in _couper(valeur, ",")
    ]
    nature = BLOCAGE if "BLOCAGE" in categories else RESERVATION
    cree = None
    # CREATED date la création ; DTSTAMP, la dernière révision. La première
    # fait une date d'arrivée plus fidèle dès que l'export la porte.
    for nom_date in ("CREATED", "DTSTAMP"):
        if nom_date in champs:
            parametres_cree, valeur_cree = champs[nom_date][0]
            cree = _instant(valeur_cree, parametres_cree, fuseau, resolveur, f"{origine} {nom_date}")
            break
    titre =_texte(champs["SUMMARY"][0][1]) if "SUMMARY" in champs else ""
    lie = _texte(champs["RELATED-TO"][0][1]).strip() if "RELATED-TO" in champs else ""
    return Evenement(uid, plateforme, debut, fin, nature, cree, titre, lie or None)


# --- fusion, conflits, décisions ---------------------------------------------


def fusionner(*groupes: Iterable[Evenement]) -> list[Evenement]:
    """Calendrier consolidé : tous les événements, triés par début puis fin."""
    return sorted(
        (evenement for groupe in groupes for evenement in groupe),
        key=lambda evenement: (evenement.debut, evenement.fin, evenement.plateforme, evenement.uid),
    )


def chevauchent(a: Evenement, b: Evenement) -> bool:
    """Vrai si les deux créneaux ont un instant commun."""
    return a.debut < b.fin and b.debut < a.fin


def couvre(blocage: Evenement, reservation: Evenement) -> bool:
    """Vrai si le blocage contient tout le créneau de la réservation."""
    return blocage.debut <= reservation.debut and reservation.fin <= blocage.fin


def _controle_marge(marge: timedelta) -> None:
    if marge < timedelta(0):
        raise ValueError("la marge de sécurité ne peut pas être négative")


def apparier(evenements: Iterable[Evenement]) -> dict[Evenement, Appariement]:
    """Associe à chaque réservation son blocage sur l'autre plateforme.

    Un blocage porté par ``RELATED-TO`` l'emporte. Un blocage sans lien
    exploitable n'est associé que s'il contient exactement une réservation non
    déjà associée de l'autre plateforme -- sinon on ne devine pas.
    """
    tous = list(evenements)
    reservations = [evenement for evenement in tous if evenement.nature == RESERVATION]
    apparies: dict[Evenement, Appariement] = {}
    sans_lien: list[Evenement] = []
    for blocage in (evenement for evenement in tous if evenement.nature == BLOCAGE):
        liees = [
            reservation
            for reservation in reservations
            if blocage.lie_a is not None
            and reservation.uid == blocage.lie_a
            and reservation.plateforme != blocage.plateforme
        ]
        if len(liees) == 1:
            if liees[0] not in apparies:
                apparies[liees[0]] = Appariement(liees[0], blocage, True)
        else:
            sans_lien.append(blocage)
    for blocage in sans_lien:
        candidats = [
            reservation
            for reservation in reservations
            if reservation.plateforme != blocage.plateforme
            and reservation not in apparies
            and couvre(blocage, reservation)
        ]
        if len(candidats) == 1:
            apparies[candidats[0]] = Appariement(candidats[0], blocage, False)
    return apparies


def _doubles(reservations: Sequence[Evenement]) -> list[tuple[Evenement, Evenement]]:
    paires: list[tuple[Evenement, Evenement]] = []
    for position, a in enumerate(reservations):
        for b in reservations[position + 1 :]:
            if a.plateforme != b.plateforme and chevauchent(a, b):
                paires.append((a, b))
    return paires


def conflits(evenements: Iterable[Evenement], marge: timedelta = MARGE_PAR_DEFAUT) -> list[Conflit]:
    """Écarts entre les deux agendas, pour une marge de sécurité donnée.

    Une réservation déjà en double réservation n'est pas comptée une seconde
    fois comme blocage manquant.
    """
    _controle_marge(marge)
    tous = list(evenements)
    reservations = [evenement for evenement in fusionner(tous) if evenement.nature == RESERVATION]
    sorties: list[Conflit] = []
    for position, a in enumerate(reservations):
        for b in reservations[position + 1 :]:
            if a.plateforme == b.plateforme:
                continue
            if chevauchent(a, b):
                sorties.append(Conflit(DOUBLE_RESERVATION, (a, b)))
            elif b.debut - a.fin < marge:
                sorties.append(Conflit(MARGE_INSUFFISANTE, (a, b)))
    en_double = {evenement for paire in _doubles(reservations) for evenement in paire}
    apparies = apparier(tous)
    for reservation in reservations:
        appariement = apparies.get(reservation)
        if appariement is None:
            if reservation not in en_double:
                sorties.append(Conflit(BLOCAGE_MANQUANT, (reservation,)))
        elif not couvre(appariement.blocage, reservation):
            sorties.append(Conflit(BLOCAGE_PARTIEL, (reservation, appariement.blocage)))
    return sorties


def plans_de_blocage(
    evenements: Iterable[Evenement],
    entrantes: Sequence[Evenement],
    marge: timedelta = MARGE_PAR_DEFAUT,
) -> list[PlanBlocage]:
    """Statut du blocage de chaque réservation entrante sur l'autre plateforme.

    Deux réservations entrantes qui se chevauchent sont toutes deux en alerte :
    l'assistant ne choisit pas. Une alerte ne prépare rien ; l'humain décide.
    """
    _controle_marge(marge)
    connus = list(evenements)
    for entrante in entrantes:
        if entrante.nature != RESERVATION:
            raise ValueError(f"{entrante.uid} : une entrante est une réservation, pas un {entrante.nature}")
    reservations = [evenement for evenement in connus if evenement.nature == RESERVATION] + list(entrantes)
    blocages = [evenement for evenement in connus if evenement.nature == BLOCAGE]
    plans: list[PlanBlocage] = []
    for entrante in entrantes:
        fenetre = (entrante.debut - marge, entrante.fin + marge)
        autres = [evenement for evenement in reservations if evenement.plateforme != entrante.plateforme]
        doubles = tuple(evenement for evenement in autres if chevauchent(entrante, evenement))
        if doubles:
            plans.append(PlanBlocage(entrante, fenetre, ALERTE_DOUBLE_RESERVATION, doubles))
            continue
        marges = tuple(evenement for evenement in autres if evenement.debut < fenetre[1] and fenetre[0] < evenement.fin)
        if marges:
            plans.append(PlanBlocage(entrante, fenetre, ALERTE_MARGE, marges))
            continue
        deja = tuple(
            blocage
            for blocage in blocages
            if blocage.plateforme != entrante.plateforme and blocage.debut <= fenetre[0] and fenetre[1] <= blocage.fin
        )
        plans.append(PlanBlocage(entrante, fenetre, DEJA_BLOQUE if deja else A_PREPARER, deja))
    return plans


def mesure_delais(evenements: Iterable[Evenement]) -> MesureDelais:
    """Délai d'enregistrement entre chaque réservation et son blocage ailleurs."""
    tous = list(evenements)
    reservations = [evenement for evenement in fusionner(tous) if evenement.nature == RESERVATION]
    apparies = apparier(tous)
    en_double = {evenement for paire in _doubles(reservations) for evenement in paire}
    delais: list[Delai] = []
    for reservation in reservations:
        appariement = apparies.get(reservation)
        nature, ecart = MANQUANT, None
        if appariement is None:
            nature = DOUBLE if reservation in en_double else MANQUANT
        elif appariement.reservation.cree is None or appariement.blocage.cree is None:
            nature = INCERTAIN
        elif appariement.blocage.cree < appariement.reservation.cree:
            nature = INCOHERENT
        else:
            nature = ASSISTANT if appariement.par_assistant else HORS_ASSISTANT
            ecart = appariement.blocage.cree - appariement.reservation.cree
        delais.append(Delai(reservation.uid, reservation.plateforme, nature, ecart))
    return MesureDelais(tuple(delais))


# --- rendu -------------------------------------------------------------------


def formater_duree(duree: timedelta) -> str:
    """Durée lisible : ``40 s``, ``1 min 30 s``, ``1 h``, ``3 h 12 min``, ``1 j 2 h``."""
    secondes = int(duree.total_seconds())
    if secondes < 0:
        return "-" + formater_duree(-duree)
    minutes, secondes = divmod(secondes, 60)
    heures, minutes = divmod(minutes, 60)
    jours, heures = divmod(heures, 24)
    morceaux: list[str] = []
    if jours:
        morceaux.append(f"{jours} j")
    if heures or jours:
        morceaux.append(f"{heures} h")
    if minutes:
        morceaux.append(f"{minutes} min")
    if secondes:
        morceaux.append(f"{secondes} s")
    return " ".join(morceaux) or "0 s"


def formater_instant(instant: datetime) -> str:
    """Instant en UTC : ``2027-03-12 18:00Z``."""
    return instant.astimezone(timezone.utc).strftime("%Y-%m-%d %H:%MZ")


def _creneau(evenement: Evenement) -> str:
    return f"{formater_instant(evenement.debut)} -> {formater_instant(evenement.fin)}"


def _evenement_json(evenement: Evenement) -> dict[str, str]:
    return {
        "uid": evenement.uid,
        "plateforme": evenement.plateforme,
        "debut": evenement.debut.isoformat(),
        "fin": evenement.fin.isoformat(),
    }


def rapport(
    evenements: Iterable[Evenement],
    marge: timedelta = MARGE_PAR_DEFAUT,
    exports: Sequence[Export] = (),
) -> dict[str, object]:
    """Rapport machine d'un audit : sources, calendrier consolidé, conflits, délais."""
    _controle_marge(marge)
    tous = list(evenements)
    mesure = mesure_delais(tous)
    return {
        "run": f"run-{datetime.now(timezone.utc):%Y%m%dT%H%MZ}",
        "marge_min": int(marge.total_seconds() // 60),
        "sources": [
            {
                "plateforme": export.plateforme,
                "reservations": sum(1 for evenement in export.evenements if evenement.nature == RESERVATION),
                "blocages": sum(1 for evenement in export.evenements if evenement.nature == BLOCAGE),
                "annules": export.annules,
            }
            for export in exports
        ],
        "calendrier": [
            {**_evenement_json(evenement), "nature": evenement.nature} for evenement in fusionner(tous)
        ],
        "conflits": [
            {"nature": conflit.nature, "reservations": [evenement.uid for evenement in conflit.reservations]}
            for conflit in conflits(tous, marge)
        ],
        "delais": {
            "par_reservation": [
                {
                    "uid": delai.reservation,
                    "plateforme": delai.plateforme,
                    "nature": delai.nature,
                    "secondes": _secondes(delai.delai) if delai.delai is not None else None,
                }
                for delai in mesure.par_reservation
            ],
            **resume_delais(mesure),
        },
    }


def _texte_max(secondes: int | float | None) -> str:
    return "aucune mesure" if secondes is None else formater_duree(timedelta(seconds=secondes))


def texte_audit(
    evenements: Iterable[Evenement],
    marge: timedelta = MARGE_PAR_DEFAUT,
    exports: Sequence[Export] = (),
) -> str:
    """Rapport lisible d'un audit (ASCII, affichable sur toute console)."""
    tous = list(evenements)
    lignes = [f"Audit de deux exports -- marge {int(marge.total_seconds() // 60)} min", ""]
    for export in exports:
        reservations = sum(1 for evenement in export.evenements if evenement.nature == RESERVATION)
        blocages = sum(1 for evenement in export.evenements if evenement.nature == BLOCAGE)
        lignes.append(
            f"{export.plateforme} : {reservations} reservation(s), {blocages} blocage(s), {export.annules} annule(s)"
        )
    lignes += ["", "Calendrier consolide"]
    lignes += [
        f"  {_creneau(evenement)}  {evenement.nature:<12} {evenement.plateforme:<14} {evenement.uid}"
        for evenement in fusionner(tous)
    ]
    lignes += ["", "Conflits"]
    for conflit in conflits(tous, marge):
        if conflit.nature == MARGE_INSUFFISANTE:
            a, b = conflit.reservations
            lignes.append(
                f"  {conflit.nature:<20} {a.uid} ({a.plateforme}) / {b.uid} ({b.plateforme}) : "
                f"ecart {formater_duree(b.debut - a.fin)}, marge {formater_duree(marge)}"
            )
        elif conflit.nature == DOUBLE_RESERVATION:
            a, b = conflit.reservations
            lignes.append(f"  {conflit.nature:<20} {a.uid} ({a.plateforme}) x {b.uid} ({b.plateforme})")
        elif conflit.nature == BLOCAGE_PARTIEL:
            a, b = conflit.reservations
            lignes.append(f"  {conflit.nature:<20} {a.uid} ({a.plateforme}) / {b.uid} ({b.plateforme}) : blocage incomplet")
        else:
            (seule,) = conflit.reservations
            lignes.append(f"  {conflit.nature:<20} {seule.uid} ({seule.plateforme})")
    lignes += ["", "Delais arrivee -> blocage sur l'autre plateforme"]
    mesure = mesure_delais(tous)
    for delai in mesure.par_reservation:
        valeur = formater_duree(delai.delai) if delai.delai is not None else "-"
        lignes.append(f"  {delai.reservation:<10} {delai.plateforme:<14} {delai.nature:<18} {valeur}")
    resume = resume_delais(mesure)
    lignes += [
        "",
        "Resume : "
        f"{resume['nb_assistant']} par l'assistant (max {_texte_max(resume['max_assistant_s'])}) ; "
        f"{resume['nb_hors_assistant']} hors assistant (max {_texte_max(resume['max_hors_assistant_s'])}) ; "
        f"{resume['nb_manquants']} sans blocage ; "
        f"{resume['nb_doubles']} en double reservation ; "
        f"{resume['nb_incertains']} incertain(s) ; "
        f"{resume['nb_incoherents']} incoherent(s)",
        f"         maximum tous blocages {_texte_max(resume['max_tous_s'])} ; "
        f"mediane {_texte_max(resume['mediane_tous_s'])}",
    ]
    return "\n".join(lignes)


def _plan_json(plan: PlanBlocage) -> dict[str, object]:
    return {
        **_evenement_json(plan.reservation),
        "fenetre": {"debut": plan.fenetre[0].isoformat(), "fin": plan.fenetre[1].isoformat()},
        "statut": plan.statut,
        "causes": [_evenement_json(evenement) for evenement in plan.causes],
    }


def _texte_plans(plans: Sequence[PlanBlocage], marge: timedelta) -> str:
    lignes: list[str] = []
    for plan in plans:
        if lignes:
            lignes.append("")
        reservation = plan.reservation
        lignes.append(f"Reservation {reservation.uid} sur {reservation.plateforme} : {_creneau(reservation)}")
        lignes.append(
            f"  fenetre de blocage sur l'autre plateforme : "
            f"{formater_instant(plan.fenetre[0])} -> {formater_instant(plan.fenetre[1])} "
            f"(marge {int(marge.total_seconds() // 60)} min)"
        )
        lignes.append(f"  statut : {plan.statut}")
        for cause in plan.causes:
            lignes.append(f"  cause : {cause.uid} ({cause.plateforme}, {cause.nature}) {_creneau(cause)}")
    return "\n".join(lignes)


# --- ligne de commande -------------------------------------------------------


def _instant_iso(texte: str, origine: str) -> datetime:
    """Lit un instant ISO 8601 conscient de son fuseau (``Z`` ou décalage)."""
    valeur = texte.strip()
    if valeur[-1:] in ("Z", "z"):
        valeur = valeur[:-1] + "+00:00"
    try:
        instant = datetime.fromisoformat(valeur)
    except ValueError as exc:
        raise ValueError(f"{origine} {texte!r} : instant ISO 8601 attendu, par exemple 2027-03-25T10:00Z") from exc
    if instant.tzinfo is None or instant.utcoffset() is None:
        raise ValueError(f"{origine} {texte!r} : preciser le fuseau (suffixe Z ou +01:00)")
    return instant.astimezone(timezone.utc)


def _analyseur() -> argparse.ArgumentParser:
    analyseur = argparse.ArgumentParser(
        prog="calendar_sync.py",
        description=(
            "Fusion de deux exports iCalendar fictifs : calendrier consolide, conflits, "
            "statut du blocage d'une reservation entrante, delais mesures (tache 1 de #20387)."
        ),
    )
    commandes = analyseur.add_subparsers(dest="commande", required=True)
    audit = commandes.add_parser("audit", help="lire deux exports et mesurer les conflits et les delais")
    plan = commandes.add_parser("plan", help="statut du blocage a poser pour une reservation entrante")
    for sous in (audit, plan):
        sous.add_argument(
            "--a",
            type=Path,
            default=DOSSIER_EXEMPLES / "plateforme-a.ics",
            help="export .ics de la premiere plateforme (defaut : exemple fictif)",
        )
        sous.add_argument(
            "--b",
            type=Path,
            default=DOSSIER_EXEMPLES / "plateforme-b.ics",
            help="export .ics de la seconde plateforme (defaut : exemple fictif)",
        )
        sous.add_argument("--plateforme-a", default="plateforme-a", help="nom de la premiere plateforme")
        sous.add_argument("--plateforme-b", default="plateforme-b", help="nom de la seconde plateforme")
        sous.add_argument(
            "--marge",
            type=int,
            default=60,
            help="marge de securite entre deux reservations, en minutes (defaut : 60)",
        )
        sous.add_argument("--json", action="store_true", help="rapport machine (JSON) au lieu du texte")
    plan.add_argument(
        "--sur",
        action="append",
        required=True,
        metavar="PLATEFORME",
        help="plateforme de la reservation entrante (repetable)",
    )
    plan.add_argument(
        "--debut",
        action="append",
        required=True,
        metavar="ISO",
        help="debut de la reservation entrante, ISO 8601 avec fuseau (repetable)",
    )
    plan.add_argument(
        "--fin",
        action="append",
        required=True,
        metavar="ISO",
        help="fin de la reservation entrante, ISO 8601 avec fuseau (repetable)",
    )
    return analyseur


def _lire_exports(args: argparse.Namespace) -> tuple[list[Evenement], list[Export]]:
    if args.plateforme_a == args.plateforme_b:
        raise ValueError("les deux plateformes doivent porter des noms differents")
    exports = [
        lire_fichier_ics(args.a, args.plateforme_a),
        lire_fichier_ics(args.b, args.plateforme_b),
    ]
    return fusionner(*(export.evenements for export in exports)), exports


def _audit(args: argparse.Namespace) -> int:
    evenements, exports = _lire_exports(args)
    marge = timedelta(minutes=args.marge)
    if args.json:
        print(json.dumps(rapport(evenements, marge, exports), ensure_ascii=True, indent=2, sort_keys=True))
    else:
        print(texte_audit(evenements, marge, exports))
    return 0


def _plan(args: argparse.Namespace) -> int:
    if not len(args.sur) == len(args.debut) == len(args.fin):
        raise ValueError("--sur, --debut et --fin doivent apparaitre le meme nombre de fois")
    evenements, _ = _lire_exports(args)
    entrantes = [
        Evenement(f"ENTRANTE-{position}", sur, _instant_iso(debut, "--debut"), _instant_iso(fin, "--fin"))
        for position, (sur, debut, fin) in enumerate(zip(args.sur, args.debut, args.fin), 1)
    ]
    marge = timedelta(minutes=args.marge)
    plans = plans_de_blocage(evenements, entrantes, marge)
    if args.json:
        print(json.dumps([_plan_json(plan) for plan in plans], ensure_ascii=True, indent=2, sort_keys=True))
    else:
        print(_texte_plans(plans, marge))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    """Point d'entrée : ``audit`` ou ``plan`` ; 0 si le rapport est écrit, 1 sur entrée illisible."""
    args = _analyseur().parse_args(argv)
    reconfigurer = getattr(sys.stdout, "reconfigure", None)
    if reconfigurer is not None:
        reconfigurer(errors="replace")
    try:
        if args.commande == "audit":
            return _audit(args)
        return _plan(args)
    except (ErreurIcs, ValueError, OSError) as exc:
        print(f"erreur : {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
