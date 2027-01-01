# Locations multi-plateformes — fusion d'agendas

Tâche 1 (« agendas ») de la spécification du pipeline de locations
[#20387](https://github.com/jsboige/CoursIA/issues/20387) : un véhicule est listé sur
deux plateformes ; une réservation arrivée sur l'une doit être bloquée sur l'autre
dans le délai le plus court possible.

> **Statut.** Brique logicielle sur des exports iCalendar **fictifs**. Ce n'est pas un
> démonstrateur livré à la recette : cette livraison attend l'ACCEPT explicite du
> maître d'ouvrage (gate 2 de l'issue). Aucun compte réel, aucune donnée personnelle,
> aucun accès réseau, aucune photo.

## Ce que fait la brique

Le module [`calendar_sync.py`](calendar_sync.py) ne dépend que de la bibliothèque
standard de Python (3.10 ou plus récente).

| Fonction | Ce qu'elle rend |
| --- | --- |
| `lire_ics(texte, plateforme)` | les réservations et les blocages d'un export `.ics` |
| `fusionner(a, b)` | le calendrier consolidé, trié par début |
| `conflits(evenements, marge)` | les écarts entre les deux agendas |
| `plans_de_blocage(evenements, entrantes, marge)` | le statut du blocage à poser pour chaque réservation entrante |
| `mesure_delais(evenements)` | le délai arrivée -> blocage, réservation par réservation |

### Conventions lues dans un export

Ces conventions sont à confronter aux vrais formats quand les comptes seront
accessibles.

- `CATEGORIES` vaut `RESERVATION` (ou est absent) pour une réservation, `BLOCAGE` pour
  un créneau bloqué pour une réservation de l'autre plateforme.
- Un blocage posé par l'assistant porte `RELATED-TO:<uid de la réservation>`. Un blocage
  sans lien exploitable a été posé hors de l'assistant ; il est rattaché à une réservation
  seulement s'il en contient exactement une, sinon on ne devine pas.
- La date d'enregistrement d'un événement est `CREATED` quand l'export le porte, sinon
  `DTSTAMP`. Elle sert de date d'arrivée d'une réservation et de date de pose d'un
  blocage. `DTSTAMP` date la dernière révision dans le magasin de la plateforme : sans
  `CREATED`, un événement révisé après coup voit sa date d'arrivée se décaler.
- Les événements annulés (`STATUS:CANCELLED`) sont ignorés et comptés.

Sont refusés plutôt qu'estimés : les récurrences (`RRULE`, `RDATE`, `RECURRENCE-ID`), un
événement daté à l'heure sans borne de fin, un `UID` répété dans un export, un fuseau
inconnu, une heure sans fuseau quand aucun fuseau par défaut n'est donné.

### Conflits

| Nature | Sens |
| --- | --- |
| `DOUBLE_RESERVATION` | deux réservations qui se chevauchent, une par plateforme |
| `MARGE_INSUFFISANTE` | deux réservations plus proches que la marge de sécurité |
| `BLOCAGE_MANQUANT` | une réservation sans blocage sur l'autre plateforme |
| `BLOCAGE_PARTIEL` | un blocage lié qui ne couvre pas toute la réservation |

Une réservation déjà en double réservation n'est pas comptée une seconde fois comme
blocage manquant. Deux réservations d'une même plateforme ne forment jamais un conflit :
ce n'est pas à l'assistant de trancher entre elles.

### Statut du blocage d'une réservation entrante

La fenêtre de blocage est la réservation élargie de la marge de chaque côté. Le statut
le plus grave l'emporte.

| Situation sur l'autre plateforme | Statut | Geste de l'assistant |
| --- | --- | --- |
| une réservation chevauche l'entrante | `ALERTE_DOUBLE_RESERVATION` | il alerte et ne touche à rien |
| une réservation tombe dans la marge | `ALERTE_MARGE` | il alerte et ne touche à rien |
| un blocage couvre déjà toute la fenêtre | `DEJA_BLOQUE` | rien à faire |
| aucune des trois | `A_PREPARER` | il prépare le blocage, l'humain confirme |

Deux réservations arrivées en même temps qui se chevauchent sont toutes deux en alerte :
l'assistant ne choisit pas laquelle servir.

### Délais

| Nature | Sens |
| --- | --- |
| `ASSISTANT` | blocage lié à la réservation : délai mesuré |
| `HORS_ASSISTANT` | blocage sans lien, rattaché par sa fenêtre : délai mesuré |
| `MANQUANT` | aucun blocage |
| `DOUBLE_RESERVATION` | aucun blocage, et la réservation chevauche une réservation de l'autre plateforme |
| `INCERTAIN` | date d'enregistrement manquante : le délai ne se calcule pas |
| `INCOHERENT` | blocage enregistré avant la réservation : le délai ne se publie pas |

## Le scénario des exports d'exemple

Les deux fichiers de [`examples/`](examples/) décrivent un seul véhicule, listé sur
`plateforme-a` et `plateforme-b`, en mars 2027. Tous les horaires sont en UTC.

| Réservation | Plateforme | Créneau | Arrivée | Blocage sur l'autre plateforme | Délai |
| --- | --- | --- | --- | --- | --- |
| `R-B1` | b | 08/03 09:00 -> 09/03 09:00 | 28/02 11:00:00 | `BLOC-A-B1`, lié, 08/03 08:00 -> 09/03 10:00 | 25 s, par l'assistant |
| `R-A1` | a | 12/03 18:00 -> 15/03 18:00 | 01/03 14:30:00 | aucun | double réservation |
| `R-A2` | a | 20/03 10:00 -> 21/03 10:00 | 05/03 09:12:00 | `BLOC-B-A2`, sans lien, 20/03 09:00 -> 21/03 10:00 | 3 h 12 min, hors assistant |
| `R-B2` | b | 15/03 12:00 -> 16/03 12:00 | 06/03 16:40:00 | aucun | double réservation |
| `R-A3` | a | 27/03 08:00 -> 28/03 08:00 | 10/03 20:05:00 | aucun | manquant |
| `R-B3` | b | 21/03 10:30 -> 22/03 10:30 | 18/03 07:30:00 | `BLOC-A-B3`, lié, 21/03 09:30 -> 22/03 11:30 | 30 s, par l'assistant |

Le véhicule rendu le 15/03 à 12:00 par `R-B2` aurait dû être déjà loué par `R-A1`
jusqu'à 18:00. `R-A4` (15/03 12:00 -> 16:00) est annulée : c'est le contrôle négatif du
scénario, elle ne doit produire aucun conflit.

Trois défauts s'y lisent, chacun avec sa cause :

- `R-A1` n'a jamais été bloquée sur `plateforme-b` ; `R-B2` y a donc été acceptée le
  06/03 : **double réservation**.
- `BLOC-B-A2` a été posé à la main sans la marge de fin ; `R-B3` a donc été acceptée
  sur `plateforme-b` trente minutes après la restitution de `R-A2` : **marge
  insuffisante**.
- `R-A3` n'a aucun blocage : **blocage manquant**.

## Usage

### Audit des deux exports

```console
$ python scripts/rentals/calendar_sync.py audit
Audit de deux exports -- marge 60 min

plateforme-a : 3 reservation(s), 2 blocage(s), 1 annule(s)
plateforme-b : 3 reservation(s), 1 blocage(s), 0 annule(s)

Calendrier consolide
  2027-03-08 08:00Z -> 2027-03-09 10:00Z  blocage      plateforme-a   BLOC-A-B1
  2027-03-08 09:00Z -> 2027-03-09 09:00Z  reservation  plateforme-b   R-B1
  2027-03-12 18:00Z -> 2027-03-15 18:00Z  reservation  plateforme-a   R-A1
  2027-03-15 12:00Z -> 2027-03-16 12:00Z  reservation  plateforme-b   R-B2
  2027-03-20 09:00Z -> 2027-03-21 10:00Z  blocage      plateforme-b   BLOC-B-A2
  2027-03-20 10:00Z -> 2027-03-21 10:00Z  reservation  plateforme-a   R-A2
  2027-03-21 09:30Z -> 2027-03-22 11:30Z  blocage      plateforme-a   BLOC-A-B3
  2027-03-21 10:30Z -> 2027-03-22 10:30Z  reservation  plateforme-b   R-B3
  2027-03-27 08:00Z -> 2027-03-28 08:00Z  reservation  plateforme-a   R-A3

Conflits
  DOUBLE_RESERVATION   R-A1 (plateforme-a) x R-B2 (plateforme-b)
  MARGE_INSUFFISANTE   R-A2 (plateforme-a) / R-B3 (plateforme-b) : ecart 30 min, marge 1 h
  BLOCAGE_MANQUANT     R-A3 (plateforme-a)

Delais arrivee -> blocage sur l'autre plateforme
  R-B1       plateforme-b   ASSISTANT          25 s
  R-A1       plateforme-a   DOUBLE_RESERVATION -
  R-B2       plateforme-b   DOUBLE_RESERVATION -
  R-A2       plateforme-a   HORS_ASSISTANT     3 h 12 min
  R-B3       plateforme-b   ASSISTANT          30 s
  R-A3       plateforme-a   MANQUANT           -

Resume : 2 par l'assistant (max 30 s) ; 1 hors assistant (max 3 h 12 min) ; 1 sans blocage ; 2 en double reservation ; 0 incertain(s) ; 0 incoherent(s)
         maximum tous blocages 3 h 12 min ; mediane 30 s
```

`--a`, `--b`, `--plateforme-a`, `--plateforme-b` désignent d'autres exports ;
`--marge` fixe la marge en minutes (60 par défaut) ; `--json` rend le même rapport en
machine (étiquette `run`, marge, sources, calendrier, conflits, délais).

### Préparer le blocage d'une réservation entrante

```console
$ python scripts/rentals/calendar_sync.py plan \
    --sur plateforme-a --debut 2027-03-16T12:30Z --fin 2027-03-17T12:30Z \
    --sur plateforme-a --debut 2027-03-16T13:00Z --fin 2027-03-17T13:00Z \
    --sur plateforme-b --debut 2027-03-13T12:00Z --fin 2027-03-14T12:00Z
Reservation ENTRANTE-1 sur plateforme-a : 2027-03-16 12:30Z -> 2027-03-17 12:30Z
  fenetre de blocage sur l'autre plateforme : 2027-03-16 11:30Z -> 2027-03-17 13:30Z (marge 60 min)
  statut : ALERTE_MARGE
  cause : R-B2 (plateforme-b, reservation) 2027-03-15 12:00Z -> 2027-03-16 12:00Z

Reservation ENTRANTE-2 sur plateforme-a : 2027-03-16 13:00Z -> 2027-03-17 13:00Z
  fenetre de blocage sur l'autre plateforme : 2027-03-16 12:00Z -> 2027-03-17 14:00Z (marge 60 min)
  statut : A_PREPARER

Reservation ENTRANTE-3 sur plateforme-b : 2027-03-13 12:00Z -> 2027-03-14 12:00Z
  fenetre de blocage sur l'autre plateforme : 2027-03-13 11:00Z -> 2027-03-14 13:00Z (marge 60 min)
  statut : ALERTE_DOUBLE_RESERVATION
  cause : R-A1 (plateforme-a, reservation) 2027-03-12 18:00Z -> 2027-03-15 18:00Z
```

Le véhicule rendu à midi sur `plateforme-b` et redemandé à 12 h 30 sur `plateforme-a` :
trente minutes de batte, soixante attendues.

### Depuis Python

```python
from datetime import timedelta
from pathlib import Path

from scripts.rentals import calendar_sync as agendas

a = agendas.lire_fichier_ics(Path("scripts/rentals/examples/plateforme-a.ics"), "plateforme-a")
b = agendas.lire_fichier_ics(Path("scripts/rentals/examples/plateforme-b.ics"), "plateforme-b")
calendrier = agendas.fusionner(a.evenements, b.evenements)

for conflit in agendas.conflits(calendrier, timedelta(minutes=60)):
    print(conflit.nature, [evenement.uid for evenement in conflit.reservations])

for delai in agendas.mesure_delais(calendrier).par_reservation:
    print(delai.reservation, delai.nature, delai.delai)
```

Ce bloc se lance depuis la racine du dépôt, celle-ci étant sur le chemin d'importation
(c'est le cas de `python -c` et de `python -m` lancés à la racine, qui placent le
répertoire courant en tête ; la configuration pytest du dépôt n'ajoute pas la racine).
Le paquet `scripts`
sert d'espace de noms pour les tests, pas d'API publique : la ligne de commande et son
option `--json` sont l'entrée documentée. Hors de la racine du dépôt, charger le
fichier par `importlib.util.spec_from_file_location`.

## Limites

- Un véhicule, deux plateformes. Le blocage se lit sur les exports : rien n'écrit sur
  une plateforme.
- La date d'arrivée est celle de l'enregistrement dans le magasin de la plateforme
  (`CREATED`, sinon `DTSTAMP`), pas celle de la notification reçue. L'écart entre les
  deux n'est pas mesuré ici.
- Le lien entre un blocage et sa réservation est lu dans `RELATED-TO`. Cela suppose
  que la plateforme laisse poser cette propriété ; à défaut, le lien se cherchera
  dans le libellé du blocage, ce qui n'est pas implémenté et se décide sur de vrais
  exports.
- Les récurrences sont refusées : chaque réservation doit être un événement unique.
  Les exports des plateformes restent à examiner.
- Aucune décision n'est prise par la brique : elle prépare un statut, l'humain décide.
- Le lecteur accepte les fins de ligne CRLF comme LF ; les fichiers d'exemple sont
  stockés en LF.

## Source

Le sous-ensemble du format lu par le module est celui de la norme iCalendar :
B. Desruisseaux (éd.), *RFC 5545 — Internet Calendaring and Scheduling Core Object
Specification (iCalendar)*, IETF, septembre 2009, catégorie Standards Track. Copie
archivée, lue aux sections citées :
`G:\Mon Drive\MyIA\IA\Bibliographie IA\Logiciels\2009 - Desruisseaux - Internet Calendaring and Scheduling Core Object Specification (iCalendar) (RFC 5545).txt`
(345 537 octets, SHA-256 `c256f809479d98aa23d71bbd1658b3800ea9f13f41ca56e59c8d2de1b31cbfcb`).

| Section | Ce que la brique en retient |
| --- | --- |
| 3.1 | lignes de contenu délimitées par CRLF, lignes longues repliées |
| 3.3.5 | les deux formes d'un instant : heure locale sans fuseau (flottante), heure UTC suffixée `Z` |
| 3.3.6 | durées (`P1DT2H30M`) |
| 3.3.11 | texte échappé (`\,`, `\;`, `\n`) |
| 3.6.1 | début inclusif, fin non inclusive, journée entière sans fin |
| 3.8.1.2 | `CATEGORIES` |
| 3.8.1.11 | `STATUS`, dont `CANCELLED` |
| 3.8.4.5 | `RELATED-TO`, qui porte l'`UID` d'un autre composant |
| 3.8.4.7 | `UID`, identifiant unique |
| 3.8.7.1 | `CREATED`, date de création dans le magasin |
| 3.8.7.2 | `DTSTAMP`, date de création ou de dernière révision dans le magasin |

La lecture de `CATEGORIES:BLOCAGE` et l'usage de `RELATED-TO` pour relier un blocage à
sa réservation sont des conventions choisies ici, pas des prescriptions de la norme.

## Tests

```console
python -m pytest scripts/tests/test_rentals_calendar_sync.py scripts/tests/test_rentals_readme.py
```

Les tests sont hermétiques : bibliothèque standard et pytest, aucun réseau, aucun compte.
`test_rentals_calendar_sync.py` teste le module ; `test_rentals_readme.py` teste le contrat
de prose de ce README — chaque sortie affichée ci-dessus est comparée ligne à ligne à la
sortie réelle de sa commande, et le bloc « Depuis Python » est exécuté tel qu'il est écrit.

Le module est un fichier unique, chargé par chemin dans les tests et appelé de deux façons
documentées (exécution directe et import de paquet). Sa taille est donc épinglée au
registre des plafonds (`scripts/ci/script_size_ceilings.d/`) : elle ne peut plus croître,
et la scission annoncée est due à la lecture d'exports réels.
