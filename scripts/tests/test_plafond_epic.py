"""#30488 -- le plafond hebdomadaire des EPICs : UN predicat, deux organes.

Le controle de claim (`scripts/check_lane_claim.py`) et le tirage
(`scripts/coordination/tapis_rapide.py`) lisaient DEUX versions de la regle
#22500 point 3 : le controle la tranche 2 de #25443 -- « une visite passee et
close de la MEME lane arme aussi le plafond » -- et le tirage la tranche 1 --
« une visite par semaine et par AUTRE lane ». Le tirage servait donc un EPIC
que le controle refusait.

Ce fichier porte le CONTROLE de l'issue, sur l'etat REEL du fil de #14407 au
2026-12-04 :

    « le tirage de `myia-po-2023:CoursIA` ecarte #14407 avec le motif
    `PLAFOND` ; a partir du 2026-12-07T02:33:22Z, il ne l'ecarte plus. »

Plus la PARITE des deux organes : la visite qui arme le plafond est la meme
pour le controle et pour le tirage, et le vocabulaire de cloture est le meme
partout.

Aucun test ne touche le reseau : le fil est un jeu de marqueurs fige, avec
les dates et les lanes mesurees sur #14407.
"""
import sys
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_lane_claim as clc  # noqa: E402
from coordination import plafond_epic  # noqa: E402
from coordination import gh_bulk  # noqa: E402
from coordination import tapis_marqueurs as tm  # noqa: E402
from coordination import tapis_rapide as tr  # noqa: E402

#: Le fil de #14407 au 2026-12-04, reduit a ses marqueurs de lane : la date
#: (serveur, UTC), le marqueur, la lane. La reduction ne touche QUE le texte :
#: les dates et les lanes sont celles mesurees (commentaire 7267108656, le
#: `[RELEASED]` du 2026-11-30T02:33:22Z qui arme le plafond).
FIL_14407 = [
    ("2026-10-14T01:46:23Z", "DELIVERED", "myia-po-2027:CoursIA-2"),
    ("2026-10-14T14:29:53Z", "CLAIMED", "myia-po-2025:CoursIA"),
    ("2026-10-14T14:39:21Z", "DELIVERED", "myia-po-2025:CoursIA"),
    ("2026-10-14T14:39:41Z", "RELEASED", "myia-po-2025:CoursIA"),
    ("2026-10-22T04:08:05Z", "CLAIMED", "myia-po-2025:CoursIA"),
    ("2026-10-22T04:18:07Z", "DELIVERED", "myia-po-2025:CoursIA"),
    ("2026-10-25T00:18:10Z", "CLAIMED", "myia-po-2028:CoursIA"),
    ("2026-10-25T00:28:10Z", "DELIVERED", "myia-po-2028:CoursIA"),
    ("2026-10-25T06:16:51Z", "CLAIMED", "myia-po-2028:CoursIA"),
    ("2026-10-25T06:18:35Z", "DELIVERED", "myia-po-2028:CoursIA"),
    ("2026-10-25T06:39:08Z", "CLAIMED", "myia-po-2028:CoursIA-2"),
    ("2026-10-25T06:44:00Z", "DELIVERED", "myia-po-2028:CoursIA-2"),
    ("2026-10-25T07:56:24Z", "CLAIMED", "myia-po-2025:CoursIA"),
    ("2026-10-25T08:03:10Z", "DELIVERED", "myia-po-2025:CoursIA"),
    ("2026-10-25T08:39:54Z", "CLAIMED", "myia-po-2025:CoursIA"),
    ("2026-10-25T08:44:54Z", "DELIVERED", "myia-po-2025:CoursIA"),
    ("2026-10-25T11:52:22Z", "CLAIMED", "myia-po-2025:CoursIA"),
    ("2026-10-25T12:00:48Z", "DELIVERED", "myia-po-2025:CoursIA"),
    ("2026-10-25T14:07:01Z", "CLAIMED", "myia-po-2028:CoursIA"),
    ("2026-10-25T14:19:09Z", "DELIVERED", "myia-po-2028:CoursIA"),
    ("2026-10-25T15:01:47Z", "CLAIMED", "myia-po-2023:CoursIA"),
    ("2026-10-25T15:06:15Z", "DELIVERED", "myia-po-2023:CoursIA"),
    ("2026-10-25T16:08:51Z", "CLAIMED", "myia-po-2023:CoursIA"),
    ("2026-10-25T16:35:26Z", "DELIVERED", "myia-po-2023:CoursIA"),
    ("2026-11-06T06:39:50Z", "CLAIMED", "myia-po-2024:CoursIA"),
    ("2026-11-06T06:47:24Z", "DELIVERED", "myia-po-2024:CoursIA"),
    ("2026-11-14T06:26:59Z", "CLAIMED", "myia-po-2024:CoursIA-2"),
    ("2026-11-14T07:01:35Z", "DELIVERED", "myia-po-2024:CoursIA-2"),
    ("2026-11-14T07:01:48Z", "RELEASED", "myia-po-2024:CoursIA-2"),
    ("2026-11-14T07:04:52Z", "CLAIMED", "myia-ai-01:CoursIA-2"),
    ("2026-11-14T07:04:54Z", "DELIVERED", "myia-ai-01:CoursIA-2"),
    ("2026-11-21T07:20:55Z", "CLAIMED", "myia-po-2023:CoursIA"),
    ("2026-11-21T07:40:18Z", "DELIVERED", "myia-po-2023:CoursIA"),
    ("2026-11-28T04:44:01Z", "CLAIMED", "myia-po-2023:CoursIA"),
    ("2026-11-28T04:48:06Z", "DELIVERED", "myia-po-2023:CoursIA"),
    ("2026-11-30T02:33:22Z", "RELEASED", "myia-po-2023:CoursIA"),
]

#: La lane qui tire, et l'instant du tirage mesure (#30488, 20:02:51Z).
LANE = "myia-po-2023:CoursIA"
TIRAGE = datetime(2026, 12, 4, 20, 2, 51, tzinfo=UTC)
#: L'instant ou le plafond se leve : sept jours apres la visite qui l'arme.
REPRISE = datetime(2026, 12, 7, 2, 33, 22, tzinfo=UTC)


def _corps(marque: str, lane: str) -> str:
    return f"[{marque}] lane {lane} -- tranche du gisement"


def _commentaires_tapis(fil=FIL_14407) -> list[dict]:
    """Le fil au format du tapis (`created_at`, `author` nu)."""
    return [{"created_at": quand, "author": "jsboige", "body": _corps(marque, lane)}
            for quand, marque, lane in fil]


def _commentaires_controle(fil=FIL_14407) -> list[dict]:
    """Le fil au format de l'organe de claims (`createdAt`, `author.login`)."""
    return [{"createdAt": quand, "author": {"login": "jsboige"},
             "body": _corps(marque, lane)}
            for quand, marque, lane in fil]


def _lecture(fil=FIL_14407) -> gh_bulk.Lecture:
    issue = {"number": 14407, "title": "[EPIC] Bibliographie -- corpus et gisement",
             "body": "", "labels": ["EPIC"], "created_at": "2026-09-01T00:00:00Z",
             "comments": _commentaires_tapis(fil), "comments_total": len(fil)}
    return gh_bulk.Lecture(issues=[issue], prs=[], citations={})


def _etat(lane: str, maintenant: datetime, fil=FIL_14407) -> tr.Etat:
    etats = tr.etats(_lecture(fil), lane, maintenant)
    return next(e for e in etats if e.numero == 14407)


# --- le controle de l'issue -------------------------------------------------

def test_le_tirage_ecarte_14407_le_4_decembre_2026():
    """Le controle de l'issue : sur l'etat du fil de #14407 au 2026-12-04, le
    tirage de `myia-po-2023:CoursIA` ecarte #14407 avec le motif `PLAFOND`.

    Ce que le tapis ignorait : la visite passee et close de la lane qui tire
    (son `[RELEASED]` du 2026-11-30T02:33:22Z) arme le plafond, comme celle
    d'une autre lane (#25443 tranche 2).
    """
    e = _etat(LANE, TIRAGE)
    assert e.ecart == "PLAFOND"
    assert "votre visite close" in e.motif
    assert "il y a 4.7 j (< 7 j)" in e.motif
    # Le rapport nomme la REPRISE : l'instant ou le plafond se leve.
    assert "reprise le 2026-12-07T02:33Z" in e.motif


def test_le_tirage_ne_ecarte_plus_14407_le_7_decembre_2026():
    """La meme lecture, sept jours plus tard : le plafond est leve, le tirage
    n'ecarte plus #14407 pour ce motif."""
    assert _etat(LANE, REPRISE).ecart != "PLAFOND"


def test_le_tirage_ecarte_14407_pour_une_autre_lane():
    """Le conteneur reste chaud pour les autres lanes aussi -- une visite
    fermee, de n'importe quelle lane, arme le plafond."""
    e = _etat("myia-po-2024:CoursIA", TIRAGE)
    assert e.ecart == "PLAFOND"
    assert "visite de myia-po-2023:CoursIA" in e.motif


# --- la parite des deux organes ----------------------------------------------

def test_le_controle_et_le_tirage_designent_la_meme_visite():
    """Un seul predicat : la visite qui arme le plafond est la meme pour le
    controle de claim et pour le tirage."""
    visites = [plafond_epic.Visite(quand, marque, lane)
               for quand, marque, lane in FIL_14407]
    for lane in ("myia-po-2023:CoursIA", "myia-po-2024:CoursIA",
                 "myia-po-2027:CoursIA-2", "myia-ai-01:CoursIA-2"):
        stamp, marker = clc._claim_visit_excluding(_commentaires_controle(), lane)
        armee = plafond_epic.visite_armee(visites, lane, armants=None)
        assert (stamp, marker) == (armee.quand, armee.marque)


def test_la_visite_close_de_la_lane_qui_tire_arme_le_plafond():
    """#25443 tranche 2 : une visite passee et close de la MEME lane arme le
    plafond ; sa visite EN COURS, non."""
    close = plafond_epic.Visite(datetime(2026, 12, 1, 12, 0, tzinfo=UTC),
                                 "RELEASED", LANE)
    en_cours = plafond_epic.Visite(datetime(2026, 12, 4, 12, 0, tzinfo=UTC),
                                   "CLAIMED", LANE)
    assert plafond_epic.visite_armee([close], LANE) == close
    assert plafond_epic.visite_armee([close, en_cours], LANE) == close
    # Sans cloture, toute la visite de la lane est en cours : rien n'arme.
    assert plafond_epic.visite_armee([en_cours], LANE) is None


def test_le_vocabulaire_de_cloture_est_unique():
    """Le vocabulaire de cloture est celui de l'organe, et le meme partout."""
    assert plafond_epic.CLOSE == set(clc._CLOSE)
    assert plafond_epic.CLOSE == set(tm.FERME)


def test_les_deux_organes_appellent_le_module_partage():
    """Une seule implementation : les deux organes appellent le module, ils ne
    réecrivent pas le predicat."""
    racine = Path(__file__).resolve().parents[1]
    for nom in ("check_lane_claim.py", "coordination/tapis_rapide.py"):
        source = (racine / nom).read_text(encoding="utf-8")
        assert "plafond_epic" in source, nom
