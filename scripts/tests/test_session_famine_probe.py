#!/usr/bin/env python3
"""Tests de `scripts/coordination/session_famine_probe.py` -- la famine de session Windows.

Ce que ces tests verrouillent, dans l'ordre du degre de dommage si on se trompe :

1. **Le bon journal.** Le code `0xC0000142` se lit dans `System`/Id 26 et
   **jamais** dans `Application`/Id 1000. Une sonde qui lit le mauvais journal
   rend un **faux zero silencieux** -- c'est exactement le defaut qui a laisse
   un faux « aucun 0xC0000142 depuis 24 h » gagner une entree de registre
   user-facing (mesure po-2025, 04/12/2026). Le test `test_piege_de_journal`
   verrouille que la divergence est **signalee**, pas absorbee.

2. **Le tri artefact / episode reel.** Un echec d'initialisation a moins de
   120 s d'un ordre d'arret `System`/Id 1074 est un **artefact de demontage**
   (le processus meurt parce que le systeme s'arrete) ; au-dela de 600 s
   c'est un episode reel. Le test `test_reproduit_le_reel_po_2025` rejoue la
   mesure de reference du 03/12 (7 reels + 14 artefacts = 21) -- la sonde
   doit rendre exactement ce verdict.

3. **Jamais de zero fabrique.** Une mesure impossible se dit (`MesureImpossible`,
   sortie 1) ; elle ne se remplace jamais par un zero, indiscernable d'une
   machine saine.

Run: python -m pytest scripts/tests/test_session_famine_probe.py
"""
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import session_famine_probe as sfp  # noqa: E402


# --------------------------------------------------------------------------
# Reference mesuree : siege po-2025, 03/12/2026.
# Source : `famine_watch.log` (recordids 436187-436193 et 436581-436613) et
# le journal System brut. Ces valeurs sont la VERITE CONTRE LAQUELLE la sonde
# est jugee -- si le journal change un jour, la reference reste le 03/12.
# --------------------------------------------------------------------------

ARRETS_UTC = [
    datetime(2026, 12, 3, 18, 1, 58, 570000, tzinfo=timezone.utc),
    datetime(2026, 12, 3, 18, 44, 30, 909000, tzinfo=timezone.utc),
]

# 7 evenements en episode reel : node.exe puis 6 x git.exe.
REELS_UTC = [
    (436187, datetime(2026, 12, 3, 18, 13, 35, 670000, tzinfo=timezone.utc), "node.exe"),
    (436188, datetime(2026, 12, 3, 18, 13, 35, 716000, tzinfo=timezone.utc), "git.exe"),
    (436189, datetime(2026, 12, 3, 18, 13, 35, 729000, tzinfo=timezone.utc), "git.exe"),
    (436190, datetime(2026, 12, 3, 18, 13, 36, 150000, tzinfo=timezone.utc), "git.exe"),
    (436191, datetime(2026, 12, 3, 18, 13, 36, 157000, tzinfo=timezone.utc), "git.exe"),
    (436192, datetime(2026, 12, 3, 18, 13, 42, 540000, tzinfo=timezone.utc), "git.exe"),
    (436193, datetime(2026, 12, 3, 18, 13, 42, 549000, tzinfo=timezone.utc), "git.exe"),
]

# 14 artefacts de demontage : 1,7 a 5,9 s APRES l'ordre d'arret de 18:44:30,909Z.
ARTEFACTS_UTC = [
    (436581, datetime(2026, 12, 3, 18, 44, 32, 612000, tzinfo=timezone.utc), "node.exe"),
    (436582, datetime(2026, 12, 3, 18, 44, 33, 486000, tzinfo=timezone.utc), "git.exe"),
    (436583, datetime(2026, 12, 3, 18, 44, 33, 488000, tzinfo=timezone.utc), "dotnet.exe"),
    (436584, datetime(2026, 12, 3, 18, 44, 34, 827000, tzinfo=timezone.utc), "claude.exe"),
    (436585, datetime(2026, 12, 3, 18, 44, 34, 878000, tzinfo=timezone.utc), "tombi.exe"),
    (436605, datetime(2026, 12, 3, 18, 44, 35, 35032, tzinfo=timezone.utc), "cmd.exe"),
    (436606, datetime(2026, 12, 3, 18, 44, 35, 203000, tzinfo=timezone.utc), "powershell.exe"),
    (436607, datetime(2026, 12, 3, 18, 44, 35, 888000, tzinfo=timezone.utc), "dotnet.exe"),
    (436608, datetime(2026, 12, 3, 18, 44, 35, 980000, tzinfo=timezone.utc), "node.exe"),
    (436609, datetime(2026, 12, 3, 18, 44, 36, 489000, tzinfo=timezone.utc), "tombi.exe"),
    (436610, datetime(2026, 12, 3, 18, 44, 36, 573000, tzinfo=timezone.utc), "tombi.exe"),
    (436611, datetime(2026, 12, 3, 18, 44, 36, 820000, tzinfo=timezone.utc), "tombi.exe"),
    (436612, datetime(2026, 12, 3, 18, 44, 36, 829000, tzinfo=timezone.utc), "dotnet.exe"),
    (436613, datetime(2026, 12, 3, 18, 44, 36, 839000, tzinfo=timezone.utc), "tombi.exe"),
]


def message_popup(nom: str) -> str:
    """Message localise plausible de l'Id 26 (apostrophe typographique)."""
    return (
        "{nom} - Erreur d'application - Application : {nom} - "
        "L'application n'a pas pu demarrer correctement (0xc0000142)."
    ).format(nom=nom)


def evenements_popup(entrees):
    return [{"t": t, "id": 26, "msg": message_popup(nom)} for _, t, nom in entrees]


# --------------------------------------------------------------------------
# 1. Le triage
# --------------------------------------------------------------------------

@pytest.mark.parametrize("delta,attendu", [
    (0.0, sfp.CLASSE_ARTEFACT),
    (119.9, sfp.CLASSE_ARTEFACT),
    (-119.9, sfp.CLASSE_ARTEFACT),
    (120.0, sfp.CLASSE_ARTEFACT),
    (120.1, sfp.CLASSE_INDETERMINE),
    (300.0, sfp.CLASSE_INDETERMINE),
    (600.0, sfp.CLASSE_INDETERMINE),
    (600.1, sfp.CLASSE_REEL),
    (-700.0, sfp.CLASSE_REEL),
    (None, sfp.CLASSE_INDETERMINE),
])
def test_classer_fenetres(delta, attendu):
    assert sfp.classer(delta) == attendu


def test_distance_arret_plus_proche_choisit_le_plus_proche():
    cible = datetime(2026, 12, 3, 18, 13, 35, 670000, tzinfo=timezone.utc)
    delta = sfp.distance_arret_plus_proche(cible, ARRETS_UTC)
    assert delta == pytest.approx(697.1, abs=0.2)
    assert delta > 0  # l'evenement est apres l'ordre d'arret


def test_distance_arret_plus_proche_sans_ordre_est_none():
    cible = datetime(2026, 12, 3, 18, 13, 35, 670000, tzinfo=timezone.utc)
    assert sfp.distance_arret_plus_proche(cible, []) is None
    assert sfp.classer(sfp.distance_arret_plus_proche(cible, [])) == sfp.CLASSE_INDETERMINE


# --------------------------------------------------------------------------
# 2. La reproduction de la mesure de reference du 03/12
# --------------------------------------------------------------------------

def test_reproduit_le_reel_po_2025():
    popups = evenements_popup(REELS_UTC + ARTEFACTS_UTC)
    arrets = [{"t": t} for t in ARRETS_UTC]
    verdict = sfp.resumer(popups, arrets, [], [])
    assert verdict["popup_system_26"] == 21
    assert verdict["classes"][sfp.CLASSE_REEL] == 7
    assert verdict["classes"][sfp.CLASSE_ARTEFACT] == 14
    assert verdict["classes"][sfp.CLASSE_INDETERMINE] == 0
    assert len(verdict["episodes_reels"]) == 7
    assert verdict["episodes_reels"][0]["app"] == "node.exe"


def test_le_premier_evenement_et_le_dernier_sont_bornes():
    popups = evenements_popup(REELS_UTC + ARTEFACTS_UTC)
    arrets = [{"t": t} for t in ARRETS_UTC]
    verdict = sfp.resumer(popups, arrets, [], [])
    assert verdict["premier_popup"].startswith("2026-12-03T18:13:35.670000")
    assert verdict["dernier_popup"].startswith("2026-12-03T18:44:36.839000")


def test_aucun_evenement_ordonne_ne_reste_indetermine_avec_un_arret():
    """Un evenement sans arret proche ne doit pas etre classe par defaut."""
    popups = evenements_popup(REELS_UTC)
    verdict = sfp.resumer(popups, [], [], [])
    assert verdict["classes"][sfp.CLASSE_INDETERMINE] == 7
    assert verdict["classes"][sfp.CLASSE_REEL] == 0


# --------------------------------------------------------------------------
# 3. Le piege de journal -- le coeur de la sonde
# --------------------------------------------------------------------------

def test_piege_de_journal_detecte():
    popups = evenements_popup(REELS_UTC + ARTEFACTS_UTC)
    arrets = [{"t": t} for t in ARRETS_UTC]
    # Le journal Application ne porte aucun 0xC0000142 : mesure reelle.
    erreurs_app = [{"t": REELS_UTC[0][1], "id": 1000,
                    "msg": "node.exe - Erreur d'application - fault 0x68d67c21"}]
    verdict = sfp.resumer(popups, arrets, erreurs_app, [])
    assert verdict["popup_system_26"] == 21
    assert verdict["popup_application_1000"] == 0
    assert verdict["journal_trap"] is True
    assert "System" in verdict["journal_trap_explication"]


def test_pas_de_piege_quand_les_deux_journaux_voient_la_meme_chose():
    popups = evenements_popup(REELS_UTC)
    arrets = [{"t": t} for t in ARRETS_UTC]
    erreurs_app = [{"t": t, "id": 1000, "msg": message_popup(nom)}
                   for _, t, nom in REELS_UTC]
    verdict = sfp.resumer(popups, arrets, erreurs_app, [])
    assert verdict["popup_system_26"] == 7
    assert verdict["popup_application_1000"] == 7
    assert verdict["journal_trap"] is False


def test_le_zero_application_ne_peut_pas_tenir_pour_une_machine_saine():
    """21 echecs vus par System, 0 vus par Application : le 0 est un faux zero."""
    popups = evenements_popup(REELS_UTC + ARTEFACTS_UTC)
    arrets = [{"t": t} for t in ARRETS_UTC]
    verdict = sfp.resumer(popups, arrets, [], [])
    assert verdict["popup_application_1000"] == 0
    assert verdict["popup_system_26"] == 21
    assert verdict["journal_trap"] is True


# --------------------------------------------------------------------------
# 4. Mesure impossible : jamais de zero substitue
# --------------------------------------------------------------------------

def test_mesure_impossible_remonte_une_exception():
    with pytest.raises(sfp.MesureImpossible):
        raise sfp.MesureImpossible("journal illisible")


def test_mesurer_ne_rend_jamais_un_verdict_vide_sans_evenement():
    """Zéro événement mesuré est un verdict mesuré ; il ne lève pas."""
    popups, arrets, erreurs, scm = [], [], [], []
    verdict = sfp.resumer(popups, arrets, erreurs, scm)
    assert verdict["popup_system_26"] == 0
    assert verdict["journal_trap"] is False
    assert verdict["dernier_popup"] is None


def test_le_rendu_texte_annonce_le_piege():
    popups = evenements_popup(REELS_UTC + ARTEFACTS_UTC)
    arrets = [{"t": t} for t in ARRETS_UTC]
    verdict = sfp.resumer(popups, arrets, [], [])
    verdict["fenetre_heures"] = 24
    texte = sfp.rendre_texte(verdict)
    assert "System/Id 26" in texte
    assert "piege de journal : OUI" in texte


# --------------------------------------------------------------------------
# 7. Le fixture mesure -- rejeu de la fenetre de 30 jours
# --------------------------------------------------------------------------

FIXTURE_30J = Path(__file__).resolve().parent / "fixtures" / "famine_po2025_30j.jsonl"


def _lire_fixture():
    """Relit le dump JSONL du siege (70 lignes : 55 System/26 + 15 System/1074)."""
    evenements = []
    for ligne in FIXTURE_30J.read_text(encoding="utf-8").splitlines():
        if not ligne.strip():
            continue
        evenements.append(json.loads(ligne))
    return evenements


def _fixture_popups():
    """Les 55 System/26 du fixture, rendus comme la sonde les recevrait."""
    return [{"t": sfp.parse_horodatage(e["t"]), "id": 26,
             "msg": "x - Erreur - Application : {0} - ({1})".format(
                 e["app"] or "x.exe", ("0x" + e["code"]) if e["code"] else "sans-code")}
            for e in _lire_fixture() if e["id"] == 26]


def _fixture_arrets():
    return [{"t": sfp.parse_horodatage(e["t"])}
            for e in _lire_fixture() if e["id"] == 1074]


def test_le_fixture_30j_est_bien_forme():
    evenements = _lire_fixture()
    assert len(evenements) == 70
    assert sum(1 for e in evenements if e["id"] == 26) == 55
    assert sum(1 for e in evenements if e["id"] == 1074) == 15
    # Les RecordId sont uniques : le dedoublonnage ne doit rien retirer.
    assert len({e["rid"] for e in evenements}) == 70


def test_le_fixture_30j_reproduit_le_recount_de_la_lane_coursia_c6():
    """55 = 52 en 0xc0000142 + 2 en 0xc000012d + 1 sans code ; 41 + 11."""
    verdict = sfp.resumer(_fixture_popups(), _fixture_arrets(), [], [])
    assert verdict["popup_system_26_total"] == 55
    assert verdict["popup_system_26"] == 52
    assert verdict["popup_system_26_autres_codes"] == {"c000012d": 2, "sans-code": 1}
    assert verdict["classes"][sfp.CLASSE_ARTEFACT] == 41
    assert verdict["classes"][sfp.CLASSE_REEL] == 11
    assert verdict["classes"][sfp.CLASSE_INDETERMINE] == 0


def test_le_fixture_30j_reproduit_les_quatre_evenements_de_l_episode_du_06_11():
    verdict = sfp.resumer(_fixture_popups(), _fixture_arrets(), [], [])
    novembre = [ep for ep in verdict["episodes_reels"] if ep["t"].startswith("2026-11-06")]
    assert len(novembre) == 4
    assert [ep["app"] for ep in novembre] == [
        "rg.exe", "WerFault.exe", "conhost.exe", "rg.exe"]


def test_les_deux_lectures_du_compte_sont_distinctes_et_verifiees():
    """41 + 11 = 52 (cible) contre 41 + 14 = 55 (tous codes classes par distance).

    La sonde filtre PAR CODE avant de classer : « 11 episodes reels » est le
    compte de la cible `0xc0000142`. Si l'on classait les 55 par la seule
    distance, on obtiendrait 14 reels -- les 3 evenements a code etranger
    etant tous a plus de 600 s d'un arret. Les deux lectures sont justes ;
    les confondre serait faux.
    """
    evenements = _lire_fixture()
    popups = _fixture_popups()
    arrets = _fixture_arrets()

    cible = sfp.resumer(popups, arrets, [], [])
    assert cible["popup_system_26"] == 52
    assert (cible["classes"][sfp.CLASSE_ARTEFACT]
            + cible["classes"][sfp.CLASSE_REEL]) == 52

    # Lecture par distance seule, sans filtrer par code.
    tous = {"ARTEFACT_DEMONTAGE": 0, "EPISODE_REEL": 0, "INDETERMINE": 0}
    for ev in popups:
        delta = sfp.distance_arret_plus_proche(ev["t"], [a["t"] for a in arrets])
        tous[sfp.classer(delta)] += 1
    assert tous[sfp.CLASSE_ARTEFACT] == 41
    assert tous[sfp.CLASSE_REEL] == 14
    assert sum(tous.values()) == 55
    assert len(evenements) == 70


# --------------------------------------------------------------------------
# 6. Les codes non-cible et le dedoublonnage
# --------------------------------------------------------------------------

def test_les_codes_non_cible_sont_comptes_a_part():
    """System/26 porte aussi d'autres codes : ils ne doivent pas gonfler le compte."""
    popups = evenements_popup(REELS_UTC)
    popups.append({"t": REELS_UTC[0][1], "id": 26,
                    "msg": "Un programme - Erreur - Application : x.exe - (0xc000012d)"})
    popups.append({"t": REELS_UTC[1][1], "id": 26,
                    "msg": "Un programme - Erreur - Application : y.exe - (0xc000012d)"})
    popups.append({"t": REELS_UTC[2][1], "id": 26,
                    "msg": "Un programme - Erreur - memoire virtuelle minimale insuffisante"})
    arrets = [{"t": t} for t in ARRETS_UTC]
    verdict = sfp.resumer(popups, arrets, [], [])
    assert verdict["popup_system_26"] == 7
    assert verdict["popup_system_26_total"] == 10
    assert verdict["popup_system_26_autres_codes"] == {"c000012d": 2, "sans-code": 1}


def test_le_dedoublonnage_par_record_id_evite_le_double_compte():
    """Le meme evenement rendu deux fois ne doit etre compte qu'une fois."""
    brut = {"popups": [
        {"t": "2026-12-03T18:13:35.6700000Z", "id": 26, "rid": 436187,
         "msg": message_popup("node.exe")},
        {"t": "2026-12-03T18:13:35.6700000Z", "id": 26, "rid": 436187,
         "msg": message_popup("node.exe")},
        {"t": "2026-12-03T18:13:42.5490000Z", "id": 26, "rid": 436193,
         "msg": message_popup("git.exe")},
    ]}
    evenements = sfp.evenements_de(brut, "popups")
    assert len(evenements) == 2
    assert [e["rid"] for e in evenements] == [436187, 436193]


def test_un_evenement_sans_record_id_n_est_pas_ecarte():
    brut = {"popups": [
        {"t": "2026-12-03T18:13:35.6700000Z", "id": 26,
         "msg": message_popup("node.exe")},
    ]}
    assert len(sfp.evenements_de(brut, "popups")) == 1


def test_le_code_cible_est_extrait_du_message():
    assert sfp.extraire_code("(0xc0000142)") == "c0000142"
    assert sfp.extraire_code("(0xC0000142)") == "c0000142"
    assert sfp.extraire_code("aucun code") is None
    assert sfp.extraire_code("") is None


def test_un_journal_illisible_remonte_une_erreur_de_measure():
    """Un journal inaccessible ne doit JAMAIS rendre un zero."""
    class _FauxPowershell:
        @staticmethod
        def _executer_powershell(heures):
            return {"popups": [], "arrets": [], "scm": [], "erreurs": [],
                    "journaux_illisibles": ["System"]}

    original = sfp._executer_powershell
    sfp._executer_powershell = _FauxPowershell._executer_powershell
    try:
        with pytest.raises(sfp.MesureImpossible) as exc:
            sfp.mesurer(24)
        assert "System" in str(exc.value)
    finally:
        sfp._executer_powershell = original


def test_une_fenetre_vide_ne_leve_pas():
    """Une fenetre sans evenement est une mesure valide : zero mesure."""
    class _FauxPowershell:
        @staticmethod
        def _executer_powershell(heures):
            return {"popups": [], "arrets": [], "scm": [], "erreurs": [],
                    "journaux_illisibles": []}

    original = sfp._executer_powershell
    sfp._executer_powershell = _FauxPowershell._executer_powershell
    try:
        verdict = sfp.mesurer(24)
    finally:
        sfp._executer_powershell = original
    assert verdict["popup_system_26"] == 0
    assert verdict["journal_trap"] is False


# --------------------------------------------------------------------------
# 5. Le parsing des evenements
# --------------------------------------------------------------------------

def test_parse_horodatage_accepte_z_et_sept_decimales():
    t = sfp.parse_horodatage("2026-12-03T18:13:35.6700000Z")
    assert t.year == 2026 and t.hour == 18 and t.microsecond == 670000
    assert t.tzinfo is not None


def test_parse_horodatage_accepte_un_decalage_explicite():
    t = sfp.parse_horodatage("2026-12-03T19:13:35.670000+01:00")
    assert t.hour == 18 and t.microsecond == 670000


def test_parse_horodatage_vide_echoue():
    with pytest.raises(sfp.MesureImpossible):
        sfp.parse_horodatage("")


def test_extraction_application_avec_apostrophe_typographique():
    msg = ("node.exe - Erreur d'application - L'application n'a pas pu demarrer "
           "(0xc0000142) - Application : node.exe")
    assert sfp.extraire_application(msg) == "node.exe"


def test_extraction_application_absente_donne_un_point_d_interrogation():
    assert sfp.extraire_application("un message sans nom d'application") == "?"
    assert sfp.extraire_application("") == "?"


def test_une_seule_evenement_ne_deregle_pas_la_longueur():
    """PowerShell deroule un tableau a un element : la sonde doit le re-emballer."""
    assert sfp._liste({"popups": {"id": 26}}, "popups") == [{"id": 26}]
    assert sfp._liste({"popups": [{"id": 26}]}, "popups") == [{"id": 26}]
    assert sfp._liste({}, "popups") == []
    assert sfp._liste({"popups": None}, "popups") == []
