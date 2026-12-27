#!/usr/bin/env python3
"""La couche pure de LECTURE du registre (`debt_ledger_parsing`).

Ce fichier porte deux temoins :

* les TESTS DES FONCTIONS PURES -- chaque regle de lecture est appelee sur
  des donnees enregistrees : ni disque, ni reseau, ni horloge, ni journal.
  Les entrees sont REALES (des observations et des exports construits par
  l'organe lui-meme), pas des chaines de remplissage ;
* le TEMOIN DE PURETE -- un test lit l'ARBRE SYNTAXTIQUE du module et
  verifie qu'il n'appelle personne : ni `subprocess`, ni `os`, ni `open`,
  ni horloge.

Le contrat de la COMMANDE n'est pas verifie ici : il l'est par les tests de
`scripts/tests/test_debt_ledger.py` (de bout en bout) et par le harnais
d'equivalence de la tranche, qui rejoue l'organe d'AVANT et l'organe
d'APRES sur des scenarios reels.
"""
from __future__ import annotations

import ast
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination" / "ledger"))

import debt_ledger as dl  # noqa: E402
import debt_ledger_parsing as parsing  # noqa: E402

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "coordination" / "ledger" / "debt_ledger_parsing.py"
ORGAN_PATH = HERE.parent / "coordination" / "ledger" / "debt_ledger.py"
PLAFOND_PATH = (
    HERE.parent
    / "ci"
    / "script_size_ceilings.d"
    / "scripts+coordination+ledger+debt_ledger_parsing.py.json"
)


# --- les entrees REELLES -----------------------------------------------------


def _observation_issue(**champs) -> dict:
    """Une observation issue-debt valide, construite par l'organe lui-meme."""
    corps = {
        "schema": dl.OBSERVATION_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "actor": "myia-ai-01:CoursIA",
        "observed_at": "2026-12-01T10:00:00Z",
        "confidence": "high",
        "evidence": "tableau de flotte issue-debt",
        "entity": {"repo": "jsboige/CoursIA", "issue": 26364},
        "fields": {
            "state_class": "open-actionable",
            "closeability": "closeable-now",
            "remaining_atomic_prs": 2,
            "eat_hours": 1.5,
        },
    }
    return corps | champs


def _observation_gpu(*, machine: str = "myia-po-2023", gpu_index: int = 1, **champs) -> dict:
    """Une observation gpu-reservation valide, construite par l'organe."""
    corps = {
        "schema": dl.OBSERVATION_SCHEMA,
        "ledger": dl.GPU_RESERVATION,
        "actor": "myia-ai-01:CoursIA",
        "observed_at": "2026-12-01T10:00:00Z",
        "confidence": "high",
        "evidence": "tableau de flotte gpu-reservation",
        "entity": {"machine": machine, "gpu_index": gpu_index},
        "fields": {
            "state": "held",
            "holder": "myia-ai-01:CoursIA",
            "workload": "entrainement",
            "started_at": "2026-12-01T09:00:00Z",
            "expected_end": "2026-12-01T12:00:00Z",
        },
    }
    return corps | champs


def _export(*messages, ledger: str = dl.ISSUE_DEBT, **enveloppe) -> dict:
    """Un export de journal, dans la forme du producteur."""
    return {
        "schema": dl.EXPORT_SCHEMA,
        "ledger": ledger,
        "window": {"kind": "full"},
        "messages": list(messages),
        **enveloppe,
    }


def _message(observation: dict, *, identifiant: str = "msg-1") -> dict:
    """Un message de journal, dans la forme du transport."""
    return {
        "id": identifiant,
        "createdAt": "2026-12-01T10:00:00Z",
        "author": {"machineId": "myia-ai-01", "workspace": "CoursIA"},
        "content": dl.envelope_line(observation),
    }


def _spec(nom: str, ledger: str = dl.ISSUE_DEBT):
    """La spec d'un champ, lue dans le vocabulaire du module."""
    return dl.LEDGER_FIELD_SPECS[ledger][nom]


# --- l'horloge lue -----------------------------------------------------------


def test_un_horodatage_utc_est_lu():
    """Un horodatage UTC avec le suffixe `Z` est lu tel quel."""
    instant = parsing.parse_utc_timestamp("2026-12-01T10:00:00Z")
    assert instant == datetime(2026, 12, 1, 10, 0, 0, tzinfo=timezone.utc)


def test_les_microsecondes_sont_conservees():
    """La fraction de seconde fait partie de l'instant : elle decide de l'ordre."""
    assert parsing.parse_utc_timestamp("2026-12-01T10:00:00.250000Z").microsecond == 250000


@pytest.mark.parametrize(
    "brut,raison",
    [
        ("2026-12-01T10:00:00", "naive_timestamp"),
        ("2026-12-01T10:00:00+02:00", "non_utc_timestamp"),
        ("2026-12-01T10:00:00-0500", "non_utc_timestamp"),
        ("", "invalid_timestamp"), ("   ", "invalid_timestamp"),
        ("hier", "invalid_timestamp"), (42, "invalid_timestamp"),
        (None, "invalid_timestamp"),
    ],
)
def test_un_horodatage_refuse(brut, raison):
    """Un horodatage sans suffixe UTC ou d'un autre fuseau est refuse, avec son motif."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.parse_utc_timestamp(brut)
    assert excinfo.value.reason == raison


def test_un_instant_est_rendu_en_utc():
    """Un instant aware est rendu en UTC, avec le suffixe `Z`."""
    instant = datetime(2026, 12, 1, 10, 0, 0, tzinfo=timezone.utc)
    assert parsing.format_utc(instant) == "2026-12-01T10:00:00Z"
    assert parsing.format_utc(instant.replace(microsecond=250000)) == (
        "2026-12-01T10:00:00.250000Z"
    )


def test_un_horodatage_naif_est_refuse_a_la_lecture_d_un_champ():
    """Un champ horodate suit les memes regles que l'observation."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.normalize_field_value(
            _spec("started_at", dl.GPU_RESERVATION), "2026-12-01T09:00:00", {}
        )
    assert excinfo.value.reason == "naive_timestamp"


# --- la forme canonique -----------------------------------------------------


def test_le_json_canonique_est_trie_et_compact():
    """Le JSON canonique est trie, compact, et ne fuit pas les accents."""
    assert parsing.canonical_json({"b": 1, "a": "e\u0300"}) == '{"a":"e\u0300","b":1}'


def test_l_empreinte_est_stable_et_exclut_le_transport():
    """L'identifiant est derive du CONTENU : ni lui-meme ni le message n'en font partie."""
    observation = dl.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    autre = dict(observation, message_id="msg-42", observation_id="obs-abcdef0123456789")
    assert parsing.observation_id_for(observation) == parsing.observation_id_for(autre)
    assert parsing.observation_id_for(observation).startswith("obs-")
    assert len(parsing.observation_id_for(observation)) == len("obs-") + 16


def test_l_enveloppe_vient_de_l_observation():
    """L'enveloppe est la forme canonique de l'observation, prefixee de `[OBS]`."""
    observation = dl.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    ligne = parsing.envelope_line(observation)
    assert ligne.startswith(dl.ENVELOPE_PREFIX + " ")
    assert parsing.parse_envelope(ligne) == observation


def test_l_enveloppe_se_lit_sans_its_prefixe():
    """Le prefixe est tolere a la lecture : le transport peut le perdre."""
    observation = dl.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    sans = parsing.envelope_line(observation)[len(dl.ENVELOPE_PREFIX) :].strip()
    assert parsing.parse_envelope(sans) == observation


@pytest.mark.parametrize(
    "brut",
    ["", "   ", "pas du json", "[OBS] [1, 2]", 42, None])
def test_une_enveloppe_illisible_est_refusee(brut):
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.parse_envelope(brut)
    assert excinfo.value.reason == "unparsable_envelope"


@pytest.mark.parametrize(
    "contenu,attendu",
    [
        ("note humaine", False), ("[OBS] {\"schema\": \"x\"}", True),
        ("{\"schema\": \"x\"}", True), ({"schema": "x"}, True),
        (42, False), (None, False),
    ],
)
def test_la_prose_de_tableau_de_bord_n_est_pas_une_observation(contenu, attendu):
    """La prose du dashboard n'est pas une observation malformee : la compter comme un refus"""
    assert parsing.looks_like_observation(contenu) is attendu


# --- le nom canonique d'une machine -----------------------------------------


@pytest.mark.parametrize(
    "brut",
    ["ai-01", "AI-01", " ai-01 ", "Ai-01", "myia-ai-01", "po-2023"],
)
def test_le_nom_canonique_resout_un_alias(brut):
    """Un alias de machine est resolu : l'identite d'une ligne ne depend pas de l'orthographe."""
    canonique = parsing.canonical_machine(brut)
    assert canonique in dl.FLEET_MACHINES
    assert canonique == parsing.canonical_machine(canonique)


@pytest.mark.parametrize("brut", ["gpu-box-99", ""])
def test_une_machine_hors_du_roster_est_refusee(brut):
    """Une machine hors du roster est une faute de frappe : elle est refusee, roster cite."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.canonical_machine(brut)
    assert excinfo.value.reason == "entity_mismatch"
    assert "myia-ai-01" in excinfo.value.detail


@pytest.mark.parametrize("brut", [42, None])
def test_un_nom_de_machine_qui_n_est_pas_une_chaine_est_refuse(brut):
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.canonical_machine(brut)
    assert excinfo.value.reason == "entity_mismatch"
    assert "is not a machine name" in excinfo.value.detail


# --- la validation d'une entite ----------------------------------------------


def test_une_entite_issue_est_validee():
    entite = parsing._validate_entity(
        {"repo": "jsboige/CoursIA", "issue": 26364}, dl.ISSUE_DEBT
    )
    assert entite == {"repo": "jsboige/CoursIA", "issue": 26364}


@pytest.mark.parametrize(
    "entite",
    [
        {"repo": "jsboige/CoursIA", "issue": 1, "pr": 2},
        {"repo": "jsboige/CoursIA"},
        {"repo": "jsboige/CoursIA", "issue": 0},
        {"repo": "jsboige/CoursIA", "issue": True},
        {"repo": "jsboige", "issue": 1},
        {"repo": "jsboige/CoursIA", "issue": "1"}, "pas une entite",
    ],
)
def test_une_entite_issue_invalide_est_refusee(entite):
    """Une cle inconnue, une cle manquante, un numero faux : l'entite est refusee."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing._validate_entity(entite, dl.ISSUE_DEBT)
    assert excinfo.value.reason == "entity_mismatch"


def test_une_entite_gpu_canonise_la_machine():
    entite = parsing._validate_entity(
        {"machine": "ai-01", "gpu_index": 2}, dl.GPU_RESERVATION
    )
    assert entite == {"machine": "myia-ai-01", "gpu_index": 2}


@pytest.mark.parametrize(
    "entite",
    [
        {"machine": "ai-01", "gpu_index": -1},
        {"machine": "ai-01", "gpu_index": True},
        {"machine": "gpu box", "gpu_index": 1}, {"machine": "ai-01"},
    ],
)
def test_une_entite_gpu_invalide_est_refusee(entite):
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing._validate_entity(entite, dl.GPU_RESERVATION)
    assert excinfo.value.reason == "entity_mismatch"


def test_la_cle_de_ligne_ne_depend_pas_de_l_orthographe():
    """La cle de ligne est l'ENTITE : `owner/repo#N` ou `<machine>#gpu<n>`."""
    assert parsing.entity_key({"repo": "jsboige/CoursIA", "issue": 26364}) == (
        "jsboige/CoursIA#26364"
    )
    assert parsing.entity_key({"machine": "myia-ai-01", "gpu_index": 2}) == (
        "myia-ai-01#gpu2"
    )


def test_une_evidence_de_pull_request_prouve_que_l_entite_est_une_pr():
    """Une evidence qui cite `/pull/<N>` pour le N de l'entite prouve que c'est une PR."""
    entite = parsing._validate_entity(
        {"repo": "jsboige/CoursIA", "issue": 17956}, dl.ISSUE_DEBT
    )
    assert parsing._entity_is_pr("https://github.com/jsboige/CoursIA/pull/17956", entite)
    assert not parsing._entity_is_pr("https://github.com/jsboige/CoursIA/pull/1", entite)
    assert not parsing._entity_is_pr("tableau de flotte", entite)


# --- la validation d'un champ ------------------------------------------------


def test_un_champ_enum_refuse_une_valeur_hors_liste():
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.normalize_field_value(_spec("state_class"), "ferme", {})
    assert excinfo.value.reason == "invalid_field_value"
    assert "open-actionable" in excinfo.value.detail


def test_un_champ_entier_refuse_un_booleen():
    """Un booleen est un entier en Python, mais pas dans le registre."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.normalize_field_value(_spec("remaining_atomic_prs"), True, {})
    assert excinfo.value.reason == "invalid_field_value"


def test_un_champ_heures_arrondit_a_trois_decimales():
    assert parsing.normalize_field_value(_spec("eat_hours"), 1.23456, {}) == 1.235


def test_un_champ_texte_est_reduit_a_ses_espaces_pertinents():
    valeur = parsing.normalize_field_value(
        _spec("workload", dl.GPU_RESERVATION), "  un   entrainement  ", {}
    )
    assert valeur == "un entrainement"


def test_un_champ_lane_exige_un_nom_de_lane():
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.normalize_field_value(
            _spec("holder", dl.GPU_RESERVATION), "pas une lane", {}
        )
    assert excinfo.value.reason == "invalid_field_value"
    valeur = parsing.normalize_field_value(
        _spec("holder", dl.GPU_RESERVATION), " myia-ai-01:CoursIA ", {}
    )
    assert valeur == "myia-ai-01:CoursIA"


def test_un_champ_reference_issue_exige_la_forme_attendue():
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.normalize_field_value(
            _spec("issue", dl.GPU_RESERVATION), "jsboige/CoursIA", {}
        )
    assert excinfo.value.reason == "invalid_field_value"


def test_les_dependances_sont_normalisees():
    entite = {"repo": "jsboige/CoursIA", "issue": 1}
    valeur = parsing.normalize_field_value(
        _spec("dependencies"), [42, {"kind": "pr", "number": 7}], entite
    )
    assert valeur == [
        {"kind": "issue", "repo": "jsboige/CoursIA", "number": 42, "note": None},
        {"kind": "pr", "repo": "jsboige/CoursIA", "number": 7, "note": None},
    ]


def test_une_dependance_externe_ne_porte_pas_de_numero():
    entite = {"repo": "jsboige/CoursIA", "issue": 1}
    valeur = parsing.normalize_field_value(
        _spec("dependencies"), [{"kind": "external", "repo": "autre/projet"}], entite
    )
    assert valeur[0]["number"] is None


def test_un_suivi_sans_motif_est_refuse():
    """Une renonciation sans motif est une perte inexpliquee : elle est refusee."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.normalize_field_value(_spec("followup"), {"kind": "waiver"}, {})
    assert excinfo.value.reason == "invalid_field_value"


def test_un_suivi_issue_est_normalise():
    valeur = parsing.normalize_field_value(
        _spec("followup"),
        {"kind": "issue", "repo": " jsboige/CoursIA ", "number": 12},
        {},
    )
    assert valeur == {"kind": "issue", "repo": "jsboige/CoursIA", "number": 12}


# --- la lecture d'une observation --------------------------------------------


def test_une_observation_valide_est_lue():
    """Une observation complete est lue, et son identifiant est derive de son contenu."""
    observation = parsing.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    assert observation["schema"] == dl.OBSERVATION_SCHEMA
    assert observation["ledger"] == dl.ISSUE_DEBT
    assert observation["observed_at"] == "2026-12-01T10:00:00Z"
    assert observation["observation_id"].startswith("obs-")
    assert observation["fields"]["eat_hours"] == 1.5


@pytest.mark.parametrize(
    "champs,raison",
    [
        ({"typo": 1}, "unknown_key"),
        ({"schema": "debt-ledger-observation/v2"}, "unsupported_schema_version"),
        ({"actor": ""}, "missing_actor"), ({"evidence": "  "}, "missing_evidence"),
        ({"confidence": "sure"}, "invalid_confidence"),
        ({"fields": {}}, "invalid_record"), ({"fields": "x"}, "invalid_record"),
        ({"head_transition": "oui"}, "invalid_record"),
        ({"fields": {"state_class": "open-actionable", "typo": 1}}, "unknown_field"),
    ],
)
def test_une_observation_invalide_est_refusee(champs, raison):
    """Chaque defaut d'une observation a son motif : cle, schema, acteur, preuve, champs."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.parse_observation(_observation_issue(**champs), dl.ISSUE_DEBT)
    assert excinfo.value.reason == raison


def test_un_registre_different_est_refuse():
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.parse_observation(_observation_issue(), dl.GPU_RESERVATION)
    assert excinfo.value.reason == "ledger_mismatch"


def test_une_observation_qui_n_est_pas_un_objet_est_refusee():
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.parse_observation("pas une observation", dl.ISSUE_DEBT)
    assert excinfo.value.reason == "invalid_record"


def test_les_defauts_complètent_les_champs_absents():
    """Les defauts sont ce que le message porte hors de l'enveloppe."""
    observation = parsing.parse_observation(
        {
            "schema": dl.OBSERVATION_SCHEMA, "ledger": dl.ISSUE_DEBT,
            "entity": {"repo": "jsboige/CoursIA", "issue": 1},
            "fields": {"state_class": "open-actionable"},
        },
        dl.ISSUE_DEBT,
        defaults={
            "actor": "myia-ai-01:CoursIA", "observed_at": "2026-12-01T10:00:00Z",
            "message_id": "msg-7", "evidence": "journal du dashboard",
        },
    )
    assert observation["actor"] == "myia-ai-01:CoursIA"
    assert observation["observed_at"] == "2026-12-01T10:00:00Z"
    assert observation["message_id"] == "msg-7"
    assert observation["evidence"] == "journal du dashboard"


def test_un_identifiant_manuscrit_est_recle_et_consigne():
    """Un identifiant qui ne pretend pas etre une empreinte est RE-CLE, et c'est consigne."""
    avertissements: list[str] = []
    observation = parsing.parse_observation(
        _observation_issue(observation_id="obs-manuscrit0000001"),
        dl.ISSUE_DEBT,
        warnings=avertissements,
    )
    assert observation["observation_id"].startswith("obs-")
    assert observation["observation_id"] != "obs-manuscrit0000001"
    assert len(avertissements) == 1
    assert "observation_id_rekeyed" in avertissements[0]


def test_une_empreinte_bien_formee_mais_fausse_est_refusee():
    """Une empreinte bien formee qui ne correspond pas au contenu est refusee."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.parse_observation(
            _observation_issue(observation_id="obs-0000000000000000"), dl.ISSUE_DEBT
        )
    assert excinfo.value.reason == "observation_id_mismatch"


def test_l_empreinte_avant_canonicalisation_est_acceptee():
    """Une observation posee AVANT la canonicalisation du nom de machine
    (#21580) porte l'empreinte de son entite BRUTE : ce n'est pas un
    journal falsifie, c'est la meme observation, re-clée. Le canonicaliseur
    injecte reproduit cette empreinte d'avant.
    """
    brut = lambda raw: raw.strip().lower()
    avant = parsing.parse_observation(
        _observation_gpu(machine="ai-01"), dl.GPU_RESERVATION, canonicaliser=brut
    )
    apres = parsing.parse_observation(
        _observation_gpu(machine="ai-01", observation_id=avant["observation_id"]),
        dl.GPU_RESERVATION,
    )
    assert apres["entity"] == {"machine": "myia-ai-01", "gpu_index": 1}
    assert apres["observation_id"] != avant["observation_id"]


def test_une_entite_qui_est_une_pr_est_refusee():
    """Le registre de dette ne porte pas l'etat d'une PR : il est refuse."""
    with pytest.raises(dl.ObservationError) as excinfo:
        parsing.parse_observation(
            _observation_issue(
                evidence="https://github.com/jsboige/CoursIA/pull/26364"
            ),
            dl.ISSUE_DEBT,
        )
    assert excinfo.value.reason == "entity_is_pr"


# --- l'enregistrement --------------------------------------------------------


def test_un_enregistrement_porte_les_provenances_de_son_observation():
    """L'enregistrement porte l'entite, la cle, l'acteur, l'instant et la provenance."""
    observation = parsing.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    enregistrement = parsing.record_from_observation(observation, "journal:test")
    assert enregistrement.key == "jsboige/CoursIA#26364"
    assert enregistrement.source == "journal:test"
    assert enregistrement.observed_at == datetime(2026, 12, 1, 10, 0, tzinfo=timezone.utc)
    assert enregistrement.observation_id == observation["observation_id"]
    assert enregistrement.sort_key() == (
        enregistrement.observed_at, enregistrement.actor, enregistrement.observation_id
    )


# --- la lecture d'un export de journal ---------------------------------------


def test_un_export_complet_est_lu():
    """Un export qui declare sa fenetre est lu : la fenetre, les enregistrements, aucun refus."""
    observation = parsing.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    export = _export(_message(observation))
    fenetre, enregistrements, refus = parsing.parse_journal_export(export, dl.ISSUE_DEBT)
    assert fenetre["kind"] == "full"
    assert fenetre["messages"] == 1
    assert fenetre["ignored"] == 0
    assert refus == []
    assert len(enregistrements) == 1
    assert enregistrements[0].key == "jsboige/CoursIA#26364"


def test_un_export_sans_schema_est_lu_meme_ainsi():
    """Un export qui ne declare pas son schema est lu ; sa fenetre non declaree est une queue."""
    observation = parsing.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    export = {"messages": [_message(observation)]}
    fenetre, enregistrements, refus = parsing.parse_journal_export(export, dl.ISSUE_DEBT)
    assert fenetre["kind"] == "incremental"
    assert len(enregistrements) == 1
    assert refus == []


@pytest.mark.parametrize(
    "enveloppe,raison",
    [
        ({"schema": "debt-ledger-journal-export/v2"}, "UNSUPPORTED_EXPORT_SCHEMA"),
        ({"ledger": dl.GPU_RESERVATION}, "EXPORT_LEDGER_MISMATCH"),
        ({"format": "yaml"}, "UNSUPPORTED_EXPORT_FORMAT"),
        ({"window": {"kind": "partiel"}}, "UNSUPPORTED_WINDOW_KIND"),
        ({"window": {"kind": "full", "archives": [1, 2]}}, "UNSUPPORTED_WINDOW_KIND"),
    ],
)
def test_un_export_invalide_est_refuse(enveloppe, raison):
    with pytest.raises(dl.LedgerError) as excinfo:
        parsing.parse_journal_export(_export(**enveloppe), dl.ISSUE_DEBT)
    assert excinfo.value.reason == raison


def test_un_export_sans_journal_est_refuse():
    with pytest.raises(dl.LedgerError) as excinfo:
        parsing.parse_journal_export({"schema": dl.EXPORT_SCHEMA}, dl.ISSUE_DEBT)
    assert excinfo.value.reason == "UNSUPPORTED_EXPORT_SHAPE"


def test_le_journal_est_trouve_sous_son_enveloppe():
    """Une lecture RooSync niche le journal sous `data.intercom` : l'adaptateur le TROUVE."""
    observation = parsing.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    export = {"data": {"intercom": {"messages": [_message(observation)]}}}
    fenetre, enregistrements, refus = parsing.parse_journal_export(export, dl.ISSUE_DEBT)
    assert fenetre["path"] == "data.intercom.messages"
    assert len(enregistrements) == 1
    assert refus == []


def test_la_prose_du_dashboard_est_ignoree_et_comptee():
    """La prose est IGNOREE et COMPTEE, pas refusee."""
    observation = parsing.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    prose = {"id": "msg-2", "content": "etat de la machine ai-01 : tout va bien"}
    export = _export(_message(observation), prose)
    fenetre, enregistrements, refus = parsing.parse_journal_export(export, dl.ISSUE_DEBT)
    assert fenetre["ignored"] == 1
    assert len(enregistrements) == 1
    assert refus == []


@pytest.mark.parametrize(
    "message,raison",
    [
        ("juste du texte", "invalid_record"),
        ({"id": "msg-2"}, "unparsable_envelope"),
        (
            {"id": "msg-2", "createdAt": "2026-12-01T10:00:00Z",
             "author": {"machineId": "myia-ai-01", "workspace": "CoursIA"},
             "content": "[OBS] {\"schema\": \"autre\"}"},
            "unsupported_schema_version",
        ),
    ],
)
def test_un_message_defectueux_est_refuse(message, raison):
    """Un message mal forme est refuse, et son motif est cite."""
    export = _export(message)
    _fenetre, enregistrements, refus = parsing.parse_journal_export(export, dl.ISSUE_DEBT)
    assert len(enregistrements) == 0
    assert len(refus) == 1
    assert refus[0]["reason"] == raison


def test_l_auteur_d_un_message_est_normalise():
    """Un auteur RooSync est un OBJET : sa cle de machine est `machineId`."""
    observation = parsing.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    export = _export(_message(observation))
    _fenetre, enregistrements, _refus = parsing.parse_journal_export(export, dl.ISSUE_DEBT)
    assert enregistrements[0].actor == "myia-ai-01:CoursIA"


def test_une_enveloppe_sans_acteur_est_refusee():
    """Une enveloppe qui ne porte pas d'acteur n'est pas signee : elle est refusee."""
    lue = dl.parse_observation(_observation_issue(), dl.ISSUE_DEBT)
    sans_acteur = {cle: valeur for cle, valeur in lue.items() if cle != "actor"}
    export = _export({"id": "msg-2", "createdAt": "2026-12-01T10:00:00Z",
                      "content": dl.ENVELOPE_PREFIX + " " + dl.canonical_json(sans_acteur)})
    _fenetre, enregistrements, refus = parsing.parse_journal_export(export, dl.ISSUE_DEBT)
    assert len(enregistrements) == 0
    assert refus[0]["reason"] == "missing_actor"


def test_le_canonicaliseur_injecte_atteint_la_lecture_du_journal():
    """Le canonicaliseur de machine traverse l'export : il vaut pour toute la lecture."""
    brut = lambda raw: raw.strip().lower()
    observation = parsing.parse_observation(
        _observation_gpu(machine="ai-01"), dl.GPU_RESERVATION, canonicaliser=brut
    )
    export = _export(_message(observation), ledger=dl.GPU_RESERVATION)
    _f, enregistrements, refus = parsing.parse_journal_export(
        export, dl.GPU_RESERVATION, canonicaliser=brut
    )
    assert refus == []
    assert len(enregistrements) == 1


# --- la purete du module -----------------------------------------------------

#: Les modules interdits : ni reseau, ni disque, ni horloge, ni shell.
INTERDITS_IMPORT = (
    "os", "subprocess", "socket", "requests", "urllib.request", "pathlib",
    "time", "shutil", "tempfile", "http.client", "ssl", "importlib", "ctypes",
)

#: Les appels interdits : ni lecture, ni ecriture, ni horloge, ni sortie.
#: Le nom estCompare en entier : `re.compile` n'est pas le `compile` de
#: Python, et le module a le droit de compiler une REGLE.
INTERDITS_APPEL = (
    "open", "eval", "exec", "compile", "__import__", "now", "utcnow", "today",
    "time", "monotonic", "perf_counter", "sleep", "getenv", "environ", "system",
    "popen", "exit",
)


def _imports(source: str) -> list:
    """Les modules importes, lus par AST : la frontiere se voit sur le code."""
    trouves: list = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Import):
            trouves.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            trouves.append(node.module or "")
    return trouves


def _appels(source: str) -> list:
    """Les fonctions appelees, lues par AST -- NOM COMPLET (`re.compile` n'est pas `compile`)."""
    trouves: list = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Call):
            trouves.append(ast.unparse(node.func))
    return trouves


def test_le_module_ne_parle_a_personne():
    """Le module ne fait AUCUN appel exterieur : ni reseau, ni disque, ni horloge, ni journal."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    imports, appels = _imports(source), _appels(source)
    for interdit in INTERDITS_IMPORT:
        assert interdit not in imports, interdit
    for interdit in INTERDITS_APPEL:
        assert interdit not in appels, interdit
    assert "sys.exit(" not in source


def test_le_temoin_negatif_voit_un_hote_de_trop():
    """Le detecteur doit VOIR un hote de trop : sinon il ne prouve rien."""
    temoin = "import subprocess" + chr(10) + "import socket" + chr(10)
    temoin += "open('x')" + chr(10) + "now()" + chr(10) + "compile('x')" + chr(10)
    assert "subprocess" in _imports(temoin)
    assert "socket" in _imports(temoin)
    assert "open" in _appels(temoin)
    assert "now" in _appels(temoin)
    assert "compile" in _appels(temoin)


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne peut pas importer l'organe : l'organe l'importe, lui."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    for import_ in _imports(source):
        assert not import_.startswith("debt_ledger"), import_


def test_l_organe_delegue_la_lecture_au_module():
    """L'organe ne peut pas redevenir le lecteur : il appelle le module."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import debt_ledger_parsing as parsing" in source
    for appel in ("parsing.parse_observation(", "parsing.parse_journal_export("):
        assert appel in source, appel


def test_l_organe_ne_recoit_pas_la_lecture_en_dur():
    """L'organe garde la COUTURE (le nom et l'injection), pas le code."""
    source = ORGAN_PATH.read_text(encoding="utf-8")
    for depart in ("def normalize_field_value(", "def _validate_entity(",
                    "def _validate_dependencies(", "def parse_envelope(",
                    "def looks_like_observation(", "def canonical_machine(",
                    "def observation_id_for(", "def record_from_observation("):
        assert depart not in source, depart



def test_le_module_est_a_la_hauteur_de_son_plafond():
    """Le module porte son PROPRE plafond : il doit etre MESURE, pas declare."""
    plafond = json.loads(PLAFOND_PATH.read_text(encoding="utf-8"))
    mesure = len(MODULE_PATH.read_text(encoding="utf-8").splitlines())
    assert plafond["lines"] == mesure
    assert plafond["path"] == "scripts/coordination/ledger/debt_ledger_parsing.py"


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
