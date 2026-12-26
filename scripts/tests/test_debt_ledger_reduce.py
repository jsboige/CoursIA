#!/usr/bin/env python3
"""Le coeur pur de la REDUCTION du registre (`debt_ledger_reduce`).

Ce fichier porte deux temoins :

* les TESTS DES FONCTIONS PURES -- chaque decision de la reduction est
  appelee sur des donnees enregistrees : ni disque, ni reseau, ni horloge,
  ni journal. Les entrees sont REALES (des observations construites par
  l'organe lui-meme), pas des chaines de remplissage ;
* le TEMOIN DE PURETE -- un test lit l'ARBRE SYNTAXTIQUE du module et
  verifie qu'il n'appelle personne : ni `subprocess`, ni `os`, ni `open`,
  ni horloge.

Le contrat de la COMMANDE n'est pas verifie ici : il l'est par les tests de
`scripts/tests/test_debt_ledger.py` (reduction de bout en bout) et par le
harnais d'equivalence de la tranche, qui compare l'organe d'AVANT et
l'organe d'APRES sur des scenarios reels.
"""
from __future__ import annotations

import ast
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination" / "ledger"))

import debt_ledger as dl  # noqa: E402
import debt_ledger_reduce as reduce  # noqa: E402

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "coordination" / "ledger" / "debt_ledger_reduce.py"
ORGAN_PATH = HERE.parent / "coordination" / "ledger" / "debt_ledger.py"


# --- les entrees REELLES -----------------------------------------------------


def _observation_issue(*, issue: int = 26364, observed_at: str = "2026-12-01T10:00:00Z") -> dict:
    """Une observation issue-debt valide, construite par l'organe lui-meme."""
    return dl.parse_observation(
        {
            "schema": dl.OBSERVATION_SCHEMA,
            "ledger": dl.ISSUE_DEBT,
            "actor": "myia-ai-01:CoursIA",
            "observed_at": observed_at,
            "confidence": "high",
            "evidence": "tableau de flotte issue-debt",
            "entity": {"repo": "jsboige/CoursIA", "issue": issue},
            "fields": {
                "state_class": "open-actionable",
                "closeability": "closeable-now",
                "remaining_atomic_prs": 2,
                "eat_hours": 1.5,
            },
        },
        dl.ISSUE_DEBT,
    )


def _enregistrements(*observations: dict) -> list:
    """Les enregistrements de l'organe, tels qu'il les lit du journal."""
    return [dl.record_from_observation(observation, "journal:test") for observation in observations]


def _instant(texte: str) -> datetime:
    """Un instant UTC, lu par le parseur de l'organe."""
    return dl.parse_utc_timestamp(texte)


# --- les refus : ce qui interdit de reduire --------------------------------


def test_un_registre_inconnu_est_refuse_et_nomme():
    """Le registre inconnu est refuse, et son nom est cite."""
    refusal = reduce.unknown_ledger("registre-fantome", dl.LEDGERS)
    assert refusal is not None
    assert refusal.reason == "UNKNOWN_LEDGER"
    assert refusal.detail == (
        "'registre-fantome' not in issue-debt/gpu-reservation"
    )


def test_un_registre_connu_ne_refuse_rien():
    assert reduce.unknown_ledger(dl.ISSUE_DEBT, dl.LEDGERS) is None
    assert reduce.unknown_ledger(dl.GPU_RESERVATION, dl.LEDGERS) is None


def test_le_checkpoint_d_un_autre_registre_est_refuse():
    """Un checkpoint d'un autre registre est refuse, et les deux noms sont cites."""
    refusal = reduce.checkpoint_ledger_mismatch(
        {"ledger": dl.GPU_RESERVATION}, dl.ISSUE_DEBT
    )
    assert refusal is not None
    assert refusal.reason == "CHECKPOINT_LEDGER_MISMATCH"
    assert refusal.detail == (
        "prior snapshot ledger='gpu-reservation' but target is 'issue-debt'"
    )


def test_un_checkpoint_sans_registre_declare_passe():
    """Un checkpoint qui ne declare pas son registre n'est pas refuse."""
    assert reduce.checkpoint_ledger_mismatch({"schema": "x"}, dl.ISSUE_DEBT) is None


def test_absent_de_checkpoint_passe():
    assert reduce.checkpoint_ledger_mismatch(None, dl.ISSUE_DEBT) is None


def test_une_fenetre_incrementale_sans_checkpoint_est_refusee():
    """Fail-CLOSED : une queue de journal ne reconstruit pas l'etat."""
    refusal = reduce.missing_checkpoint("incremental", False)
    assert refusal is not None
    assert refusal.reason == "MISSING_CHECKPOINT"
    assert refusal.detail == (
        "an incremental window does not carry the whole journal: the prior "
        "snapshot is mandatory (pass --snapshot, or --window-full if the "
        "export really is complete)"
    )


def test_une_fenetre_pleine_sans_checkpoint_passe():
    """Un export complet se suffit a lui-meme."""
    assert reduce.missing_checkpoint("full", False) is None


def test_une_fenetre_incrementale_avec_checkpoint_passe():
    assert reduce.missing_checkpoint("incremental", True) is None


# --- la configuration : les defauts, recouverts par la config lue ----------


def test_sans_config_les_defauts_restent():
    """Sans config lue, la configuration effective est celle des defauts."""
    assert reduce.resolve_config(dl.DEFAULT_CONFIG, None) == dl.DEFAULT_CONFIG


def test_la_config_recouvre_les_defauts():
    """Une cle presente dans la config remplace la valeur par defaut."""
    resolue = reduce.resolve_config(dl.DEFAULT_CONFIG, {"status_max_rows": 3})
    assert resolue["status_max_rows"] == 3
    assert resolue["history_max_entries_per_field"] == 25


def test_le_bloc_ledgers_est_fuse_et_non_remplace():
    """Une config qui ne declare qu'un registre n'efface pas l'autre."""
    resolue = reduce.resolve_config(
        dl.DEFAULT_CONFIG,
        {"ledgers": {dl.ISSUE_DEBT: {"workspace": "Atelier"}}},
    )
    assert resolue["ledgers"][dl.ISSUE_DEBT]["workspace"] == "Atelier"
    assert (
        resolue["ledgers"][dl.GPU_RESERVATION]["workspace"]
        == dl.LEDGER_WORKSPACES[dl.GPU_RESERVATION]
    )


def test_une_config_sans_bloc_ledgers_laisse_les_defauts():
    resolue = reduce.resolve_config(dl.DEFAULT_CONFIG, {"status_max_rows": 1})
    assert resolue["ledgers"] == dl.DEFAULT_CONFIG["ledgers"]


def test_la_configuration_resolue_ne_modifie_pas_les_defauts():
    """Les defauts sont copies, jamais mutes par la lecture de la config."""
    avant = dict(dl.DEFAULT_CONFIG)
    reduce.resolve_config(dl.DEFAULT_CONFIG, {"status_max_rows": 99})
    assert dl.DEFAULT_CONFIG == avant


# --- ce que le checkpoint apporte deja --------------------------------------


def test_les_faits_du_checkpoint_sont_lus():
    """Le checkpoint dit ce qui a ete consomme et jusqu'ou il a vu le journal."""
    faits = reduce.checkpoint_facts(
        {
            "events": {
                "consumed_total": 7,
                "observation_ids_recent": ["obs-un", "obs-deux"],
                "newest_observed_at": "2026-12-01T10:00:00Z",
            }
        }
    )
    assert faits.consumed_total == 7
    assert faits.observation_ids_recent == ["obs-un", "obs-deux"]
    assert faits.newest_observed_at == "2026-12-01T10:00:00Z"


def test_un_checkpoint_vide_ne_donne_aucun_fait():
    faits = reduce.checkpoint_facts({})
    assert faits.consumed_total == 0
    assert faits.observation_ids_recent == []
    assert faits.newest_observed_at is None


def test_le_total_consomme_est_un_entier():
    """Un compteur porte comme du texte est un compteur."""
    faits = reduce.checkpoint_facts({"events": {"consumed_total": "12"}})
    assert faits.consumed_total == 12


# --- l'ordre et le regroupement ---------------------------------------------


def test_le_regroupement_conserve_l_ordre_de_lecture():
    """Deux observations d'une meme ligne se disputent sur leur horodatage."""
    enregistrements = _enregistrements(
        _observation_issue(issue=1),
        _observation_issue(issue=2),
        _observation_issue(issue=1, observed_at="2026-12-02T10:00:00Z"),
    )
    groupes = reduce.group_by_key(enregistrements)
    assert sorted(groupes) == ["jsboige/CoursIA#1", "jsboige/CoursIA#2"]
    assert len(groupes["jsboige/CoursIA#1"]) == 2
    assert groupes["jsboige/CoursIA#1"][0].observed_at < groupes["jsboige/CoursIA#1"][1].observed_at


def test_l_ordre_des_lignes_est_par_cle():
    """Deux reductions du meme etat produisent le meme fichier."""
    assert reduce.fold_order(["b", "a", "c"]) == ["a", "b", "c"]
    assert reduce.fold_order([]) == []


def test_la_plus_recente_observation_date_la_ligne():
    """C'est l'observation la plus recente qui date la ligne."""
    enregistrements = _enregistrements(
        _observation_issue(observed_at="2026-12-01T10:00:00Z"),
        _observation_issue(observed_at="2026-12-05T10:00:00Z"),
    )
    groupes = reduce.group_by_key(enregistrements)
    dates = reduce.newest_by_key(groupes)
    assert dates["jsboige/CoursIA#26364"] == _instant("2026-12-05T10:00:00Z")


# --- le rejeu et la fenetre des identifiants --------------------------------


def test_le_rejeu_est_compte():
    """Une observation deja pliee qui revient est COMPTE, pas refusee."""
    enregistrements = _enregistrements(
        _observation_issue(),
        _observation_issue(issue=26400),
    )
    vus = [enregistrements[0].observation_id]
    assert reduce.replayed_observations(enregistrements, vus) == 1


def test_une_observation_inconnue_n_est_pas_un_rejeu():
    enregistrements = _enregistrements(_observation_issue())
    assert reduce.replayed_observations(enregistrements, ["obs-inexistant"]) == 0


def test_la_fenetre_des_identifiants_deduplique_et_garde_l_ordre():
    """Le journal passe devant le checkpoint, et rien n'est compte deux fois."""
    assert reduce.recent_observation_ids(
        ["obs-b", "obs-a"], ["obs-a", "obs-c"], 10
    ) == ["obs-b", "obs-a", "obs-c"]


def test_la_fenetre_des_identifiants_est_bornee():
    assert reduce.recent_observation_ids(["obs-a", "obs-b"], [], 1) == ["obs-a"]
    assert reduce.recent_observation_ids(["obs-a", "obs-b"], [], 0) == []


def test_le_message_le_plus_recent_est_nomme():
    """Le message nomme est celui de l'observation la plus recente."""
    enregistrement = dl.record_from_observation(
        _observation_issue(), "journal:test"
    )
    enregistrement.message_id = "m-1"
    assert reduce.newest_message_id([enregistrement]) == "m-1"


def test_aucun_message_identifie_ne_nomme_rien():
    assert reduce.newest_message_id([]) is None
    enregistrement = dl.record_from_observation(_observation_issue(), "journal:test")
    enregistrement.message_id = None
    assert reduce.newest_message_id([enregistrement]) is None


# --- le contrat de fenetre : un export perime ne fait pas reculer l'etat ---


def test_un_export_plus_ancien_que_le_checkpoint_est_signale():
    """Un export perime est signale : il ne doit pas passer inapercu."""
    avertissements = reduce.checkpoint_ordering_warnings(
        previous_text="2026-12-01T10:00:00Z",
        previous_moment=_instant("2026-12-01T10:00:00Z"),
        export_moment=_instant("2026-11-01T10:00:00Z"),
        export_text="2026-11-01T10:00:00Z",
    )
    assert avertissements == [
        "export_older_than_checkpoint: newest event 2026-11-01T10:00:00Z "
        "is older than the folded checkpoint 2026-12-01T10:00:00Z; older "
        "observations lose on observed_at and cannot regress state"
    ]


def test_un_export_plus_recent_ne_signale_rien():
    """Un export plus recent que le checkpoint est le cas normal."""
    assert reduce.checkpoint_ordering_warnings(
        previous_text="2026-12-01T10:00:00Z",
        previous_moment=_instant("2026-12-01T10:00:00Z"),
        export_moment=_instant("2026-12-02T10:00:00Z"),
        export_text="2026-12-02T10:00:00Z",
    ) == []


def test_un_checkpoint_illisible_est_signale_puis_ignore():
    """Un horodatage illisible ne peut rien interdire : il est signale."""
    assert reduce.checkpoint_ordering_warnings(
        previous_text="2026-12-01T10:00:00",
        previous_moment=None,
        export_moment=_instant("2026-11-01T10:00:00Z"),
        export_text="2026-11-01T10:00:00Z",
    ) == ["checkpoint_newest_unreadable: ignored for ordering"]


def test_sans_export_le_contrat_de_fenetre_ne_parle_de_rien():
    """Sans export, il n'y a rien a comparer -- et rien a signaler."""
    assert reduce.checkpoint_ordering_warnings(
        previous_text="2026-12-01T10:00:00Z",
        previous_moment=_instant("2026-12-01T10:00:00Z"),
        export_moment=None,
        export_text=None,
    ) == []


def test_sans_checkpoint_le_contrat_de_fenetre_ne_parle_de_rien():
    assert reduce.checkpoint_ordering_warnings(
        previous_text=None,
        previous_moment=None,
        export_moment=_instant("2026-12-02T10:00:00Z"),
        export_text="2026-12-02T10:00:00Z",
    ) == []


# --- la peremption : une observation trop vieille ne parle plus ------------


def test_la_borne_de_peremption_compte_en_heures():
    borne = reduce.stale_before(_instant("2026-12-11T00:00:00Z"), 72)
    assert borne == _instant("2026-12-08T00:00:00Z")


def test_une_ligne_ancienne_est_perimee():
    lignes = [{"key": "jsboige/CoursIA#26364", "fields": {}}]
    marques = reduce.stale_rows(
        lignes,
        {"jsboige/CoursIA#26364": _instant("2026-12-01T00:00:00Z")},
        _instant("2026-12-08T00:00:00Z"),
    )
    assert marques[0]["stale"] is True


def test_une_ligne_recente_n_est_pas_perimee():
    lignes = [{"key": "jsboige/CoursIA#26364", "fields": {}}]
    marques = reduce.stale_rows(
        lignes,
        {"jsboige/CoursIA#26364": _instant("2026-12-10T00:00:00Z")},
        _instant("2026-12-08T00:00:00Z"),
    )
    assert marques[0]["stale"] is False


def test_le_marqueur_de_peremption_ajoute_une_cle_sans_toucher_les_autres():
    """La ligne d'origine n'est pas mutee : le marqueur est AJOUTE."""
    ligne = {"key": "jsboige/CoursIA#26364", "fields": {"eat_hours": 1.5}}
    marques = reduce.stale_rows(
        [ligne],
        {"jsboige/CoursIA#26364": _instant("2026-12-10T00:00:00Z")},
        _instant("2026-12-08T00:00:00Z"),
    )
    assert list(marques[0]) == ["key", "fields", "stale"]
    assert list(ligne) == ["key", "fields"]


# --- le digest d'etat -------------------------------------------------------


def test_le_digest_ne_porte_que_le_cle_les_champs_et_l_historique():
    """Le digest compare ce que l'etat AFFIRME, pas comment il y est parvenu."""
    lignes = [
        {
            "key": "jsboige/CoursIA#26364",
            "fields": {"eat_hours": 1.5},
            "historical": False,
            "provenance": {"eat_hours": {"actor": "myia-ai-01"}},
            "last_observed_at": "2026-12-01T10:00:00Z",
        }
    ]
    assert reduce.state_digest_payload(lignes) == [
        {
            "key": "jsboige/CoursIA#26364",
            "fields": {"eat_hours": 1.5},
            "historical": False,
        }
    ]


def test_le_digest_ignore_la_provenance_et_les_horodatages():
    """Meme etat, manieres differentes d'y etre : meme digest."""
    base = {"key": "k", "fields": {"eat_hours": 1.5}, "historical": False}
    autre = dict(base, provenance={"eat_hours": {"actor": "autre"}})
    assert reduce.state_digest_payload([base]) == reduce.state_digest_payload([autre])


# --- la forme publiee --------------------------------------------------------


def test_la_forme_du_checkpoint_publie():
    """Le checkpoint se relit d'un cycle a l'autre : sa forme fait contrat."""
    checkpoint = reduce.checkpoint_payload(
        schema=dl.CHECKPOINT_SCHEMA,
        ledger=dl.ISSUE_DEBT,
        folded_at="2026-12-11T00:00:00Z",
        window={"kind": "full", "archives": [], "messages": 2, "ignored": 1, "path": "data.intercom.messages"},
        events={"consumed_total": 2},
        folded={"baseline_rows": 0, "checkpoint_rows": 0, "journal_records": 2},
        state_digest="abc",
    )
    assert list(checkpoint) == [
        "schema",
        "ledger",
        "folded_at",
        "window",
        "events",
        "folded",
        "state_digest",
    ]
    assert checkpoint["window"] == {
        "kind": "full",
        "archives": [],
        "messages": 2,
        "ignored": 1,
        "path": "data.intercom.messages",
    }


def test_la_section_events_du_checkpoint_compte_ce_qui_est_consomme():
    """Le checkpoint dit ce que le journal a consomme, et ce qui a ete rejoue."""
    observations = _enregistrements(
        _observation_issue(),
        _observation_issue(issue=26400),
    )
    observations[0].message_id = "m-1"
    faits = reduce.checkpoint_facts(
        {"events": {"consumed_total": 5, "observation_ids_recent": [observations[0].observation_id]}}
    )
    events = reduce.checkpoint_events(
        observations,
        faits,
        newest_observed_at="2026-12-01T10:00:00Z",
        rejected=1,
        limit=200,
    )
    assert events["consumed_total"] == 7
    assert events["replayed"] == 1
    assert events["newest_message_id"] == "m-1"
    assert events["rejected"] == 1
    assert events["observation_ids_recent"][0] == observations[0].observation_id


def test_les_comptes_de_la_section_folded_sont_par_ligne():
    """Ce qui compte, c'est l'etat produit, pas le nombre de messages lus."""
    observations = _enregistrements(
        _observation_issue(),
        _observation_issue(observed_at="2026-12-02T10:00:00Z"),
    )
    assert reduce.folded_counts(observations, [], observations) == {
        "baseline_rows": 1,
        "checkpoint_rows": 0,
        "journal_records": 2,
    }


def test_la_forme_du_snapshot_publie():
    snapshot = reduce.snapshot_payload(
        schema=dl.SNAPSHOT_SCHEMA,
        ledger=dl.ISSUE_DEBT,
        workspace="CoursIA-issue-debt-ledger",
        generated_at="2026-12-11T00:00:00Z",
        counts={"total": 1},
        rows=[{"key": "k"}],
        rejections=[{"source": "message[0]", "reason": "invalid_record", "detail": "x"}],
        warnings=["un avertissement"],
        checkpoint={"schema": dl.CHECKPOINT_SCHEMA},
    )
    assert list(snapshot) == [
        "schema",
        "ledger",
        "workspace",
        "generated_at",
        "counts",
        "rows",
        "rejections",
        "warnings",
        "checkpoint",
    ]
    assert snapshot["warnings"] == ["un avertissement"]


def test_le_snapshot_publie_ne_mute_pas_ses_entrees():
    lignes = [{"key": "k"}]
    rejets = [{"source": "message[0]"}]
    snapshot = reduce.snapshot_payload(
        schema=dl.SNAPSHOT_SCHEMA,
        ledger=dl.ISSUE_DEBT,
        workspace="w",
        generated_at="2026-12-11T00:00:00Z",
        counts={},
        rows=lignes,
        rejections=rejets,
        warnings=[],
        checkpoint={},
    )
    snapshot["rows"][0]["ajout"] = 1
    snapshot["rejections"][0]["ajout"] = 1
    assert lignes == [{"key": "k"}]
    assert rejets == [{"source": "message[0]"}]


# --- le contrat de l'organe : la reduction publie la meme forme --------------


def _export(observations: list, *, kind: str = "full") -> dict:
    """Un export de journal, dans la forme du producteur."""
    return {
        "schema": dl.EXPORT_SCHEMA,
        "ledger": dl.ISSUE_DEBT,
        "window": {"kind": kind, "archives": []},
        "data": {
            "intercom": {
                "messages": [
                    {
                        "id": f"m-{index}",
                        "timestamp": observation["observed_at"],
                        "author": {"machineId": "myia-ai-01", "workspace": "CoursIA"},
                        "content": dl.envelope_line(observation),
                    }
                    for index, observation in enumerate(observations)
                ]
            }
        },
    }


def test_le_reduce_publie_un_snapshot_de_meme_forme():
    """Le snapshot publie garde ses cles, dans l'ordre historique."""
    resultat = dl.reduce_ledger(
        ledger=dl.ISSUE_DEBT,
        export=_export([_observation_issue()]),
        now=_instant("2026-12-11T00:00:00Z"),
    )
    assert list(resultat.snapshot) == [
        "schema",
        "ledger",
        "workspace",
        "generated_at",
        "counts",
        "rows",
        "rejections",
        "warnings",
        "checkpoint",
    ]
    assert resultat.snapshot["counts"]["total"] == 1
    assert resultat.snapshot["rows"][0]["key"] == "jsboige/CoursIA#26364"
    assert resultat.snapshot["checkpoint"]["events"]["consumed_total"] == 1
    assert resultat.snapshot["checkpoint"]["events"]["newest_message_id"] == "m-0"
    assert resultat.status_text.startswith("[LEDGER] issue-debt @ 2026-12-11T00:00:00Z")


def test_un_registre_inconnu_leve_le_refus_de_l_organe():
    """Le refus decide par le module est leve par l'organe, tel quel."""
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(ledger="registre-fantome")
    assert excinfo.value.reason == "UNKNOWN_LEDGER"
    assert excinfo.value.detail == "'registre-fantome' not in issue-debt/gpu-reservation"


def test_une_fenetre_incrementale_sans_checkpoint_leve_le_refus():
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(
            ledger=dl.ISSUE_DEBT,
            export=_export([_observation_issue()], kind="incremental"),
        )
    assert excinfo.value.reason == "MISSING_CHECKPOINT"


def test_un_checkpoint_d_un_autre_registre_leve_le_refus():
    with pytest.raises(dl.LedgerError) as excinfo:
        dl.reduce_ledger(
            ledger=dl.ISSUE_DEBT,
            prior_snapshot={"ledger": dl.GPU_RESERVATION},
        )
    assert excinfo.value.reason == "CHECKPOINT_LEDGER_MISMATCH"


# --- les temoins -------------------------------------------------------------


#: Les hotes interdits : un module pur ne parle a PERSONNE.
INTERDITS_IMPORT = (
    "os",
    "subprocess",
    "socket",
    "requests",
    "urllib.request",
    "pathlib",
    "time",
    "shutil",
    "tempfile",
    "http.client",
    "ssl",
    "importlib",
    "ctypes",
)


#: Les appels interdits : ni lecture, ni ecriture, ni horloge, ni sortie.
INTERDITS_APPEL = (
    "open",
    "eval",
    "exec",
    "compile",
    "__import__",
    "now",
    "utcnow",
    "today",
    "time",
    "monotonic",
    "perf_counter",
    "sleep",
    "getenv",
    "environ",
    "system",
    "popen",
    "exit",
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
    """Les fonctions appelees, lues par AST."""
    trouves: list = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name):
                trouves.append(func.id)
            elif isinstance(func, ast.Attribute):
                trouves.append(func.attr)
    return trouves


def test_le_module_ne_parle_a_personne():
    """Le module ne fait AUCUN appel exterieur : ni reseau, ni disque, ni
    horloge, ni journal.

    Le garde est sur la SOURCE (le module ne doit importer ni subprocess, ni
    os, ni une bibliotheque de reseau) ET sur les APPELS (ni open, ni
    now/utcnow) ; le temoin negatif verifie que le detecteur voit un second
    hote s'il y en a un.
    """
    source = MODULE_PATH.read_text(encoding="utf-8")
    for interdit in INTERDITS_IMPORT:
        assert interdit not in _imports(source), interdit
    for interdit in INTERDITS_APPEL:
        assert interdit not in _appels(source), interdit
    assert "sys.exit(" not in source


def test_le_temoin_negatif_voit_un_hote_de_trop():
    """Le detecteur doit VOIR un hote de trop : sinon il ne prouve rien."""
    temoin = "import subprocess" + chr(10) + "import socket" + chr(10)
    temoin += "open('x')" + chr(10) + "now()" + chr(10)
    assert "subprocess" in _imports(temoin)
    assert "socket" in _imports(temoin)
    assert "open" in _appels(temoin)
    assert "now" in _appels(temoin)


def test_le_module_ne_depend_pas_de_l_organe():
    """Le module ne peut pas importer l'organe : l'organe l'importe, lui."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    for import_ in _imports(source):
        assert not import_.startswith("debt_ledger"), import_


def test_l_organe_delegue_les_decisions_au_module():
    """L'organe ne peut pas redevenir le decideur : il appelle le module.

    Une decision reprise en dur dans l'organe quitte le module pur : le test
    echouerait sur la source, avant que la suite ne le dise.
    """
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import debt_ledger_reduce as reduce_decision" in source
    for appel in (
        "reduce_decision.unknown_ledger(",
        "reduce_decision.resolve_config(",
        "reduce_decision.checkpoint_ledger_mismatch(",
        "reduce_decision.missing_checkpoint(",
        "reduce_decision.checkpoint_facts(",
        "reduce_decision.checkpoint_ordering_warnings(",
        "reduce_decision.group_by_key(",
        "reduce_decision.fold_order(",
        "reduce_decision.newest_by_key(",
        "reduce_decision.stale_before(",
        "reduce_decision.stale_rows(",
        "reduce_decision.checkpoint_events(",
        "reduce_decision.folded_counts(",
        "reduce_decision.state_digest_payload(",
        "reduce_decision.checkpoint_payload(",
        "reduce_decision.snapshot_payload(",
    ):
        assert appel in source, appel


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
