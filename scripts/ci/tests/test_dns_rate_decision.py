"""La couche de DECISION du debit DNS, testee en pur (#26364, tranche T7).

`scripts/ci/dns_rate_decision.py` porte la decision du debit UDP des
conteneurs de runners, sortie de l'organe `scripts/ci/check_dns_rate.py`.
Ce sont des fonctions PURES -- ni disque, ni reseau, ni horloge, ni journal --
dont voici les temoins : la lecture d'un compteur, le passage des compteurs
cumules aux deux debits, les seuils, la couverture d'une fenetre, le perimetre
du parc, le statut de lecture, la forme du payload et le rendu texte.

Le module lui-meme est controle sur son ARBRE SYNTAXIQUE, et l'organe doit
garder tous les noms deplaces dans son espace de noms sans les redefinir.
"""

from __future__ import annotations

import argparse
import ast
import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1]
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_dns_rate as organ  # noqa: E402
import dns_rate_decision as dec  # noqa: E402

SOURCE = CI_DIR / "dns_rate_decision.py"
ORGAN_SOURCE = CI_DIR / "check_dns_rate.py"

SNMP_SAMPLE = """Ip: Forwarding DefaultTTL InReceives InHdrErrors
Ip: 2 64 1000 0
Icmp: InMsgs InErrors InCsumErrors InDestUnreachs OutMsgs
Icmp: 5 0 0 5 3
Udp: InDatagrams NoPorts InErrors OutDatagrams RcvbufErrors SndbufErrors InCsumErrors IgnoredMulti MemErrors
Udp: 18 0 0 18 0 0 0 0 0
UdpLite: InDatagrams NoPorts InErrors OutDatagrams RcvbufErrors SndbufErrors InCsumErrors IgnoredMulti MemErrors
UdpLite: 0 0 0 0 0 0 0 0 0
"""


def _args() -> argparse.Namespace:
    return argparse.Namespace(
        threshold=1.0, max_burst_threshold=10.0,
        docker_host="unix:///var/run/docker-ce.sock")


def _mesure_ok() -> dec.Measurement:
    samples = [dec.Sample(float(t), {"s1": 0}, {"s1": "a"}) for t in range(21)]
    return dec.fold_samples(samples)


# ---------------------------------------------------------------------------
# Parsing du compteur
# ---------------------------------------------------------------------------

def test_parse_par_nom_de_colonne():
    """La colonne est reperee par son NOM, donc insensible a une colonne inseree."""
    assert dec.parse_snmp_udp_out_datagrams(SNMP_SAMPLE) == 18


def test_parse_repli_sur_la_colonne_5():
    """En-tete sans `OutDatagrams` : repli sur la position historique (index 4)."""
    text = "Udp: A B C D E F\nUdp: 1 2 3 4 77 6\n"
    assert dec.parse_snmp_udp_out_datagrams(text) == 77


def test_parse_illisible_rend_none():
    """Une valeur absente ou non entiere n'est jamais convertie en zero."""
    assert dec.parse_snmp_udp_out_datagrams("") is None
    assert dec.parse_snmp_udp_out_datagrams("Udp: A B\n") is None
    assert dec.parse_snmp_udp_out_datagrams("Udp: x y z w q\n") is None


def test_parsing_de_udp_et_non_udplite():
    """`UdpLite:` ne doit pas etre lu comme `Udp:`."""
    text = ("UdpLite: InDatagrams NoPorts InErrors OutDatagrams\n"
            "UdpLite: 0 0 0 999\n"
            "Udp: InDatagrams NoPorts InErrors OutDatagrams\n"
            "Udp: 4 0 0 7\n")
    assert dec.parse_snmp_udp_out_datagrams(text) == 7


# ---------------------------------------------------------------------------
# Perimetre et tri des slots
# ---------------------------------------------------------------------------

def test_tri_numerique_des_slots():
    """`-2` avant `-10` : un tri alphabetique ferait passer 10 avant 2."""
    names = ["myia-ai-01-wsl-10", "myia-ai-01-wsl-2", "myia-ai-01-wsl-1"]
    assert sorted(names, key=dec.slot_sort_key) == [
        "myia-ai-01-wsl-1", "myia-ai-01-wsl-2", "myia-ai-01-wsl-10"]
    # Un nom hors forme garde un tri stable, sans lever.
    assert dec.slot_sort_key("hors-forme") == ("hors-forme", 0, "hors-forme")


def test_filtre_de_slot_strict():
    """Un slot est EXACTEMENT `<prefixe>-<numero>`."""
    prefix = "myia-ai-01-wsl"
    assert dec.is_slot_name("myia-ai-01-wsl-1", prefix)
    assert dec.is_slot_name("myia-ai-01-wsl-14", prefix)
    assert not dec.is_slot_name("myia-ai-01-wsl-backup", prefix)
    assert not dec.is_slot_name("myia-ai-01-wsl-4x", prefix)
    assert not dec.is_slot_name("myia-ai-01-wsl", prefix)
    assert not dec.is_slot_name("myia-ai-01-wsl-1", "")


# ---------------------------------------------------------------------------
# Passage des compteurs aux debits
# ---------------------------------------------------------------------------

def test_serie_stable_sous_le_seuil_rend_ok():
    samples = [dec.Sample(float(t), {"s1": t // 2}) for t in range(16)]
    m = dec.fold_samples(samples)
    assert m.sufficient
    assert round(m.average_qps, 4) == round(7 / 15, 4)
    assert m.burst_qps is not None and m.burst_qps < 1.0
    assert m.resets == []
    assert dec.verdict(m.average_qps, m.burst_qps, 1.0, 10.0) == dec.STATUS_OK


def test_rafale_non_masquee_par_la_moyenne():
    """60 datagrammes en une seconde sur 120 s : moyenne 0,5, rafale 12 q/s."""
    samples = [dec.Sample(float(t), {"s1": 0 if t <= 9 else 60}) for t in range(121)]
    m = dec.fold_samples(samples)
    assert round(m.average_qps, 4) == 0.5
    assert m.burst_qps is not None and round(m.burst_qps, 4) == 12.0
    assert round(m.burst_span_s, 4) == dec.BURST_WINDOW_S
    assert dec.verdict(m.average_qps, m.burst_qps, 1.0, 10.0) == dec.STATUS_WARN


def test_debit_cinq_fois_le_seuil_rougit():
    samples = [dec.Sample(float(t), {"s1": 6 * t}) for t in range(121)]
    m = dec.fold_samples(samples)
    assert round(m.average_qps, 4) == 6.0
    assert dec.verdict(m.average_qps, m.burst_qps, 1.0, 10.0) == dec.STATUS_RED
    assert dec.RED_FACTOR == 5.0


def test_compteur_qui_recule_signale_et_jamais_negatif():
    values = [100, 105, 5, 9, 14]
    samples = [dec.Sample(float(t), {"s1": v}, {"s1": "abc"})
               for t, v in enumerate(values)]
    m = dec.fold_samples(samples)
    assert len(m.resets) == 1
    reset = m.resets[0]
    assert reset.kind == "reset"
    assert (reset.before, reset.after) == (105, 5)
    assert m.datagrams_total == 14
    assert round(m.average_qps, 4) == 3.5
    assert m.average_qps >= 0.0


def test_recyclage_distingue_du_recul_de_compteur():
    values = [100, 105, 0, 5]
    ids = ["conteneur-a", "conteneur-a", "conteneur-b", "conteneur-b"]
    samples = [dec.Sample(float(t), {"s1": v}, {"s1": i})
               for t, (v, i) in enumerate(zip(values, ids))]
    m = dec.fold_samples(samples)
    assert [r.kind for r in m.resets] == ["recycle"]
    assert m.datagrams_total == 10


def test_fenetre_trop_courte_rafale_non_observable():
    samples = [dec.Sample(float(t), {"s1": t}) for t in range(4)]
    m = dec.fold_samples(samples)
    assert m.sufficient
    assert m.burst_qps is None
    assert m.burst_span_s is None
    assert dec.verdict(0.2, None, 1.0, 10.0) == dec.STATUS_OK


def test_slot_absent_d_un_echantillon_ne_comble_pas_un_zero():
    samples = [
        dec.Sample(0.0, {"s1": 10}, {"s1": "a"}),
        dec.Sample(1.0, {"s1": 20}, {"s1": "a"}),
        dec.Sample(2.0, {}, {}),
        dec.Sample(3.0, {"s1": 30}, {"s1": "a"}),
    ]
    m = dec.fold_samples(samples)
    assert m.missing_samples == {"s1": 1}
    assert m.datagrams_total == 20


def test_echantillons_vides_rendent_une_mesure_vide():
    m = dec.fold_samples([])
    assert not m.sufficient
    assert m.average_qps == 0.0
    assert m.burst_qps is None


def test_verdict_seuil_nul_ne_divise_pas_par_zero():
    statut = dec.verdict(0.5, 0.5, 0.0, 0.0)
    assert statut in (dec.STATUS_OK, dec.STATUS_WARN, dec.STATUS_RED)


# ---------------------------------------------------------------------------
# Couverture et reserves
# ---------------------------------------------------------------------------

def test_missing_fraction_bornes():
    assert dec.missing_fraction(5, 0) == 0.0
    assert dec.missing_fraction(-3, 10) == 0.0
    assert dec.missing_fraction(30, 10) == 1.0
    assert dec.missing_fraction(5, 10) == 0.5


def test_seuil_de_couverture_est_strict_a_la_moitie():
    assert dec.degraded_slots({"s1": 8}, ["s1"], 16) == []
    assert dec.window_is_unreadable(dec.coverage_report({"s1": 8}, ["s1"], 16)) is False
    assert dec.degraded_slots({"s1": 9}, ["s1"], 16) == ["s1"]


def test_fenetre_presque_entierement_non_lue_est_unreadable():
    cov = dec.coverage_report({"s1": 15}, ["s1"], 16)
    assert cov["degraded"] == ["s1"]
    assert cov["by_slot"]["s1"] == {"missing": 15, "fraction": round(15 / 16, 4)}
    assert cov["sample_count"] == 16
    assert dec.window_is_unreadable(cov) is True


def test_un_seul_slot_degrade_ne_rend_pas_la_fenetre_non_lue():
    cov = dec.coverage_report({"s1": 0, "s2": 15}, ["s1", "s2"], 16)
    assert cov["degraded"] == ["s2"]
    assert dec.window_is_unreadable(cov) is False
    assert dec.window_is_unreadable({}) is False


def test_effective_verdict_durcit_ok_en_warn_jamais_l_inverse():
    assert dec.effective_verdict(dec.STATUS_OK, coverage_degraded=False,
                                 pool_incomplete=False) == dec.STATUS_OK
    assert dec.effective_verdict(dec.STATUS_OK, coverage_degraded=True,
                                 pool_incomplete=False) == dec.STATUS_WARN
    assert dec.effective_verdict(dec.STATUS_OK, coverage_degraded=False,
                                 pool_incomplete=True) == dec.STATUS_WARN
    assert dec.effective_verdict(dec.STATUS_WARN, coverage_degraded=True,
                                 pool_incomplete=True) == dec.STATUS_WARN
    assert dec.effective_verdict(dec.STATUS_RED, coverage_degraded=False,
                                 pool_incomplete=True) == dec.STATUS_RED


# ---------------------------------------------------------------------------
# Parc : attendus, applicabilite, resolution
# ---------------------------------------------------------------------------

def test_expected_missing_slots_nomme_les_attendus_non_vus():
    seen = {"myia-ai-01-wsl-1": "a", "myia-ai-01-wsl-2": "b"}
    missing = dec.expected_missing_slots(seen, "myia-ai-01-wsl", 14)
    assert len(missing) == 12
    assert missing[0] == "myia-ai-01-wsl-3"
    assert "myia-ai-01-wsl-1" not in missing
    assert dec.expected_missing_slots(seen, "myia-ai-01-wsl", 0) == []
    assert dec.expected_missing_slots(seen, "", 14) == []


def test_normalize_machine_et_parc_attendu():
    assert dec.normalize_machine(" MyIA-AI-01.domain.local ") == "myia-ai-01"
    assert dec.parc_expected_on("MyIA-AI-01") is True
    assert dec.parc_expected_on("myia-po-2025") is False


def test_pool_applicability_hors_ai01_et_declaration():
    applicable, reason = dec.pool_applicability(
        "myia-po-2025", explicit_expected=False, explicit_prefix=False)
    assert applicable is False
    assert "myia-ai-01" in reason
    assert dec.pool_applicability("MyIA-AI-01", explicit_expected=False,
                                  explicit_prefix=False) == (True, "")
    assert dec.pool_applicability("myia-po-2025", explicit_expected=True,
                                  explicit_prefix=False)[0] is True
    assert dec.pool_applicability("myia-po-2025", explicit_expected=False,
                                  explicit_prefix=True)[0] is True


def test_resolve_pool_defauts_et_declarations():
    assert dec.resolve_pool(cli_expected_slots=None, cli_name_prefix=None,
                            env={}, machine="MyIA-AI-01") == (
        "myia-ai-01-wsl", 14, False, False)
    assert dec.resolve_pool(cli_expected_slots=None, cli_name_prefix=None,
                            env={}, machine="myia-po-2025") == (
        "myia-ai-01-wsl", 0, False, False)
    assert dec.resolve_pool(cli_expected_slots=4,
                            cli_name_prefix="myia-po-2025-linux-docker",
                            env={}, machine="myia-po-2025") == (
        "myia-po-2025-linux-docker", 4, True, True)
    assert dec.resolve_pool(
        cli_expected_slots=None, cli_name_prefix=None,
        env={"COURSIA_RUNNER_EXPECTED_SLOTS": "6",
             "COURSIA_RUNNER_NAME_PREFIX": "autre-parc"},
        machine="myia-po-2025") == ("autre-parc", 6, True, True)


# ---------------------------------------------------------------------------
# Statut de lecture
# ---------------------------------------------------------------------------

def test_zero_conteneur_avec_slots_attendus_est_unreadable():
    status, reason = dec.decide_status(
        read_error=None, socket_present=True, found_slots=0,
        expected_slots=14, counters_read=0)
    assert status == dec.STATUS_UNREADABLE
    assert "14" in reason and "0 requete/s" in reason


def test_socket_absent_prime_sur_un_echec_de_listing():
    status, reason = dec.decide_status(
        read_error="Cannot connect to the Docker daemon",
        socket_present=False, found_slots=0, expected_slots=14, counters_read=0)
    assert status == dec.STATUS_UNREADABLE
    assert "socket" in reason


def test_echec_de_listing_est_unreadable():
    status, reason = dec.decide_status(
        read_error="docker ps a echoue (rc=1) : Cannot connect",
        socket_present=True, found_slots=14, expected_slots=14, counters_read=14)
    assert status == dec.STATUS_UNREADABLE
    assert "docker ps a echoue" in reason


def test_aucun_compteur_lisible_est_unreadable():
    status, reason = dec.decide_status(
        read_error=None, socket_present=True, found_slots=14,
        expected_slots=14, counters_read=0)
    assert status == dec.STATUS_UNREADABLE
    assert "aucun compteur" in reason
    assert "mauvais moteur" not in reason


def test_mesure_nominale_est_measured():
    assert dec.decide_status(
        read_error=None, socket_present=True, found_slots=14,
        expected_slots=14, counters_read=14) == (dec.STATUS_MEASURED, "")


def test_dry_run_rend_wired_sans_faux_compteur():
    assert dec.decide_status(
        read_error=None, socket_present=None, found_slots=14,
        expected_slots=14, counters_read=0, dry_run=True) == (
        dec.STATUS_WIRED, "")
    assert dec.decide_status(
        read_error=None, socket_present=None, found_slots=14,
        expected_slots=14, counters_read=0)[0] == dec.STATUS_UNREADABLE


# ---------------------------------------------------------------------------
# Payload et rendu texte
# ---------------------------------------------------------------------------

def _payload_mesure(**surcharges) -> dict:
    m = _mesure_ok()
    options = dict(
        status=dec.STATUS_MEASURED, reason="", m=m, args=_args(),
        found_slots={"myia-ai-01-wsl-1": "a"}, prefix="myia-ai-01-wsl",
        window_s=20.0, sample_period_s=1.0, diagnostics={},
        expected_slots=1, verdict_value=dec.STATUS_OK,
    )
    options.update(surcharges)
    return dec.build_payload(**options)


def test_build_payload_mesure_ok():
    payload = _payload_mesure()
    assert payload["status"] == dec.STATUS_MEASURED
    assert payload["verdict"] == dec.STATUS_OK
    assert payload["pool_complete"] is True
    assert payload["slots_seen"] == ["myia-ai-01-wsl-1"]
    assert payload["slots"] == ["s1"]
    assert payload["burst_window_s"] == dec.BURST_WINDOW_S
    assert payload["counts_all_udp"] is True
    assert payload["resets"] == []


def test_build_payload_reset_et_non_mesure_sans_verdict():
    samples = [dec.Sample(0.0, {"s1": 10}, {"s1": "a"}),
               dec.Sample(1.0, {"s1": 5}, {"s1": "a"})]
    m = dec.fold_samples(samples)
    payload = dec.build_payload(
        status=dec.STATUS_UNREADABLE, reason="socket absent", m=m,
        args=_args(), found_slots={}, prefix="myia-ai-01-wsl",
        window_s=1.0, sample_period_s=None, diagnostics={},
        expected_slots=14, verdict_value=dec.STATUS_OK)
    assert payload["verdict"] is None
    assert payload["resets"] == [
        {"slot": "s1", "t_s": 1.0, "before": 10, "after": 5, "kind": "reset"}]


def test_build_payload_pool_incomplet_et_jamais_lu():
    payload = _payload_mesure(
        expected_missing=["myia-ai-01-wsl-2"],
        never_read=["myia-ai-01-wsl-3"],
        reserves=["pool incomplet", "slot jamais lu"])
    assert payload["pool_complete"] is False
    assert payload["slots_expected_missing"] == ["myia-ai-01-wsl-2"]
    assert payload["slots_listed_never_read"] == ["myia-ai-01-wsl-3"]
    assert payload["reserves"] == ["pool incomplet", "slot jamais lu"]


def test_render_text_dry_run_wired_et_non_applicable():
    payload = {
        "status": dec.STATUS_WIRED, "reason": "",
        "docker_host": "unix:///var/run/docker-ce.sock",
        "name_prefix": "myia-ai-01-wsl", "expected_slots": 14,
        "slots_present": ["myia-ai-01-wsl-1", "myia-ai-01-wsl-2"],
        "diagnostics": {"moteur par defaut": "0 slot(s) vu(s)"},
    }
    lignes = dec.render_text(payload, dry_run=True)
    texte = "\n".join(lignes)
    assert "cablage vu" in texte
    assert "diagnostic moteur par defaut : 0 slot(s) vu(s)" in texte
    assert "2 slot(s) vu(s)" in texte

    payload["status"] = dec.STATUS_NOT_APPLICABLE
    payload["reason"] = "parc non attendu"
    lignes = dec.render_text(payload, dry_run=True)
    assert any(l.startswith("::notice::") and "NOT_APPLICABLE" in l for l in lignes)

    payload["status"] = dec.STATUS_UNREADABLE
    lignes = dec.render_text(payload, dry_run=True)
    assert any(l.startswith("::error::") and "UNREADABLE" in l for l in lignes)


def test_render_text_not_applicable_et_unreadable_hors_dry_run():
    base = {
        "status": dec.STATUS_NOT_APPLICABLE, "reason": "parc non attendu",
        "docker_host": "tcp://127.0.0.1:2375", "name_prefix": "myia-ai-01-wsl",
        "expected_slots": 0, "slots_seen": [], "slots": [],
        "diagnostics": {"moteur par defaut": "None slot(s) vu(s)"},
    }
    lignes = dec.render_text(base)
    assert any(l.startswith("::notice::") for l in lignes)
    assert any("diagnostic moteur par defaut" in l for l in lignes)

    unreadable = dict(base, status=dec.STATUS_UNREADABLE,
                      reason="socket du moteur natif absent", sample_count=0)
    lignes = dec.render_text(unreadable)
    assert any(l.startswith("::error::") and "socket" in l for l in lignes)
    assert any("diagnostic moteur par defaut" in l for l in lignes)


def test_render_text_mesure_ok_sans_reserve():
    lignes = dec.render_text(_payload_mesure())
    texte = "\n".join(lignes)
    assert "verdict: OK" in texte
    assert "::warning::" not in texte
    assert "rafale max:" in texte


def test_render_text_mesure_warn_avec_toutes_les_reserves():
    samples = [
        dec.Sample(0.0, {"s1": 10, "s2": 1}, {"s1": "a", "s2": "b"}),
        dec.Sample(1.0, {"s1": 5, "s2": 2}, {"s1": "a", "s2": "b"}),
        dec.Sample(2.0, {"s1": 6, "s2": 3}, {"s1": "a", "s2": "b"}),
    ]
    m = dec.fold_samples(samples)
    coverage = dec.coverage_report({"s1": 9}, ["s1", "s2"], 16)
    payload = dec.build_payload(
        status=dec.STATUS_MEASURED, reason="", m=m, args=_args(),
        found_slots={"myia-ai-01-wsl-1": "a", "myia-ai-01-wsl-2": "b"},
        prefix="myia-ai-01-wsl", window_s=2.0, sample_period_s=1.0,
        diagnostics={}, expected_slots=14, verdict_value=dec.STATUS_WARN,
        coverage=coverage, reserves=["couverture degradee", "pool incomplet"],
        expected_missing=["myia-ai-01-wsl-3"], never_read=["myia-ai-01-wsl-4"],
        missing_samples={"s1": 9, "s2": 16})
    texte = "\n".join(dec.render_text(payload))
    assert "pool INCOMPLET" in texte
    assert "myia-ai-01-wsl-3" in texte
    assert "couverture DEGRADEE" in texte
    assert "s1 (9 manquant(s))" in texte
    assert "compteur(s) non monotone(s)" in texte
    assert "echantillons absents par slot" in texte
    assert "NON OBSERVABLE" in texte
    assert "::warning::" in texte and "WARN :" in texte


def test_render_text_mesure_red():
    payload = _payload_mesure(verdict_value=dec.STATUS_RED)
    texte = "\n".join(dec.render_text(payload))
    assert "RED :" in texte
    assert "::warning::" in texte


# ---------------------------------------------------------------------------
# Purete du module, controle sur l'arbre syntaxique
# ---------------------------------------------------------------------------

def _arbre(chemin: Path = SOURCE) -> ast.AST:
    return ast.parse(chemin.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_ni_reseau_ni_disque_ni_processus():
    """Le module n'importe ni le disque, ni le reseau, ni l'horloge, ni le journal."""
    modules_interdits = {
        "socket", "urllib", "requests", "http", "ftplib", "smtplib",
        "os", "shutil", "pathlib", "tempfile", "glob",
        "subprocess", "multiprocessing", "time", "calendar",
        "logging", "sys",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}")


def test_le_module_ne_lit_jamais_l_horloge():
    horloge = {
        "today", "now", "utcnow", "fromtimestamp", "utcfromtimestamp",
        "time", "monotonic", "perf_counter", "monotonic_ns",
        "perf_counter_ns", "gmtime", "localtime",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Attribute):
            assert noeud.attr not in horloge, (
                f"le module de decision lit l'horloge ({noeud.attr})")


def test_le_module_n_ouvre_aucun_fichier_n_ecrit_rien():
    appels_interdits = {
        "print", "open", "input", "exit", "quit", "eval", "exec",
        "compile", "breakpoint", "__import__",
    }
    for noeud in ast.walk(_arbre()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision appelle {nom}()")


def test_le_module_ne_rend_aucun_code_de_sortie():
    source = SOURCE.read_text(encoding="utf-8")
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Attribute) and noeud.attr in (
                "exit", "EXIT_OK", "EXIT_WARN", "EXIT_UNREADABLE",
                "EXIT_NOT_APPLICABLE"):
            raise AssertionError(f"le module de decision rend un code ({noeud.attr})")
    assert "sys" not in {n.name.split(".")[0]
                         for noeud in ast.walk(ast.parse(source))
                         if isinstance(noeud, ast.Import)
                         for n in noeud.names}


def test_le_module_est_deterministe():
    samples = [dec.Sample(float(t), {"s1": t // 2}) for t in range(16)]
    premier = dec.fold_samples(samples)
    second = dec.fold_samples(samples)
    assert (premier.average_qps, premier.burst_qps, premier.datagrams_total) == (
        second.average_qps, second.burst_qps, second.datagrams_total)
    payload = _payload_mesure()
    assert dec.render_text(payload) == dec.render_text(payload)


# ---------------------------------------------------------------------------
# Contrat de l'organe : expose les noms deplaces, ne les redefinit pas
# ---------------------------------------------------------------------------

FONCTIONS_DEPLACEES = (
    "render_text", "fold_samples", "build_payload", "decide_status",
    "parse_snmp_udp_out_datagrams", "resolve_pool", "verdict",
    "pool_applicability", "coverage_report", "degraded_slots", "_closest_span",
    "is_slot_name", "expected_missing_slots", "window_is_unreadable",
    "effective_verdict", "slot_sort_key", "missing_fraction",
    "normalize_machine", "parc_expected_on",
)

STRUCTURES_DEPLACEES = ("Sample", "Reset", "Measurement")


def test_l_organe_expose_les_noms_deplaces_sans_les_recopier():
    for nom in FONCTIONS_DEPLACEES + STRUCTURES_DEPLACEES:
        assert hasattr(organ, nom), f"l'organe n'expose plus {nom}"
        assert getattr(organ, nom) is getattr(dec, nom), (
            f"l'organe ne delegue pas {nom} au module de decision")


def test_l_organe_ne_redefinit_aucune_fonction_deplacee():
    """Aucun `def` ni `class` de l'organe ne porte un nom deplace."""
    arbre = ast.parse(ORGAN_SOURCE.read_text(encoding="utf-8"))
    redefinitions = [
        noeud.name for noeud in arbre.body
        if isinstance(noeud, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
        and noeud.name in FONCTIONS_DEPLACEES + STRUCTURES_DEPLACEES
    ]
    assert redefinitions == [], (
        "l'organe redefinit des noms deplaces : " + ", ".join(redefinitions))
