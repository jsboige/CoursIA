#!/usr/bin/env python3
"""La couche de DECISION du debit UDP des runners (#26364, tranche T7).

`scripts/ci/check_dns_rate.py` mesure les compteurs `Udp.OutDatagrams` des
conteneurs de runners : il appelle Docker, lit `/proc/net/snmp` dans chaque
conteneur et lit l'horloge pour horodater ses echantillons. Ce module ne fait
rien de tout cela : il recoit du texte ou des structures deja lues
(`Sample`, `Measurement`, un payload en cours de construction) et rend des
structures, des jetons de statut et des lignes de texte.

Ce qui est decide ici
---------------------
* la LECTURE d'un compteur (`parse_snmp_udp_out_datagrams`) et le passage
  des compteurs cumules aux deux debits (`fold_samples`, `_closest_span`) ;
* les SEUILS et le verdict (`verdict`, `effective_verdict`) ;
* la COUVERTURE d'une fenetre (`missing_fraction`, `degraded_slots`,
  `coverage_report`, `window_is_unreadable`) ;
* l'APPLICABILITE et le perimetre du parc (`normalize_machine`,
  `parc_expected_on`, `pool_applicability`, `resolve_pool`,
  `expected_missing_slots`) ;
* le STATUT de lecture (`decide_status`) et le nom des slots (`slot_sort_key`,
  `is_slot_name`) ;
* la FORME du payload (`build_payload`) et le RENDU texte (`render_text`).

Ce qui reste dans l'organe
--------------------------
La mesure elle-meme : l'acces Docker (`docker_env`, `run_cmd`, `list_slots`,
`read_udp_out_datagrams`, `count_slots_on_default_engine`, `measure`), la
lecture de l'environnement et de la plateforme (`machine_name`,
`socket_present_for`, `windows_unix_socket_guard`), la ligne de commande et
le code de sortie (`parse_args`, `main`).

Ce module est PUR : aucune lecture de fichier, aucun appel reseau, aucune
ecriture, aucun code de sortie, aucune lecture de l'horloge, aucune
journalisation, aucun `print`. L'organe continue d'exposer tous ces noms dans
son espace de noms : le comportement observable ne change pas.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field

# Prefixe de nom des slots sur ai-01 (persist/ai-01/coursia-runner-start.sh).
# Le predicat est STRICT -- `<prefixe>-<numero>` --, comme running_family_mb de
# supervise.sh : `<prefixe>-backup` ou `<prefixe>-4x` ne sont pas des slots.
DEFAULT_NAME_PREFIX = "myia-ai-01-wsl"
# Machine sur laquelle ce parc precis est attendu. Ailleurs, l'absence de slots
# n'est pas une panne mais une non-applicabilite (cf `pool_applicability`).
PARC_MACHINE = "myia-ai-01"
# Parc mesure le 2026-10-27 : 14 slots. Sert au predicat « zero conteneur alors
# que des slots sont attendus » -> UNREADABLE, et au calcul du pool incomplet.
DEFAULT_EXPECTED_SLOTS = 14
BURST_WINDOW_S = 5.0
# Au-dela de 5x le seuil, ce n'est plus une derive a surveiller : c'est l'etat
# qui a motive le volet 5.
RED_FACTOR = 5.0
# Part d'echantillons manquants au-dela de laquelle une serie de slot est
# declaree DEGRADEE. « Plus de la moitie » : a 50 % pile, la serie porte encore
# la moitie de la fenetre, ce qui suffit a un debit -- le seuil est STRICT.
MISSING_SAMPLES_MAX_FRACTION = 0.5

STATUS_OK = "OK"
STATUS_WARN = "WARN"
STATUS_RED = "RED"
STATUS_UNREADABLE = "UNREADABLE"
STATUS_NOT_APPLICABLE = "NOT_APPLICABLE"
# Statut du `--dry-run` : le cablage est vu, mais AUCUNE mesure n'a eu lieu.
# Un mot distinct evite qu'un dry-run vert se lise « debit sous le seuil ».
STATUS_WIRED = "WIRED"
STATUS_MEASURED = "MEASURED"

_SLOT_OK = re.compile(r"^(?P<prefix>.+)-(?P<index>\d+)$")


# ---------------------------------------------------------------------------
# Perimetre et tri des slots
# ---------------------------------------------------------------------------


def slot_sort_key(name: str) -> tuple[str, int, str]:
    """Tri NUMERIQUE des slots : `-2` avant `-10`, jamais l'ordre alphabetique."""
    match = _SLOT_OK.match(name)
    if match is None:
        return (name, 0, name)
    return (match.group("prefix"), int(match.group("index")), name)


def is_slot_name(name: str, prefix: str) -> bool:
    """Vrai ssi le nom est EXACTEMENT `<prefixe>-<numero>`.

    Predicat strict, sur le modele de `running_family_mb` de supervise.sh : un
    filtre `docker ps --filter name=` est un match de SOUS-CHAINE, qui
    compterait `<prefixe>-backup` ou `<prefixe>-4x` comme des slots.
    """
    if not prefix or not name.startswith(prefix + "-"):
        return False
    rest = name[len(prefix) + 1:]
    return rest.isdigit()


# ---------------------------------------------------------------------------
# Modele de mesure et calculs purs (testables sans Docker)
# ---------------------------------------------------------------------------


@dataclass
class Sample:
    """Un releve : horodatage (s depuis le debut) et compteurs par slot.

    `ids` est optionnel -- les tests synthetiques n'en ont pas besoin. Quand il
    est present, un changement d'ID distingue un conteneur RECREE d'un compteur
    qui recule, et les deux sont nommes differemment dans `resets`.
    """

    t: float
    counters: dict[str, int] = field(default_factory=dict)
    ids: dict[str, str] = field(default_factory=dict)


@dataclass
class Reset:
    """Compteur non monotone : conteneur recree ou compteur remis a zero."""

    slot: str
    t: float
    before: int
    after: int
    kind: str  # "recycle" (ID change) | "reset" (meme conteneur)


@dataclass
class Measurement:
    times: list[float] = field(default_factory=list)
    totals: list[float] = field(default_factory=list)
    resets: list[Reset] = field(default_factory=list)
    average_qps: float = 0.0
    burst_qps: float | None = None
    burst_start: float | None = None
    burst_end: float | None = None
    slots: list[str] = field(default_factory=list)
    missing_samples: dict[str, int] = field(default_factory=dict)
    datagrams_total: int = 0
    # Nombre maximal de compteurs lus sur UN echantillon -- ce que la mesure a
    # effectivement pu voir (0 = rien, et alors il n'y a pas de mesure).
    counters_read: int = 0

    @property
    def elapsed_s(self) -> float:
        return (self.times[-1] - self.times[0]) if len(self.times) >= 2 else 0.0

    @property
    def burst_span_s(self) -> float | None:
        if self.burst_start is None or self.burst_end is None:
            return None
        return self.burst_end - self.burst_start

    @property
    def sufficient(self) -> bool:
        """Deux points au moins : sans cela il n'y a pas de debit, donc pas de mesure."""
        return len(self.times) >= 2 and self.elapsed_s > 0


def _closest_span(times: list[float], i: int, window_s: float) -> int:
    """Indice `j < i` dont la duree `times[i] - times[j]` est la plus proche de `window_s`.

    Le critere « le plus proche » est le moins biaise des trois candidats
    naturels -- le plus court sur-reporterait des micro-intervalles d'un seul
    pas d'echantillonnage, le plus long diluerait la rafale dans une duree qui
    n'a pas ete demandee. Le cout est quadratique en nombre d'echantillons, ce
    qui est sans consequence sur les fenetres visees (dizaines de points).
    """
    j = 0
    while j + 1 < i and (abs(times[i] - times[j + 1] - window_s)
                         <= abs(times[i] - times[j] - window_s)):
        j += 1
    return j


def fold_samples(samples: list[Sample], *, burst_window_s: float = BURST_WINDOW_S) -> Measurement:
    """Passe des compteurs cumules aux deux debits, en tolerant le recyclage.

    Le cumul adjuste (`totals`) ne fait que croitre : chaque intervalle ajoute
    `max(0, delta)`, et un intervalle qui contient un recul de compteur ajoute 0
    en etant NOMME dans `resets`. C'est ce qui rend le debit non negatif par
    construction, sans jamais moyenner un conteneur recree dans le debit d'un
    autre.

    Un slot absent d'un echantillon ne contribue pas a l'intervalle concerne (il
    n'y a rien a soustraire) : l'absence est comptee dans `missing_samples`,
    jamais comblee par un zero.
    """
    m = Measurement()
    if not samples:
        return m
    m.times = [s.t for s in samples]
    m.slots = sorted({slot for s in samples for slot in s.counters}, key=slot_sort_key)

    prev_counter: dict[str, int] = {}
    prev_id: dict[str, str] = {}
    adjusted = 0.0
    for s in samples:
        for slot in m.slots:
            if slot not in s.counters:
                m.missing_samples[slot] = m.missing_samples.get(slot, 0) + 1
                continue
            cur = s.counters[slot]
            cur_id = s.ids.get(slot, "")
            old = prev_counter.get(slot)
            old_id = prev_id.get(slot, "")
            if old is None:
                prev_counter[slot] = cur
                prev_id[slot] = cur_id
                continue
            if cur_id and old_id and cur_id != old_id:
                # Nouveau conteneur, nouveau network namespace : son compteur
                # n'a aucun rapport avec le precedent.
                m.resets.append(Reset(slot, s.t, old, cur, "recycle"))
                prev_counter[slot] = cur
                prev_id[slot] = cur_id
                continue
            if cur < old:
                m.resets.append(Reset(slot, s.t, old, cur, "reset"))
                prev_counter[slot] = cur
                prev_id[slot] = cur_id
                continue
            adjusted += cur - old
            prev_counter[slot] = cur
            prev_id[slot] = cur_id
        m.totals.append(adjusted)

    m.datagrams_total = int(adjusted)
    elapsed = m.elapsed_s
    if elapsed > 0:
        m.average_qps = adjusted / elapsed

    # Rafale : uniquement quand l'historique couvre la fenetre demandee. Avant,
    # le meilleur intervalle disponible est un prefixe plus court que 5 s, et
    # l'appeler « rafale sur 5 s » serait un chiffre faux.
    if elapsed >= burst_window_s:
        for i in range(1, len(m.times)):
            if m.times[i] - m.times[0] < burst_window_s:
                continue
            j = _closest_span(m.times, i, burst_window_s)
            span = m.times[i] - m.times[j]
            if span <= 0:
                continue
            rate = (m.totals[i] - m.totals[j]) / span
            if m.burst_qps is None or rate > m.burst_qps:
                m.burst_qps = rate
                m.burst_start = m.times[j]
                m.burst_end = m.times[i]
    return m


# ---------------------------------------------------------------------------
# Parsing du compteur
# ---------------------------------------------------------------------------


def parse_snmp_udp_out_datagrams(text: str) -> int | None:
    """Extrait `Udp.OutDatagrams` d'un `/proc/net/snmp`.

    Le fichier porte une ligne d'en-tetes puis une ligne de valeurs, par
    protocole (`Ip:`, `Icmp:`, `Udp:`, `UdpLite:`...). La colonne est reperee
    PAR SON NOM dans l'en-tete, jamais par une position supposee : le noyau a
    deja insere des colonnes (`IgnoredMulti`, `MemErrors`) et en insera
    d'autres, et une lecture positionnelle se decalerait en silence. La
    position historique (colonne 5, index 4) ne sert que de repli quand
    l'en-tete ne nomme pas la colonne -- cas d'un noyau qui renommerait.

    Rend `None` quand la valeur est absente ou non entiere : l'appelant compte
    alors l'echantillon comme illisible, il ne fabrique pas un zero.
    """
    header: list[str] | None = None
    for line in text.splitlines():
        # `UdpLite:` ne commence pas par `Udp:` -- pas de confusion possible.
        if not line.startswith("Udp:"):
            continue
        cells = line.split()[1:]
        if header is None:
            header = cells
            continue
        if "OutDatagrams" in header:
            idx = header.index("OutDatagrams")
        else:
            idx = 4
        if idx >= len(cells):
            return None
        try:
            return int(cells[idx])
        except ValueError:
            return None
    return None


# ---------------------------------------------------------------------------
# Seuils, couverture et verdict
# ---------------------------------------------------------------------------


def verdict(average_qps: float, burst_qps: float | None,
            threshold_qps: float, burst_threshold_qps: float,
            red_factor: float = RED_FACTOR) -> str:
    """`OK` / `WARN` / `RED` a partir des deux debits et des deux seuils.

    `burst_qps = None` (fenetre trop courte) : la jambe rafale est ABSENTE, pas
    satisfaite -- le verdict ne porte alors que sur la moyenne, et l'appelant
    doit le dire.
    """
    ratio_avg = average_qps / threshold_qps if threshold_qps > 0 else 0.0
    ratio_burst = 0.0
    if burst_qps is not None and burst_threshold_qps > 0:
        ratio_burst = burst_qps / burst_threshold_qps
    if max(ratio_avg, ratio_burst) >= red_factor:
        return STATUS_RED
    if average_qps >= threshold_qps or (burst_qps is not None and burst_qps >= burst_threshold_qps):
        return STATUS_WARN
    return STATUS_OK


def missing_fraction(missing: int, sample_count: int) -> float:
    """Part d'echantillons manquants pour un slot, dans `[0, 1]`."""
    if sample_count <= 0:
        return 0.0
    return max(0, min(missing, sample_count)) / sample_count


def degraded_slots(missing_samples: dict[str, int], slots: list[str],
                   sample_count: int,
                   max_fraction: float = MISSING_SAMPLES_MAX_FRACTION) -> list[str]:
    """Slots lus sur MOINS de la moitie de la fenetre (seuil STRICT).

    Rend les noms tries. C'est la liste qui decide si une fenetre presque
    entierement non lue peut encore rendre `OK` : sans elle, un `docker exec`
    qui repond au premier echantillon puis echoue sur les quinze suivants
    laissait `MEASURED`, 0,0 q/s en moyenne, et un `OK` a code 0.
    """
    degraded = [
        slot for slot in slots
        if missing_fraction(missing_samples.get(slot, 0), sample_count) > max_fraction
    ]
    return sorted(degraded, key=slot_sort_key)


def coverage_report(missing_samples: dict[str, int], slots: list[str],
                    sample_count: int,
                    max_fraction: float = MISSING_SAMPLES_MAX_FRACTION) -> dict:
    """Trace publiable de la couverture : par slot, puis la liste des degrades."""
    by_slot = {
        slot: {
            "missing": missing_samples.get(slot, 0),
            "fraction": round(missing_fraction(missing_samples.get(slot, 0), sample_count), 4),
        }
        for slot in slots
    }
    return {
        "sample_count": sample_count,
        "max_missing_fraction": max_fraction,
        "by_slot": by_slot,
        "degraded": degraded_slots(missing_samples, slots, sample_count, max_fraction),
    }


def window_is_unreadable(coverage: dict) -> bool:
    """Vrai ssi AUCUN slot n'a ete lu sur plus de la moitie de la fenetre.

    Tous degrades = la fenetre presque entiere est non lue : ce n'est pas une
    mesure, donc pas un debit, donc jamais un `OK`. Un seul slot lisible
    suffit a garder la mesure, mais elle est alors degradee (cf
    `effective_verdict`).
    """
    slots = list(coverage.get("by_slot", {}))
    return bool(slots) and len(coverage.get("degraded", [])) == len(slots)


def expected_missing_slots(found: dict[str, str] | list[str], prefix: str,
                           expected_slots: int) -> list[str]:
    """Slots ATTENDUS et non vus, nommes : `-1..-N` moins ceux du listing.

    `expected_slots <= 0` (aucun parc declare) rend une liste vide : on ne
    fabrique pas des noms de slots qu'on n'attend pas.
    """
    if expected_slots <= 0 or not prefix:
        return []
    seen = set(found)
    return [f"{prefix}-{i}" for i in range(1, expected_slots + 1) if f"{prefix}-{i}" not in seen]


def effective_verdict(base_verdict: str, *, coverage_degraded: bool,
                      pool_incomplete: bool) -> str:
    """Durcit un `OK` en `WARN` quand une reserve tient : jamais l'inverse.

    Un `WARN` ou un `RED` deja pose par les seuils est rendu tel quel : ces
    reserves AJOUTENT un motif de reserve, elles ne remplacent pas le calcul.
    """
    if base_verdict in (STATUS_WARN, STATUS_RED):
        return base_verdict
    return STATUS_WARN if (coverage_degraded or pool_incomplete) else base_verdict


# ---------------------------------------------------------------------------
# Parc : applicabilite et resolution
# ---------------------------------------------------------------------------


def normalize_machine(name: str) -> str:
    """Nom de machine normalise : minuscules, espaces et suffixe de domaine retires."""
    short = name.strip().lower().split(".")[0]
    return short


def parc_expected_on(machine: str) -> bool:
    """Vrai ssi le parc des slots est attendu sur cette machine (ai-01)."""
    return normalize_machine(machine) == PARC_MACHINE


def pool_applicability(machine: str, *, explicit_expected: bool,
                       explicit_prefix: bool) -> tuple[bool, str]:
    """Le parc est-il applicable ici ? Rend `(applicable, motif)`.

    Sur une machine ou le parc n'est pas attendu, un zero slot est une
    non-applicabilite, pas une panne : `UNREADABLE` y aurait la forme d'une
    alerte. Un operateur qui declare le parc (`--expected-slots` ou
    `--name-prefix`, ou leur variable d'environnement) leve la reserve.
    """
    if explicit_expected or explicit_prefix:
        return True, ""
    if parc_expected_on(machine):
        return True, ""
    return False, (
        f"parc de runners non attendu sur cette machine "
        f"({normalize_machine(machine) or 'nom inconnu'} ; attendu sur "
        f"{PARC_MACHINE}) -- declarer --name-prefix et --expected-slots pour "
        f"mesurer un autre parc")


def resolve_pool(*, cli_expected_slots: int | None, cli_name_prefix: str | None,
                 env: dict[str, str], machine: str) -> tuple[str, int, bool, bool]:
    """Resout le parc : `(prefixe, slots_attendus, prefixe_explicite, attendus_explicites)`.

    Un parc est DECLARE quand l'operateur le nomme (`--name-prefix` ou
    `--expected-slots`, ou leur variable d'environnement). Sans declaration, le
    parc par defaut n'est attendu que sur `PARC_MACHINE` ; ailleurs les slots
    attendus valent 0, pour qu'un zero slot ne soit pas lu comme une panne.
    """
    env_expected = env.get("COURSIA_RUNNER_EXPECTED_SLOTS")
    env_prefix = env.get("COURSIA_RUNNER_NAME_PREFIX")
    explicit_expected = cli_expected_slots is not None or bool(env_expected)
    explicit_prefix = cli_name_prefix is not None or bool(env_prefix)
    prefix = cli_name_prefix or env_prefix or DEFAULT_NAME_PREFIX
    if cli_expected_slots is not None:
        expected = int(cli_expected_slots)
    elif env_expected:
        expected = int(env_expected)
    elif parc_expected_on(machine):
        expected = DEFAULT_EXPECTED_SLOTS
    else:
        expected = 0
    return prefix, expected, explicit_prefix, explicit_expected


# ---------------------------------------------------------------------------
# Statut de lecture : « je n'ai pas mesure » n'est jamais « c'est calme »
# ---------------------------------------------------------------------------


def decide_status(*, read_error: str | None, socket_present: bool | None,
                  found_slots: int, expected_slots: int,
                  counters_read: int, dry_run: bool = False) -> tuple[str, str]:
    """Separe « je n'ai pas mesure » de « j'ai mesure et c'est calme ».

    C'est la fonction qui ferme le piege principal de l'organe : sans elle, un
    `docker ps` sur le mauvais moteur rendrait zero slot, zero datagramme, et un
    `OK` parfaitement faux.

    `found_slots` est le nombre de slots du LISTING (`docker ps`), pas le nombre
    de compteurs lus : les deux different des qu'un `docker exec` echoue, et
    confondre les deux nommait « mauvais moteur Docker » une cause qui etait un
    `exec` en echec.

    L'ordre des predicats porte l'information : le socket absent d'abord (fait
    mesure, et cause la plus specifique -- un socket absent fait aussi echouer
    `docker ps`, donc tester `read_error` avant rendrait cette branche
    inatteignable), puis l'echec de listing, puis le mauvais moteur, puis
    l'absence de tout compteur.

    `dry_run=True` : aucun `docker exec` n'a ete tente, donc le predicat « aucun
    compteur lu » est sans objet et le statut nominal est `WIRED` -- le cablage
    est vu, la mesure n'a pas eu lieu. Aucun compteur de synthese n'est fabrique
    pour traverser cette branche : c'est le mode qui la declare hors sujet.

    Rend `(statut, motif)` ; motif est vide quand la mesure a eu lieu (ou quand
    le cablage est vu).
    """
    if socket_present is False:
        return STATUS_UNREADABLE, (
            "socket du moteur natif absent -- le dockerd des runners ne repond "
            "pas sur ce chemin, et un zero ne serait pas une mesure")
    if read_error:
        return STATUS_UNREADABLE, read_error
    if found_slots == 0 and expected_slots > 0:
        return STATUS_UNREADABLE, (
            f"0 conteneur de runner alors que {expected_slots} slot(s) sont "
            f"attendus -- mauvais moteur Docker (piege des deux moteurs), pool "
            f"arrete, ou prefixe de nom errone ; ce n'est PAS « 0 requete/s »")
    if not dry_run and counters_read == 0:
        return STATUS_UNREADABLE, (
            f"{found_slots} conteneur(s) de runner liste(s), mais aucun compteur "
            f"Udp.OutDatagrams n'a pu etre lu -- la mesure n'a pas eu lieu "
            f"(docker exec en echec sur chaque slot, ou compteur illisible)")
    return (STATUS_WIRED if dry_run else STATUS_MEASURED), ""


# ---------------------------------------------------------------------------
# Rendu
# ---------------------------------------------------------------------------


def build_payload(*, status: str, reason: str, m: Measurement, args,
                  found_slots: dict[str, str], prefix: str,
                  window_s: float, sample_period_s: float | None,
                  diagnostics: dict[str, object],
                  expected_slots: int,
                  verdict_value: str | None = None,
                  coverage: dict | None = None,
                  reserves: list[str] | None = None,
                  expected_missing: list[str] | None = None,
                  never_read: list[str] | None = None,
                  missing_samples: dict[str, int] | None = None) -> dict:
    """Payload JSON. `found_slots` est le LISTING, `m.slots` les compteurs lus.

    Les deux champs sont nommes pour ce qu'ils sont : `slots_seen` (listing) et
    `slots` (compteurs lus). Les confondre faisait dire « 0 slot vu » a un
    listing qui en avait vu 14.

    `slots_listed_never_read` nomme les slots du LISTING dont aucun compteur
    n'a pu etre lu : ils ne sont ni dans `slots` (compteurs lus) ni dans
    `slots_expected_missing` (attendus et non vus), et sans ce champ ils
    sortaient de tout le payload. `pool_complete` tient compte des deux :
    un parc qui porte un slot jamais lu n'est pas complet.
    """
    missing = expected_missing or []
    never = never_read or []
    return {
        "status": status,
        "reason": reason,
        "verdict": verdict_value if status == STATUS_MEASURED else None,
        "average_qps": m.average_qps,
        "burst_qps": m.burst_qps,
        "burst_span_s": m.burst_span_s,
        "burst_window_s": BURST_WINDOW_S,
        "threshold_qps": args.threshold,
        "burst_threshold_qps": args.max_burst_threshold,
        "window_s": window_s,
        "elapsed_s": m.elapsed_s,
        "sample_count": len(m.times),
        "sample_period_s": sample_period_s,
        "datagrams_total": m.datagrams_total,
        "slots": m.slots,
        "slots_seen": sorted(found_slots, key=slot_sort_key),
        "expected_slots": expected_slots,
        "slots_expected_missing": missing,
        "slots_listed_never_read": never,
        "pool_complete": not missing and not never,
        "coverage": coverage or {},
        "reserves": reserves or [],
        "name_prefix": prefix,
        "docker_host": args.docker_host,
        "resets": [
            {"slot": r.slot, "t_s": round(r.t, 3), "before": r.before,
             "after": r.after, "kind": r.kind}
            for r in m.resets
        ],
        "missing_samples": m.missing_samples if missing_samples is None
                          else missing_samples,
        "counts_all_udp": True,
        "measures": "Udp.OutDatagrams des conteneurs de runners (majorant du DNS)",
        "does_not_measure": [
            "le DNS cote Windows (instrument aveugle, mesure 2026-10-27)",
            "l'attribution au processus wslservice",
            "les requetes vers api.github.com elles-memes (compteur agrege par netns)",
        ],
        "diagnostics": diagnostics,
    }


def render_text(payload: dict, *, dry_run: bool = False) -> list[str]:
    tag = "[dns-rate]"
    lines: list[str] = []
    status = payload["status"]
    lines.append(f"{tag} compteurs UDP des conteneurs de runners -- MAJORANT du "
                 f"DNS (tout UDP sortant), pas la mesure des requetes vers "
                 f"api.github.com")
    if dry_run:
        lines.append(f"{tag} moteur epingle : {payload['docker_host']} ; "
                     f"{len(payload['slots_present'])} slot(s) vu(s) "
                     f"(prefixe {payload['name_prefix']}, "
                     f"{payload['expected_slots']} attendu(s)) : "
                     f"{', '.join(payload['slots_present']) or 'aucun'}")
        for name, value in payload["diagnostics"].items():
            lines.append(f"{tag} diagnostic {name} : {value}")
        if status == STATUS_WIRED:
            lines.append(f"{tag} cablage vu : --dry-run ne mesure RIEN, il "
                         f"n'autorise aucun verdict sur le debit")
        elif status == STATUS_NOT_APPLICABLE:
            lines.append(f"::notice::{tag} {status}: {payload['reason']}")
        elif status != STATUS_MEASURED:
            lines.append(f"::error::{tag} {status}: {payload['reason']}")
        return lines
    lines.append(f"{tag} moteur: {payload['docker_host']} ; "
                 f"{len(payload['slots_seen'])} slot(s) vu(s) par le listing, "
                 f"{len(payload['slots'])} lu(s) en compteur (prefixe "
                 f"{payload['name_prefix']}, {payload['expected_slots']} "
                 f"attendu(s))")
    if status == STATUS_NOT_APPLICABLE:
        lines.append(f"::notice::{tag} {status}: {payload['reason']}")
        for name, value in payload["diagnostics"].items():
            lines.append(f"{tag} diagnostic {name} : {value}")
        return lines
    if payload["sample_count"]:
        period = payload["sample_period_s"]
        period_txt = f"{period:.2f} s" if period is not None else "inconnu"
        lines.append(f"{tag} fenetre: {payload['elapsed_s']:.1f} s, "
                     f"{payload['sample_count']} echantillon(s), "
                     f"pas ~{period_txt}")
    if status != STATUS_MEASURED:
        lines.append(f"::error::{tag} {status}: {payload['reason']}")
        for name, value in payload["diagnostics"].items():
            lines.append(f"{tag} diagnostic {name} : {value}")
        return lines
    missing_expected = payload.get("slots_expected_missing") or []
    if missing_expected:
        lines.append(f"::warning::{tag} pool INCOMPLET : {len(missing_expected)} "
                     f"slot(s) attendu(s) et non vu(s) sur "
                     f"{payload['expected_slots']} -- la somme ne porte que sur "
                     f"les slots vivants : {', '.join(missing_expected)}")
    degraded = (payload.get("coverage") or {}).get("degraded") or []
    if degraded:
        by_slot = (payload.get("coverage") or {}).get("by_slot") or {}
        detail = ", ".join(
            f"{slot} ({by_slot.get(slot, {}).get('missing', '?')} manquant(s))"
            for slot in degraded)
        lines.append(f"::warning::{tag} couverture DEGRADEE : ces slots ont ete "
                     f"lus sur moins de la moitie de la fenetre -- {detail}")
    burst = payload["burst_qps"]
    if burst is None:
        lines.append(f"{tag} rafale: NON OBSERVABLE (moins de "
                     f"{BURST_WINDOW_S:.0f} s d'historique) -- le verdict ne "
                     f"porte que sur la moyenne")
    else:
        lines.append(f"{tag} rafale max: {burst:.2f} q/s sur "
                     f"{payload['burst_span_s']:.2f} s (seuil "
                     f"{payload['burst_threshold_qps']:.2f})")
    lines.append(f"{tag} debit moyen: {payload['average_qps']:.2f} q/s "
                 f"(seuil {payload['threshold_qps']:.2f}) ; "
                 f"{payload['datagrams_total']} datagramme(s) cumules")
    if payload["resets"]:
        kinds = {}
        for r in payload["resets"]:
            kinds[r["kind"]] = kinds.get(r["kind"], 0) + 1
        detail = ", ".join(f"{k}={v}" for k, v in sorted(kinds.items()))
        lines.append(f"{tag} {len(payload['resets'])} compteur(s) non monotone(s) "
                     f"({detail}) -- intervalles concernes exclus du debit, "
                     f"jamais moyennes")
    if payload["missing_samples"]:
        detail = ", ".join(f"{k}:{v}" for k, v in sorted(payload["missing_samples"].items()))
        lines.append(f"{tag} echantillons absents par slot (conteneur recycle ou "
                     f"arrete) : {detail}")
    # Les reserves sont rendues par les deux blocs dedies ci-dessus (pool,
    # couverture), qui portent plus de detail que leur resume ; le champ
    # `reserves` du payload les reprend pour un lecteur machine. Les afficher
    # une seconde fois ici doublerait chaque ligne.
    if payload["verdict"] in (STATUS_WARN, STATUS_RED):
        burst_txt = ("non observable" if burst is None else f"{burst:.2f} q/s")
        lines.append(f"::warning::{tag} {payload['verdict']} : debit UDP moyen "
                     f"{payload['average_qps']:.2f} q/s (seuil "
                     f"{payload['threshold_qps']:.2f}) et rafale {burst_txt} "
                     f"(seuil {payload['burst_threshold_qps']:.2f}) -- objectif "
                     f"de fermeture #22937 volet 5 : moyenne < 1 q/s")
    else:
        lines.append(f"{tag} verdict: {payload['verdict']}")
    for name, value in payload["diagnostics"].items():
        lines.append(f"{tag} diagnostic {name} : {value}")
    return lines
