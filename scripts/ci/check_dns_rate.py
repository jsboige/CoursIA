#!/usr/bin/env python3
"""Organe de mesure du debit de requetes UDP des conteneurs de runners (#22937, volet 5.1).

CE QUE CE SCRIPT EXISTE POUR MESURER
------------------------------------
L'objectif de fermeture du volet 5 de #22937 (et de Maintenance#196) est un
debit DNS vers `api.github.com` **inferieur a 1 requete par seconde**. Aucun
organe du depot ne mesurait ce debit : ce fichier est le premier, et il commence
par dire ce qu'il mesure VRAIMENT.

Le parc de runners ephemeres d'ai-01 est un ensemble de conteneurs Docker dans
WSL2 (14 slots `myia-ai-01-wsl-1..14`, image `coursia-linux-runner:2.338.0`),
pas des processus Windows. Chacun porte son propre network namespace, donc son
propre `/proc/net/snmp`. On releve la colonne `Udp: ... OutDatagrams` DANS
chaque conteneur, on l'echantillonne periodiquement, et on somme les deltas des
14 slots.

CE QUE CE COMPTEUR EST -- ET CE QU'IL N'EST PAS
-----------------------------------------------
`Udp.OutDatagrams` compte **tout** l'UDP sortant du conteneur, pas les seules
requetes DNS. C'est donc un **MAJORANT** du debit DNS, et un **substitut** a la
mesure directe des requetes vers `api.github.com` -- jamais cette mesure. Un
reseau sain affiche un debit UDP proche du debit DNS (l'agent runner ne fait
que du HTTPS et de la resolution, et le DNS du conteneur passe par le proxy WSL
`nameserver 10.255.255.254`, sans `nscd` ni `systemd-resolved` dans l'image :
pas de cache DNS applicatif). Mais un pic UDP d'une autre nature serait compte
comme du DNS : c'est le prix de la seule voie qui repond sans root, et c'est
ecrit dans la sortie, pas seulement ici.

CE QUE L'ORGANE NE MESURE PAS (dit explicitement, jamais comble par un zero)
---------------------------------------------------------------------------
  - le DNS cote Windows : `Get-DnsClientCache` rend 0 entree alors qu'un
    enregistrement valide existe (TTL 49 mesure) et `wslservice` ne porte
    aucune connexion :443 etipee -- toute mesure cote Windows est AVEUGLE ;
  - l'attribution au processus `wslservice` ;
  - les requetes vers `api.github.com` elles-memes : on ne lit pas les
    paquets, on lit un compteur agregе par network namespace ;
  - les jobs deja termines : seuls comptent les conteneurs vivants pendant la
    fenetre. Un conteneur recree repart de zero.

LE PIEGE DES DEUX MOTEURS DOCKER -- ET POURQUOI LA DEFAITE EST UN ROUGE
----------------------------------------------------------------------
ai-01 porte DEUX moteurs : le contexte `default` (`/var/run/docker.sock`,
Docker Desktop) et le dockerd natif (`unix:///var/run/docker-ce.sock`), qui est
celui des runners. Un `docker ps` naif sur le mauvais moteur rend ZERO conteneur
runner -- et un organe qui lirait ce zero comme « 0 requete par seconde »
afficherait un vert total sur une mesure jamais faite. C'est le defaut que ce
script existe pour rendre impossible :

  - le moteur est epingle explicitement (`DOCKER_HOST=unix:///var/run/docker-ce.sock`) ;
  - socket absent, `docker ps` en echec, zero conteneur de runner alors que des
    slots sont attendus, ou aucun compteur lisible : verdict `UNREADABLE`,
    code retour 2, et le motif est ecrit -- JAMAIS `OK` ;
  - en diagnostic seulement (le verdict ne change pas), l'organe sonde le
    moteur par defaut et rapporte combien de slots il y voit : « 0 ici, 14
    la-bas » nomme la mauvaise pince au lieu de la laisser deviner.

METHODE DE MESURE
-----------------
Par echantillon : un `docker ps` (noms + IDs) puis un `docker exec <slot> cat
/proc/net/snmp` par slot vivant. Pourquoi un seul point final ne suffit pas :
une moyenne sur la fenetre masque une rafale. Le compteur est donc releve a
intervalle regulier (1 s par defaut), et l'organe restitue DEUX nombres :

  - `average_qps` : datagrammes cumules / duree reelle de la fenetre ;
  - `burst_qps`   : maximum du debit sur une fenetre glissante de 5 s.

La fenetre glissante retient, pour chaque echantillon, l'intervalle dont la
duree est la PLUS PROCHE de 5 s (et non le plus court disponible) : choisir le
plus court sur-reporterait des micro-intervalles de 1 s, choisir le plus long
diluerait la rafale. La duree effectivement utilisee est publiee (`burst_span_s`)
pour que le lecteur sache a quoi se rapporte le chiffre. Une rafale n'est
evaluee qu'une fois 5 s d'historique accumulees ; sur une fenetre plus courte,
`burst_qps` vaut `null` et le verdict ne porte que sur la moyenne -- un zero
serait ici un chiffre fabrique.

Un compteur qui RECULE n'est pas un debit negatif : c'est un conteneur recree
(le nom est reutilise, le compteur repart de 0). Ces evenements sont listes dans
`resets` avec leur nature (`recycle` quand l'ID du conteneur a change, `reset`
quand seul le compteur a recule), et l'intervalle qui les contient ne contribue
PAS au debit (il est incomplet par construction). Le biais est donc une
sous-estimation declaree, jamais un chiffre invente.

Le cout d'un echantillon est un `docker exec` par slot vivant (~30-80 ms
chacun) : a 14 slots, un tour coute ~1-2 s et l'intervalle effectif derive. Les
horodatages sont pris au MILIEU de chaque tour et le debit est calcule sur les
durees reelles, donc la mesure reste exacte ; seule la granularite
d'observation de la rafale est celle du tour. Ce cout est publie (`sample_period_s`).

VERDICT ET CODES DE RETOUR
--------------------------
Alignes sur les autres organes du depot (`gh_queue_health.py` : 0/1/2) :

  - `OK`          : moyenne < seuil ET rafale < seuil de rafale ............ 0
  - `WARN`        : un des deux seuils atteint .............................. 1
  - `RED`         : le rapport au seuil atteint 5x (moyenne ou rafale) ...... 1
  - `UNREADABLE`  : rien n'a pu etre mesure (moteur, socket, slots, exec) ... 2
  - `NOT_APPLICABLE` : le parc de runners n'est pas attendu sur cette machine 3
  - `WIRED`       : `--dry-run` seulement : cablage vu, aucune mesure ...... 0

Une mesure `MEASURED` ne rend `OK` qu'a deux conditions de plus, AJOUTEES au
calcul des deux seuils (un `OK` par les seuils seules etait le defaut) :

  - COUVERTURE : un slot present sur la fenetre doit avoir ete lu sur plus de
    la moitie des echantillons. Si AUCUN slot ne l'est, la fenetre est
    `UNREADABLE` -- presque rien n'a ete lu, ce n'est pas une mesure ; si une
    PARTIE seulement l'est, le verdict est au moins `WARN` et les slots
    degrades sont nommes dans `coverage` ;
  - POOL COMPLET : les slots attendus et non vus sont nommes
    (`slots_expected_missing`), et un pool incomplet rend au moins `WARN` : la
    somme ne porte alors que sur les slots vivants, et la comparer telle quelle
    a l'objectif de la flotte entiere serait un chiffre trompeur.

Ces deux reserves ne remplacent jamais le calcul : elles ne peuvent que
durcir le verdict (`effective_verdict`), jamais l'adoucir.

HORS ai-01
----------
`myia-ai-01-wsl` et 14 slots sont le parc d'ai-01. Sur une autre machine, et
sans `--name-prefix` ni `--expected-slots` (ni leur variable d'environnement)
explicites, l'organe rend `NOT_APPLICABLE` (code 3) : un parc qui n'existe pas
la-bas n'est pas une panne. Declarer les deux options declare un parc et
reactive la mesure.

INVOCATION
----------
Depuis Windows, l'organe tourne DANS la distrib Ubuntu (c'est la seule voie ou
docker et `/proc/net/snmp` des conteneurs sont joignables) :

    wsl -d Ubuntu -- python3 /mnt/d/CoursIA/scripts/ci/check_dns_rate.py --window 15
    wsl -d Ubuntu -- python3 /mnt/d/CoursIA/scripts/ci/check_dns_rate.py --window 60 --json
    wsl -d Ubuntu -- python3 /mnt/d/CoursIA/scripts/ci/check_dns_rate.py --dry-run

Depuis un shell deja dans WSL, ou en CI Linux :

    python3 scripts/ci/check_dns_rate.py --window 60

Le chemin `/mnt/d/CoursIA` est celui du clone principal sur ai-01 ; depuis un
worktree, remplacer par son propre chemin (`/mnt/d/CoursIA-<suffixe>`).
Depuis Git Bash (MSYS), passer la commande a `bash -lc` plutot qu'en argument
direct : MSYS reecrit les arguments de forme `/mnt/...` en chemins Windows et
le fichier devient introuvable (`wsl -d Ubuntu -- bash -lc 'python3 ...'`).
Aucune dependance externe : bibliotheque standard uniquement (le depot interdit
`requests` dans ses organes).

PROTOCOLE DE REFERENCE (Maintenance#196)
----------------------------------------
1. `--dry-run` d'abord : etat du moteur epingle et liste des slots vus.
2. `--window 60` (defaut) en regime normal, a poster tel quel avec son JSON.
3. Une mesure sous 5 s ne prouve rien de la rafale : `burst_qps` sera `null`.
4. Le chiffre a comparer a « 1 requete/s » est `average_qps`, en sachant qu'il
   MAJORE le DNS. `burst_qps` repond a l'autre question (le backoff et le
   jitter de `supervise.sh` dispersent-ils les rafales ?).
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time

# #26364 (tranche T7) : la couche de DECISION du debit sort dans
# `scripts/ci/dns_rate_decision.py`, un module PUR (ni disque, ni reseau, ni
# horloge, ni journal). L'organe garde ses noms publics pour les appelants
# d'AVANT : ils ne changent pas d'une ligne.
from dns_rate_decision import (
    BURST_WINDOW_S,
    DEFAULT_EXPECTED_SLOTS,
    DEFAULT_NAME_PREFIX,
    MISSING_SAMPLES_MAX_FRACTION,
    PARC_MACHINE,
    RED_FACTOR,
    STATUS_MEASURED,
    STATUS_NOT_APPLICABLE,
    STATUS_OK,
    STATUS_RED,
    STATUS_UNREADABLE,
    STATUS_WARN,
    STATUS_WIRED,
    Measurement,
    Reset,
    Sample,
    _closest_span,
    build_payload,
    coverage_report,
    decide_status,
    degraded_slots,
    effective_verdict,
    expected_missing_slots,
    fold_samples,
    is_slot_name,
    missing_fraction,
    normalize_machine,
    parc_expected_on,
    parse_snmp_udp_out_datagrams,
    pool_applicability,
    render_text,
    resolve_pool,
    slot_sort_key,
    verdict,
    window_is_unreadable,
)

DEFAULT_DOCKER_HOST = "unix:///var/run/docker-ce.sock"
# Chemin du socket du moteur NATIF, distinct de DOCKER_HOST pour deux raisons :
# l'existence du fichier se lit sans docker, et l'URL peut etre surchargee
# (tcp://) alors que le diagnostic de socket reste pertinent sur unix://.
DEFAULT_SOCKET_PATH = "/var/run/docker-ce.sock"
DEFAULT_WINDOW_S = 60.0
DEFAULT_INTERVAL_S = 1.0
DEFAULT_THRESHOLD_QPS = 1.0
DEFAULT_BURST_THRESHOLD_QPS = 10.0
DEFAULT_SNMP_PATH = "/proc/net/snmp"

EXIT_OK = 0
EXIT_WARN = 1
EXIT_UNREADABLE = 2
EXIT_NOT_APPLICABLE = 3


# ---------------------------------------------------------------------------
# Machine hote et garde de plateforme (lisent l'environnement)
# ---------------------------------------------------------------------------

def machine_name() -> str:
    """Nom de la machine hote, sans dependance a `platform` pour les tests."""
    for var in ("COMPUTERNAME", "HOSTNAME", "NODENAME"):
        value = os.environ.get(var)
        if value:
            return value
    try:
        import socket

        return socket.gethostname()
    except OSError:  # pragma: no cover -- defensif
        return ""


def windows_unix_socket_guard(docker_host: str | None,
                              *, is_windows: bool | None = None) -> str:
    """Motif de non-mesure quand python Windows ne peut pas joindre un socket unix.

    Le `UNREADABLE` etait deja rendu (le socket n'existe pas vu de Windows),
    mais son motif parlait d'un dockerd muet : la cause reelle est la
    plateforme, et elle se nomme. Rend une chaine vide quand la question ne se
    pose pas (hote non Windows, ou endpoint tcp://).
    """
    if is_windows is None:
        is_windows = sys.platform.startswith("win")
    if not is_windows or not docker_host or not docker_host.startswith("unix://"):
        return ""
    return (f"python Windows ne peut pas joindre le socket {docker_host} : "
            f"lancer l'organe dans WSL "
            f"(`wsl -d Ubuntu -- python3 ...`) ou pointer --docker-host sur un "
            f"endpoint tcp:// ; aucun compteur n'a ete lu")


def docker_env(docker_host: str | None) -> dict[str, str]:
    """Environnement enfant, avec le moteur EPINGLE (ou explicitement defaut).

    `docker_host=None` RETIRE `DOCKER_HOST` herite : sans cela, une machine qui
    exporte le socket natif dans son shell ferait croire au diagnostic « moteur
    par defaut » qu'il regarde Docker Desktop alors qu'il regarde deja le bon.
    """
    env = dict(os.environ)
    if docker_host:
        env["DOCKER_HOST"] = docker_host
    else:
        env.pop("DOCKER_HOST", None)
    return env


def run_cmd(cmd: list[str], docker_host: str | None,
            timeout_s: float = 15.0) -> tuple[int | None, str, str]:
    """Execute une commande docker ; `rc=None` signifie « non invoquable »."""
    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True, encoding="utf-8",
            errors="replace", timeout=timeout_s, check=False,
            env=docker_env(docker_host),
        )
    except FileNotFoundError:
        return None, "", "docker introuvable dans le PATH"
    except subprocess.TimeoutExpired:
        return None, "", f"delai depasse ({timeout_s:.0f} s) : {' '.join(cmd)}"
    except OSError as exc:  # pragma: no cover -- defensif
        return None, "", f"invoquer docker a echoue : {exc}"
    return proc.returncode, proc.stdout, proc.stderr


def list_slots(docker_host: str | None, prefix: str,
               run=run_cmd) -> tuple[dict[str, str], str | None]:
    """Conteneurs de runner vivants -> `{nom: id}`, plus un motif d'echec eventuel.

    `run` est injectable : les tests exercent le chemin « moteur absent » avec
    un faux executeur, sans Docker ni machine.
    """
    code, out, err = run(["docker", "ps", "--format", "{{.Names}}\t{{.ID}}"],
                         docker_host)
    if code is None:
        return {}, err or "docker n'a pas pu etre invoque"
    if code != 0:
        return {}, (f"docker ps a echoue (rc={code}) : "
                    f"{(err or out).strip()[:300] or 'sans message'}")
    slots: dict[str, str] = {}
    for line in out.splitlines():
        parts = line.split("\t")
        name = parts[0].strip()
        if not name or not is_slot_name(name, prefix):
            continue
        slots[name] = parts[1].strip() if len(parts) > 1 else ""
    return slots, None


def read_udp_out_datagrams(slot: str, docker_host: str | None,
                           snmp_path: str = DEFAULT_SNMP_PATH,
                           run=run_cmd) -> tuple[int | None, str]:
    """Compteur UDP sortant DU CONTENEUR (son network namespace), ou motif d'echec."""
    code, out, err = run(["docker", "exec", slot, "cat", snmp_path], docker_host)
    if code is None:
        return None, err or "docker exec non invocable"
    if code != 0:
        return None, (f"docker exec a echoue (rc={code}) : "
                      f"{(err or out).strip()[:200] or 'sans message'}")
    value = parse_snmp_udp_out_datagrams(out)
    if value is None:
        return None, f"Udp.OutDatagrams illisible dans {snmp_path}"
    return value, ""


def count_slots_on_default_engine(prefix: str, run=run_cmd) -> int | None:
    """Diagnostic : combien de slots le moteur PAR DEFAUT voit.

    Ne change jamais le verdict. Sert a nommer la mauvaise pince : « 0 sur le
    moteur natif, 14 sur le moteur par defaut » designe le piege des deux
    moteurs d'ai-01 sans que le lecteur ait a le deviner.
    """
    slots, err = list_slots(None, prefix, run=run)
    if err:
        return None
    return len(slots)


def measure(docker_host: str | None, prefix: str, window_s: float, interval_s: float,
            snmp_path: str = DEFAULT_SNMP_PATH, run=run_cmd,
            sleep=time.sleep, clock=time.monotonic
            ) -> tuple[Measurement, str, str, dict[str, str]]:
    """Echantillonne les compteurs pendant `window_s`.

    Rend `(mesure, erreur_de_listing, note_par_slot, slots_vus)` :

      - un echec de LISTING arrete la mesure et remonte en tete : sans listing,
        on ne sait pas quels conteneurs existent, donc la suite serait une
        mesure sur un perimetre inconnu ;
      - un echec de `docker exec` sur UN slot est compte pour ce slot et la
        mesure continue (les autres slots restent mesurables) ; le premier motif
        remonte en NOTE, pour le diagnostic, jamais comme verdict -- si aucun
        compteur n'a ete lu, `counters_read` vaut 0 et c'est ce fait-la qui
        conclut UNREADABLE ;
      - `slots_vus` est l'UNION des listings de la fenetre : c'est ce que
        `docker ps` a vu, distinct de `mesure.slots` (les slots dont le compteur
        a effectivement ete lu). Les deux different des qu'un `exec` echoue, et
        les confondre nommait la mauvaise cause de non-mesure.
    """
    samples: list[Sample] = []
    seen_slots: dict[str, str] = {}
    slot_note = ""
    t0 = clock()
    while True:
        started = clock() - t0
        slots, err = list_slots(docker_host, prefix, run=run)
        if err:
            return fold_samples(samples), err, slot_note, seen_slots
        seen_slots.update(slots)
        counters: dict[str, int] = {}
        ids: dict[str, str] = {}
        for name in sorted(slots, key=slot_sort_key):
            value, why = read_udp_out_datagrams(name, docker_host, snmp_path, run=run)
            if value is None:
                if not slot_note:
                    slot_note = f"{name} : {why}"
                continue
            counters[name] = value
            ids[name] = slots[name]
        # Horodatage au MILIEU du tour : les compteurs ne sont pas lus au meme
        # instant, et dater le releve au debut surestimerait chaque intervalle
        # du cout du tour.
        finished = clock() - t0
        samples.append(Sample((started + finished) / 2.0, counters, ids))
        if finished >= window_s:
            break
        target = min(started + interval_s, window_s)
        wait = target - finished
        if wait > 0:
            sleep(wait)

    measurement = fold_samples(samples)
    measurement.counters_read = max((len(s.counters) for s in samples), default=0)
    return measurement, "", slot_note, seen_slots


def socket_present_for(docker_host: str | None) -> bool | None:
    """Existence du socket du moteur epingle, sans appeler docker.

    `None` quand l'endpoint n'est pas un socket unix (tcp://) : la question ne
    se pose alors pas. Un `False` est un fait mesure (le fichier n'existe pas),
    pas une hypothese.
    """
    if not docker_host or not docker_host.startswith("unix://"):
        return None
    path = docker_host[len("unix://"):] or DEFAULT_SOCKET_PATH
    return os.path.exists(path)



# ---------------------------------------------------------------------------
# Entree
# ---------------------------------------------------------------------------

def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(
        description="Mesure le debit de requetes UDP des conteneurs de runners "
                    "(majorant du DNS) -- #22937 volet 5.1 / Maintenance#196.",
        epilog="Depuis Windows : wsl -d Ubuntu -- python3 "
               "/mnt/d/CoursIA/scripts/ci/check_dns_rate.py --window 15")
    ap.add_argument("--window", type=float,
                    default=float(os.environ.get("DNS_RATE_WINDOW", DEFAULT_WINDOW_S)),
                    help=f"duree de la mesure, en secondes (defaut "
                         f"{DEFAULT_WINDOW_S:.0f}) ; sous "
                         f"{BURST_WINDOW_S:.0f} s la rafale n'est pas observable")
    ap.add_argument("--interval", type=float,
                    default=float(os.environ.get("DNS_RATE_INTERVAL", DEFAULT_INTERVAL_S)),
                    help=f"intervalle d'echantillonnage vise, en secondes "
                         f"(defaut {DEFAULT_INTERVAL_S:.0f}) ; le cout d'un tour "
                         f"(un docker exec par slot) peut l'allonger")
    ap.add_argument("--threshold", type=float,
                    default=float(os.environ.get("DNS_RATE_THRESHOLD", DEFAULT_THRESHOLD_QPS)),
                    help=f"seuil du debit MOYEN, en requetes/s (defaut "
                         f"{DEFAULT_THRESHOLD_QPS:.2f})")
    ap.add_argument("--max-burst-threshold", type=float,
                    default=float(os.environ.get("DNS_RATE_BURST_THRESHOLD",
                                                 DEFAULT_BURST_THRESHOLD_QPS)),
                    help=f"seuil du maximum glissant sur {BURST_WINDOW_S:.0f} s, "
                         f"en requetes/s (defaut {DEFAULT_BURST_THRESHOLD_QPS:.2f})")
    ap.add_argument("--docker-host", default=os.environ.get("DNS_RATE_DOCKER_HOST",
                                                            DEFAULT_DOCKER_HOST),
                    help="endpoint DOCKER_HOST du moteur NATIF (defaut "
                         f"{DEFAULT_DOCKER_HOST}) ; c'est ce pin qui evite le "
                         f"piege des deux moteurs")
    ap.add_argument("--name-prefix", default=None,
                    help=f"prefixe de nom des slots (defaut "
                         f"{DEFAULT_NAME_PREFIX}, le parc d'ai-01) ; le "
                         f"declarer sur une autre machine rend le parc "
                         f"applicable au lieu de NOT_APPLICABLE")
    ap.add_argument("--expected-slots", type=int, default=None,
                    help=f"slots attendus sur cette machine (defaut "
                         f"{DEFAULT_EXPECTED_SLOTS} sur {PARC_MACHINE}, 0 "
                         f"ailleurs) ; 0 conteneur vu alors que ce nombre est "
                         f"> 0 vaut UNREADABLE, jamais OK ; les slots attendus "
                         f"et non vus sont nommes et rendent au moins WARN")
    ap.add_argument("--snmp-path", default=DEFAULT_SNMP_PATH,
                    help=f"chemin du compteur DANS le conteneur (defaut "
                         f"{DEFAULT_SNMP_PATH})")
    ap.add_argument("--dry-run", action="store_true",
                    help="liste le moteur et les slots vus, sans mesurer")
    ap.add_argument("--json", action="store_true", help="sortie JSON du verdict")
    return ap.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    machine = machine_name()
    prefix, expected_slots, explicit_prefix, explicit_expected = resolve_pool(
        cli_expected_slots=args.expected_slots, cli_name_prefix=args.name_prefix,
        env=os.environ, machine=machine,
    )
    applicable, not_applicable_reason = pool_applicability(
        machine, explicit_expected=explicit_expected, explicit_prefix=explicit_prefix)
    guard = windows_unix_socket_guard(args.docker_host)

    if args.dry_run:
        payload = {
            "status": STATUS_WIRED,
            "reason": "",
            "docker_host": args.docker_host,
            "name_prefix": prefix,
            "expected_slots": expected_slots,
            "slots_present": [],
            "diagnostics": {},
        }
        if not applicable:
            payload["status"] = STATUS_NOT_APPLICABLE
            payload["reason"] = not_applicable_reason
        elif guard:
            payload["status"] = STATUS_UNREADABLE
            payload["reason"] = guard
        else:
            slots, err = list_slots(args.docker_host, prefix)
            # En dry-run, AUCUN `docker exec` n'a lieu : `dry_run=True` declare
            # le predicat « aucun compteur » hors sujet et le statut nominal
            # devient WIRED. Aucun compteur de synthese n'est fabrique pour
            # traverser la branche, et un dry-run ne peut donc pas se publier
            # comme MEASURED.
            status, reason = decide_status(
                read_error=err, socket_present=None,
                found_slots=len(slots), expected_slots=expected_slots,
                counters_read=0, dry_run=True,
            )
            payload["status"] = status
            payload["reason"] = reason
            payload["slots_present"] = sorted(slots, key=slot_sort_key)
            if not slots:
                payload["diagnostics"]["moteur par defaut"] = (
                    f"{count_slots_on_default_engine(prefix)} slot(s) vu(s)")
        if args.json:
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        else:
            for line in render_text(payload, dry_run=True):
                print(line)
        return {
            STATUS_WIRED: EXIT_OK,
            STATUS_NOT_APPLICABLE: EXIT_NOT_APPLICABLE,
        }.get(payload["status"], EXIT_UNREADABLE)

    if not applicable or guard:
        status = STATUS_NOT_APPLICABLE if not applicable else STATUS_UNREADABLE
        reason = not_applicable_reason if not applicable else guard
        not_measured_missing = expected_missing_slots({}, prefix, expected_slots)
        payload = {
            "status": status,
            "reason": reason,
            "verdict": None,
            "docker_host": args.docker_host,
            "name_prefix": prefix,
            "expected_slots": expected_slots,
            "slots_seen": [],
            "slots": [],
            "slots_expected_missing": not_measured_missing,
            "slots_listed_never_read": [],
            "pool_complete": not not_measured_missing,
            "coverage": {},
            "reserves": [],
            "sample_count": 0,
            "diagnostics": {},
        }
        if args.json:
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        else:
            for line in render_text(payload):
                print(line)
        return EXIT_UNREADABLE if status == STATUS_UNREADABLE else EXIT_NOT_APPLICABLE

    started = time.monotonic()
    m, listing_error, slot_note, seen_slots = measure(
        args.docker_host, prefix, args.window, args.interval,
        snmp_path=args.snmp_path,
    )
    elapsed_wall = time.monotonic() - started
    sample_period = m.elapsed_s / (len(m.times) - 1) if len(m.times) >= 2 else None

    # Les predicats de non-mesure, dans l'ordre ou ils rendent le verdict le plus
    # utile : socket absent, moteur injoignable, mauvais moteur (0 slot LISTE
    # pour N attendus), aucun compteur lisible. `found_slots` est le LISTING --
    # le passer depuis `m.slots` (compteurs lus) nommait « mauvais moteur » une
    # cause qui etait un `docker exec` en echec.
    status, status_reason = decide_status(
        read_error=listing_error or None,
        socket_present=socket_present_for(args.docker_host),
        found_slots=len(seen_slots),
        expected_slots=expected_slots,
        counters_read=m.counters_read,
    )
    if status == STATUS_MEASURED and not m.sufficient:
        status, status_reason = STATUS_UNREADABLE, (
            "moins de deux echantillons exploitables -- un debit ne se calcule "
            "pas sur un point unique (fenetre trop courte, ou tours trop lents)")

    # Couverture : une fenetre presque entierement non lue n'est pas une mesure.
    #
    # La couverture porte sur le LISTING, pas sur les seuls slots lus. Un slot
    # liste et jamais lu (le `docker exec` echoue a chaque tour) sortait de
    # TOUS les champs structures -- ni `coverage.by_slot`, ni
    # `missing_samples`, ni `slots_expected_missing` -- et laissait
    # `pool_complete: true` avec un `OK` a 0 q/s sur un parc incomplet : le
    # « zero non mesure » que le document promet de ne jamais rendre. Il
    # compte ici comme entierement manquant.
    never_read = [slot for slot in sorted(seen_slots, key=slot_sort_key)
                  if slot not in m.slots]
    coverage_slots = sorted(set(m.slots) | set(seen_slots), key=slot_sort_key)
    coverage_missing = dict(m.missing_samples)
    for slot in never_read:
        coverage_missing[slot] = len(m.times)
    coverage = coverage_report(coverage_missing, coverage_slots, len(m.times))
    if status == STATUS_MEASURED and window_is_unreadable(coverage):
        status = STATUS_UNREADABLE
        status_reason = (
            f"aucune serie n'a ete lue sur plus de la moitie de la fenetre "
            f"({len(coverage['degraded'])} slot(s) sur {len(coverage_slots)}, "
            f"{len(m.times)} echantillon(s)) -- une moyenne proche de zero "
            f"serait un chiffre non mesure, pas un debit calme")

    expected_missing = expected_missing_slots(seen_slots, prefix, expected_slots)

    reserves: list[str] = []
    verdict_value: str | None = None
    if status == STATUS_MEASURED:
        if coverage["degraded"]:
            names = ", ".join(coverage["degraded"])
            reserves.append(
                f"couverture degradee : {len(coverage['degraded'])} slot(s) lu(s) "
                f"sur moins de la moitie de la fenetre ({names}) -- leur debit "
                f"est sous-estime")
        if expected_missing:
            reserves.append(
                f"pool incomplet : {len(expected_missing)} slot(s) attendu(s) et "
                f"non vu(s) sur {expected_slots} -- la somme porte sur les "
                f"{len(seen_slots)} slot(s) vivants, pas sur la flotte entiere")
        if never_read:
            names = ", ".join(never_read)
            reserves.append(
                f"slot(s) liste(s) mais jamais lu(s) : {names} -- leur debit "
                f"n'a pas ete mesure, il ne peut pas compter pour un calme")
        verdict_value = effective_verdict(
            verdict(m.average_qps, m.burst_qps,
                    args.threshold, args.max_burst_threshold),
            coverage_degraded=bool(coverage["degraded"]),
            pool_incomplete=bool(expected_missing) or bool(never_read),
        )

    diagnostics: dict[str, object] = {}
    if slot_note:
        diagnostics["compteur par slot"] = slot_note
    if status != STATUS_MEASURED:
        diagnostics["moteur par defaut"] = (
            f"{count_slots_on_default_engine(prefix)} slot(s) vu(s) "
            f"(moteur epingle : {len(seen_slots)} slot(s) au listing)")
        if sample_period:
            diagnostics["duree du tour"] = f"{sample_period:.2f} s"

    payload = build_payload(
        status=status, reason=status_reason, m=m, args=args, found_slots=seen_slots,
        prefix=prefix, window_s=args.window,
        sample_period_s=sample_period, diagnostics=diagnostics,
        expected_slots=expected_slots, verdict_value=verdict_value,
        coverage=coverage, reserves=reserves, expected_missing=expected_missing,
        never_read=never_read, missing_samples=coverage_missing,
    )
    payload["wall_s"] = elapsed_wall
    payload["machine"] = normalize_machine(machine)

    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        for line in render_text(payload):
            print(line)

    if status != STATUS_MEASURED:
        return EXIT_UNREADABLE
    return EXIT_OK if payload["verdict"] == STATUS_OK else EXIT_WARN


if __name__ == "__main__":
    sys.exit(main())
