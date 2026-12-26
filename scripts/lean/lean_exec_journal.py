#!/usr/bin/env python3
"""Journal durable des runs de l'organe Lean (#31773, point 3).

Pourquoi ce journal
-------------------
L'organe `lean_exec.py` laisse trois traces d'un run, et aucune ne survit a
sa mort :

- `runs/<run_id>.json`, le registre du run, est RETIRE en silence par
  `sweep_stale_runs` des que le pid de sa racine est mort sur l'hote ;
- `queue/<run_id>.json`, l'entree de file, est retiree de meme par
  `_sweep_stale_queue` ;
- `last_run.json` est ecrase par le run suivant, et n'est ecrit que par
  `_emit` -- un organe tue avant `_emit` n'y laisse rien.

Le cas fondateur (#31773) : un appelant recoit `rc=-2`, stdout et stderr
vides, apres 25,8 s. Rien, ensuite, ne permet de dire quel run est mort,
qui l'avait lance, ni s'il etait admis ou encore en file.

Ce module tient un journal en ajout seul, `runs_journal.jsonl`, dans le
repertoire d'etat de l'organe. Trois evenements par run :

- `debut` : des que l'organe a un `run_id` (avant l'admission), avec le pid
  de l'organe, celui de son parent, l'appelant et l'hote ;
- `fin` : au verdict rendu (`_emit`), avec statut, code de sortie, code de
  l'enfant, duree et raison ;
- `balaye` : quand un balayage retire un registre ou une entree de file
  dont le pid est mort -- la preuve qu'un run n'a pas fait son propre menage.

Un `debut` sans `fin` dont l'organe n'est plus vivant est un organe mort
sans verdict : `runs_sans_fin` le nomme, et la ligne de commande de ce
module le liste.

Ce que le journal ne fait PAS
-----------------------------
- Il ne dit pas POURQUOI l'organe est mort (tue de l'exterieur, plantage
  natif) : il dit QUE, QUAND et QUI.
- Il n'est pas atomique entre processus sous Windows : le mode ajout du CRT
  y place la fin de fichier puis ecrit, en deux temps. Deux organes qui
  ecrivent au meme instant peuvent produire une ligne illisible ; la lecture
  l'ignore et le compte (`illisibles`). Une rotation concurrente peut perdre
  la generation precedente. Le journal est un instrument de diagnostic
  borne, pas un registre transactionnel.
- Il ne leve jamais : un journal illisible ou un disque plein ne doivent pas
  faire echouer un run Lean. Chaque ecriture rend un booleen.

Ligne de commande
-----------------
    python scripts/lean/lean_exec_journal.py            # runs morts sans verdict
    python scripts/lean/lean_exec_journal.py --json
    python scripts/lean/lean_exec_journal.py --state-dir <rep>

Sortie 0 dans tous les cas lisibles : c'est un outil de lecture, pas un garde.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from collections.abc import Callable, Iterable
from pathlib import Path

NOM_JOURNAL = "runs_journal.jsonl"
# Au-dela, la generation courante devient `.1` (la precedente est perdue).
# 512 Kio a ~300 octets par evenement et 2 a 3 evenements par run : de
# l'ordre de 600 a 900 runs par generation, deux generations lues.
TAILLE_MAX = 512 * 1024

EVENEMENT_DEBUT = "debut"
EVENEMENT_FIN = "fin"
EVENEMENT_BALAYE = "balaye"

# Bornes de ce qui est recopie d'un run : le journal garde de quoi nommer
# le run, pas sa commande entiere ni un message d'erreur de plusieurs Kio.
ARGS_CMD_MAX = 8
RAISON_MAX = 400


def chemin_journal(state_dir: Path) -> Path:
    return Path(state_dir) / NOM_JOURNAL


def _horodatage() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def _cmd_bornee(cmd: Iterable[str] | None) -> list[str]:
    args = [str(a) for a in (cmd or [])]
    if len(args) <= ARGS_CMD_MAX:
        return args
    return args[:ARGS_CMD_MAX] + [f"... (+{len(args) - ARGS_CMD_MAX} args)"]


def _raison_bornee(raison: object) -> str | None:
    if raison is None:
        return None
    texte = str(raison)
    if len(texte) <= RAISON_MAX:
        return texte
    return texte[:RAISON_MAX] + " [...]"


# ---------------------------------------------------------------------------
# Construction des evenements (pure)
# ---------------------------------------------------------------------------

def evenement_debut(run_id: str, caller: str | None, cmd: Iterable[str],
                    host: str, organe_pid: int, organe_ppid: int) -> dict:
    return {
        "evenement": EVENEMENT_DEBUT,
        "ts": _horodatage(),
        "run_id": run_id,
        "host": host,
        "organe_pid": organe_pid,
        "organe_ppid": organe_ppid,
        "caller": caller,
        "cmd": _cmd_bornee(cmd),
    }


def evenement_fin(result: dict) -> dict:
    return {
        "evenement": EVENEMENT_FIN,
        "ts": _horodatage(),
        "run_id": result.get("run_id"),
        "status": result.get("status"),
        "exit_code": result.get("exit_code"),
        "child_exit_code": result.get("child_exit_code"),
        "duration_s": result.get("duration_s"),
        "reason": _raison_bornee(result.get("reason")),
    }


def evenement_balaye(run_id: str, record: dict, famille: str) -> dict:
    return {
        "evenement": EVENEMENT_BALAYE,
        "ts": _horodatage(),
        "run_id": run_id,
        "famille": famille,
        "pid": record.get("pid"),
        "host": record.get("host"),
        "caller": record.get("caller"),
        "depuis": record.get("started_utc") or record.get("since_utc"),
    }


# ---------------------------------------------------------------------------
# Ecriture et lecture (effets bornes, jamais d'exception)
# ---------------------------------------------------------------------------

def ajouter(state_dir: Path, evenement: dict) -> bool:
    """Ajoute une ligne au journal ; rend False au lieu de lever."""
    try:
        chemin = chemin_journal(state_dir)
        chemin.parent.mkdir(parents=True, exist_ok=True)
        try:
            if chemin.stat().st_size > TAILLE_MAX:
                os.replace(chemin, chemin.with_name(NOM_JOURNAL + ".1"))
        except OSError:
            # Absent, ou ouvert par un autre organe (Windows refuse alors
            # le renommage) : la rotation attend le prochain ajout, l'evenement
            # courant s'ecrit quand meme.
            pass
        ligne = json.dumps(evenement, ensure_ascii=False, default=str) + "\n"
        fd = os.open(str(chemin), os.O_WRONLY | os.O_APPEND | os.O_CREAT,
                     0o644)
        try:
            os.write(fd, ligne.encode("utf-8"))
        finally:
            os.close(fd)
        return True
    except (OSError, TypeError, ValueError):
        return False


def debut(state_dir: Path, run_id: str, caller: str | None,
          cmd: Iterable[str], host: str) -> bool:
    return ajouter(state_dir, evenement_debut(
        run_id, caller, cmd, host, os.getpid(), os.getppid()))


def fin(state_dir: Path, result: dict) -> bool:
    return ajouter(state_dir, evenement_fin(result))


def balaye(state_dir: Path, run_id: str, record: dict, famille: str) -> bool:
    return ajouter(state_dir, evenement_balaye(run_id, record, famille))


def lire(state_dir: Path) -> tuple[list[dict], int]:
    """Evenements des deux generations, la plus ancienne d'abord, et le
    nombre de lignes illisibles ignorees."""
    evenements: list[dict] = []
    illisibles = 0
    base = chemin_journal(state_dir)
    for chemin in (base.with_name(NOM_JOURNAL + ".1"), base):
        try:
            texte = chemin.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for ligne in texte.splitlines():
            if not ligne.strip():
                continue
            try:
                ev = json.loads(ligne)
            except ValueError:
                illisibles += 1
                continue
            if isinstance(ev, dict) and ev.get("run_id"):
                evenements.append(ev)
            else:
                illisibles += 1
    return evenements, illisibles


# ---------------------------------------------------------------------------
# Analyse (pure)
# ---------------------------------------------------------------------------

def runs_sans_fin(evenements: Iterable[dict],
                  organe_vivant: Callable[[int], bool] | None = None,
                  host: str | None = None) -> list[dict]:
    """Les `debut` sans `fin` du meme `run_id`, du plus ancien au plus recent.

    Avec `organe_vivant` et `host`, un run dont l'organe tourne encore sur
    CET hote est retire : il n'a pas encore rendu son verdict, il n'est pas
    mort. Un run d'un autre hote est garde (son pid n'est pas comparable ici).
    Un pid recycle par un autre processus fait passer un run mort pour
    vivant : l'erreur va dans le sens prudent, un run omis, jamais un run
    vivant declare mort.

    Chaque run rendu porte `balayages` : les familles (`runs`, `queue`) dont
    un balayage a retire la trace, preuve que l'organe n'a pas fait son
    propre menage.
    """
    debuts: dict[str, dict] = {}
    finis: set[str] = set()
    balayages: dict[str, list[str]] = {}
    for ev in evenements:
        rid = ev.get("run_id")
        nature = ev.get("evenement")
        if nature == EVENEMENT_DEBUT:
            debuts[rid] = ev
        elif nature == EVENEMENT_FIN:
            finis.add(rid)
        elif nature == EVENEMENT_BALAYE:
            balayages.setdefault(rid, []).append(str(ev.get("famille")))
    morts = []
    for rid, ev in debuts.items():
        if rid in finis:
            continue
        if (organe_vivant is not None and host is not None
                and ev.get("host") == host):
            try:
                if organe_vivant(int(ev.get("organe_pid") or -1)):
                    continue
            except (TypeError, ValueError):
                pass
        mort = dict(ev)
        mort["balayages"] = sorted(set(balayages.get(rid, [])))
        morts.append(mort)
    morts.sort(key=lambda e: str(e.get("ts")))
    return morts


def lignes_rapport(morts: list[dict], illisibles: int) -> list[str]:
    if not morts:
        lignes = ["Aucun run de l'organe mort sans verdict dans le journal."]
    else:
        lignes = [f"{len(morts)} run(s) de l'organe sans verdict :"]
        for m in morts:
            balayes = ",".join(m.get("balayages") or []) or "-"
            lignes.append(
                "  {ts}  run {rid}  appelant={caller}  organe pid={pid} "
                "(parent {ppid})  hote={host}  balaye={bal}".format(
                    ts=m.get("ts"), rid=m.get("run_id"),
                    caller=m.get("caller"), pid=m.get("organe_pid"),
                    ppid=m.get("organe_ppid"), host=m.get("host"),
                    bal=balayes))
    if illisibles:
        lignes.append(f"({illisibles} ligne(s) illisible(s) ignoree(s))")
    return lignes


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Liste les runs de l'organe Lean morts sans verdict.")
    parser.add_argument("--state-dir", default=None,
                        help="repertoire d'etat (defaut : celui de l'organe)")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import lean_exec  # import tardif : l'organe importe ce module

    state = Path(args.state_dir) if args.state_dir else lean_exec.state_dir()
    evenements, illisibles = lire(state)
    morts = runs_sans_fin(evenements, lean_exec.pid_alive,
                          lean_exec.host_id())
    if args.json:
        print(json.dumps({"journal": str(chemin_journal(state)),
                          "evenements": len(evenements),
                          "illisibles": illisibles,
                          "sans_fin": morts}, indent=2, ensure_ascii=False))
    else:
        for ligne in lignes_rapport(morts, illisibles):
            print(ligne)
    return 0


if __name__ == "__main__":
    sys.exit(main())
