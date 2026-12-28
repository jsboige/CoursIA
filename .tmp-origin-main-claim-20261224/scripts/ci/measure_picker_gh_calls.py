#!/usr/bin/env python3
"""Mesure les appels `gh` du tapis (picker), par phase (#24823).

Le critere 1 de l'issue 24823 -- « 0 appel `gh` dans la boucle de tirage,
sur un tirage de 50 grains, mesure de la meme facon que la mesure du body »
-- n'a jamais eu de temoin dans le depot : le compteur `loop_gh_calls`
n'existe nulle part (`scripts/pick_idle_grain.py` ne compte rien) et la
mesure de reference du 05/11 a ete faite avec un harnais hors depot.

Cet organe rend la mesure REPRODUCTIBLE et versionnee :

- il enveloppe `subprocess.run` et note chaque appel `gh` avec la PILE
  d'appels (noms de fonctions), ce qui permet de classer l'appel dans une
  phase sans instrumenter les 27 sites d'appel de `subprocess.run` du
  picker (`scripts/pick_idle_grain.py`, comptes par AST : `ast.Call` dont
  `func.attr == "run"`) ;
- il sait rejouer la VOIE LEGACY (sondes par candidat sur le reseau) en
  neutralisant les trois precharges locaux, pour comparer la sortie de
  l'ancienne et de la nouvelle voie sur le meme pool ;
- il rend un JSON : total, par phase, par appelant, par commande, et le
  detail des appels survenus dans la boucle de tirage.

Le classement des phases est fait sur la PILE, pas sur une etiquette
posee a la main : une appel emise dans la boucle est reconnaissable a la
presence du cadre de la boucle (`belt_pick_with_replacements`) dans sa
pile, quel que soit le nombre de fonctions intermediaires.

La PILE seule ne suffit pas : un appel `gh` emis par un THREAD du pool
pendant que la boucle tourne a pour pile la tache de ce thread, jamais
le cadre de la boucle -- il serait donc classe `amont`, sous-compte,
et le critere 1 serait declare tenu a tort (fail-OPEN). L'organe pose
donc un MARQUEUR DE PHASE a l'entree de la boucle (`threading.local`) et
classe `indetermine` tout appel emis par un autre thread tant que la
boucle tourne : le critere 1 n'est alors pas declare tenu (fail-CLOSED).

Usage :

    python scripts/ci/measure_picker_gh_calls.py --lane myia-ai-01:CoursIA-2 \
        --grains 50 --out .tmp/gh_calls_new.json --picker-stdout .tmp/pick_new.json

    python scripts/ci/measure_picker_gh_calls.py --lane myia-ai-01:CoursIA-2 \
        --grains 50 --legacy --out .tmp/gh_calls_legacy.json \
        --picker-stdout .tmp/pick_legacy.json
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import threading
import time

#: Marqueur de phase PAR THREAD (R2) : le thread qui entre dans la boucle
#: de tirage y pose son identifiant ; les autres threads n'y voient rien.
_PHASE = threading.local()

#: Etat GLOBAL de la boucle : « la boucle tourne-t-elle, et dans quel
#: thread ? ». Il est consultable par TOUT thread -- c'est lui qui permet
#: de detecter un appel emis par un thread du pool PENDANT la boucle.
_LOOP = {"active": False, "thread_id": None, "depth": 0, "entries": 0}
_LOOP_LOCK = threading.Lock()

# Cadre de la BOUCLE de tirage du picker : un appel `gh` dont la pile le
# contient est un appel de la boucle (le critere 1 de #24823).
LOOP_FRAMES = {"belt_pick_with_replacements"}

# Cadres de l'AMONT : phases de chargement / reseau / lecture des claims.
UPSTREAM_FRAMES = {
    "fetch_pool",
    "fetch_visits",
    "fetch_series_visits",
    "fetch_merged",
    "fetch_merged_prs_since",
    "merged_prs_index",
    "_precharge_reopen_events",
    "_complete_open_prs",
    "check_claims",
    "red_backlog",
}

# Sous-phases amont : le premier cadre trouve en remontant la pile donne le
# nom de la phase ou l'appel a ete emis.
SUBPHASE_FRAMES = {
    "fetch_pool": "chargement_pool",
    "fetch_visits": "chargement_pool",
    "fetch_series_visits": "chargement_pool",
    "fetch_merged": "reseau_prs_mergees",
    "merged_prs_index": "reseau_prs_mergees",
    "_precharge_reopen_events": "reseau_reouverture",
    "_complete_open_prs": "reseau_prs_ouvertes",
    "check_claims": "lecture_claims",
    "latest_claim_stamp": "lecture_claims",
    "red_backlog": "garde_rouge_wip",
}

# Les trois sondes PAR CANDIDAT (les appelants de `gh` du critere 1).
PROBE_FRAMES = {
    "merged_pr_signal",
    "_reopen_events",
    "open_cover_signal",
    "open_cover_signal_complete",
}


def _is_gh_call(cmd) -> bool:
    """Vrai si la commande lance `gh`."""
    if isinstance(cmd, str):
        head = cmd.strip().split(" ", 1)[0]
    elif isinstance(cmd, (list, tuple)) and cmd:
        head = str(cmd[0])
    else:
        return False
    base = os.path.basename(head).lower()
    return base in {"gh", "gh.exe"}


def _command_shape(cmd) -> str:
    """Signature lisible de la commande : `gh pr list --search`, etc."""
    if isinstance(cmd, str):
        parts = cmd.split()
    elif isinstance(cmd, (list, tuple)):
        parts = [str(x) for x in cmd]
    else:
        return "<inconnu>"
    if not parts:
        return "<vide>"
    shape = " ".join(parts[:3])
    if "--search" in parts:
        shape += " --search"
    return shape


def _issue_number(cmd) -> int | None:
    """Numero d'issue detecte dans la commande (`issues/1234/...`)."""
    parts = cmd if isinstance(cmd, (list, tuple)) else []
    for part in parts:
        text = str(part)
        if "issues/" in text:
            tail = text.split("issues/", 1)[1]
            digits = ""
            for char in tail:
                if char.isdigit():
                    digits += char
                else:
                    break
            if digits:
                return int(digits)
    return None


def _stack_names(depth: int = 20) -> list[str]:
    names: list[str] = []
    try:
        frame = sys._getframe(2)
    except ValueError:  # pragma: no cover - profondeur impossible
        return names
    while frame is not None and len(names) < depth:
        names.append(frame.f_code.co_name)
        frame = frame.f_back
    return names


def loop_state() -> dict:
    """Copie de l'etat global de la boucle (lecture sure depuis un thread)."""
    with _LOOP_LOCK:
        return dict(_LOOP)


def install_loop_marker(picker) -> None:
    """Pose le marqueur de phase a l'entree de la boucle de tirage (R2).

    La boucle est une fonction du picker (`belt_pick_with_replacements`) :
    on l'enveloppe pour y poser le marqueur. Deux effets :

    - le thread qui entre dans la boucle est identifiable (`_PHASE`) ;
    - l'etat global (`_LOOP`) dit a tout thread que la boucle TOURNE ;
    - chaque ENTREE dans la boucle est COMPTEE (`_LOOP["entries"]`).

    Le compteur d'entrees est ce qui distingue « la boucle a tourne » de
    « la boucle n'a pas ete atteinte » : sans lui, un run qui s'arrete en
    amont (fail-CLOSED) produit le meme verdict qu'un tirage effectif qui
    n'a emis aucun appel `gh` -- le critere 1 serait alors certifie sans
    avoir ete mesure.

    Un appel `gh` emis par un autre thread tant que la boucle tourne est
    alors classable `indetermine` : sa pile ne porte pas le cadre de la
    boucle, on ne peut donc pas dire s'il appartient ou non au critere 1.
    Le classement par pile seul le classait `amont` (fail-OPEN) et
    sous-comptait les appels de la boucle.
    """
    original = picker.belt_pick_with_replacements

    def _boucle_marquee(*args, **kwargs):
        _PHASE.loop_thread = threading.get_ident()
        with _LOOP_LOCK:
            _LOOP["depth"] += 1
            _LOOP["entries"] += 1
            _LOOP["active"] = True
            _LOOP["thread_id"] = _PHASE.loop_thread
        try:
            return original(*args, **kwargs)
        finally:
            with _LOOP_LOCK:
                _LOOP["depth"] -= 1
                if _LOOP["depth"] <= 0:
                    _LOOP["active"] = False
                    _LOOP["thread_id"] = None
            _PHASE.loop_thread = None

    _boucle_marquee.__name__ = getattr(original, "__name__",
                                       "belt_pick_with_replacements")
    _boucle_marquee.__doc__ = getattr(original, "__doc__", None)
    picker.belt_pick_with_replacements = _boucle_marquee


def classify(stack: list[str], thread_id: int | None = None,
             state: dict | None = None) -> str:
    """Phase d'un appel `gh`, deduite de sa pile ET du contexte de thread.

    - `boucle_tirage` : la pile passe par le cadre de la boucle ;
    - `indetermine` : la boucle tourne et l'appel vient d'un AUTRE
      thread (pool) -- la pile ne dit pas de qui il est, on refuse donc
      de conclure (fail-CLOSED) ;
    - `amont` : tout le reste (chargement du pool, phase reseau, lecture
      des claims) -- le critere 1 de #24823 porte sur la boucle seule.
    """
    if set(stack) & LOOP_FRAMES:
        return "boucle_tirage"
    courant = state if state is not None else loop_state()
    if courant.get("active") and thread_id != courant.get("thread_id"):
        return "indetermine"
    return "amont"


def subphase(stack: list[str]) -> str:
    """Sous-phase amont, lue sur la pile (chargement, reseau, claims)."""
    for frame in stack:
        if frame in SUBPHASE_FRAMES:
            return SUBPHASE_FRAMES[frame]
    return "autre_amont"


def install_counter(records: list[dict]) -> None:
    """Enveloppe `subprocess.run` pour compter les appels `gh`."""
    original = subprocess.run

    def wrapper(cmd, *args, **kwargs):
        if _is_gh_call(cmd):
            stack = _stack_names()
            probe = next((f for f in stack if f in PROBE_FRAMES), None)
            shape = _command_shape(cmd)
            number = _issue_number(cmd)
            thread_id = threading.get_ident()
            state = loop_state()
            records.append({
                "phase": classify(stack, thread_id, state),
                "subphase": subphase(stack),
                "probe": probe,
                "issue": number,
                "shape": shape,
                "thread_id": thread_id,
                "loop_active": bool(state.get("active")),
                "stack": stack[:12],
            })
        return original(cmd, *args, **kwargs)

    subprocess.run = wrapper


def load_picker():
    """Charge `scripts/pick_idle_grain.py` comme module."""
    here = pathlib.Path(__file__).resolve().parent
    scripts_dir = here.parent
    path = scripts_dir / "pick_idle_grain.py"
    spec = importlib.util.spec_from_file_location("pick_idle_grain", path)
    if spec is None or spec.loader is None:  # pragma: no cover
        raise RuntimeError(f"import impossible : {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["pick_idle_grain"] = module
    spec.loader.exec_module(module)
    return module


def apply_legacy(picker) -> list[str]:
    """Neutralise les trois precharges locaux : la VOIE LEGACY.

    La voie legacy est celle d'avant #25411 / #27694 / #30414 : chaque
    candidat interroge le depot pour savoir s'il est deja livre. On
    neutralise les trois precharges, pas les sondes :

    - `merged_prs_index` -> None : la sonde merged-PR retombe sur sa
      recherche serveur par numero ;
    - `_precharge_reopen_events` -> liste vide sans rechauffe : la lecture
      du TIMELINE repart dans la boucle ;
    - `_complete_open_prs` -> exception : la sonde de couverture retombe
      sur sa recherche serveur.

    Les trois sondes serveresses restent en place : c'est bien ce que la
    voie legacy faisait.
    """
    neutralised: list[str] = [
        "merged_prs_index",
        "_precharge_reopen_events",
        "_complete_open_prs",
    ]

    def _no_index(*_a, **_k):
        return None

    def _no_precharge(*_a, **_k):
        return []

    def _no_complete_open_prs(*_a, **_k):
        raise RuntimeError("voie legacy : enumeration complete indisponible")

    picker.merged_prs_index = _no_index
    picker._precharge_reopen_events = _no_precharge
    picker._complete_open_prs = _no_complete_open_prs
    return neutralised


def summarise(records: list[dict], loop_entries: int = 0,
              grains_servis: int | None = None) -> dict:
    """Synthese des appels `gh` et etat du critere 1 de #24823.

    `loop_entries` = nombre d'ENTREES dans la boucle de tirage (compteur
    pose par `install_loop_marker`). `grains_servis` = nombre de grains
    effectivement servis par le picker (lu dans sa sortie JSON).

    Le critere 1 (« 0 appel gh dans la boucle ») n'est declare TENU que si
    la boucle a ete ATTEINTE et qu'aucun appel n'est attribuable a la
    boucle ET qu'aucun appel n'est indetermine (fail-CLOSED : R2 de la
    revue du 11/12). Une boucle jamais atteinte ne certifie rien :
    l'etat est alors `non_measure`.
    """
    by_phase: dict[str, int] = {}
    by_subphase: dict[str, int] = {}
    by_shape: dict[str, int] = {}
    by_caller: dict[str, int] = {}
    by_probe: dict[str, int] = {}
    by_issue: dict[str, int] = {}
    for rec in records:
        by_phase[rec["phase"]] = by_phase.get(rec["phase"], 0) + 1
        by_subphase[rec["subphase"]] = by_subphase.get(rec["subphase"], 0) + 1
        by_shape[rec["shape"]] = by_shape.get(rec["shape"], 0) + 1
        caller = next((f for f in rec["stack"] if f != "wrapper"), "<inconnu>")
        by_caller[caller] = by_caller.get(caller, 0) + 1
        probe = rec["probe"] or "-"
        by_probe[probe] = by_probe.get(probe, 0) + 1
        issue = str(rec["issue"]) if rec["issue"] else "-"
        by_issue[issue] = by_issue.get(issue, 0) + 1
    loop_calls = [r for r in records if r["phase"] == "boucle_tirage"]
    indeterminate_calls = [r for r in records if r["phase"] == "indetermine"]
    if loop_calls or indeterminate_calls:
        etat = "non_tenu"
    elif loop_entries <= 0:
        # La boucle n'a pas ete atteinte : le critere n'a pas ete MESURE.
        etat = "non_measure"
    elif grains_servis is not None and grains_servis <= 0:
        # La boucle a tourne mais n'a rien emis : distinct du non mesure.
        etat = "tenu_sans_grain"
    else:
        etat = "tenu"
    return {
        "total_gh_calls": len(records),
        "by_phase": dict(sorted(by_phase.items())),
        "by_subphase": dict(sorted(by_subphase.items())),
        "by_shape": dict(sorted(by_shape.items())),
        "by_caller": dict(sorted(by_caller.items())),
        "by_probe": dict(sorted(by_probe.items())),
        "by_issue": dict(sorted(by_issue.items())),
        "loop_calls": loop_calls,
        "indeterminate_calls": indeterminate_calls,
        "loop_entries": loop_entries,
        "grains_servis": grains_servis,
        "criterion_1_state": etat,
        # Le critere 1 (« 0 appel gh dans la boucle ») n'est declare TENU
        # que si la boucle a ete atteinte ET qu'aucun appel n'est attribuable
        # a la boucle ET qu'aucun appel n'est indetermine (fail-CLOSED).
        "criterion_1_held": etat in ("tenu", "tenu_sans_grain"),
    }


def apply_index_file(picker, path: str) -> dict:
    """Injecte un corpus de PRs fusionnees dans la sonde par candidat.

    La production construit cet index par une PASSE GROUPEE
    (`merged_prs_index` -> `fetch_merged`), qui passe par la recherche
    GraphQL : cette recherche etant saturee a l'echelle de la flotte, la
    passe echoue et la sonde retombe sur sa voie reseau par numero. Pour
    mesurer le regime « index disponible » -- celui que la production
    atteint quand la passe reussit -- le corpus est fourni par un fichier
    (construit par l'API REST, dont le quota est distinct).

    Le corpus n'est PAS modifie : il est lu tel quel, comme le serait la
    reponse de la passe groupee.
    """
    corpus = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    picker.merged_prs_index = lambda *a, **k: corpus
    return {"index_file": path, "corpus_size": len(corpus)}


def read_picker_output(path: str | None) -> dict:
    """Lit la sortie JSON du picker (fichier `--picker-stdout`).

    Rend `{"picks": int|None, "erreur": str|None, "lisible": bool}`.

    Une sortie illisible n'est pas un zero : elle porte `lisible: False`
    et `picks: None`. Le verdict du critere 1 ne s'appuie pas sur un
    compte invente : le nombre de grains servis reste inconnu, l'etat
    du critere ne peut donc pas etre `tenu_sans_grain`.
    """
    if not path:
        return {"picks": None, "erreur": None, "lisible": False,
                "raison": "aucun fichier de sortie picker"}
    p = pathlib.Path(path)
    if not p.exists():
        return {"picks": None, "erreur": None, "lisible": False,
                "raison": "fichier de sortie picker absent"}
    texte = p.read_text(encoding="utf-8", errors="replace")
    dec = json.JSONDecoder()
    charge = None
    for i, ch in enumerate(texte):
        if ch != "{":
            continue
        try:
            obj, _ = dec.raw_decode(texte[i:])
        except ValueError:
            continue
        if isinstance(obj, dict):
            charge = obj
            break
    if charge is None:
        return {"picks": None, "erreur": None, "lisible": False,
                "raison": "sortie picker sans objet JSON"}
    picks = charge.get("picks")
    erreur = charge.get("error")
    return {
        "picks": len(picks) if isinstance(picks, list) else None,
        "erreur": (erreur.get("message") if isinstance(erreur, dict)
                   else (erreur if isinstance(erreur, str) else None)),
        "lisible": True,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lane", required=True)
    ap.add_argument("--grains", type=int, default=50)
    ap.add_argument("--legacy", action="store_true",
                    help="rejouer la voie legacy (sondes par candidat sur "
                         "le reseau) au lieu de la voie locale")
    ap.add_argument("--index-file", default=None,
                    help="corpus de PRs fusionnees (JSON) injecte dans la "
                         "sonde par candidat -- mesure le regime « index "
                         "disponible » quand la passe groupee echoue")
    ap.add_argument("--out", required=True, help="JSON de rapport")
    ap.add_argument("--picker-stdout", default=None,
                    help="fichier ou recevra la sortie standard du picker")
    ap.add_argument("--picker-stderr", default=None,
                    help="fichier ou recevra la sortie d'erreur du picker "
                         "(bandeaux de phase)")
    ap.add_argument("--picker-extra", action="append", default=[],
                    help="argument supplementaire passe au picker")
    ap.add_argument("--timeout", type=float, default=3600.0)
    args = ap.parse_args(argv)

    records: list[dict] = []
    picker = load_picker()
    neutralised = apply_legacy(picker) if args.legacy else []
    injection: dict = {}
    if args.index_file:
        injection = apply_index_file(picker, args.index_file)
    install_counter(records)
    install_loop_marker(picker)

    picker_argv = [
        "--diagnostic",
        "--belt",
        "--json",
        "--grains", str(args.grains),
        "--lane", args.lane,
        "--no-check-claims",
        *args.picker_extra,
    ]
    started = time.monotonic()
    stdout_buffer = []
    real_stdout = sys.stdout
    real_stderr = sys.stderr
    try:
        out_handle = (open(args.picker_stdout, "w", encoding="utf-8")
                      if args.picker_stdout else None)
        err_handle = (open(args.picker_stderr, "w", encoding="utf-8")
                      if args.picker_stderr else None)

        class _Tee:
            def __init__(self, sink, mirror):
                self.sink = sink
                self.mirror = mirror

            def write(self, text):
                if self.sink is not None:
                    self.sink.write(text)
                if self.mirror is not None:
                    self.mirror.write(text)
                return len(text)

            def flush(self):
                if self.sink is not None:
                    self.sink.flush()
                if self.mirror is not None:
                    self.mirror.flush()

        sys.stdout = _Tee(out_handle, None)
        sys.stderr = _Tee(err_handle, real_stderr)
        try:
            rc = picker.main(picker_argv)
        finally:
            sys.stdout = real_stdout
            sys.stderr = real_stderr
            if out_handle is not None:
                out_handle.close()
            if err_handle is not None:
                err_handle.close()
    except SystemExit as exc:  # pragma: no cover - sortie du picker
        rc = int(exc.code or 0)
    duration = time.monotonic() - started

    sortie_picker = read_picker_output(args.picker_stdout)
    entrees_boucle = int(loop_state().get("entries", 0))
    report = summarise(records,
                       loop_entries=entrees_boucle,
                       grains_servis=sortie_picker.get("picks"))
    report.update({
        "lane": args.lane,
        "grains": args.grains,
        "legacy": bool(args.legacy),
        "neutralised": neutralised,
        "injection": injection,
        "picker_argv": picker_argv,
        "picker_rc": rc,
        "picker_output": sortie_picker,
        "duration_s": round(duration, 1),
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    })
    out = pathlib.Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2),
                   encoding="utf-8")
    print(f"[measure_picker_gh_calls] {args.out} : "
          f"{report['total_gh_calls']} appels gh "
          f"({report['by_phase']}) en {report['duration_s']} s "
          f"(rc picker {rc}, legacy={args.legacy})")
    print(f"[measure_picker_gh_calls] critere 1 tenu : "
          f"{report['criterion_1_held']} "
          f"(etat {report['criterion_1_state']}, "
          f"entrees boucle {entrees_boucle}, "
          f"grains servis {report['grains_servis']}, "
          f"boucle {len(report['loop_calls'])}, "
          f"indetermines {len(report['indeterminate_calls'])})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
