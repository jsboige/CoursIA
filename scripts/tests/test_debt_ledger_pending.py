#!/usr/bin/env python3
"""Le coeur pur de la gate GPU (`check_pending`) et le contrat de la commande.

Ce fichier porte deux temoins :

* le TEMOIN DE CONTRAT (`fixtures/debt_ledger_gate_golden.json`) -- la sortie
  OBSERVEE de la commande (code de sortie, stdout, stderr) sur une matrice de
  cas enregistres. Il a ete ecrit depuis le code d'AVANT la decomposition du
  coeur de la gate ; apres, il se rejoue et doit rendre la meme chose, octet
  pour octet. C'est la garantie qu'une lane qui consomme la gate ne voit pas
  bouger ;
* les TESTS DES FONCTIONS PURES -- chaque decision de
  `scripts/coordination/ledger/debt_ledger_gate.py` est appelee sur des donnees
  enregistrees : ni disque, ni reseau, ni horloge.

Aucun test de ce fichier ne parle au reseau : le bac a sable git est LOCAL
(un depot bare + un clone sous `tmp_path`), comme dans
`scripts/tests/test_debt_ledger.py`.
"""
from __future__ import annotations

import ast
import contextlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath
from typing import Callable

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination" / "ledger"))

import debt_ledger as dl  # noqa: E402
import debt_ledger_gate as gate  # noqa: E402

HERE = Path(__file__).resolve().parent
GOLDEN_PATH = HERE / "fixtures" / "debt_ledger_gate_golden.json"

#: L'instant fige de la gate. Les cas du cache local utilisent leur propre
#: instant (`NOW_LOCAL`), place DANS la fenetre de la reservation.
FROZEN = "2026-09-17T20:00:00Z"
NOW_LOCAL = "2026-10-09T12:00:00Z"

#: Le fragment d'echec de git n'est pas une part du CONTRAT de la gate : il
#: depend de la version de git installee. Il est normalise pour que le temoin
#: porte sur la DECISION (verdict, code, source, forme) et pas sur la
#: formulation d'un outil tiers. Tout le reste est compare octet pour octet.
_GIT_FETCH_FAIL = re.compile(r"fatal: couldn't find remote ref \S+")


# --- le bac a sable git (local, jamais le reseau) ----------------------------


def _git_env() -> dict[str, str]:
    """Un environnement git DETERMINISTE : les SHA du bac a sable sont stables."""
    env = dict(os.environ)
    env.update(
        {
            "GIT_AUTHOR_DATE": "2026-09-17T12:00:00+00:00",
            "GIT_COMMITTER_DATE": "2026-09-17T12:00:00+00:00",
            "GIT_AUTHOR_NAME": "ledger test",
            "GIT_AUTHOR_EMAIL": "ledger@test.invalid",
            "GIT_COMMITTER_NAME": "ledger test",
            "GIT_COMMITTER_EMAIL": "ledger@test.invalid",
            "LC_ALL": "C",
            "LANG": "C",
            "TZ": "UTC",
        }
    )
    return env


def _run_git(cmd: list[str], *, cwd: Path | None = None) -> str:
    """git en echec explicite : le stderr de git, pas une exception muette."""
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=_git_env(),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    assert proc.returncode == 0, f"{cmd} -> rc={proc.returncode} : {proc.stderr}"
    return proc.stdout


def _git_sandbox(base: Path) -> tuple[Path, Path]:
    """Un bare (le 'remote') + un clone `work`, identite git locale posee."""
    remote = base / "remote.git"
    _run_git(["git", "init", "-q", "--bare", str(remote)])
    _run_git(["git", "--git-dir", str(remote), "symbolic-ref", "HEAD", "refs/heads/main"])
    work = base / "work"
    _run_git(["git", "clone", "-q", str(remote), str(work)])
    _run_git(["git", "-C", str(work), "config", "user.email", "ledger@test.invalid"])
    _run_git(["git", "-C", str(work), "config", "user.name", "ledger test"])
    (work / "README.md").write_text("seed", encoding="utf-8")
    _run_git(["git", "-C", str(work), "add", "README.md"])
    _run_git(["git", "-C", str(work), "commit", "-q", "-m", "seed"])
    # Le remote porte le NOM du defaut de publication : le sandbox exerce
    # ainsi le chemin par defaut (le nom compte, l'URL reste locale).
    _run_git(
        ["git", "-C", str(work), "remote", "rename", "origin", dl.GIT_LEDGER_REMOTE_DEFAULT]
    )
    _run_git(["git", "-C", str(work), "push", "-q", dl.GIT_LEDGER_REMOTE_DEFAULT, "main"])
    return remote, work


def _seed_ledger_branch(work: Path, machine: str, observations: list[dict]) -> None:
    """Pose les lignes d'une machine sur la branche dediee (cote producteur)."""
    _run_git(["git", "-C", str(work), "checkout", "-q", "-b", dl.GIT_LEDGER_BRANCH])
    target = work / "gpu-reservation" / f"{machine}.jsonl"
    target.parent.mkdir(parents=True, exist_ok=True)
    with open(target, "w", encoding="utf-8", newline="\n") as stream:
        for observation in observations:
            stream.write(dl.envelope_line(observation) + "\n")
    _run_git(["git", "-C", str(work), "add", "--", "gpu-reservation"])
    _run_git(["git", "-C", str(work), "commit", "-q", "-m", "seed ledger branch"])
    _run_git(["git", "-C", str(work), "push", "-q",
              dl.GIT_LEDGER_REMOTE_DEFAULT, dl.GIT_LEDGER_BRANCH])
    _run_git(["git", "-C", str(work), "checkout", "-q", "main"])


def _gpu_observation(
    *,
    machine: str = "myia-po-2023",
    gpu_index: int = 1,
    state: str = "held",
    holder: str = "myia-po-2023:CoursIA",
    observed_at: str = "2026-09-17T19:00:00Z",
    started_at: str = "2026-09-17T18:00:00Z",
    expected_end: str = "2026-09-17T22:00:00Z",
) -> dict:
    """Une reservation realiste, dans la forme que `append` produit."""
    return dl.parse_observation(
        {
            "schema": dl.OBSERVATION_SCHEMA,
            "ledger": dl.GPU_RESERVATION,
            "actor": holder,
            "observed_at": observed_at,
            "confidence": "high",
            "evidence": "nvidia-smi --query-gpu=index,memory.used",
            "entity": {"machine": machine, "gpu_index": gpu_index},
            "fields": {
                "state": state, "holder": holder, "workload": "PPO walk-forward",
                "started_at": started_at, "expected_end": expected_end,
            },
        },
        dl.GPU_RESERVATION,
    )


def _write_snapshot(
    state_dir: Path,
    *,
    machine: str = "myia-ai-01",
    gpu_index: int = 2,
    state: str = "held",
    holder: str = "myia-po-2025:CoursIA-2",
    started_at: str = "2026-10-09T06:00:00Z",
    expected_end: str = "2026-10-09T18:00:00Z",
    observed_at: str = "2026-10-09T10:05:00Z",
) -> Path:
    """Une row de snapshot, avec sa provenance -- la forme que `reduce` ecrit."""
    fields = {
        "state": state,
        "holder": holder,
        "started_at": started_at,
        "expected_end": expected_end,
    }
    provenance = {
        name: {
            "value": value, "observed_at": observed_at, "actor": holder,
            "confidence": "high", "evidence": "manual append",
            "observation_id": "obs-20077", "source": "journal",
        }
        for name, value in fields.items()
    }
    snap = state_dir / dl.GPU_RESERVATION / "snapshots"
    snap.mkdir(parents=True, exist_ok=True)
    path = snap / "snapshot.json"
    path.write_text(
        json.dumps(
            {
                "schema": "debt-ledger-snapshot/v1",
                "ledger": dl.GPU_RESERVATION,
                "rows": [
                    {
                        "key": f"{machine}#gpu{gpu_index}",
                        "ledger": dl.GPU_RESERVATION,
                        "entity": {"machine": machine, "gpu_index": gpu_index},
                        "historical": False,
                        "fields": fields,
                        "provenance": provenance,
                        "history": {name: [entry] for name, entry in provenance.items()},
                    }
                ],
            }
        ),
        encoding="utf-8",
    )
    return path


def _etat(base: Path, nom: str, **kwargs) -> Path:
    """Un repertoire d'etat distinct par cas : deux snapshots ne se melangent pas."""
    state = base / f"state-{nom}"
    _write_snapshot(state, **kwargs)
    return state


# --- la matrice des cas ------------------------------------------------------

#: Chaque constructeur rend PLUSIEURS cas : les variantes texte et JSON d'une
#: meme decision partagent leur bac a sable.
SCENARIOS: dict[str, Callable[[Path], dict[str, list[str]]]] = {}
_RESTORES: list[Callable[[], None]] = []


def _scenario(func):
    SCENARIOS[func.__name__] = func
    return func


def _argv(
    base: Path,
    *,
    entity: str = "myia-ai-01#gpu2",
    source: str | None = "local",
    state: Path | None = None,
    repo: Path | None = None,
    now: str = FROZEN,
    extra: tuple[str, ...] = (),
) -> list[str]:
    argv = [
        "check_pending", "--ledger", dl.GPU_RESERVATION, "--entity", entity,
        "--state-dir", str(state or (base / "state")), "--now", now,
    ]
    if source is not None:
        argv += ["--source", source]
    if repo is not None:
        argv += ["--repo", str(repo)]
    argv += list(extra)
    return argv


def _patch_fetch(message: str) -> None:
    """Remplace le fetch par un echec NOMME : le ref de suivi reste lisible.

    Le message d'echec de git n'est pas le contrat de la gate ; le ref de
    suivi, lui, en est un (c'est le diagnostic du fail-CLOSED). On garde donc
    le ref et on fige le message.
    """
    reel = dl.fetch_git_ledger_branch

    def _faux(repo, *, remote=dl.GIT_LEDGER_REMOTE_DEFAULT):
        return message

    dl.fetch_git_ledger_branch = _faux
    _RESTORES.append(lambda: setattr(dl, "fetch_git_ledger_branch", reel))


# -- usage : la commande refuse ce qu'elle ne porte pas


@_scenario
def usage(base: Path) -> dict[str, list[str]]:
    return {
        "usage_ledger_refuse": ["check_pending", "--ledger", dl.ISSUE_DEBT,
                                "--entity", "jsboige/CoursIA#16737"],
        "usage_entite_hors_forme": ["check_pending", "--ledger", dl.GPU_RESERVATION,
                                    "--entity", "myia-ai-01#gpuX"],
        "usage_machine_hors_roster": ["check_pending", "--ledger", dl.GPU_RESERVATION,
                                      "--entity", "myia-zz-99#gpu1"],
    }


# -- source locale (le cache)


@_scenario
def local_sans_snapshot(base: Path) -> dict[str, list[str]]:
    return {
        "local_sans_snapshot_texte": _argv(base, now=NOW_LOCAL),
        "local_sans_snapshot_json": _argv(base, now=NOW_LOCAL, extra=("--json",)),
    }


@_scenario
def local_held(base: Path) -> dict[str, list[str]]:
    _write_snapshot(base / "state")
    return {
        "local_held_par_autre_texte": _argv(
            base, now=NOW_LOCAL, extra=("--my-lane", "myia-ai-01:CoursIA-2")
        ),
        "local_held_par_autre_json": _argv(
            base, now=NOW_LOCAL, extra=("--my-lane", "myia-ai-01:CoursIA-2", "--json")
        ),
        "local_held_sans_lane_json": _argv(base, now=NOW_LOCAL, extra=("--json",)),
    }


@_scenario
def local_verdicts(base: Path) -> dict[str, list[str]]:
    return {
        "local_ok_to_run_json": _argv(
            base,
            now=NOW_LOCAL,
            extra=("--my-lane", "myia-po-2025:CoursIA-2", "--json"),
            state=_etat(base, "held", state="held", started_at="2026-10-09T10:05:00Z"),
        ),
        "local_released_json": _argv(
            base,
            now=NOW_LOCAL,
            extra=("--my-lane", "myia-po-2025:CoursIA-2", "--json"),
            state=_etat(base, "released", state="released"),
        ),
        "local_stale_json": _argv(
            base,
            now=NOW_LOCAL,
            extra=("--my-lane", "myia-po-2025:CoursIA-2", "--json"),
            state=_etat(base, "stale", expected_end="2026-10-09T08:00:00Z"),
        ),
    }


# -- l'outbox local (les gardes qui passent AVANT toute lecture d'etat)


@_scenario
def spool_illisible(base: Path) -> dict[str, list[str]]:
    spool = base / "state" / dl.GPU_RESERVATION / "spool"
    spool.mkdir(parents=True, exist_ok=True)
    (spool / "zz-bad.json").write_text("[OBS] []", encoding="utf-8")
    return {
        "spool_illisible_texte": _argv(base, now=NOW_LOCAL),
        "spool_illisible_json": _argv(base, now=NOW_LOCAL, extra=("--json",)),
    }


@_scenario
def spool_non_poste(base: Path) -> dict[str, list[str]]:
    spool = base / "state" / dl.GPU_RESERVATION / "spool"
    spool.mkdir(parents=True, exist_ok=True)
    dl.spool_observation(spool, _gpu_observation(machine="myia-ai-01", gpu_index=2))
    return {
        "spool_non_poste_texte": _argv(base, now=NOW_LOCAL),
        "spool_non_poste_json": _argv(base, now=NOW_LOCAL, extra=("--json",)),
    }


# -- source git (la branche dediee, source PRIMAIRE)


@_scenario
def git_etat(base: Path) -> dict[str, list[str]]:
    _remote, work = _git_sandbox(base)
    _seed_ledger_branch(work, "myia-po-2023", [_gpu_observation(started_at="2026-09-17T19:00:00Z")])
    return {
        "git_held_texte": _argv(
            base,
            entity="myia-po-2023#gpu1",
            source="git",
            repo=work,
            extra=("--my-lane", "myia-ai-01:CoursIA-2"),
        ),
        "git_ok_to_run_json": _argv(
            base,
            entity="myia-po-2023#gpu1",
            source="git",
            repo=work,
            extra=("--my-lane", "myia-po-2023:CoursIA", "--json"),
        ),
        "git_sans_observation_json": _argv(
            base, entity="myia-po-2024#gpu3", source="git", repo=work, extra=("--json",)
        ),
    }


@_scenario
def git_released(base: Path) -> dict[str, list[str]]:
    _remote, work = _git_sandbox(base)
    _seed_ledger_branch(
        work,
        "myia-po-2023",
        [
            _gpu_observation(),
            _gpu_observation(state="released", observed_at="2026-09-17T19:40:00Z"),
        ],
    )
    return {
        "git_released_texte": _argv(
            base,
            entity="myia-po-2023#gpu1",
            source="git",
            repo=work,
            extra=("--my-lane", "myia-ai-01:CoursIA-2"),
        )
    }


@_scenario
def git_branche_absente(base: Path) -> dict[str, list[str]]:
    _remote, work = _git_sandbox(base)  # pas de branche ops/gpu-ledger
    return {
        "git_branche_absente_json": _argv(base, source="git", repo=work, extra=("--json",)),
        "git_branche_absente_texte": _argv(base, source="git", repo=work),
    }


@_scenario
def git_cible_interdite(base: Path) -> dict[str, list[str]]:
    _remote, work = _git_sandbox(base)
    interdit = base / "jsboige" / "coursia"
    interdit.parent.mkdir(parents=True, exist_ok=True)
    _run_git(["git", "init", "-q", "--bare", str(interdit)])
    # L'URL du remote porte des SEPARATEURS POSIX : le slug du depot s'en
    # deduit, et sous Windows un chemin a backslashes ne donnerait pas le
    # meme slug -- la garde ne s'apercevrait pas, et le cas ne testerait rien.
    interdit_url = str(base).replace("\\", "/") + "/jsboige/coursia"
    _run_git(["git", "-C", str(work), "remote", "set-url",
              dl.GIT_LEDGER_REMOTE_DEFAULT, interdit_url])
    return {
        "git_cible_interdite_json": _argv(base, source="git", repo=work, extra=("--json",))
    }


@_scenario
def git_depot_absent(base: Path) -> dict[str, list[str]]:
    return {
        "git_depot_absent_json": _argv(
            base, source="git", repo=base / "depot-absent", extra=("--json",)
        )
    }


@_scenario
def git_fetch_echoue(base: Path) -> dict[str, list[str]]:
    """Le ref de suivi existe mais le fetch echoue : fail-CLOSED, diagnostic nomme."""
    _remote, work = _git_sandbox(base)
    _seed_ledger_branch(work, "myia-po-2023", [_gpu_observation()])
    _patch_fetch("le remote du registre est injoignable (temoin)")
    return {
        "git_fetch_echoue_json": _argv(
            base, entity="myia-po-2023#gpu1", source="git", repo=work, extra=("--json",)
        )
    }


# -- source auto (git d'abord, repli sur le cache UNIQUEMENT si la branche
#    n'a jamais ete publiee)


@_scenario
def auto(base: Path) -> dict[str, list[str]]:
    _remote, work = _git_sandbox(base)
    _seed_ledger_branch(work, "myia-po-2023", [_gpu_observation()])
    return {
        "auto_lit_git_json": _argv(
            base,
            entity="myia-po-2023#gpu1",
            source="auto",
            repo=work,
            extra=("--my-lane", "myia-ai-01:CoursIA-2", "--json"),
        )
    }


@_scenario
def auto_repli(base: Path) -> dict[str, list[str]]:
    _remote, work = _git_sandbox(base)  # pas de branche ops/gpu-ledger
    return {
        "auto_repli_local_json": _argv(
            base,
            source="auto",
            repo=work,
            now=NOW_LOCAL,
            extra=("--json",),
            state=_etat(base, "released", state="released"),
        ),
        "auto_sans_source_json": _argv(base, source="auto", repo=work, extra=("--json",)),
    }


@_scenario
def auto_branche_existante_injoignable(base: Path) -> dict[str, list[str]]:
    """La branche EXISTE cote remote, mais le ref de suivi est absent : le
    repli sur le cache local est INTERDIT (fail-CLOSED).

    C'est le chemin qui empeche le double-reservation : un cache local
    anterieur ne doit pas repondre a la place de la source primaire quand la
    branche existe. C'est le cas le plus dangereux de la gate -- un device
    tenu par une autre machine, lu sur un cache qui ne le montre pas --
    alors il manquait au temoin.
    """
    _remote, work = _git_sandbox(base)
    _seed_ledger_branch(work, "myia-po-2023", [_gpu_observation()])
    # Le ref de suivi disparait (clone neuf, branche jamais fetched) ...
    _run_git([
        "git", "-C", str(work), "update-ref", "-d",
        f"refs/remotes/{dl.GIT_LEDGER_REMOTE_DEFAULT}/{dl.GIT_LEDGER_BRANCH}",
    ])
    # ... et le fetch echoue : la branche est la, mais elle est illisible ici.
    _patch_fetch("le remote du registre est injoignable (temoin)")
    return {
        "auto_branche_existante_json": _argv(
            base, source="auto", repo=work, extra=("--json",)
        ),
    }


# --- le rejeu du temoin --------------------------------------------------------


def _canon_sha(match: "re.Match[str]") -> str:
    """Ramene une abreviation de SHA a son prefixe de sept caracteres.

    La longueur d'abreviation n'est pas du contrat : git l'allonge selon la
    taille du depot (`core.abbrev` en mode auto), et un meme commit s'ecrit
    `b486490` sur un petit depot et `b486490687` sur un clone complet. Il ne
    descend jamais sous sept caracteres, donc le prefixe de sept suffit a
    designer le meme commit des deux cotes. Un jeton uniquement numerique
    (un compte, un horodatage) n'est pas un SHA : il est laisse tel quel.
    """
    token = match.group(0)
    if not any(c in "abcdef" for c in token):
        return token
    return token[:7]


_SHA_ABBREV = re.compile(r"\b[0-9a-f]{7,40}\b")


_ECHAPPEMENT_JSON = re.compile(r'\\(["/bfnrt]|u[0-9a-fA-F]{4})')


def _normalize(text: str, base: Path) -> str:
    """Rend la sortie comparable d'un run a l'autre.

    Sur un poste POSIX, la normalisation est exactement celle d'avant #31135 :
    seule la forme nue du chemin du bac a sable est remplacee. Le temoin a ete
    enregistre sur un poste POSIX -- le runner CI doit donc verifier les MEMES
    octets qu'avant le portage, et non des octets voisins.

    Sur un poste Windows, le chemin du bac a sable apparait sous deux formes
    (la forme nue et la forme echappee du JSON, ou chaque separateur est
    double) et le separateur lui-meme n'est pas le contrat : il est normalise
    en `/`. Les echappements JSON qui ne sont PAS un separateur (``\\"``,
    ``\\n``, ``\\t``, ``\\uXXXX`` ...) sont proteges : une quote n'est pas un
    separateur, et les convertir changerait la sortie.
    """
    base_texte = str(base)
    if "\\" in base_texte:
        forme_echappee = json.dumps(base_texte)[1:-1]
        text = text.replace(forme_echappee, "<BASE>")
        text = text.replace(base_texte, "<BASE>")
        masques: dict[str, str] = {}

        def _masque(m: "re.Match[str]") -> str:
            cle = "\x00%d\x01" % len(masques)
            masques[cle] = m.group(0)
            return cle

        text = _ECHAPPEMENT_JSON.sub(_masque, text)
        text = text.replace("\\\\", "/").replace("\\", "/")
        for cle, echappement in masques.items():
            text = text.replace(cle, echappement)
    else:
        text = text.replace(base_texte, "<BASE>")
    text = _GIT_FETCH_FAIL.sub("fatal: <remote ref absent>", text)
    return _SHA_ABBREV.sub(_canon_sha, text)


def _normalize_anterieur(text: str, base: Path) -> str:
    """La normalisation d'avant #31135 (temoin enregistre sur un poste POSIX).

    Elle ne touchait ni aux separateurs ni aux echappements JSON : elle sert
    de temoin pour prouver que la nouvelle ne change RIEN sur un poste POSIX.
    """
    text = text.replace(str(base), "<BASE>")
    text = _GIT_FETCH_FAIL.sub("fatal: <remote ref absent>", text)
    return _SHA_ABBREV.sub(_canon_sha, text)


def test_la_normalisation_ne_change_rien_sur_un_poste_posix():
    """La normalisation doit etre un NO-OP sur une sortie deja POSIX.

    Le temoin de contrat a ete enregistre sur un poste POSIX : si la
    normalisation touchait une sortie POSIX, le runner CI verifierait des
    octets differents de ceux d'avant le portage -- c'est ce test qui l'exclut
    (et non un raisonnement). Les entrees couvrent les formes qui
    pourraient deriver : le chemin nu, les echappements JSON (que la
    conversion des separateurs ne doit pas confondre avec un separateur) et
    les chaines que le temoin normalise par ailleurs.
    """
    # `PurePosixPath` : sur un poste Windows, `Path("/tmp/...")` se
    # convertit en backslashes -- le poste POSIX doit etre SIMULE, sinon
    # le test mesurerait la branche Windows sur les deux cotes.
    base = PurePosixPath("/tmp/pytest-posix/test_posix0")
    entrees = [
        "/tmp/pytest-posix/test_posix0/repo",
        '{"chemin": "/tmp/pytest-posix/test_posix0/repo"}',
        '{"message": "ligne\\nsuivante", "quote": "\\"cite\\"", "bs": "c:\\\\d"}',
        '{"echec": "fatal: could not read from remote repository."}',
        '{"sha": "b4864906871abc"}',
    ]
    for texte in entrees:
        assert _normalize(texte, base) == _normalize_anterieur(texte, base), texte


def test_la_normalisation_pose_des_separateurs_posix_sur_un_poste_windows():
    """Sur un poste Windows, la sortie doit retrouver les separateurs POSIX.

    Le chemin du bac a sable disparait (<BASE>) et les separateurs qui suivent
    redeviennent des `/` -- dans les deux formes (nue et echappee du JSON), et
    sans toucher aux echappements JSON qui ne sont pas des separateurs.
    """
    base = Path("C:\\Users\\poste\\AppData\\Local\\Temp\\pytest\\test_x0")
    echappe = json.dumps(str(base))[1:-1]
    nu = '{"chemin": "' + echappe + '\\\\state\\\\gpu-reservation\\\\spool"}'
    obtenu = _normalize(nu, base)
    assert obtenu == '{"chemin": "<BASE>/state/gpu-reservation/spool"}', obtenu
    message = 'ligne\\nsuivante et une quote \\"cite\\"'
    assert _normalize(message, base) == message, message


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        rc = dl.main(argv)
    return rc, out.getvalue(), err.getvalue()


def _run_cases(base: Path, nom_constructeur: str) -> dict[str, dict]:
    """Rejoue tous les cas d'un constructeur et rend ce que l'appelant voit."""
    _RESTORES.clear()
    try:
        resultats = {}
        for nom, argv in SCENARIOS[nom_constructeur](base).items():
            rc, out, err = _run_cli(argv)
            resultats[nom] = {
                "rc": rc,
                "stdout": _normalize(out, base),
                "stderr": _normalize(err, base),
            }
    finally:
        for restore in reversed(_RESTORES):
            restore()
        _RESTORES.clear()
    return resultats


def _recorded() -> dict:
    return json.loads(GOLDEN_PATH.read_text(encoding="utf-8"))["cases"]


def test_le_contrat_de_la_commande_ne_bouge_pas(tmp_path):
    """Le temoin de contrat : la sortie de la commande est IDENTIQUE.

    Le temoin a ete enregistre depuis le code d'AVANT la decomposition. Une
    lane qui consomme la gate (le tireur de grain, un wrapper de cron) lit le
    VERDICT, son CODE DE SORTIE et sa SOURCE : si l'un des trois bouge, la
    lane decide sur une information fausse. Ce test est donc le garde du
    contrat, pas un test de style.
    """
    recorded = _recorded()
    obtenu: dict[str, dict] = {}
    for nom_constructeur in SCENARIOS:
        base = tmp_path / nom_constructeur
        base.mkdir(parents=True, exist_ok=True)
        obtenu.update(_run_cases(base, nom_constructeur))
    assert set(recorded) == set(obtenu), (
        "la matrice des cas et le temoin divergent : "
        f"{sorted(set(recorded) ^ set(obtenu))}"
    )
    ecarts = [
        f"{nom} :\n  attendu {recorded[nom]!r}\n  obtenu   {obtenu[nom]!r}"
        for nom in sorted(recorded)
        if obtenu[nom] != recorded[nom]
    ]
    assert not ecarts, "\n".join(ecarts)


# --- le coeur pur : chaque decision, isolee -----------------------------------


def test_le_vocabulaire_de_la_gate_est_ferme():
    """Les codes de sortie couvrent EXACTEMENT les verdicts que la gate rend."""
    renderable = set(gate.GPU_PENDING_VERDICTS) | set(gate.GPU_GATE_VERDICTS)
    assert set(gate.GPU_VERDICT_EXIT_CODES) == renderable
    assert gate.GPU_VERDICT_EXIT_CODES["OK_TO_RUN"] == 0
    assert gate.GPU_VERDICT_EXIT_CODES["RELEASED"] == 0
    assert gate.GPU_VERDICT_EXIT_CODES["HOLD"] == 1
    assert gate.GPU_VERDICT_EXIT_CODES["STALE"] == 2
    assert gate.GPU_VERDICT_EXIT_CODES[gate.VERDICT_UNREADABLE] == 1


def test_un_verdict_refusant_porte_le_code_qui_refuse():
    assert gate.GateVerdict(verdict=gate.VERDICT_UNREADABLE, reason="x").exit_code == 1
    assert gate.GateVerdict(verdict="OK_TO_RUN", reason="x").exit_code == 0
    assert gate.GateVerdict(verdict="STALE", reason="x").exit_code == 2


def test_un_spool_illisible_nomme_chaque_fichier():
    verdict = gate.unreadable_spool_verdict(
        [
            {"path": "/etat/spool/zz-bad.json", "reason": "unparsable_envelope"},
            {"path": "/etat/spool/aa-bad.json", "reason": "content is not JSON"},
        ]
    )
    assert verdict.verdict == gate.VERDICT_UNREADABLE_SPOOL
    assert verdict.reason == (
        "/etat/spool/zz-bad.json (unparsable_envelope); "
        "/etat/spool/aa-bad.json (content is not JSON)"
    )
    assert verdict.exit_code == 1


def test_un_spool_illisible_ne_nomme_aucune_source():
    """Le verdict ne porte PAS de source : la sortie JSON n'a pas la cle."""
    verdict = gate.unreadable_spool_verdict([{"path": "/x.json", "reason": "r"}])
    assert verdict.source is None
    payload = json.loads(
        gate.render_json(verdict, "myia-ai-01#gpu2", "2026-09-17T20:00:00Z")
    )
    assert "source" not in payload
    assert payload["verdict"] == gate.VERDICT_UNREADABLE_SPOOL
    assert payload["entity"] == "myia-ai-01#gpu2"
    assert payload["now"] == "2026-09-17T20:00:00Z"


def test_un_backlog_non_poste_nomme_le_compte_et_la_source():
    verdict = gate.unposted_verdict(3, "2026-09-17T18:00:00Z", "/etat/spool")
    assert verdict.verdict == gate.VERDICT_UNPOSTED
    assert verdict.pending == 3
    assert verdict.source == "local (outbox non vide)"
    assert "3 observation(s) still pending in /etat/spool" in verdict.reason
    assert "(oldest 2026-09-17T18:00:00Z)" in verdict.reason
    assert verdict.exit_code == 1


def test_un_backlog_sans_horodatage_dit_unknown():
    assert "(oldest unknown)" in gate.unposted_verdict(1, None, "/etat/spool").reason


def test_le_rendu_json_garde_la_forme_du_contrat():
    """L'ordre des cles est celui du contrat historique : il ne bouge pas."""
    backlog = gate.unposted_verdict(2, "2026-09-17T18:00:00Z", "/etat/spool")
    assert list(json.loads(gate.render_json(backlog, "e", "N"))) == [
        "verdict",
        "reason",
        "entity",
        "pending",
        "now",
        "source",
    ]
    standard = gate.evaluated_verdict("HOLD", "held by x", source="git")
    assert list(json.loads(gate.render_json(standard, "e", "N"))) == [
        "verdict",
        "reason",
        "entity",
        "now",
        "source",
    ]
    with_extra = gate.evaluated_verdict(
        "UNREADABLE", "r", source="git", extra={"stale_ref": {"sha": "abc"}}
    )
    assert list(json.loads(gate.render_json(with_extra, "e", "N"))) == [
        "verdict",
        "reason",
        "entity",
        "now",
        "source",
        "stale_ref",
    ]


def test_le_rendu_texte_nomme_la_source_quand_il_y_en_a_une():
    standard = gate.evaluated_verdict("HOLD", "held by x", source="git")
    assert gate.render_text(standard, "myia-po-2023#gpu1") == (
        "HOLD  myia-po-2023#gpu1  held by x\nsource=git"
    )
    sans_source = gate.unreadable_spool_verdict([{"path": "/x.json", "reason": "r"}])
    assert gate.render_text(sans_source, "myia-po-2023#gpu1") == (
        "UNREADABLE_SPOOL  myia-po-2023#gpu1  /x.json (r)"
    )


def test_l_etat_de_la_branche_vient_du_code_de_sortie():
    """Jamais du TEXTE de stderr : c'est localise, et le texte change."""
    assert gate.remote_state(0, "") == gate.REMOTE_ABSENT
    assert gate.remote_state(0, "abc123\trefs/heads/ops/gpu-ledger\n") == gate.REMOTE_EXISTS
    assert gate.remote_state(128, "") == gate.REMOTE_UNKNOWN
    assert gate.remote_state(1, "abc123\n") == gate.REMOTE_UNKNOWN


def test_le_repli_local_est_nomme():
    assert gate.local_fallback_source("gpu-ledger", "ops/gpu-ledger") == (
        "local (branche gpu-ledger/ops/gpu-ledger absente)"
    )


def test_une_cible_inutilisable_est_fail_closed():
    verdict = gate.unusable_target_verdict(
        "GIT_LEDGER_FORBIDDEN_TARGET: la cible est interdite"
    )
    assert verdict.verdict == gate.VERDICT_UNREADABLE
    assert "cible de publication inutilisable" in verdict.reason
    assert "GIT_LEDGER_FORBIDDEN_TARGET" in verdict.reason
    assert verdict.source.startswith("git (cible inutilisable")
    assert verdict.exit_code == 1


def test_un_fetch_echoue_ne_lit_le_ref_que_pour_le_diagnostic():
    verdict = gate.stale_ref_verdict("le remote est coupe", "abc1234", "RELEASED", "libre")
    assert verdict.verdict == gate.VERDICT_UNREADABLE
    assert "dirait RELEASED (libre)" in verdict.reason
    assert "n'autorise aucun lancement" in verdict.reason
    assert verdict.extra["stale_ref"] == {
        "sha": "abc1234",
        "verdict": "RELEASED",
        "reason": "libre",
    }
    assert verdict.exit_code == 1


def test_une_source_git_indisponible_est_unreadable():
    verdict = gate.source_git_unavailable_verdict("branche absente")
    assert verdict.verdict == gate.VERDICT_UNREADABLE
    assert verdict.reason == "source git indisponible : branche absente"
    assert verdict.source == "git (indisponible : branche absente)"


def test_une_branche_existante_ou_inconnue_interdit_le_repli():
    existe = gate.remote_state_unreadable_verdict(
        "branche absente", "gpu-ledger", "ops/gpu-ledger", gate.REMOTE_EXISTS
    )
    assert existe.verdict == gate.VERDICT_UNREADABLE
    assert "EXISTE" in existe.reason
    assert "Fail-CLOSED" in existe.reason
    inconinue = gate.remote_state_unreadable_verdict(
        "reseau coupe", "gpu-ledger", "ops/gpu-ledger", gate.REMOTE_UNKNOWN
    )
    assert "est INCONNUE" in inconinue.reason


def test_le_message_de_branche_absente_ou_de_fetch():
    assert gate.branch_unavailable_message(None, "gpu-ledger", "ops/gpu-ledger") == (
        "branche gpu-ledger/ops/gpu-ledger absente"
    )
    assert gate.branch_unavailable_message("reseau coupe", "gpu-ledger", "ops/gpu-ledger") == (
        "reseau coupe"
    )


def _imports_de_premier_niveau(src: str) -> list[str]:
    """Les imports du module, lus par AST : la frontiere se voit sur le code."""
    trouve: list[str] = []
    for node in ast.parse(src).body:
        if isinstance(node, ast.Import):
            trouve.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            trouve.append(node.module or "")
    return trouve


def test_le_coeur_pur_ne_parle_a_personne():
    """Le module ne fait AUCUN appel exterieur : ni reseau, ni disque, ni horloge.

    Le garde est sur la SOURCE (le module ne doit importer ni subprocess, ni
    os, ni une bibliotheque de reseau) ; le temoin negatif verifie que le
    detecteur voit un second hote s'il y en a un.
    """
    src = (HERE.parent / "coordination" / "ledger" / "debt_ledger_gate.py").read_text(encoding="utf-8")
    imports = _imports_de_premier_niveau(src)
    for interdit in ("subprocess", "os", "socket", "requests", "urllib.request", "datetime"):
        assert interdit not in imports, interdit
    assert "open(" not in src
    # Temoin negatif : le detecteur doit VOIR un hote de trop.
    temoin = "import subprocess\nimport socket\n"
    assert _imports_de_premier_niveau(temoin) == ["subprocess", "socket"]


# --- l'ecriture du temoin (outil de main, jamais un test) --------------------


def _write_golden(path: Path) -> None:
    """Ecrit le temoin de contrat depuis le code courant.

    A n'appeler qu'APRES avoir verifie que le changement est voulu : le
    temoin est la preuve que la sortie n'a pas bouge, pas une excuse pour
    la laisser bouger.
    """
    racine = Path(tempfile.mkdtemp(prefix="debt-gate-golden-"))
    try:
        cases: dict[str, dict] = {}
        for nom_constructeur in SCENARIOS:
            base = racine / nom_constructeur
            base.mkdir(parents=True, exist_ok=True)
            cases.update(_run_cases(base, nom_constructeur))
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            json.dumps(
                {
                    "recorded": (
                        "sortie observee de `check_pending` (code de sortie, stdout, "
                        "stderr), avant la decomposition du coeur de la gate"
                    ),
                    "cases": cases,
                },
                ensure_ascii=False,
                indent=2,
                sort_keys=True,
            )
            + "\n",
            encoding="utf-8",
        )
    finally:
        shutil.rmtree(racine, ignore_errors=True)


if __name__ == "__main__":  # pragma: no cover - outil de main
    if "--write-golden" in sys.argv:
        _write_golden(GOLDEN_PATH)
        print(f"temoin ecrit : {GOLDEN_PATH}")
    else:
        raise SystemExit("usage: test_debt_ledger_pending.py --write-golden")
