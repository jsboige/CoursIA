"""Rejeu isole des tests rouges de l'arbre combine, a la meme tete (#30167).

Pourquoi ce module existe
-------------------------
Quand l'organe d'integrite de l'arbre combine (`premerge_combined_check.py`)
rougit a la tete exacte d'une PR approuvee, `merge_ready` journalise
`combined-tree-red:<test>` et retire la PR de la file : fail-closed correct,
mais sans rejeu, sans quarantaine, et sans surface de reprise.

Le trou : le gauntlet (`test_guard_gauntlet.py::test_original_intact_under_
all_faults`) est instable -- un rouge isole ne dit pas si l'arbre est vraiment
rouge, ou si c'est le test qui flake.

La surface de ce module, sur le modele de la sonde locale de #28131
(`merge_ready_perimeter.py`) : **le meme organe**, sur **la meme tete**, scope
aux seuls tests rouges -- sans recopier la grammaire d'aucun autre organe.
  * c'est le MEME organe (`premerge_combined_check.py`), sur la MEME tete
    (verifiee), sur le MEME arbre combine ;
  * la grammaire du perimetre n'est PAS dupliquee : ce module n'appelle ni
    `check_pr_perimeter.py`, ni ses verdicts ; il lit la JSON que
    `premerge_combined_check.py` publie deja (`verdict`, `failed`,
    `failure_detail`, `output_tail`).

  1. la tete : la tete courante de la PR doit etre la tete evaluee -- sinon le
     rejeu porterait sur un autre etat que celui qui a ete mesure (fail-closed) ;
  2. l'organe : `premerge_combined_check.py --test <rouge> --reuse-worktree`,
     scope aux seuls tests rouges de la passe ;
  3. la lecture : GREEN -> le rouge etait isole, la PR n'est pas sautee ;
     RED / illisible -> quarantaine (la PR est gelee, pas simplement sautee).

Fail-closed : tout rejeu impossible (tete inconnue ou deplacee, organe
illisible, rc inattendu, aucun test rouge nomme) vaut quarantaine. Un rejeu
non fait n'est pas un rejeu vert.

Le module ne touche ni a `premerge_combined_check.py`, ni a
`check_pr_perimeter.py` (ni grammaire, ni verdict).
"""

from __future__ import annotations

import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

REPO_ROOT = Path(__file__).resolve().parent.parent.parent

#: Organe d'integrite de l'arbre combine -- le MEME que l'etape 5quinquies de
#: `merge_ready`. Le rejeu l'appelle en le scoping aux seuls tests rouges
#: (`--test` remplace la liste `INTEGRITY_TESTS`).
ORGAN = "scripts/coordination/premerge_combined_check.py"

#: Bornes de la trace journalisee : la cause doit etre LISIBLE dans la
#: decision (une ligne), pas un bloc de sortie pytest.
LOG_TRACE_MAX = 300


class RunResultLike(Protocol):
    returncode: int
    stdout: str
    stderr: str


class RunnerLike(Protocol):
    def run(self, cmd: list[str], env: dict[str, str] | None = None) -> RunResultLike: ...


@dataclass(frozen=True)
class ReplayVerdict:
    """Verdict du rejeu isole, a la tete evaluee.

    ``outcome`` :
      * ``"green"``    -- rejeu fait, les tests rouges sont verts a la meme
                          tete : le rouge etait isole, la PR n'est pas sautee ;
      * ``"red"``      -- rejeu fait, toujours rouge : quarantaine ;
      * ``"impossible"`` -- rejeu IMPOSSIBLE (tete inconnue/deplacee, organe
                          illisible, rc inattendu, aucun test nomme) :
                          fail-closed, quarantaine.
    ``action`` : l'action journalisee -- ``rejeu-vert`` ou ``quarantaine``.
    ``detail`` : la trace pytest (queue bornee) qui fonde le verdict.
    ``head``   : la tete evaluee (celle sur laquelle porte le rejeu).
    """

    outcome: str
    action: str
    detail: str
    head: str | None = None


def replay_failed_tests(
    runner: RunnerLike,
    repo_slug: str,
    pr: int,
    head: str,
    failed: tuple[str, ...],
    worktree: Path | None,
    gh_env: dict[str, str],
) -> ReplayVerdict:
    """Rejeu des tests rouges de l'arbre combine, a la tete evaluee.

    Trois etapes, dans cet ordre (modele de `merge_ready_perimeter.py`) :
      1. la tete : la tete courante de la PR doit etre ``head`` ;
      2. l'organe : `premerge_combined_check.py` scope aux ``failed`` ;
      3. la lecture : GREEN / RED / illisible.

    ``worktree`` non nul : le rejeu reutilise le worktree de la passe
    (`--reuse-worktree`) -- meme arbre combine, meme tete, pas de re-fetch.
    ``worktree`` nul : l'organe construit son propre worktree pour ``head``
    (meme tete = meme arbre combine).

    ``failed`` vide : rien a rejouer -> rejeu impossible -> quarantaine.
    """
    if not failed:
        return _verdict("impossible", "quarantaine",
                        "rejeu-impossible:aucun-test-rouge-nomme", head)

    sha = _head_sha(runner, pr, gh_env, repo_slug)
    if sha is None:
        return _verdict("impossible", "quarantaine",
                        "rejeu-impossible:tete-inconnue", head)
    if sha != head:
        return _verdict("impossible", "quarantaine",
                        f"rejeu-impossible:tete-deplacee:{sha}", head)

    argv = [sys.executable, str(REPO_ROOT / ORGAN),
            "--pr", str(pr), "--head", head, "--json"]
    if worktree is not None:
        argv += ["--worktree", str(worktree), "--reuse-worktree"]
    for test_id in failed:
        argv += ["--test", test_id]
    res = runner.run(argv, env=gh_env)
    payload = _parse_json(res)
    trace = _trace(res, payload)
    verdict = payload.get("verdict")
    if res.returncode == 0 and verdict == "GREEN":
        return _verdict("green", "rejeu-vert", trace, head)
    if res.returncode == 1 and verdict == "RED":
        return _verdict("red", "quarantaine", trace, head)
    return _verdict("impossible", "quarantaine",
                    f"rejeu-impossible:rc-{res.returncode}", head)


def _verdict(
    outcome: str, action: str, detail: str, head: str | None
) -> ReplayVerdict:
    """Construit le verdict ET le journalise : la decision porte l'action et
    la trace, dans les deux issues (rejeu-vert / quarantaine)."""
    v = ReplayVerdict(outcome=outcome, action=action, detail=detail, head=head)
    print(f"[combined-tree-replay] tete={head} outcome={outcome} "
          f"action={action} | trace: {detail}", file=sys.stderr)
    return v


def _head_sha(
    runner: RunnerLike, pr: int, gh_env: dict[str, str], repo_slug: str
) -> str | None:
    res = runner.run(
        ["gh", "api", f"repos/{repo_slug}/pulls/{pr}", "--jq", ".head.sha"],
        env=gh_env,
    )
    if res.returncode != 0:
        return None
    sha = (res.stdout or "").strip()
    return sha or None


def _parse_json(res: RunResultLike) -> dict:
    """La JSON de l'organe est la DERNIERE ligne de sortie (meme convention
    que l'etape 5quinquies de `merge_ready`). Illisible -> ``{}``."""
    lines = (res.stdout or "").strip().splitlines()
    if not lines:
        return {}
    try:
        parsed = json.loads(lines[-1])
    except ValueError:
        return {}
    return parsed if isinstance(parsed, dict) else {}


def _trace(res: RunResultLike, payload: dict) -> str:
    """La cause du rouge : la section FAILURES de pytest (`failure_detail`),
    sinon la queue de sortie (`output_tail`) -- aplatie en une ligne bornee."""
    brut = payload.get("failure_detail") or payload.get("output_tail") or ""
    return _one_line(brut, LOG_TRACE_MAX)


def _one_line(text: str, limit: int) -> str:
    flat = " ".join((text or "").split())
    if len(flat) <= limit:
        return flat
    return flat[: limit - 3] + "..."
