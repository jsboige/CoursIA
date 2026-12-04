#!/usr/bin/env python3
"""PR-gate-absent detector -- the missing ORGAN for issue #10928.

The required check ``PR gate`` (scripts/pr_gate.py, workflow pr-gate.yml) is the
single status check that main's branch protection requires. When it is absent
from a PR's status-check rollup -- never reported, not red -- the PR is
``BLOCKED`` while *every* visible signal reads green: ``gh pr checks`` shows 0
failures, 0 pending, ``mergeable: MERGEABLE``. A required context that is never
reported blocks without displaying anything.

Three distinct causes were measured firsthand on 2026-08-14 (issue #10928):

  - #10898 : the head commit's SUBJECT contained the literal ``[skip ci]`` --
    GitHub skipped every ``pull_request`` workflow (only CodeQL ran). Fixed by a
    re-push whose message does not carry the token.
  - #10558 : PR opened by the bot (``github-actions[bot]`` in REST,
    ``app/github-actions`` in GraphQL -- both recognised since #15758). A push
    made with ``GITHUB_TOKEN`` does not create a new workflow run (GitHub
    anti-recursion) -- structural, by design, but nowhere written.
  - #10902 : unknown cause; the PR was ``DIRTY`` and its rebase re-triggered CI.

This tool is an ADVISORY organ, never blocking (it cannot block: the missing
context IS the blocker). On each sweep it:

  - flags OPEN non-draft PRs whose rollup has NO ``PR gate`` check-run, and
  - labels ``pr-gate-missing`` (regular) / ``pr-gate-missing-bot`` (bot PRs),
    and posts a remediation comment once (marker-guarded, no spam on re-runs).

PRs whose ``PR gate`` is present but queued/in_progress are NOT flagged:
presence is the signal, conclusion is not (acceptance #1 -- a young PR has the
check-run with no conclusion yet, which is normal).

The classification core (``classify``) is a PURE function -- no network -- so it
is unit-tested with fixtures in ``scripts/tests/test_pr_gate_missing.py``. The
``main`` driver wires it to ``gh`` and applies/removes labels and comments
idempotently.

Usage::

    python scripts/pr_gate_missing.py --dry-run        # log only, no labels
    python scripts/pr_gate_missing.py                  # apply (CI cron)
    python scripts/pr_gate_missing.py --label NAME     # override label name

Exit code is always 0 (advisory). The actionable payload is the set of labeled
PRs and their comments, NEVER the green conclusion.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys

LABEL_DEFAULT = "pr-gate-missing"
LABEL_BOT_DEFAULT = "pr-gate-missing-bot"
LABEL_COLOR = "b60205"  # red -- "invisible required-context blocker, needs a push"
LABEL_BOT_COLOR = "d93f0b"  # orange -- "structural bot case (GITHUB_TOKEN anti-recursion)"
# GitHub rejette toute description de label de plus de 100 caracteres, et
# `ensure_label` avalait ce refus (mesure #15621 : 108 c ici, 121 c et 145 c
# plus bas -- les trois labels etaient absents du depot tandis que le sweep
# lisait `mode=apply`). La limite est epinglee par
# `test_label_descriptions_within_github_limit` : elles derivent facilement.
LABEL_DESC = ("PR gate absent du rollup: contexte requis jamais rapporte, "
              "PR bloquee, checks verts (#10928)")
LABEL_BOT_DESC = ("PR du bot sans PR gate: un push GITHUB_TOKEN ne cree pas "
                  "de workflow run -- merge admin (#10928)")

# Issue #14477 (cause 5, mesuree 2026-09-03 sur #14220) : une PR en conflit
# avec main ne recoit AUCUN run `pull_request` -- GitHub ne calcule pas de
# merge-ref, donc ne dispatche rien. La re-poussee a vide, remede des causes
# 1/3/4, y est INERTE (mesuree : un commit vide sous identite humaine n'a cree
# aucun run). Label distinct : le remede n'est pas un push, c'est un conflit.
LABEL_CONFLICT_DEFAULT = "pr-gate-conflict"

# #16624 -- cap on automatic retarget remediations per pass. Each dispatch
# parks an ephemeral runner for a short aggregation and posts one comment's
# worth of notification; the measured population was 1 PR, and a burst of
# retargets arriving together would otherwise fire them all in one sweep.
MAX_AUTO_REMEDIATE = 5
# Causes dont le rattrapage passe par le dispatch de pr-gate-rerun.yml.
# Le plafond MAX_AUTO_REMEDIATE est partage entre ces causes sur chaque passe.
# retarget : #16624. bot : mesure #28962 (2026-12-01) -- le dispatch a pose
# le verdict sur la tete d'un PR bot (#29482, 06:34Z) la ou le conseil seul
# la laissait sans gate pendant 15 h.
AUTO_REMEDIATE_CAUSES = ("retarget", "bot")
LABEL_CONFLICT_COLOR = "fdd0a2"  # saumon -- "PR dirty, remede = resoudre le conflit"
LABEL_CONFLICT_DESC = ("PR gate absent: PR en conflit avec main, aucun run "
                       "pull_request tant que le conflit dure (#14477)")

# La classe mesuree le 2026-12-04 sur #30051 : un `PR gate` VERT est present
# dans le rollup, mais il a ete cree par l'API Checks (`details_url` en
# `/runs/<id>`, `external_id` vide, `started_at == completed_at`, suite
# etrangere) et AUCUN run de `.github/workflows/pr-gate.yml` n'existe sur la
# tete. GitHub ne compte pas ce check comme le contexte requis : la PR reste
# `BLOCKED` alors que `mergeable=MERGEABLE` et `reviewDecision=APPROVED`.
# `classify()` lisait le FOLD (`GATE_NAME in rollup_names`) et rendait donc
# `has_gate` -- la classe n'etait jamais signalee, et le remede automatique du
# sweep (dispatch de pr-gate-rerun.yml, qui POSTe) ne fait que recreer le meme
# check synthetique. Population mesuree : 163 PRs ouvertes base=main non
# brouillon, #30051 seul cas synthetique, 0 PR CLEAN/UNSTABLE sans run reel
# vert, 0 des 40 dernieres PRs mergees sans run reel.
LABEL_SYNTHETIC_DEFAULT = "pr-gate-synthetic"
LABEL_SYNTHETIC_COLOR = "5319e7"  # violet -- "verdict vert POSTe, contexte requis non satisfait"
LABEL_SYNTHETIC_DESC = ("PR gate vert mais POSTe hors run de workflow: "
                        "contexte requis non satisfait (#10928)")

# The exact check-run name posted by pr_gate.py --self-name "PR gate" and
# required by main's branch protection. Renaming here silently detaches the
# detector (same invariant as pr-gate.yml: keep the string stable).
GATE_NAME = "PR gate"

# Le segment qui distingue un check-run ne d'un JOB DE WORKFLOW d'un check-run
# cree par l'API Checks (POST). Meme tell que `pr_gate.py::_foreign_suite_detail`
# (#21505) : une URL de details qui ne porte pas `/actions/runs/` signale une
# suite etrangere. Mesure #30051 (2026-12-04) : `details_url` =
# `https://github.com/jsboige/CoursIA/runs/144641126563`, `external_id` vide,
# 0 s de duree, alimente en `output.title` -- signature d'un POST.
GATE_REAL_SEGMENT = "/actions/runs/"

# Le bot du depot n'a pas UNE orthographe : elle depend de l'API qui le rend.
# Mesure #15758 (2026-09-12, sur #15678) : REST -- la source du collecteur,
# `/pulls` puis `.user.login` -- ecrit `github-actions[bot]` ; GraphQL (`gh pr
# view --json author`) ecrit `app/github-actions` ; le champ brut
# `author.login` ecrit `github-actions`. La constante unique d'origine portait
# l'orthographe GraphQL pendant que le collecteur lisait en REST, donc
# l'egalite etait fausse pour TOUTE PR du bot : `bot_missing` et la cause
# `bot` etaient structurellement inatteignables. Les trois orthographes
# mesurees sont ici, comme dans les autres organes qui lisent un auteur
# (`ci/guard_comment_upsert.py` GUARD_BOT_LOGINS, `pick_idle_grain.py`
# AUTOMATION_AUTHORS, `review_coverage.py`).
BOT_LOGINS = frozenset({"app/github-actions", "github-actions[bot]",
                        "github-actions"})


def is_bot_author(login: object) -> bool:
    """L'auteur est-il le bot du depot, quelle que soit l'orthographe rendue ?

    Point de comparaison UNIQUE : les deux sites (`classify`, verdict
    `bot_missing`, et `prescribe`, cause `bot`) l'appellent, donc une
    quatrieme orthographe ne peut pas n'en corriger qu'un seul.
    """
    return (login or "") in BOT_LOGINS


# Marker framing the advisory comment, so re-runs can find and update it.
COMMENT_MARKER_START = "<!-- PR-GATE-MISSING:START -->"
COMMENT_MARKER_END = "<!-- PR-GATE-MISSING:END -->"

# Titre du commentaire : deux classes, deux titres. La classe synthetique
# (#30051) a bien un `PR gate` DANS le rollup -- titrer « absent du rollup »
# serait faux et enverrait la lane chercher un check qui existe.
COMMENT_TITLE_ABSENT = "## PR gate absent du rollup (advisory, #10928)"
COMMENT_TITLE_SYNTHETIC = ("## PR gate present mais POSTe hors run de workflow "
                           "(advisory, #10928)")

# Issue #14477 -- the remediation is now CAUSE-DEPENDENT (design-gate tranche
# par le coordinateur, acceptance : "la prescription est fonction de la cause,
# jamais un texte unique"). Une re-poussee a vide est le bon remede pour
# `skip_ci` / `retarget`, le MAUVAIS pour `conflict` (inerte, mesuree #14220).
# Les textes doivent nommer la cause mesuree, jamais une cause supposee --
# `prescribe()` produit le detail, `remediation_for()` le texte.

REMEDIATION_SKIP_CI = (
    "`PR gate` est absent du rollup de cette PR : elle est bloquee par un "
    "contexte requis qui n'a jamais ete rapporte, malgre des checks verts "
    "(issue #10928). Cause mesuree : le sujet du commit de tete porte le token "
    "`[skip ci]` -- GitHub a ignore tous les workflows `pull_request`.\n\n"
    "- Remede : **un nouveau push** dont le message ne porte pas le token "
    "(`git merge origin/main` puis push, ou un commit a message nu).\n"
    "- `close` / `reopen` **ne relance rien** : seul un evenement `synchronize` "
    "refait partir les workflows `pull_request`."
)

REMEDIATION_CONFLICT = (
    "`PR gate` est absent du rollup de cette PR car elle est **en conflit "
    "avec `main`** (`mergeable_state = dirty`). Tant que le conflit n'est pas "
    "resolu, GitHub ne calcule pas de merge-ref, donc n'emet AUCUN workflow "
    "`pull_request` -- une re-poussee a vide est inerte (mesuree sur #14220, "
    "2026-09-03 : un commit vide sous identite humaine n'a cree aucun run, "
    "issue #14477 cause 5).\n\n"
    "- Remede : resoudre le conflit -- `git merge origin/main`, resolution "
    "deliberee, push.\n"
    "- Ne pas depenser un commit vide : il ne sera pas lu tant que la PR "
    "reste `dirty`."
)

REMEDIATION_RETARGET = (
    "`PR gate` est absent du rollup de cette PR : sa base a change apres son "
    "dernier run `pull_request` (issue #14477 cause 4). Le retarget emet "
    "l'action `edited`, que pr-gate.yml n'ecoute pas (types par defaut "
    "`opened` / `synchronize` / `reopened`, et `edited` y est tenu hors types "
    "de facon deliberee -- #16624 rev. ai-01 2026-09-18 : un job-level guard "
    "emettrait un check-run `skipped` homonyme qui, en latest-wins, "
    "recouvrirait un verdict et debloquerait une PR rouge). Aucune fenetre "
    "n'a donc rerendu le check -- le rattrapage passe par ce balayage.\n\n"
    "- Remede qui DEBLOQUE : **`gh pr close N && gh pr reopen N` depuis un "
    "token UTILISATEUR** -- `reopened` EST un type de declenchement par "
    "defaut ; mesure sur #16574 (2026-09-18, issue #16624) : tete inchangee, "
    "`reviewDecision` conserve, DWELL non reset, run du gate parti dans la "
    "minute. Le meme geste fait par un token bot (GITHUB_TOKEN) est INERT -- "
    "l'anti-recursion GitHub ne cree aucun run.\n"
    "- **Le dispatch de ce balayage ne DEBLOQUE PAS** : il poste aussi "
    "`pr-gate-rerun.yml` pour la tete (`gh workflow run pr-gate-rerun.yml -f "
    "pr_number=... -f head_sha=...`), un `workflow_dispatch` qui calcule un "
    "verdict (meme `pr_gate.py` que le gate reel, jamais asserte) et le POSTE "
    "hors de tout run de `pr-gate.yml`. Ce check vert ne satisfait pas le "
    "contexte requis (mesure #30051, 2026-12-04 : `BLOCKED` plusieurs heures "
    "avec un seul `PR gate` POSTe) ; la PR passe au balayage suivant en classe "
    "`pr-gate-synthetic`, avec le remede de cette classe.\n"
    "- Remede lourd (valide mais cher) : **commit vide a arbre identique** "
    "(declenche un `synchronize` sans toucher au contenu) -- la nouvelle tete "
    "RESET le DWELL et invalide un `APPROVED` exact-head (re-review due, "
    "#16624) : ne le preferer que si le close/reopen utilisateur est "
    "impossible. Mesure d'efficacite sur #14441 : 7 runs -> 31 runs, le `PR "
    "gate` et `Secret Scan` sont re-dispatchs.\n"
    "  TREE=$(git rev-parse HEAD^{tree}); PARENT=$(git rev-parse HEAD)\n"
    "  NEW=$(git commit-tree $TREE -p $PARENT -m 'chore: wake pull_request workflows after base retarget')\n"
    "  git push origin $NEW:<branche>\n"
)

REMEDIATION_SYNTHETIC = (
    "`PR gate` est **present et vert** dans le rollup de cette PR, et elle est "
    "pourtant `BLOCKED` : le verdict a ete POSTe par l'API Checks "
    "(`details_url` sans `/actions/runs/`, `external_id` vide, duree 0 s) et "
    "**aucun run de `.github/workflows/pr-gate.yml` n'existe sur la tete**. "
    "Ce check ne compte pas comme le contexte requis.\n\n"
    "- Mesure sur #30051 (2026-12-04) : le seul contexte requis de `main` est "
    "`PR gate` (toute autre exigence de protection desactivee, 0 regle "
    "active), `mergeable=MERGEABLE`, `reviewDecision=APPROVED`, un seul `PR "
    "gate` vert et POSTe, etat `BLOCKED` stable plusieurs heures apres le "
    "POST.\n"
    "- Controle de population : 163 PRs ouvertes base=main non brouillon, "
    "#30051 seul cas ; 450 PRs mergees sur 9 jours, 0 mergee avec un gate POSTe "
    "seul ; les 8 PRs reciblees n'ont ete mergees qu'apres un push.\n"
    "- **Ne PAS re-dispatcher `pr-gate-rerun.yml`** : ce harnais POSTe un "
    "verdict, il recree donc le meme check synthetique.\n"
    "- Remede qui produit un run REEL (les types de `pr-gate.yml` sont "
    "`opened` / `synchronize` / `reopened` / `ready_for_review`) :\n"
    "  1. **`gh pr close N && gh pr reopen N` depuis un token UTILISATEUR** "
    "-- `reopened` est un type par defaut ; tete inchangee, `reviewDecision` "
    "conserve, DWELL non reset, run parti dans la minute (mesure sur #16574, "
    "#16624). Par un token bot : inerte.\n"
    "  2. **un push sur la branche** (`synchronize`) -- un commit vide a arbre "
    "identique suffit ; il RESET le DWELL et invalide un `APPROVED` "
    "exact-head (re-review due) :\n"
    "     TREE=$(git rev-parse HEAD^{tree}); PARENT=$(git rev-parse HEAD)\n"
    "     NEW=$(git commit-tree $TREE -p $PARENT -m 'chore: wake pr-gate after retarget')\n"
    "     git push origin $NEW:<branche>\n"
    "- Si le sujet du commit de tete porte `[skip ci]`, le close/reopen est "
    "inerte aussi : seul un push dont le message ne porte pas le token "
    "repart.\n"
    "- La cause de l'absence de run est celle du retarget : `edited` n'est pas "
    "un type de declenchement de `pr-gate.yml` (deliberement, #16624), donc un "
    "changement de base n'emet aucun run.\n"
)

REMEDIATION_UNKNOWN = (
    "`PR gate` est absent du rollup de cette PR et **la cause n'est pas "
    "determinee** : les mesures suivantes ont ete faites, aucune ne tranche.\n"
    "- `mergeable_state` = {ms} (pas `dirty`) ;\n"
    "- aucun evenement `base_ref_changed` dans la timeline ;\n"
    "- le sujet du commit de tete ne porte pas le token `[skip ci]` ;\n"
    "- auteur : {author} (pas une PR bot).\n\n"
    "Un remede au hasard coute un commit sans effet (issue #14477 : la "
    "prescription est fonction de la cause). Signaler ce cas sur le dashboard "
    "de coordination pour investigation manuelle -- c'est le cas non "
    "identifie #10902 qui reste en suspens."
)

REMEDIATION_BOT = (
    "PR ouverte par le bot du depot (son login est nomme dans la ligne "
    "« Cause mesuree » ci-dessous ; il s'ecrit `github-actions[bot]` en REST et "
    "`app/github-actions` en GraphQL) sans `PR gate` dans son "
    "rollup (issue #10928).\n\n"
    "- Ce balayage dispatch une aggregation pour la tete (`gh workflow run "
    "pr-gate-rerun.yml -f pr_number=... -f head_sha=...`) : le verdict POSTE "
    "est calcule par le meme `pr_gate.py` que le gate reel, jamais asserte "
    "(#28962, 2026-12-01 : `PR gate` en succes POSTe sur la tete `c63fd992acc` "
    "de #29482 a 06:34Z).\n"
    "- Ce check POSTE est lisible mais **ne DEBLOQUE PAS** : #29482 est restee "
    "ouverte deux jours de plus et a ete mergee le 2026-12-03 sur une tete "
    "ULTERIEURE (`09665ecfcfd0`), porteuse d'un run REEL. Le run REEL vient "
    "d'un push du bot (`synchronize`) ; a defaut, `gh pr close N && gh pr "
    "reopen N` depuis un token UTILISATEUR. Un `close` / `reopen` fait par le "
    "token du bot ne relance rien.\n"
)


def _entry_name(entry: object) -> str:
    """Nom d'une entree de rollup -- deux formes tolerees.

    Le collecteur REST emet des dicts (``name`` + ``details_url``) ; les
    fixtures et d'anciens consommateurs emettent des chaines nues. Lire les
    deux formes ici evite un second dialecte (meme invariant que
    ``classify_input``, #15621).
    """
    if isinstance(entry, str):
        return entry
    if isinstance(entry, dict):
        return entry.get("name") or entry.get("context") or ""
    return ""


def _entry_details_url(entry: object) -> str:
    """``details_url`` d'une entree de rollup (vide si la forme n'en porte pas)."""
    if isinstance(entry, dict):
        return entry.get("details_url") or entry.get("detailsUrl") or ""
    return ""


def gate_entries(pr: dict) -> list:
    """Les entrees de rollup nommees exactement ``PR gate``."""
    return [e for e in (pr.get("statusCheckRollup") or [])
            if _entry_name(e) == GATE_NAME]


def gate_is_real(pr: dict) -> bool:
    """Un run de WORKFLOW a-t-il rapporte ``PR gate`` sur cette tete ?

    Vrai des qu'une entree porte le segment ``/actions/runs/`` dans son
    ``details_url`` -- signature d'un check-run de job. Une entree sans
    ``details_url`` ne tranche pas : on la compte comme reelle (comportement
    inchange, fail-open, aucune classe nouvelle inventee).
    """
    return any(GATE_REAL_SEGMENT in _entry_details_url(e) for e in gate_entries(pr))


def gate_is_synthetic_only(pr: dict) -> bool:
    """``PR gate`` present, et AUCUNE entree rattachee a un run de workflow.

    Ne rend Vrai que si TOUTES les entrees portent un ``details_url`` et
    qu'aucune ne porte ``/actions/runs/`` : une forme sans ``details_url``
    reste indeterminee et n'est jamais reclassee (pas de faux positif).
    """
    entries = gate_entries(pr)
    if not entries:
        return False
    details = [_entry_details_url(e) for e in entries]
    return all(details) and not any(GATE_REAL_SEGMENT in d for d in details)


def rollup_names(pr: dict) -> list[str]:
    """Check-run names / status contexts present in the PR's rollup.

    ``statusCheckRollup`` entries are either check-runs (carry ``name``) or
    status contexts (carry ``context``). Presence -- regardless of conclusion --
    is what matters: a queued/in_progress ``PR gate`` is not a defect.
    """
    names = []
    for entry in (pr.get("statusCheckRollup") or []):
        name = _entry_name(entry)
        if name:
            names.append(name)
    return names


def classify(pr: dict) -> tuple[str, str]:
    """Classify one open PR against its status-check rollup.

    Args:
        pr: ``{"number", "base_ref_name", "is_draft", "author_login",
               "statusCheckRollup": [...]}``

    Returns:
        ``(verdict, detail)`` where verdict is one of:
        ``"excluded_base"`` -- base branch != main: ``pr-gate.yml`` only fires on
            ``pull_request: branches: [main]``, so the check never appears here
            by design (false positive if flagged)
        ``"draft"``         -- draft PR: not mergeable yet, flagging is noise
        ``"has_gate"``      -- ``PR gate`` present and reported by a workflow run
            (any conclusion) -- not a defect
        ``"synthetic_gate"``-- ``PR gate`` present but ONLY as a Checks-API POST
            (foreign suite, no ``pr-gate.yml`` run on the head): GitHub does not
            count it as the required context, the PR stays BLOCKED (#30051)
        ``"bot_missing"``   -- bot PR, no ``PR gate`` (structural GITHUB_TOKEN case)
        ``"missing"``       -- the defect: no ``PR gate``, non-bot, non-draft
    """
    number = pr.get("number")
    if pr.get("base_ref_name") and pr["base_ref_name"] != "main":
        return ("excluded_base", f"#{number} base={pr['base_ref_name']} (pr-gate.yml ne tire que sur main)")
    if pr.get("is_draft"):
        return ("draft", f"#{number} draft PR, non mergeable")
    if gate_is_synthetic_only(pr):
        return ("synthetic_gate",
                (f"#{number} PR gate present mais POSTe (details_url sans "
                 f"{GATE_REAL_SEGMENT}) : aucun run de pr-gate.yml sur la tete, "
                 f"contexte requis non satisfait"))
    if GATE_NAME in rollup_names(pr):
        return ("has_gate", f"#{number} PR gate present (conclusion: {len(rollup_names(pr))} checks)")
    if is_bot_author(pr.get("author_login")):
        return ("bot_missing",
                f"#{number} bot PR, no PR gate (structural; auteur "
                f"{pr.get('author_login')})")
    return ("missing", f"#{number} PR gate absent du rollup")


def head_subject(pr: dict) -> str:
    """Sujet du commit de tete (champ ``head_subject``, fourni par le driver)."""
    return (pr.get("head_subject") or "").strip()


def prescribe(pr: dict) -> tuple[str, str]:
    """Prescrire le remede par cause -- design-gate #14477.

    Entrees mesurees par le driver (noms du contrat, valeur lue jamais
    supposee : ``mergeable_state``, ``base_changed_at`` (horodatage du dernier
    evenement ``base_ref_changed``, None si jamais), ``last_pr_run_at``
    (horodatage du dernier run ``pull_request`` du workflow PR gate sur la
    tete, None si aucun), ``head_subject``, ``author_login``).

    Ordre impose par #14477 (le dirty domine : il supprime TOUT run
    ``pull_request``, meme apres re-push -- mesure sur #14220 ; les causes
    suivantes agissent ensuite) :

        conflict  -> ``mergeable_state == "dirty"`` : remede = resoudre le
                     conflit, JAMAIS la re-poussee a vide
        retarget  -> un ``base_ref_changed`` postérieur au dernier run
                     ``pull_request`` : remede = commit vide a arbre identique
        skip_ci   -> token ``[skip ci]`` dans le sujet de tete (cause #10898)
        bot       -> auteur = bot du depot, quelle que soit l'orthographe
                     rendue (cause #10558 ; multi-orthographe #15758)
        unknown   -> aucune des quatre : nommer les mesures, ne rien prescrire

    Returns:
        ``(cause, detail)`` ou ``detail`` porte les VALEURS lues.
    """
    ms = pr.get("mergeable_state")
    if ms == "dirty":
        return ("conflict", "mergeable_state=dirty (PR en conflit avec main)")
    changed = pr.get("base_changed_at")
    last = pr.get("last_pr_run_at")
    if changed and (not last or changed > last):
        return ("retarget",
                f"base_ref_changed={changed}, dernier run PR gate={last or 'aucun'}")
    if "[skip ci]" in head_subject(pr):
        return ("skip_ci", f"sujet de tete porte le token [skip ci] : {head_subject(pr)[:72]!r}")
    if is_bot_author(pr.get("author_login")):
        return ("bot",
                f"auteur {pr.get('author_login')} (bot du depot) -- "
                "push GITHUB_TOKEN sans run")
    return ("unknown",
            f"mergeable_state={ms}, pas de base_ref_changed, sujet sans [skip ci], "
            f"auteur {pr.get('author_login')}")


def remediation_for(cause: str, detail: str) -> str:
    """Texte de remediation pour une cause, valeurs mesurees ajoutees."""
    if cause == "conflict":
        return REMEDIATION_CONFLICT
    if cause == "retarget":
        return REMEDIATION_RETARGET
    if cause == "skip_ci":
        return REMEDIATION_SKIP_CI
    if cause == "bot":
        return REMEDIATION_BOT
    # unknown : le detail nomme les mesures faites (#14477 : "nommer les trois
    # mesures" -- pas de remede au hasard). On y relit les deux valeurs que le
    # texte du remede re-expose ; la forme du detail est garantie par
    # prescribe() et verifiee par les tests.
    ms = next((p.split("=", 1)[1] for p in detail.split(", ") if p.startswith("mergeable_state=")),
              "?")
    author = next((p[len("auteur "):] for p in detail.split(", ") if p.startswith("auteur ")),
                  "?")
    return REMEDIATION_UNKNOWN.format(ms=ms, author=author)


# ---------------------------------------------------------------------------
# gh wiring
# ---------------------------------------------------------------------------

def _gh_json(args: list[str]) -> object:
    """Run a gh command, return parsed JSON (or None if empty). Raise on failure."""
    proc = subprocess.run(
        ["gh", *args],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh failed ({proc.returncode}): {proc.stderr.strip() or proc.stdout.strip()}")
    if not proc.stdout.strip():
        return None
    return json.loads(proc.stdout)


def _parse_json_stream(text: str) -> list:
    """Parse consecutive JSON documents into one flat list of rows.

    ``gh api --paginate --jq`` applies the jq program to EACH page and emits
    the outputs back to back -- not one array. Each document here is the jq
    result of one page (a list of row objects).
    """
    dec = json.JSONDecoder()
    rows: list = []
    idx, n = 0, len(text)
    while idx < n:
        while idx < n and text[idx] in " \t\r\n":
            idx += 1
        if idx >= n:
            break
        doc, idx = dec.raw_decode(text, idx)
        rows.extend(doc if isinstance(doc, list) else [doc])
    return rows


def _gh_rows(args: list[str]) -> list:
    """Run a gh command emitting a JSON stream, return flat rows."""
    proc = subprocess.run(
        ["gh", *args],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh failed ({proc.returncode}): {proc.stderr.strip() or proc.stdout.strip()}")
    if not proc.stdout.strip():
        return []
    return _parse_json_stream(proc.stdout)


def _gh_lines(args: list[str]) -> list[str]:
    """Run a gh command whose --jq emits bare scalars (gh prints jq string
    results UNQUOTED -- ``2026-09-03T15:06:03Z``, not JSON), one per page."""
    proc = subprocess.run(
        ["gh", *args],
        capture_output=True, text=True, check=False, encoding="utf-8",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh failed ({proc.returncode}): {proc.stderr.strip() or proc.stdout.strip()}")
    return [line for line in proc.stdout.splitlines() if line.strip()]


def list_open_prs(repo: str) -> list[dict]:
    """Open PRs with the fields classify() needs -- REST, not GraphQL.

    The GraphQL rollup 504s on this repository's pool: measured 2026-08-17 in
    pr-gate-stale-sweep.yml (``gh pr list --limit 60 --json statusCheckRollup``
    = HTTP 504), re-measured 2026-09-03 at ``--limit 200`` (504 twice in a
    row). This organ now runs hourly next to the sweep (#14477), i.e. through
    busy hours too, so it collects the way the sweep does -- the same
    population, the same REST pagination, the same stated limit: /check-runs
    returns check runs only, not legacy commit statuses, and every check
    involved here is a check run.

    Check-runs are fetched only for PRs classify() will actually look at
    (base=main, non-draft): classify() rules those two out BEFORE reading the
    rollup, so excluded PRs never pay the per-PR call.
    """
    pulls = _gh_rows([
        "api", f"repos/{repo}/pulls?state=open&per_page=100", "--paginate",
        "--jq", '.[] | {number, draft: .draft, base: .base.ref, '
                'author: .user.login, labels: [.labels[] | {name}], '
                'sha: .head.sha, fork: (.head.repo == null or .head.repo.full_name != .base.repo.full_name)}',
    ])
    out: list[dict] = []
    for p in pulls:
        if p.get("fork"):
            out.append({"number": p["number"], "fork": True})
            continue
        rollup: list[dict] = []
        if p.get("base") == "main" and not p.get("draft"):
            # --paginate : un `PR gate` range en page 2 (> 100 jambes) etait
            # lu comme absent. Un tableau par page -> flux, d'ou _gh_rows.
            # `details_url` voyage avec le nom : c'est lui qui distingue un
            # check-run de job (`/actions/runs/...`) d'un POST de l'API Checks
            # (`/runs/<id>`), donc un `PR gate` qui satisfait le contexte requis
            # d'un `PR gate` vert que GitHub ne compte pas (#30051).
            rollup = _gh_rows([
                "api", f"repos/{repo}/commits/{p['sha']}/check-runs?per_page=100",
                "--paginate", "--jq",
                "[.check_runs[] | {name: .name, details_url: .details_url}]",
            ])
        out.append(classify_input(p["number"], p.get("base"), p.get("draft"),
                                  p.get("author"), rollup, p.get("labels")))
    return out


def classify_input(number: int, base: str | None, draft: object,
                   author: str | None, rollup: list[dict],
                   labels: list | None = None) -> dict:
    """La SEULE forme d'entree de ``classify()`` -- produite ici, pas ailleurs.

    Le collecteur et le consommateur ont diverge (#15621) : ``list_open_prs``
    s'est mis a emettre des cles plates a la migration REST (#14488) pendant que
    ``main`` continuait de relire des cles GraphQL (``baseRefName``,
    ``isDraft``, ``author``). Chaque ``.get()`` rendait son defaut, donc
    ``excluded_base``, ``draft`` et ``bot_missing`` etaient inatteignables --
    mesure en production : ``excluded_base: 0``, ``draft: 0`` sur 60 PRs
    ouvertes, dont 5 stackees et 2 drafts, classees ``missing`` a la place.

    Une seule fabrique, utilisee par le collecteur ET epinglee par les tests :
    un re-mappage ulterieur dans ``main`` fait rougir la suite au lieu de
    desactiver silencieusement trois verdicts.
    """
    return {
        "number": number,
        "base_ref_name": base,
        "is_draft": bool(draft),
        "author_login": author or "",
        "statusCheckRollup": rollup or [],
        "labels": labels or [],
    }


def enrich_candidate(repo: str, number: int) -> dict:
    """Measure the CAUSE fields for one candidate PR (gate absent).

    A few REST calls per candidate ONLY -- the pool of gate-absent PRs is
    small (a handful). Each value read here is the value the comment will
    name: never a presumed cause (#14477 acceptance: "le commentaire nomme la
    cause MESUREE, avec la valeur lue").

        pulls/N        -> mergeable_state (REST field; the gh CLI's
                          --json has no equivalent -- `mergeable` is a bool,
                          `mergeStateStatus` conflates BLOCKED with DIRTY)
        pr view        -> sujet du commit de tete (commits[-1].messageHeadline)
        issues/N/events-> dernier `base_ref_changed` (None si jamais)
        runs           -> dernier run `pull_request` du workflow PR gate
                          (None si aucun)
    """
    pull = _gh_json(["api", f"repos/{repo}/pulls/{number}",
                     "--jq", "{ms: .mergeable_state, sha: .head.sha}"]) or {}
    view = _gh_json(["pr", "view", str(number), "--repo", repo,
                     "--json", "commits"]) or {}
    commits = view.get("commits") or []
    head_subject = (commits[-1].get("messageHeadline") or "") if commits else ""
    # /events pages are reverse-chronological: the FIRST emitted document is
    # the most recent selection. jq takes .[0] within each page for the same
    # reason.
    changed_rows = _gh_lines([
        "api", f"repos/{repo}/issues/{number}/events", "--paginate", "--jq",
        "[.[] | select(.event == \"base_ref_changed\")] | .[0].created_at // empty",
    ])
    # Dernier run du WORKFLOW PR gate sur CE SHA -- pas "n'importe quel run
    # pull_request" : #14441 porte un run Always-on guards `edited` a
    # 11:55:50Z, posterieur a son retarget de 11:55:48Z ; seul un run du
    # workflow gate lui-meme, posterieur au retarget, disculpe la cause.
    # /actions/runs defaults to created desc: FIRST document = most recent.
    gate_run_rows = _gh_lines([
        "api", f"repos/{repo}/actions/runs?head_sha={pull.get('sha')}&per_page=100", "--jq",
        "[.workflow_runs[] | select(.name == \"PR gate\")] | sort_by(.created_at) | .[-1].created_at // empty",
    ])
    return {
        "mergeable_state": (pull or {}).get("ms"),
        "head_sha": (pull or {}).get("sha"),
        "head_subject": head_subject,
        "base_changed_at": changed_rows[0] if changed_rows else None,
        "last_pr_run_at": gate_run_rows[0] if gate_run_rows else None,
    }


def _gh_write(args: list[str], what: str) -> bool:
    """Run one gh WRITE, reporting a refusal instead of swallowing it.

    Mesure #15621 : `ensure_label` passait a `gh label create` une description de
    108 c (les deux autres faisaient 121 c et 145 c), au-dessus de la limite
    GitHub de 100. Le label n'etait jamais cree, `mode=apply` continuait de lire
    vert, et chaque `--add-label` en aval echouait pour la meme raison. Avec
    `check=False` + `capture_output=True`, ces refus ne laissaient AUCUNE trace :
    le log du sweep annoncait sept PRs signalees sans qu'aucun de ses trois
    labels n'existe.

    L'organe est advisory et ne doit pas faire tomber le sweep : il SIGNALE, il
    ne leve pas. Retourne True quand l'ecriture a ete acceptee.
    """
    proc = subprocess.run(["gh", *args], capture_output=True, text=True,
                          check=False, encoding="utf-8")
    if proc.returncode == 0:
        return True
    detail = (proc.stderr or proc.stdout or "").strip().splitlines()
    print(f"[pr-gate-missing] WARNING {what} refused (gh exit {proc.returncode}): "
          f"{detail[0] if detail else 'no output'}", file=sys.stderr)
    return False


def ensure_label(repo: str, name: str, color: str, desc: str, dry_run: bool) -> None:
    if dry_run:
        return
    _gh_write(["label", "create", name, "--repo", repo, "--color", color,
               "--description", desc, "--force"], f"label create {name!r}")


def has_label(pr: dict, name: str) -> bool:
    return any((lab.get("name") == name) for lab in (pr.get("labels") or []))


def apply_label(repo: str, number: int, name: str, dry_run: bool) -> None:
    if dry_run:
        return
    _gh_write(["pr", "edit", str(number), "--repo", repo, "--add-label", name],
              f"add-label {name!r} on #{number}")


def remove_label(repo: str, number: int, name: str, dry_run: bool) -> None:
    if dry_run:
        return
    _gh_write(["pr", "edit", str(number), "--repo", repo, "--remove-label", name],
              f"remove-label {name!r} on #{number}")


def existing_comment(repo: str, number: int) -> int | None:
    """Return the NUMERIC REST id of an existing PR-gate-missing comment, or None.

    L'id se lit par l'API REST. ``gh pr view --json comments`` rend un id de
    noeud GraphQL (``IC_...``), auquel ``issues/comments/{id}`` repond 404 --
    mesure du 2026-12-04 sur #29552 : noeud ``IC_kwDOH2Odns8AAAABtlwMKQ`` ->
    404, id REST 7354453033. Lu par la commande `pr view`, l'id rendu ici ne
    pouvait donc servir ni a relire le corps ni a le reecrire en place.
    """
    rows = _gh_rows([
        "api", f"repos/{repo}/issues/{number}/comments", "--paginate", "--jq",
        f'[.[] | select(.body | contains("{COMMENT_MARKER_START}")) | .id]',
    ])
    return next((int(r) for r in rows if str(r).isdigit()), None)


def comment_is_stale(repo: str, comment_id: int, remediation: str) -> bool:
    """Un commentaire marque porte-t-il une AUTRE remediation que l'actuelle ?

    Vrai seulement si le corps est lisible ET que le texte prescrit aujourd'hui
    n'y est pas. Un corps illisible (echec de lecture) est laisse tel quel --
    jamais de reecriture sur un faux « perime ». La comparaison porte le texte
    de remediation entier, pas seulement le titre : un changement de classe
    (`missing` -> `synthetic_gate`) et un remede corrige par une mesure
    reecrivent tous deux.
    """
    try:
        raw = _gh_json(["api", f"repos/{repo}/issues/comments/{comment_id}"])
    except RuntimeError:
        return False
    body = raw.get("body") if isinstance(raw, dict) else None
    if not isinstance(body, str) or not body:
        return False
    return remediation not in body


def _remediate_for(repo: str, number: int, extra: dict, verdict: str,
                   enriched: dict, args: object, counters: dict) -> None:
    """One gate-absent PR: label + comment, both driven by the measured cause.

    ``counters`` aggregates per-cause prints so the sweep log shows how the
    pool actually split (a "1 candidate" that is all ``unknown`` reads
    differently from one that is ``conflict``).

    #16624 -- cause ``retarget`` only: after the label/comment, DISPATCH the
    re-aggregation harness for the head. A close/reopen done by this organ's
    GITHUB_TOKEN would be inert (anti-recursion), and the empty-commit recipe
    resets the DWELL -- the dispatch is the one gesture that is both automatic
    and free. ``bot`` dispatches too (#28962): the harness POSTs a computed
    verdict on the head regardless of who pushed it -- measured on #29482.
    The other causes keep advice-only: a bot cannot resolve a conflict, and
    ``skip_ci`` needs a NEW commit from a user token.
    """
    cause, detail = prescribe({**enriched, **extra})
    counters["cause_" + cause] = counters.get("cause_" + cause, 0) + 1

    label = args.label
    if cause == "conflict":
        label = args.label_conflict
    elif verdict == "bot_missing":
        label = args.label_bot
    elif verdict == "synthetic_gate":
        label = args.label_synthetic
    remediation = remediation_for(cause, detail)
    if verdict == "synthetic_gate":
        # Le verdict vert est deja la : la prescription par cause (retarget ->
        # "dispatch pr-gate-rerun.yml") est INSUFFISANTE et dangereuse ici --
        # ce harnais POSTe, donc il ne satisfait pas le contexte requis et
        # recree le meme check synthetique. Le remede nomme un run REEL.
        remediation = REMEDIATION_SYNTHETIC

    if not has_label(enriched, label):
        apply_label(repo, number, label, args.dry_run)
    if not args.dry_run:
        body = _comment_body(
            remediation, f"Cause mesuree : {detail}",
            COMMENT_TITLE_SYNTHETIC
            if verdict == "synthetic_gate" else COMMENT_TITLE_ABSENT)
        comment_id = existing_comment(repo, number)
        if comment_id is None:
            post_comment(repo, number, body, args.dry_run)
        elif comment_is_stale(repo, comment_id, remediation):
            # Le commentaire marque decrit un etat qui n'est plus celui de la
            # PR : un `missing` disparait des que le dispatch POSTe son
            # verdict, et le commentaire « absent du rollup » restait seul
            # face a un gate present mais POSTe (#30051). Reecrit en place --
            # un PATCH garde le `createdAt`, il ne re-arme rien.
            retract_comment(repo, comment_id, body, args.dry_run)
            print(f"  #{number:<6} comment rewritten (class or remedy changed)")
    if cause == "conflict" and has_label(enriched, args.label):
        # The PR was flagged under the generic label by an earlier pass; the
        # conflict label now carries the accurate, choice-determining cause.
        remove_label(repo, number, args.label, args.dry_run)
    if (cause in AUTO_REMEDIATE_CAUSES and not args.dry_run
            and not getattr(args, "no_auto_remediate", False)
            and verdict != "synthetic_gate"
            and extra.get("head_sha")):
        if counters.get("auto_remediated", 0) >= MAX_AUTO_REMEDIATE:
            print(f"  #{number:<6} {cause} auto-remediation capped at "
                  f"{MAX_AUTO_REMEDIATE} this pass -- next sweep takes it")
        elif _gh_write(
            ["workflow", "run", "pr-gate-rerun.yml", "--repo", repo,
             "-f", f"pr_number={number}", "-f", f"head_sha={extra['head_sha']}"],
            f"dispatch pr-gate-rerun.yml for #{number}"):
            counters["auto_remediated"] = counters.get("auto_remediated", 0) + 1
            print(f"  #{number:<6} {cause.upper():<8} dispatch pr-gate-rerun.yml "
                  f"(head {extra['head_sha'][:10]}) -- verdict POSTe sous ~1 h")
    print(f"  #{number:<6} {verdict.upper():<8} cause={cause:<8} {detail}")


def post_comment(repo: str, number: int, body: str, dry_run: bool) -> None:
    if dry_run:
        return
    _gh_write(["pr", "comment", str(number), "--repo", repo, "--body", body],
              f"comment on #{number}")


def retract_comment(repo: str, comment_id: int, body: str, dry_run: bool) -> None:
    """Rewrite one PR-gate-missing comment in place (PATCH, idempotent).

    Hermes #15621 (c.16h54, point 3) : le commentaire marque laisse par un faux
    positif de classification affirmait des proprietes non mesurees (« auteur :
    (pas une PR bot) », « investigation manuelle ») -- le laisser tel quel
    fabrique du travail de coordination pour une cause triviale et design.
    """
    if dry_run:
        return
    _gh_write(["api", f"repos/{repo}/issues/comments/{comment_id}",
               "-X", "PATCH", "-f", f"body={body}"],
              f"retract comment {comment_id}")


def labeled_prs(repo: str, label: str) -> dict[int, bool]:
    """Map PR number -> has-label for all open PRs carrying ``label``.

    Needed so a PR that regains its ``PR gate`` (re-push) gets the label
    retracted idempotently. ``gh pr list`` can filter by label, one query per
    label is enough.
    """
    raw = _gh_json([
        "pr", "list", "--repo", repo, "--state", "open", "--limit", "200",
        "--label", label, "--json", "number,labels",
    ]) or []
    return {pr["number"]: True for pr in raw}


# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--dry-run", action="store_true", help="log classifications, apply no labels/comments")
    ap.add_argument("--repo", default=None, help="repo (default: gh default / GITHUB_REPOSITORY)")
    ap.add_argument("--label", default=LABEL_DEFAULT, help=f"regular label name (default: {LABEL_DEFAULT})")
    ap.add_argument("--label-bot", default=LABEL_BOT_DEFAULT, help=f"bot label name (default: {LABEL_BOT_DEFAULT})")
    ap.add_argument("--label-conflict", default=LABEL_CONFLICT_DEFAULT,
                    help=f"conflict label name (default: {LABEL_CONFLICT_DEFAULT})")
    ap.add_argument("--label-synthetic", default=LABEL_SYNTHETIC_DEFAULT,
                    help=f"posted-verdict label name (default: {LABEL_SYNTHETIC_DEFAULT})")
    ap.add_argument("--limit", type=int, default=0, help="cap PRs processed (0 = all)")
    ap.add_argument("--no-auto-remediate", action="store_true",
                    help="#16624: label/comment only -- never dispatch pr-gate-rerun.yml "
                         f"for retarget and bot causes (cap when on: {MAX_AUTO_REMEDIATE}/pass)")
    args = ap.parse_args(argv)

    repo = args.repo or (subprocess.run(
        ["gh", "repo", "view", "--json", "nameWithOwner", "-q", ".nameWithOwner"],
        capture_output=True, text=True, encoding="utf-8").stdout.strip()
        or "jsboige/CoursIA")

    if not args.dry_run:
        ensure_label(repo, args.label, LABEL_COLOR, LABEL_DESC, args.dry_run)
        ensure_label(repo, args.label_bot, LABEL_BOT_COLOR, LABEL_BOT_DESC, args.dry_run)
        ensure_label(repo, args.label_conflict, LABEL_CONFLICT_COLOR, LABEL_CONFLICT_DESC, args.dry_run)
        ensure_label(repo, args.label_synthetic, LABEL_SYNTHETIC_COLOR, LABEL_SYNTHETIC_DESC, args.dry_run)

    prs = list_open_prs(repo)
    skipped_fork = [pr["number"] for pr in prs if pr.get("fork")]
    prs = [pr for pr in prs if not pr.get("fork")]
    print(f"[pr-gate-missing] skipped_fork: {len(skipped_fork)} numbers={skipped_fork}")
    if args.limit:
        prs = prs[: args.limit]

    # Map of PRs currently carrying each label (to retract when the gate returns).
    labeled = labeled_prs(repo, args.label)
    labeled_bot = labeled_prs(repo, args.label_bot)
    labeled_conflict = labeled_prs(repo, args.label_conflict)
    labeled_synthetic = labeled_prs(repo, args.label_synthetic)

    counts = {"missing": 0, "bot_missing": 0, "has_gate": 0, "draft": 0,
              "excluded_base": 0, "synthetic_gate": 0}
    causes = {}
    print(f"[pr-gate-missing] repo={repo} mode={'dry-run' if args.dry_run else 'apply'} "
          f"open_prs={len(prs)} label={args.label}")

    for pr in prs:
        number = pr["number"]
        # Le collecteur livre DEJA la forme d'entree de classify() (#15621 :
        # ce bloc la reconstruisait avec des cles GraphQL que list_open_prs
        # n'emet pas, desactivant excluded_base / draft / bot_missing).
        enriched = pr
        verdict, why = classify(enriched)
        counts[verdict] = counts.get(verdict, 0) + 1

        if verdict in ("missing", "bot_missing", "synthetic_gate"):
            _remediate_for(repo, number, enrich_candidate(repo, number),
                           verdict, enriched, args, causes)
        elif verdict == "has_gate":
            # Gate back (re-push / conflict resolved): retract labels
            # idempotently. The comment is left as history -- the label
            # retraction IS the resolution signal.
            if number in labeled:
                remove_label(repo, number, args.label, args.dry_run)
                print(f"  #{number:<6} has_gate   {why}  (label retracted)")
            if number in labeled_bot:
                remove_label(repo, number, args.label_bot, args.dry_run)
                print(f"  #{number:<6} has_gate   {why}  (bot label retracted)")
            if number in labeled_conflict:
                remove_label(repo, number, args.label_conflict, args.dry_run)
                print(f"  #{number:<6} has_gate   {why}  (conflict label retracted)")
            if number in labeled_synthetic:
                # Un run REEL a fini par rapporter le gate (push/reopen) : la
                # classe synthetique est resolue, son label se retire.
                remove_label(repo, number, args.label_synthetic, args.dry_run)
                print(f"  #{number:<6} has_gate   {why}  (synthetic label retracted)")
        elif verdict in ("draft", "excluded_base"):
            # Hermes #15621 (c.16h54, point 3) : la retombee de label n'existait
            # que sur `has_gate` -- une PR signee « missing » par l'ancien
            # collapse de forme puis correctement reclassee gardait son label et
            # son commentaire FAUX a vie. Retrait symetrique, idempotent.
            _retract_reclassified(repo, number, verdict, why, args,
                                  labeled, labeled_bot, labeled_conflict,
                                  labeled_synthetic)

    print(f"[pr-gate-missing] done: {counts} causes={causes} "
          f"auto_remediated={causes.get('auto_remediated', 0)}")
    return 0


def _comment_body(remediation: str, cause_line: str = "",
                  title: str = COMMENT_TITLE_ABSENT) -> str:
    parts = [
        COMMENT_MARKER_START,
        title,
        "",
        remediation,
    ]
    if cause_line:
        parts += ["", cause_line]
    parts.append(COMMENT_MARKER_END)
    return "\n".join(parts)


def _retraction_body(verdict: str, why: str) -> str:
    # SANS marqueurs, volontairement : une PR qui redevient `missing` (retarget
    # vers main, sortie du draft) doit obtenir une remediation FRAICHE --
    # `existing_comment` ne doit plus trouver ce commentaire retracte, sinon
    # il resterait muet sur un vrai defaut futur.
    return "\n".join([
        "## Retracte -- cette PR n'est pas un cas « PR gate absent »",
        "",
        f"Classe `{verdict}` : {why}.",
        "Le signalement precedent etait un artefact du defaut de forme #15621",
        "(classification figee sur `missing`). Aucune action requise.",
    ])


def _retract_reclassified(repo: str, number: int, verdict: str, why: str,
                          args: object, labeled: dict, labeled_bot: dict,
                          labeled_conflict: dict,
                          labeled_synthetic: dict | None = None) -> None:
    """Idempotent retraction of a misclassification's artifacts.

    Symetrique au `has_gate` ci-dessus, mais la reecriture du commentaire est
    en plus : pour `has_gate` le commentaire reste en historique (le retrait du
    label EST le signal de resolution), alors qu'ici le commentaire laisse par
    le faux positif affirmait des proprietes non mesurees. Le check des
    commentaires est INCONDITIONNEL (pas seulement si un label est present) :
    pendant l'episode 404 des labels (mesure #15621, defaut 2), les
    commentaires ont ete postes alors qu'aucun label n'a jamais ete cree.
    """
    for present, label in ((number in labeled, args.label),
                           (number in labeled_bot, args.label_bot),
                           (number in labeled_conflict, args.label_conflict),
                           (number in (labeled_synthetic or {}),
                            args.label_synthetic)):
        if present:
            remove_label(repo, number, label, args.dry_run)
            print(f"  #{number:<6} {verdict:<8} {why}  (label {label} retracted)")
    comment_id = existing_comment(repo, number)
    if comment_id is not None:
        retract_comment(repo, comment_id, _retraction_body(verdict, why),
                        args.dry_run)
        print(f"  #{number:<6} {verdict:<8} {why}  (comment retracted)")


if __name__ == "__main__":
    sys.exit(main())
