"""Publier le signal d'une advisory en check-run NEUTRE (#30633).

Une advisory, par definition non bloquante, ne doit pas peindre un commit
de `main` en rouge : un `conclusion: failure` sur un check advisory y
peint le commit ROUGE sans bloquer rien (mesure du 05/12, #30633 : 11 des
12 rouges de la fenetre lue n'en venaient d'aucun defaut de contenu).
Cet organe est le pont : la mesure reste lisible dans le log du step, et
le signal public est un check-run a `conclusion: neutral` -- le commit
reste vert (les lecteurs internes comptent `neutral` comme `success`,
`pr_gate.CONCLUSION_OK` et le rang de la sentinelle `main-red` de
`merge_ready`), et le signal reste lisible sur la page du commit et dans
le resume du step.

Usage (step de workflow) :

    python3 scripts/ci/publish_neutral_advisory.py --name "X (signal)" < rapport.txt

Le step qui appelle DOIT porter le jeton dans son environnement
(`env: GH_TOKEN: ${{ github.token }}`) et le workflow DOIT declarer
`checks: write` : sans l'un des deux, `gh` refuse d'ecrire le check et
le signal n'est pas publie (run 48921599785 du 12/12).

L'organe lit le rapport sur l'entree standard et poste un check-run
(`status: completed`, `conclusion: neutral`) dont `output.text` porte le
rapport integral et `output.summary` ses 2048 premiers caracteres.
Echouer a publier (permission manquante, API en panne) ne doit PAS
rougir le step : le signal degrade vers `GITHUB_STEP_SUMMARY` et le log
du step, et l'organe s'arrete a 0 apres un `::warning::`.
"""
from __future__ import annotations

import argparse
import os
import subprocess
import sys
from typing import Any

# Bornes de l'API Checks (output) : title 300, summary 2048, text 1 Mo.
TITLE_MAX = 300
SUMMARY_MAX = 2048
TEXT_MAX = 1_000_000


def build_payload(name: str, body: str, run_url: str = "") -> dict[str, Any]:
    """Payload du check-run, pure : `conclusion: neutral` par construction.

    Le lecteur de ce payload est l'API Checks de GitHub ; la forme est
    celle de `POST /repos/{owner}/{repo}/check-runs`.
    """
    # Le lien du run est joint AVANT la troncature : le summary ne depasse
    # jamais SUMMARY_MAX, cote API comme cote test.
    corps = body
    if run_url:
        corps = f"{body}\n\nLog du run : {run_url}"
    return {
        "status": "completed",
        "conclusion": "neutral",
        "output": {
            "title": name[:TITLE_MAX],
            "summary": corps[:SUMMARY_MAX],
            "text": body[:TEXT_MAX],
        },
    }


def _step_summary(body: str, note: str) -> None:
    chemin = os.environ.get("GITHUB_STEP_SUMMARY")
    if not chemin:
        return
    try:
        with open(chemin, "a", encoding="utf-8") as f:
            f.write(f"### {note}\n\n```\n{body[:4000]}\n```\n")
    except OSError:
        pass  # le resume est un confort, pas le canal de survie


def _token_env() -> dict[str, str] | None:
    """Environnement du `gh` appelant, avec le jeton mis sous `GH_TOKEN`.

    `gh` lit `GH_TOKEN` puis `GITHUB_TOKEN` -- mais l'erreur qu'il rend
    alors ("To use GitHub CLI in a GitHub Actions workflow, set the
    GH_TOKEN environment variable") ne dit pas QUEL jeton manquait, et il
    ne dit pas si le jeton etait present mais sans la permission
    `checks: write` (run 48921599785 du 12/12 : le check neutre n'a pas
    ete publie, le commit de main est reste rouge). On normalise donc le
    jeton nous-memes, et on le rend EXPLICITE quand il manque : le
    diagnostic du cablement est alors dans le log du step.

    Retourne None quand aucun jeton n'est disponible (aucune publication
    possible -- l'appelant degrade vers le resume du step).
    """
    env = dict(os.environ)
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or ""
    if not token:
        return None
    env["GH_TOKEN"] = token
    return env


def publish(name: str, body: str) -> int:
    """Poster le check-run neutre. Retourne 0, meme en cas d'echec de
    publication (le signal degrade vers le resume du step, jamais un rouge)."""
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    run_url = ""
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    if repo and run_id:
        run_url = f"{server}/{repo}/actions/runs/{run_id}"
    payload = build_payload(name, body, run_url)
    if not repo:
        print(f"::warning::{name} : GITHUB_REPOSITORY absent -- check neutre non publie, signal dans le resume du step")
        _step_summary(body, f"{name} (check neutre non publie)")
        return 0
    env = _token_env()
    if env is None:
        print(f"::warning::{name} : aucun jeton dans l'environnement du step "
              "(GH_TOKEN / GITHUB_TOKEN absent) -- le check neutre ne peut "
              "pas etre publie ; ajouter `env: GH_TOKEN: ${{ github.token }}` "
              "au step qui publie, et la permission `checks: write` au "
              "workflow -- signal dans le resume du step")
        _step_summary(body, f"{name} (check neutre non publie)")
        return 0
    cmd = [
        "gh", "api", f"repos/{repo}/check-runs",
        "-f", f"name={name}",
        "-f", "status=completed",
        "-f", "conclusion=neutral",
        "-f", f"output.title={payload['output']['title']}",
        "-f", f"output.summary={payload['output']['summary']}",
        "-f", f"output.text={payload['output']['text']}",
    ]
    try:
        resultat = subprocess.run(cmd, capture_output=True, text=True, env=env)
    except OSError as exc:
        print(f"::warning::{name} : gh indisponible ({exc}) -- signal dans le resume du step")
        _step_summary(body, f"{name} (check neutre non publie)")
        return 0
    if resultat.returncode != 0:
        print(f"::warning::{name} : check neutre non publie ({resultat.stderr.strip()[:200]}) -- signal dans le resume du step")
        _step_summary(body, f"{name} (check neutre non publie)")
        return 0
    print(f"{name} : check neutre publie -- le commit reste vert, le signal est sur la page du commit")
    return 0


def main() -> int:
    parseur = argparse.ArgumentParser(description=__doc__)
    parseur.add_argument("--name", required=True,
                         help="nom du check-run a publier")
    args = parseur.parse_args()
    corps = sys.stdin.read()
    return publish(args.name, corps)


if __name__ == "__main__":
    sys.exit(main())
