#!/usr/bin/env python3
"""Open the PhysiqueML README relink PR under the lane App identity.

Token forged in memory only; passed via GH_TOKEN to the child `gh`.
"""
import json
import os
import subprocess
import sys

sys.path.insert(0, "scripts/ci")
import gh_app_failover  # noqa: E402

fiche = json.loads(open(".secrets/github-apps/coursia-lane-po-2026.json",
                         encoding="utf-8").read())
gh_app_failover._fetch_app_id = lambda slug: int(fiche["id"])
token = gh_app_failover.forge_app_token()
env = dict(os.environ)
env["GH_TOKEN"] = token

body = """Grain: LIGHT/readme — lane myia-po-2026:CoursIA-2 — prev: LIGHT/readme #33858

## Summary

Les sept issues filles F3, F4, F5, F6, F7, F9 et F10 (#33835 à #33841)
étaient ouvertes sous le compte `myia-po-2026` : invisibles à l'application
(404 mesuré avec le jeton App) et citées comme liens morts dans le tableau
du README PhysiqueML. Elles sont réouvertes sous `coursia-lane-po-2026`,
corps verbatim repris de l'original, avec une ligne de provenance :

- F3 — #34427 (remplace #33835)
- F4 — #34428 (remplace #33836)
- F5 — #34429 (remplace #33837)
- F6 — #34430 (remplace #33838)
- F7 — #34431 (remplace #33839)
- F9 — #34432 (remplace #33840)
- F10 — #34433 (remplace #33841)

Cette PR remplace les sept numéros dans le seul tableau du README
(`MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/README.md`, lignes 52-59).
Aucune prose, aucun carnet ni numéro de carnet modifié ; les issues
originales restent ouvertes, non fermées par cette PR.

See #31341

🤖 Generated with [Claude Code](https://claude.com/claude-code)
"""

with open(".tmp-physiceml-pr-body.md", "w", encoding="utf-8") as fh:
    fh.write(body)

r = subprocess.run(
    ["gh", "pr", "create", "--repo", "jsboige/CoursIA",
     "--title", "docs(physiceml,#31341): relier les familles F3, F4, F5, F6, F7, F9 et F10 a leurs issues reouvertes sous l application",
     "--body-file", ".tmp-physiceml-pr-body.md",
     "--head", "docs/31341-physiceml-relia-20261224", "--base", "main"],
    capture_output=True, text=True, env=env)
print(r.stdout, r.stderr)
sys.exit(r.returncode)
