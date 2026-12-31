#!/usr/bin/env python3
"""Garde ADVISORY de contrat de retour des extractions (#13902, item 4).

Un sous-module dans ce depot est un geste de perennite (Semantic-Fleet,
Argumentum, MetaGeneticSharp, Z3.Linq, Automata). Le mandat du user du
2026-09-01 pose le contrat : toute PR qui **extrait** une primitive de
l'un de ces depots vers CoursIA nomme, dans son body, **ce que cette
extraction rend a l'amont** -- ou declare explicitement qu'elle ne rend
rien, et pourquoi. Une extraction silencieuse est le mecanisme de
l'affaiblissement redoute.

Ce que la garde mesure, et rien d'autre :

  * le body declare-t-il une extraction (mot « extraction » / « extraire ») ?
  * la PR touche-t-elle un sous-module concerne (fichier sous un de ses
    chemins, ou nom du sous-module dans le body) ?
  * si oui, le body porte-t-il une section de retour a l'amont
    (« rend a l'amont », « retour a l'amont », « ce que cette extraction
    rend ») ou une declaration explicite « ne rend rien » ?

Verdicts :

  * ``HORS-PERIMETRE`` -- pas de declaration d'extraction, ou aucun
    sous-module concerne : hors perimetre ;
  * ``CONFORME``     -- extraction declaree, retour a l'amont nomme (ou
                       « ne rend rien » declare) ;
  * ``MANQUANT``     -- extraction declaree, pas de section de retour :
                       **constat**.

Le job est **ADVISORY** : il sort TOUJOURS en 0 et porte son verdict par
des annotations `::warning::`. ``--strict`` (usage local) rend 1 sur un
constat. Un body qui ne declare pas d'extraction n'est jamais flagge :
la garde ne devine pas une extraction, elle lit une declaration.

Les chemins de sous-modules sont figes ici (source : `.gitmodules`) :
le job CI tourne en checkout sparse sur `scripts/` seul, l'organe ne
peut pas relire `.gitmodules`. Une edition de `.gitmodules` doit
accompagner la mise a jour de cette table.

Usage :

    python scripts/ci/check_extraction_return.py --pr 12345
    python scripts/ci/check_extraction_return.py --pr 12345 --strict
    python scripts/ci/check_extraction_return.py --pr 12345 --json
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys

# Chemins des cinq sous-modules (source : `.gitmodules`).
SUBMODULE_PATHS = (
    "MyIA.AI.Notebooks/Search/MetaGeneticSharp",
    "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3.Linq",
    "MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Automata",
    "MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentum",
    "MyIA.AI.Notebooks/GenAI/SemanticKernel/semantic-fleet",
)

SUBMODULE_NAMES = tuple(path.rsplit("/", 1)[-1] for path in SUBMODULE_PATHS)

# Declaration d'extraction dans le body (francais ; l'anglais est accepte
# pour les bodies de PR en anglais).
EXTRACTION_RE = re.compile(
    r"\b(extraction|extraire|extraites?|extract(?:ion|ed|ing)?)\b",
    re.IGNORECASE,
)

# Section de retour a l'amont (positive), ou declaration explicite
# « ne rend rien ». Les deux familles sont gardees separement : une
# negation (« ne rend pas a l'amont », « ne rend rien de plus ») ne doit
# veto que la declaration, jamais une vraie section de retour.
POSITIVE_RETOUR_RE = re.compile(
    r"(rend(?:u|ue|ant)?\s+[aà]\s+l['’ ]amont|retour\s+[aà]\s+l['’ ]amont|"
    r"ce\s+que\s+cette\s+extraction\s+rend)",
    re.IGNORECASE,
)
NE_REND_RIEN_RE = re.compile(r"ne\s+rend\s+rien(?!\s+de\s+plus)", re.IGNORECASE)
NON_RETOUR_RE = re.compile(
    r"(ne\s+rend\s+(?:pas\s+)?[aà]\s+l['’ ]amont|ne\s+rend\s+rien\s+de\s+plus)",
    re.IGNORECASE,
)

def _unnegated_positive(text: str) -> bool:
    """True si une declaration de retour positive n'est pas sous negation.

    « ne rend a l'amont que du bruit » fait matcher POSITIVE_RETOUR_RE sur
    « rend a l'amont », alors que la phrase nie le retour utile : le match
    est veto si la clause (depuis le dernier . ; ! ? ou retour de ligne)
    porte ``ne`` devant le verbe. Une vraie section de retour dans une
    autre phrase n'est pas vetoee par une negation ailleurs dans le body.
    """
    for match in POSITIVE_RETOUR_RE.finditer(text):
        before = text[: match.start()]
        boundary = max(
            before.rfind("."), before.rfind("\n"), before.rfind(";"),
            before.rfind("!"), before.rfind("?"),
        )
        segment = before[boundary + 1:]
        # Le verbe (rend/retour) est le match lui-même : la negation se
        # lit en fin de segment, ou sur un « ne <verbe> » deja complet.
        if not re.search(
            r"\bne\s*$|\bne\s+(?:rend|retour)\b", segment, re.IGNORECASE
        ):
            return True
    return False


FINDING_VERDICTS = {"MANQUANT"}


def touches_submodule(files: list[str] | None, body: str | None) -> bool:
    """True si la PR touche un sous-module concerne (fichier ou nom)."""
    for path in files or []:
        if any(path == sub or path.startswith(sub + "/") for sub in SUBMODULE_PATHS):
            return True
    text = body or ""
    # Frontieres de mot : `ArgumentumX` ne touche pas le sous-module
    # `Argumentum` (sous-chaine nue = faux positif).
    return any(
        re.search(rf"\b{re.escape(name)}\b", text) for name in SUBMODULE_NAMES
    )


def classify(body: str | None, files: list[str] | None) -> tuple[str, list[str]]:
    """Verdict sur la declaration d'extraction et sa section de retour."""
    text = body or ""
    if not EXTRACTION_RE.search(text):
        return "HORS-PERIMETRE", [
            "HORS-PERIMETRE : le body ne declare pas d'extraction -- la "
            "garde ne devine pas une extraction, elle lit une declaration."
        ]
    if not touches_submodule(files, text):
        return "HORS-PERIMETRE", [
            "HORS-PERIMETRE : extraction declaree, mais aucun sous-module "
            f"concerne ({', '.join(SUBMODULE_NAMES)}) dans les fichiers ou "
            "le body -- le contrat de retour vise les sous-modules, pas "
            "les extractions internes."
        ]
    if _unnegated_positive(text) or (
        NE_REND_RIEN_RE.search(text) and not NON_RETOUR_RE.search(text)
    ):
        return "CONFORME", [
            "CONFORME : extraction depuis un sous-module declaree, et le "
            "body porte une section de retour a l'amont (ou une "
            "declaration explicite « ne rend rien »)."
        ]
    return "MANQUANT", [
        "MANQUANT : extraction depuis un sous-module declaree, mais le "
        "body ne porte ni section « ce que cette extraction rend a "
        "l'amont » ni declaration explicite « ne rend rien ».",
        "  Contrat (#13902) : nommer ce que l'extraction rend a l'amont, "
        "ou declarer qu'elle ne rend rien, et pourquoi.",
    ]


def _gh_json(args: list[str]) -> dict:
    proc = subprocess.run(
        args, capture_output=True, text=True, encoding="utf-8", timeout=60,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"{' '.join(args)} : rc={proc.returncode} "
            f"{proc.stderr.strip()[:200]}"
        )
    return json.loads(proc.stdout or "{}")


def fetch_pr(pr_number: int, repo: str) -> dict:
    """{body, files} de la PR (via `gh pr view`, deux appels).

    Le premier appel garde la forme `--json body,author` reconnue par
    l'inventaire `body_consuming_guards.py` (canal `api-gh`) : c'est elle
    qui declare ce script consommateur du body. Les fichiers viennent
    d'un second appel, pour ne pas degrader cette reconnaissance.
    """
    body_data = _gh_json(["gh", "pr", "view", str(pr_number), "--repo", repo,
                          "--json", "body,author"])
    files_data = _gh_json(["gh", "pr", "view", str(pr_number), "--repo", repo,
                           "--json", "files"])
    files = [
        entry.get("path")
        for entry in files_data.get("files") or []
        if isinstance(entry, dict) and entry.get("path")
    ]
    return {"body": body_data.get("body"), "files": files}


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("--pr", required=True, type=int,
                        help="numero de PR a controler")
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY",
                                                         "jsboige/CoursIA"),
                        help="depot 'owner/repo' (defaut : GITHUB_REPOSITORY)")
    parser.add_argument("--strict", action="store_true",
                        help="sort 1 sur un constat (usage local ; en CI la "
                             "garde reste advisory et sort toujours 0)")
    parser.add_argument("--json", action="store_true",
                        help="sortie JSON")
    args = parser.parse_args()

    try:
        pr = fetch_pr(args.pr, args.repo)
    except (RuntimeError, OSError, json.JSONDecodeError,
            subprocess.SubprocessError) as exc:
        if args.json:
            print(json.dumps({"status": "UNKNOWN", "reason": str(exc)},
                             ensure_ascii=False))
        else:
            print(f"UNKNOWN : mesure impossible ({exc}) — aucun constat "
                  f"n'est porte sur la PR.")
        return 2

    verdict, lines = classify(pr.get("body"), pr.get("files"))
    payload = {
        "status": "OK" if verdict not in FINDING_VERDICTS else "FINDING",
        "verdict": verdict,
        "pr": args.pr,
        "lines": lines,
    }
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        for line in lines:
            print(line)
    if args.strict and verdict in FINDING_VERDICTS:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
