#!/usr/bin/env python3
"""Une jambe de heartbeat est-elle GitHub-hosted DE FAIT, ou seulement de nom ?

Issue #23195. Le heartbeat `workflow_run` des advisories de starvation existe
pour survivre aux deux pannes qu'il observe (#15332 -- le scheduler GitHub cesse
de livrer `schedule` ; extinction du parc self-hosted). Sa jambe « parc eteint »
n'existe que si l'un des workflows ancres **termine sans aucun runner du parc**.

Le defaut fondeur est une PHRASE, pas un run rouge : le header des advisories
declarait `Notebook outputs required` comme « jobs ubuntu-latest, donc le
heartbeat survit aussi au parc eteint ». #21112 (carrier routing) a route ses
deux jobs sur `[self-hosted, coursia-ephemeral, coursia-linux]` -- mesure du
2026-10-29 : 20/20 jobs self-hosted -- et la phrase a continue de decrire un
monde disparu. Rien ne mesurait l'ecart.

Ce que fait cet organe, pour chaque advisory passee en argument :

  1. lit les noms de workflows cites par son bloc `workflow_run.workflows` ;
  2. pour chacun, resout l'identifiant du workflow, echantillonne ses `N`
     derniers runs termines et lit les jobs de chaque run ;
  3. classe chaque job par la presence du label `self-hosted`, et lit le bloc
     `on:` DECLARE du fichier du workflow (en plus des evenements observes
     dans la fenetre echantillonnee, qui restent rapportes) ;
  4. declare une JAMBE GitHub-hosted ssi (a) 100 % des jobs echantillonnes sont
     GitHub-hosted et (b) le bloc `on:` declare un evenement que GitHub delivre
     sans le parc (`pull_request` ou `push`). La condition (b) n'est pas
     cosmetique : un `workflow_dispatch` 100 % heberge ne se declenche jamais
     tout seul.

     Le predicat (b) porte sur le bloc DECLARE, pas sur la fenetre observee :
     les evenements d'une fenetre de 3 runs ne sont pas la propriete du
     workflow. Mesure du defaut (review #23280) : sur 300 derniers runs de
     « Secret Scan », 11 fenetres de 3 consecutifs sont 100 % `push` -- une
     fenetre peut donc renverser le verdict d'un fait qui ne depend pas
     d'elle. Si le bloc `on:` est illisible, l'ancre est en erreur (vers
     UNKNOWN), jamais en faux `NO_HOSTED_LEG`.

Verdicts : `ANCHOR_PROVED` (au moins une jambe), `NO_HOSTED_LEG` (aucune --
le heartbeat ne survit pas a un parc eteint), `UNKNOWN` (API illisible : un
instrument aveugle n'est pas un rouge, #14849).

Cout borne : les pages de liste des workflows pour resoudre les ancres par nom
(3 appels au 2026-10-29 : l'ancre la plus tardive vit en page 2, l'API rend
100 workflows par page pour 169), 0 appel en CI pour `vars.CI_OVERFLOW_LOCAL`
(valeur portee par le contexte du workflow depuis #30592 ; 1 appel en repli
local),
puis par ancre `2 + N` appels (`contents` du fichier pour le bloc `on:`,
`runs`, puis `jobs` par run). Mesure du passage reel sur les deux advisories,
`N=3` : **14 appels**. Le cout est imprime a chaque passage pour la porte de
mesure #22937 -- c'est lui qui a fait saturer le jeton de depot le 2026-10-28,
donc il se mesure au lieu de s'estimer.

Le verdict vit dans un monde ou les ancres bougent : depuis la vague #23016,
les workflows a fort volume portent une forme hybride -- `CI_OVERFLOW_LOCAL`
les deborde sur le parc self-hosted pendant la famine de runners (#13363).
Dans ce mode la jambe est suspendue PAR DECISION (variable visible), pas
perdue par routage (#21112) : l'organe lit la variable et la nomme dans le
verdict, sans changer la semantique -- NO_HOSTED_LEG reste un fait.

Cette lecture est a TROIS etats (#30592) : `true`, `false`, ou ILLISIBLE.
L'etat illisible n'est jamais converti en `false`. En CI, la lecture REST de
la variable (jeton du job) echouait pendant les debordements, et l'echec
valait `false` -- indiscernable d'une variable a false, donc l'exemption
#23016 ne se declenchait jamais et le pas sortait en rouge sur toute la duree
d'un debordement. Le mode vient desormais du contexte du workflow
(`vars.CI_OVERFLOW_LOCAL`), la valeur meme que GitHub evalue dans les
`runs-on` des formes hybrides ; l'appel REST n'est plus qu'un repli local.

Usage :
    python scripts/ci/check_heartbeat_anchor_independence.py
    python scripts/ci/check_heartbeat_anchor_independence.py --json
    python scripts/ci/check_heartbeat_anchor_independence.py \
        --advisory .github/workflows/linux-runner-starvation-advisory.yml

Sortie : 0 = au moins une jambe prouvee, 1 = aucune, 2 = instrument aveugle
(ancres illisibles), 3 = aucune jambe ET mode de debordement illisible
(aveugle sur ce point, pas un rouge : #14849, #30592).
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import re
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Mapping

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_runner_starvation import CallStats, _gh_json  # noqa: E402

DEFAULT_REPO = "jsboige/CoursIA"
REPO_ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_ADVISORIES = (
    ".github/workflows/linux-runner-starvation-advisory.yml",
    ".github/workflows/coursia-waiter-starvation-advisory.yml",
    # #25510 (E1, 2026-11-12) : la sonde `coursia-ephemeral` a recu le
    # meme heartbeat `workflow_run` que ses deux freres -- elle etait le
    # seul des trois advisories de starvation sans ancre, donc le seul a
    # dependre entierement du scheduler (#15332 : mesure du 2026-11-12, sa
    # jambe `schedule` n'est livree que toutes les ~8 h). Ses ancres sont
    # LES MEMES que celles de ses freres -> la mesure est dedupliquee par
    # nom d'ancre (0 appel API de plus).
    ".github/workflows/runner-starvation-advisory.yml",
)
# Evenements que GitHub delivre sans le parc : ils declenchent depuis l'API de
# GitHub, pas depuis un runner. `workflow_dispatch` est exclu -- il exige une
# main humaine, donc il ne garantit aucune cadence.
PARK_INDEPENDENT_EVENTS = {"pull_request", "push"}
SELF_HOSTED_LABEL = "self-hosted"
# `/actions/workflows` rend 100 workflows par page ; le depot en compte 169 au
# 2026-10-29. Trois pages couvrent la croissance jusqu'a ~300 workflows.
MAX_WORKFLOW_PAGES = 3


@dataclass
class AnchorMeasure:
    name: str
    workflow_id: int | None = None
    workflow_path: str | None = None
    runs_sampled: int = 0
    jobs_total: int = 0
    jobs_hosted: int = 0
    jobs_self_hosted: int = 0
    # Evenements du bloc `on:` du fichier du workflow -- la propriete DECLAREE,
    # celle qui fonde le predicat (review #23280 : une fenetre de 3 runs peut
    # etre 100 % `push` sur une ancre declaree `pull_request`, et renverser un
    # verdict qui ne depend pas d'elle).
    declared_triggers: list[str] = field(default_factory=list)
    # Evenements observes dans la fenetre echantillonnee -- rapportes pour la
    # lecture, sans valeur decisionnelle.
    triggers: list[str] = field(default_factory=list)
    error: str | None = None

    @property
    def hosted_share(self) -> float | None:
        if not self.jobs_total:
            return None
        return self.jobs_hosted / self.jobs_total

    @property
    def is_leg(self) -> bool:
        """Jambe GitHub-hosted : hebergee de fait ET declenchee sans le parc."""
        if self.jobs_total == 0 or self.jobs_self_hosted != 0:
            return False
        return bool(PARK_INDEPENDENT_EVENTS & set(self.declared_triggers))


@dataclass
class Verdict:
    verdict: str
    anchors: list[AnchorMeasure]
    advisories: list[str]
    calls: int
    # Mode debordement de la vague #23016 : quand `vars.CI_OVERFLOW_LOCAL`
    # vaut true, les ancres a forme hybride basculent sur le parc self-hosted
    # -- la jambe est alors SUSPENDUE par decision de flotte, pas perdue par
    # un routage silencieux (#21112). L'organe lit et nomme le mode ; le
    # verdict reste NO_HOSTED_LEG tant que la jambe n'existe pas.
    #
    # Trois etats (#30592) : True, False, None = illisible. Une lecture en
    # echec n'est JAMAIS convertie en False : avant ce correctif, l'appel REST
    # echouait en CI pendant les debordements et l'echec valait False, donc
    # l'exemption du workflow ne se declenchait jamais.
    ci_overflow_local: bool | None = None
    # D'ou vient l'etat : "env" (contexte du workflow), "api" (repli local),
    # "unreadable".
    ci_overflow_source: str = "unreadable"
    # Appels `gh` en echec du passage (endpoint, rc, message) -- l'echec qui
    # rend le mode illisible doit etre LISIBLE dans la sortie, pas seulement
    # dans un compteur (#30592).
    call_failures: list[tuple[str, int, str]] = field(default_factory=list)


def read_overflow_mode(repo: str, stats: CallStats,
                       env: Mapping[str, str] | None = None
                       ) -> tuple[bool | None, str]:
    """Etat de `CI_OVERFLOW_LOCAL` : `(valeur, source)`, en trois etats.

    Source prioritaire : la variable d'environnement `CI_OVERFLOW_LOCAL`, que
    le workflow alimente depuis le contexte `vars.CI_OVERFLOW_LOCAL`. C'est la
    valeur que GitHub evalue lui-meme dans les `runs-on` des formes hybrides,
    donc la seule qui ne peut pas diverger d'eux (#30592). L'appel REST n'est
    qu'un repli local : en CI il echouait pendant les debordements, et
    l'echec valait False -- indiscernable d'une variable a false.

    Une valeur illisible rend `(None, "unreadable")`, jamais `False`.
    """
    source = (os.environ if env is None else env).get("CI_OVERFLOW_LOCAL")
    if source is not None:
        token = source.strip().lower()
        if token == "true":
            return True, "env"
        if token == "false":
            return False, "env"
        if token:
            # Presente, mais ni true ni false : on ne devine pas.
            return None, "unreadable"
        # Variable absente du contexte (chaine vide) : repli sur l'API.
    raw = _gh_json(
        [f"repos/{repo}/actions/variables/CI_OVERFLOW_LOCAL"], stats=stats)
    value = raw.get("value") if isinstance(raw, dict) else None
    if isinstance(value, str) and value.strip().lower() in ("true", "false"):
        return value.strip().lower() == "true", "api"
    return None, "unreadable"


def _yaml_on_block(text: str) -> str:
    """Extrait le bloc `on:` en texte brut.

    Pas de parseur YAML ici : le depot n'en garantit pas la dependance sur
    toutes les machines, et `on` est un booleen en YAML 1.1 -- deux pieges pour
    une lecture dont on n'a besoin que d'une liste de noms.
    """
    match = re.search(
        r"^on:\n(.*?)(?=^(?:permissions|jobs|concurrency|env):|\Z)",
        text, re.S | re.M)
    return match.group(1) if match else ""


def load_anchor_names(advisory_path: Path) -> list[str]:
    """Noms de workflows cites par `workflow_run.workflows` de l'advisory.

    Les deux formes YAML sont lues : liste inline `workflows: ["A", "B"]` et
    liste bloc `workflows:\\n  - "A"\\n  - "B"` -- la forme bloc est celle
    qu'un `yaml.dump` produit (review #23280, cas C) : ne lire que l'inline
    rend `[]` dessus, et un `[]` fait rendre l'organe UNKNOWN en silence.
    """
    text = advisory_path.read_text(encoding="utf-8")
    block = _yaml_on_block(text)
    match = re.search(r"workflows:\s*\[(.*?)\]", block, re.S)
    if match:
        return [item.strip().strip("'\"") for item in match.group(1).split(",")
                if item.strip()]
    names: list[str] = []
    in_list = False
    for line in block.splitlines():
        if not in_list:
            if re.match(r"^\s*workflows:\s*$", line):
                in_list = True
            continue
        item = re.match(r"^\s*-\s*(.+?)\s*$", line)
        if not item:
            break
        names.append(item.group(1).strip().strip("'\""))
    return names


def _declared_events(workflow_text: str) -> list[str]:
    """Evenements du bloc `on:` d'un fichier de workflow.

    Sans parseur YAML (meme pari que `_yaml_on_block` : pas de dependance
    garantie, et `on` est un booleen en YAML 1.1). Les trois formes lues :
    scalaire (`on: push`), liste inline (`on: [push, pull_request]`) et bloc
    (cles ou items au premier niveau d'indentation -- les sous-cles comme
    `branches:` sont ignorees par le test d'indentation).
    """
    inline = re.search(r"^on:\s*(\[[^\]]*\]|[A-Za-z_][\w.-]*)\s*$",
                       workflow_text, re.M)
    if inline:
        token = inline.group(1)
        if token.startswith("["):
            return [t.strip().strip("'\"") for t in token[1:-1].split(",")
                    if t.strip()]
        return [token]
    block = _yaml_on_block(workflow_text)
    events: list[str] = []
    ref_indent: int | None = None
    for line in block.splitlines():
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        if ref_indent is None:
            ref_indent = indent
        if indent != ref_indent:
            continue
        item = re.match(r"^\s*(?:-\s*)?([A-Za-z_][\w.-]*):?", line.lstrip(" "))
        if item:
            events.append(item.group(1))
    return events


def resolve_workflow_id(repo: str, name: str, stats: CallStats) -> dict | None:
    """Fiche du workflow par son `name:` (id + path).

    `/actions/workflows` pagine a 100 par page et le depot en compte 169 au
    2026-10-29 : une seule page rend « introuvable » pour un workflow qui
    existe, et un organe qui declare absent ce qu'il n'a pas lu fabrique
    exactement le faux negatif qu'il est cense attraper. On pagine donc, borne
    par `MAX_WORKFLOW_PAGES`.
    """
    for page in range(1, MAX_WORKFLOW_PAGES + 1):
        data = _gh_json(
            [f"repos/{repo}/actions/workflows?per_page=100&page={page}"],
            stats=stats,
        )
        if not isinstance(data, dict):
            return None
        workflows = data.get("workflows") or []
        for wf in workflows:
            if wf.get("name") == name:
                return wf if wf.get("id") is not None else None
        if len(workflows) < 100:
            return None
    return None


def sample_run_jobs(repo: str, run_id: int, stats: CallStats) -> list[list[str]]:
    data = _gh_json([f"repos/{repo}/actions/runs/{run_id}/jobs?per_page=100"],
                    stats=stats)
    if not isinstance(data, dict):
        return []
    return [list(job.get("labels") or []) for job in data.get("jobs") or []]


def measure_anchor(repo: str, name: str, runs: int,
                   stats: CallStats) -> AnchorMeasure:
    measure = AnchorMeasure(name=name)
    wf = resolve_workflow_id(repo, name, stats)
    if wf is None:
        measure.error = "workflow introuvable par nom"
        return measure
    measure.workflow_id = int(wf["id"])
    measure.workflow_path = wf.get("path")

    # Bloc `on:` DECLARE : la propriete du workflow, independante de la
    # fenetre echantillonnee (review #23280). Un fichier illisible met
    # l'ancre en erreur (vers UNKNOWN), pas en faux NO_HOSTED_LEG.
    wf_file = _gh_json(
        [f"repos/{repo}/contents/{measure.workflow_path}"],
        stats=stats,
    )
    if isinstance(wf_file, dict) and wf_file.get("encoding") == "base64":
        text = base64.b64decode(wf_file["content"]).decode("utf-8", "replace")
        measure.declared_triggers = _declared_events(text)
        if not measure.declared_triggers:
            measure.error = "bloc on: illisible"
    else:
        measure.error = "fichier du workflow illisible"

    runs_data = _gh_json(
        [f"repos/{repo}/actions/workflows/{measure.workflow_id}/runs"
         f"?per_page={max(1, runs)}&status=completed"],
        stats=stats,
    )
    if not isinstance(runs_data, dict):
        measure.error = measure.error or "runs illisibles"
        return measure

    for run in (runs_data.get("workflow_runs") or [])[:runs]:
        run_id = run.get("id")
        if run_id is None:
            continue
        measure.runs_sampled += 1
        event = run.get("event")
        if event and event not in measure.triggers:
            measure.triggers.append(event)
        for labels in sample_run_jobs(repo, int(run_id), stats):
            measure.jobs_total += 1
            if SELF_HOSTED_LABEL in labels:
                measure.jobs_self_hosted += 1
            else:
                measure.jobs_hosted += 1
    if not measure.triggers and not measure.error:
        measure.error = "aucun run termine echantillonne"
    return measure


def evaluate(repo: str, advisories: list[Path], runs: int,
             stats: CallStats) -> Verdict:
    seen: dict[str, AnchorMeasure] = {}
    for advisory in advisories:
        for name in load_anchor_names(advisory):
            if name in seen:
                continue
            seen[name] = measure_anchor(repo, name, runs, stats)
    anchors = list(seen.values())
    if not anchors or all(a.error for a in anchors):
        verdict = "UNKNOWN"
    elif any(a.is_leg for a in anchors):
        verdict = "ANCHOR_PROVED"
    else:
        verdict = "NO_HOSTED_LEG"
    ci_overflow, overflow_source = read_overflow_mode(repo, stats)
    return Verdict(verdict=verdict, anchors=anchors,
                   advisories=[str(a) for a in advisories],
                   calls=stats.calls, ci_overflow_local=ci_overflow,
                   ci_overflow_source=overflow_source,
                   call_failures=list(stats.failures))


def render_text(v: Verdict) -> str:
    lines = [f"[heartbeat-anchor] verdict={v.verdict} "
             f"ancres={len(v.anchors)} appels_api={v.calls}"]
    for a in v.anchors:
        share = "n/a" if a.hosted_share is None else f"{a.hosted_share:.0%}"
        leg = "JAMBE" if a.is_leg else "-"
        detail = (f"  {leg:5s} {a.name!r}: runs={a.runs_sampled} "
                  f"jobs={a.jobs_total} hosted={share} "
                  f"self_hosted={a.jobs_self_hosted} "
                  f"on_declare={','.join(a.declared_triggers) or 'illisible'} "
                  f"fenetre={','.join(a.triggers) or 'aucun'}")
        if a.error:
            detail += f" erreur={a.error}"
        lines.append(detail)
    if v.ci_overflow_local is True:
        lines.append("  ci_overflow_local=true -- debordement #23016 : jambe "
                     "suspendue par la vague, pas un routage perdu")
    elif v.ci_overflow_local is None:
        lines.append("  ci_overflow_local=illisible -- mode de debordement "
                     "inconnu (source "
                     f"{v.ci_overflow_source}) : instrument aveugle sur ce "
                     "point, pas un rouge (#30592)")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default=DEFAULT_REPO)
    ap.add_argument("--advisory", action="append", default=None,
                    help="chemin de l'advisory (repetable ; defaut : les trois)")
    ap.add_argument("--runs", type=int, default=3,
                    help="runs termines echantillonnes par ancre (defaut 3)")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--cwd", default=None, help="racine du depot")
    args = ap.parse_args(argv)

    root = Path(args.cwd) if args.cwd else REPO_ROOT
    raw = args.advisory or list(DEFAULT_ADVISORIES)
    advisories = [root / p for p in raw]
    missing = [str(p) for p in advisories if not p.exists()]
    if missing:
        print(f"[heartbeat-anchor] advisory introuvable: {', '.join(missing)}",
              file=sys.stderr)
        return 2

    stats = CallStats()
    verdict = evaluate(args.repo, advisories, args.runs, stats)

    if args.json:
        print(json.dumps({
            "verdict": verdict.verdict,
            "calls": verdict.calls,
            "ci_overflow_local": verdict.ci_overflow_local,
            "ci_overflow_source": verdict.ci_overflow_source,
            # L'echec d'appel qui rend le mode illisible doit etre visible
            # dans la sortie, pas seulement dans un compteur (#30592).
            "call_failures": [{"endpoint": ep, "rc": code, "message": msg}
                              for ep, code, msg in verdict.call_failures],
            "advisories": verdict.advisories,
            "anchors": [asdict(a) | {"hosted_share": a.hosted_share,
                                     "is_leg": a.is_leg}
                        for a in verdict.anchors],
        }, ensure_ascii=False, indent=2))
    else:
        print(render_text(verdict))

    if verdict.verdict == "ANCHOR_PROVED":
        return 0
    if verdict.verdict == "UNKNOWN":
        # Un instrument aveugle n'est pas un rouge de forge (#14849).
        return 2
    if verdict.ci_overflow_local is None:
        # Aucune jambe hebergee ET mode de debordement illisible : on ne peut
        # dire ni « suspendue par la vague » ni « routage perdu ». Un
        # instrument aveugle n'est pas un rouge (#14849, #30592).
        return 3
    return 1


if __name__ == "__main__":
    sys.exit(main())
