#!/usr/bin/env python3
"""Les trois axes implicites de l'etape 4 de #17397, mesures cote workflow.

Extrait de `scripts/ci/audit_self_hosted_needs.py` : le cliquet de taille
(`scripts/ci/script_size_ceilings.json`, #26364) tient l'organe sous le plafond
des scripts neufs, et l'axe forme un bloc separable -- constantes, collecteurs,
agregat et les deux rendus. Modele `scripts/ci/nit_markers.py` : une extraction
qui laisse l'organe au-dessus de son plafond ne rembourse rien ; ici l'organe
redescend sous son plafond, donc l'extraction paie.

L'axe ne decide d'aucun routage. Il mesure un FAIT d'ecriture du workflow ; la
decision de routage reste a `scripts/ci/check_self_hosted_runner_policy.py`.

Trois etats, jamais deux
------------------------
Un besoin peut etre mesure PRESENT, mesure ABSENT, ou NON MESURABLE parce qu'il
passe par une variable de depot (`vars.`). Rendre le troisieme etat explicite est
ce qui empeche un zero de mentir : un zero mesure est un resultat, une absence
n'en est pas un.

Les collecteurs recoivent le lecteur de chaines (`as_strings`) de l'appelant
plutot que d'en embarquer un second : deux flatteneurs jumeaux divergeraient au
premier changement de forme YAML.
"""

from __future__ import annotations

import re
from typing import Any, Callable, Iterable

# Plafond d'un job sur runner GitHub-hosted : 6 h = 360 min. Le depot l'ecrit
# (« Le defaut d'Actions est 6 h, et un job fige tient son slot tout ce temps »
# -- machine-dep-timing-inventory.yml). Au-dela de ce plafond, le job ne peut pas
# tourner sur un runner heberge : c'est un besoin local que rien ne mentionne
# dans le workflow.
GITHUB_HOSTED_JOB_CEILING_MINUTES = 360

# Familles STRUCTURELLES : elles ne se lisent pas dans un MOT, elles se lisent
# dans la structure du job. Elles n'ont donc pas de motif -- les produire, c'est
# mesurer un besoin que le grep textuel ne peut pas voir. Elles sont comptees
# comme les autres, et leur zero est un zero MESURE.
STRUCTURAL_FAMILIES = ("duree",)

# Libelles dont le slot conserve un volume de travail CHAUD (`.lake`, toolchain
# cuits). La semantique de ces pools est posee par l'organe de routage
# `scripts/ci/check_self_hosted_runner_policy.py` (`HEAVY_RUNNER_LABELS`,
# `RETIRED_LEAN_RUNNER_LABELS`) ; l'axe mesure le fait COTE WORKFLOW -- le job
# epingle-t-il un de ces libelles -- et ne decide d'aucun routage. Les deux sont
# cites meme a zero : `coursia-lean` est extinct (48 runners mesures, zero
# porteur au 2026-11-04) et `coursia-persistent` est hors service par defaut
# (`CI_HEAVY_PERSISTENT` absent par defaut).
WARM_CACHE_LABELS = ("coursia-persistent", "coursia-lean")

# Champs executables d'un job ou d'une etape : la surface ou un besoin reel peut
# se lire. Partages avec le scan des familles de l'organe, qui les importe d'ici
# pour qu'une seule definition serve les deux lectures.
EXECUTABLE_STEP_KEYS = ("uses", "run", "with", "env", "if")
EXECUTABLE_JOB_KEYS = ("env", "if", "container", "services", "with")

# Repli heberge : l'expression `runs-on` propose-t-elle un runner heberge ?
# C'est un fait de l'ecriture du workflow, pas un verdict de routage.
_HOSTED_RUNNER_PATTERN = re.compile(r"\b(?:ubuntu|windows|macos)-")

# Reference non resolue : un besoin passe par une variable de depot, le grep
# textuel ne peut pas le voir. `vars.` dans une surface executable rend ce
# besoin NON MESURABLE pour ce job -- etat distinct d'un zero mesure.
_VARS_PATTERN = re.compile(r"\$\{\{\s*vars\.([A-Za-z0-9_]+)")

AsStrings = Callable[[Any], Iterable[str]]


def timeout_minutes(job: dict[str, Any]) -> int | None:
    """Lit `timeout-minutes`. Renvoie None quand la valeur n'est pas mesurable.

    La cle peut porter une expression GitHub (`${{ ... }}`) : une valeur non
    numerique n'est pas un timeout, c'est une duree que l'organe ne peut pas
    conclure. Rendre None vaut mieux que rendre 0.
    """
    raw = job.get("timeout-minutes")
    if isinstance(raw, bool):
        return None
    if isinstance(raw, int):
        return raw
    if isinstance(raw, str) and raw.strip().isdigit():
        return int(raw.strip())
    return None


def warm_cache_labels(runs_on: Any, as_strings: AsStrings) -> list[str]:
    """Libelles de pool a volume chaud epingles par le `runs-on`.

    Le `runs-on` dynamique est une seule chaine : le libelle est cherche dans le
    texte, avec une borne de mot -- `coursia-lean` ne doit pas matcher un libelle
    qui le contient sans etre lui.
    """
    text = " ".join(as_strings(runs_on))
    return [
        label
        for label in WARM_CACHE_LABELS
        if re.search(rf"\b{re.escape(label)}\b", text)
    ]


def hosted_fallback(runs_on: Any, as_strings: AsStrings) -> bool:
    """L'expression `runs-on` propose-t-elle un runner GitHub-hosted ?

    Fait d'ecriture du workflow, mesure ici ; la decision de routage reste a
    l'organe de routage (`scripts/ci/check_self_hosted_runner_policy.py`).
    """
    text = " ".join(as_strings(runs_on))
    return bool(_HOSTED_RUNNER_PATTERN.search(text))


def unresolved_vars(job: dict[str, Any], as_strings: AsStrings) -> list[str]:
    """Variables de depot citees dans les surfaces executables du job.

    Un besoin passe par une variable n'est pas visible du grep textuel : l'axe
    concerne est NON MESURABLE pour ce job. C'est un etat distinct du zero
    mesure, et le nommer vaut mieux que de le compter parmi les zeros.
    """
    surfaces: list[Any] = [job[key] for key in EXECUTABLE_JOB_KEYS if key in job]
    steps = job.get("steps")
    if isinstance(steps, list):
        for step in steps:
            if isinstance(step, dict):
                surfaces.extend(
                    step[key] for key in EXECUTABLE_STEP_KEYS if key in step
                )
    names: set[str] = set()
    for surface in surfaces:
        for text in as_strings(surface):
            names.update(_VARS_PATTERN.findall(text))
    return sorted(names)


def build_axes(verdicts: Iterable[Any]) -> tuple[dict[str, Any], dict[str, int]]:
    """Agrege les trois axes et le repli heberge depuis les verdicts de workflow.

    Rend `(implicit_axes, repli_hosted)`. Le premier porte les trois axes avec
    leur troisieme etat (non mesurable) ; le second compte les jobs dont le
    `runs-on` propose un runner heberge.
    """
    jobs = [(verdict.name, job) for verdict in verdicts for job in verdict.self_hosted_jobs]
    timeouts = [job.timeout_minutes for _, job in jobs if job.timeout_minutes is not None]
    implicit_axes = {
        "duree": {
            "plafond_minutes": GITHUB_HOSTED_JOB_CEILING_MINUTES,
            "timeout_max": max(timeouts) if timeouts else None,
            "jobs_au_dessus_du_plafond": [
                f"{name}::{job.job}"
                for name, job in jobs
                if job.timeout_minutes is not None
                and job.timeout_minutes > GITHUB_HOSTED_JOB_CEILING_MINUTES
            ],
            "jobs_sans_timeout_measurable": [
                f"{name}::{job.job}" for name, job in jobs if job.timeout_minutes is None
            ],
        },
        "cache-chaud": {
            "libelles": list(WARM_CACHE_LABELS),
            "jobs": [
                f"{name}::{job.job}" for name, job in jobs if job.warm_cache_labels
            ],
        },
        "reseau-interne": {
            "jobs": [
                f"{name}::{job.job}"
                for name, job in jobs
                if "internal-network" in job.families
            ],
            "non_mesurables": [
                f"{name}::{job.job}" for name, job in jobs if job.unresolved_vars
            ],
        },
    }
    with_fallback = sum(1 for _, job in jobs if job.hosted_fallback)
    repli_hosted = {
        "avec": with_fallback,
        "sans": len(jobs) - with_fallback,
        "jobs_total": len(jobs),
    }
    return implicit_axes, repli_hosted


def render_text(report: dict[str, Any]) -> list[str]:
    """Le bloc « axes implicites » du rapport texte, ligne a ligne."""
    lines: list[str] = []
    lines.append("  axes implicites de l'etape 4 (#17397) :")
    axes = report["implicit_axes"]
    duree = axes["duree"]
    lines.append(
        f"    duree          plafond={duree['plafond_minutes']} min "
        f"max observe={duree['timeout_max']} "
        f"au-dessus={len(duree['jobs_au_dessus_du_plafond'])} "
        f"non mesurable={len(duree['jobs_sans_timeout_measurable'])}"
    )
    for item in duree["jobs_au_dessus_du_plafond"]:
        lines.append(f"      - {item}")
    for item in duree["jobs_sans_timeout_measurable"]:
        lines.append(f"      - {item} (duree non mesurable)")
    cache = axes["cache-chaud"]
    lines.append(
        f"    cache-chaud    libelles={', '.join(cache['libelles'])} "
        f"jobs={len(cache['jobs'])}"
    )
    for item in cache["jobs"]:
        lines.append(f"      - {item}")
    reseau = axes["reseau-interne"]
    lines.append(
        f"    reseau-interne jobs={len(reseau['jobs'])} "
        f"non mesurables={len(reseau['non_mesurables'])}"
    )
    for item in reseau["jobs"]:
        lines.append(f"      - {item}")
    for item in reseau["non_mesurables"]:
        lines.append(f"      - {item} (besoin non mesurable : variable de depot)")
    repli = report["repli_hosted"]
    lines.append(
        f"    repli heberge  avec={repli['avec']} sans={repli['sans']} "
        f"(sur {repli['jobs_total']} jobs self-hosted)"
    )
    lines.append("")
    return lines


def render_markdown(report: dict[str, Any]) -> list[str]:
    """La section « Axes implicites » du rapport markdown, ligne a ligne."""
    lines: list[str] = []
    lines.append("## Axes implicites (etape 4 de #17397)")
    lines.append("")
    axes = report["implicit_axes"]
    duree = axes["duree"]
    cache = axes["cache-chaud"]
    reseau = axes["reseau-interne"]
    repli = report["repli_hosted"]
    lines.append("| axe | mesure | etat |")
    lines.append("|---|---|---|")
    lines.append(
        f"| duree | plafond {duree['plafond_minutes']} min, max observe "
        f"{duree['timeout_max']} | "
        f"{len(duree['jobs_au_dessus_du_plafond'])} au-dessus, "
        f"{len(duree['jobs_sans_timeout_measurable'])} non mesurable |"
    )
    lines.append(
        f"| cache-chaud | libelles "
        f"{', '.join('`' + label + '`' for label in cache['libelles'])} | "
        f"{len(cache['jobs'])} job(s) |"
    )
    lines.append(
        f"| reseau-interne | famille `internal-network` | "
        f"{len(reseau['jobs'])} job(s), "
        f"{len(reseau['non_mesurables'])} non mesurable |"
    )
    lines.append(
        f"| repli heberge | expression `runs-on` proposeant un runner heberge | "
        f"{repli['avec']} avec / {repli['sans']} sans |"
    )
    lines.append("")
    for label, items in (
        ("duree au-dessus du plafond", duree["jobs_au_dessus_du_plafond"]),
        ("duree non mesurable", duree["jobs_sans_timeout_measurable"]),
        ("cache-chaud", cache["jobs"]),
        ("reseau-interne", reseau["jobs"]),
        ("besoin non mesurable (variable de depot)", reseau["non_mesurables"]),
    ):
        if not items:
            continue
        lines.append(f"- **{label}** : " + ", ".join(f"`{item}`" for item in items))
    lines.append("")
    return lines
