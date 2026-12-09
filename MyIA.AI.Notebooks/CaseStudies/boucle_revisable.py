"""Boucle déterministe : observation, planification et révision de disponibilité.

Exécution : python MyIA.AI.Notebooks/CaseStudies/boucle_revisable.py
Le modèle est volontairement petit ; la mise à jour remplace une croyance factuelle,
ce n'est pas un opérateur de révision AGM. Aucune graine aléatoire n'est utilisée.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

PLANNERS = Path(__file__).resolve().parents[1] / "SymbolicAI" / "Planners"
sys.path.insert(0, str(PLANNERS))
from fast_downward_backend import plan  # noqa: E402

DOMAIN = """(define (domain atelier)
 (:requirements :strips :typing :negative-preconditions)
 (:types machine job)
 (:predicates (available ?m - machine) (capable ?m - machine ?j - job)
              (ready ?j - job) (unlocks ?j - job ?next - job)
              (done ?j - job))
 (:action execute :parameters (?m - machine ?j - job ?next - job)
  :precondition (and (available ?m) (capable ?m ?j) (ready ?j)
                     (unlocks ?j ?next) (not (done ?j)))
  :effect (and (done ?j) (ready ?next))))"""
STEP = re.compile(r"^execute (m[123]) (j[1234]) (j[1234]) \(1\)$", re.MULTILINE)
JOBS = {"j1", "j2", "j3", "j4"}
CAPABILITIES = {"m1": {"j1", "j2", "j3", "j4"},
                "m2": {"j2", "j4"}, "m3": {"j3"}}


def solve(available: set[str], remaining: set[str]) -> list[tuple[str, str]]:
    """Interroger le planificateur réel et refuser un plan incomplet.

    Les tâches restantes doivent former un suffixe de la chaîne j1 → j4.
    """
    if not remaining or not remaining <= JOBS:
        raise ValueError("Les tâches restantes doivent être un suffixe non vide")
    if remaining != {job for job in JOBS if job >= min(remaining)}:
        raise ValueError("Les tâches restantes doivent être un suffixe non vide")
    if not available <= CAPABILITIES.keys():
        raise ValueError("Machine inconnue")
    init = " ".join(f"(available {m})" for m in sorted(available))
    init += " " + " ".join(f"(capable {m} {j})" for m, jobs in CAPABILITIES.items() for j in sorted(jobs))
    init += " (unlocks j1 j2) (unlocks j2 j3) (unlocks j3 j4) (unlocks j4 j4)"
    init += " " + " ".join(f"(done {j})" for j in sorted(JOBS - remaining))
    init += f" (ready {min(remaining)})"
    goals = " ".join(f"(done {j})" for j in sorted(remaining))
    problem = f"""(define (problem essai) (:domain atelier)
     (:objects m1 m2 m3 - machine j1 j2 j3 j4 - job)
     (:init {init}) (:goal (and {goals})))"""
    result = plan(DOMAIN, problem, timeout=60)
    if result["returncode"] != 0:
        raise RuntimeError(f"Échec Fast Downward : {result['stderr']}")
    steps = STEP.findall(result["stdout"])
    if [job for _, job, _ in steps] != sorted(remaining):
        raise RuntimeError("Plan absent, incomplet ou contraire aux précédences")
    if any(next_job != f"j{min(int(job[1]) + 1, 4)}" for _, job, next_job in steps):
        raise RuntimeError("Successeur de tâche invalide")
    if any(machine not in available or job not in CAPABILITIES[machine] for machine, job, _ in steps):
        raise RuntimeError("Plan incompatible avec les croyances")
    return [(machine, job) for machine, job, _ in steps]


def run(revise: bool) -> dict:
    """Jouer un bras indépendant ; le monde change après la première action."""
    belief = {"m1"}
    world = {"m1"}
    remaining = set(JOBS)
    events = [{"observation": sorted(world), "croyance": sorted(belief)}]
    steps = solve(belief, remaining)
    calls = 1
    first = steps.pop(0)
    if first[0] not in world or first[1] not in remaining:
        raise RuntimeError("Première action invalide")
    remaining.remove(first[1])
    events.append({"action": list(first), "succes": True})
    world = {"m2", "m3"}
    events.append({"observation": sorted(world), "croyance_avant": sorted(belief)})
    if revise:
        belief = set(world)
        steps = solve(belief, remaining)
        calls += 1
        events.append({"croyance_apres": sorted(belief), "plan_revise": steps})
    for machine, job in steps:
        success = (machine in world and job in remaining
                   and job == min(remaining) and job in CAPABILITIES[machine])
        if success:
            remaining.remove(job)
        events.append({"action": [machine, job], "succes": success})
    return {"revision": revise, "terminees": len(JOBS) - len(remaining),
            "total": len(JOBS), "appels_planificateur": calls,
            "tentatives": sum("action" in event for event in events),
            "graine": None, "evenements": events}


def main() -> None:
    for revise in (False, True):
        print(json.dumps(run(revise), ensure_ascii=False))


if __name__ == "__main__":
    main()
