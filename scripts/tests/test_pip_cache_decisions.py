"""Garde d'audit du cache pip des jobs heberges (#22469, levier 2).

Le corps de l'issue demandait un cache pip (`actions/setup-python` avec
`cache: pip`) sur les jobs de l'offre hebergee. Deux decisions du depot
refusent cette forme, et la mesure de l'offre hebergee la refute encore :

* `#27727` -- `cache: pip` ecrivait une entree de ~610 Mo par ref de PR
  (5,3 Go de duplication pure du quota de 10 Go) et evictait les caches
  `lake-*` en quelques heures. La forme migree est `actions/cache` avec une
  sauvegarde bornee a `main`.
* `#29389` (03/12) et `#29919` (22/12) -- le cache pip a ete mesure puis
  retire de quatre jobs : restauration de 10,3 a 11,1 min pour une entree de
  1 038 188 870 octets servie a 0,8 Mo/s, 51,7 % d'echecs, aucun paquet
  gagne (le toolcache du runner porte deja les dependances) ; puis
  installation de 93 s avec ou sans cache, pour un gain nul.

Ce que la garde tient :

1. aucune ligne active `cache: pip` dans aucun workflow (invariant #27727,
   etendu a tous les workflows -- la forme demandee par l'issue est
   exactement celle que #27727 a supprimee) ;
2. une etape de sauvegarde du cache pip ne s'execute que sur `main`.

La table de mesures de l'offre hebergee est conservee dans le fil de
l'issue #22469 ; la garde ne revalide pas une mesure perimee a chaque
modification de commande d'installation.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS_DIR = REPO_ROOT / ".github" / "workflows"

# Condition canonique de sauvegarde sur main (#27727).
SAVE_GUARD = "github.ref == 'refs/heads/main' && steps.pip-cache.outputs.cache-hit != 'true'"

def _charge_workflow(path: Path) -> dict[str, Any]:
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _etapes(job: dict[str, Any]) -> list[dict[str, Any]]:
    return [s for s in (job.get("steps") or []) if isinstance(s, dict)]


def test_aucune_etape_de_sauvegarde_cache_pip_hors_main() -> None:
    """Une action de sauvegarde pip doit etre conditionnee a la ref main."""
    fautes: list[str] = []
    for path in sorted(WORKFLOWS_DIR.glob("*.yml")):
        workflow = _charge_workflow(path)
        for nom_job, job in (workflow.get("jobs") or {}).items():
            if not isinstance(job, dict):
                continue
            for step in _etapes(job):
                if step.get("uses") != "actions/cache/save@v4":
                    continue
                if str(step.get("with", {}).get("path", "")).strip() != "~/.cache/pip":
                    continue
                if step.get("if") != SAVE_GUARD:
                    fautes.append(
                        f"{path.name}::{nom_job}: sauvegarde pip non bornee a main "
                        f"({step.get('if')!r})"
                    )
    assert not fautes, "sauvegarde de cache pip hors main :\n" + "\n".join(fautes)


def test_aucun_workflow_ne_porte_de_cache_pip_actif() -> None:
    """#27727 : la forme `cache: pip` a ete supprimee du depot."""
    coupables: list[str] = []
    for path in sorted(WORKFLOWS_DIR.glob("*.yml")):
        for numero, ligne in enumerate(
            path.read_text(encoding="utf-8").splitlines(), start=1
        ):
            effacee = ligne.strip()
            if effacee.startswith("#"):
                continue
            if effacee.replace(" ", "") == "cache:pip":
                coupables.append(f"{path.name}:{numero}: {effacee}")
    assert not coupables, (
        "forme `cache: pip` active (bannie par #27727) :\n" + "\n".join(coupables)
    )
