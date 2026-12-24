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
2. chaque job heberge qui installe des paquets est **declare** dans
   `scripts/ci/pip_cache_decisions.json`, avec sa decision et sa preuve ;
3. la declaration porte l'empreinte de l'installation : si la commande
   d'installation change, la garde echoue et la decision doit etre reexaminee
   (une decision prise sur une autre installation ne vaut plus) ;
4. une decision `EXCLU*` interdit tout etape de cache pip sur ce job ; une
   decision `MOTIF_PRESENT` l'exige, avec la sauvegarde bornee a `main`.

La table est donc l'audit : elle dit, pour chaque job heberge qui installe
des paquets, pourquoi le cache pip est pose ou non. Son contenu n'est pas
genere par la garde -- la garde se contente de le confronter a la realite.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS_DIR = REPO_ROOT / ".github" / "workflows"
DECISIONS_PATH = REPO_ROOT / "scripts" / "ci" / "pip_cache_decisions.json"

# Etapes du motif du depot (#27727) : restauration + sauvegarde bornee a main.
PIP_CACHE_RESTORE = "Restore pip cache"
PIP_CACHE_SAVE = "Save pip cache (main only)"
SAVE_GUARD = "github.ref == 'refs/heads/main' && steps.pip-cache.outputs.cache-hit != 'true'"

# Une decision d'exclusion porte ce prefixe ; toute autre decision exige le
# motif du depot.
EXCLU_PREFIX = "EXCLU"
DECISIONS_CONNUES = {
    "MOTIF_PRESENT",
    "EXCLU_GAIN_NUL",
    "EXCLU_MESURE_29389",
    "EXCLU_MESURE_29919",
}

# Labels de l'offre hebergee (GitHub-hosted) -- un job qui les porte peut
# tourner sur l'offre hebergee, quel que soit son premier choix de runner.
HOSTED_LABELS = ("ubuntu-", "windows-", "macos-")

# Une invocation pip, quelle que soit sa position dans la ligne : une
# legende peut la porter (`|| pip install ...`), elle installe quand meme.
_PIP_INSTALL_RE = re.compile(
    r"(?:^|\s)(?:python[\d.]*\s+-m\s+)?pip3?\s+install\b"
)

# Le script d'installation partage des suites scripts installe aussi des
# paquets (#25521) : une jambe qui l'appelle est une jambe qui installe.
_INSTALLER_PARTAGE_RE = re.compile(r"install_scripts_tests_deps\.sh")


def _charge_workflow(path: Path) -> dict[str, Any]:
    data = yaml.safe_load(path.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _est_heberge(runs_on: Any) -> bool:
    """Le job peut-il tourner sur l'offre hebergee ?

    `runs-on` peut etre une liste ou une expression : on lit le texte
    brut et on cherche un label de l'offre hebergee. Une expression qui
    finit par `'ubuntu-latest'` compte (repli heberge), une expression qui
    ne cite que des labels locaux ne compte pas.
    """
    texte = runs_on if isinstance(runs_on, str) else " ".join(map(str, runs_on or []))
    return any(label in texte for label in HOSTED_LABELS)


def _lignes_installation(job: dict[str, Any]) -> list[str]:
    """Les lignes qui installent des paquets, normalisees.

    Les commentaires sont ecartes : une ligne-commentaire qui cite
    `pip install` ne decrit pas l'installation du job. L'ordre des lignes
    est conserve (il decrit l'installation), les blancs sont reduits.
    """
    lignes: list[str] = []
    for step in job.get("steps") or []:
        if not isinstance(step, dict):
            continue
        run = str(step.get("run") or "")
        for ligne in run.splitlines():
            if ligne.lstrip().startswith("#"):
                continue
            if _PIP_INSTALL_RE.search(ligne) or _INSTALLER_PARTAGE_RE.search(ligne):
                lignes.append(" ".join(ligne.split()))
    return lignes


def _decouverte() -> dict[str, list[str]]:
    """Les jobs heberges qui installent des paquets -> empreinte.

    Cle : `<workflow>::<job>`. Valeur : les lignes d'installation
    normalisees, dans l'ordre.
    """
    trouve: dict[str, list[str]] = {}
    for path in sorted(WORKFLOWS_DIR.glob("*.yml")):
        workflow = _charge_workflow(path)
        jobs = workflow.get("jobs") or {}
        if not isinstance(jobs, dict):
            continue
        for nom_job, job in jobs.items():
            if not isinstance(job, dict):
                continue
            if not _est_heberge(job.get("runs-on")):
                continue
            lignes = _lignes_installation(job)
            if not lignes:
                continue
            trouve[f"{path.name}::{nom_job}"] = lignes
    return trouve


def _table() -> dict[str, Any]:
    data = json.loads(DECISIONS_PATH.read_text(encoding="utf-8"))
    assert isinstance(data, dict)
    return data


def _etapes(job: dict[str, Any]) -> list[dict[str, Any]]:
    return [s for s in (job.get("steps") or []) if isinstance(s, dict)]


def _a_un_etape_cache_pip(job: dict[str, Any]) -> bool:
    return any(
        str(step.get("name", "")).startswith(PIP_CACHE_RESTORE)
        or str(step.get("name", "")) == PIP_CACHE_SAVE
        for step in _etapes(job)
    )


def test_aucune_jambe_hebergee_installeur_n_est_declaree() -> None:
    """Chaque job heberge qui installe des paquets a une decision ecrite.

    L'egalite est bilaterale : une jambe declaree qui n'existe plus est
    aussi une faute (ellegonflait l'audit).
    """
    table = _table()
    declares = {ligne["leg"]: ligne for ligne in table.get("legs") or []}
    decouverts = _decouverte()

    manquantes = sorted(set(decouverts) - set(declares))
    assert not manquantes, (
        "job(s) heberge(s) installant des paquets sans decision declaree : "
        + ", ".join( manquantes)
        + " -- ajouter une entree dans scripts/ci/pip_cache_decisions.json "
        "(empreinte d'installation : "
        + "; ".join(
            f"{leg} -> {' | '.join(decouverts[leg])}" for leg in manquantes
        )
        + ")"
    )

    en_trop = sorted(set(declares) - set(decouverts))
    assert not en_trop, (
        "leg(s) declaree(s) qui n'existe(nt) plus ou ne sont plus heberges : "
        + ", ".join(en_trop)
    )


def test_chaque_leg_declaree_porte_une_decision_et_une_preuve() -> None:
    """Une decision sans preuve ni empreinte n'est pas une decision."""
    table = _table()
    fautes: list[str] = []
    for ligne in table.get("legs") or []:
        leg = str(ligne.get("leg", ""))
        decision = str(ligne.get("decision", ""))
        if decision not in DECISIONS_CONNUES:
            fautes.append(f"{leg}: decision inconnue {decision!r}")
        if not str(ligne.get("motif", "")).strip():
            fautes.append(f"{leg}: motif (justification) vide")
        if not str(ligne.get("ref", "")).strip():
            fautes.append(f"{leg}: ref (preuve) vide")
        if not ligne.get("empreinte"):
            fautes.append(f"{leg}: empreinte d'installation vide")
    assert not fautes, "declaration incomplete :\n" + "\n".join(fautes)


def test_l_empreinte_declaree_suit_l_installation_reelle() -> None:
    """Si l'installation change, la decision doit etre reexaminee.

    Une decision mesuree sur une installation qui n'est plus celle du job
    ne vaut plus rien : c'est le mecanisme qui garde l'audit vivant.
    """
    table = _table()
    decouverts = _decouverte()
    fautes: list[str] = []
    for ligne in table.get("legs") or []:
        leg = str(ligne.get("leg", ""))
        if leg not in decouverts:
            continue
        declare = [str(x) for x in (ligne.get("empreinte") or [])]
        reel = decouverts[leg]
        if declare != reel:
            fautes.append(
                f"{leg}: installation modifiee -- empreinte declaree {declare} "
                f"!= installation reelle {reel}"
            )
    assert not fautes, "empreinte d'installation perimee :\n" + "\n".join(fautes)


def test_aucun_workflow_ne_porte_de_cache_pip_actif() -> None:
    """#27727 : la forme `cache: pip` a ete supprimee du depot.

    La forme demandee par #22469 (levier 2) est exactement celle-la : elle
    ecrivait une entree de ~610 Mo par ref de PR. L'invariant est etendu a
    tous les workflows, pas seulement aux cinq epingles par #19658.
    """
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


def test_la_decision_d_exclusion_interdit_le_cache_pip_sur_le_job() -> None:
    """`EXCLU*` : aucune etape de cache pip sur ce job.

    `MOTIF_PRESENT` : le motif du depot est la, avec la sauvegarde bornee
    a `main` (sans quoi l'entree s'ecrit par ref de PR, #27727).
    """
    table = _table()
    fautes: list[str] = []
    for ligne in table.get("legs") or []:
        leg = str(ligne.get("leg", ""))
        workflow_name, _, nom_job = leg.partition("::")
        workflow = _charge_workflow(WORKFLOWS_DIR / workflow_name)
        job = (workflow.get("jobs") or {}).get(nom_job)
        if not isinstance(job, dict):
            continue
        decision = str(ligne.get("decision", ""))
        a_cache = _a_un_etape_cache_pip(job)
        if decision.startswith(EXCLU_PREFIX) and a_cache:
            fautes.append(
                f"{leg}: decision {decision} mais le job porte une etape de cache pip"
            )
        if decision == "MOTIF_PRESENT":
            noms = [str(step.get("name", "")) for step in _etapes(job)]
            if not any(n.startswith(PIP_CACHE_RESTORE) for n in noms):
                fautes.append(f"{leg}: MOTIF_PRESENT sans etape de restauration")
            sauvegardes = [
                s for s in _etapes(job) if str(s.get("name", "")) == PIP_CACHE_SAVE
            ]
            if not sauvegardes:
                fautes.append(f"{leg}: MOTIF_PRESENT sans etape de sauvegarde")
            for step in sauvegardes:
                if step.get("uses") != "actions/cache/save@v4":
                    fautes.append(f"{leg}: sauvegarde sur {step.get('uses')!r}")
                if step.get("if") != SAVE_GUARD:
                    fautes.append(f"{leg}: sauvegarde non bornee a main ({step.get('if')!r})")
    assert not fautes, "decision non respectee :\n" + "\n".join(fautes)
