#!/usr/bin/env python3
"""Câblage du détecteur de dérive du CSV SymbolicAI/Lean (#30822).

Ce que ce fichier garde
-----------------------
`symbolicai-lean-csv-freshness.yml` est le **détecteur** de la dérive du
CSV de synchro traduction. Il ne régénère rien et il ne bloque rien : il
nomme la dérive sur les PR qui touchent l'artefact dérivé lui-même, en
appelant l'organe existant `scripts/translation/check_translation_sync.py`
en mode `--check` : `--check` sort 0 sur dérive détectée ; une entrée
introuvable sort 2 (job rouge, non bloquant pour le gate).

Le contrat tient en trois invariants, tous vérifiables structurellement :

- **le marqueur `advisory` dans le nom du job** — c'est *lui* qui fait que
  `pr_gate.py` classe ce check hors du lot bloquant (`ADVISORY_MARKER`,
  règle 6) ;
- **l'organe est appelé en mode `--check --no-json`** — c'est `--check` qui
  fait sortir 0 sur drift détecté ;
- **le workflow n'écrit rien** — un détecteur qui commite ou pousse sur la
  branche réintroduirait le treadmill que le modèle du catalogue a supprimé.

Portée volontairement bornée (mesure du 2026-12-21, SHA cité dans le
corps de la PR : `main` porte déjà des anomalies héritées) : les carnets
ne déclenchent pas le job — tranche44 les couvre déjà. La voie 2 complète
(attribution `--base` + régénération sur `main`) est une tranche
suivante, nommée dans l'en-tête du workflow.

Le témoin est **falsifiable** : retirer le marqueur du nom du job fait
échouer `test_le_nom_du_job_porte_le_marqueur_advisory`, et retirer
`--check` fait échouer `test_l_organe_est_appele_en_mode_check`.
"""
from __future__ import annotations

import re
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
WORKFLOW = RACINE / ".github" / "workflows" / "symbolicai-lean-csv-freshness.yml"

ORGANE = "scripts/translation/check_translation_sync.py"
GENERATEUR = "scripts/translation/extract_cells_to_csv.py"


@pytest.fixture(scope="module")
def texte() -> str:
    assert WORKFLOW.is_file(), "workflow absent de ce checkout : %s" % WORKFLOW
    return WORKFLOW.read_text(encoding="utf-8")


@pytest.fixture(scope="module")
def yaml() -> object:
    try:
        import yaml  # noqa: PLC0415
    except ImportError:
        pytest.skip("PyYAML absent : le test de câblage est inexécutable ici")
    return yaml


def _job(texte: str, yaml: object) -> dict:
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    jobs = doc["jobs"]
    assert len(jobs) == 1, "le detecteur est un job unique"
    return jobs[sorted(jobs)[0]]


def _triggers(texte: str, yaml: object) -> dict:
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    return doc.get("on", doc.get(True))


def test_le_nom_du_job_porte_le_marqueur_advisory(texte: str, yaml: object) -> None:
    """Le marqueur dans le NOM du job EST le contrat (regle 6 de pr_gate.py)."""
    job = _job(texte, yaml)
    nom = str(job.get("name") or "")
    assert "advisory" in nom.lower(), "le nom du job doit porter `advisory` : %r" % nom
    assert job.get("name"), "le job doit porter un `name:` explicite"


def test_l_organe_est_appele_en_mode_check(texte: str, yaml: object) -> None:
    """C'est `--check` qui fait sortir 0 sur drift détecté."""
    job = _job(texte, yaml)
    run = ""
    for step in job["steps"]:
        run += str(step.get("run", "")) + "\n"
    assert ORGANE in run, "l'organe doit etre appele"
    assert "--check" in run, "l'organe doit etre appele en mode --check (non-bloquant)"
    assert "--no-json" in run, "le rapport JSON ecraserait le signal stderr"
    assert "translations/symbolicai-lean/" in run, "l'organe doit viser le CSV de la serie"


def test_le_detecteur_declenche_sur_l_artefact_et_son_outillage(
    texte: str, yaml: object,
) -> None:
    paths = _triggers(texte, yaml)["pull_request"]["paths"]
    assert "translations/symbolicai-lean/**" in paths
    assert GENERATEUR in paths
    assert ORGANE in paths


def test_le_detecteur_ne_declenche_pas_sur_les_carnets(
    texte: str, yaml: object,
) -> None:
    """`main` porte des anomalies heritees (SHA cite dans le corps de la
    PR) : declencher sur les carnets ferait porter cette dette a chaque
    PR de la serie sans rien mesurer. tranche44 couvre deja les carnets."""
    paths = _triggers(texte, yaml)["pull_request"]["paths"]
    assert "MyIA.AI.Notebooks/**/*.ipynb" not in paths
    assert not any(p.startswith("MyIA.AI.Notebooks/") for p in paths), paths
    assert not any(".ipynb" in p for p in paths), paths


def test_le_detecteur_n_ecrit_rien(texte: str, yaml: object) -> None:
    """Un detecteur qui commite ou pousse reintroduit le treadmill du catalogue."""
    commandes = re.findall(r"git (?:push|commit|add|checkout -B)[^\n]*", texte)
    assert not commandes, "le detecteur doit rester read-only : %s" % commandes
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    assert doc["permissions"] == {"contents": "read"}
    job = _job(texte, yaml)
    assert "permissions" not in job, "aucune elevation de permissions au niveau du job"


def test_aucun_declencheur_push(texte: str, yaml: object) -> None:
    """Un `push:` rejouerait le detecteur sur toute fusion sur `main`."""
    assert "push" not in _triggers(texte, yaml)
