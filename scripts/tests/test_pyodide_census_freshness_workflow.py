#!/usr/bin/env python3
"""Câblage du détecteur de dérive du census Pyodide (#28841 tranche 2).

Ce que ce fichier garde
-----------------------
`pyodide-census-freshness.yml` est le **détecteur** de la dérive du census
Pyodide. Il ne régénère rien et il ne bloque rien : le census appartient au bot
de régénération (`derived-pages-cron.yml`), et le détecteur se contente de
**nommer** la dérive (annotation `::notice`) en disant qui la répare.

Le contrat tient en trois invariants, tous vérifiables structurellement :

- **le marqueur `advisory` dans le nom du job** — c'est *lui* qui fait que
  `pr_gate.py` classe ce check hors du lot bloquant (`ADVISORY_MARKER`, règle
  6). Sans ce mot, la promesse « non-bloquant » de l'en-tête resterait sans
  effet sur le gate : une panne de runner compterait comme un check requis ;
- **l'organe est appelé en mode `--advisory`** — c'est ce mode qui sort
  toujours 0 et qui émet les annotations ;
- **le workflow n'écrit rien** — un détecteur qui commite ou pousse sur la
  branche réintroduirait le treadmill que le modèle du catalogue a supprimé
  (`catalog-drift.yml`, #2744).

Le témoin est **falsifiable** : retirer le marqueur du nom du job fait
échouer `test_le_nom_du_job_porte_le_marqueur_advisory`, et le remettre au
vert une fois restauré.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
WORKFLOW = RACINE / ".github" / "workflows" / "pyodide-census-freshness.yml"

ORGANE = "scripts/ci/check_pyodide_census_fresh.py"
STDLIB_CIBLE = "scripts/notebook_tools/pyodide_target_stdlib.py"

# Les chemins que le detecteur doit surveiller : les entrees du census (les
# carnets -- ce sont elles qui rendent le census de `main` perime) et les
# artefacts du census lui-meme.
CHEMIN_CARNETS = "MyIA.AI.Notebooks/**/*.ipynb"
CHEMINS_CENSUS = (
    "docs/reference/pyodide-eligibilite.md",
    "docs/reference/pyodide-refus.tsv",
    "docs/reference/pyodide-lock.json",
    "docs/reference/pyodide-wheel-cache.json",
    STDLIB_CIBLE,
)


@pytest.fixture(scope="module")
def texte() -> str:
    if not WORKFLOW.is_file():
        pytest.skip("workflow absent de ce checkout : %s" % WORKFLOW)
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
    assert len(jobs) == 1, "le detecteur est un job unique (comme avant)"
    return jobs[sorted(jobs)[0]]


def _etapes(job: dict) -> list:
    return job["steps"]


def _etape(job: dict, fragment: str) -> dict:
    for step in _etapes(job):
        if fragment.lower() in str(step.get("name", "")).lower():
            return step
    pytest.fail("aucune etape nommee %r dans le detecteur" % fragment)


def test_le_nom_du_job_porte_le_marqueur_advisory(texte: str, yaml: object) -> None:
    """Le marqueur dans le NOM du job EST le contrat (regle 6 de pr_gate.py).

    `pr_gate.py` lit le nom du check-run (le `name:` du job) ; sans le mot
    `advisory`, une panne d'infrastructure de ce job compterait comme un
    check bloquant et rougirait la PR. C'est le modele du catalogue
    (`catalog-drift.yml`, job « Notebook catalog drift (read-only, advisory) »,
    workflow au nom neutre) : le marqueur vit dans le nom du job.
    """
    job = _job(texte, yaml)
    nom = str(job.get("name") or "")
    assert "advisory" in nom.lower(), (
        "le nom du job doit porter `advisory` : %r" % nom
    )
    # Le nom du check-run est le `name:` du job -- pas l'identifiant du job.
    # Sans `name:`, le check s'appelle `freshness` et le marqueur disparait.
    assert job.get("name"), "le job doit porter un `name:` explicite"


def test_l_organe_est_appele_en_mode_advisory(texte: str, yaml: object) -> None:
    """C'est le mode `--advisory` qui fait que l'organe sort toujours 0."""
    job = _job(texte, yaml)
    run = ""
    for step in _etapes(job):
        run += str(step.get("run", "")) + "\n"
    assert ORGANE in run, "l'organe doit etre appele"
    assert "--advisory" in run, "l'organe doit etre appele en mode advisory"
    assert "--base" in run, "l'attribution (#28841) a besoin de la base"


def test_le_drapeau_advisory_est_sonde_avant_emploi(texte: str, yaml: object) -> None:
    """Une tete anterieure a #30004 ne connait pas `--advisory` : le workflow
    doit sonder la capacite, pas la supposer.

    Pour un `pull_request`, la definition du workflow vient de la BASE (`main`)
    alors que l'etape checkout la TETE de la PR : une branche ouverte avant que
    l'organe n'apprenne le drapeau execute l'ANCIEN script, et argparse sortait
    2 sur un argument inconnu -- un rouge qui ne mesurait rien. Le sondage
    `--help` + `grep -q -- "--advisory"` rend une annotation et sort 0 sur ces
    tetes-la, sans jamais retirer `--advisory` du chemin nominal.

    Falsifiable : retirer le sondage ou la branche `else` fait echouer ce test,
    et ne laisser que l'appel direct le fait echouer aussi (l'assertion sur
    `::notice` n'a plus de porteur).
    """
    job = _job(texte, yaml)
    run = ""
    for step in _etapes(job):
        run += str(step.get("run", "")) + "\n"
    assert "--help" in run, "le workflow doit sonder la capacite de la tete"
    assert 'grep -q -- "--advisory"' in run, (
        "le sondage doit porter sur le drapeau lui-meme"
    )
    assert "::notice" in run, (
        "une tete anterieure doit rendre une annotation, pas un silence"
    )
    assert "#30004" in run, "l'annotation doit nommer la PR qui a introduit le drapeau"


def _garde_du_registre(source: str):
    """La garde absorbee du registre dont le workflow d'origine est `source`.

    L'absorption (#22209, tranche 63) a deplace les `paths:` du declencheur
    `pull_request` vers le registre de la voie rapide : le workflow ne les
    porte plus, c'est la garde qui selectionne le garde. La lecture se fait
    par le registre charge (une seule source de verite), pas par une copie.
    """
    if str(RACINE / "scripts" / "ci") not in sys.path:
        sys.path.insert(0, str(RACINE / "scripts" / "ci"))
    import fast_lane_registry as reg  # noqa: PLC0415

    for groupe in reg._REQUIRED_GROUPS:
        for garde in getattr(reg, groupe):
            if garde.source == source:
                return garde
    return None


def test_le_detecteur_ne_declenche_plus_sur_les_carnets(texte: str, yaml: object) -> None:
    """Une PR de carnet n'a aucun geste a faire sur le census : son proprietaire est
    le bot, qui regenere et verifie chaque nuit (#25510, tranche 61). Le detecteur
    reste joue quand les artefacts du census ou son outillage changent.

    Depuis la tranche 63 (#22209), le declencheur `pull_request` de ce workflow
    est retire : la selection est celle du registre de la voie rapide. Ce test
    verifie donc les `paths:` **de la garde**, la ou il verifiait ceux du
    declencheur -- et il verifie aussi que le declencheur a bien ete retire
    (la voie rapide REMPLACE le workflow, elle ne s'y ajoute pas)."""
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    triggers = doc.get("on", doc.get(True))
    assert "pull_request" not in triggers, (
        "le declencheur `pull_request` doit etre retire : la voie rapide "
        "remplace le workflow, elle ne s'y ajoute pas : %r" % (triggers,)
    )
    garde = _garde_du_registre("pyodide-census-freshness.yml")
    assert garde is not None, (
        "la garde absorbee doit etre dans le registre (tranche 63)"
    )
    assert garde.absorbed, "la garde doit etre absorbee, pas en ombre"
    assert garde.blocking is False, "le detecteur ne bloque rien (il nomme)"
    paths = list(garde.paths)
    assert CHEMIN_CARNETS not in paths, (
        "une PR de carnet ne doit plus payer ce detecteur : %r" % (paths,)
    )
    cron = yaml.safe_load(  # type: ignore[attr-defined]
        (RACINE / ".github/workflows/derived-pages-cron.yml").read_text(encoding="utf-8")
    )
    assert cron.get("on", cron.get(True))["schedule"], (
        "sans le balayage nocturne du proprietaire, retirer les carnets d'ici "
        "laisserait la derive sans aucun lecteur"
    )
    for chemin in CHEMINS_CENSUS:
        assert chemin in paths, "le detecteur doit surveiller %s" % chemin


def test_la_stdlib_cible_est_une_entree_du_census() -> None:
    from scripts.ci.check_pyodide_census_fresh import MOTIFS_ENTREE
    from scripts.ci.freshness_attribution import attribuer

    attribution = attribuer(True, [STDLIB_CIBLE], MOTIFS_ENTREE)
    assert attribution["verdict"] == "causee"


def test_le_detecteur_n_ecrit_rien(texte: str) -> None:
    """Un detecteur qui commite ou pousse reintroduit le treadmill du catalogue."""
    commandes = re.findall(r"git (?:push|commit|add|checkout -B)[^\n]*", texte)
    assert not commandes, "le detecteur doit rester read-only : %s" % commandes


def test_aucun_declencheur_push(texte: str, yaml: object) -> None:
    """Un `push:` rejouerait le detecteur sur toute fusion sur `main`."""
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    triggers = doc.get("on", doc.get(True))
    assert "push" not in triggers, "le detecteur ne doit pas ecouter `push:`"
