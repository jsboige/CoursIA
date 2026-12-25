#!/usr/bin/env python3
"""Câblage du cron de regeneration des pages a proprietaire (#28841, voie 2).

Ce que ce fichier garde
-----------------------
`derived-pages-cron.yml` est le seul automate qui régénère les pages à
propriétaire **sur `main`** (le census Pyodide et les pages Lean
dérivées). Les deux gardes `pull_request` (`pyodide-census-freshness.yml`,
`lean-derived-pages-gate.yml`) ne font que **détecter** la dérive : ils lisent
la tête de la PR et ne voient jamais la fusion, donc ils ne peuvent pas
garantir la fraîcheur de `main`.

Un automate de ce genre échoue **silencieusement** quand il est mal câblé :
un `fetch-depth` par défaut donne un verdict « conforme » du Lean (le
`lean_material_map.py` lit `git log`, et un clone tronqué rend la date de la
frontière d'historique à la place de la date de naissance), et un push direct
sur `main` se heurte au `PR gate` requis — le job passe « vert » et `main`
reste périmé. Les tests ci-dessous gardent les **invariants** qui rendent
l'automate vérifiable, pas son implémentation.

Les invariants, un par un :

- **historique complet** — `fetch-depth: 0`, et pas de clone partiel : le
  `--diff-filter=A` de `lean_material_map.py` a besoin des blobs historiques,
  sinon chaque requête de naissance par fichier devient un fetch paresseux
  dans un budget déjà serré (`--check` : 397 s mesuré le 2026-11-16, 621,8 s
  mesuré le 2026-11-30) ;
- **jamais de push sur `main`** — la cible du push est la branche de longue
  durée, et le déclencheur ne comporte aucun `push:` ;
- **post-condition** — après la régénération, les deux organes doivent être
  interrogés : une PR régénérée que les organes refusent ne doit pas
  partir ;
- **tous les artefacts** — les fichiers de ``ARTEFACTS`` sont bien ceux
  qu'engendrent les générateurs de ``GENERATEURS`` ;
- **toutes les pages de l'organe** — chaque paire `(générateur, page)` de
  `PAGES` (`scripts/lean/check_lean_derived_pages.py`) est régénérée et
  engagée par le cron : une page que la post-condition vérifie sans que le
  cron la réécrive ferait échouer le job dès qu'elle dérive sur `main`, et
  avec elle la régénération des autres (#24913, suite 2) ;
- **fermeture propre** — quand `main` est canonique, la PR de livraison est
  refermée : une PR de livraison ouverte sans rien à fusionner est du bruit.
"""
from __future__ import annotations

import importlib.util
import os
import re
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
WORKFLOW = RACINE / ".github" / "workflows" / "derived-pages-cron.yml"
ORGANE = RACINE / "scripts" / "lean" / "check_lean_derived_pages.py"
BRANCHE_LIVRAISON = "chore/derived-pages-refresh-pending"

ARTEFACTS = (
    "docs/reference/pyodide-eligibilite.md",
    "docs/reference/pyodide-refus.tsv",
    "docs/reference/lean-theorem-duplicates.md",
    "docs/reference/lean-material-map.md",
    "docs/reference/lean-notebook-lake-map.md",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md",
    "MyIA.AI.Notebooks/GameTheory/README.md",
)

GENERATEURS = (
    "scripts/notebook_tools/pyodide_eligibility.py",
    "scripts/lean/lean_theorem_duplicates.py",
    "scripts/lean/lean_material_map.py",
    "scripts/lean/lean_series_maturity.py",
    "scripts/lean/notebook_lake_map.py",
    "scripts/lean/lean_gametheory_lakes.py",
)

ORGANES = (
    "scripts/ci/check_pyodide_census_fresh.py",
    "scripts/lean/check_lean_derived_pages.py",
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


def test_le_cron_existe(texte: str) -> None:
    assert WORKFLOW.is_file(), "le cron de régénération doit exister sur main"
    assert "name: Derived Pages Auto-Regen" in texte


def test_declencheurs_planifie_etManuel(texte: str, yaml: object) -> None:
    """Un cron planifié seul est invisible ; un déclencheur manuel permet le rejeu."""
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    # PyYAML 5.1+ parses the bare key `on` as the boolean True.
    triggers = doc.get("on", doc.get(True))
    assert triggers is not None, "le workflow doit declarer ses declencheurs"
    assert "schedule" in triggers, "un cron sans `schedule:` ne tourne jamais"
    assert "workflow_dispatch" in triggers, "le rejeu manuel doit etre possible"
    crons = triggers["schedule"]
    assert isinstance(crons, list) and crons, "`schedule:` doit porter une entrée"
    for entree in crons:
        assert re.match(r"^\d+ \d+ \* \* \*$", entree["cron"]), entree["cron"]
        # Les crons horaires de la flotte occupent :00 et :30 -- un cron sur
        # ces minutes-là se dispute le meme pool de runners.
        minute = entree["cron"].split()[0]
        assert minute not in {"0", "30"}, (
            "le cron doit eviter :00 et :30 (pool des crons horaires) : %s" % entree["cron"]
        )


def _steps(texte: str, yaml: object) -> list:
    """Les etapes du job, dans l'ordre d'execution."""
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    jobs = doc["jobs"]
    job = jobs[sorted(jobs)[0]]
    return job["steps"]


def _step(texte: str, yaml: object, fragment: str) -> dict:
    """L'etape dont le nom contient `fragment`."""
    for step in _steps(texte, yaml):
        if fragment.lower() in str(step.get("name", "")).lower():
            return step
    pytest.fail("aucune etape nommee %r dans le cron" % fragment)


def test_historique_complet_sans_clone_partiel(texte: str, yaml: object) -> None:
    """`fetch-depth: 0` est un prerequis, pas une preference.

    `lean_material_map.py` calcule sa colonne « Naissance » avec
    `git log --diff-filter=A` ; sur un clone tronque, le garde rend
    NON_MESURABLE et le verdict local s'auto-confirme (mesure du 2026-11-30).

    La lecture est **structurelle** (l'etape `checkout`), pas textuelle : le
    fichier porte un commentaire qui cite `filter: blob:none` pour expliquer
    pourquoi il ne l'emploie pas, et un grep de la ligne verrait ce commentaire.
    """
    checkout = _step(texte, yaml, "checkout")
    with_ = checkout.get("with") or {}
    assert str(with_.get("fetch-depth")) == "0", (
        "l'historique doit etre complet (fetch-depth: 0), pas tronque"
    )
    assert "filter" not in with_, (
        "un clone partiel transforme chaque requete de naissance par fichier "
        "en fetch paresseux dans un budget deja serre (lean_material_map --check : 397 s / 621,8 s mesures)"
    )


def test_aucun_declencheur_push_sur_main(texte: str, yaml: object) -> None:
    """Un `push:` rejouerait le cron sur son propre commit et sur toute
    fusion sur `main` -- le job deviendrait un second auteur de `main`."""
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    triggers = doc.get("on", doc.get(True))
    assert "push" not in triggers, (
        "le cron ne doit pas ecouter `push:` : il regenererait sur toute "
        "fusion sur main et se rejouerait lui-meme"
    )


def test_le_push_vise_la_branche_de_longue_duree(texte: str) -> None:
    """Le push ne doit viser que la branche mono-ecrivain de la livraison.

    Le `PR gate` est un status check REQUIS pour tout push sur `main`, et un
    declencheur `schedule:` ne le declenche jamais : le bot serait refuse en
    GH006 (run 31293765051 du catalog-cron, 2026-08-09T04:03Z).
    """
    assert BRANCHE_LIVRAISON in texte
    pushes = re.findall(r"git push[^\n]*", texte)
    assert pushes, "le cron doit pousser la branche de livraison"
    for ligne in pushes:
        assert "main" not in ligne.replace("origin/main", ""), (
            "aucun push direct sur `main` : %s" % ligne
        )
    assert "--force-with-lease" in texte, (
        "la branche est re-enracinee sur origin/main a chaque run : le push "
        "doit etre un force-with-lease"
    )


def test_les_artefacts_sont_regenérés(texte: str) -> None:
    for artefact in ARTEFACTS:
        assert artefact in texte, "l'artefact %s doit etre regenere" % artefact


def test_les_generateurs_sont_invoques(texte: str) -> None:
    for generateur in GENERATEURS:
        assert generateur in texte, "le generateur %s doit etre invoque" % generateur
    # Les generateurs Lean s'ecrivent en mode `--write` ; le mode `--check`
    # sert a la verification d'apres. Le compte se deduit de la liste, il n'est
    # pas ecrit en dur : un generateur ajoute sans son `--write` doit rougir.
    generateurs_lean = sum(1 for g in GENERATEURS if g.startswith("scripts/lean/"))
    assert texte.count("--write") >= generateurs_lean, (
        "les %d generateurs Lean doivent ecrire" % generateurs_lean
    )


def test_toutes_les_pages_de_l_organe_sont_regenerees(texte: str, yaml: object) -> None:
    """Chaque paire `(generateur, page)` que l'organe verifie est regeneree ici.

    La post-condition interrogera l'organe sur l'arbre regenere. Une page
    declaree dans `PAGES` que le cron ne reecrit pas ferait donc echouer le
    job des qu'elle derive sur `main` -- et avec elle la regeneration de
    toutes les autres pages, Pyodide compris. Temoin fondateur : la page
    `lean-notebook-lake-map.md`, declaree dans l'organe (#24913) alors que ce
    workflow enumerait ses generateurs en dur.

    La lecture est **structurelle** pour les etapes (YAML) : un commentaire ou
    l'en-tete cite aussi les generateurs, et une lecture textuelle confondait
    l'annonce avec l'etape reelle.
    """
    if not ORGANE.is_file():
        pytest.skip("organe absent de ce checkout : %s" % ORGANE)
    spec = importlib.util.spec_from_file_location("check_lean_derived_pages", ORGANE)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)  # type: ignore[union-attr]
    regen = str(_step(texte, yaml, "regenerate the owner pages").get("run", ""))
    engagement = str(_step(texte, yaml, "commit").get("run", ""))
    for generateur, page in module.PAGES:
        assert "python %s --write" % generateur in regen, (
            "le cron doit regenerer %s par `python %s --write`" % (page, generateur)
        )
        assert page in engagement, (
            "la page %s doit figurer dans la liste `git add` du cron" % page
        )
    assert set(ARTEFACTS) == {page for _, page in module.PAGES} | {
        "docs/reference/pyodide-eligibilite.md",
        "docs/reference/pyodide-refus.tsv",
    }, "ARTEFACTS doit suivre PAGES de l'organe (plus les deux fichiers du census Pyodide)"


def test_post_condition_par_les_deux_organes(texte: str, yaml: object) -> None:
    """Apres la regeneration, les deux organes doivent etre reinterroges.

    C'est la post-condition qui empeche d'installer une derive de notre propre
    fabrication : le cron regenere, puis demande aux memes organes que les
    gardes de PR de valider l'arbre.

    L'ordre se lit dans la **structure** des etapes : la mesure d'avant, la
    regeneration, la verification d'apres. Une lecture textuelle confondrait
    l'en-tete du fichier (qui cite les generateurs) avec les etapes reelles.
    """
    avant = _step(texte, yaml, "before")
    regen = _step(texte, yaml, "regenerate the owner pages")
    apres = _step(texte, yaml, "verify with the two organs")

    for organe in ORGANES:
        assert organe in str(avant.get("run", "")), (
            "la derive doit etre mesuree avant : c'est la preuve quotee par la PR"
        )
        assert organe in str(apres.get("run", "")), (
            "l'organe %s doit verifier l'arbre regenere" % organe
        )
    for generateur in GENERATEURS:
        assert generateur in str(regen.get("run", "")), (
            "le generateur %s doit etre invoque" % generateur
        )

    etapes = _steps(texte, yaml)
    ordre = [etapes.index(s) for s in (avant, regen, apres)]
    assert ordre == sorted(ordre), (
        "l'ordre mesure -> regeneration -> verification doit etre respecte : %s" % ordre
    )


def test_fermeture_de_la_pr_de_livraison(texte: str) -> None:
    """Pas de derive -> PR de livraison refermee (file propre)."""
    assert "Close the delivery PR" in texte
    assert "drift_detected == 'false'" in texte


def test_permissions_necessaires(texte: str, yaml: object) -> None:
    """Le bot doit pouvoir ecrire, ouvrir la PR, et liberer les runs parkes."""
    doc = yaml.safe_load(texte)  # type: ignore[attr-defined]
    permissions = doc.get("permissions") or {}
    assert permissions.get("contents") == "write"
    assert permissions.get("pull-requests") == "write"
    assert permissions.get("actions") == "write"
