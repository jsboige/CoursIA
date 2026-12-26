#!/usr/bin/env python3
"""Câblage du détecteur de dérive des pages Lean dérivées (#30822).

Ce que ce fichier garde
-----------------------
`lean-derived-pages-gate.yml` est le **détecteur** de la dérive des pages
dérivées de l'arbre Lean (`lean-theorem-duplicates.md`, `lean-material-map.md`
et la table de maturité du README de la série). Il ne régénère rien, et il ne
bloque plus la dérive : les pages appartiennent au bot de régénération
(`derived-pages-cron.yml`), et le détecteur se contente de **nommer** la
situation en disant qui la répare.

Depuis #30869 il porte **deux** jobs : `derived-pages` (advisory, la dérive) et
`generateurs` (bloquant, la **casse** d'un générateur — un `--check` non nul
qui cache un traceback ne doit pas merger vert, alors que la dérive, elle,
reste légale).

Pourquoi la porte a cessé d'être bloquante : elle exigeait de chaque PR
touchant l'arbre Lean qu'elle régénère la page sur sa branche. Deux PR la
régénéraient donc chacune de leur côté, et la seconde à fusionner héritait un
conflit textuel sur un fichier qu'aucune des deux n'avait à écrire (scan
`merge-tree` du coordinateur, 06/12 : six PR ouvertes en conflit avec `main`
sur le seul `lean-material-map.md`).

Le contrat tient en invariants vérifiables structurellement :

- **le marqueur `advisory` dans le nom du job** — vérifié contre le vrai
  `pr_gate.is_advisory`, pas par une sous-chaîne : sans ce mot, une panne de
  runner compterait comme un check bloquant ;
- **l'organe est appelé en mode `--advisory`, avec `--base`** — c'est ce mode
  qui sort toujours 0 et émet les annotations, et c'est la base qui dit quels
  fichiers la PR écrit elle-même ;
- **le drapeau est sondé avant emploi** — une branche qui modifie le garde et
  qui est antérieure au drapeau exécuterait l'ancien script (#30004) ;
- **le workflow n'écrit rien** — un détecteur qui commiterait sur la branche
  réintroduirait le conflit qu'il existe pour retirer ;
- **l'historique reste complet** — l'attribution lit les commits propres de la
  branche ; un clone superficiel rendrait une PR qui écrit une page pour
  innocente.

Le témoin est **falsifiable** : renommer le job sans `advisory` fait échouer
`test_le_nom_du_job_est_classe_advisory_par_le_vrai_pr_gate`.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
WORKFLOW = RACINE / ".github" / "workflows" / "lean-derived-pages-gate.yml"

ORGANE = "scripts/lean/check_lean_derived_pages.py"

# Les chemins que le détecteur doit surveiller : l'arbre Lean (ses entrées),
# ses générateurs et les trois pages elles-mêmes.
CHEMIN_LAKE = "**/*.lean"
CHEMINS_PAGES = (
    "docs/reference/lean-*.md",
    "MyIA.AI.Notebooks/SymbolicAI/Lean/README.md",
    "MyIA.AI.Notebooks/GameTheory/README.md",
)
CHEMINS_GENERATEURS = (
    "scripts/lean/lean_*.py",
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


def _doc(texte: str, yaml: object) -> dict:
    return yaml.safe_load(texte)  # type: ignore[attr-defined]


def _job_par_nom(texte: str, yaml: object, fragment: str) -> dict:
    """Le job dont le `name:` porte `fragment` (insensible a la casse)."""
    jobs = _doc(texte, yaml)["jobs"]
    trouves = [job for job in jobs.values()
               if fragment.lower() in str(job.get("name", "")).lower()]
    assert len(trouves) == 1, (
        "attendu un job nomme %r, trouve %d" % (fragment, len(trouves)))
    return trouves[0]


def _job(texte: str, yaml: object) -> dict:
    """Le job advisory (la derive)."""
    return _job_par_nom(texte, yaml, "advisory")


def _job_bloquant(texte: str, yaml: object) -> dict:
    """Le job bloquant (#30869 : la casse d'un generateur)."""
    return _job_par_nom(texte, yaml, "generateur casse")


def _run(job: dict) -> str:
    return "\n".join(str(step.get("run", "")) for step in job["steps"])


def _commandes(run: str) -> list[str]:
    """Commandes *logiques* du bloc `run:`.

    Les continuations de ligne sont recollées : sans cela, la commande
    d'appel de l'organe est coupée en trois morceaux et le drapeau qu'elle
    porte se lit ailleurs — dans le sondage, ou dans le texte d'une
    annotation. C'est ce qui rendait le témoin aveugle : le drapeau pouvait
    disparaitre de l'appel sans que rien ne rougisse.
    """
    plat = re.sub(r"\\\s*\n\s*", " ", run)
    return [c.strip() for c in re.split(r"[;\n]", plat) if c.strip()]


def test_le_nom_du_job_est_classe_advisory_par_le_vrai_pr_gate(
        texte: str, yaml: object) -> None:
    """Le marqueur dans le NOM du job EST le contrat (règle 6 de `pr_gate.py`).

    Le témoin interroge l'organe lui-même plutôt qu'une sous-chaîne : le
    workflow garde un nom neutre (« Lean derived pages gate »), donc le
    marqueur ne peut vivre que dans la moitié « job » du nom du check-run.
    L'ancien nom, bloquant, doit rester classé bloquant — c'est ce qui prouve
    que le test mesure le nom et non le workflow.
    """
    sys.path.insert(0, str(RACINE / "scripts"))
    import pr_gate  # noqa: PLC0415

    doc = _doc(texte, yaml)
    workflow = str(doc.get("name") or "")
    job = _job(texte, yaml)
    nom = str(job.get("name") or "")
    assert nom, "le job doit porter un `name:` explicite"
    assert pr_gate.is_advisory(nom, workflow) is True, (
        "le nom du job doit être classé advisory par pr_gate : %r" % nom)
    assert "advisory" in nom.lower()
    # Le nom neutre du workflow ne suffit pas : sans `name:` de job, le
    # check s'appellerait `derived-pages` et redeviendrait bloquant.
    assert pr_gate.is_advisory("derived-pages", workflow) is False
    assert pr_gate.is_advisory(
        "Lean derived pages gate (#24183, #23097)", workflow) is False


def test_le_job_bloquant_n_est_pas_classe_advisory_par_le_vrai_pr_gate(
        texte: str, yaml: object) -> None:
    """Le job de la casse est bloquant **par son nom** (#30869).

    Témoin falsifiable dans les deux sens : si son nom gagne `advisory`, une
    casse de générateur mergerait verte ; c'est exactement le défaut que le
    job existe pour retirer.
    """
    sys.path.insert(0, str(RACINE / "scripts"))
    import pr_gate  # noqa: PLC0415

    doc = _doc(texte, yaml)
    workflow = str(doc.get("name") or "")
    nom = str(_job_bloquant(texte, yaml).get("name") or "")
    assert nom, "le job bloquant doit porter un `name:` explicite"
    assert "advisory" not in nom.lower(), (
        "le mot `advisory` dans ce nom rendrait la casse non bloquante : %r"
        % nom)
    assert pr_gate.is_advisory(nom, workflow) is False, (
        "pr_gate doit classer ce job comme bloquant : %r" % nom)


def test_le_job_bloquant_appelle_le_mode_generateur_casse(
        texte: str, yaml: object) -> None:
    """Le job bloquant interroge l'organe en `--generateur-casse`, avec la
    base (même règle de coût : ne mesurer que si un générateur est touché)."""
    commandes = _commandes(_run(_job_bloquant(texte, yaml)))
    invocations = [c for c in commandes if ORGANE in c]
    assert len(invocations) == 2, (
        "le workflow sonde la capacité puis appelle l'organe : %s"
        % invocations)
    sonde = [c for c in invocations if "--help" in c]
    appel = [c for c in invocations if "--help" not in c]
    assert len(sonde) == 1 and len(appel) == 1, invocations
    assert "--generateur-casse" in appel[0], appel[0]
    assert "--base" in appel[0], "la mesure ne se paie que sur un générateur touché"
    assert "--advisory" not in appel[0], (
        "le mode advisory sort toujours 0 : il ne peut pas porter la casse")
    assert "--write" not in appel[0], "ce job ne régénère rien"


def test_le_job_bloquant_ne_exige_pas_une_regeneration(
        texte: str, yaml: object) -> None:
    """La casse est un défaut d'outil, pas une page à régénérer : le job
    bloquant n'écrit rien et ne demande aucun `--write`."""
    run = _run(_job_bloquant(texte, yaml))
    assert "--write" not in run
    assert "git push" not in run and "git commit" not in run


def test_les_deux_jobs_partagent_declencheur_et_marge(
        texte: str, yaml: object) -> None:
    """Les deux jobs lisent le même déclencheur (un seul workflow) et la même
    marge : la casse coûte la même mesure que la dérive."""
    doc = _doc(texte, yaml)
    assert len(doc["jobs"]) == 2, (
        "deux jobs : la dérive (advisory) et la casse (bloquant)")
    for job in doc["jobs"].values():
        assert int(job["timeout-minutes"]) >= 20
        checkout = [step for step in job["steps"]
                    if str(step.get("uses", "")).startswith("actions/checkout")]
        assert len(checkout) == 1, "un checkout par job"
        assert (checkout[0].get("with") or {}).get("fetch-depth") == 0


def test_l_organe_est_appele_en_mode_advisory_avec_la_base(
        texte: str, yaml: object) -> None:
    """C'est le mode `--advisory` qui fait que l'organe sort toujours 0, et
    `--base` qui lui dit quels fichiers la PR écrit elle-même.

    Le témoin porte sur la **commande d'appel** — pas sur la présence du
    drapeau dans le bloc : le sondage de capacité et le texte de l'annotation
    le contiennent aussi.
    """
    commandes = _commandes(_run(_job(texte, yaml)))
    invocations = [c for c in commandes if ORGANE in c]
    assert len(invocations) == 2, (
        "le workflow sonde la capacité puis appelle l'organe : %s"
        % invocations)
    sonde = [c for c in invocations if "--help" in c]
    appel = [c for c in invocations if "--help" not in c]
    assert len(sonde) == 1 and len(appel) == 1, invocations
    assert "--advisory" in appel[0], (
        "l'appel doit porter le mode advisory : %s" % appel[0])
    assert "--base" in appel[0], "l'attribution (#28841) a besoin de la base"
    # `--json` et `--advisory` sont exclusifs : un `--json` oublié ferait
    # sortir argparse en 2 et le détecteur ne mesurerait plus rien.
    assert "--json" not in appel[0]


def test_le_drapeau_advisory_est_sonde_avant_emploi(
        texte: str, yaml: object) -> None:
    """Une branche qui modifie le garde peut être antérieure au drapeau : le
    workflow doit sonder la capacité, pas la supposer (#30004)."""
    run = _run(_job(texte, yaml))
    assert "--help" in run, "le workflow doit sonder la capacité de la tête"
    commandes = _commandes(run)
    sonde = [c for c in commandes if "--help" in c and "grep -q" in c]
    assert sonde, (
        "le sondage doit porter sur le drapeau lui-même : %s" % commandes)
    assert '--advisory' in sonde[0]
    assert "::notice" in run, (
        "une tête antérieure doit rendre une annotation, pas un silence")


def test_le_detecteur_declenche_sur_les_entrees_et_les_pages(
        texte: str, yaml: object) -> None:
    """La dérive est consécutive à ce que la PR a changé : la PR qui l'a
    provoquée doit être prévenue — donc le détecteur doit y tourner.

    Sur les PR, les deux jobs tournent dans la voie rapide depuis la tranche 61
    de #25510 : ce sont les `paths` de leurs deux gardes qui font foi, et les
    noms doivent rester ceux des jobs."""
    doc = _doc(texte, yaml)
    assert "pull_request" not in doc.get("on", doc.get(True)), (
        "un job resté sur `pull_request` publierait deux check-runs du même nom")
    tranche = RACINE / "scripts" / "ci" / "fast_lane_registry.d" / "tranche61.yaml"
    gardes = {
        garde["name"]: garde
        for garde in yaml.safe_load(  # type: ignore[attr-defined]
            tranche.read_text(encoding="utf-8"))["guards"]
        if garde["source"] == WORKFLOW.name
    }
    assert set(gardes) == {job["name"] for job in doc["jobs"].values()}
    for nom, garde in gardes.items():
        assert garde["blocking"] is ("advisory" not in nom)
        assert CHEMIN_LAKE in garde["paths"], "l'arbre Lean est l'entrée des pages"
        for chemin in CHEMINS_PAGES + CHEMINS_GENERATEURS:
            assert chemin in garde["paths"], (
                "le détecteur doit surveiller %s" % chemin)


def test_le_detecteur_ne_peut_plus_exiger_une_regeneration(
        texte: str, yaml: object) -> None:
    """Le geste « régénérer sur la branche » est ce qui mettait les PR en
    conflit : aucune étape du détecteur ne doit plus l'écrire.

    Falsifiable : réintroduire la ligne `geste : python %s --write` de
    l'ancien bloc fait échouer ce test.
    """
    run = _run(_job(texte, yaml))
    assert "--write" not in run, (
        "le détecteur ne doit plus demander de régénérer sur la branche")
    assert "::error" not in run, (
        "un détecteur advisory n'émet pas d'erreur : ce qui bloque est la "
        "post-condition du cron")


def test_le_detecteur_n_ecrit_rien(texte: str) -> None:
    """Un détecteur qui commite ou pousse réintroduirait le conflit qu'il
    existe pour retirer."""
    commandes = re.findall(r"git (?:push|commit|add|checkout -B)[^\n]*", texte)
    assert not commandes, "le détecteur doit rester read-only : %s" % commandes


def test_aucun_declencheur_push(texte: str, yaml: object) -> None:
    """Un `push:` rejouerait le détecteur sur toute fusion sur `main`."""
    triggers = _doc(texte, yaml).get("on", _doc(texte, yaml).get(True))
    assert "push" not in triggers, "le détecteur ne doit pas écouter `push:`"


def test_l_historique_reste_complet(texte: str, yaml: object) -> None:
    """L'attribution lit `git log --no-merges <base>..HEAD` : sur un clone
    superficiel, la liste serait tronquée et une PR qui écrit une page
    dérivée pourrait passer pour innocente."""
    job = _job(texte, yaml)
    checkout = [step for step in job["steps"]
                if str(step.get("uses", "")).startswith("actions/checkout")]
    assert len(checkout) == 1, "un seul checkout, comme avant"
    options = checkout[0].get("with") or {}
    assert options.get("fetch-depth") == 0, (
        "fetch-depth doit rester 0 : l'attribution lit les commits propres")
    assert options.get("ref") in (None, "", "refs/pull/${{ github.event.pull_request.number }}/merge"), (
        "le verdict porte sur la ref de fusion, comme avant")


def test_la_marge_de_temps_couvre_toujours_une_mesure(texte: str, yaml: object) -> None:
    """Une PR qui touche un générateur paie encore la mesure
    (`lean_material_map.py --check` dépasse les 397 s) : la marge du job ne
    doit pas être réduite sur le prétexte que la plupart des PR ne mesurent
    plus rien."""
    job = _job(texte, yaml)
    assert int(job["timeout-minutes"]) >= 20
