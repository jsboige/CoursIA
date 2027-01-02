"""Epingles du workflow `scripts-tests.yml` : la concurrence et le shell.

Ce que ce test fixe, et pourquoi chaque epinglage existe.

**1. `cancel-in-progress` (ligne 243).** La valeur doit rester exactement
`${{ github.event_name == 'pull_request' }}`. Un `push` sur `main` **ne doit
jamais** annuler la verification en cours : le jeu reserve
(`self-hosted,coursia-main,coursia-linux`) existe precisement pour que le
verdict de `main` ne depende pas de la file hebergee
(`scripts/ci/self_hosted_runs_on.py:78-88` ; mesure du 2026-11-12 : le job CPU
de `main` attendait plus de 27 min, 31 runners occupes). Une annulation par
`cancel-in-progress` jetterait le travail deja fait sur ce slot, et le
verdict repartirait de zero -- plus lent que la file, contre la raison d'etre
du slot. Un `true` inconditionnel, ou une expression qui vaut `true` pour un
`push`, est donc un **regression** de ce contrat.

**2. Le `group` de concurrence** commence par `scripts-tests-` : le workflow
n'est pas partage avec une autre jambe, donc une collision de groupe ne
peut pas annuler un run qui n'est pas le sien.

**3. Le shell.** Toute etape qui declare un `shell:` declare `bash`. Les
etapes du job `scripts-tests` tournent sur des runners **Linux**
self-hosted ; un shell declare differemment (`pwsh`, `sh`, `cmd`) executerait
les scripts de la jambe d'une autre facon, et l'echec serait attribuable au
diff d'une PR tierce. Le test verifie aussi qu'il existe **au moins une**
etape qui declare un shell : sans cela, l'epinglage serait vide et
passerait sur un workflow qui n'en declare aucun.

Le test est **structurel** : il lit le workflow tel qu'il est, il ne rejoue
pas la concurrence. Un test qui rejoue le comportement de GitHub Actions
serait un test de GitHub, pas un test du depot.
"""
from __future__ import annotations

from pathlib import Path

import pytest
import yaml

REPO_ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = REPO_ROOT / ".github" / "workflows" / "scripts-tests.yml"

#: La forme exacte que doit porter `cancel-in-progress` : une PR peut
#: annuler sa propre verification (un push plus recent la remplace), un
#: `push` sur `main` ne doit jamais annuler la verification de `main`.
CANCEL_IN_PROGRESS_ATTENDU = "${{ github.event_name == 'pull_request' }}"


def _workflow() -> dict:
    return yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))


def _shell_par_defaut(workflow: dict) -> str | None:
    """Le shell impose par defaut a toutes les etapes, ou `None`.

    La cle a regarder est `shell` **dans** `defaults.run` : tester la presence
    de `run` ne dit rien du shell, et laissait passer un
    `defaults: {run: {shell: sh}}`.
    """
    defaut = workflow.get("defaults") or {}
    run_defaut = defaut.get("run") or {}
    return run_defaut.get("shell")


def _refuser_un_shell_par_defaut(workflow: dict) -> None:
    """Leve `AssertionError` si le workflow impose un shell par defaut."""
    shell = _shell_par_defaut(workflow)
    assert shell is None, (
        f"le workflow declare un `defaults.run.shell: {shell}` : le shell par "
        "defaut serait impose a toutes les etapes, y compris celles qui n'en "
        "declaraient pas")


def test_le_workflow_expose_sa_concurrence():
    """Le contrat porte un `concurrency:` lisible par le test.

    Sans ce bloc, le test 1 passerait par absence de cle : c'est le faux
    vert le plus evident, et il doit etre visible.
    """
    concurrence = _workflow().get("concurrency")
    assert isinstance(concurrence, dict), "le workflow ne porte pas de `concurrency:`"
    assert "group" in concurrence, "le groupe de concurrence est absent"
    assert "cancel-in-progress" in concurrence, "`cancel-in-progress` est absent"


def test_un_push_sur_main_n_annule_jamais_la_verification():
    """`cancel-in-progress` reste cantonne aux `pull_request` (ligne 243)."""
    concurrence = _workflow()["concurrency"]
    assert concurrence["cancel-in-progress"] == CANCEL_IN_PROGRESS_ATTENDU, (
        "`cancel-in-progress` a bouge : un push sur `main` pourrait annuler "
        "la verification de `main`, et le slot reserve "
        "(`coursia-main`) perdrait le travail deja fait"
    )


def test_le_groupe_de_concurrence_est_propre_a_la_jambe():
    """Le groupe commence par `scripts-tests-` : aucun autre run ne peut
    partager le groupe et annuler celui-ci."""
    groupe = str(_workflow()["concurrency"]["group"])
    assert groupe.startswith("scripts-tests-"), (
        f"le groupe de concurrence ne commence plus par `scripts-tests-` : {groupe}")


def test_toute_etape_qui_declaire_un_shell_declare_bash():
    """Les etapes des jobs Linux self-hosted s'executent sous `bash`."""
    jobs = _workflow()["jobs"]
    declares: list[str] = []
    for nom, job in jobs.items():
        for etape in job.get("steps", []) or []:
            shell = etape.get("shell")
            if shell is None:
                continue
            declares.append(f"{nom}/{etape.get('name', etape.get('uses', '?'))}")
            assert shell == "bash", (
                f"l'etape `{declares[-1]}` declare `shell: {shell}` : les "
                "scripts de la jambe tourneraient sous un autre shell sur les "
                "runners Linux self-hosted, et l'echec serait attribuable au "
                "diff d'une PR tierce")
    assert declares, (
        "aucune etape ne declare de `shell:` : l'epinglage du shell serait "
        "vide et passerait sur un workflow qui n'en declare aucun")


def test_le_workflow_ne_donne_pas_de_shell_par_defaut():
    """Aucun `defaults.run.shell` : le shell par defaut d'un runner Linux est
    deja `bash -e`, un `defaults` le changerait pour toutes les etapes."""
    _refuser_un_shell_par_defaut(_workflow())


def test_le_controle_negatif_refuse_un_shell_par_defaut():
    """Le controle doit refuser un `defaults: {run: {shell: sh}}`.

    C'est exactement le cas que la forme precedente laissait passer : elle
    testait la presence de `run` dans `defaults`, pas la presence de `shell`
    **dedans**. Un workflow qui impose `sh` a toutes ses etapes passait le
    test, et l'epinglage ne pinait rien.
    """
    faux = {"defaults": {"run": {"shell": "sh"}}}
    with pytest.raises(AssertionError):
        _refuser_un_shell_par_defaut(faux)
