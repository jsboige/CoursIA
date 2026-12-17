"""Une advisory ne peint plus un commit de main en rouge (#30633).

Mesure fondatrice (05/12, #30633) : sur la fenetre lue, 11 des 12 rouges
d'un commit de main venaient d'advisories -- des checks `conclusion:
failure` qui ne bloquent rien mais peignent le commit ROUGE, jusqu'a
masquer les vrais rouges. L'organe `publish_neutral_advisory.py` publie a
la place un check-run `conclusion: neutral` : le signal reste sur la page
du commit, le statut combine ne bouge pas.

Ce qui est sous test :

1. **Le payload** : `conclusion: neutral` par construction, bornes de
   l'API (title 300, summary 2048, text 1 Mo) tenues meme sur un rapport
   long, lien du run present sans depasser la borne du summary.
2. **Le cablage** : les QUATRE advisories qui peuvent rougir portent la
   permission `checks: write`, invoquent l'organe, et le step qui publie
   porte le JETON dans son environnement -- sans lui, `gh` refuse
   d'ecrire et le signal n'est pas publie.
3. **Le step qui publie ne rougit pas** : rejoue sous `bash -e` (le shell
   du runner), il doit rendre 0 ET avoir publie.
4. **La coherence des lecteurs** : `neutral` compte comme vert chez les
   deux lecteurs internes -- `pr_gate.CONCLUSION_OK` et le rang de la
   sentinelle `main-red` de `merge_ready` -- sinon la bascule changerait
   le vert/rouge d'une PR (critere 3 de l'issue).

Ce que la production a montre (12/12, deux runs sur `main`, commit
`bd4b338`), et que la version precedente de ce test ne voyait pas :

- run 48921599785 -- `PR gate sweep health advisory` : le check neutre
  n'a pas ete publie (le step ne portait pas de jeton : "check neutre non
  publie", `gh` refuse) ET le job a conclu `failure` -- le rapport
  partait dans un pipeline `{ ... } | python3 ...` sous `pipefail`, dont
  le groupe s'achevait sur un predicat faux, rendu 1, qui tuait le step
  AVANT son `exit 0`. Deux defauts, un seul commit rouge.
- run 48922012770 -- `Linux runner version pin advisory` : l'advisory
  n'etait pas cablee du tout (probe en `run:` nu, exit 1 sur
  PIN_STALE) -- meme commit rouge.

Les tests 2 et 3 rejouent exactement ces deux defauts.
"""
from __future__ import annotations

import ast
import os
import re
import subprocess
from pathlib import Path

import yaml

import publish_neutral_advisory as organ

REPO_ROOT = Path(__file__).resolve().parents[2]
ADVISORY_WORKFLOWS = (
    REPO_ROOT / ".github" / "workflows" / "linux-runner-starvation-advisory.yml",
    REPO_ROOT / ".github" / "workflows" / "coursia-waiter-starvation-advisory.yml",
    REPO_ROOT / ".github" / "workflows" / "pr-gate-sweep-health-advisory.yml",
    REPO_ROOT / ".github" / "workflows" / "linux-runner-version-pin-advisory.yml",
)
# Les deux advisories Cablees par cette PR (#30633). Leur step de
# publication ne depend que de `python3` : il peut donc etre REJOUE sous
# bash avec un `python3` factice. Les deux starvation называют d'autres
# commandes (gh, curl) : leur forme est verifiee statiquement (test 2),
# pas rejouee.
ADVISORIES_REJOUEES = (
    REPO_ROOT / ".github" / "workflows" / "pr-gate-sweep-health-advisory.yml",
    REPO_ROOT / ".github" / "workflows" / "linux-runner-version-pin-advisory.yml",
)


# --- 1. Le payload ------------------------------------------------------

def test_payload_conclusion_neutre_par_construction() -> None:
    payload = organ.build_payload("X (signal)", "rapport de mesure")
    assert payload["status"] == "completed"
    assert payload["conclusion"] == "neutral"
    assert payload["output"]["title"] == "X (signal)"
    assert payload["output"]["text"] == "rapport de mesure"


def test_payload_tient_les_bornes_de_l_api_sur_rapport_long() -> None:
    long_name = "T" * 1000
    long_body = "L" * 2_000_000
    payload = organ.build_payload(long_name, long_body)
    assert len(payload["output"]["title"]) <= organ.TITLE_MAX
    assert len(payload["output"]["summary"]) <= organ.SUMMARY_MAX
    assert len(payload["output"]["text"]) <= organ.TEXT_MAX


def test_payload_lien_du_run_present_quand_le_rapport_tient() -> None:
    url = "https://github.com/jsboige/CoursIA/actions/runs/12345"
    sans = organ.build_payload("X (signal)", "rapport court")
    avec = organ.build_payload("X (signal)", "rapport court", url)
    assert "Log du run" not in sans["output"]["summary"]
    assert url in avec["output"]["summary"]
    assert len(avec["output"]["summary"]) <= organ.SUMMARY_MAX


def test_payload_rapport_plus_long_que_le_summary_tronque_au_bornage() -> None:
    # Quand le rapport depasse la borne du summary, la troncature vaut
    # plus que le lien : le summary ne la depasse JAMAIS (bornes de l'API).
    url = "https://github.com/jsboige/CoursIA/actions/runs/12345"
    avec = organ.build_payload("X (signal)", "L" * 3000, url)
    assert len(avec["output"]["summary"]) <= organ.SUMMARY_MAX


def test_organ_refuse_de_publier_sans_jeton_et_le_dit(monkeypatch) -> None:
    # Sans jeton, l'organe ne peut rien poster : il doit le DIRE (le
    # diagnostic du cablement est dans le log du step) et degrader vers le
    # resume, jamais rougir (run 48921599785 : le jeton etait absent du
    # step, `gh` a refuse, le signal a disparu).
    monkeypatch.delenv("GH_TOKEN", raising=False)
    monkeypatch.delenv("GITHUB_TOKEN", raising=False)
    assert organ._token_env() is None


def test_organ_normalise_le_jeton_pour_le_gh(monkeypatch) -> None:
    # `gh` lit GH_TOKEN puis GITHUB_TOKEN : l'organe normalise les deux
    # sous GH_TOKEN et le passe explicitement a l'appelant, pour qu'un
    # workflow qui ne declarerait que GITHUB_TOKEN publie quand meme.
    monkeypatch.setenv("GITHUB_TOKEN", "jeton-b")
    monkeypatch.delenv("GH_TOKEN", raising=False)
    env = organ._token_env()
    assert env is not None and env["GH_TOKEN"] == "jeton-b"


# --- 2. Le cablage des quatre advisories --------------------------------

def _steps_publieurs(chemin: Path) -> list[dict]:
    """Les steps dont le script invoque l'organe neutre."""
    doc = yaml.safe_load(chemin.read_text(encoding="utf-8"))
    etapes: list[dict] = []
    for job in (doc.get("jobs") or {}).values():
        for step in job.get("steps") or []:
            if "publish_neutral_advisory.py" in (step.get("run") or ""):
                etapes.append(step)
    return etapes


def test_les_quatre_advisories_declarent_checks_write() -> None:
    pour_workflow = {}
    for chemin in ADVISORY_WORKFLOWS:
        doc = yaml.safe_load(chemin.read_text(encoding="utf-8"))
        permissions = doc.get("permissions") or {}
        pour_workflow[chemin.name] = permissions.get("checks")
    assert pour_workflow == {
        "linux-runner-starvation-advisory.yml": "write",
        "coursia-waiter-starvation-advisory.yml": "write",
        "pr-gate-sweep-health-advisory.yml": "write",
        "linux-runner-version-pin-advisory.yml": "write",
    }, f"permissions incoherentes : {pour_workflow}"


def test_les_quatre_advisories_invoquent_l_organe_neutre() -> None:
    for chemin in ADVISORY_WORKFLOWS:
        texte = chemin.read_text(encoding="utf-8")
        assert "publish_neutral_advisory.py" in texte, (
            f"{chemin.name} ne publie plus son signal en check neutre -- "
            "le commit de main redevient rouge quand l'advisory le est"
        )


def test_le_step_de_publication_a_un_jeton_dans_son_env() -> None:
    # Sans jeton dans l'environnement du step qui publie, `gh` refuse
    # d'ecrire le check-run : le signal est PERDU (le commit reste rouge,
    # le verdict n'est plus lisible) -- c'est exactement le defaut du run
    # 48921599785 du 12/12, invisible pour la version precedente de ce
    # test (elle regardait le fichier entier, pas le step).
    for chemin in ADVISORY_WORKFLOWS:
        etapes = _steps_publieurs(chemin)
        assert etapes, f"{chemin.name} : aucun step ne publie le check neutre"
        for step in etapes:
            env = step.get("env") or {}
            assert ("GH_TOKEN" in env) or ("GITHUB_TOKEN" in env), (
                f"{chemin.name} : le step qui publie le check neutre n'a pas "
                "de jeton dans son env -- `gh` refuse d'ecrire et le signal "
                "disparait (run 48921599785 du 12/12)"
            )


# --- 3. Le step qui publie ne rougit pas le commit ------------------------

def test_le_step_de_publication_ne_peint_pas_le_commit_en_rouge(
    tmp_path: Path, bash: str, stub_as_function
) -> None:
    """Le step qui publie le check NEUTRE doit se terminer en 0.

    Le piege production (run 48921599785, 12/12) : le rapport partait dans
    un pipeline `{ ... } | python3 publish_neutral_advisory.py`, sous
    `set -uo pipefail` et le shell du runner (`bash -e`). Le groupe
    s'achevait sur un `[ ... ] && echo` dont le predicat etait FAUX
    (sonde opposee verte) : le groupe rendait 1, `pipefail` le propageait,
    et le step mourait AVANT son `exit 0` -- le job concluait `failure`,
    le commit de main restait ROUGE.

    Le test rejoue le script du step sous `bash -e` avec un `python3`
    factice : le step doit rendre 0 ET avoir publie.
    """
    commands = tmp_path / "bin"
    commands.mkdir()
    log = tmp_path / "appels.log"
    # newline="\n" : un shebang CRLF casse l'interpreteur sous msys.
    stub = commands / "python3"
    stub.write_text(
        "#!/bin/bash\n"
        'echo "$@" >> "$STUB_LOG"\n'
        'case "$*" in\n'
        "  *check_runner_version_pin.py*) exit 1 ;;\n"
        "  *) exit 0 ;;\n"
        "esac\n",
        newline="\n",
    )
    stub.chmod(0o755)
    env = os.environ.copy()
    env.update(PATH=os.pathsep.join((str(commands), env["PATH"])),
               STUB_LOG=log.as_posix(),
               GITHUB_REPOSITORY="jsboige/CoursIA",
               GITHUB_RUN_ID="1",
               GH_TOKEN="jeton-factice")
    stub_as_function(commands, ("python3",), env)

    for chemin in ADVISORIES_REJOUEES:
        etapes = _steps_publieurs(chemin)
        assert etapes, f"{chemin.name} : aucun step ne publie le check neutre"
        for step in etapes:
            script = step["run"]
            # Les expressions Actions sont remplacees par des valeurs
            # constantes, PAR NOM DE SONDE : la premiere sonde renommee est
            # ROUGE (celle qui declenche la publication), les autres sont
            # VERTES. C'est la forme de production (run 48921599785 : la
            # cadence rouge, l'age verte) -- et c'est elle qui tue le
            # pipeline d'origine : le groupe s'achevait sur un predicat
            # FAUX, rendu 1, que `pipefail` propageait au step.
            vues: dict[str, str] = {}

            def _outcome(match: re.Match) -> str:
                nom = match.group(1)
                if nom not in vues:
                    vues[nom] = "failure" if not vues else "success"
                return vues[nom]

            script = re.sub(r"\$\{\{\s*steps\.([A-Za-z0-9_]+)\.outcome\s*\}\}",
                            _outcome, script)
            script = re.sub(r"\$\{\{\s*github\.token\s*\}\}", "jeton-factice", script)
            script = re.sub(r"\$\{\{[^}]*\}\}", "factice", script)
            resultat = subprocess.run(
                [bash, "-e", "-c", script],
                cwd=tmp_path, env=env, encoding="utf-8", errors="replace",
                capture_output=True, check=False,
            )
            assert resultat.returncode == 0, (
                f"{chemin.name} : le step de publication se termine en "
                f"{resultat.returncode} -- le commit de main redevient "
                f"ROUGE.\nstdout:\n{resultat.stdout}\nstderr:\n{resultat.stderr}"
            )
    publie = log.read_text(encoding="utf-8") if log.exists() else ""
    for chemin in ADVISORIES_REJOUEES:
        assert "publish_neutral_advisory.py" in publie, (
            f"{chemin.name} : le step n'a pas publie le check neutre -- "
            "le signal se perd"
        )


# --- 4. La coherence des lecteurs internes ------------------------------

def test_pr_gate_compte_neutral_comme_vert() -> None:
    import pr_gate

    assert "neutral" in pr_gate.CONCLUSION_OK


def _rang_sentinelle_main_red() -> dict:
    """Le rang est local a la fonction de la sentinelle : on le lit dans
    la source (forme litterale), pas dans un attribut de module."""
    src = (REPO_ROOT / "scripts" / "coordination" / "merge_ready.py").read_text(encoding="utf-8")
    match = re.search(r"_rank\s*=\s*(\{[^}]+\})", src)
    assert match, "le rang de la sentinelle main-red a change de forme -- re-calibrer ce test"
    return ast.literal_eval(match.group(1))


def test_sentinelle_main_red_ne_rang_pas_neutral_comme_rouge() -> None:
    rang = _rang_sentinelle_main_red()
    assert rang["neutral"] <= rang["success"], (
        "neutral range AU-DESSUS de success : la bascule neutral rougirait "
        "des commits que le lecteur comptait verts"
    )
    assert rang["success"] < rang["failure"]
