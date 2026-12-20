"""#15697 -- les organes du corps de PR lisent le corps A L'EXECUTION.

Le defaut mesure : ``always-on-guards.yml`` fixait ``PR_BODY`` depuis
``github.event.pull_request.body`` -- une photographie au moment du
declenchement. Un corps amende SANS commit (typiquement par un organe sous
``github-actions``, dont les evenements sont avales par l'anti-recursion)
laissait le verdict du dernier run affiche sur un corps qui n'existe plus :
72 h sur #15303, 15 h sur #15587.

Le correctif : une etape de bootstrap lit le corps COURANT par l'API et
l'exporte dans ``PR_BODY`` via ``GITHUB_ENV`` ; repli sur le payload si
l'appel echoue. Ce fichier pince la structure ET execute le bloc livree
avec un ``gh`` factice (acceptance 1 + controle negatif de repli).
"""

import os
import re
import stat
import subprocess
import sys
import textwrap

import pytest
import yaml

REPO_ROOT = os.path.abspath(
    os.path.join(os.path.dirname(__file__), os.path.pardir, os.path.pardir)
)
WORKFLOW = os.path.join(
    REPO_ROOT, ".github", "workflows", "always-on-guards.yml"
)
# #22331 -- les cinq organes de BODY ont quitte ce workflow pour le script
# partage `always_on_body_organs.sh`, appele par `always-on-guards-body.yml`.
# L'invariant du corps de #15697 n'est donc plus « neuf sites dans CE
# fichier » mais « neuf sites dans l'ensemble des porteurs » : quatre restent
# dans le workflow de contenu, cinq vivent desormais dans le script. Le pin
# reste EXACT a neuf, et la repartition est pinnee a part pour qu'une
# consolidation ulterieure (ou une duplication revenue) se voie.
BODY_ORGANS_SCRIPT = os.path.join(
    REPO_ROOT, "scripts", "ci", "always_on_body_organs.sh"
)
PR_BODY_WRITE_SITES = 9
# 4 sites dans `always-on-guards.yml`, 5 dans le script partage (mesure #22331).
PR_BODY_WRITE_SITES_WORKFLOW = 4
PR_BODY_WRITE_SITES_SCRIPT = 5


def _doc():
    with open(WORKFLOW, encoding="utf-8") as f:
        return yaml.safe_load(f)


def _steps(doc):
    return doc["jobs"]["always-on-guards"]["steps"]


def _bootstrap(steps):
    return next(
        (s for s in steps if "#15697" in s.get("name", "")), None
    )


def test_job_env_no_longer_pins_payload_body():
    """L'env de job ne fixe PLUS PR_BODY : un env statique primerait sur le
    GITHUB_ENV exporte par le bootstrap (precedence job-env > GITHUB_ENV),
    lui coupant la parole -- le defaut masque en pleine vue."""
    env = _doc()["jobs"]["always-on-guards"]["env"]
    assert "PR_BODY" not in env


def test_bootstrap_step_exists_before_first_consumer():
    """Le bootstrap existe et precede le premier organe qui consomme le corps
    -- un bootstrap place apres un consommateur jugerait la photographie."""
    steps = _steps(_doc())
    boot = _bootstrap(steps)
    assert boot is not None, "etape body-live #15697 absente"
    boot_idx = steps.index(boot)
    consumers = [
        i for i, s in enumerate(steps)
        if "pr_body.txt" in str(s.get("run", ""))
    ]
    assert consumers, "aucun consommateur de /tmp/pr_body.txt ?!"
    assert boot_idx < min(consumers)


def test_bootstrap_null_guard_and_fallback():
    """Le jq porte le null-guard (``// empty`` : un corps null rendrait le
    literal \"null\"), et le repli payload existe -- la lecture fraiche ne
    doit pouvoir bloquer aucune PR sur une panne d'API."""
    boot = _bootstrap(_steps(_doc()))
    run = boot["run"]
    assert "// empty" in run
    assert "PAYLOAD_BODY" in boot["env"]
    assert "PAYLOAD_BODY" in run


def test_consumer_sites_unchanged():
    """Les organes restent inchanges : NEUF sites ecrivent /tmp/pr_body.txt
    depuis ``${PR_BODY:-}`` -- le point unique de changement tient. Le pin
    est EXACT, pas un plancher : c'est l'invariant que le corps revendique,
    et un ``>= N`` laisserait passer la suppression de sites consommateurs.

    #22331 -- le pin porte sur les PORTEURS, plus sur le seul workflow de
    contenu : le split a deplace cinq des neuf sites dans
    ``scripts/ci/always_on_body_organs.sh`` (appele une fois par
    ``always-on-guards-body.yml``). Compter le seul workflow de contenu
    ferait passer une LIVRAISON pour une perte (4 constate contre 9 pinne) ;
    compter l'ensemble garde le sens de l'invariant et voit, lui, une vraie
    suppression. La repartition est pinnee separement : une consolidation
    (5 -> 1 site mutualise) est un changement d'architecture qui doit se
    discuter, pas passer en silence.
    """
    run_all = "\n".join(
        str(s.get("run", "")) for s in _steps(_doc())
    )
    literal = 'printf \'%s\' "${PR_BODY:-}" > /tmp/pr_body.txt'
    with open(BODY_ORGANS_SCRIPT, encoding="utf-8") as f:
        script = f.read()
    assert run_all.count(literal) == PR_BODY_WRITE_SITES_WORKFLOW
    assert script.count(literal) == PR_BODY_WRITE_SITES_SCRIPT
    assert run_all.count(literal) + script.count(literal) == PR_BODY_WRITE_SITES


FAKE_GH = textwrap.dedent(
    """
    #!/usr/bin/env bash
    # gh factice : la sous-commande api rend le corps fixe par GH_FAKE_BODY,
    # ou echoue si GH_FAKE_FAIL=1. Le jq est en $3, l'expression en $4 :
    # gh api <url> --jq <expr>.
    #
    # FIDELITE AU VRAI `gh` (mesuree 2026-09-21, `gh api` sur HTTP 404) :
    #   rc=1 ET le DOCUMENT D'ERREUR est ecrit sur STDOUT, `--jq` n'y est
    #   PAS applique :
    #     {"message":"Not Found","documentation_url":"...","status":"404"}
    # La version precedente de ce faux sortait en rc=1 SANS RIEN ecrire --
    # elle modelisait « echoue => sortie vide », qui n'est pas ce que fait
    # l'outil. Le repli du workflow etait donc valide par un faux qui ne
    # reproduisait pas le mode d'echec reel, et le defaut restait vivant
    # (PR_BODY recevait le document d'erreur, les organes bloquants en
    # tiraient « Grain tag absent » sur une simple panne de quota).
    if [ "${GH_FAKE_FAIL:-}" = "1" ]; then
      printf '%s' "${GH_FAKE_ERRDOC:-{\\"message\\":\\"API rate limit exceeded for installation.\\",\\"status\\":\\"403\\"}}"
      exit 1
    fi
    if [ "$1" = "api" ] && [ "$3" = "--jq" ]; then
      printf '%s' "${GH_FAKE_BODY:-}"
      exit 0
    fi
    exit 64
    """
)


def _bash_exe():
    """Sur Linux/CI : ``bash``. Sur Windows : le bash de Git for Windows --
    le ``bash.exe`` de System32 est le lanceur WSL, qui ne lit PAS les
    chemins Windows (``C:/...`` -> ``No such file or directory``)."""
    if os.name != "nt":
        return "bash"
    pf = os.environ.get("ProgramFiles", r"C:\Program Files")
    for cand in (
        os.path.join(pf, "Git", "bin", "bash.exe"),
        os.path.join(pf, "Git", "usr", "bin", "bash.exe"),
    ):
        if os.path.exists(cand):
            return cand
    pytest.skip("Git Bash introuvable -- le bash System32 (WSL) ne lit pas les chemins Windows")


def _posix_path(*leading):
    """PATH en entrees POSIX ':'-separees, pour un enfant bash.

    bash (Git Bash / runner Linux) n'accepte ni les separateurs Windows ni
    un PATH mixte : un PATH ':'-separe d'entrees ';'-separees est re-parse
    par MSYS et le repertoire du gh factice se perd -- le gh REEL repond
    alors (mesure : le test a lu le vrai corps de #15587 au lieu du
    fixture). On convertit donc TOUT le PATH en entrees POSIX
    ':'-separees, les repertoires du fake gh en tete.
    """
    entries = [
        p.replace("\\", "/")
        for p in os.environ.get("PATH", "").split(os.pathsep)
        if p
    ]
    return ":".join([str(p).replace("\\", "/") for p in leading] + entries)


def _run_bootstrap(tmp_path, fake_body, fail=False):
    """Extrait le bloc `run:` du bootstrap et l'execute avec le gh factice."""
    boot = _bootstrap(_steps(_doc()))
    bindir = tmp_path / "bin"
    bindir.mkdir()
    gh = bindir / "gh"
    gh.write_text(FAKE_GH, encoding="utf-8")
    gh.chmod(gh.stat().st_mode | stat.S_IEXEC)
    envfile = tmp_path / "github_env"
    script = tmp_path / "boot.sh"
    script.write_text(boot["run"], encoding="utf-8")
    env = dict(
        os.environ,
        GITHUB_ENV=str(envfile),
        GH_REPO="jsboige/CoursIA",
        PR_NUMBER="15587",
        PAYLOAD_BODY="Grain: PAYLOAD/photographie",
        GH_FAKE_BODY=fake_body,
    )
    if fail:
        env["GH_FAKE_FAIL"] = "1"
    env["PATH"] = _posix_path(bindir)
    out = subprocess.run(
        [_bash_exe(), str(script).replace("\\", "/")],
        capture_output=True, text=True, encoding="utf-8", env=env,
    )
    assert out.returncode == 0, out.stderr
    return out.stdout, envfile.read_text(encoding="utf-8")


def test_bootstrap_decides_on_exit_code_not_output_emptiness():
    """#17197 -- le repli se declenche sur le CODE DE SORTIE.

    ``gh api`` sort en rc=1 EN ECRIVANT le document d'erreur sur stdout
    (mesure 2026-09-21). Un ``|| true`` avale ce rc et laisse le document
    dans ``$LIVE`` : le test ``-n "$LIVE"`` le prend pour un corps de PR et
    le repli -- ecrit precisement pour la panne d'API -- ne se declenche
    jamais. Ce test epingle la FORME ; le controle d'execution vit dans
    ``test_bootstrap_falls_back_to_payload_on_api_failure``, qui rougit
    sous l'ancienne forme.
    """
    run = _bootstrap(_steps(_doc()))["run"]
    assert "|| true)" not in run, (
        "le rc de `gh api` est avale : le document d'erreur restera dans $LIVE"
    )
    assert '&& LIVE=$(gh api' in run, "le repli doit suivre le code de sortie"


def test_bootstrap_writes_live_body(tmp_path):
    """Acceptance 1, execution reelle du bloc livre : l'API rend le corps
    courant -> PR_BODY vaut le corps LIVE, pas le payload."""
    live = "Grain: LIVE/lu-a-l-execution -- corrige sans commit"
    stdout, genv = _run_bootstrap(tmp_path, live)
    assert "photographie" not in genv
    m = re.search(r"PR_BODY<<(\S+)\n(.*?)\n\1\n", genv, re.S)
    assert m, f"export GITHUB_ENV mal forme :\n{genv}"
    assert m.group(2) == live


def test_bootstrap_falls_back_to_payload_on_api_failure(tmp_path):
    """Controle negatif : API injoignable -> repli sur le payload, jamais de
    verdict vert par absence de corps (la lecture fraiche n'est pas une
    dispense)."""
    stdout, genv = _run_bootstrap(tmp_path, "", fail=True)
    m = re.search(r"PR_BODY<<(\S+)\n(.*?)\n\1\n", genv, re.S)
    assert m, f"export GITHUB_ENV mal forme :\n{genv}"
    assert m.group(2) == "Grain: PAYLOAD/photographie"
    assert "::warning::" in stdout


def test_bootstrap_multiline_body_survives_heredoc(tmp_path):
    """Un corps multiline (le cas reel : sections, tableaux) traverse
    l'export GITHUB_ENV sans troncature ni pollution du delimiteur."""
    live = "Grain: MED/tooling\n\n## Summary\n\n| a | b |\n|---|---|\n| 1 | 2 |"
    _, genv = _run_bootstrap(tmp_path, live)
    m = re.search(r"PR_BODY<<(\S+)\n(.*?)\n\1\n", genv, re.S)
    assert m and m.group(2) == live


@pytest.mark.parametrize("workflow,output_key,output_file", [
    ("always-on-guards.yml", "PR_BODY", "GITHUB_ENV"),
    # #28534 : le bloc de lecture live du body vit dans le workflow
    # fusionne (les workflow de body et de metadonnees en un seul).
    ("always-on-guards-edited.yml", "PR_BODY", "GITHUB_ENV"),
    ("always-on-commenters.yml", "pr_body", "GITHUB_OUTPUT"),
])
@pytest.mark.parametrize("live,fail,expected", [
    ("", False, ""),
    ("Grain: LIVE/courant", False, "Grain: LIVE/courant"),
    ("", True, "Grain: PAYLOAD/photographie"),
])
def test_bootstraps_use_successful_empty_body(
    tmp_path, workflow, output_key, output_file, live, fail, expected
):
    """Les trois blocs traitent une réponse vide comme un succès API."""
    path = os.path.join(REPO_ROOT, ".github", "workflows", workflow)
    with open(path, encoding="utf-8") as f:
        doc = yaml.safe_load(f)
    boot = next(
        step for job in doc["jobs"].values() for step in job["steps"]
        if "#15697" in step.get("name", "")
    )
    gh = tmp_path / "gh"
    gh.write_text(FAKE_GH, encoding="utf-8")
    gh.chmod(gh.stat().st_mode | stat.S_IEXEC)
    output = tmp_path / "output"
    env = dict(os.environ, PATH=_posix_path(tmp_path),
               GH_REPO="jsboige/CoursIA", PR_NUMBER="1",
               PAYLOAD_BODY="Grain: PAYLOAD/photographie", GH_FAKE_BODY=live,
               GH_FAKE_FAIL="1" if fail else "0")
    env[output_file] = str(output)
    result = subprocess.run([_bash_exe(), "-c", boot["run"]], env=env,
                            capture_output=True, text=True, encoding="utf-8")
    assert result.returncode == 0, result.stderr
    contents = output.read_text(encoding="utf-8")
    match = re.fullmatch(rf"{output_key}<<(\S+)\n(.*?)\n\1\n", contents, re.S)
    assert match, contents
    assert match.group(2) == expected
    assert ("::warning::" in result.stdout) == fail


@pytest.mark.parametrize("head,body,exempt", [
    ("claude/session", "Hors flotte", True),
    ("feature/relay", "TP relayée", True),
    ("feature/fleet", "Hors flotte", False),
    ("claude/session", "Travail ordinaire", False),
])
def test_grain_advisory_exemptions(tmp_path, head, body, exempt):
    result, calls = _run_grain_advisory(tmp_path, head, body)
    assert result.returncode == 0, result.stderr
    labels = ["missing", "malformed", "genre-offlist", "lane-missing", "prev-absent"]
    if exempt:
        assert "exemption" in result.stdout.lower()
        assert "::warning::" not in result.stdout
        assert all(f"--remove-label variation-tag-{label}" in calls for label in labels)
        assert "--add-label" not in calls and "label create" not in calls
    else:
        assert "--add-label variation-tag-missing" in calls


def _run_grain_advisory(tmp_path, head, body, broken_python=None):
    step = next(
        s for s in _steps(_doc()) if s.get("name", "").startswith("Grain tag advisory")
    )
    fakes = textwrap.dedent(r"""
        gh() {
          printf '%s\n' "$*" >> gh.log
        }

        python3() {
          if [ "$1" = "scripts/ci/variation_tag_required.py" ]; then
            case "$ADVISORY_TEST_FAILURE" in
              failure) return 1 ;;
              invalid_json) echo 'invalid-json'; return 0 ;;
            esac
          fi
          case "$1" in
            scripts/*)
              local script="$ADVISORY_TEST_REPO/$1"
              shift
              "$ADVISORY_TEST_PYTHON" "$script" "$@"
              ;;
            *) "$ADVISORY_TEST_PYTHON" "$@" ;;
          esac
        }
    """)
    # Keep both the shell redirection and the JSON reader inside tmp_path.
    run = (
        step["run"].replace("/tmp/pr_body.txt", "pr_body.txt")
        .replace("/tmp/tag.json", "tag.json")
    )
    env = dict(
        os.environ,
        ADVISORY_TEST_PYTHON=sys.executable.replace("\\", "/"),
        ADVISORY_TEST_REPO=REPO_ROOT.replace("\\", "/"),
        ADVISORY_TEST_FAILURE=broken_python or "",
        PR_AUTHOR="human",
        IS_FORK="false",
        PR_NUMBER="1",
        HEAD_REF=head,
        PR_BODY=body,
    )
    result = subprocess.run(
        [_bash_exe(), "-e", "-c", fakes + run],
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    log = tmp_path / "gh.log"
    return result, log.read_text(encoding="utf-8") if log.exists() else ""


@pytest.mark.parametrize("failure", ["failure", "invalid_json"])
def test_grain_advisory_exemption_query_failure_falls_back(tmp_path, failure):
    result, calls = _run_grain_advisory(tmp_path, "claude/session", "Hors flotte", broken_python=failure)
    assert result.returncode == 0, result.stderr
    assert "::warning::Impossible de verifier l'exemption Grain" in result.stdout
    assert "--add-label variation-tag-missing" in calls
