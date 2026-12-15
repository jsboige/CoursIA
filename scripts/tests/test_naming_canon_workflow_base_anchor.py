"""La base du cliquet naming-canon est la BASE DE FUSION, pas la base de l'evenement.

`check_naming_canon_ratchet.py --base <commit> --head <commit>` compte les
carnets hors canon strict dans deux revisions. La revision de base doit etre
un ANCETRE de la tete -- la base de fusion de la PR -- pour que le delta mesure
l'apport propre de la PR.

Le workflow `naming-canon-advisory.yml` passait `github.event.pull_request.base.sha` :
la pointe de la branche de base AU MOMENT DE L'EVENEMENT, figee pour un rerun.
Ce n'est pas une base de fusion. Mesure fondatrice (#32232, PR #32218, run
49445709146) : `main` avait recu une tranche de renommage vers le canon (9
carnets) 18 commits apres le point d'embranchement d'une PR d'une cellule
markdown ; le cliquet affichait `base=997 tete=1006 delta=+9` et rougissait ;
jauge contre la base de fusion reelle, la meme PR donnait `1006 -> 1006`,
`+0`. Chaque tranche de renommage faisait ainsi rougir toute PR ouverte qui ne
l'avait pas encore integree.

Ce que le workflow fait depuis #32232 :

  1. il resout la base de fusion par l'API de comparaison de GitHub
     (`merge_base_commit` de `compare/<base evenement>...<tete cochee>`) : le
     checkout est `--depth=1`, `git merge-base` n'a pas le graphe, et profiler
     le fetch couterait l'historique du depot ;
  2. il recupere CE commit seul, superficiel et sans blobs ;
  3. il le passe au cliquet, avec le HEAD exact du checkout comme tete.

Ce fichier fige l'invariant sur le FICHIER de workflow (la logique vit dans
des blocs `run:` de YAML), puis rejoue les blocs REELS dans un bash :

  * les formes -- chaque garde a son controle negatif : un garde jamais vu
    rouge n'est pas un garde ;
  * un temoin fonctionnel -- le bloc de resolution, extrait du YAML, tourne
    contre une API de comparaison LOCALE (un serveur HTTP dans le fil de
    test) : aucune requete ne quitte le poste ;
  * un temoin de bout en bout -- les quatre blocs du workflow tournent tels
    quels dans un bac a sable ou `https://github.com/<depot>.git` est reecrit
    vers un depot nu local (`url.<local>.insteadOf`), avec les VRAIS outils de
    nommage commites dans la tete de la PR : c'est le controle d'acceptation
    de l'issue, rejoue.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest
import yaml

WORKFLOW = Path(".github/workflows/naming-canon-advisory.yml")
JOB = "naming-canon-advisory"
TOOL = "scripts/notebook_tools/check_naming_canon_ratchet.py"

EVENT_BASE = "${{ github.event.pull_request.base.sha }}"
MERGE_BASE_OUTPUT = "${{ steps.merge_base.outputs.sha }}"
EXPRESSION_RE = re.compile(r"\$\{\{\s*([^{}]+?)\s*\}\}")
BASE_ENV_LINE = "MERGE_BASE_SHA: " + MERGE_BASE_OUTPUT
APPLICABILITY_IF = "steps.applicability.outputs.applicable == 'true'"


# --- la FORME du workflow -------------------------------------------------------


def _repo_root() -> Path:
    """scripts/tests/ -> scripts/ -> racine du depot."""
    return Path(__file__).resolve().parents[2]


def _text() -> str:
    path = WORKFLOW if WORKFLOW.is_absolute() else _repo_root() / WORKFLOW
    return path.read_text(encoding="utf-8")


def _steps(text: str) -> list[dict]:
    """Les etapes du job, lues par le parseur YAML (les `run:` sont du texte)."""
    return yaml.safe_load(text)["jobs"][JOB]["steps"]


def _step(steps: list[dict], step_id: str) -> dict | None:
    return next((s for s in steps if s.get("id") == step_id), None)


def _resolve_step(steps: list[dict]) -> dict | None:
    return _step(steps, "merge_base")


def _fetch_step(steps: list[dict]) -> dict | None:
    """L'etape qui recupere le commit de base -- pas le checkout du pull ref."""
    needle = 'fetch --no-tags --depth=1 --filter=blob:none origin "$'
    return next((s for s in steps if needle in (s.get("run") or "")), None)


def _ratchet_step(steps: list[dict]) -> dict | None:
    """L'etape qui appelle le cliquet (pas celle qui teste sa presence)."""
    needle = "python " + TOOL
    return next((s for s in steps if needle in (s.get("run") or "")), None)


def _violations(text: str) -> list[str]:
    """Les manquements du workflow a la regle de la base de fusion.

    Liste vide = conforme. Chaque branche nomme la faute qu'elle voit.
    """
    out: list[str] = []
    workflow = yaml.safe_load(text)
    if workflow.get("permissions") != {"contents": "read"}:
        out.append("les permissions du token ne sont pas bornees a `contents: read`")
    steps = _steps(text)
    resolve = _resolve_step(steps)
    if resolve is None:
        return ["etape de resolution de la base de fusion (id `merge_base`) absente"]
    run = resolve.get("run") or ""
    if "/compare/%s...%s" not in run:
        out.append("l'API de comparaison (`compare/<base>...<tete>`) n'est pas interrogee")
    if "merge_base_commit" not in run:
        out.append("la base resolue n'est pas lue dans `merge_base_commit` (ancetre commun)")
    if not re.search(r"git rev-parse HEAD(?![\w^~:-])", run):
        out.append("la tete comparee a la base n'est pas le HEAD exact du checkout")
    if (resolve.get("env") or {}).get("EVENT_BASE_SHA") != EVENT_BASE:
        out.append("la base de l'evenement n'alimente pas la comparaison")
    if "::error::" not in run or "sys.exit(1)" not in run:
        out.append("une base de fusion irrealisable ne fait pas echouer l'etape")

    # La base de l'evenement n'a qu'un role : entrer dans la comparaison.
    # Partout ailleurs -- en particulier en `--base` du cliquet -- c'est la
    # faute d'origine.
    for step in steps:
        if step is not resolve and EVENT_BASE in json.dumps(step):
            out.append(
                "la base de l'evenement alimente l'etape %r : seule la comparaison la lit"
                % (step.get("name"),)
            )
    if json.dumps(steps).count("github.event.pull_request.base.sha") != 1:
        out.append("la base de l'evenement est lue plusieurs fois dans le workflow")

    ratchet = _ratchet_step(steps)
    if ratchet is None:
        out.append("l'appel au cliquet est absent du workflow")
    else:
        base_arg = re.search(r'--base\s+"\$(\w+)"', ratchet.get("run") or "")
        if base_arg is None:
            out.append("l'argument `--base` du cliquet n'est pas une variable nommee")
        elif (ratchet.get("env") or {}).get(base_arg.group(1)) != MERGE_BASE_OUTPUT:
            out.append(
                "la base passee au cliquet n'est pas la base de fusion resolue "
                "(`steps.merge_base.outputs.sha`)"
            )
        if '--head "$(git rev-parse HEAD)"' not in ratchet["run"]:
            out.append("la tete passee au cliquet n'est pas le HEAD exact du checkout")

    fetch = _fetch_step(steps)
    if fetch is None:
        out.append("l'etape de recuperation du commit de base est absente")
    else:
        fetched = re.search(r'origin\s+"\$(\w+)"', fetch["run"])
        bound = {k for k, v in (fetch.get("env") or {}).items() if v == MERGE_BASE_OUTPUT}
        if not bound or fetched is None or fetched.group(1) not in bound:
            out.append("le commit recupere n'est pas la base de fusion resolue")

    for step in (resolve, fetch, ratchet):
        if step is not None and step.get("if") != APPLICABILITY_IF:
            out.append(
                "l'etape %r ne respecte pas la garde applicability"
                % (step.get("name"),)
            )
    return out


def _replace_last_before(text: str, anchor: str, old: str, new: str) -> str:
    """Remplace la derniere occurrence de `old` situee AVANT `anchor`."""
    at = text.rfind(old, 0, text.index(anchor))
    assert at >= 0, "ancre absente : %r avant %r" % (old, anchor)
    return text[:at] + new + text[at + len(old):]


def _replace_first_after(text: str, anchor: str, old: str, new: str) -> str:
    """Remplace la premiere occurrence de `old` situee APRES `anchor`."""
    at = text.find(old, text.index(anchor))
    assert at >= 0, "ancre absente : %r apres %r" % (old, anchor)
    return text[:at] + new + text[at + len(old):]


_RATCHET_CALL = "python " + TOOL
_FETCH_NAME = "Recuperer le commit de base de fusion de la PR"


def test_la_base_passee_au_cliquet_est_la_base_de_fusion() -> None:
    """Le workflow reel est conforme a la regle de la base de fusion."""
    assert _violations(_text()) == []


def test_une_base_de_l_evenement_passee_au_cliquet_est_signalee() -> None:
    """CONTROLE NEGATIF : l'etat d'avant #32232 doit rougir.

    `--base "$BASE_SHA"` avec `BASE_SHA` lu dans l'evenement : le +9 affiche
    sur une PR d'une cellule markdown (#32218).
    """
    mutant = _replace_last_before(
        _text(), _RATCHET_CALL, BASE_ENV_LINE, "MERGE_BASE_SHA: " + EVENT_BASE
    )
    assert mutant != _text(), "le mutant n'a pas ete applique : le test ne prouve rien"
    violations = _violations(mutant)
    assert any("base passee au cliquet" in v for v in violations), violations
    assert any("base de l'evenement alimente" in v for v in violations), violations


def test_une_base_de_l_evenement_recuperee_est_signalee() -> None:
    """CONTROLE NEGATIF : recuperer la pointe de la base au lieu de la base de fusion."""
    mutant = _replace_first_after(
        _text(), _FETCH_NAME, BASE_ENV_LINE, "MERGE_BASE_SHA: " + EVENT_BASE
    )
    assert mutant != _text(), "le mutant n'a pas ete applique : le test ne prouve rien"
    violations = _violations(mutant)
    assert any("commit recupere n'est pas la base de fusion" in v for v in violations), violations


def test_une_resolution_qui_lit_base_commit_est_signalee() -> None:
    """CONTROLE NEGATIF : l'API rend DEUX commits.

    `base_commit` est la base de la comparaison -- l'evenement lui-meme ;
    `merge_base_commit` est l'ancetre commun. Lire le premier, c'est la faute
    d'origine sous une autre ecriture.
    """
    mutant = _text().replace("merge_base_commit", "base_commit")
    assert mutant != _text(), "le mutant n'a pas ete applique : le test ne prouve rien"
    violations = _violations(mutant)
    assert any("merge_base_commit" in v for v in violations), violations


def test_une_tete_lue_dans_l_evenement_est_signalee() -> None:
    """CONTROLE NEGATIF : la tete du cliquet est le HEAD coche, pas `head.sha`.

    Sur un rerun, l'evenement est ancien : `refs/pull/N/head` a pu avancer.
    """
    text = _text()
    anchor = '--head "$(git rev-parse HEAD)"'
    assert text.count(anchor) == 1, "ancre `--head` non unique : le mutant ne prouve rien"
    mutant = text.replace(anchor, '--head "$PR_HEAD_SHA"')
    assert mutant != text, "le mutant n'a pas ete applique : le test ne prouve rien"
    violations = _violations(mutant)
    assert any("tete passee au cliquet" in v for v in violations), violations


def test_une_base_deduite_de_la_forme_du_checkout_est_signalee() -> None:
    """CONTROLE NEGATIF : `HEAD^1` dans un checkout `--depth=1` n'est un ancetre de rien."""
    text = _text()
    mutant = _replace_first_after(
        text, "Resoudre la base de fusion de la PR",
        'HEAD_SHA="$(git rev-parse HEAD)"', 'HEAD_SHA="$(git rev-parse HEAD^1)"',
    )
    assert mutant != text, "le mutant n'a pas ete applique : le test ne prouve rien"
    violations = _violations(mutant)
    assert any("HEAD exact du checkout" in v for v in violations), violations


def test_une_resolution_sans_echec_explicite_est_signalee() -> None:
    """CONTROLE NEGATIF : une base irrealisable qui conclut vert est un faux vert."""
    text = _text()
    resolve = _resolve_step(_steps(text))["run"]
    assert resolve.count("sys.exit(1)") == 1, "ancre de la sortie en echec non unique"
    mutant = text.replace("sys.exit(1)", "sys.exit(0)")
    assert mutant != text, "le mutant n'a pas ete applique : le test ne prouve rien"
    violations = _violations(mutant)
    assert any("ne fait pas echouer l'etape" in v for v in violations), violations


def test_l_absence_de_resolution_est_signalee() -> None:
    """CONTROLE NEGATIF : sans l'etape de resolution, `steps.merge_base` ne designe rien."""
    text = _text()
    start = text.index("      - name: Resoudre la base de fusion de la PR")
    end = text.index("      - name: " + _FETCH_NAME)
    mutant = text[:start] + text[end:]
    assert mutant != text, "le mutant n'a pas ete applique : le test ne prouve rien"
    violations = _violations(mutant)
    assert any("etape de resolution" in v for v in violations), violations


def test_une_garde_applicability_cassee_est_signalee() -> None:
    """Les trois etapes de mesure doivent rester conditionnees par l'applicabilite."""
    text = _text()
    assert text.count(APPLICABILITY_IF) == 3
    mutant = text.replace(APPLICABILITY_IF, "steps.applicability.outputs.applicable_ok == 'true'")
    violations = _violations(mutant)
    assert sum("garde applicability" in violation for violation in violations) == 3


def test_une_permission_de_token_elargie_est_signalee() -> None:
    """Le token du workflow reste borne a la lecture du contenu."""
    text = _text()
    assert "permissions:\n  contents: read" in text
    mutant = text.replace("permissions:\n  contents: read", "permissions:\n  contents: write")
    violations = _violations(mutant)
    assert any("permissions" in violation for violation in violations), violations


# --- un mini-runner : les blocs REELS joues dans un bash ------------------------


def _render(template: str, values: dict[str, str]) -> str:
    """Resout chaque expression `${{ ... }}` par sa valeur de contexte.

    Le contexte porte l'evenement (`github.event.pull_request.*`), le jeton,
    le depot et les SORTIES des etapes deja jouees (`steps.<id>.outputs.<nom>`).
    Une expression sans valeur est une faute du test, pas un silence.
    """

    def substitute(match: re.Match[str]) -> str:
        key = match.group(1).strip()
        assert key in values, "expression sans valeur de contexte : %s" % key
        return values[key]

    return EXPRESSION_RE.sub(substitute, template)


def _github_context(api_url: str, pr_number: int, event_base: str) -> dict[str, str]:
    """Le contexte `github` d'un evenement `pull_request`."""
    return {
        "github.event.pull_request.number": str(pr_number),
        "github.event.pull_request.base.sha": event_base,
        "github.token": "fake-token",
        "github.repository": "o/r",
        "github.api_url": api_url,
        "steps.applicability.outputs.applicable": "true",
    }


def _run_steps(
    bash: str,
    work: Path,
    steps: list[dict],
    values: dict[str, str],
    env: dict[str, str] | None = None,
) -> list[subprocess.CompletedProcess]:
    """Joue des etapes du workflow dans un bash, comme le runner les jouerait.

    Le bloc `run:` passe par un FICHIER (jamais `bash -c` : sous Windows,
    `subprocess` colle les retours a la ligne de l'argument). Chaque etape
    recoit son `GITHUB_OUTPUT` ; les lignes `nom=valeur` ecrites la nourrissent
    le contexte des etapes suivantes. La chaine s'arrete a la premiere etape
    en echec, comme le job.
    """
    results: list[subprocess.CompletedProcess] = []
    script = work / "_step.sh"
    output = work / "_github_output.txt"
    for step in steps:
        condition = step.get("if")
        if condition is not None:
            match = re.fullmatch(
                r"steps\.applicability\.outputs\.applicable == ['\"](true|false)['\"]",
                condition,
            )
            assert match is not None, "condition non prise en charge par le mini-runner: %r" % condition
            if values.get("steps.applicability.outputs.applicable") != match.group(1):
                continue
        script.write_text(_render(step["run"], values), encoding="utf-8", newline="\n")
        output.write_text("", encoding="utf-8")
        step_env = dict(os.environ)
        step_env.update(env or {})
        for key, value in (step.get("env") or {}).items():
            step_env[key] = _render(value, values)
        step_env["GITHUB_OUTPUT"] = output.as_posix()
        step_env["PATH"] = str(Path(sys.executable).parent) + os.pathsep + step_env.get("PATH", "")
        cwd = _render(step["working-directory"], values) if step.get("working-directory") else work
        completed = subprocess.run(
            [bash, "--noprofile", "--norc", "-e", "-o", "pipefail", script.as_posix()],
            cwd=str(cwd), env=step_env, capture_output=True,
            text=True, encoding="utf-8", errors="replace",
        )
        for line in output.read_text(encoding="utf-8").splitlines():
            name, _, value = line.partition("=")
            values["steps.%s.outputs.%s" % (step.get("id"), name)] = value
        results.append(completed)
        if completed.returncode != 0:
            break
    return results


def _isolated_git_env(work: Path, rules: str = "") -> dict[str, str]:
    """Un environnement de travail isole du poste.

    La configuration git globale et systeme du poste (reecritures d'URL,
    proxy, signature des commits) ne doit pas atteindre les blocs joues ; le
    bac a sable n'y ajoute que ses propres regles. Le reseau passe par un
    proxy muet dont `127.0.0.1` est exempte : une requete vers l'API locale ne
    quitte jamais le poste, quel que soit le proxy que la machine declare.
    """
    gitconfig = work / "gitconfig"
    gitconfig.write_text(rules, encoding="utf-8")
    return {
        "GIT_CONFIG_GLOBAL": gitconfig.as_posix(),
        "GIT_CONFIG_NOSYSTEM": "1",
        "HOME": str(work),
        "http_proxy": "http://127.0.0.1:9",
        "https_proxy": "http://127.0.0.1:9",
        "HTTP_PROXY": "http://127.0.0.1:9",
        "HTTPS_PROXY": "http://127.0.0.1:9",
        "no_proxy": "127.0.0.1,localhost",
        "NO_PROXY": "127.0.0.1,localhost",
    }


class _FakeGitHubAPI:
    """Une API de comparaison de GitHub, locale et scriptee.

    `table` associe `<base>...<tete>` a la reponse attendue : un SHA (200, et
    `base_commit` est la base de la comparaison, comme chez GitHub), `None`
    (200, sans `merge_base_commit`), ou un code HTTP. Une cle absente repond
    404 -- ce que rend l'API pour un SHA qu'elle ne connait pas. `failures`
    sont des codes HTTP rendus avant de consulter la table (pannes
    transitoires). Chaque requete est journalisee (chemin, autorisation).
    """

    def __init__(
        self,
        table: dict[str, str | int | None],
        failures: list[int] | None = None,
        failure_headers: list[dict[str, str]] | None = None,
    ) -> None:
        self.table = dict(table)
        self.failures = list(failures or [])
        self.failure_headers = list(failure_headers or [])
        self.requests: list[tuple[str, str | None]] = []
        api = self

        class Handler(BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                api.requests.append((self.path, self.headers.get("Authorization")))
                status, body, response_headers = api._answer(self.path.rsplit("/", 1)[-1])
                data = json.dumps(body).encode("utf-8")
                self.send_response(status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                for name, value in response_headers.items():
                    self.send_header(name, value)
                self.end_headers()
                self.wfile.write(data)

            def log_message(self, *args: object) -> None:
                pass

        self._server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(
            target=self._server.serve_forever, kwargs={"poll_interval": 0.05}, daemon=True
        ).start()

    @property
    def url(self) -> str:
        return "http://127.0.0.1:%d" % self._server.server_address[1]

    def _answer(self, key: str) -> tuple[int, dict, dict[str, str]]:
        if self.failures:
            headers = self.failure_headers.pop(0) if self.failure_headers else {}
            return self.failures.pop(0), {"message": "panne scriptee"}, headers
        if key not in self.table:
            return 404, {"message": "Not Found"}, {}
        answer = self.table[key]
        if isinstance(answer, int):
            return answer, {"message": "panne scriptee"}, {}
        base = key.partition("...")[0]
        return 200, {
            "status": "diverged",
            "ahead_by": 1,
            "behind_by": 1,
            "total_commits": 2,
            "base_commit": {"sha": base},
            "merge_base_commit": {"sha": answer},
        }, {}

    def close(self) -> None:
        self._server.shutdown()
        self._server.server_close()


@pytest.fixture
def fake_api_factory():
    """Ouvre des API locales et les ferme a la fin du test."""
    servers: list[_FakeGitHubAPI] = []

    def _open(
        table: dict[str, str | int | None],
        failures: list[int] | None = None,
        failure_headers: list[dict[str, str]] | None = None,
    ) -> _FakeGitHubAPI:
        api = _FakeGitHubAPI(table, failures, failure_headers)
        servers.append(api)
        return api

    yield _open
    for api in servers:
        api.close()


# --- git, isole du poste --------------------------------------------------------


def _git(cwd: Path, env: dict[str, str], *args: str) -> str:
    completed = subprocess.run(
        ["git", *args], cwd=str(cwd), env=env, capture_output=True,
        text=True, encoding="utf-8", errors="replace",
    )
    if completed.returncode != 0:
        raise AssertionError(
            "git %s -> rc=%d : %s" % (" ".join(args), completed.returncode, completed.stderr.strip())
        )
    return completed.stdout.strip()


def _rev(repo: Path, env: dict[str, str], rev: str = "HEAD") -> str:
    return _git(repo, env, "rev-parse", rev)


def _commit(repo: Path, env: dict[str, str], message: str) -> str:
    _git(repo, env, "add", "-A")
    _git(repo, env, "commit", "-q", "--allow-empty", "-m", message)
    return _rev(repo, env)


def _sandbox_env(work: Path, rules: str = "") -> dict[str, str]:
    """L'environnement du poste, hors sa configuration git (ni globale, ni systeme).

    Seules les regles du bac a sable sont lues : le `git` du poste garde son
    `PATH`, mais ni reecriture d'URL, ni proxy, ni signature des commits.
    """
    gitconfig = work / "gitconfig"
    gitconfig.write_text(rules, encoding="utf-8")
    return dict(
        os.environ, GIT_CONFIG_GLOBAL=gitconfig.as_posix(), GIT_CONFIG_NOSYSTEM="1"
    )


def _has_commit(repo: Path, sha: str) -> bool:
    """Le commit est-il dans le depot du checkout -- SANS fetch paresseux.

    L'objet store LOCAL est enumere, jamais interroge : dans un clone
    partiel, `git cat-file -e <sha>` va chercher l'objet manquant chez son
    promisor et repond « present » pour n'importe quel commit du depot distant
    (mesure : le meme sonde rend 128 avec `GIT_NO_LAZY_FETCH=1`, puis 0 sans,
    puis 128->0 definitivement -- l'objet a ete rapporte). Un temoin qui
    repond toujours oui ne mesure rien.
    """
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    completed = subprocess.run(
        ["git", "cat-file", "--batch-all-objects", "--batch-check=%(objectname) %(objecttype)"],
        cwd=str(repo), env=env, capture_output=True, text=True, encoding="utf-8",
        errors="replace",
    )
    assert completed.returncode == 0, completed.stderr
    return any(line.split()[:1] == [sha] for line in completed.stdout.splitlines())


def _stale_repo(root: Path) -> dict[str, str]:
    """`main` : base -> pointe ; PR : base -> tete ; HEAD detache sur la tete.

    La geometrie de l'issue : la pointe de la branche de base a avance APRES
    le point d'embranchement de la PR. `base` est la base de fusion, `tip` la
    base de l'evenement.
    """
    repo = root / "repo"
    repo.mkdir()
    env = _sandbox_env(root)
    _git(repo, env, "init", "-q", "-b", "main")
    _git(repo, env, "config", "user.email", "t@t")
    _git(repo, env, "config", "user.name", "t")
    (repo / "a.txt").write_text("a\n", encoding="utf-8")
    base = _commit(repo, env, "base")
    _git(repo, env, "checkout", "-q", "-b", "pr")
    (repo / "b.txt").write_text("b\n", encoding="utf-8")
    head = _commit(repo, env, "PR")
    _git(repo, env, "checkout", "-q", "main")
    (repo / "c.txt").write_text("c\n", encoding="utf-8")
    tip = _commit(repo, env, "pointe de la base")
    _git(repo, env, "checkout", "-q", "--detach", head)
    return {"repo": str(repo), "base": base, "head": head, "tip": tip}


def _resolve(
    bash: str,
    tmp_path: Path,
    api: _FakeGitHubAPI,
    shas: dict[str, str],
    run: str | None = None,
    env: dict[str, str] | None = None,
) -> tuple[int, str, str, str]:
    """Joue l'etape de resolution sur le depot ; rend (rc, sha, stdout, stderr).

    `run` remplace le bloc reel pour jouer un mutant.
    """
    work = tmp_path / "work"
    work.mkdir()
    step = dict(_resolve_step(_steps(_text())) or {})
    if run is not None:
        step["run"] = run
    values = _github_context(api.url, 7, shas["tip"])
    values["steps.checkout.outputs.path"] = Path(shas["repo"]).as_posix()
    run_env = _isolated_git_env(work)
    run_env.update(env or {})
    results = _run_steps(bash, work, [step], values, run_env)
    last = results[-1]
    return last.returncode, values.get("steps.merge_base.outputs.sha", ""), last.stdout, last.stderr


# --- temoins fonctionnels : le bloc de resolution -------------------------------


def test_le_bloc_live_resout_la_base_de_fusion_pas_la_pointe_de_la_base(
    bash, tmp_path, fake_api_factory
) -> None:
    """Le bloc reel rend l'ancetre commun, lu dans `merge_base_commit`.

    Il interroge l'API avec la base de l'EVENEMENT et le HEAD EXACT du
    checkout, jamais une tete lue dans l'evenement.
    """
    shas = _stale_repo(tmp_path)
    api = fake_api_factory({"%s...%s" % (shas["tip"], shas["head"]): shas["base"]})
    rc, resolved, stdout, stderr = _resolve(bash, tmp_path, api, shas)
    assert rc == 0, stderr
    assert resolved == shas["base"], "attendu le point d'embranchement, lu %r" % resolved
    assert resolved != shas["tip"]
    assert api.requests == [
        ("/repos/o/r/compare/%s...%s" % (shas["tip"], shas["head"]), "Bearer fake-token")
    ], api.requests
    assert "Base de fusion de la PR : %s" % shas["base"] in stdout


@pytest.mark.parametrize(
    ("mode", "attempts", "detail"),
    [
        ("sha-inconnu", 1, "HTTP 404"),
        ("panne", 3, "HTTP 500"),
        ("sans-merge-base", 1, "sans merge_base_commit.sha"),
    ],
)
def test_le_bloc_live_echoue_sans_repliquer_sur_la_base_de_l_evenement(
    bash, tmp_path, fake_api_factory, mode, attempts, detail
) -> None:
    """Une API muette ne rend JAMAIS la base de l'evenement : l'etape echoue et le dit.

    Le 404 est definitif (un SHA que l'API ne connait pas) : un seul essai.
    La panne transitoire est rejouee trois fois, puis declaree.
    """
    shas = _stale_repo(tmp_path)
    key = "%s...%s" % (shas["tip"], shas["head"])
    table: dict[str, str | int | None] = {}
    failures: list[int] = []
    if mode == "panne":
        table, failures = {key: shas["base"]}, [500, 500, 500]
    elif mode == "sans-merge-base":
        table = {key: None}
    # `sha-inconnu` : aucune cle -- l'API ne connait aucune comparaison.
    api = fake_api_factory(table, failures)
    rc, resolved, stdout, stderr = _resolve(bash, tmp_path, api, shas)
    assert rc != 0, "une base irrealisable a conclu vert : %r" % stdout
    assert resolved == "", "aucune base n'a ete declaree resolue ; lu %r" % resolved
    assert "::error::" in stderr and detail in stderr, stderr
    assert len(api.requests) == attempts, api.requests


def test_le_bloc_live_rejoue_une_panne_transitoire(bash, tmp_path, fake_api_factory) -> None:
    """Un 5xx isole ne coute qu'un essai de plus : le bloc rejoue et resout."""
    shas = _stale_repo(tmp_path)
    api = fake_api_factory({"%s...%s" % (shas["tip"], shas["head"]): shas["base"]}, failures=[503])
    rc, resolved, _stdout, stderr = _resolve(bash, tmp_path, api, shas)
    assert rc == 0, stderr
    assert resolved == shas["base"]
    assert len(api.requests) == 2, api.requests


@pytest.mark.parametrize(
    ("status", "headers", "expected_attempts", "succeeds", "expected_sleeps"),
    [
        (403, {}, 1, False, []),
        (403, {"Retry-After": "0"}, 2, True, [0.0]),
        (429, {"Retry-After": "0"}, 2, True, [0.0]),
        (429, {}, 2, True, [60.0]),
    ],
)
def test_les_erreurs_de_permission_ne_sont_pas_rejouees_et_le_delai_est_respecte(
    bash, tmp_path, fake_api_factory, status, headers, expected_attempts, succeeds,
    expected_sleeps,
) -> None:
    """403 auth definitive: stop; 403/429 rates limits: retry using Retry-After."""
    shas = _stale_repo(tmp_path)
    key = "%s...%s" % (shas["tip"], shas["head"])
    api = fake_api_factory({key: shas["base"]}, [status], [headers])
    sleep_log = tmp_path / "sleep.log"
    (tmp_path / "sitecustomize.py").write_text(
        "import os, time\n"
        "def _record_sleep(seconds):\n"
        "    with open(os.environ['SLEEP_LOG'], 'a', encoding='utf-8') as stream:\n"
        "        stream.write(str(seconds) + '\\n')\n"
        "time.sleep = _record_sleep\n",
        encoding="utf-8",
    )
    env = {"PYTHONPATH": str(tmp_path), "SLEEP_LOG": str(sleep_log)}

    rc, resolved, _stdout, stderr = _resolve(bash, tmp_path, api, shas, env=env)
    assert len(api.requests) == expected_attempts, api.requests
    recorded_sleeps = sleep_log.read_text(encoding="utf-8").splitlines() if sleep_log.exists() else []
    assert [float(line) for line in recorded_sleeps] == expected_sleeps
    if succeeds:
        assert rc == 0, stderr
        assert resolved == shas["base"]
    else:
        assert rc != 0, "403 sans signal de limite de debit a ete rejoue"
        assert resolved == ""


def test_le_bloc_live_echoue_fermement_sur_une_erreur_reseau(bash, tmp_path, fake_api_factory) -> None:
    """Une panne de transport est rejouee, puis echoue sans base de repli."""
    shas = _stale_repo(tmp_path)
    api = fake_api_factory({})
    api.close()
    rc, resolved, _stdout, stderr = _resolve(bash, tmp_path, api, shas)
    assert rc != 0
    assert resolved == ""
    assert "::error::" in stderr
    assert len(api.requests) == 0


def test_un_bloc_qui_lit_base_commit_resout_la_pointe_de_la_base(
    bash, tmp_path, fake_api_factory
) -> None:
    """CONTROLE NEGATIF fonctionnel : l'API rend DEUX commits.

    Le mutant lit `base_commit` -- la base de la comparaison, c'est-a-dire la
    base de l'evenement. Il rend la pointe de la base : c'est exactement le
    faux rouge d'origine. Le bloc reel, sur la meme reponse, rend l'ancetre.
    """
    shas = _stale_repo(tmp_path)
    api = fake_api_factory({"%s...%s" % (shas["tip"], shas["head"]): shas["base"]})
    real = _resolve_step(_steps(_text()))["run"]
    code = 'payload.get("merge_base_commit")'
    assert real.count(code) == 1, "ancre de lecture non unique"
    mutant = real.replace(code, 'payload.get("base_commit")')
    rc, resolved, _stdout, stderr = _resolve(bash, tmp_path, api, shas, run=mutant)
    assert rc == 0, stderr
    assert resolved == shas["tip"], "le mutant devait rendre la pointe de la base ; lu %r" % resolved
    assert resolved != shas["base"]


# --- temoin de bout en bout : les quatre blocs, les vrais outils ----------------


_TOOLCHAIN = (
    "check_naming_canon_ratchet.py",
    "inventory_notebook_names.py",
    "inventory_names_classify.py",
    "inventory_names_strict.py",
    "naming_canon.py",
    "check_kernel_suffix_canon.py",
)
_SERIES = Path("MyIA.AI.Notebooks") / "SeriesA"
# Canon strict (#31801) : prefixe de serie, numero paddle, suffixe de noyau.
_CANON = _SERIES / "Demo-01-Alpha-Python.ipynb"
_OFF_CANON_PADDING = _SERIES / "Demo-2-Beta-Python.ipynb"  # numero non paddle
_OFF_CANON_PADDING_RENAMED = _SERIES / "Demo-02-Beta-Python.ipynb"
_OFF_CANON_NEW = _SERIES / "mon_carnet.ipynb"  # ni prefixe, ni suffixe

# (PR, code de sortie du cliquet, comptages `base=N tete=M`, delta, base de fusion attendue)
_ACCEPTANCE = [
    (1, 0, "base=1 tete=1", "+0", "fork_point"),
    (2, 1, "base=1 tete=2", "+1", "fork_point"),
    (3, 0, "base=0 tete=0", "+0", "event_base"),
]


def _notebook() -> str:
    return json.dumps(
        {
            "cells": [],
            "metadata": {
                "kernelspec": {"display_name": "Python 3", "language": "python", "name": "python3"}
            },
            "nbformat": 4,
            "nbformat_minor": 5,
        }
    )


class _Sandbox:
    """Le depot nu qui joue `origin`, et les revisions du scenario."""

    def __init__(
        self, origin: Path, env: dict[str, str], fork_point: str, event_base: str,
        heads: dict[int, str],
    ) -> None:
        self.origin = origin
        self.env = env
        self.fork_point = fork_point
        self.event_base = event_base
        self.heads = heads

    def merge_base(self, pr_number: int) -> str:
        """Ce que `git merge-base` dit sur l'historique complet : la reponse de l'API."""
        return _git(
            self.origin, self.env, "merge-base", self.event_base, self.heads[pr_number]
        )


@pytest.fixture(scope="module")
def sandbox(tmp_path_factory) -> _Sandbox:
    """Un `origin` nu ou `main` a renomme APRES le point d'embranchement de la PR.

    Les VRAIS outils de nommage sont commites des la racine (le cliquet, la
    chaine d'inventaire) : le checkout sparse du workflow les voit, et le
    cliquet mesure le canon strict avec l'organe reel. Trois PR :

      1. en retard d'un renommage, un fichier texte de plus -- aucun changement
         de nommage ;
      2. depuis le meme point, ajoute un carnet hors canon ;
      3. comme la 1, apres `gh pr update-branch` (la pointe de `main` est
         ancetre de sa tete).
    """
    root = tmp_path_factory.mktemp("naming-canon-sandbox")
    env = _sandbox_env(root)
    origin = root / "origin.git"
    _git(root, env, "init", "-q", "--bare", "-b", "main", str(origin))
    # Ce que GitHub accepte : filtre de clone partiel, fetch d'un SHA hors ref.
    _git(origin, env, "config", "uploadpack.allowFilter", "true")
    _git(origin, env, "config", "uploadpack.allowAnySHA1InWant", "true")

    build = root / "build"
    build.mkdir()
    _git(build, env, "init", "-q", "-b", "main")
    _git(build, env, "config", "user.email", "t@t")
    _git(build, env, "config", "user.name", "t")
    tools = build / "scripts" / "notebook_tools"
    tools.mkdir(parents=True)
    real_tools = _repo_root() / "scripts" / "notebook_tools"
    for name in _TOOLCHAIN:
        (tools / name).write_bytes((real_tools / name).read_bytes())
    # Un registre d'exemptions VIDE : la mesure du bac a sable ne depend pas du
    # registre reel (un glob large pourrait exempter un carnet du scenario).
    (tools / "naming_canon_exceptions.json").write_text('{"exceptions": []}\n', encoding="utf-8")
    (build / _SERIES).mkdir(parents=True)
    (build / _CANON).write_text(_notebook(), encoding="utf-8")
    (build / _OFF_CANON_PADDING).write_text(_notebook(), encoding="utf-8")
    _commit(build, env, "racine")
    fork_point = _commit(build, env, "point d'embranchement")

    _git(build, env, "checkout", "-q", "-b", "pr1")
    (build / "notes.txt").write_text("PR en retard\n", encoding="utf-8")
    pr_stale = _commit(build, env, "PR en retard d'un renommage")
    _git(build, env, "checkout", "-q", "main")
    _git(build, env, "mv", str(_OFF_CANON_PADDING), str(_OFF_CANON_PADDING_RENAMED))
    event_base = _commit(build, env, "renommage vers le canon sur main")
    _git(build, env, "checkout", "-q", "-b", "pr2", fork_point)
    (build / _OFF_CANON_NEW).write_text(_notebook(), encoding="utf-8")
    pr_off_canon = _commit(build, env, "PR qui ajoute un carnet hors canon")
    _git(build, env, "checkout", "-q", "-b", "pr3", pr_stale)
    _git(build, env, "merge", "-q", "--no-edit", event_base)
    pr_updated = _commit(build, env, "PR a jour")
    _git(build, env, "remote", "add", "origin", str(origin))
    _git(
        build, env, "push", "-q", "origin", "main",
        "pr1:refs/pull/1/head", "pr2:refs/pull/2/head", "pr3:refs/pull/3/head",
    )
    return _Sandbox(
        origin, env, fork_point, event_base,
        {1: pr_stale, 2: pr_off_canon, 3: pr_updated},
    )


def _chain_steps() -> list[dict]:
    """Les etapes `run:` jouees par un evenement applicable, dans l'ordre du job.

    Les deux gardes (applicabilite, test du cliquet) ne portent pas sur la
    base : elles ne font pas partie du scenario.
    """
    steps = [s for s in _steps(_text()) if "run" in s]
    return [
        s for s in steps
        if s.get("id") != "applicability" and s.get("name") != "Test du cliquet"
    ]


def _play_pr(
    bash: str, tmp_path: Path, sandbox: _Sandbox, api: _FakeGitHubAPI,
    pr_number: int, env: dict[str, str],
) -> tuple[dict[str, str], list[subprocess.CompletedProcess]]:
    values = _github_context(api.url, pr_number, sandbox.event_base)
    results = _run_steps(bash, tmp_path, _chain_steps(), values, env)
    return values, results


@pytest.mark.parametrize(
    ("pr_number", "exit_code", "counts", "delta", "expected_base"),
    _ACCEPTANCE,
    ids=["pr-en-retard-sans-renommage", "pr-qui-ajoute-un-hors-canon", "pr-a-jour-apres-update-branch"],
)
def test_bout_en_bout_le_cliquet_jauge_la_pr_contre_sa_base_de_fusion(
    bash, tmp_path, fake_api_factory, sandbox, pr_number, exit_code, counts, delta, expected_base
) -> None:
    """Le controle d'acceptation de l'issue, rejoue avec les blocs reels.

    Une PR en retard d'un renommage et qui ne touche aucun carnet : delta +0,
    code de sortie 0. Une PR qui ajoute un carnet hors canon : delta +1, code
    de sortie 1. Seul le commit de la base de fusion est recupere.
    """
    table = {
        "%s...%s" % (sandbox.event_base, head): sandbox.merge_base(number)
        for number, head in sandbox.heads.items()
    }
    api = fake_api_factory(table)
    rules = '[url "%s"]\n\tinsteadOf = https://github.com/o/r.git\n' % sandbox.origin.as_posix()
    env = _isolated_git_env(tmp_path, rules)
    runner_temp = tmp_path / "rt"
    runner_temp.mkdir()
    env["RUNNER_TEMP"] = runner_temp.as_posix()
    env["GITHUB_REPOSITORY"] = "o/r"
    values, results = _play_pr(bash, tmp_path, sandbox, api, pr_number, env)
    assert [r.returncode for r in results] == [0] * (len(results) - 1) + [exit_code], [
        (r.returncode, r.stderr[-600:]) for r in results
    ]
    last = results[-1]
    assert "Canon strict hors-canon: %s delta=%s" % (counts, delta) in last.stdout, last.stdout
    assert len(results) == len(_chain_steps()), "la chaine s'est arretee avant le cliquet"

    merge_base = sandbox.fork_point if expected_base == "fork_point" else sandbox.event_base
    assert values["steps.merge_base.outputs.sha"] == merge_base
    assert api.requests == [
        (
            "/repos/o/r/compare/%s...%s" % (sandbox.event_base, sandbox.heads[pr_number]),
            "Bearer fake-token",
        )
    ], api.requests
    # Seul le commit de la base de fusion est recupere : l'autre candidat
    # (la pointe de la base, ou le point d'embranchement) n'est pas dans le
    # checkout -- le cliquet n'a pas pu le lire.
    checkout = Path(values["steps.checkout.outputs.path"])
    other = sandbox.event_base if expected_base == "fork_point" else sandbox.fork_point
    assert _has_commit(checkout, merge_base), "la base de fusion n'a pas ete recuperee"
    assert not _has_commit(checkout, other), "un commit qui n'est pas la base de fusion a ete recupere"


def test_bout_en_bout_la_base_de_l_evenement_reproduit_le_faux_rouge(
    bash, tmp_path, fake_api_factory, sandbox
) -> None:
    """CONTROLE NEGATIF de bout en bout : le scenario discrimine.

    La MEME PR en retard, jaugee contre la base de l'evenement -- l'etat
    d'avant #32232 --, rougit d'un delta qui est le renommage de `main`. Sans
    ce temoin, un bac a sable ou les deux bases donnent le meme verdict ne
    prouverait rien.
    """
    api = fake_api_factory(
        {"%s...%s" % (sandbox.event_base, sandbox.heads[1]): sandbox.merge_base(1)}
    )
    rules = '[url "%s"]\n\tinsteadOf = https://github.com/o/r.git\n' % sandbox.origin.as_posix()
    env = _isolated_git_env(tmp_path, rules)
    runner_temp = tmp_path / "rt"
    runner_temp.mkdir()
    env["RUNNER_TEMP"] = runner_temp.as_posix()
    env["GITHUB_REPOSITORY"] = "o/r"
    checkout, resolve, fetch, ratchet = _chain_steps()
    values = _github_context(api.url, 1, sandbox.event_base)
    first = _run_steps(bash, tmp_path, [checkout, resolve], values, env)
    assert [r.returncode for r in first] == [0, 0], [r.stderr[-600:] for r in first]
    assert values["steps.merge_base.outputs.sha"] == sandbox.fork_point
    # L'etat d'avant : la base de l'evenement prend la place de la base de fusion.
    values["steps.merge_base.outputs.sha"] = sandbox.event_base
    last = _run_steps(bash, tmp_path, [fetch, ratchet], values, env)[-1]
    assert last.returncode == 1, last.stdout + last.stderr
    assert "Canon strict hors-canon: base=0 tete=1 delta=+1" in last.stdout, last.stdout
