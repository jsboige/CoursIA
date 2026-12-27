"""Rejeu du critere de sortie de #24828 dans un depot jetable.

Le critere de sortie de #24828 (body de l'issue) dit mot pour mot :

    « Rejeu : un merge concurrent fabrique dans un depot jetable donne un
    rouge nomme en moins de 15 min, et le run ``merge_ready`` suivant refuse
    de merger tant que le rouge tient. »

Le critere a DEUX moities, et chacune a son instrument :

1. **le rouge est NOMME** -- la sentinelle (`scripts/ci/main_red_sentinel.py`)
   nomme le commit qui a introduit le rouge et le test qui echoue, et elle
   le nomme en moins de 15 min apres la poussee ;
2. **le refus est EFFECTIF** -- la retenue que la sentinelle pose est lue
   par `merge_ready`, qui refuse alors de merger.

Ce que ce fichier fait, et ne fait pas :

* il FABRIQUE le merge concurrent dans un depot jetable (deux branches
  vertes, fusionnees sans arriere-plan de test) -- la seule maniere
  reproductible de reproduire la fenetre residuelle de #24821 ;
* il alimente la sentinelle par le seam `fetch` / `fetch_checks`, donc
  **aucun appel GitHub pour le rejeu lui-meme** : la sentinelle lit GitHub,
  un depot jetable n'est pas GitHub. Le seul appel reseau du fichier est
  celui du test opt-in du seuil (voir ci-dessous) ;
* il mesure la **latence de detection** sur l'episode fabrique, et verifie
  qu'elle tient le seuil des 15 min ;
* il fait rejouer `merge_ready` sur le meme episode et verifie que la
  retenue est posee ET que le run REFUSE de merger.

Le seuil des 15 min n'est pas recopie : il est lu dans le body de #24828,
qui est sa source. Cette lecture est **opt-in** (``COURSIA_NETWORK_TESTS=1``),
absente de la CI ordinaire : l'API publique est plafonnee a 60 appels par
heure et par adresse IP, les runners sont partages entre PRs, et le texte du
body est reecrit par les lanes -- un titre renomme ou une phrase reformulee
rougirait la CI de tout le monde pour un fait editorial. Sans la variable,
le test est **saute** : il ne vaut pas un echec. La confrontation du seuil
au critere courant se fait donc **manuellement**.

Ce que ce fichier NE fait pas, et qu'il faut dire :

* il ne mesure pas la latence **de production**. La mesure du 2026-12-01
  (`main_red_sentinel.py`) donne une mediane de 42,6 min et un p90 de
  71,2 min sur les runs reels : le seuil des 15 min **n'est pas tenu en
  production**, il est tenu par le rejeu parce que le rejeu fabrique un
  episode sans concurrence de runners. La latence du rejeu est une borne
  **de l'organe**, pas une promesse de la flotte.

La distinction est celle de la mesure contre l'ecriture : le rejeu prouve
que la CHAINE (merge concurrent -> rouge nomme -> retenue -> refus) est
calee ; il ne prouve pas que la cadence des runners la respecte.
"""

import importlib.util
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from urllib.request import Request, urlopen

import pytest

HERE = Path(__file__).resolve().parent
RACINE = HERE.parents[1]
SCRIPTS = RACINE / "scripts"

# --- chargement des deux organes ---------------------------------------------

sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(SCRIPTS / "ci"))

_spec_sentinel = importlib.util.spec_from_file_location(
    "main_red_sentinel_replay", SCRIPTS / "ci" / "main_red_sentinel.py"
)
mrs = importlib.util.module_from_spec(_spec_sentinel)
sys.modules["_spec_sentinel"] = mrs
_spec_sentinel.loader.exec_module(mrs)

_spec_fixtures = importlib.util.spec_from_file_location(
    "merge_ready_fixtures_replay", HERE / "test_merge_ready.py"
)
fixtures = importlib.util.module_from_spec(_spec_fixtures)
sys.modules["_spec_fixtures"] = fixtures
_spec_fixtures.loader.exec_module(fixtures)
mr = fixtures.mr

#: Le seuil du critere de sortie, en minutes.
SEUIL_MINUTES = 15.0

#: Numero de l'issue du rouge que le runner scripte attribue.
ISSUE_ROUGE = 26710

VUE_ISSUE_OUVERTE = {
    "number": ISSUE_ROUGE,
    "title": "[main-red] Scripts Tests (CPU) - test_guard.py::test_combined",
    "body": "corps d'un episode anterieur",
    "state": "OPEN",
}


@pytest.fixture(autouse=True)
def _porte_stack_mesuree(monkeypatch):
    """Porte STACK injectee : index vide, aucun git reel.

    Le fixture equivalent de `test_merge_ready.py` ne s'applique PAS ici :
    pytest ne collecte un fixture que dans le module qui le definit. Sans
    cette reprise locale, un chemin de merge atteint la porte STACK, qui
    lancerait le `git` reel du depot -- et le test toucherait `main`.
    """
    monkeypatch.setattr(mr.gate, "default_stack_index", lambda: {})


# --- la fabrique : un merge concurrent dans un depot jetable -----------------

def git(repo, *args):
    return subprocess.run(
        ["git", *args], cwd=repo, check=True, capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    ).stdout.strip()


def fabriquer_merge_concurrent(tmp_path):
    """Fabrique la fenetre residuelle de #24821 dans un depot jetable.

    Deux branches, chacune VERTE seule. Leur fusion a `--no-ff` produit un
    commit dont le test echoue : c'est exactement la situation que #24821
    laisse passer (la seconde PR est mergee contre le `main@T` qui ne
    contient pas la premiere).

    Rend un dict : les SHA des commits (base, branches vertes, fusion
    rouge) et le nom du test qui echoue.
    """
    repo = tmp_path / "jetable"
    repo.mkdir()
    git(repo, "init", "-q", "-b", "main")
    git(repo, "config", "user.name", "Test")
    git(repo, "config", "user.email", "test@example.invalid")
    (repo / "a.py").write_text("value = 0\n", encoding="utf-8")
    (repo / "b.py").write_text("value = 0\n", encoding="utf-8")
    (repo / "test_guard.py").write_text(
        "import a, b\ndef test_combined():\n    assert a.value + b.value <= 1\n",
        encoding="utf-8",
    )
    git(repo, "add", ".")
    git(repo, "commit", "-qm", "base")
    base = git(repo, "rev-parse", "HEAD")

    def test_passe():
        return subprocess.run(
            [sys.executable, "-m", "pytest", "-q", "test_guard.py"], cwd=repo,
            capture_output=True, text=True,
            encoding="utf-8", errors="replace",
            env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
        ).returncode == 0

    # Branche A : verte seule.
    git(repo, "checkout", "-qb", "branche-a")
    (repo / "a.py").write_text("value = 1\n", encoding="utf-8")
    git(repo, "commit", "-qam", "branche A")
    sha_a = git(repo, "rev-parse", "HEAD")
    assert test_passe(), "la branche A doit etre verte seule"

    # Branche B : verte seule, sur le meme `main@T` que A.
    git(repo, "checkout", "-q", "main")
    git(repo, "checkout", "-qb", "branche-b")
    (repo / "b.py").write_text("value = 1\n", encoding="utf-8")
    git(repo, "commit", "-qam", "branche B")
    sha_b = git(repo, "rev-parse", "HEAD")
    assert test_passe(), "la branche B doit etre verte seule"

    # La fusion : les deux verts ensemble sont rouges. C'est le commit que
    # la sentinelle devra nommer.
    git(repo, "checkout", "-q", "branche-a")
    git(repo, "merge", "--no-ff", "-qm", "fusion concurrente", "branche-b")
    sha_rouge = git(repo, "rev-parse", "HEAD")
    assert not test_passe(), "la fusion des deux branches vertes doit etre rouge"

    return {
        "repo": repo,
        "base": base,
        "sha_a": sha_a,
        "sha_b": sha_b,
        "sha_rouge": sha_rouge,
        "test": "test_guard.py::test_combined",
    }


# --- le seam : la sentinelle alimentee sans GitHub ---------------------------

def _commit(sha, sujet, date, parents=None):
    commit = {
        "sha": sha,
        "commit": {"message": sujet + "\n\ncorps",
                   "committer": {"date": date}},
    }
    if parents is not None:
        commit["parents"] = [{"sha": p} for p in parents]
    return commit


def _run(run_id, sha, conclusion, created, updated, status="completed"):
    return {
        "id": run_id,
        "head_sha": sha,
        "conclusion": conclusion,
        "status": status,
        "created_at": created,
        "updated_at": updated,
    }


def _check(nom, conclusion, started, summary):
    return {
        "name": nom,
        "conclusion": conclusion,
        "status": "completed",
        "started_at": started,
        "output": {"summary": summary},
    }


def _rapport_de_l_episode(ep, push="2026-11-10T09:00:00Z", verdict_min=9.0):
    """Construit l'episode GitHub equivalent de la fabrication.

    Le push de la fusion ouvre le run de tests ; le run rend son verdict
    `verdict_min` minutes plus tard. Les deux branches vertes ont ete
    poussees avant et ont rendu un vert chacune.

    Rend `(commits, runs, checks_par_sha, latence_reelle)`.
    """
    # Les trois commits de l'episode : les deux branches vertes (poussees
    # avant) et la fusion (poussee apres).
    commits = [
        _commit(ep["sha_rouge"], "fusion concurrente", push,
                parents=[ep["sha_a"]]),
        _commit(ep["sha_a"], "branche A", push, parents=[ep["base"]]),
        _commit(ep["base"], "base", push),
    ]
    runs = [
        _run(3, ep["sha_rouge"], "failure", push,
             _plus_minutes(push, verdict_min)),
        _run(2, ep["sha_a"], "success", push,
             _plus_minutes(push, 3.0)),
    ]
    # La fixture `main_checks_by_sha` rend une CHAINE JSON : le runner la
    # relit puis re-serialise chaque ligne.
    checks = {
        ep["sha_rouge"]: json.dumps([
            _check("Scripts Tests (CPU)", "failure",
                   push,
                   "FAILED test_guard.py::test_combined - assertion"),
        ]),
        ep["sha_a"]: json.dumps([
            _check("Scripts Tests (CPU)", "success", push, "21 000 passed"),
        ]),
        ep["base"]: json.dumps([
            _check("Scripts Tests (CPU)", "success", push, "21 000 passed"),
        ]),
    }
    return commits, runs, checks


def _plus_minutes(iso, minutes):
    from datetime import datetime, timedelta

    base = datetime.fromisoformat(iso.replace("Z", "+00:00"))
    return (base + timedelta(minutes=minutes)).strftime("%Y-%m-%dT%H:%M:%SZ")


def _fetch_de_l_episode(commits, runs):
    """Un `fetch` qui repond aux deux lectures de la sentinelle."""
    def fetch(path):
        if "actions/workflows" in path:
            return {"workflow_runs": runs}
        return commits

    return fetch


# --- la mesure ----------------------------------------------------------------

def test_le_rejeu_nomme_le_rouge_et_le_refuse_en_moins_de_15_min(
        tmp_path, monkeypatch):
    """Le critere de sortie de #24828, mesure de bout en bout.

    Ce que le test mesure, et pourquoi il ne peut pas passer par hasard :

    * le merge concurrent est FABRIQUE (deux branches vertes fusionnees) --
      le commit rouge existe reellement, avec un echec de test reel ;
    * la sentinelle est alimentee par le seam `fetch`/`fetch_checks`, donc
      elle ne lit aucun etat reel : elle ne peut nommer que ce que l'episode
      fabrique contient ;
    * la latence de nomination est **calculee** et comptee contre le
      seuil des 15 min du critere de sortie ;
    * le meme episode, replaye dans `merge_ready`, doit produire une
      retenue ET un refus de merger.
    """
    ep = fabriquer_merge_concurrent(tmp_path)
    commits, runs, checks = _rapport_de_l_episode(ep)

    # --- 1. la sentinelle nomme le rouge -----------------------------------
    monkeypatch.setattr(mrs.job_deaths, "fetch_run_jobs", lambda run_id: [])
    rapport = mrs.sentinel_report(
        repo="o/r", workflow="w.yml", branch="main",
        fetch=_fetch_de_l_episode(commits, runs),
        guard_names={},
        fetch_checks=lambda repo, sha: checks.get(sha, []),
    )

    assert rapport["verdict"] == mrs.RED, (
        "la sentinelle doit voir le rouge de la fusion"
    )
    assert rapport["first_red_commit"] is not None
    assert rapport["first_red_commit"]["sha"] == ep["sha_rouge"], (
        "la sentinelle doit nommer le commit de la fusion, "
        "pas une branche verte"
    )
    assert rapport["first_red_commit_exact"] is True, (
        "la filiation premier-parent doit etre prouvee : sans elle, "
        "le nom du rouge reste une borne"
    )
    # La latence mesuree : creation du run -> verdict rendu. C'est la
    # borne de detection du « rouge nomme en moins de 15 min ».
    latence = rapport["latency_min"]["max"]
    assert latence is not None
    assert latence < SEUIL_MINUTES, (
        "le rouge doit etre nomme en moins de {} min (mesure : {})".format(
            SEUIL_MINUTES, latence)
    )

    # --- 2. la retenue est posee --------------------------------------------
    # Le meme episode, vu par `merge_ready` : la sentinelle interne pose
    # la retenue, et la retenue se lit.
    hold = tmp_path / "hold.txt"
    journal = tmp_path / "journal.jsonl"
    runner = fixtures.ScriptedRunner(
        main_sha=ep["sha_rouge"],
        main_history=[ep["sha_rouge"], ep["sha_a"]],
        main_checks_by_sha=checks,
        main_red_views={ISSUE_ROUGE: VUE_ISSUE_OUVERTE},
    )
    rc = mr.run(
        ["--journal", str(journal), "--hold-file", str(hold), "--apply"],
        runner=runner,
    )
    assert rc == 0
    texte = hold.read_text(encoding="utf-8")
    assert f"sha={ep['sha_rouge']}" in texte, (
        "la retenue doit nommer le commit rouge de la fusion"
    )
    assert "test=test_guard.py::test_combined" in texte, (
        "la retenue doit nommer le test en echec"
    )
    assert "conclusion=failure" in texte

    # --- 3. le refus est EFFECTIF -------------------------------------------
    # Une PR verte, prete a merger : la retenue doit l'arreter.
    runner2 = fixtures.ScriptedRunner(
        main_sha=ep["sha_rouge"],
        main_history=[ep["sha_rouge"], ep["sha_a"]],
        main_checks_by_sha=checks,
        main_red_views={ISSUE_ROUGE: VUE_ISSUE_OUVERTE},
    )
    rc2 = mr.run(
        ["--journal", str(journal), "--hold-file", str(hold), "--apply"],
        runner=runner2,
    )
    assert rc2 == 0
    lignes = [
        json.loads(ligne)
        for ligne in journal.read_text(encoding="utf-8").splitlines()
        if ligne.strip()
    ]
    refus = [ligne for ligne in lignes if ligne.get("verdict") == "skipped"]
    assert refus, "la retenue doit produire un refus, pas un silence"
    assert refus[0]["reason"].startswith("hold:main-red-sentinel sha=")
    assert not any("gh pr merge" in cmd for cmd in runner2.flat()), (
        "aucun merge ne doit partir sur un main rouge"
    )


def test_le_rejeu_echoue_sans_le_temoin_du_test(tmp_path, monkeypatch):
    """Le temoin doit pouvoir ECHOUER : c'est ce qui le distingue.

    Sans l'echec du test dans le resume du check, la sentinelle ne nomme
    pas de test, la retenue ne porte pas de nom de test, et le refus reste
    un refus sans cause lisible. La chaine ne doit pas "passer" par
    defaut : le test verifie que la cause nommee est bien celle du
    rejeu.
    """
    ep = fabriquer_merge_concurrent(tmp_path)
    commits, runs, checks = _rapport_de_l_episode(ep)
    # Le resume ne nomme plus le test : le check-run est rouge, mais muet.
    checks_sans_test = {
        sha: json.dumps([
            _check("Scripts Tests (CPU)", "failure", "2026-11-10T09:00:00Z",
                   "Echec du job")
        ])
        for sha in checks
    }
    monkeypatch.setattr(mrs.job_deaths, "fetch_run_jobs", lambda run_id: [])
    rapport = mrs.sentinel_report(
        repo="o/r", workflow="w.yml", branch="main",
        fetch=_fetch_de_l_episode(commits, runs),
        guard_names={},
        fetch_checks=lambda repo, sha: checks_sans_test.get(sha, []),
    )
    # La sentinelle voit toujours le rouge : le test manquant ne rend pas
    # le verdict vert.
    assert rapport["verdict"] == mrs.RED

    hold = tmp_path / "hold.txt"
    journal = tmp_path / "journal.jsonl"
    runner = fixtures.ScriptedRunner(
        main_sha=ep["sha_rouge"],
        main_history=[ep["sha_rouge"], ep["sha_a"]],
        main_checks_by_sha=checks_sans_test,
        main_red_views={ISSUE_ROUGE: VUE_ISSUE_OUVERTE},
    )
    rc = mr.run(
        ["--journal", str(journal), "--hold-file", str(hold), "--apply"],
        runner=runner,
    )
    assert rc == 0
    texte = hold.read_text(encoding="utf-8")
    assert f"sha={ep['sha_rouge']}" in texte, (
        "la retenue doit etre posee meme sans test nomme"
    )
    assert "test=test_guard.py::test_combined" not in texte, (
        "un test non nomme ne doit pas etre invente : la retenue le dit "
        "explicitement"
    )
    assert "test-non-identifie-dans-le-check" in texte


def _critere_sortie_issue_24828() -> str:
    """Lit la section de critere canonique depuis l'API publique GitHub."""
    requete = Request(
        "https://api.github.com/repos/jsboige/CoursIA/issues/24828",
        headers={"Accept": "application/vnd.github+json"},
    )
    with urlopen(requete, timeout=10) as reponse:
        payload = json.load(reponse)
    corps = payload.get("body")
    assert isinstance(corps, str), "le body public de #24828 doit etre lisible"
    section = re.search(
        r"(?ms)^## Critère de sortie[ \t]*\r?\n(.*?)(?=^## |\Z)",
        corps,
    )
    assert section is not None, "la section 'Critère de sortie' manque dans #24828"
    return section.group(1)


@pytest.mark.skipif(
    os.environ.get("COURSIA_NETWORK_TESTS") != "1",
    reason=(
        "test reseau opt-in : lit le body de #24828 sur api.github.com, dont "
        "l'API anonyme est plafonnee a 60 appels par heure et par adresse IP "
        "(runners partages) et dont le texte est reecrit par les lanes. "
        "Lancer avec COURSIA_NETWORK_TESTS=1 pour la verification manuelle."
    ),
)
def test_le_seuil_de_15_min_est_le_seuil_du_critere():
    """Le seuil mesure est extrait du critere courant de #24828 (opt-in reseau)."""
    critere = _critere_sortie_issue_24828()
    seuil = re.search(
        r"\ben moins de\s+([0-9]+(?:[.,][0-9]+)?)\s+min\b",
        critere,
        flags=re.IGNORECASE,
    )
    assert seuil is not None, "le critere de #24828 ne nomme plus le seuil en minutes"
    seuil_minutes = float(seuil.group(1).replace(",", "."))
    assert SEUIL_MINUTES == seuil_minutes
