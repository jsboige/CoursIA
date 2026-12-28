#!/usr/bin/env python3
"""Tests de scan_derived_page_conflicts.py -- instrument du critère de mort de #30822.

Hermétiques : un dépôt nu joue ``origin``, un clone de travail lit les objets,
un second clone dépose les têtes de PR ; aucun accès réseau, et ``gh`` est
remplacé par un runner qui sert des lignes en conserve. Git, lui, s'exécute
réellement : le sens de ``merge-tree`` (conflit textuel, renommage suivi ou
non) est ce que l'instrument mesure, il ne se simule pas.

Le contrôle positif porte sur ce qui ferait mentir un scan de conflits : une
tête absente, une base illisible, une liste vide ou tronquée, un serveur en
conflit là où le scan local n'en trouve pas -- chacun doit empêcher le
verdict CLEAN. La base mesuree est celle que ``origin`` sert au moment du
scan, jamais une ref locale qui aurait vieilli.

Le binaire, lui, change d'une machine a l'autre : ``merge-tree`` n'honore
``-X no-renames`` qu'a partir de git 2.50.0. Les tests de la mesure declarent
donc un git qui l'honore (``un_git_qui_honore_loption``) ; la porte de version
et le renommage ont leurs tests dans
``test_scan_derived_page_conflicts_git_version.py``.
"""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import scan_derived_page_conflicts as scan  # noqa: E402

GIT = shutil.which("git")
needs_git = pytest.mark.skipif(GIT is None, reason="git absent de la machine")

WATCHED = scan.WATCHED_AGGREGATES[0]
OTHER = "other.txt"
#: Quatre lignes : assez pour qu'un renommage qui n'en ajoute qu'une soit reconnu par git.
BASE_SURVEILLE = "ligne 1\nligne 2\nligne 3\nligne 4\n"
OPTIONS = (
    "-c", "user.name=test", "-c", "user.email=test@example.invalid",
    "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false",
)
TREE = "2c3065cb153f791a5f5512a0cefd91b2ebb48af3"
#: La vraie fonction d'execution : le faux runner l'appelle meme une fois qu'il la remplace.
EXECUTE = scan.run_subprocess


def git(cwd: Path, *args: str) -> str:
    proc = subprocess.run(
        [GIT, *OPTIONS, "-C", str(cwd), *args], capture_output=True, text=True,
        encoding="utf-8", errors="replace")
    assert proc.returncode == 0, proc.stderr
    return proc.stdout.strip()


def write(cwd: Path, rel: str, text: str) -> None:
    path = cwd / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def commit(cwd: Path, message: str) -> str:
    git(cwd, "add", "-A")
    git(cwd, "commit", "--quiet", "-m", message)
    return git(cwd, "rev-parse", "HEAD")


def refs(cwd: Path) -> list[str]:
    return git(cwd, "for-each-ref", "--format=%(refname)").splitlines()


def row(number: int, sha: str, base: str = "main", **extra) -> dict:
    entry = {"number": number, "headRefOid": sha, "isDraft": False, "baseRefName": base}
    entry.update(extra)
    return entry


@pytest.fixture(scope="module")
def _gabarit(tmp_path_factory) -> tuple[Path, str]:
    """Le dépôt de base, construit UNE fois pour le module.

    Le dépôt d'origine n'a pas besoin d'être reconstruit pour chaque test :
    seul son **clone** l'est, parce que les tests le deposent (les têtes de
    PR qu'ils publient vivent dans `origin`). Construit a chaque test, le
    gabarit payait 8 appels git par test — mesuré a 1,28 s de setup, soit
    44,9 s pour les 35 tests du fichier (#25510 : ce qui se paie
    plusieurs fois).

    Le commit de base garde son contenu, donc son arbre : la constante
    `TREE` du fichier reste la meme.
    """
    base = tmp_path_factory.mktemp("gabarit")
    seed = base / "seed"
    git(base, "init", "--quiet", "-b", "main", str(seed))
    write(seed, WATCHED, BASE_SURVEILLE)
    write(seed, OTHER, "autre de base\n")
    sha = commit(seed, "c0")
    return seed, sha


@pytest.fixture()
def depot(tmp_path: Path, _gabarit: tuple[Path, str]) -> dict:
    """origin (nu), work (clone qui mesure), peer (clone qui dépose les têtes de PR).

    `origin` est un **clone nu du gabarit** : il n'est donc jamais partage
    entre deux tests — les têtes de PR qu'ils y deposent restent les
    leurs. Seul le gabarit (le commit de base) est construit une fois.
    """
    seed, base = _gabarit
    origin = tmp_path / "origin.git"
    git(tmp_path, "clone", "--quiet", "--bare", str(seed), str(origin))
    work = tmp_path / "work"
    git(tmp_path, "clone", "--quiet", str(origin), str(work))
    peer = tmp_path / "peer"
    git(tmp_path, "clone", "--quiet", str(origin), str(peer))
    return {"origin": origin, "work": work, "peer": peer, "base": base, "rows": []}


def pull_request(depot: dict, number: int, parent: str, changes: dict | None = None,
                 rename: tuple[str, str] | None = None, base: str = "main", **extra) -> str:
    """Dépose dans origin une tête de PR, publiée sous ``refs/pull/<N>/head``."""
    peer = depot["peer"]
    git(peer, "fetch", "--quiet", "origin")
    git(peer, "checkout", "--quiet", "-B", f"pr{number}", parent)
    if rename:
        git(peer, "mv", rename[0], rename[1])
    for rel, text in (changes or {}).items():
        write(peer, rel, text)
    sha = commit(peer, f"pr{number}")
    git(peer, "push", "--quiet", "origin", f"{sha}:refs/pull/{number}/head")
    depot["rows"].append(row(number, sha, base, **extra))
    return sha


def branch_head(depot: dict, name: str, parent: str, changes: dict) -> str:
    """Branche ``name`` déposée dans origin : la base déclarée d'une PR empilée."""
    peer = depot["peer"]
    git(peer, "fetch", "--quiet", "origin")
    git(peer, "checkout", "--quiet", "-B", name, parent)
    for rel, text in changes.items():
        write(peer, rel, text)
    sha = commit(peer, name)
    git(peer, "push", "--quiet", "origin", f"{sha}:refs/heads/{name}")
    return sha


def advance_main(depot: dict, changes: dict, rename: tuple[str, str] | None = None) -> str:
    work = depot["work"]
    git(work, "checkout", "--quiet", "main")
    if rename:
        git(work, "mv", rename[0], rename[1])
    for rel, text in changes.items():
        write(work, rel, text)
    sha = commit(work, "main avance")
    git(work, "push", "--quiet", "origin", "main")
    return sha


def scenario_conflits(depot: dict) -> None:
    """PR 1 : conflit sur le fichier surveillé ; PR 2 : sur un autre fichier ; PR 3 : propre."""
    pull_request(depot, 1, depot["base"], {WATCHED: "côté pr\n"})
    pull_request(depot, 2, depot["base"], {OTHER: "côté pr\n"})
    pull_request(depot, 3, depot["base"], {"neuf.txt": "nouveau fichier\n"})
    advance_main(depot, {WATCHED: "côté main\n", OTHER: "côté main\n"})


def scenario_hors_agregat(depot: dict) -> None:
    """PR 2 en conflit sur un fichier qui n'est pas surveillé ; rien d'autre."""
    pull_request(depot, 2, depot["base"], {OTHER: "côté pr\n"})
    advance_main(depot, {OTHER: "côté main\n"})


def scenario_empilee(depot: dict) -> None:
    """PR 5 empilée sur ``feature/x``, dont la pile touche le fichier surveillé."""
    pile = branch_head(depot, "feature/x", depot["base"], {WATCHED: "côté pile\n"})
    pull_request(depot, 5, pile, {"neuf.txt": "nouveau fichier\n"}, base="feature/x")
    advance_main(depot, {WATCHED: "côté main\n"})


def scenario_renommage(depot: dict) -> None:
    """PR 6 modifie le fichier surveillé ; ``main`` le renomme et l'allonge.

    Sans suivi des renommages : conflit modification/suppression sur le fichier
    surveillé. Avec : git rapporte le conflit au nouveau chemin, hors agrégats.
    """
    pull_request(depot, 6, depot["base"], {WATCHED: "côté pr\n"})
    advance_main(depot, {"deplace.md": BASE_SURVEILLE + "ligne 5\n"},
                 rename=(WATCHED, "deplace.md"))


def scenario_serveur_en_conflit(depot: dict) -> None:
    """PR 3 propre pour git, que GitHub déclare en conflit."""
    pull_request(depot, 3, depot["base"], {"neuf.txt": "x\n"}, mergeable="CONFLICTING")


def scenario_sans_conflit_surveille(depot: dict) -> None:
    scenario_conflits(depot)
    depot["rows"] = depot["rows"][1:]


#: Scénarios nommés : chacun donne au scan par défaut un verdict connu, quel que soit le git.
SCENARIOS: dict[str, Callable[[dict], None]] = {
    "conflits": scenario_conflits,
    "hors_agregat": scenario_hors_agregat,
    "empilee": scenario_empilee,
    "serveur": scenario_serveur_en_conflit,
    "sans_conflit_surveille": scenario_sans_conflit_surveille,
}


class Scripted:
    """Un seul appel, une seule réponse en conserve."""

    def __init__(self, rc: int, stdout: str) -> None:
        self.rc, self.stdout, self.cmd = rc, stdout, None

    def __call__(self, cmd, timeout=None) -> tuple[int, str, str]:
        self.cmd = tuple(cmd)
        return self.rc, self.stdout, ""


class FakeGh:
    """`gh` sert des lignes en conserve ; git s'exécute réellement ; tout est journalisé."""

    def __init__(self, rows: list[dict], gh_rc: int = 0) -> None:
        self.rows, self.gh_rc, self.commands = rows, gh_rc, []

    def __call__(self, cmd, timeout=None) -> tuple[int, str, str]:
        argv = tuple(str(part) for part in cmd)
        self.commands.append(argv)
        if argv[0] == "gh":
            if self.gh_rc != 0:
                return self.gh_rc, "", "gh: HTTP 502"
            # comme le vrai gh : au plus ``--limit`` lignes
            limit = int(argv[argv.index("--limit") + 1])
            return 0, json.dumps(self.rows[:limit]), ""
        return EXECUTE(argv, timeout=timeout)

    def gh_calls(self) -> list[tuple[str, ...]]:
        return [c for c in self.commands if c[0] == "gh"]

    def git_calls(self, *words: str) -> list[tuple[str, ...]]:
        return [c for c in self.commands if c[0] == "git" and all(w in c for w in words)]

    def pull_fetches(self) -> list[int]:
        """Nombre de refspecs ``refs/pull/`` de chaque appel ``git fetch`` en ordre."""
        comptages = (sum(1 for part in c if part.startswith("+refs/pull/"))
                     for c in self.git_calls("fetch"))
        return [n for n in comptages if n]


def measure(depot: dict, rows: list[dict] | None = None, **kwargs):
    runner = FakeGh(depot["rows"] if rows is None else rows)
    return scan.collect(runner, depot["work"], **kwargs), runner


class GhHorsListe(FakeGh):
    """`gh` répond à une demande de liste par un objet JSON : aucune ligne à mesurer."""

    def __call__(self, cmd, timeout=None) -> tuple[int, str, str]:
        self.commands.append(tuple(str(part) for part in cmd))
        return 0, '{"total": 0}', ""


class MergeTreeMuet(FakeGh):
    """Tout s'exécute réellement, sauf ``merge-tree`` : option refusée, git trop ancien."""

    def __call__(self, cmd, timeout=None) -> tuple[int, str, str]:
        argv = tuple(str(part) for part in cmd)
        if "merge-tree" in argv:
            self.commands.append(argv)
            return 129, "", "error: unknown option `write-tree'"
        return super().__call__(cmd, timeout=timeout)


def run_main(monkeypatch, depot: dict, *args: str, rows: list[dict] | None = None,
             gh_rc: int = 0) -> int:
    fake = FakeGh(depot["rows"] if rows is None else rows, gh_rc=gh_rc)
    monkeypatch.setattr(scan, "run_subprocess", fake)
    return scan.main(["--checkout", str(depot["work"]), "--quiet", *args])


def cli(monkeypatch, capsys, depot: dict, *args: str) -> tuple[int, dict, FakeGh]:
    """La commande entière en ``--json`` : code de sortie, mesure affichée, runner factice."""
    fake = FakeGh(depot["rows"])
    monkeypatch.setattr(scan, "run_subprocess", fake)
    code = scan.main(["--checkout", str(depot["work"]), "--quiet", "--json", *args])
    return code, json.loads(capsys.readouterr().out), fake


@pytest.fixture(autouse=True)
def un_git_qui_honore_loption(monkeypatch):
    """Chaque test de la mesure declare un git qui honore ``-X no-renames``.

    La porte de version de l'organe ne depend alors pas du git de la machine ; elle a
    ses propres tests (``test_scan_derived_page_conflicts_git_version.py``), qui
    declarent une autre version ou retablissent la lecture reelle.
    """
    monkeypatch.setattr(scan, "git_version", lambda runner, repo: scan.SEUIL_NO_RENAMES_HONORE)


# --- liste surveillée et lecture de merge-tree ---------------------------------


def test_la_liste_des_sept_agregats_est_celle_de_l_issue():
    assert scan.WATCHED_AGGREGATES == (
        "docs/reference/lean-material-map.md",
        "docs/reference/pyodide-eligibilite.md",
        "scripts/notebook_tools/live_read_registry.json",
        "scripts/tests/baseline_nb_nav_coverage.json",
        "scripts/notebook_tools/pedagogy_density_baseline.json",
        "_quarto.yml",
        "translations/symbolicai-lean/symbolicai-lean.csv",
    )


@pytest.mark.parametrize(("rc", "stdout", "attendu"), [
    (0, f"{TREE}\n", []),
    (1, f"{TREE}\na/b.md\nc.csv\n", ["a/b.md", "c.csv"]),
    (1, f"{TREE}\ndocs/café à boire.ipynb\n", ["docs/café à boire.ipynb"]),
    (1, f"{TREE}\n", None),
    (0, f"{TREE}\na/b.md\n", None),
    (128, f"{TREE}\na/b.md\n", None),
    (0, "", None),
    (0, "pas un arbre\n", None),
])
def test_sortie_de_merge_tree_est_lue_ou_declaree_illisible(rc, stdout, attendu):
    runner = Scripted(rc, stdout)
    assert scan.merge_tree_conflicts(runner, Path("."), "a" * 40, "b" * 40) == attendu


def test_merge_tree_est_joue_sans_suivi_des_renommages():
    runner = Scripted(0, f"{TREE}\n")
    scan.merge_tree_conflicts(runner, Path("depot"), "a" * 40, "b" * 40)
    cmd = runner.cmd
    assert cmd[:3] == ("git", "-c", "core.quotePath=false")
    for option in ("merge-tree", "--write-tree", "--name-only", "--no-messages"):
        assert option in cmd
    assert cmd[cmd.index("-X") + 1] == "no-renames"
    assert cmd[-2:] == ("a" * 40, "b" * 40)


def test_detect_renames_retire_loption():
    runner = Scripted(0, f"{TREE}\n")
    scan.merge_tree_conflicts(runner, Path("depot"), "a" * 40, "b" * 40, detect_renames=True)
    assert "-X" not in runner.cmd and "no-renames" not in runner.cmd


@pytest.mark.parametrize(("champs", "attendu"), [
    ({"mergeable": "CONFLICTING"}, "CONFLICT"),
    ({"mergeable": "MERGEABLE", "mergeStateStatus": "BLOCKED"}, "CLEAN"),
    ({"mergeable": None, "mergeStateStatus": "DIRTY"}, "CONFLICT"),
    ({"mergeable": None}, "UNKNOWN"),
    ({}, "UNKNOWN"),
])
def test_verdict_du_serveur_est_lu_seulement_sur_demande(champs, attendu):
    entree = row(7, "a" * 40, **champs)
    assert scan.row_to_pr(entree, server_state=True).server == attendu
    assert scan.row_to_pr(entree).server == "UNKNOWN"


def test_une_ligne_malformee_ne_fait_pas_croire_une_pr_valide():
    """Un numéro qui n'en est pas un ne se fond pas dans la liste : la PR sort sous ``#-1``."""
    pr = scan.row_to_pr(row("x", "", isDraft=True))
    assert (pr.number, pr.head, pr.is_draft) == (-1, "", True)


# --- le sens de la mesure, sur un vrai dépôt git --------------------------------


@needs_git
def test_conflit_sur_un_fichier_surveille_rend_un_rouge(depot):
    scenario_conflits(depot)
    report, _ = measure(depot)
    assert (report.verdict, report.exit_code) == ("CONFLICTS", 1)
    assert [r.pr.number for r in report.conflicting()] == [1]
    assert report.conflicting()[0].watched(scan.WATCHED_AGGREGATES) == [WATCHED]
    text = scan.render(report)
    assert f"{WATCHED} : #1" in text
    assert "Exit 1." in text


@needs_git
def test_un_conflit_hors_fichier_surveille_ne_compte_pas(depot):
    scenario_hors_agregat(depot)
    report, _ = measure(depot)
    assert (report.verdict, report.exit_code) == ("CLEAN", 0)
    assert [r.pr.number for r in report.other_only()] == [2]
    assert report.counts() == {
        "pr_total": 1, "conflict_watched": 0, "conflict_other_only": 1,
        "unreadable": 0, "clean": 0}


@needs_git
def test_pr_sans_conflit_est_propre(depot):
    pull_request(depot, 3, depot["base"], {"neuf.txt": "nouveau fichier\n"})
    advance_main(depot, {WATCHED: "côté main\n"})
    report, _ = measure(depot)
    assert (report.verdict, report.exit_code) == ("CLEAN", 0)
    assert report.counts()["clean"] == 1


@needs_git
def test_une_tete_introuvable_ne_rend_pas_illisibles_ses_voisines(depot):
    pull_request(depot, 3, depot["base"], {"neuf.txt": "nouveau fichier\n"})
    depot["rows"].append(row(4, "e" * 40))
    logs: list[str] = []
    report, runner = measure(depot, log=logs.append)
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert [r.pr.number for r in report.unreadable()] == [4]
    assert "absente du depot local apres fetch" in report.unreadable()[0].reason
    assert report.counts()["clean"] == 1
    assert any("echec de fetch : `git fetch` de la tête de #4" in m for m in logs)
    # le lot [3, 4] a echoue, puis chaque tête a ete rejouee seule
    assert runner.pull_fetches() == [2, 1, 1]


@needs_git
def test_head_invalide_est_illisible(depot):
    depot["rows"].append(row(8, "pas-un-sha"))
    report, _ = measure(depot)
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert "headRefOid absent ou invalide" in report.unreadable()[0].reason


@needs_git
def test_un_conflit_certain_l_emporte_sur_un_illisible(depot):
    scenario_conflits(depot)
    depot["rows"].append(row(4, "e" * 40))
    report, _ = measure(depot)
    assert (report.verdict, report.exit_code) == ("CONFLICTS", 1)
    assert [r.pr.number for r in report.unreadable()] == [4]
    assert report.counts() == {
        "pr_total": 4, "conflict_watched": 1, "conflict_other_only": 1,
        "unreadable": 1, "clean": 1}


@needs_git
def test_aucune_pr_lue_n_est_pas_un_vert(depot):
    report, _ = measure(depot, rows=[])
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert "0 PR ouverte(s)" in scan.render(report)


@needs_git
def test_une_liste_tronquee_par_le_plafond_n_est_pas_un_vert(depot):
    scenario_conflits(depot)
    report, _ = measure(depot, limit=3)
    assert report.truncated and (report.verdict, report.exit_code) == ("CONFLICTS", 1)
    depot["rows"] = [r for r in depot["rows"] if r["number"] != 1]
    report, runner = measure(depot, limit=2)
    assert report.truncated and (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    # le plafond demande est bien celui transmis a gh : un plafond plus grand que
    # le defaut doit elargir la lecture, sinon une liste coupee passerait pour complete
    _, large = measure(depot, limit=2000)
    (appel,) = large.gh_calls()
    assert appel[appel.index("--limit") + 1] == "2000"


@needs_git
def test_gh_en_echec_n_est_pas_un_vert(depot, monkeypatch):
    assert run_main(monkeypatch, depot, gh_rc=1) == 2
    with pytest.raises(scan.ScanError, match="gh pr list"):
        scan.collect(FakeGh([], gh_rc=1), depot["work"])


@needs_git
def test_gh_qui_ne_rend_pas_une_liste_n_est_pas_un_vert(depot):
    with pytest.raises(scan.ScanError):
        scan.collect(GhHorsListe([]), depot["work"])


@needs_git
def test_un_merge_tree_muet_est_illisible(depot):
    scenario_conflits(depot)
    report = scan.collect(MergeTreeMuet(depot["rows"]), depot["work"])
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert [r.pr.number for r in report.unreadable()] == [1, 2, 3]
    assert all("n'a pas rendu d'arbre" in r.reason for r in report.unreadable())


@needs_git
def test_base_illisible_n_est_pas_un_vert(depot, monkeypatch, capsys):
    pull_request(depot, 3, depot["base"], {"neuf.txt": "nouveau fichier\n"})
    code, payload, _ = cli(monkeypatch, capsys, depot, "--no-fetch", "--base", "origin/inconnue")
    assert (code, payload["verdict"]) == (2, "UNREADABLE")
    assert "origin/inconnue" in payload["error"]


def test_help_rend_zero_avec_une_description(capsys):
    with pytest.raises(SystemExit) as exc:
        scan.main(["--help"])
    assert exc.value.code == 0
    help_text = capsys.readouterr().out
    assert "merge-tree" in help_text and "Codes de sortie" in help_text


def test_main_passe_l_executeur_reel_au_scan(monkeypatch, capsys):
    """Le chemin par defaut du CLI, que les autres tests remplacent tous par un faux runner.

    Trouve par un vrai lancement de la commande : ``main`` y passait la fonction
    d'execution la ou les consommateurs appelaient ``runner.run``.
    """
    vu: dict = {}

    def faux_collect(runner, repo, **kwargs):
        vu["executeur"] = runner
        vu["une_commande"] = runner([sys.executable, "-c", "print('ok')"], timeout=60)
        raise scan.ScanError("arret avant toute lecture")

    monkeypatch.setattr(scan, "collect", faux_collect)
    assert scan.main(["--quiet"]) == 2
    assert vu["executeur"] is scan.run_subprocess
    assert vu["une_commande"] == (0, "ok\n", "")
    assert "Exit 2." in capsys.readouterr().out


@needs_git
def test_no_fetch_est_transmis_par_la_ligne_de_commande(depot, monkeypatch, capsys):
    pull_request(depot, 1, depot["base"], {"neuf.txt": "nouveau fichier\n"})
    code, _, fake = cli(monkeypatch, capsys, depot, "--no-fetch")
    assert code == 2
    assert fake.git_calls("fetch") == [] and fake.git_calls("ls-remote") == []


@needs_git
def test_repo_est_transmis_a_gh(depot, monkeypatch, capsys):
    code, _, fake = cli(monkeypatch, capsys, depot, "--repo", "exemple/depot", "--no-fetch")
    assert code == 2  # aucune PR lue n'est pas un vert
    (appel,) = fake.gh_calls()
    assert appel[appel.index("--repo") + 1] == "exemple/depot"


@needs_git
@pytest.mark.parametrize(("scenario", "option", "avec", "sans"), [
    ("conflits", ("--pr", "3"), 0, 1),
    ("conflits", ("--pr", "99"), 2, 1),
    ("hors_agregat", ("--watch", OTHER), 1, 0),
    ("empilee", ("--against", "declared"), 0, 1),
    ("serveur", ("--server-state",), 2, 0),
    ("sans_conflit_surveille", ("--limit", "2"), 2, 0),
])
def test_chaque_option_change_le_verdit_de_la_ligne_de_commande(
        depot, monkeypatch, scenario, option, avec, sans):
    """Une option que ``main`` ignorerait ne changerait rien : les tests de ``collect``
    seuls ne le verraient pas."""
    SCENARIOS[scenario](depot)
    assert run_main(monkeypatch, depot, *option) == avec
    assert run_main(monkeypatch, depot) == sans


@needs_git
def test_json_rend_la_mesure(depot, monkeypatch, capsys):
    scenario_conflits(depot)
    assert run_main(monkeypatch, depot, "--json") == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["verdict"] == "CONFLICTS"
    assert payload["watched"] == list(scan.WATCHED_AGGREGATES)
    assert payload["counts"]["conflict_watched"] == 1
    pr1 = [pr for pr in payload["prs"] if pr["pr"] == 1][0]
    assert pr1["status"] == "CONFLICT" and pr1["watched_conflicts"] == [WATCHED]
    assert pr1["other_conflicts"] == [] and pr1["measured_against"] == "origin/main"


@needs_git
def test_le_filtre_pr_borne_le_scan_et_une_inconnue_compte_illisible(depot):
    scenario_conflits(depot)
    report, _ = measure(depot, pr_filter=(3,))
    assert [r.pr.number for r in report.results] == [3]
    assert (report.verdict, report.exit_code) == ("CLEAN", 0)
    report, _ = measure(depot, pr_filter=(99,))
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert "non ouverte ou inconnue" in report.unreadable()[0].reason


@needs_git
def test_watch_remplace_la_liste_des_fichiers_surveilles(depot):
    scenario_hors_agregat(depot)
    report, _ = measure(depot, watched=(OTHER,))
    assert (report.verdict, report.exit_code) == ("CONFLICTS", 1)


@needs_git
def test_le_scan_n_ecrit_aucune_ref(depot):
    scenario_conflits(depot)
    avant = refs(depot["work"])
    report, _ = measure(depot)
    assert report.verdict == "CONFLICTS"
    assert refs(depot["work"]) == avant


@needs_git
def test_la_base_est_lue_sur_origin_meme_si_la_ref_locale_vieillit(depot):
    """`origin/main` du clone de travail est restee a c0 : la mesure suit le serveur."""
    pull_request(depot, 1, depot["base"], {WATCHED: "côté pr\n"})
    peer = depot["peer"]
    git(peer, "fetch", "--quiet", "origin")
    git(peer, "checkout", "--quiet", "-B", "main", depot["base"])
    write(peer, WATCHED, "côté main\n")
    loin = commit(peer, "main avance")
    git(peer, "push", "--quiet", "origin", "main")
    assert git(depot["work"], "rev-parse", "origin/main") == depot["base"]
    report, _ = measure(depot)
    assert (report.verdict, report.exit_code) == ("CONFLICTS", 1)
    assert report.base_sha == loin
    assert git(depot["work"], "rev-parse", "origin/main") == depot["base"]
    local, _ = measure(depot, fetch=False)
    assert (local.verdict, local.exit_code) == ("CLEAN", 0)
    assert local.base_sha == depot["base"]


@needs_git
def test_les_tetes_absentes_sont_rapatriees_par_lots(depot, monkeypatch):
    for number in range(1, 6):
        pull_request(depot, number, depot["base"], {f"neuf{number}.txt": "x\n"})
    monkeypatch.setattr(scan, "FETCH_BATCH", 2)
    report, runner = measure(depot)
    assert (report.verdict, report.exit_code) == ("CLEAN", 0)
    assert runner.pull_fetches() == [2, 2, 1]


@needs_git
def test_une_tete_deja_presente_n_est_pas_rapatriee(depot):
    sha = pull_request(depot, 1, depot["base"], {"neuf.txt": "nouveau fichier\n"})
    git(depot["work"], "fetch", "--quiet", "origin", "+refs/pull/1/head")
    assert sha in git(depot["work"], "rev-parse", "FETCH_HEAD")
    report, runner = measure(depot)
    assert (report.verdict, report.exit_code) == ("CLEAN", 0)
    assert runner.pull_fetches() == []


@needs_git
def test_no_fetch_ne_demande_rien_et_declare_illisible(depot):
    pull_request(depot, 1, depot["base"], {"neuf.txt": "nouveau fichier\n"})
    report, runner = measure(depot, fetch=False)
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert runner.git_calls("fetch") == []
    assert report.unreadable()[0].reason == "tete absente du depot local"


# --- PR empilée : contre main ou contre sa base déclarée -----------------------


@needs_git
def test_une_pr_empilee_herite_des_conflits_de_sa_pile_contre_main(depot):
    scenario_empilee(depot)
    avant = refs(depot["work"])
    contre_main, _ = measure(depot)
    assert (contre_main.verdict, contre_main.exit_code) == ("CONFLICTS", 1)
    assert contre_main.conflicting()[0].watched(scan.WATCHED_AGGREGATES) == [WATCHED]
    assert "empilee (base declaree feature/x)" in scan.render(contre_main)
    contre_base, _ = measure(depot, against="declared")
    assert (contre_base.verdict, contre_base.exit_code) == ("CLEAN", 0)
    assert contre_base.results[0].base_ref == "origin/feature/x"
    assert "empilee" not in scan.render(contre_base)
    # la base declaree a ete rapatriee sans laisser de ref de suivi derriere elle
    assert refs(depot["work"]) == avant


@needs_git
def test_base_declaree_illisible_est_illisible(depot):
    pull_request(depot, 5, depot["base"], {"neuf.txt": "x\n"}, base="feature/absente")
    report, _ = measure(depot, against="declared")
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert "base declaree `feature/absente` illisible sur origin" in report.unreadable()[0].reason


# --- confrontation au verdict du serveur ---------------------------------------


@needs_git
def test_serveur_en_conflit_la_ou_le_scan_est_propre_rend_illisible(depot):
    scenario_serveur_en_conflit(depot)
    report, avec = measure(depot, server_state=True)
    assert (report.verdict, report.exit_code) == ("UNREADABLE", 2)
    assert "ecart avec le serveur" in report.unreadable()[0].reason
    sans, sans_etat = measure(depot)
    assert (sans.verdict, sans.exit_code) == ("CLEAN", 0)
    # les champs du serveur ne sont demandes a gh que sous --server-state
    demandes_avec = avec.gh_calls()[0][-1].split(",")
    demandes_sans = sans_etat.gh_calls()[0][-1].split(",")
    assert demandes_avec[-2:] == ["mergeable", "mergeStateStatus"]
    assert "mergeable" not in demandes_sans


@needs_git
def test_serveur_propre_la_ou_le_scan_voit_un_conflit_est_une_note(depot):
    scenario_conflits(depot)
    depot["rows"][0].update(mergeable="MERGEABLE", mergeStateStatus="CLEAN")
    report, _ = measure(depot, server_state=True)
    assert (report.verdict, report.exit_code) == ("CONFLICTS", 1)
    assert any("GitHub declare #1 fusionnable" in note for note in report.notes)


@needs_git
def test_une_pr_empilee_n_est_pas_comparee_au_serveur_contre_main(depot):
    scenario_empilee(depot)
    depot["rows"][0].update(mergeable="MERGEABLE", mergeStateStatus="CLEAN")
    report, _ = measure(depot, server_state=True)
    assert (report.verdict, report.exit_code) == ("CONFLICTS", 1)
    assert not report.unreadable()
    assert any("0 PR comparee(s), 0 concordante(s), 1 ecartee(s)" in note for note in report.notes)


@needs_git
def test_la_concordance_avec_le_serveur_est_comptee(depot):
    """Un accord total se lit dans la note : il n'est pas une absence d'écart."""
    scenario_conflits(depot)
    depot["rows"][0].update(mergeable="CONFLICTING")
    depot["rows"][1].update(mergeable="CONFLICTING")
    depot["rows"][2].update(mergeable="MERGEABLE")
    report, _ = measure(depot, server_state=True)
    assert (report.verdict, report.exit_code) == ("CONFLICTS", 1)
    assert not report.unreadable()
    assert any("3 PR comparee(s), 3 concordante(s), 0 ecartee(s)" in n for n in report.notes)
    # le serveur voit un conflit que git ne voit pas : PR 3 illisible, plus que 2 concordantes
    depot["rows"][2].update(mergeable="CONFLICTING")
    report, _ = measure(depot, server_state=True)
    assert [r.pr.number for r in report.unreadable()] == [3]
    assert any("3 PR comparee(s), 2 concordante(s), 0 ecartee(s)" in n for n in report.notes)
    # le serveur ne voit pas un conflit que git voit : une note, plus que 2 concordantes
    depot["rows"][2].update(mergeable="MERGEABLE")
    depot["rows"][1].update(mergeable="MERGEABLE")
    report, _ = measure(depot, server_state=True)
    assert any("GitHub declare #2 fusionnable" in n for n in report.notes)
    assert any("3 PR comparee(s), 2 concordante(s), 0 ecartee(s)" in n for n in report.notes)
