"""Tests de rust_twin_delivery : machine a etats, reprise, chain, gardes post-POST.

Le depot de test est un vrai depot git local (tmp_path, git init, commits
locaux, origine bare locale poussee) : les commandes git sont reelles, les
organes et ``gh`` sont fabriques par un runner injecte. Aucun reseau, aucun
kernel, aucune execution de carnet : l'execution est SIMULEE en ecrivant le
carnet execute (compteur, sorties, metadonnees papermill) -- c'est le geste
MCP du conducteur, hors de portee du test.

Ce fichier couvre la couche CLI/runner (etapes de la machine, worktree,
commits, push, PR, gardes post-POST bout en bout). Les tests unitaires de la
couche pure (garde pre-POST, modele de corps de PR, options, marqueur) vivent
dans ``test_rust_twin_delivery_analyse.py``.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import rust_twin_delivery as d  # noqa: E402
import rust_twin_page as rtp  # noqa: E402

SERIES = "MyIA.AI.Notebooks/GameTheory/TestSeries"
STEM = "TestPage"
RS_REL = f"{SERIES}/{STEM}-Rust.ipynb"
PY_REL = f"{SERIES}/{STEM}-Python.ipynb"
PAIR_REL = "scripts/notebook_tools/twin_pairs.d/testpage-pair.yaml"
CONF_REL = "scripts/notebook_tools/rust_conformance.d/testpage.yaml"
ATT_DIR = "scripts/notebook_tools/twin_pairs.d/testpage-pair"
LANE = "test-lane:CoursIA"
LANE_FILE = "test-lane-CoursIA"


def git(repo: Path, *args: str) -> str:
    r = subprocess.run(["git", "-c", "core.quotePath=false", "-C", str(repo), *args],
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert r.returncode == 0, (args, r.stdout, r.stderr)
    return r.stdout


def md_cell(src: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "id": "md", "source": rtp.to_lines(src)}


def code_cell(src: str, outputs: list | None = None, exec_count: int | None = None,
              metadata: dict | None = None) -> dict:
    return {"cell_type": "code", "metadata": metadata or {}, "id": "code",
            "execution_count": exec_count, "outputs": outputs or [], "source": rtp.to_lines(src)}


def write_nb(path: Path, nb: dict) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return path


def python_nb() -> dict:
    return {"cells": [
        md_cell("# Titre du carnet\n\n**Navigation** | [Index](../README.md)\n\nTexte d'intro.\n"),
        code_cell("print(42)", outputs=[{"output_type": "stream", "name": "stdout", "text": ["42\n"]}]),
        md_cell("Constat : la valeur est 42."),
    ], "metadata": {"kernelspec": {"name": "python3"}}, "nbformat": 4, "nbformat_minor": 5}


def amorce_nb() -> dict:
    return {"cells": [
        code_cell('println!("{}", 42);',
                  outputs=[{"output_type": "stream", "name": "stdout", "text": ["42\n"]}],
                  exec_count=1, metadata={"papermill": {"duration": 0.2}}),
    ], "metadata": {"kernelspec": {"display_name": "Rust", "language": "rust", "name": "rust"},
                    "language_info": {"name": "rust"}, "papermill": {"duration": 0.2, "version": "test"}},
        "nbformat": 4, "nbformat_minor": 5}


def spec_source(tools: Path, amorce: Path) -> str:
    return (
        "import sys\n"
        f"sys.path.insert(0, r'{tools}')\n"
        "from rust_twin_page import whole\n"
        "SPEC = dict(\n"
        f"    key='k', series={SERIES!r}, stem={STEM!r},\n"
        f"    amorce={str(amorce).replace(chr(92), '/')!r},\n"
        "    rust_label='', py_label='jumeau Python', py_nav_label='jumeau Rust', readme_label='Rust',\n"
        f"    pair_rel={PAIR_REL!r}, pair_name='TestPage C#', conf_name='TestPage C#',\n"
        f"    conf_family='GameTheory/TestSeries', conf_rel={CONF_REL!r},\n"
        "    commit_title='Add(gametheory,#999): jumeau Rust TestPage',\n"
        "    one_line='Page de test du paquet rust-twin : une phrase assez descriptive.',\n"
        "    what=['Un point de contenu.', 'Un deuxieme point de contenu.'],\n"
        "    confront=['| 1 | Constantes identiques. |'],\n"
        "    differences=['Ecart declare un : tirages non reproductibles, tolerance annoncee.'],\n"
        "    markdown_note='Une cellule markdown adaptee.',\n"
        "    attestation_reason='Deterministe, tolerance declaree sur le tirage.',\n"
        "    see=[],\n"
        ")\n"
        "def measures():\n"
        "    return [whole(1, 'm1', 'sortie entiere identique')]\n"
        "def known_difference(nb):\n"
        "    return 'difference connue suffisamment longue ' + 'x' * 250\n"
    )


def simulate_execution(wt: Path, key: str) -> None:
    """Ecrit le carnet execute, comme le ferait le MCP jupyter-papermill en place."""
    nb = rtp.nb_load(wt / RS_REL)
    for c in nb["cells"]:
        if c["cell_type"] == "code":
            c["execution_count"] = 1
            c["outputs"] = [{"output_type": "stream", "name": "stdout", "text": ["42\n"]}]
            c["metadata"]["papermill"] = {"duration": 0.3}
    nb["metadata"]["papermill"] = {"duration": 0.3, "version": "test-1"}
    (wt / RS_REL).write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


class FakeRunner(d.CommandRunner):
    """git reels ; organes et gh fabriques (attestation ecrite, PR fictive, gardes exercees)."""

    def __init__(self, pr_numbers: list[int]):
        self.local = d.LocalRunner()
        self.pr_numbers = list(pr_numbers)
        self.created: list[dict] = []       # PRs creees : {branch, number, url, body}
        self.pr_bodies: dict[str, str] = {}  # par numero de PR
        self.organs: list[str] = []
        self.serve_body: str | None = None   # corps a servir par pr view (defaut : celui publie)
        self.truncate_view = False
        self.truncate_comment = False        # relecture du marqueur tronquee (garde en echec)
        self.marker_comment_body: str | None = None

    def _is_gh(self, cmd: list[str]) -> bool:
        return bool(cmd) and cmd[0] == "gh"

    def _is_organ(self, cmd: list[str]) -> bool:
        # Organe = interprete Python lance sur un script de scripts/notebook_tools/ (le module
        # appelle `[sys.executable, "<organe>.py", ...]`). Un `git add <registres>` porte lui
        # aussi des chemins de ce dossier sans etre un organe : il doit rester un git reel.
        return len(cmd) > 1 and cmd[0] == sys.executable and str(cmd[1]).startswith("scripts/notebook_tools/")

    def run(self, cwd: Path, cmd: list[str], out: Path, timeout: int = 900) -> int:
        if self._is_gh(cmd):
            if "create" in cmd:
                num = self.pr_numbers.pop(0)
                url = f"https://example.test/foo/bar/pull/{num}"
                body = Path(cmd[cmd.index("--body-file") + 1]).read_text(encoding="utf-8")
                branch = cmd[cmd.index("--head") + 1]
                self.created.append({"branch": branch, "number": num, "url": url, "body": body})
                self.pr_bodies[str(num)] = body
                out.write_text(url + "\n", encoding="utf-8")
                return 0
            if "edit" in cmd:  # pr edit : le corps servi suit le corps ecrit
                num = str(cmd[cmd.index("edit") + 1])
                self.pr_bodies[num] = Path(cmd[cmd.index("--body-file") + 1]).read_text(encoding="utf-8")
            out.write_text("gh ok\n", encoding="utf-8")
            return 0
        if self._is_organ(cmd):
            self.organs.append(str(cmd[1]))
            out.write_text("organe OK\n", encoding="utf-8")
            if "check_twin_parity.py" in cmd[1] and "--update" in cmd:
                att_dir = cwd / ATT_DIR
                att_dir.mkdir(parents=True, exist_ok=True)
                (att_dir / f"0001-{d.TODAY}-{LANE_FILE}.yaml").write_text(
                    "audit_kind: measured\nby: " + LANE + "\n", encoding="utf-8")
            return 0
        return self.local.run(cwd, cmd, out, timeout)

    def capture(self, cmd: list[str], cwd: Path, text: bool = True,
                timeout: int | None = None) -> subprocess.CompletedProcess:
        if self._is_gh(cmd):
            return self._gh_capture(cmd)
        return self.local.capture(cmd, cwd, text=text, timeout=timeout)

    def _gh_capture(self, cmd: list[str]) -> subprocess.CompletedProcess:
        if "list" in cmd:
            branch = cmd[cmd.index("--head") + 1]
            prs = [{"number": p["number"], "url": p["url"], "state": "OPEN"}
                   for p in self.created if p["branch"] == branch]
            return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(prs), stderr="")
        if "view" in cmd:
            num = str(cmd[cmd.index("view") + 1])
            body = self.serve_body if self.serve_body is not None else self.pr_bodies.get(num, "")
            if self.truncate_view:
                body = body[:len(body) // 2]
            # L'API rend les fins de ligne du corps en CRLF.
            return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps(
                {"body": body.replace("\n", "\r\n"), "headRefOid": "abcdef0123456789",
                 "headRefName": "feature/x", "author": {"login": "app-bot"}, "state": "OPEN"}), stderr="")
        if "api" in cmd and "--input" in cmd:  # POST du commentaire
            payload = json.loads(Path(cmd[cmd.index("--input") + 1]).read_text(encoding="utf-8"))
            self.marker_comment_body = payload["body"]
            return subprocess.CompletedProcess(cmd, 0, stdout='{"id": 77}', stderr="")
        if "api" in cmd and "--jq" in cmd:  # relecture du commentaire
            body = self.marker_comment_body or ""
            if self.truncate_comment:
                body = body[:-10]
            return subprocess.CompletedProcess(cmd, 0, stdout=body, stderr="")
        return subprocess.CompletedProcess(cmd, 0, stdout="{}", stderr="")


class Scene:
    def __init__(self, repo: Path, scratch_root: Path, tools: Path):
        self.repo = repo
        self.scratch_root = scratch_root
        self.tools = tools

    def opts(self, key: str, **kw) -> d.DeliveryOpts:
        # Meme nom de worktree que celui que `OptsFactory.for_key` construit pour le prefixe
        # `<scratch_root>.parent/wt` : `<prefixe>-<cle>-rust` (un worktree par cle).
        base = dict(repo=self.repo, worktree=self.scratch_root.parent / f"wt-{key}-rust",
                    branch=f"feature/999-{key}-rust", lane=LANE, issue="999", key=key,
                    scratch=self.scratch_root / key)
        base.update(kw)
        return d.DeliveryOpts(**base)

    def spec(self, key: str) -> Path:
        path = self.scratch_root / key / "spec.py"
        if not path.exists():
            # Le dossier de la cle existe avant sa spec : le conducteur y ecrit la sienne
            # (convention de `chain`, <scratch-root>/<cle>/spec.py), la fixture le cree donc.
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(spec_source(self.tools, self.scratch_root.parent / "amorce.p1.ipynb"),
                            encoding="utf-8")
        return path

    def prepare(self, key: str) -> int:
        return d.prepare_page(self.opts(key), rtp.load_spec_module(self.spec(key)), d.LocalRunner())


@pytest.fixture()
def scene(tmp_path: Path) -> Scene:
    repo = tmp_path / "repo"
    repo.mkdir()
    git(repo, "init", "-b", "main")
    git(repo, "config", "user.email", "test@example.test")
    git(repo, "config", "user.name", "Test Runner")
    write_nb(repo / PY_REL, python_nb())
    write_nb(repo / f"{SERIES}/{STEM}-CSharp.ipynb", {"cells": [
        md_cell("# Titre C#\n"), code_cell("Console.WriteLine(42);"), md_cell("Constat C#.")],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5})
    (repo / SERIES / "README.md").parent.mkdir(parents=True, exist_ok=True)
    (repo / SERIES / "README.md").write_text(
        "| Carnet | Cotes |\n|---|---|\n| [TestPage](TestPage-Python.ipynb) | Python, [C#](TestPage-CSharp.ipynb) |\n",
        encoding="utf-8")
    pair = repo / PAIR_REL
    pair.parent.mkdir(parents=True)
    pair.write_text("name: TestPage C#\n"
                    f"python: {PY_REL}\n"
                    f"csharp: {SERIES}/{STEM}-CSharp.ipynb\n"
                    "known_differences: []\n", encoding="utf-8")
    (repo / "scripts/notebook_tools/rust_conformance.d").mkdir(parents=True)
    scratch_root = tmp_path / "scratch"
    scratch_root.mkdir()
    write_nb(tmp_path / "amorce.p1.ipynb", amorce_nb())
    git(repo, "add", "-A")
    git(repo, "commit", "-m", "base")
    bare = tmp_path / "origin.git"
    subprocess.run(["git", "clone", "--quiet", "--bare", str(repo), str(bare)], check=True,
                   capture_output=True)
    git(repo, "remote", "add", "origin", str(bare).replace(chr(92), "/"))
    git(repo, "fetch", "origin", "main")
    return Scene(repo, scratch_root, Path(rtp.__file__).resolve().parent)


# ------------------------------------------------------------------ prepare

def test_prepare_assemble_sans_executer(scene: Scene):
    assert scene.prepare("k1") == 0
    wt = scene.opts("k1").worktree
    assert (wt / RS_REL).exists()
    assert not rtp.execution_evidence(rtp.nb_load(wt / RS_REL))
    log = (scene.scratch_root / "k1" / "prepare_log.txt").read_text(encoding="utf-8")
    assert "execute_notebook" in log and "kernel_name='rust'" in log
    assert "timeout=120s" in log  # plafond calcule des durees de l'amorce


def test_prepare_refuse_apres_execution(scene: Scene):
    assert scene.prepare("k1") == 0
    simulate_execution(scene.opts("k1").worktree, "k1")
    assert scene.prepare("k1") == 1  # REFUS : re-assembler effacerait les sorties
    failed = (scene.scratch_root / "k1" / "prepare_failed.txt").read_text(encoding="utf-8")
    assert "REFUS" in failed and "metadata.papermill" in failed


def test_acquire_refuse_changement_de_branche_sale(scene: Scene):
    assert scene.prepare("k1") == 0
    wt = scene.opts("k1").worktree
    simulate_execution(wt, "k1")
    fake = FakeRunner(pr_numbers=[421])
    opts = scene.opts("k1", two=False)
    assert d.resume_page(opts, rtp.load_spec_module(scene.spec("k1")), "DEEP/notebook-python #100", fake) == 0
    # worktree livre et propre : la preparation de k2 sur le MEME worktree doit pouvoir
    # y prendre sa branche ; rendons-le sale sur un fichier suivi pour tester la garde.
    (wt / SERIES / "README.md").write_text("sale\n", encoding="utf-8")
    scene.spec("k2")
    rc = d.prepare_page(scene.opts("k2", worktree=wt), rtp.load_spec_module(scene.spec("k2")),
                        d.LocalRunner())
    assert rc == 1
    failed = (scene.scratch_root / "k2" / "prepare_failed.txt").read_text(encoding="utf-8")
    assert "non propre avant changement de branche" in failed


# ------------------------------------------------------------------ resume

def test_resume_sans_execution_arrete(scene: Scene):
    assert scene.prepare("k1") == 0
    fake = FakeRunner(pr_numbers=[421])
    rc = d.resume_page(scene.opts("k1"), rtp.load_spec_module(scene.spec("k1")),
                       "DEEP/notebook-python #100", fake)
    assert rc == 1
    failed = (scene.scratch_root / "k1" / "deliver_failed.txt").read_text(encoding="utf-8")
    assert "carnet non execute" in failed or "execution :" in failed


def test_resume_worktree_absent_arrete(scene: Scene):
    fake = FakeRunner(pr_numbers=[421])
    scene.spec("k9")
    rc = d.resume_page(scene.opts("k9"), rtp.load_spec_module(scene.spec("k9")),
                       "DEEP/notebook-python #100", fake)
    assert rc == 1
    assert "worktree absent" in (scene.scratch_root / "k9" / "deliver_failed.txt").read_text(encoding="utf-8")


def test_resume_cycle_complet(scene: Scene):
    assert scene.prepare("k1") == 0
    wt = scene.opts("k1").worktree
    simulate_execution(wt, "k1")
    fake = FakeRunner(pr_numbers=[421])
    opts = scene.opts("k1")
    assert d.resume_page(opts, rtp.load_spec_module(scene.spec("k1")), "DEEP/notebook-python #100", fake) == 0

    assert len(git(wt, "rev-list", "origin/main..HEAD").split()) == 2  # carnet + attestation
    body = (scene.scratch_root / "k1" / "pr_body.md").read_text(encoding="utf-8")
    assert body.startswith("Grain: DEEP/notebook-python — lane " + LANE + " — prev: DEEP/notebook-python #100")
    assert "See #999" in body
    assert len(body) > 500
    assert "MCP `jupyter-papermill`" in body
    deliver = json.loads((scene.scratch_root / "k1" / "deliver.json").read_text(encoding="utf-8"))
    assert deliver["pr"] == "https://example.test/foo/bar/pull/421"
    assert deliver["commits"] and len(deliver["commits"]) == 2
    # organes joues dans le worktree, apres les commits
    assert any("check_twin_parity.py" in o for o in fake.organs)
    assert any("check_rust_conformance.py" in o for o in fake.organs)
    # attestation commitee sous le dossier de paire
    atts = list((wt / ATT_DIR).glob(f"*-{d.TODAY}-{LANE_FILE}.yaml"))
    assert len(atts) == 1
    tracked = git(wt, "ls-files", ATT_DIR)
    assert atts[0].name in tracked
    # identifiant coursia minte par resume
    nb = rtp.nb_load(wt / RS_REL)
    assert nb["metadata"]["coursia"]["id"]
    # poussee : la reference distante de suivi existe dans le depot principal
    assert git(scene.repo, "rev-parse", "--verify", "--quiet", "refs/remotes/origin/feature/999-k1-rust")


def test_resume_garde_post_post_corps_tronque(scene: Scene):
    assert scene.prepare("k1") == 0
    simulate_execution(scene.opts("k1").worktree, "k1")
    fake = FakeRunner(pr_numbers=[421])
    fake.truncate_view = True
    rc = d.resume_page(scene.opts("k1"), rtp.load_spec_module(scene.spec("k1")),
                       "DEEP/notebook-python #100", fake)
    assert rc == 1
    failed = (scene.scratch_root / "k1" / "deliver_failed.txt").read_text(encoding="utf-8")
    assert "garde post-POST : corps publie" in failed


def test_resume_two_reprend_apres_deux_commits(scene: Scene):
    assert scene.prepare("k1") == 0
    simulate_execution(scene.opts("k1").worktree, "k1")
    fake = FakeRunner(pr_numbers=[421])
    opts1 = scene.opts("k1")
    d.resume_page(opts1, rtp.load_spec_module(scene.spec("k1")), "DEEP/notebook-python #100", fake)
    fake2 = FakeRunner(pr_numbers=[])  # la PR existe deja : aucune creation attendue
    fake2.created = list(fake.created)
    fake2.pr_bodies = dict(fake.pr_bodies)
    opts2 = scene.opts("k1", two=True)
    assert d.resume_page(opts2, rtp.load_spec_module(scene.spec("k1")), "DEEP/notebook-python #100",
                         fake2) == 0
    assert fake2.created == fake.created  # pas de nouvelle PR
    # reprise SANS --two sur une branche a deux commits : etat inattendu
    fake3 = FakeRunner(pr_numbers=[])
    fake3.created = list(fake.created)
    fake3.pr_bodies = dict(fake.pr_bodies)
    assert d.resume_page(scene.opts("k1"), rtp.load_spec_module(scene.spec("k1")),
                         "DEEP/notebook-python #100", fake3) == 1


def test_resume_no_push(scene: Scene):
    assert scene.prepare("k1") == 0
    simulate_execution(scene.opts("k1").worktree, "k1")
    fake = FakeRunner(pr_numbers=[])
    opts = scene.opts("k1", no_push=True)
    assert d.resume_page(opts, rtp.load_spec_module(scene.spec("k1")), "DEEP/notebook-python #100",
                         fake) == 0
    assert not fake.created
    assert "PRET (non pousse)" in (scene.scratch_root / "k1" / "deliver_log.txt").read_text(encoding="utf-8")


# ------------------------------------------------------------------ chain

def test_chain_resume_propage_prev(scene: Scene):
    for key in ("ka", "kb"):
        assert scene.prepare(key) == 0
        simulate_execution(scene.opts(key).worktree, key)
    factory = d.OptsFactory(
        repo=scene.repo, worktree=None, worktree_prefix=str(scene.scratch_root.parent / "wt"),
        branch=None, lane=LANE, issue="999", scope=None, campaign=None, tier="DEEP",
        two=False, no_push=False, coauthor=None, gh_prefix=["gh"],
        scratch_root=scene.scratch_root, prev="DEEP/notebook-python #100")
    fake = FakeRunner(pr_numbers=[501, 502])
    assert d.chain("resume", ["ka", "kb"], scene.scratch_root, factory, fake) == 0
    body_b = (scene.scratch_root / "kb" / "pr_body.md").read_text(encoding="utf-8")
    assert "prev: DEEP/notebook-python #501" in body_b  # prev suit la PR de ka
    body_a = (scene.scratch_root / "ka" / "pr_body.md").read_text(encoding="utf-8")
    assert "prev: DEEP/notebook-python #100" in body_a


def test_chain_une_cle_arretee_n_arrete_pas_les_suivantes(scene: Scene):
    assert scene.prepare("kc") == 0
    simulate_execution(scene.opts("kc").worktree, "kc")
    scene.spec("kx")  # jamais preparee : worktree absent
    factory = d.OptsFactory(
        repo=scene.repo, worktree=None, worktree_prefix=str(scene.scratch_root.parent / "wt"),
        branch=None, lane=LANE, issue="999", scope=None, campaign=None, tier="DEEP",
        two=False, no_push=False, coauthor=None, gh_prefix=["gh"],
        scratch_root=scene.scratch_root, prev="DEEP/notebook-python #100")
    fake = FakeRunner(pr_numbers=[511])
    rc = d.chain("resume", ["kx", "kc"], scene.scratch_root, factory, fake)
    assert rc == 1  # kx arretee...
    assert (scene.scratch_root / "kc" / "deliver.json").exists()  # ...mais kc livree


def test_chain_prepare(scene: Scene):
    factory = d.OptsFactory(
        repo=scene.repo, worktree=None, worktree_prefix=str(scene.scratch_root.parent / "wtp"),
        branch=None, lane=LANE, issue="999", scope=None, campaign=None, tier="DEEP",
        two=False, no_push=False, coauthor=None, gh_prefix=["gh"],
        scratch_root=scene.scratch_root, prev="")
    for key in ("kd", "ke"):
        scene.spec(key)
    assert d.chain("prepare", ["kd", "ke"], scene.scratch_root, factory, d.LocalRunner()) == 0
    for key in ("kd", "ke"):
        assert (scene.scratch_root.parent / f"wtp-{key}-rust" / RS_REL).exists()


# ------------------------------------------------------------------ check

def test_check_rapporte_letat(scene: Scene):
    opts = scene.opts("k1")
    assert d.check_page(opts, rtp.load_spec_module(scene.spec("k1")), d.LocalRunner()) == 0
    scene.prepare("k1")
    log = (scene.scratch_root / "k1" / "prepare_log.txt").read_text(encoding="utf-8")
    d.LOG.clear()
    d.check_page(opts, rtp.load_spec_module(scene.spec("k1")), d.LocalRunner())
    state = "\n".join(d.LOG)
    assert "source (execution attendue)" in state
    simulate_execution(opts.worktree, "k1")
    d.LOG.clear()
    d.check_page(opts, rtp.load_spec_module(scene.spec("k1")), d.LocalRunner())
    assert "execute" in "\n".join(d.LOG)
    assert "attestations du jour : []" in "\n".join(d.LOG)


# ------------------------------------------------------------------ fix

def test_fix_resume_reecrit_le_corps(scene: Scene):
    assert scene.prepare("k1") == 0
    simulate_execution(scene.opts("k1").worktree, "k1")
    fake = FakeRunner(pr_numbers=[421])
    d.resume_page(scene.opts("k1"), rtp.load_spec_module(scene.spec("k1")),
                  "DEEP/notebook-python #100", fake)
    message = scene.scratch_root / "k1" / "commit_fix.txt"
    message.write_text("Fix(#999): fences typees text dans les deux jumeaux\n", encoding="utf-8")
    d.LOG.clear()
    rc = d.fix_page(scene.opts("k1"), rtp.load_spec_module(scene.spec("k1")), "DEEP/notebook-python #100",
                    "421", message, "fences typees text, markdown seul", True, fake)
    assert rc == 0
    assert "CORRIGE" in "\n".join(d.LOG)
    body = (scene.scratch_root / "k1" / "pr_body.md").read_text(encoding="utf-8")
    assert len(body) > 500
    # pr edit + relecture : le corps servi est celui publie (avec CRLF) -> garde OK
    assert fake.pr_bodies["421"] == body


# ------------------------------------------------------------------ marqueur [DELIVERED]

def test_marker_prepare_et_post(scene: Scene):
    assert scene.prepare("k1") == 0
    simulate_execution(scene.opts("k1").worktree, "k1")
    fake = FakeRunner(pr_numbers=[421])
    d.resume_page(scene.opts("k1"), rtp.load_spec_module(scene.spec("k1")),
                  "DEEP/notebook-python #100", fake)
    pages = [{"key": "k1", "branch_suffix": "k1", "pr": 421,
              "spec_dir": str(scene.scratch_root / "k1"), "spec_issue": None}]
    items = d.marker_prepare(scene.repo, "999", pages, {}, scene.scratch_root, fake, LANE)
    assert len(items) == 1
    body = items[0]["body"]
    assert body.startswith(f"[DELIVERED] lane {LANE} -- PR #421 -- paths: ")
    assert RS_REL in body and "attestation de parité" in body
    assert (scene.scratch_root / "k1" / "delivered.md").read_text(encoding="utf-8") == body
    assert (scene.scratch_root / "delivered_all.json").exists()
    assert items[0]["measures"] == 1
    # post + relecture : la garde post-POST compare les longueurs et la structure
    assert d.marker_post(scene.repo, "foo/bar", "999", items, scene.scratch_root, fake, ["gh"]) == 0


def test_marker_post_garde_en_echec(scene: Scene):
    body = ("[DELIVERED] lane " + LANE + " -- PR #1 -- paths: a, b\n\nPage livree : resume.\n" + "x" * 400)
    items = [{"cle": "kz", "pr": 1, "body": body}]
    fake = FakeRunner(pr_numbers=[])
    fake.truncate_comment = True  # la relecture rend un corps tronque : garde en echec
    assert d.marker_post(scene.repo, "foo/bar", "999", items, scene.scratch_root, fake, ["gh"]) == 1


def test_marker_prepare_refus_sans_livraison(scene: Scene):
    pages = [{"key": "kz", "branch_suffix": "kz", "pr": 1,
              "spec_dir": str(scene.scratch_root / "k1"), "spec_issue": None}]
    fake = FakeRunner(pr_numbers=[])
    with pytest.raises(SystemExit):
        d.marker_prepare(scene.repo, "999", pages, {}, scene.scratch_root, fake, LANE)


# ------------------------------------------------------------------ runner et slug

def test_repo_slug_de_l_origine(scene: Scene):
    # origine locale : <tmp>/origin.git -> les deux derniers segments du chemin
    assert d.repo_slug(d.LocalRunner(), scene.repo).endswith("/origin")


def test_local_runner_ecrit_la_sortie(scene: Scene, tmp_path: Path):
    out = tmp_path / "r.out"
    rc = d.LocalRunner().run(scene.repo, ["git", "status"], out)
    assert rc == 0
    text = out.read_text(encoding="utf-8")
    assert "exit=0" in text and "main" in text
