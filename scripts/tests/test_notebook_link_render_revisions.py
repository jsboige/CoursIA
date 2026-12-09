"""Rejeu du bloc CI et du scanner sur des histoires Git temporaires."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / 'scripts/notebook_tools/check_notebook_link_render.py'
WORKFLOW = ROOT / '.github/workflows/notebook-link-render-check.yml'


def git(repo, *args):
    return subprocess.run(['git', '-C', str(repo), *args], check=True, capture_output=True, text=True, encoding='utf-8', errors='replace').stdout.strip()


@pytest.fixture
def depot(tmp_path):
    repo = tmp_path / 'repo'
    repo.mkdir()
    git(repo, 'init', '-q')
    git(repo, 'config', 'user.name', 'Test')
    git(repo, 'config', 'user.email', 'test@example.org')
    d = repo / 'MyIA.AI.Notebooks/Serie'
    d.mkdir(parents=True)
    (d / 'README.md').write_text('[carnet](a.ipynb)\n')
    (d / 'a.ipynb').write_text('{}')
    git(repo, 'add', '.')
    git(repo, 'commit', '-qm', 'base')
    git(repo, 'branch', 'origin/main')
    return repo


def cli(repo, *args, cwd=None):
    return subprocess.run([sys.executable, str(SCRIPT), *map(str, args)], cwd=cwd or repo, capture_output=True, text=True, encoding='utf-8', errors='replace')


def commit(repo):
    git(repo, 'add', '-A')
    git(repo, 'commit', '-qm', 'head')


def mesure(repo):
    run = cli(repo, '--compare-base', 'origin/main')
    assert run.returncode == 0, run.stderr
    return json.loads(run.stdout)


def test_suppression_cible_bloc_reel(depot, tmp_path, bash):
    d = depot / 'MyIA.AI.Notebooks/Serie'
    (d / 'a.ipynb').unlink()
    (d / 'README.md').write_text('[carnet](a.ipynb)\nPhrase ajoutée.\n')
    commit(depot)
    m = mesure(depot)
    assert (m['head_manque'], m['base_manque'], m['scan_errors']) == (1, 0, 0)
    text = WORKFLOW.read_text()
    bloc = text.split('        run: |\n', 1)[1].split('\n      - name:', 1)[0]
    script = '\n'.join(line[10:] for line in bloc.splitlines())
    chemin = depot / 'scripts/notebook_tools/check_notebook_link_render.py'
    chemin.parent.mkdir(parents=True)
    shutil.copy(SCRIPT, chemin)
    output = tmp_path / 'github-output'
    env = {**os.environ, 'GITHUB_WORKSPACE': str(depot), 'GITHUB_OUTPUT': str(output)}
    # Le bloc est rejoue par un FICHIER, depuis un chemin RELATIF, avec le
    # bash capable d'executer les scripts du depot depuis un process natif
    # (fixture `bash` de scripts/tests/conftest.py, issue #27685) -- meme
    # recette que scripts/notebook_tools/tests/test_readme_links_guard_workflow.py.
    #
    # Les deux reasons de cette forme :
    # - `bash -c <script>` passe le bloc en ARGUMENT : sur Windows, Python
    #   construit la ligne de commande avec list2cmdline, qui echappe les
    #   guillemets doubles (`"` -> `\"`) ; le runtime les rend alors
    #   litteralement au shell, qui voit `\"import json,...\"` la ou il
    #   attendait une chaine quotee et se plaint du `(` de l'appel. Le bloc
    #   lui-meme est valide bash (`bash -n` passe) : c'est le transport qui
    #   etait en cause.
    # - le `bash` du PATH peut etre celui de WSL (System32) : il n'herite
    #   ni de l'environnement du poste, ni de son `python`.
    fichier_bloc = depot / 'bloc-ci.sh'
    fichier_bloc.write_text(script, encoding='utf-8', newline='\n')
    proc = subprocess.run([bash, 'bloc-ci.sh'], cwd=depot, env=env, capture_output=True, text=True, encoding='utf-8', errors='replace')
    assert proc.returncode == 0, proc.stderr
    assert 'MANQUE: 1 vs 0 (+1)' in proc.stdout and 'scan-errors: 0' in proc.stdout
    assert 'delta_manque=1' in output.read_text()


def test_creation_et_neutre(depot):
    d = depot / 'MyIA.AI.Notebooks/Serie'
    (d / 'a.ipynb').unlink()
    commit(depot)
    git(depot, 'branch', '-f', 'origin/main', 'HEAD')
    (d / 'a.ipynb').write_text('{}')
    (d / 'README.md').write_text('[carnet](a.ipynb)\nNouveau texte.\n')
    commit(depot)
    m = mesure(depot)
    assert (m['head_manque'], m['base_manque']) == (0, 1)
    git(depot, 'branch', '-f', 'origin/main', 'HEAD')
    (d / 'README.md').write_text('[carnet](a.ipynb)\nAutre texte.\n')
    commit(depot)
    m = mesure(depot)
    assert (m['head_manque'], m['base_manque'], m['head_brut'], m['base_brut']) == (0, 0, 1, 1)


def test_rename_nouveau_et_ref_invalide(depot):
    d = depot / 'MyIA.AI.Notebooks/Serie'
    autre = depot / 'MyIA.AI.Notebooks/Autre'
    autre.mkdir()
    git(depot, 'mv', str(d / 'README.md'), str(autre / 'README.md'))
    commit(depot)
    m = mesure(depot)
    assert (m['base_manque'], m['head_manque'], m['readmes']) == (0, 1, 1)
    git(depot, 'branch', '-f', 'origin/main', 'HEAD')
    (d / 'README.md').write_text('[nouveau](introuvable.ipynb)\n')
    commit(depot)
    m = mesure(depot)
    assert (m['head_manque'], m['base_manque'], m['readmes']) == (1, 0, 1)
    assert cli(depot, '--compare-base', 'reference-invalide').returncode == 2


def test_tracked_only_absolu_relatif_et_hors_depot(depot, tmp_path):
    libre = depot / 'MyIA.AI.Notebooks/Libre'
    libre.mkdir()
    (libre / 'README.md').write_text('[non suivi](b.ipynb)\n')
    exclu = depot / 'MyIA.AI.Notebooks/_archives'
    exclu.mkdir()
    (exclu / 'README.md').write_text('[archive](c.ipynb)\n')
    git(depot, 'add', 'MyIA.AI.Notebooks/_archives/README.md')
    relatif = json.loads(cli(depot, '--json', '--tracked-only', 'MyIA.AI.Notebooks').stdout)
    absolu = json.loads(cli(depot, '--json', '--tracked-only', depot / 'MyIA.AI.Notebooks', cwd=tmp_path).stdout)
    for r in (relatif, absolu):
        assert r['summary']['n_readmes_scanned'] == 1
        assert r['summary']['totals']['BRUT'] == 1


def test_erreur_lecture_signalee_et_aucun_arbre_sans_readme(depot, monkeypatch):
    import importlib.util
    spec = importlib.util.spec_from_file_location('link_render', SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    monkeypatch.chdir(depot)
    original = subprocess.run
    appels = []

    def simuler(args, **kwargs):
        appels.append(args)
        if args[0] == 'git' and 'show' in args:
            raise subprocess.CalledProcessError(1, args)
        return original(args, **kwargs)

    monkeypatch.setattr(module.subprocess, 'run', simuler)
    vide = module.compare_revisions('origin/main', 'HEAD')
    assert vide['readmes'] == 0 and not any('ls-tree' in a for a in appels)
    d = depot / 'MyIA.AI.Notebooks/Serie'
    (d / 'README.md').write_text('[carnet](a.ipynb)\nmodifié\n')
    commit(depot)
    assert module.compare_revisions('origin/main', 'HEAD')['scan_errors'] == 2
