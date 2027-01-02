"""Les organes de carnets doivent lire des chemins REELS, pas des chemins cites.

`git` *cite* les chemins non ASCII quand `core.quotePath` vaut `true` (le
defaut) : `Créateur de mail personnalisé.ipynb` sort `Cr\\303\\251ateur de
mail personnalis\\303\\251.ipynb`, entoure de guillemets. Ce chemin n'existe
pas sur le disque, et les organes qui le consomment se trompent :

- `check_cell_id_invalid_ratchet.py` levait `Invalid argument` a la lecture et
  rendait exit 2 « mesure impossible » (#28632) ;
- `check_papermill_ratchet.py` annoncait `ADDED` sur un carnet que la PR ne
  faisait que modifier (#28632) ;
- `check_exec_ratchet.py`, `check_execution_signature.py`,
  `check_cell_source_parses.py`, `check_latex_control_chars.py` et
  `check_activity_leak.py` ecartaient le carnet en silence -- un **faux
  vert**, la panne la plus dangereuse.

Le correctif est deja dans le depot (`check_notebook_navlinks.py`,
`check_notebook_nav_chain.py`) : `-c core.quotePath=false`.

Ces tests pient le contrat sur un vrai depot git miniature (nom accentue
reel) et verifient l'invariant mecanique sur toute la famille d'organes.
"""
import ast
import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import check_cell_id_invalid_ratchet as cell_id_gate
import check_exec_ratchet as exec_gate
import check_papermill_ratchet as pm_gate

# Le garde et le réparateur de #28809 parcourent le même inventaire.
from reparation.fix_quote_path_calls import SCRIPTS_ROOT, apply_insertions, invariant_files, plan_for


# #28809 : `anti_entropy_register.py` declare ses commandes en TUPLES, executees
# par un runner local. L'identite publique de l'instrument derive du litteral
# (`git:<commande>`) : y ajouter le drapeau romprait la serie deja publiee. Le
# contrat est donc porte par le runner. Le test n'accorde l'exemption que si le
# corps du runner injecte VRAIMENT le drapeau -- et rougit sinon, en nommant le
# runner : retirer l'injection ne peut pas laisser le fichier en faux vert.
_INJECTING_RUNNERS = {
    "anti_entropy_register.py": "_run",
}
ACCENTED = "Créateur de mail personnalisé.ipynb"


def git_ok(repo, *args):
    return subprocess.run(["git", *args], cwd=repo, check=True,
                          capture_output=True, encoding="utf-8")


@pytest.fixture
def repo(tmp_path):
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True,
                   capture_output=True)
    git_ok(tmp_path, "config", "user.email", "t@t")
    git_ok(tmp_path, "config", "user.name", "t")
    git_ok(tmp_path, "config", "core.autocrlf", "false")
    return tmp_path


def commit(repo, msg):
    git_ok(repo, "add", "-A")
    git_ok(repo, "commit", "-m", msg)
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo,
                          check=True, capture_output=True,
                          encoding="utf-8").stdout.strip()


def write_nb(repo, rel, outputs):
    path = repo / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {"cells": [{"cell_type": "code", "execution_count": 1,
                     "source": "print(1)", "outputs": outputs,
                     "metadata": {}}],
          "metadata": {"papermill": {"input_path": rel, "output_path": rel,
                                      "start_time": "2026-08-16T10:00:00",
                                      "end_time": "2026-08-16T10:01:00",
                                      "duration": 60.0, "exception": False}},
          "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb), encoding="utf-8")


OUT1 = [{"output_type": "stream", "name": "stdout", "text": "hello"}]
OUT2 = [{"output_type": "stream", "name": "stdout", "text": "world"}]


class TestAccentedPathIsReadForReal:
    """Le chemin cite ne doit jamais atteindre le disque ni le rapport."""

    def test_cell_id_ratchet_lists_the_real_accented_path(self, repo):
        write_nb(repo, ACCENTED, OUT1)
        base = commit(repo, "base")
        write_nb(repo, ACCENTED, OUT2)
        commit(repo, "head")
        monkey = pytest.MonkeyPatch()
        monkey.chdir(repo)
        try:
            paths = cell_id_gate.changed_notebooks(base)
        finally:
            monkey.undo()
        assert paths == [ACCENTED]

    def test_cell_id_ratchet_measures_instead_of_exiting_2(self, repo):
        """Le defaut mesuré : `Invalid argument` -> exit 2 « impossible »."""
        write_nb(repo, ACCENTED, OUT1)
        base = commit(repo, "base")
        write_nb(repo, ACCENTED, OUT2)
        commit(repo, "head")
        monkey = pytest.MonkeyPatch()
        monkey.chdir(repo)
        try:
            rc = cell_id_gate.main([base])
        finally:
            monkey.undo()
        assert rc == 0

    def test_papermill_ratchet_does_not_report_ADDED(self, repo):
        """Un carnet MODIFIE ne doit pas passer pour un carnet AJOUTE."""
        write_nb(repo, ACCENTED, OUT1)
        base = commit(repo, "base")
        write_nb(repo, ACCENTED, OUT2)
        commit(repo, "head")
        recs = pm_gate.ratchet(base, cwd=repo)
        assert [r["notebook"] for r in recs] == [ACCENTED]
        assert recs[0]["verdict"] != "ADDED"

    def test_exec_ratchet_lists_the_real_accented_path(self, repo):
        write_nb(repo, ACCENTED, OUT1)
        base = commit(repo, "base")
        write_nb(repo, ACCENTED, OUT2)
        commit(repo, "head")
        assert exec_gate.changed_notebooks(base, cwd=repo) == [ACCENTED]


# --------------------------------------------------------------------------
# Invariant mecanique : tout `git` qui EMET des chemins doit desactiver le
# citement -- soit par `-z` (sortie brute), soit par `core.quotePath=false`.
# --------------------------------------------------------------------------

# Le classificateur vit dans `quote_path_lint.py`, partage avec le reparateur
# (`fix_quote_path_calls.py`) : la definition d'un appel fautif ne peut pas
# diverger entre le producteur de la correction et l'organe qui la verifie.
from quote_path_lint import (
    INJECTING_RUNNERS,
    WITNESS_FILES,
    audit_source,
    has_citation_assertion,
)


def _offenders_of(path):
    """Les appels fautifs d'un fichier, tels que l'organe les juge."""
    return audit_source(path.read_text(encoding="utf-8"), filename=path.name)


@pytest.mark.parametrize(
    "path",
    invariant_files(),
    ids=lambda p: p.relative_to(SCRIPTS_ROOT).as_posix(),
)
def test_path_emitting_git_calls_disable_path_quoting(path):
    """Aucun `git` qui emet des chemins ne doit citer les chemins non ASCII."""
    offenders = _offenders_of(path)
    assert not offenders, f"{path.name} : {[o.message for o in offenders]}"


# --------------------------------------------------------------------------
# Temoins : ils fixent la SEMANTIQUE du predicat, pas son implementation.
# #30957 -- sans eux, etendre le predicat aux sous-commandes `ls-files` et
# `ls-tree` pourrait se faire en croyant le faire (le mutant `["git",
# "ls-files"]` restait vert sous le predicat precedent).
# --------------------------------------------------------------------------

def _probe(tmp_path, source, runner=None):
    """Les fautes que l'organe voit dans une source ecrite pour l'epreuve."""
    path = tmp_path / "offender_probe.py"
    path.write_text(source, encoding="utf-8")
    return audit_source(source, filename=path.name, runner=runner)


MUTANT_LS_FILES = 'import subprocess\nsubprocess.run(["git", "ls-files"])\n'
MUTANT_LS_TREE_APRES_C = (
    'import subprocess\nsubprocess.run(["git", "-C", "repo", "ls-tree", "-r"])\n')
MUTANT_DIFF = (
    'import subprocess\nsubprocess.run(["git", "diff", "--name-only"])\n')


def test_witness_ls_files_rougit(tmp_path):
    """Temoin positif : la sous-commande seule suffit a faire rougir l'organe."""
    offenders = _probe(tmp_path, MUTANT_LS_FILES)
    assert [o.kind for o in offenders] == ["literal"]
    assert offenders[0].message == "litteral ligne 2"


def test_witness_ls_tree_apres_dash_c_rougit(tmp_path):
    """La position dans l'argv est indifferente : `-C repo` precede `ls-tree`."""
    assert [o.kind for o in _probe(tmp_path, MUTANT_LS_TREE_APRES_C)] == ["literal"]


def test_witness_option_emettrice_rougit_toujours(tmp_path):
    """Le predicat precedent n'est pas perdu : `--name-only` reste detecte."""
    assert [o.kind for o in _probe(tmp_path, MUTANT_DIFF)] == ["literal"]


def test_witness_quote_path_false_reste_vert(tmp_path):
    """Temoin negatif : le drapeau rend le meme appel sur."""
    source = (
        'import subprocess\n'
        'subprocess.run(["git", "-c", "core.quotePath=false", "ls-files"])\n')
    assert _probe(tmp_path, source) == []


def test_witness_quote_path_casse_insensible_reste_vert(tmp_path):
    """`core.quotepath=false` vaut `core.quotePath=false` (git est insensible)."""
    source = (
        'import subprocess\n'
        'subprocess.run(["git", "-c", "core.quotepath=false", "ls-tree", "-r"])\n')
    assert _probe(tmp_path, source) == []


def test_witness_dash_z_reste_vert(tmp_path):
    """Temoin negatif : `-z` sort les chemins bruts, l'appel est sur."""
    source = 'import subprocess\nsubprocess.run(["git", "ls-files", "-z"])\n'
    assert _probe(tmp_path, source) == []


def test_witness_helper_porte_le_drapeau(tmp_path):
    """Un helper `git(*args)` doit porter le drapeau dans SON litteral."""
    sans = (
        'import subprocess\n'
        'def git(*args):\n'
        '    return subprocess.run(["git", *args])\n'
        'git("ls-files")\n')
    assert [o.kind for o in _probe(tmp_path, sans)] == ["helper"]
    avec = sans.replace('"git", *args', '"git", "-c", "core.quotePath=false", *args')
    assert _probe(tmp_path, avec) == []


@pytest.mark.parametrize("option", ["-z", "core.quotePath=false"])
def test_witness_un_nom_apres_double_tiret_ne_protege_pas(tmp_path, option):
    source = f'import subprocess\nsubprocess.run(["git", "ls-files", "--", {option!r}])'
    assert [o.kind for o in _probe(tmp_path, source)] == ["literal"]


def test_witness_fixer_du_helper_avec_appels_surs_et_mixtes(tmp_path):
    source = (
        'import subprocess\n'
        'def git(*args):\n'
        '    return subprocess.run(["git", *args])\n'
        'git("ls-tree", "-r", "-z", "--name-only", "HEAD", "--", "cours")\n'
        'git("-c", "core.quotePath=false", "ls-files")\n'
    )
    path = tmp_path / "audit.py"
    path.write_text(source, encoding="utf-8")
    assert plan_for(path) == ([], [], [])

    source += 'git("show", "--name-only", "--", "-z", "core.quotePath=false")\n'
    path.write_text(source, encoding="utf-8")
    offenders, insertions, manual = plan_for(path)
    assert [o.kind for o in offenders] == ["helper"]
    assert len(insertions) == 1
    assert manual == []
    path.write_text(apply_insertions(source, insertions), encoding="utf-8")
    assert plan_for(path) == ([], [], [])


@pytest.mark.parametrize(("source", "args"), [
    ('git("ls-files", "--exclude", "-z")', ["ls-files", "--exclude", "-z"]),
    ('opt = "--exclude"\ngit("ls-files", opt, "-z")', ["ls-files", "--exclude", "-z"]),
    ('git("-c", "core.quotePath=false", "-c", "core.quotePath=true", "ls-files")',
     ["-c", "core.quotePath=false", "-c", "core.quotePath=true", "ls-files"]),
    ('git("ls-files", "-c", "core.quotePath=false", "Été.md")',
     ["ls-files", "-c", "core.quotePath=false", "Été.md"]),
])
def test_helper_fautif_quand_git_cite_le_chemin(repo, source, args):
    git_ok(repo, "config", "core.quotePath", "true")
    (repo / "Été.md").write_text("cours", encoding="utf-8")
    commit(repo, "cours")
    output = git_ok(repo, *args).stdout
    assert output.startswith('"') and output.endswith('"\n')

    path = repo / "organe.py"
    path.write_text(
        'import subprocess\ndef git(*args):\n    return subprocess.run(["git", *args])\n'
        + source, encoding="utf-8")
    offenses, insertions, manual = plan_for(path)
    assert [o.kind for o in offenses] == ["helper"]
    assert len(insertions) == 1
    assert manual == []


def test_double_tiret_comme_valeur_de_dash_c(repo):
    dossier = repo / "--"
    dossier.mkdir()
    (dossier / "Été.md").write_text("cours", encoding="utf-8")
    git_ok(repo, "config", "core.quotePath", "true")
    commit(repo, "cours")
    assert git_ok(repo, "-C", "--", "ls-files").stdout.startswith('"')
    source = 'import subprocess\nsubprocess.run(["git", "-C", "--", "ls-files"])'
    assert [o.kind for o in _probe(repo, source)] == ["literal"]


def test_witness_runner_exempte_seulement_s_il_injecte(tmp_path):
    """L'exemption d'un runner se mesure sur son corps, jamais sur son nom."""
    source = (
        'import subprocess\n'
        'def _run(argv):\n'
        '    return subprocess.run(["git", *argv])\n'
        '_run(["ls-files"])\n')
    assert [o.kind for o in _probe(tmp_path, source, runner="_run")] == ["runner"]
    injectant = source.replace('"git", *argv', '"git", "-c", "core.quotePath=false", *argv')
    assert _probe(tmp_path, injectant, runner="_run") == []


def test_witness_litteral_direct_echappe_pas_au_runner(tmp_path):
    """Un litteral donne a `subprocess` ne passe par aucun runner : faute."""
    source = (
        'import subprocess\n'
        'def _run(argv):\n'
        '    return subprocess.run(["git", "-c", "core.quotePath=false", *argv])\n'
        'subprocess.run(["git", "ls-files"])\n')
    offenders = _probe(tmp_path, source, runner="_run")
    assert [o.message for o in offenders] == ["litteral ligne 4"]


def test_witness_le_runner_declare_est_le_seul_exempte():
    """`INJECTING_RUNNERS` nomme des fichiers reels, et leur runner injecte."""
    for filename, runner in INJECTING_RUNNERS.items():
        path = next(p for p in invariant_files() if p.name == filename)
        offenders = _offenders_of(path)
        assert [o.kind for o in offenders] == [], (
            f"{filename} : exemption de `{runner}` perimee, "
            f"{[o.message for o in offenders]}")


# --------------------------------------------------------------------------
# Temoins : le predicat ne doit pas dependre du NOM du helper.
# Un wrapper `_git` emet exactement les memes chemins que `git` ; un predicat
# qui ne lisait que le nom litteral `git` le laissait VERT (angle mort mesure
# sur #32632, ou le fichier `check_rule_inventory.py` etait vert alors que son
# `_git` emettait des chemins cites).
# --------------------------------------------------------------------------

MUTANT_HELPER_RENOMME = (
    'import subprocess\n'
    'def _git(*args):\n'
    '    return subprocess.run(["git", *args])\n'
    '_git("ls-files")\n')


def test_witness_un_helper_renomme_rougit(tmp_path):
    """Un wrapper `_git` doit rougir comme un helper `git`."""
    offenders = _probe(tmp_path, MUTANT_HELPER_RENOMME)
    assert [o.kind for o in offenders] == ["helper"]
    assert "helper _git()" in offenders[0].message


def test_witness_un_helper_renomme_avec_le_drapeau_reste_vert(tmp_path):
    """Temoin negatif : le drapeau dans le litteral du helper le rend sur."""
    source = MUTANT_HELPER_RENOMME.replace(
        '"git", *args', '"git", "-c", "core.quotePath=false", *args')
    assert _probe(tmp_path, source) == []


def test_witness_le_reparateur_repare_un_helper_renomme(tmp_path):
    """Le reparateur doit corriger le wrapper renomme comme le helper `git`."""
    path = tmp_path / "audit.py"
    path.write_text(MUTANT_HELPER_RENOMME, encoding="utf-8")
    offenses, insertions, manual = plan_for(path)
    assert [o.kind for o in offenses] == ["helper"]
    assert len(insertions) == 1
    assert manual == []
    path.write_text(
        apply_insertions(MUTANT_HELPER_RENOMME, insertions), encoding="utf-8")
    assert plan_for(path) == ([], [], [])


def test_witness_le_runner_n_est_pas_signale_deux_fois(tmp_path):
    """Le runner declare est juge par SA regle : un seul signalement."""
    source = (
        'import subprocess\n'
        'def _run(argv):\n'
        '    return subprocess.run(["git", *argv])\n'
        '_run(["ls-files"])\n')
    assert [o.kind for o in _probe(tmp_path, source, runner="_run")] == ["runner"]


def test_witness_l_exemption_de_temoin_est_mesuree():
    """L'exemption d'un fichier de temoin tient a son assertion de citation.

    Un fichier de temoin DOUT reproduire la sortie citee ; s'il cesse de
    l'exiger, l'exemption est revoquee et l'invariant reclaimera ses
    helpers nus.
    """
    for filename in WITNESS_FILES:
        path = next(p for p in invariant_files() if p.name == filename)
        tree = ast.parse(path.read_text(encoding="utf-8"))
        assert has_citation_assertion(tree), (
            f"{filename} : n'asserte plus la sortie citee, "
            "l'exemption de temoin est perimee")


# --------------------------------------------------------------------------
# Acceptance COMPORTEMENTALE (#28809, tranche `scripts/ci/`) : le chemin REEL
# d'un fichier accentue doit etre ce que l'organe CONSOMME.
#
# L'invariant AST prouve que le drapeau est present dans le litteral ; il ne
# prouve pas que la commande, EXECUTEE, rend le chemin reel. Ce temoin
# rejoue la commande du site dans un depot de temoin et exige la forme
# reelle -- avec un CONTROLE NEGATIF par site : sans le drapeau, la meme
# commande rend la forme citee. Un site qui perdrait son drapeau rougit ici.
# --------------------------------------------------------------------------

# Les organes de la tranche : un par repertoire, une serie entiere par PR.
CI_ORGANS = [
    "ci/check_eol_blobs.py",
    "ci/codeql_changed_languages.py",
    "ci/creation_budget.py",
    "ci/fast_lane.py",
    "ci/quarto_render_scope.py",
    "ci/regen_quarto_render.py",
    "ci/select_tests.py",
]

# Les noms accentues du depot de temoin : le carnet accentue canonique
# (le cas fondateur de l'issue) plus un accentue par MOTIF rencontre dans les
# sites -- une commande scopee (`*.py`, `*_quarto.yml`, `*README.md`) doit
# trouver SON accentue.
ACCENTED_CANONICAL = ACCENTED


def _noms_accentues():
    noms = {ACCENTED_CANONICAL}
    for rel in CI_ORGANS:
        path = SCRIPTS_ROOT / rel
        for values, _ in _git_literal_sites(path):
            for value in values:
                if value and "*" in value and not value.startswith("-"):
                    noms.add(value.replace("*", "Créateur de mail personnalisé", 1))
    return sorted(noms)


# Les sous-commandes qui emettent des chemins.
_EMITTING_SUBCOMMANDS = ("diff", "ls-files", "ls-tree", "show")


def _git_literal_sites(path):
    """Les argv litteraux `git` d'un fichier : (liste des elements, ligne).

    Tout noeud `List` dont le premier element est la chaine `git` est un
    site -- que la liste soit passee a un appel ou assignee a une variable
    (`cmd = ["git", ...]` puis `subprocess.run(cmd)`) : la forme assignee
    etait invisible a une collecte limitee aux arguments d'appel.

    Tout element non litteral (Name, Starred, f-string, expression) vaut
    `None` : il sera ignore dans la commande rejouee. Les sites dont la
    sous-commande n'est pas connue (les helpers `git(*args)`) ne sont pas
    jouables ici -- ils restent couverts par l'invariant AST.
    """
    tree = ast.parse(path.read_text(encoding="utf-8"))
    sites = []
    for node in ast.walk(tree):
        if not isinstance(node, ast.List) or not node.elts:
            continue
        first = node.elts[0]
        if not (isinstance(first, ast.Constant) and first.value == "git"):
            continue
        values = []
        for elt in node.elts:
            if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                values.append(elt.value)
            else:
                values.append(None)
        sites.append((values, node.lineno))
    return sites


def _site_command(values, repo, base):
    """La commande du site, rejouable dans le depot de temoin.

    `None` = site non jouable (sous-commande inconnue). Pour `diff`, seuls
    `--name-only`, `--name-status` et `--diff-filter=AM` sont conserves --
    les autres filtres (`--diff-filter=U`, `--find-renames`) sont retires,
    le depot de temoin n'ayant ni conflit ni renommage -- et la plage de
    revisions du site est rejouee en `<base> HEAD`.
    """
    head = ["git"]
    rest = []
    index = 1
    while index < len(values):
        value = values[index]
        if value is None:
            index += 1
            continue
        if value == "-c" and index + 1 < len(values) and values[index + 1]:
            head += ["-c", values[index + 1]]
            index += 2
            continue
        if value == "-C":
            head += ["-C", str(repo)]
            index += 2
            continue
        if value.startswith("-"):
            head.append(value)
            index += 1
            continue
        rest = [item for item in values[index:] if item is not None]
        break
    if not rest:
        return None
    sub = rest[0]
    if sub not in _EMITTING_SUBCOMMANDS:
        return None
    args = [sub]
    if sub == "diff":
        args += [item for item in rest[1:]
                 if item in ("--name-only", "--name-status", "--diff-filter=AM")]
        args += [base, "HEAD"]
    elif sub == "ls-files":
        if "--eol" in rest:
            args.append("--eol")
        motifs = [item for item in rest[1:] if "*" in item]
        if motifs:
            args += ["--", motifs[-1]]
    elif sub == "ls-tree":
        if "-r" in rest:
            args.append("-r")
        if "--name-only" in rest:
            args.append("--name-only")
        args.append("HEAD")
    elif sub == "show":
        # Les `show` de la tranche lisent un contenu `<rev>:<chemin>` et
        # n'emettent aucun chemin ; seule la forme `--name-only` est de la
        # classe.
        if "--name-only" not in rest:
            return None
        args.append("--name-only")
        args.append("HEAD")
    return head + args


def _sans_le_drapeau(command):
    """La meme commande sans le drapeau : elle DOIT rendre la forme citee."""
    out = []
    index = 0
    while index < len(command):
        if command[index] == "-c" and index + 1 < len(command):
            index += 2
            continue
        out.append(command[index])
        index += 1
    return out


def _render(repo, command):
    return subprocess.run(command, cwd=repo, capture_output=True,
                          encoding="utf-8").stdout


@pytest.fixture
def repo_accente(repo):
    """Un depot de temoin : des fichiers accentues, modifies apres la base."""
    for name in _noms_accentues():
        repo.joinpath(name).write_text("contenu\n", encoding="utf-8")
    git_ok(repo, "config", "core.quotePath", "true")
    base = commit(repo, "base accentue")
    repo.joinpath(ACCENTED_CANONICAL).write_text("contenu modifie\n",
                                                 encoding="utf-8")
    commit(repo, "head accentue")
    return repo, base


def _sites_de_la_tranche():
    """(organe, valeurs, ligne) pour les sites JOUABLES de la tranche.

    Un site `git show <rev>:<chemin>` lit le CONTENU d'un fichier a une
    revision : il n'emet aucun chemin, il n'est donc pas de la classe (le
    chemin y vient de l'appelant, deja reel).
    """
    found = []
    for rel in CI_ORGANS:
        path = SCRIPTS_ROOT / rel
        for values, line in _git_literal_sites(path):
            if _site_command(values, Path("."), "BASE") is None:
                continue
            found.append((rel, values, line))
    return found


def _id_du_site(item):
    return f"{item[0]}:{item[2]}"


@pytest.mark.parametrize(
    "site",
    _sites_de_la_tranche(),
    ids=_id_du_site,
)
def test_le_site_lit_le_chemin_accentue_reel(repo_accente, site):
    """La commande du site rend le chemin REEL, pas sa forme citee."""
    rel, values, line = site
    repo, base = repo_accente
    command = _site_command(values, repo, base)
    output = _render(repo, command)
    lus = [name for name in _noms_accentues() if name in output]
    assert lus, (
        f"{rel}:{line} : aucun chemin accentue rendu tel quel par "
        f"{' '.join(command)} -- sortie : {output!r}")
    assert "\\303" not in output, (
        f"{rel}:{line} : chemin accentue CITE dans la sortie : {output!r}")


@pytest.mark.parametrize(
    "site",
    _sites_de_la_tranche(),
    ids=_id_du_site,
)
def test_le_controle_negatif_rend_la_forme_citee(repo_accente, site):
    """Sans le drapeau, la meme commande rend la forme citee.

    Le controle est joue PAR SITE, sur la commande reconstruite par
    `_site_command` puis debarrassee du drapeau par `_sans_le_drapeau` :
    c'est ce qui rend le temoin ci-dessus probant -- si le drapeau cessait
    d'etre porte par un site, le test echouerait sur la forme citee.
    """
    rel, values, line = site
    repo, base = repo_accente
    command = _site_command(values, repo, base)
    assert command is not None  # les sites non jouables sont deja ecartes
    sans = _sans_le_drapeau(command)
    output = _render(repo, sans)
    assert "\\303" in output, (
        f"{rel}:{line} : sans le drapeau, la sortie ne cite plus les "
        f"chemins accentues : {output!r} -- le controle negatif de ce site "
        "ne prouverait plus rien")


def test_chaque_organe_de_la_tranche_a_un_site_jouable():
    """Anti-vacuite : les sept organes de la tranche sont couverts."""
    covered = {rel for rel, _, _ in _sites_de_la_tranche()}
    for rel in CI_ORGANS:
        assert rel in covered, f"{rel} : aucun site jouable dans la tranche"
