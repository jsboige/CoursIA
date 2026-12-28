"""Tests de scripts/ci/flat_dirs/check_flat_dirs.py (#30186, tranche T0).

L'organe mesure deux choses : le **compte** de fichiers directs par
repertoire, et le **cliquet** « une PR n'aplatit pas un repertoire ».

Les tests couvrent les trois cotes de l'organe :

- les **temoins positifs** : un ajout dans un repertoire `structure` est
  trouve, avec la preuve nommee ;
- les **temoins negatifs** : un rangement (deplacement dans un sous-dossier)
  est vert, les politiques `plate-par-conception` et `perimetre-autre-epic`
  ne rougissent jamais ;
- le **temoin d'inertie** : le controle positif du self-test de l'organe
  doit mordre (un organe qui ne detecte plus rien rendrait le meme verdict
  qu'un depot sain).

Les comptes reels du depot ne sont pas figes ici : ils changent a chaque
apport. Ce qui est fige, c'est la **forme** de la mesure et le verdict du
cliquet.
"""

import json
import pathlib
import subprocess
import sys

import pytest

ICI = pathlib.Path(__file__).resolve().parent
FLAT_DIRS = ICI.parent / "flat_dirs"
sys.path.insert(0, str(FLAT_DIRS))

import check_flat_dirs as C  # noqa: E402


ARBRES = [
    "scripts/ci/a.py",
    "scripts/ci/b.py",
    "scripts/ci/family/c.py",
    "scripts/ci/family/d.py",
    "scripts/ci/family/deep/e.py",
    "scripts/other/x.py",
    "docs/reference/d.md",
]


# ---------------------------------------------------------------------------
# Recensement
# ---------------------------------------------------------------------------

def test_collect_separe_directs_et_sous_repertoires():
    directs, sous = C.collect(ARBRES, "scripts/ci")
    assert directs == ["scripts/ci/a.py", "scripts/ci/b.py"]
    assert sous == {"family": 3}


def test_un_fichier_imbrique_ne_compte_pas_comme_direct():
    directs, _ = C.collect(ARBRES, "scripts/ci")
    assert "scripts/ci/family/c.py" not in directs


def test_les_chemins_windows_sont_normalises():
    directs, _ = C.collect(["scripts\\ci\\a.py"], "scripts/ci")
    assert directs == ["scripts/ci/a.py"]


def test_le_recensement_porte_le_plus_gros_sous_repertoire():
    lignes = C.census(ARBRES)
    entree = next(row for row in lignes if row["path"] == "scripts/ci")
    assert entree["direct"] == 2
    assert entree["subdirs"] == 1
    assert entree["largest_subdir"] == "family"
    assert entree["largest_subdir_files"] == 3


def test_le_recensement_couvre_tous_les_repertoires_declares():
    chemins = {row["path"] for row in C.census(ARBRES)}
    assert chemins == {measured.path for measured in C.MEASURED_DIRS}


def test_chaque_repertoire_porte_une_politique_connue():
    politiques = {C.POLICY_STRUCTURE, C.POLICY_FLAT_BY_DESIGN, C.POLICY_OTHER_EPIC}
    for measured in C.MEASURED_DIRS:
        assert measured.policy in politiques
        assert measured.note.strip()


# ---------------------------------------------------------------------------
# Cliquet
# ---------------------------------------------------------------------------

def test_un_ajout_direct_dans_un_repertoire_structure_est_trouve():
    lignes = C.findings(ARBRES, ARBRES + ["scripts/ci/nouveau.py"])
    assert len(lignes) == 1
    assert lignes[0]["path"] == "scripts/ci"
    assert lignes[0]["delta"] == 1
    assert lignes[0]["added"] == ["scripts/ci/nouveau.py"]


def test_un_rangement_dans_un_sous_repertoire_est_vert():
    ranges = [path for path in ARBRES if path != "scripts/ci/a.py"]
    ranges.append("scripts/ci/family/a.py")
    assert C.findings(ARBRES, ranges) == []


def test_les_politiques_exclues_ne_rougissent_jamais():
    # twin_pairs.d n'est plus parmi les politiques exclues : la migration
    # miroir (#31742) l'a passe en POLICY_STRUCTURE. Le cliquet escorte le
    # deplacement (pas de retour au plat) ; un ajout direct y est desormais un
    # finding, couvert par le test generique sur les repertoires structure.
    ajouts = [
        "scripts/tests/ajout.py",
        "scripts/notebook_tools/tests/ajout.py",
        ".github/workflows/ajout.yml",
    ]
    assert C.findings([], ajouts) == []


def test_une_fiche_de_paire_a_plat_est_signalee_mais_pas_sous_une_famille():
    """`twin_pairs.d` est structure (#31742) : une fiche neuve se pose
    sous `<famille>/`, jamais a plat. Le cliquet le rend rouge."""
    base = ["scripts/notebook_tools/twin_pairs.d/famille/existante.yaml"]
    a_plat = base + ["scripts/notebook_tools/twin_pairs.d/ajout.yaml"]
    lignes = C.findings(base, a_plat)
    assert len(lignes) == 1
    assert lignes[0]["path"] == "scripts/notebook_tools/twin_pairs.d"
    assert lignes[0]["added"] == ["scripts/notebook_tools/twin_pairs.d/ajout.yaml"]
    sous_famille = base + [
        "scripts/notebook_tools/twin_pairs.d/famille/autre.yaml"]
    assert C.findings(base, sous_famille) == []


def test_un_repertoire_structure_non_touche_ne_produit_pas_de_finding():
    lignes = C.findings(ARBRES, ARBRES)
    assert lignes == []


def test_le_cliquet_ne_depend_pas_du_ordre_des_chemins():
    lignes = C.findings(ARBRES, list(reversed(ARBRES)) + ["scripts/ci/nouveau.py"])
    assert len(lignes) == 1
    assert lignes[0]["added"] == ["scripts/ci/nouveau.py"]


# ---------------------------------------------------------------------------
# Git : la mesure porte sur l'ecart reel
# ---------------------------------------------------------------------------

def _depot_temporaire(tmp_path):
    """Un depot git minimal, avec un commit de base et un commit de tete."""
    root = tmp_path / "depot"
    root.mkdir()
    subprocess.run(["git", "-C", str(root), "init", "-q"], check=True)
    subprocess.run(["git", "-C", str(root), "config", "user.email", "test@example.com"],
                   check=True)
    subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"], check=True)
    (root / "scripts" / "ci").mkdir(parents=True)
    (root / "scripts" / "ci" / "existant.py").write_text("x = 1\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True, capture_output=True)
    subprocess.run(["git", "-C", str(root), "commit", "-q", "-m", "base"],
                   check=True, capture_output=True)
    return root


def test_files_at_lit_les_fichiers_d_une_ref(tmp_path):
    root = _depot_temporaire(tmp_path)
    fichiers = C.files_at("HEAD", cwd=str(root))
    assert "scripts/ci/existant.py" in fichiers


def test_resolve_base_tombe_sur_le_merge_base(tmp_path):
    root = _depot_temporaire(tmp_path)
    base = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                          check=True, capture_output=True, text=True,
                          encoding="utf-8", errors="replace").stdout.strip()
    (root / "scripts" / "ci" / "ajout.py").write_text("y = 2\n", encoding="utf-8")
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True, capture_output=True)
    subprocess.run(["git", "-C", str(root), "commit", "-q", "-m", "tete"],
                   check=True, capture_output=True)
    proc = subprocess.run(
        [sys.executable, str(FLAT_DIRS / "check_flat_dirs.py"), "--json", base],
        cwd=str(root), capture_output=True, text=True, encoding="utf-8",
    )
    assert proc.returncode == 1, proc.stderr
    charge = C.json.loads(proc.stdout)
    assert charge["base"] == base
    tailles = {row["path"]: row["direct"] for row in charge["directories"]}
    assert tailles["scripts/ci"] == 2
    ajout = next(row for row in charge["findings"] if row["path"] == "scripts/ci")
    assert ajout["added"] == ["scripts/ci/ajout.py"]


def test_le_mode_inventaire_ne_echoue_jamais(tmp_path):
    root = _depot_temporaire(tmp_path)
    proc = subprocess.run(
        [sys.executable, str(FLAT_DIRS / "check_flat_dirs.py"), "--all", "--json"],
        cwd=str(root), capture_output=True, text=True, encoding="utf-8",
    )
    assert proc.returncode == 0, proc.stderr
    charge = C.json.loads(proc.stdout)
    tailles = {row["path"]: row["direct"] for row in charge["directories"]}
    assert tailles["scripts/ci"] == 1


# ---------------------------------------------------------------------------
# Temoin d'inertie de l'organe
# ---------------------------------------------------------------------------

def test_le_self_test_de_l_organe_mord():
    proc = subprocess.run(
        [sys.executable, str(FLAT_DIRS / "check_flat_dirs.py"), "--self-test"],
        capture_output=True, text=True, encoding="utf-8",
    )
    assert proc.returncode == 0, proc.stderr
    assert "self-test ok" in proc.stdout


def test_canon_du_commit_et_noms_neufs_seuls(tmp_path):
    root = _depot_temporaire(tmp_path)
    workflows = root / ".github/workflows"
    workflows.mkdir(parents=True)
    (workflows / "historique.yml").touch()
    canon = {
        "directories": [
            {"path": "scripts/ci", "max_direct_files": 0},
            {"path": ".github/workflows", "flat_by_constraint": True, "max_direct_files": 0},
            {"path": "scripts/tests", "out_of_scope": True, "max_direct_files": 0},
            {"path": "registre", "exception": "flat_by_design", "max_direct_files": 0},
        ],
        "workflow_prefix_register": {"prefixes": [{"prefix": "ci"}], "renaming_debt": {"files": 1}},
    }
    path = root / C.CANON_PATH
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps(canon), encoding="utf-8")
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    subprocess.run(["git", "commit", "-qm", "canon initial"], cwd=root, check=True)

    canon["workflow_prefix_register"]["prefixes"].append({"prefix": "cours"})
    path.write_text(json.dumps(canon), encoding="utf-8")
    for name in ("cours-rejeu.yml", "hors-rejeu.yml", "ci-.yml", "ci-valide.yaml", "notes.md"):
        (workflows / name).touch()
    for ignored in ("scripts/tests/f.py", "registre/entree.yml", ".github/workflows/sous/ignore.yml"):
        target = root / ignored
        target.parent.mkdir(parents=True, exist_ok=True)
        target.touch()
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    subprocess.run(["git", "commit", "-qm", "nouveau domaine et workflows"], cwd=root, check=True)
    # Une édition locale non indexée ne doit pas changer le verdict du commit.
    path.write_text("{}", encoding="utf-8")
    cli = [sys.executable, str(FLAT_DIRS / "check_flat_dirs.py")]
    proc = subprocess.run([*cli, "HEAD^", "--json"], cwd=root, check=True,
                          capture_output=True, text=True, encoding="utf-8")
    report = json.loads(proc.stdout)["canon"]
    assert report["exceeded"] == [{"path": "scripts/ci", "direct": 1, "limit": 0}]
    new = [".github/workflows/" + n for n in ("ci-.yml", "ci-valide.yaml", "hors-rejeu.yml")]
    assert report["new_workflows_outside_register"] == new
    assert report["workflows_outside_register"] == sorted([*new, ".github/workflows/historique.yml"])
    assert report["declared_workflow_debt"] == 1

    text = subprocess.run([*cli, "HEAD^"], cwd=root, check=True, capture_output=True,
                          text=True, encoding="utf-8").stdout
    assert "scripts/ci : 1 (seuil de fichiers directs : 0)" in text
    assert "Nouveau workflow hors registre : .github/workflows/hors-rejeu.yml" in text
    assert ".github/workflows/historique.yml" not in text
    index = subprocess.run([*cli, "--all", "--json"], cwd=root, check=True, capture_output=True,
                           text=True, encoding="utf-8")
    inventory = json.loads(index.stdout)["canon"]
    assert inventory["workflows_outside_register"] == report["workflows_outside_register"]
    assert inventory["new_workflows_outside_register"] is None


@pytest.mark.skipif(sys.platform == "win32", reason="noms de fichiers réservés sur Windows")
def test_la_cli_conserve_les_noms_git_litteraux_dans_la_tete_et_l_index(tmp_path):
    root = _depot_temporaire(tmp_path)
    path = root / C.CANON_PATH
    path.parent.mkdir(parents=True)
    path.write_text(json.dumps({
        "directories": [],
        "workflow_prefix_register": {"prefixes": [{"prefix": "ci"}], "renaming_debt": {"files": 0}},
    }), encoding="utf-8")
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    subprocess.run(["git", "commit", "-qm", "canon"], cwd=root, check=True)

    workflows = root / ".github/workflows"
    workflows.mkdir(parents=True)
    names = ['hors"nom.yml', r"hors\nom.yml", "hors\nnom.yml", "hors\rnom.yml"]
    for name in names:
        (workflows / name).touch()
    # Le premier nom est un fichier à la racine et le second ne finit pas par .yml.
    (root / r".github\workflows\faux.yml").touch()
    (workflows / "ignore.yml ").touch()
    subprocess.run(["git", "add", "."], cwd=root, check=True)
    subprocess.run(["git", "commit", "-qm", "noms Git littéraux"], cwd=root, check=True)

    expected = sorted(".github/workflows/" + n for n in names)
    cli = [sys.executable, str(FLAT_DIRS / "check_flat_dirs.py"), "--json"]
    for arg in ("HEAD^", "--all"):
        proc = subprocess.run([*cli, arg], cwd=root, capture_output=True, check=True)
        report = json.loads(proc.stdout)
        assert report["canon"]["workflows_outside_register"] == expected
        row = next(r for r in report["directories"] if r["path"] == ".github/workflows")
        assert row["direct"] == len(names) + 1
        if arg == "HEAD^":
            assert report["canon"]["new_workflows_outside_register"] == expected
