"""Tests de l'organe de recensement des lectures hors filtre (#31204, volet b).

Le temoin : la correction doit se voir dans le RAPPORT de l'organe (les
plages de chemins lues hors filtre), pas dans un simple code de sortie.
"""
from __future__ import annotations

import fnmatch
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import census_test_reads_outside_filter as organ  # noqa: E402


WORKFLOW_TEXT = """name: exemple
on:
  push:
    branches: [main]
  pull_request:
    types: [opened]
    paths:
      - 'scripts/**'
      - 'tests/**'
      - 'pytest.ini'
      # un commentaire
      - 'docs/reference/registre.yaml'
  schedule:
    - cron: '47 03 * * *'
jobs: {}
"""

PYTEST_TEXT = """          rc=0
          if [ "$SCOPE_MODE" = "restricted" ]; then
            python scripts/ci/xdist_watchdog.py -- pytest $SUITES || rc=$?
          else
            pytest \\
            scripts/tests \\
            scripts/ci/tests \\
            tests \\
            MyIA.AI.Notebooks/GameTheory/tests \\
            -n "$xdist_n" --dist loadscope --tb=short -q -p shard_pytest_paths || rc=$?
          fi
"""


def test_le_filtre_du_bloc_pull_request_est_seul_lu():
    motifs = organ.parse_workflow_filter(WORKFLOW_TEXT)
    assert "scripts/**" in motifs
    assert "docs/reference/registre.yaml" in motifs
    # le bloc push n'a pas de paths: ici ; aucun motif ne doit en venir
    assert "branches" not in motifs
    assert len(motifs) == 4


def test_les_cibles_du_bloc_pytest_litteral_sont_extraites():
    cibles = organ.parse_pytest_targets(PYTEST_TEXT)
    assert "scripts/tests" in cibles
    assert "tests" in cibles
    assert "MyIA.AI.Notebooks/GameTheory/tests" in cibles
    # la branche restreinte ($SUITES) n'est pas une cible litterale
    assert not any("SUITES" in c for c in cibles)


def test_un_motif_recouvre_les_fichiers_de_son_dossier():
    motifs = ["scripts/**", "docs/reference/registre.yaml"]
    assert organ.covered("scripts/tests/x.py", motifs)
    assert organ.covered("docs/reference/registre.yaml", motifs)
    assert not organ.covered("docs/reference/autre.yaml", motifs)
    assert not organ.covered("MyIA.AI.Notebooks/x.ipynb", motifs)


def test_la_semantique_est_celle_de_github_pas_celle_de_fnmatch():
    """Le matcher imite la fiche officielle des motifs de filtre.

    `fnmatch` traduit `*` en `.*` : `*` y traverse `/`, la ou GitHub
    s'arrete au separateur. Un motif trop large **masque** un angle mort
    (faux negatif), c'est le sens de l'erreur le plus dangereux ici : la
    dette qu'on ne voit pas est celle qu'on laisse grossir.

    Les cas ci-dessous sont les regles de la fiche officielle
    (verifiees le 2026-12-15) ; chacun est oppose a `fnmatch` pour que la
    difference reste lisible.
    """
    # `*` ne traverse PAS `/`
    assert not organ.covered("scripts/x/a.py", ["scripts/*"])
    assert fnmatch.fnmatch("scripts/x/a.py", "scripts/*")  # le piege

    # `**` traverse `/`
    assert organ.covered("scripts/x/a.py", ["scripts/**"])

    # `**/` : zero ou plus repertoires
    assert organ.covered("a.yml", ["**/*.yml"])
    assert organ.covered("x/y/a.yml", ["**/*.yml"])

    # un motif SANS `/` porte sur le NOM du fichier, a tout niveau
    assert organ.covered("pytest.ini", ["pytest.ini"])
    assert organ.covered("scripts/pytest.ini", ["pytest.ini"])

    # la casse compte (GitHub est sensible a la casse ; `fnmatch` sous
    # Windows ne l'est pas)
    assert not organ.covered("Scripts/a.py", ["scripts/**"])


def test_un_motif_negatif_annule_le_motif_positif():
    """Un motif prefixe par `!` annule les motifs positifs qui le precedent."""
    motifs = ["scripts/**", "!scripts/tests/**"]
    assert organ.covered("scripts/ci/x.py", motifs)
    assert not organ.covered("scripts/tests/x.py", motifs)


def test_le_litteral_se_resout_par_racine_et_par_dossier():
    connus = {
        "docs/README.md",
        "scripts/tests/README.md",
        "MyIA.AI.Notebooks/GenAI/README.md",
    }
    par_racine = organ._resolve("docs/README.md", "scripts/tests/test_x.py", connus)
    assert ("docs/README.md", "racine") in par_racine
    par_dossier = organ._resolve("README.md", "scripts/tests/test_x.py", connus)
    assert ("scripts/tests/README.md", "dossier") in par_dossier


def test_seul_un_fichier_de_test_est_une_lecture():
    assert organ._is_test_file("scripts/tests/test_x.py")
    assert organ._is_test_file("scripts/tests/x_test.py")
    assert not organ._is_test_file("scripts/tests/baseline_x.json")
    assert not organ._is_test_file("scripts/tests/fixtures/data.yaml")


def test_les_valeurs_attendues_d_un_assert_ne_sont_pas_des_lectures():
    """#34920 : la droite d'un `==` d'assert est une valeur attendue.

    La comparaison multi-lignes suit l'equilibrage des crochets ; le
    membre gauche d'un assert et les comparaisons hors assert restent
    mesures.
    """
    lignes = [
        '    rapport = _oversight(tmp_path, "x", "Oversight")',
        '    assert rapport["orphelins_total"] == 0',
        '    assert rapport["supports_declares"] == [',
        '        "MyIA.AI.Notebooks/Serie/attendu-un.py",',
        '        "MyIA.AI.Notebooks/Serie/attendu-deux.py",',
        "    ]",
        '    assert Path("docs/lu-par-l-assert.md").exists()',
        '    if chemin == "docs/lu-par-un-if.md":',
        "        pass",
        '    assert rapport["cles"] == ["a[b", "docs/lu-apres-bracket.md"]',
    ]
    ranges = organ._expected_rhs_ranges(lignes)
    # ligne 2 (index 1) : 0 a droite du ==, pas de litteral de chemin
    # (etendue exacte du litteral, mesuree par l'AST -- l'ancien balayage
    # positionnel couvrait jusqu'a la fin de ligne)
    assert ranges[1] == [(41, 42)]
    # lignes 2-5 : toute la liste attendue est ignoree
    # (debut exact du `[`, mesure AST -- l'ancien balayage partait de
    # l'espace qui suit le `==`)
    assert ranges[2] == [(43, 44)]
    assert ranges[3] == [(0, len(lignes[3]))]
    assert ranges[4] == [(0, len(lignes[4]))]
    assert ranges[5] == [(0, 5)]
    # membre gauche d'un assert : rien n'est ignore
    assert ranges[6] == []
    # comparaison hors assert : rien n'est ignore
    assert ranges[7] == []
    assert ranges[8] == []
    # crochet dans une chaine attendue : la plage couvre jusqu'a la
    # fermeture de la liste (fin exclusive = indice du `]`)
    assert ranges[9] == [(30, 65)]


def test_une_lecture_a_droite_du_egal_egal_reste_mesuree():
    """P2-1 de la review de #35033 : la position a droite du `==` ne dit
    pas si c'est une lecture. Un appel, un nom ou un acces a droite du
    `==` n'est PAS une valeur attendue : rien n'est soustrait.
    """
    lignes = [
        '    assert attendu == json.load(open("docs/lu-a.md"))',
        '    assert attendu == Path("docs/lu-b.md").read_text()',
        '    assert attendu == CHEMIN_ESPER',
        '    assert attendu == (',
        '        json.load(open("docs/lu-c.md"))',
        '    )',
        '    assert attendu == ["docs/attendu.md"]',
        '    assert attendu == -3',
    ]
    ranges = organ._expected_rhs_ranges(lignes)
    # appels et nom a droite du == : aucune plage ignoree
    assert ranges[0] == []
    assert ranges[1] == []
    assert ranges[2] == []
    assert ranges[3] == []
    assert ranges[4] == []
    assert ranges[5] == []
    # litteraux purs : soustraits
    assert ranges[6] != []
    assert ranges[7] != []


def test_un_crochet_orphelin_dans_un_commentaire_ne_aveugle_pas_la_suite():
    """P2-2 de la review de #35033 : un `(` non ferme dans un commentaire
    laissait l'ancien balayage en mode « valeur attendue » pour le reste
    du fichier. L'AST ignore les commentaires par construction.
    """
    lignes = [
        '    assert attendus == [',
        '        "docs/attendu-c.md",  # cas 3 (',
        '    ]',
        '    assert Path("docs/lu-c.md").exists()',
        '    assert Path("docs/lu-c2.md").exists()',
        '    x = lire("docs/lu-c3.md")',
    ]
    ranges = organ._expected_rhs_ranges(lignes)
    assert ranges[0] != []
    assert ranges[1] != []
    assert ranges[2] != []
    assert ranges[3] == []
    assert ranges[4] == []
    assert ranges[5] == []


def test_le_recensement_exclut_les_valeurs_attendues_sans_cacher_les_lectures(
        tmp_path):
    """Temoignage de bout en bout (#34920 / #34750).

    Un depot temporaire : un test compare une liste de chemins attendus
    (fixture synthetique) et lit un fichier sur le membre gauche d'un
    assert. Seule la lecture est un angle mort.
    """
    depot = tmp_path / "depot"
    depot.mkdir()
    (depot / ".github" / "workflows").mkdir(parents=True)
    (depot / "scripts" / "tests").mkdir(parents=True)
    (depot / "docs").mkdir(parents=True)
    (depot / "docs" / "lu-par-l-assert.md").write_text("x\n", encoding="utf-8")
    (depot / "docs" / "attendu.md").write_text("x\n", encoding="utf-8")

    (depot / ".github" / "workflows" / "scripts-tests.yml").write_text(
        "name: t\n"
        "on:\n"
        "  pull_request:\n"
        "    paths:\n"
        "      - 'scripts/**'\n"
        "jobs:\n"
        "  t:\n"
        "    steps:\n"
        "      - run: |\n"
        "          pytest \\\n"
        "            scripts/tests \\\n",
        encoding="utf-8",
    )
    (depot / "scripts" / "tests" / "test_attentes.py").write_text(
        "from pathlib import Path\n"
        "\n"
        "def test_attentes():\n"
        '    assert rapport() == [\n'
        '        "docs/attendu.md",\n'
        "    ]\n"
        '    assert Path("docs/lu-par-l-assert.md").exists()\n',
        encoding="utf-8",
    )

    def _git(*args: str) -> None:
        subprocess.run(["git", "-C", str(depot), *args], check=True,
                       capture_output=True, text=True, encoding="utf-8")

    _git("init", "-q")
    _git("config", "user.email", "t@t.t")
    _git("config", "user.name", "t")
    _git("add", "-A")
    _git("commit", "-q", "-m", "init")

    rapport = organ.census(depot, "HEAD")
    paires = {(b["test"], b["path"]) for b in rapport["blind_spots"]}
    assert ("scripts/tests/test_attentes.py", "docs/lu-par-l-assert.md") in paires
    assert ("scripts/tests/test_attentes.py", "docs/attendu.md") not in paires
    assert rapport["blind_count"] == 1


def test_le_workflow_reel_expose_le_filtre_et_les_cipes():
    """Le filtre reel et les cibles reelles sont lus (garde de derive)."""
    texte = (REPO_ROOT / ".github" / "workflows" / "scripts-tests.yml").read_text(
        encoding="utf-8")
    motifs = organ.parse_workflow_filter(texte)
    cibles = organ.parse_pytest_targets(texte)
    assert "scripts/**" in motifs
    assert "tests/**" in motifs
    assert "scripts/tests" in cibles
    assert "tests" in cibles
    # le bloc litteral est long : une regression du parseur se verrait ici
    assert len(cibles) >= 30


@pytest.mark.skipif(
    subprocess.run(["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
                   capture_output=True).returncode != 0,
    reason="pas un depot git",
)
def test_le_recensement_trouve_un_angle_mort_connu():
    """Le temoin : un test collecte lit un fichier que le filtre ne couvre pas.

    Angle mort mesure : `scripts/lean/tests/test_check_lean_derived_pages.py`
    lit `docs/reference/lean-material-map.md`, que le filtre `paths:` de la
    jambe Scripts Tests ne couvre pas -> une PR qui ne touche que ce
    document ne declenche pas le test qui le verifie.
    """
    rapport = organ.census(REPO_ROOT, "HEAD")
    paires = {(b["test"], b["path"]) for b in rapport["blind_spots"]}
    assert ("scripts/lean/tests/test_check_lean_derived_pages.py",
            "docs/reference/lean-material-map.md") in paires
    assert rapport["blind_count"] > 0


def test_la_baseline_tolere_le_connu_et_signale_le_neuf(tmp_path):
    rapport = organ.census(REPO_ROOT, "HEAD")
    base = tmp_path / "base.json"
    base.write_text(json.dumps(organ.baseline_payload(rapport), ensure_ascii=False),
                    encoding="utf-8")
    # la comparaison se fait par les fonctions pures
    connus = {(b["test"], b["path"], b["resolution"])
              for b in json.loads(base.read_text(encoding="utf-8"))["blind_spots"]}
    nouveaux = [b for b in rapport["blind_spots"]
                if (b["test"], b["path"], b["resolution"]) not in connus]
    assert nouveaux == []
    # un angle mort neuf sort du lot connu
    tranche = {"test": "scripts/tests/test_fictif.py", "path": "docs/fictif.md",
               "resolution": "racine"}
    assert (tranche["test"], tranche["path"], tranche["resolution"]) not in connus


def test_le_cliquet_mord_quand_un_angle_mort_neuf_apparait(tmp_path):
    """Le mutant du cliquet : une lecture hors filtre nouvelle fait rougir.

    Hermes n'a pas rejoue ce chemin (« la branche `return 1` est lue dans
    le code, pas exerce ») ; il est exerce ici, sur un depot temporaire
    ou la seule difference avec l'arbre reel est le fichier de test qui
    lit un chemin que le filtre ne couvre pas.
    """
    depot = tmp_path / "depot"
    depot.mkdir()
    (depot / ".github" / "workflows").mkdir(parents=True)
    (depot / "scripts" / "tests").mkdir(parents=True)
    (depot / "docs").mkdir(parents=True)
    (depot / "docs" / "lu-par-le-test.md").write_text("x\n", encoding="utf-8")

    (depot / ".github" / "workflows" / "scripts-tests.yml").write_text(
        "name: t\n"
        "on:\n"
        "  pull_request:\n"
        "    paths:\n"
        "      - 'scripts/**'\n"
        "jobs:\n"
        "  t:\n"
        "    steps:\n"
        "      - run: |\n"
        "          pytest \\\n"
        "            scripts/tests \\\n",
        encoding="utf-8",
    )
    (depot / "scripts" / "tests" / "test_lecteur.py").write_text(
        'CHEMIN = "docs/lu-par-le-test.md"\n', encoding="utf-8")

    def _git(*args: str) -> None:
        subprocess.run(["git", "-C", str(depot), *args], check=True,
                       capture_output=True, text=True, encoding="utf-8")

    _git("init", "-q")
    _git("config", "user.email", "t@t.t")
    _git("config", "user.name", "t")
    _git("add", "-A")
    _git("commit", "-q", "-m", "init")

    organ_file = REPO_ROOT / "scripts" / "ci" / "census_test_reads_outside_filter.py"
    env = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "scripts" / "ci")}

    # 1. sans baseline : l'angle mort est signale, mais le pas est vert
    #    (une baseline est ce qui rend le neuf ROUGE).
    r0 = subprocess.run(
        [sys.executable, str(organ_file), "--repo-root", str(depot), "--ref", "HEAD"],
        capture_output=True, text=True, encoding="utf-8", env=env)
    assert r0.returncode == 0
    assert "docs/lu-par-le-test.md" in r0.stdout

    # 2. avec une baseline qui ne contient pas cette lecture : rc=1
    base = tmp_path / "base.json"
    base.write_text(json.dumps({"ref": "HEAD", "blind_spots": []},
                               ensure_ascii=False), encoding="utf-8")
    r1 = subprocess.run(
        [sys.executable, str(organ_file), "--repo-root", str(depot), "--ref", "HEAD",
         "--baseline", str(base)],
        capture_output=True, text=True, encoding="utf-8", env=env)
    assert r1.returncode == 1, r1.stdout + r1.stderr
    assert "NOUVEAU" in r1.stdout

    # 3. avec la baseline complete : rc=0
    r2 = subprocess.run(
        [sys.executable, str(organ_file), "--repo-root", str(depot), "--ref", "HEAD",
         "--write-baseline", str(base)],
        capture_output=True, text=True, encoding="utf-8", env=env)
    assert r2.returncode == 0
    r3 = subprocess.run(
        [sys.executable, str(organ_file), "--repo-root", str(depot), "--ref", "HEAD",
         "--baseline", str(base)],
        capture_output=True, text=True, encoding="utf-8", env=env)
    assert r3.returncode == 0, r3.stdout + r3.stderr
