"""Tests de la COUCHE D'INVENTAIRE des testpaths (#26364, tranche T7).

`scripts/check_testpaths_coverage.py` (l'organe) MESURE : il lit l'arbre,
les workflows et les fichiers de test. Ce qui se DÉCIDE là-dessus -- les
dossiers de tests qu'aucune déclaration ne surveille, les basenames de
modules portés par deux répertoires, la couverture par fichier, le ratchet
de dette, les périmètres `test-cwd` -- vit désormais dans
`scripts/testpaths_inventory.py`, un module PUR.

Ces tests verrouillent :

  * la PURETÉ du module, sur son ARBRE SYNTAXTIQUE, avec son TÉMOIN NÉGATIF
    (un module qui imprime, qui lit un fichier ou qui lit l'horloge est
    refusé par le MÊME contrôle -- un contrôle qui ne mord pas ne prouve
    rien) ;
  * la COUPE des blocs `run:` : ce qui est couvert, ce qui n'est qu'un floor
    de collecte ;
  * l'INVENTAIRE des dossiers : surveillé, partiellement surveillé, trou ;
  * les BASENAMES dupliqués, l'exemption `__init__.py` / `conftest.py` et la
    tolérance de la paire entièrement exclue ;
  * la COUVERTURE par fichier : joué, exclu, non joué, jambe candidate ;
  * le RATCHET de dette : ce qui est toléré, ce qui réduit la dette, ce qui
    rougit ;
  * les PÉRIMÈTRES `test-cwd` : la jointure `test-cwd` / `test-args` ;
  * le RACCORD avec l'organe : les six noms déposés restent accessibles,
    l'alias est un POINTEUR vers le module pur, et l'organe délègue.

Run: python -m pytest scripts/tests/test_testpaths_inventory.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
SCRIPTS_DIR = REPO_ROOT / "scripts"
MODULE_PATH = SCRIPTS_DIR / "testpaths_inventory.py"
ORGAN_PATH = SCRIPTS_DIR / "check_testpaths_coverage.py"

if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import testpaths_inventory as inv  # noqa: E402
import check_testpaths_coverage as ctc  # noqa: E402

#: Les seuls imports admis dans le module pur. `pathlib` n'y entre que par
#: `PurePosixPath` : `Path` touche le disque, `PurePosixPath` non.
IMPORTS_ADMIS = {"__future__", "posixpath", "re", "pathlib", "typing"}

#: Aucun de ces appels : ni lecture, ni ecriture, ni horloge, ni sortie.
APPELS_INTERDITS = {
    "print", "open", "read_text", "write_text", "sleep", "input", "exec",
    "eval", "compile", "__import__", "now", "utcnow", "time", "monotonic",
    "getcwd", "mkdir", "system", "popen", "exit", "quit", "sys.exit",
    "read_bytes", "write_bytes", "unlink", "rename", "glob", "rglob",
    "iterdir", "walk", "listdir", "scandir", "stat", "exists", "is_dir",
    "is_file", "resolve", "readlink", "chmod", "urlopen", "request",
    "get", "post", "urlretrieve", "environ", "getenv", "argv",
}

#: Aucun de ces attributs : le module ne parle a personne.
ATTRIBUTS_INTERDITS = {"os", "sys", "subprocess", "shutil", "socket"}

#: Les libellés de la décision qui ne doivent PLUS se trouver dans l'organe.
LIBELLES_MOVES = {
    "Inventaire des dossiers de tests hors pytest.ini",
    "basename dupliqué NOUVEAU",
    "Partiellement surveillés",
    "périmètre test-cwd déclaré absent du workflow",
    "[baseline] dette connue",
}


def anomalies_purete(arbre: ast.AST) -> list[str]:
    """Les manquements de pureté d'un arbre syntaxique de module.

    Le contrôle porte sur trois familles :

      * les IMPORTS -- seuls quelques modules purs de la bibliotheque
        standard sont admis, et `pathlib` n'y entre que par `PurePosixPath`
        (jamais `Path`, qui touche le disque) ;
      * les APPELS -- ni lecture, ni ecriture, ni horloge, ni code de
        sortie, ni journal ;
      * les ATTRIBUTS -- aucun acces a `os`, `sys`, `subprocess`.

    La fonction est le CONTROLE : elle sert aux tests sur le module neuf ET
    aux temoins negatifs, qui doivent la faire mordre.
    """
    anomalies: list[str] = []
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] not in IMPORTS_ADMIS:
                    anomalies.append(f"import interdit : {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine not in IMPORTS_ADMIS:
                anomalies.append(f"import interdit : {noeud.module}")
            elif racine == "pathlib":
                for alias in noeud.names:
                    if alias.name != "PurePosixPath":
                        anomalies.append(
                            f"pathlib n'admet que PurePosixPath : {alias.name}"
                        )
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                anomalies.append(f"appel interdit : {nom}()")
        elif isinstance(noeud, ast.Attribute):
            if (
                isinstance(noeud.value, ast.Name)
                and noeud.value.id in ATTRIBUTS_INTERDITS
            ):
                anomalies.append(f"attribut interdit : {noeud.value.id}.{noeud.attr}")
    return anomalies


#: Les TEMOINS NEGATIFS : cinq modules qui NE sont PAS purs. Ils doivent
#: tous être refusés par le même contrôle -- sans eux, la pureté du module
#: neuf ne serait qu'une declaration.
SABOTAGES = {
    "une impression": (
        "def decision(x):\n"
        "    print(x)\n"
    ),
    "une lecture de fichier": (
        "def decision(p):\n"
        "    with open(p) as fh:\n"
        "        return fh.read()\n"
    ),
    "un import du monde": (
        "import os\n"
        "\n"
        "def decision(p):\n"
        "    return os.path.exists(p)\n"
    ),
    "une horloge": (
        "import time\n"
        "\n"
        "def decision():\n"
        "    return time.time()\n"
    ),
    "un chemin qui touche le disque": (
        "from pathlib import Path\n"
        "\n"
        "def decision(p):\n"
        "    return Path(p).read_text(encoding=\"utf-8\")\n"
    ),
    "un import de l'organe": (
        "import check_testpaths_coverage as ctc\n"
        "\n"
        "def decision():\n"
        "    return ctc.WORKFLOW_COVERAGE\n"
    ),
}


class TestPureteDuModule:
    """Le module ne parle a PERSONNE : il est lisible hors ligne."""

    def test_le_module_ne_viole_pas_la_purete(self):
        """Le module neuf passe le contrôle de pureté, sans une seule anomalie."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        anomalies = anomalies_purete(arbre)
        assert not anomalies, f"le module n'est plus pur : {anomalies}"

    def test_le_temoin_negatif_mord(self):
        """Chaque module SABOTE est refusé : le contrôle n'est pas un décor."""
        for nom, source in SABOTAGES.items():
            anomalies = anomalies_purete(ast.parse(source))
            assert anomalies, (
                f"le temoin negatif « {nom} » n'a pas ete detecte : le "
                "contrôle de pureté ne mord pas"
            )

    def test_le_temoin_negatif_detaille_la_faute(self):
        """Le contrôle dit QUELLE faute il trouve, pas seulement qu'il y en a une."""
        anomalies = anomalies_purete(ast.parse(SABOTAGES["une impression"]))
        assert anomalies == ["appel interdit : print()"], anomalies
        anomalies = anomalies_purete(ast.parse(SABOTAGES["un import du monde"]))
        assert "import interdit : os" in anomalies, anomalies
        anomalies = anomalies_purete(
            ast.parse(SABOTAGES["un chemin qui touche le disque"])
        )
        assert any("PurePosixPath" in a for a in anomalies), anomalies

    def test_le_module_n_importe_que_des_bibliotheques_pures(self):
        """La liste des imports est EXACTE : pas une de plus, pas une de moins."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        imports: set[str] = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                imports.update(a.name for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                imports.add(noeud.module or "")
        assert imports == {"__future__", "posixpath", "re", "pathlib", "typing"}, imports

    def test_le_module_n_importe_jamais_l_organe(self):
        """Le module ne connait pas l'organe : la fleche ne pointe qu'un sens."""
        arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
        imports = [
            a.name for n in ast.walk(arbre) if isinstance(n, ast.Import) for a in n.names
        ]
        imports += [
            n.module or "" for n in ast.walk(arbre) if isinstance(n, ast.ImportFrom)
        ]
        assert "check_testpaths_coverage" not in imports
        assert "testpaths_inventory" not in imports

    def test_le_module_ne_lit_aucune_horloge(self):
        """Aucune horloge : le module ne rend pas de verdict qui depend du moment."""
        source = MODULE_PATH.read_text(encoding="utf-8")
        for interdit in ("time.", "datetime", "monotonic", "now()"):
            assert interdit not in source, f"le module parle de l'horloge : {interdit}"

    def test_le_module_n_ecrit_aucun_code_de_sortie(self):
        """Aucun code de sortie : le module propose, il ne fait pas autorite."""
        source = MODULE_PATH.read_text(encoding="utf-8")
        for interdit in ("sys.exit", "raise SystemExit", "exit("):
            assert interdit not in source, f"le module décide de la sortie : {interdit}"


class TestCoupeDesBlocsRun:
    """Ce qu'un bloc `run:` couvre, et ce qu'il ne fait que sonder."""

    def test_un_bloc_d_execution_va_en_covered(self):
        """Un step d'exécution pure met ses cibles en covered, jamais en floor."""
        texte = (
            "        run: |\n"
            "          pytest scripts/tests scripts/lean/tests --tb=short -q\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/tests" in covered
        assert "scripts/lean/tests" in covered
        assert "scripts/tests" not in floors

    def test_un_bloc_de_collecte_va_en_floor(self):
        """Un step `--collect-only` ne COUVRE pas : il ne fait que sonder."""
        texte = (
            "        run: |\n"
            "          N=$(python -m pytest scripts/audit/tests "
            "--collect-only -q 2>/dev/null)\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" not in covered
        assert "scripts/audit/tests" in floors

    def test_les_lignes_neutres_n_invalident_pas_le_floor(self):
        """`if`, `echo`, `exit` et `fi` qui citent `--collect-only` sont neutres."""
        texte = (
            "- name: Audit floor\n"
            "        run: |\n"
            "          N=$(python -m pytest scripts/audit/tests "
            "--collect-only -q 2>/dev/null)\n"
            "          if [ -z \"$N\" ] || [ \"$N\" -eq 0 ]; then\n"
            "            echo \"::error::--collect-only returned no tests.\"\n"
            "            exit 1\n"
            "          fi\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered

    def test_un_bloc_qui_melange_collecte_et_execution_est_couvert(self):
        """Un vrai pytest sans `--collect-only` rend le bloc couvert."""
        texte = (
            "        run: |\n"
            "          python -m pytest scripts/audit/tests --collect-only -q\n"
            "          pytest scripts/lean/tests -q\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/lean/tests" in covered
        assert "scripts/lean/tests" not in floors
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered

    def test_commandes_multilignes_de_roles_distincts(self):
        texte = (
            "        run: |\n"
            "          python -m pytest \\\n"
            "            scripts/audit/tests \\\n"
            "            --collect-only -q\n"
            "          echo scripts/fantome/tests\n"
            "          pytest \\\n"
            "            scripts/lean/tests -q\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered
        assert "scripts/lean/tests" in covered
        assert "scripts/fantome/tests" not in covered | floors

    def test_lanceur_controles_reste_couvert(self):
        texte = (
            "        run: |\n"
            "          python scripts/ci/run_control_tests.py \\\n"
            "            --pytest-arg=-v \\\n"
            "            scripts/secrets/tests/test_control.py\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/secrets/tests/test_control.py" in covered
        assert "scripts/secrets/tests/test_control.py" not in floors

    def test_lanceur_controles_collecte_seule(self):
        texte = (
            "        run: |\n"
            "          python scripts/ci/run_control_tests.py \\\n"
            "            --pytest-arg=--collect-only \\\n"
            "            scripts/secrets/tests/test_control.py\n"
        )
        covered, floors = inv.partition_run_blocks(texte)
        assert "scripts/secrets/tests/test_control.py" in floors
        assert "scripts/secrets/tests/test_control.py" not in covered

    def test_collecte_inline_ne_couvre_pas(self):
        covered, floors = inv.partition_run_blocks(
            "        run: pytest scripts/audit/tests --collect-only -q\n"
        )
        assert "scripts/audit/tests" in floors
        assert "scripts/audit/tests" not in covered

    def test_deux_blocs_freres_sont_isoles(self):
        """Un floor et un run principal dans deux steps frères ne se melent pas."""
        texte = (
            "      - name: Audit floor\n"
            "        run: |\n"
            "          N=$(python -m pytest scripts/audit/tests "
            "--collect-only -q 2>/dev/null)\n"
            "      - name: Real coverage\n"
            "        run: |\n"
            "          pytest \\\n"
            "            scripts/tests \\\n"
            "            scripts/lean/tests \\\n"
            "            --tb=short -q\n"
        )
        covered, _floors = inv.partition_run_blocks(texte)
        assert "scripts/audit/tests" not in covered
        assert "scripts/tests" in covered

    def test_un_run_inline_est_une_cible_couverte(self):
        """Un `run: pytest <chemin>` sur une ligne est une cible de couverture."""
        covered, floors = inv.partition_run_blocks("        run: pytest scripts/tests -q\n")
        assert "scripts/tests" in covered
        assert not floors

    def test_une_cible_entre_guillemets_est_retiree_des_guillemets(self):
        """Une cible entre guillemets EST jouée (#26759)."""
        covered, _floors = inv.partition_run_blocks(
            '        run: pytest "scripts/tests/test_adk_runtime_contracts.py" -q\n'
        )
        assert "scripts/tests/test_adk_runtime_contracts.py" in covered

    def test_les_drapeaux_et_variables_ne_sont_pas_des_cibles(self):
        """Un drapeau (`-q`) et une variable (`$N`) ne sont jamais des cibles."""
        cibles: set[str] = set()
        inv.maybe_target("-q", cibles)
        inv.maybe_target("$N", cibles)
        inv.maybe_target("\\", cibles)
        assert not cibles

    def test_un_texte_vide_ne_donne_rien(self):
        """Un texte vide ne couvre rien et ne sonde rien."""
        assert inv.partition_run_blocks("") == (set(), set())

    def test_un_texte_sans_bloc_run_ne_donne_rien(self):
        """Un fichier sans bloc `run:` ne couvre rien."""
        texte = "# un commentaire qui cite scripts/tests\nname: t\njobs: {}\n"
        assert inv.partition_run_blocks(texte) == (set(), set())

    def test_maybe_target_accepte_un_chemin_avec_un_slash(self):
        """Un token contenant un `/` est un chemin relatif."""
        cibles: set[str] = set()
        inv.maybe_target("scripts/tests", cibles)
        assert cibles == {"scripts/tests"}

    def test_maybe_target_accepte_un_fichier_py(self):
        """Un token qui finit en `.py` est un fichier de test."""
        cibles: set[str] = set()
        inv.maybe_target("scripts/tests/test_a.py", cibles)
        assert cibles == {"scripts/tests/test_a.py"}

    def test_maybe_target_accepte_un_token_nu_sans_shell(self):
        """Un token nu sans slash ni caractère shell est un chemin (#14615)."""
        cibles: set[str] = set()
        inv.maybe_target("GradeBookApp", cibles)
        assert cibles == {"GradeBookApp"}


class TestIsCovered:
    """Le prédicat de couverture d'un testpath par une cible-dossier."""

    def test_un_testpath_egal_est_couvert(self):
        assert inv.is_covered("scripts/tests", ["scripts/tests"])

    def test_un_testpath_fils_est_couvert(self):
        assert inv.is_covered("scripts/tests/unit", ["scripts/tests"])

    def test_un_testpath_voisin_n_est_pas_couvert(self):
        """`scripts/tests-bis` n'est pas sous `scripts/tests`."""
        assert not inv.is_covered("scripts/tests-bis", ["scripts/tests"])


class TestInventaireDesDossiers:
    """Le triage des dossiers de tests : surveillé, partiel, trou."""

    def test_un_dossier_non_surveille_est_un_trou(self):
        verdict = inv.inventory_verdict(
            ["scripts/beta/tests"], [], {}, {}, {}, strict=True
        )
        assert verdict["unwatched"] == ["scripts/beta/tests"]
        assert verdict["partial"] == []

    def test_un_testpath_declare_couvre_ses_sous_dossiers(self):
        verdict = inv.inventory_verdict(
            ["scripts/alpha/tests/unit", "scripts/beta/tests"],
            ["scripts/alpha/tests"], {}, {}, {}, strict=True,
        )
        assert verdict["unwatched"] == ["scripts/beta/tests"]

    def test_un_dossier_exclu_est_trie(self):
        verdict = inv.inventory_verdict(
            ["scripts/beta/tests"], [], {"scripts/beta/tests": "exemple"}, {}, {},
            strict=True,
        )
        assert verdict["unwatched"] == []

    def test_une_cible_dossier_de_workflow_couvre(self):
        verdict = inv.inventory_verdict(
            ["MyIA.AI.Notebooks/Geometry/tests", "scripts/beta/tests"],
            [], {}, {"w.yml": ["MyIA.AI.Notebooks/Geometry/tests"]}, {}, strict=True,
        )
        assert verdict["unwatched"] == ["scripts/beta/tests"]

    def test_un_perimetre_test_cwd_couvre(self):
        verdict = inv.inventory_verdict(
            ["a/tests", "a/scripts/tests"], [], {}, {},
            {"ict.yml": ["a/tests"]}, strict=True,
        )
        assert verdict["unwatched"] == ["a/scripts/tests"]

    def test_une_cible_fichier_rend_le_dossier_partiellement_surveille(self):
        """Une cible-fichier dedans rend le dossier « partiellement surveillé »."""
        verdict = inv.inventory_verdict(
            ["Sudoku/tests"], [], {}, {"w.yml": ["Sudoku/tests/test_dlx.py"]}, {},
            strict=True,
        )
        assert verdict["unwatched"] == []
        assert verdict["partial"] == ["Sudoku/tests"]

    def test_strict_change_l_impression_pas_la_donnee(self):
        """Le drapeau strict décide de l'impression, jamais de la donnée."""
        commun = (["scripts/beta/tests"], [], {}, {}, {})
        strict = inv.inventory_verdict(*commun, strict=True)
        advisory = inv.inventory_verdict(*commun, strict=False)
        assert strict["unwatched"] == advisory["unwatched"]
        assert "  FAIL scripts/beta/tests" in strict["lines"]
        assert "  INFO scripts/beta/tests" in advisory["lines"]

    def test_la_ligne_d_entete_compte_les_trous(self):
        verdict = inv.inventory_verdict(
            ["a/tests", "b/tests"], [], {}, {}, {}, strict=True
        )
        assert verdict["lines"][0] == (
            "Inventaire des dossiers de tests hors pytest.ini et hors couverture "
            "workflow : 2 non surveillé(s)"
        )

    def test_la_ligne_de_cablage_n_apparait_qu_en_advisory(self):
        """Le conseil de câblage n'est rendu qu'en mode advisory."""
        strict = inv.inventory_verdict(["a/tests"], [], {}, {}, {}, strict=True)
        advisory = inv.inventory_verdict(["a/tests"], [], {}, {}, {}, strict=False)
        assert not any("câblage" in ligne for ligne in strict["lines"])
        assert any("câblage" in ligne for ligne in advisory["lines"])

    def test_aucun_dossier_ne_donne_un_inventaire_vide(self):
        verdict = inv.inventory_verdict([], [], {}, {}, {}, strict=True)
        assert verdict["unwatched"] == []
        assert verdict["lines"] == [
            "Inventaire des dossiers de tests hors pytest.ini et hors couverture "
            "workflow : 0 non surveillé(s)"
        ]


class TestBasenamesDupliques:
    """La collision de noms de modules entre répertoires de tests."""

    def test_une_collision_est_detectee(self):
        collisions = inv.duplicate_basename_collisions({
            "scripts/alpha/tests": ["test_x.py", "helpers.py"],
            "scripts/beta/tests": ["test_x.py", "helpers.py"],
        })
        assert collisions == {
            "helpers.py": ["scripts/alpha/tests", "scripts/beta/tests"],
            "test_x.py": ["scripts/alpha/tests", "scripts/beta/tests"],
        }

    def test_un_seul_repertoire_ne_collisionne_pas(self):
        collisions = inv.duplicate_basename_collisions({
            "scripts/alpha/tests": ["test_x.py"],
        })
        assert collisions == {}

    def test_init_et_conftest_sont_exemptes(self):
        """`__init__.py` et `conftest.py` ne collisionnent pas (#25366)."""
        collisions = inv.duplicate_basename_collisions({
            "a/tests": ["__init__.py", "conftest.py"],
            "b/tests": ["__init__.py", "conftest.py"],
        })
        assert collisions == {}

    def test_la_paire_entierement_exclue_est_toleree(self):
        """T1-finale #25366 : une paire entièrement exclue est tolérée."""
        collisions = inv.duplicate_basename_collisions(
            {"a/tests": ["test_utils.py"], "b/tests": ["test_utils.py"]},
            {"a/tests": "exemple", "b/tests": "exemple"},
        )
        assert collisions == {}

    def test_la_paire_mixte_est_comptee(self):
        """Une collision MIXTE reste comptée (#25366)."""
        collisions = inv.duplicate_basename_collisions(
            {"a/tests": ["test_utils.py"], "b/tests": ["test_utils.py"]},
            {"a/tests": "exemple"},
        )
        assert collisions == {"test_utils.py": ["a/tests", "b/tests"]}

    def test_trois_repertoires_qui_collisionnent(self):
        collisions = inv.duplicate_basename_collisions({
            "a/tests": ["test_x.py"],
            "b/tests": ["test_x.py"],
            "c/tests": ["test_x.py"],
        })
        assert collisions == {"test_x.py": ["a/tests", "b/tests", "c/tests"]}

    def test_aucun_repertoire_ne_donne_rien(self):
        assert inv.duplicate_basename_collisions({}) == {}


class TestCouvertureParFichier:
    """Ce qui est joué fichier par fichier, et ce qui ne l'est pas."""

    def test_un_fichier_sous_une_cible_dossier_est_collecte(self):
        verdict = inv.file_coverage_verdict(
            [("w.yml", "scripts/tests")], {}, {"scripts/tests/test_a.py": 3}, {}
        )
        assert verdict["collected"] == 1
        assert verdict["unplayed"] == []

    def test_un_fichier_cite_est_collecte(self):
        verdict = inv.file_coverage_verdict(
            [], {"scripts/tests/test_a.py": ["w.yml"]},
            {"scripts/tests/test_a.py": 3}, {},
        )
        assert verdict["collected"] == 1
        assert verdict["unplayed"] == []

    def test_la_population_exclue_est_comptee_a_part(self):
        """Un fichier CI-EXCLUDED est compté par le cliquet, pas joué."""
        verdict = inv.file_coverage_verdict(
            [], {}, {"a/tests/test_a.py": 2}, {"a/tests": "exemple"}
        )
        assert verdict["excluded"] == 1
        assert verdict["collected"] == 0
        assert verdict["unplayed"] == []

    def test_un_fichier_non_joue_nomme_la_jambe_candidate(self):
        """La jambe candidate est celle qui cite un fichier du MÊME répertoire."""
        verdict = inv.file_coverage_verdict(
            [], {"scripts/tests/test_b.py": ["w.yml"]},
            {"scripts/tests/test_a.py": 4}, {},
        )
        assert verdict["unplayed"] == [{
            "path": "scripts/tests/test_a.py",
            "items": 4,
            "candidates": ["w.yml"],
        }]

    def test_sans_jambe_candidate_le_point_d_entree_est_nomme(self):
        """À défaut, c'est le point d'entrée unique du câblage qui est nommé."""
        verdict = inv.file_coverage_verdict(
            [], {}, {"scripts/tests/test_a.py": 2}, {}
        )
        assert verdict["unplayed"][0]["candidates"] == [inv.ENTRY_POINT_WORKFLOW]

    def test_le_nombre_d_items_est_conserve(self):
        verdict = inv.file_coverage_verdict(
            [], {}, {"a/tests/test_a.py": 7}, {}
        )
        assert verdict["unplayed"][0]["items"] == 7

    def test_aucun_fichier_ne_donne_zeros(self):
        verdict = inv.file_coverage_verdict([], {}, {}, {})
        assert verdict == {"collected": 0, "excluded": 0, "unplayed": []}


class TestRatchetDeLaBaseline:
    """La dette connue est tolérée, le NOUVEAU rougit."""

    BASE = {
        "unwatched": ["orphan/tests"],
        "duplicate_basenames": {"t.py": ["a/tests", "b/tests"]},
        "unplayed": ["old/tests/test_a.py"],
    }

    def test_la_dette_connue_est_toleree(self):
        verdict = inv.judge_inventory_against_baseline(
            ["orphan/tests"], {"t.py": ["a/tests", "b/tests"]},
            ["old/tests/test_a.py"], self.BASE,
        )
        assert verdict["failures"] == []

    def test_un_dossier_nouveau_rougit(self):
        verdict = inv.judge_inventory_against_baseline(
            ["orphan/tests", "newcomer/tests"], {}, [], self.BASE
        )
        assert len(verdict["failures"]) == 1
        assert "newcomer/tests" in verdict["failures"][0]
        assert not any("orphan/tests" in f for f in verdict["failures"])

    def test_un_doublon_nouveau_rougit(self):
        verdict = inv.judge_inventory_against_baseline(
            [], {"new.py": ["x/tests", "y/tests"]}, [], self.BASE
        )
        assert any("NOUVEAU" in f and "new.py" in f for f in verdict["failures"])

    def test_la_croissance_d_un_doublon_connu_rougit(self):
        """Un TROISIÈME répertoire sur un doublon connu rougit."""
        verdict = inv.judge_inventory_against_baseline(
            [], {"t.py": ["a/tests", "b/tests", "c/tests"]}, [], self.BASE
        )
        assert any("CROISSANCE" in f and "c/tests" in f for f in verdict["failures"])

    def test_le_retrait_d_une_copie_est_tolere(self):
        """T2 en cours : retirer une copie d'un doublon connu verdit."""
        verdict = inv.judge_inventory_against_baseline(
            [], {"t.py": ["a/tests"]}, [], self.BASE
        )
        assert verdict["failures"] == []
        assert any("dette réduite" in ligne for ligne in verdict["lines"])

    def test_un_fichier_non_collecte_nouveau_rougit(self):
        verdict = inv.judge_inventory_against_baseline(
            [], {}, ["old/tests/test_a.py", "new/tests/test_b.py"], self.BASE
        )
        assert any("NOUVEAU" in f and "new/tests/test_b.py" in f
                   for f in verdict["failures"])

    def test_la_dette_resorbee_est_signalee(self):
        """Une dette disparue ne rougit pas : elle se signale."""
        verdict = inv.judge_inventory_against_baseline([], {}, [], self.BASE)
        assert verdict["failures"] == []
        assert any("résorbée" in ligne for ligne in verdict["lines"])

    def test_le_bloc_des_findings_n_apparait_qu_en_echec(self):
        verdict = inv.judge_inventory_against_baseline(
            ["nouveau/tests"], {}, [], self.BASE
        )
        assert any("findings NOUVEAUX" in ligne for ligne in verdict["lines"])

    def test_la_ligne_ok_porte_le_compte(self):
        verdict = inv.judge_inventory_against_baseline(
            ["orphan/tests"], {}, ["old/tests/test_a.py"], self.BASE
        )
        assert any(
            "[ok] ratchet : aucun finding nouveau" in ligne
            and "1 dossier(s) non trié(s)" in ligne
            and "1 fichier(s) non collecté(s)" in ligne
            for ligne in verdict["lines"]
        )

    def test_rien_a_juger_ne_rend_rien(self):
        """Sans dette et sans finding, le ratchet ne rend aucune ligne."""
        verdict = inv.judge_inventory_against_baseline([], {}, [], {})
        assert verdict == {"failures": [], "lines": []}


class TestPerimetresTestCwd:
    """La jointure `test-cwd` / `test-args` des workflows à matrice."""

    def test_la_jointure_test_cwd_test_args_est_acceptee(self):
        verdict = inv.verify_test_cwd_verdict(
            {"w.yml": "        - test-cwd: S\n          test-args: \"tests\"\n"},
            {"w.yml": ["S/tests"]}, verbose=False,
        )
        assert verdict["problems"] == []

    def test_un_perimetre_absent_rougit(self):
        verdict = inv.verify_test_cwd_verdict(
            {"w.yml": "        - test-cwd: S/tests\n"},
            {"w.yml": ["S/other/tests"]}, verbose=False,
        )
        assert len(verdict["problems"]) == 1
        assert "S/other/tests" in verdict["problems"][0]

    def test_un_workflow_absent_rougit(self):
        verdict = inv.verify_test_cwd_verdict(
            {}, {"w.yml": ["S/tests"]}, verbose=False,
        )
        assert verdict["problems"] == ["workflow déclaré introuvable: w.yml"]

    def test_verbose_rend_les_lignes_ok(self):
        verdict = inv.verify_test_cwd_verdict(
            {"w.yml": "        - test-cwd: S/tests\n"},
            {"w.yml": ["S/tests"]}, verbose=True,
        )
        assert verdict["problems"] == []
        assert verdict["lines"] == ["  [ok] w.yml joue S/tests"]

    def test_le_paquet_ne_rend_rien_sans_perimetre(self):
        verdict = inv.verify_test_cwd_verdict({}, {}, verbose=True)
        assert verdict == {"problems": [], "lines": []}


class TestRaccordAvecLOrgane:
    """L'organe appelle le module, et la décision n'y est plus."""

    def test_l_organe_expose_les_six_noms_deposes(self):
        """Les six fonctions déposées restent accessibles depuis l'organe."""
        for nom in (
            "_partition_run_blocks",
            "judge_inventory_against_baseline",
            "run_inventory",
            "file_coverage",
            "duplicate_basenames",
            "verify_declared_test_cwd",
        ):
            assert callable(getattr(ctc, nom)), f"`{nom}` a disparu de l'organe"

    def test_l_alias_est_un_pointeur_vers_le_module_pur(self):
        """`_partition_run_blocks` est un ALIAS vers le module pur."""
        assert ctc._partition_run_blocks is inv.partition_run_blocks
        assert ctc._maybe_target is inv.maybe_target
        assert ctc.is_covered is inv.is_covered

    def test_les_constantes_partagees_vautent_le_meme(self):
        """Les constantes ont UNE source de vérité : le module."""
        assert ctc.BASENAME_EXEMPT == inv.BASENAME_EXEMPT
        assert ctc.ENTRY_POINT_WORKFLOW == inv.ENTRY_POINT_WORKFLOW

    def test_la_decision_n_est_plus_dans_l_organe(self):
        """Les libellés de la décision ont QUITTÉ l'organe : il ne décide plus.

        Le contrôle est fait sur l'ARBRE SYNTAXTIQUE, pas sur le texte."""
        arbre = ast.parse(ORGAN_PATH.read_text(encoding="utf-8"))
        trouves = sorted({
            noeud.value
            for noeud in ast.walk(arbre)
            if isinstance(noeud, ast.Constant)
            and isinstance(noeud.value, str)
            and noeud.value in LIBELLES_MOVES
        })
        assert not trouves, f"la décision est encore dans l'organe : {trouves}"

    def test_la_mesure_est_restee_dans_l_organe(self):
        """L'organe garde la MESURE : il lit l'arbre, et il imprime."""
        source = ORGAN_PATH.read_text(encoding="utf-8")
        assert "discover_test_dirs(repo_root)" in source
        assert "read_text(encoding=\"utf-8\")" in source
        assert "print(line)" in source

    def test_l_organe_delegue_la_decision_d_inventaire(self, tmp_path: Path):
        """Sur la MÊME mesure, l'organe et le module rendent la MÊME liste."""
        suite = tmp_path / "scripts" / "beta" / "tests"
        suite.mkdir(parents=True)
        (suite / "test_b.py").write_text("", encoding="utf-8")
        trouves = ctc.run_inventory(tmp_path, [], {}, strict=True)
        verdict = inv.inventory_verdict(
            ctc.discover_test_dirs(tmp_path), [], {}, {}, {}, strict=True
        )
        assert trouves == ["scripts/beta/tests"]
        assert verdict["unwatched"] == trouves

    def test_l_organe_delegue_le_verdict_du_ratchet(self):
        """Le ratchet rend les mêmes findings des deux côtés."""
        base = {
            "unwatched": ["orphan/tests"],
            "duplicate_basenames": {"t.py": ["a/tests", "b/tests"]},
            "unplayed": [],
        }
        verdict = inv.judge_inventory_against_baseline(
            ["nouveau/tests"], {}, [], base
        )
        echecs = ctc.judge_inventory_against_baseline(
            ["nouveau/tests"], {}, [], base
        )
        assert echecs == verdict["failures"]

    def test_l_organe_delegue_la_couverture_par_fichier(self, tmp_path: Path):
        """La couverture par fichier est la même des deux côtés."""
        suite = tmp_path / "scripts" / "beta" / "tests"
        suite.mkdir(parents=True)
        (suite / "test_b.py").write_text(
            "def test_x():\n    assert True\n", encoding="utf-8"
        )
        wf = tmp_path / ".github" / "workflows"
        wf.mkdir(parents=True)
        (wf / "w.yml").write_text(
            "name: t\non: [push]\njobs:\n  t:\n    steps:\n"
            "      - name: Run\n        run: pytest scripts/beta/tests -q\n",
            encoding="utf-8",
        )
        couverture = ctc.file_coverage(tmp_path, {})
        assert couverture["collected"] == 1
        assert couverture["unplayed"] == []

    def test_l_organe_delegue_les_basenames_dupliques(self, tmp_path: Path):
        """Les basenames dupliqués sont les mêmes des deux côtés."""
        for nom in ("alpha", "beta"):
            suite = tmp_path / "scripts" / nom / "tests"
            suite.mkdir(parents=True)
            (suite / "test_x.py").write_text("", encoding="utf-8")
        assert ctc.duplicate_basenames(tmp_path) == {
            "test_x.py": ["scripts/alpha/tests", "scripts/beta/tests"]
        }

    def test_l_organe_delegue_le_verdict_test_cwd(self, tmp_path: Path):
        """Le périmètre `test-cwd` absent : les deux le disent pareil."""
        wf = tmp_path / ".github" / "workflows"
        wf.mkdir(parents=True)
        (wf / "w.yml").write_text(
            "name: t\non: [push]\njobs:\n  t:\n    strategy:\n      matrix:\n"
            "        include:\n"
            "          - test-cwd: S/tests\n",
            encoding="utf-8",
        )
        problemes = ctc.verify_declared_test_cwd(
            tmp_path, False, test_cwd={".github/workflows/w.yml": ["S/other/tests"]}
        )
        assert len(problemes) == 1
        assert "S/other/tests" in problemes[0]
