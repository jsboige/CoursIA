#!/usr/bin/env python3
"""Tests de l'outil de renommage canonique (#17784).

Chaque test du tableau d'ouverture de l'issue est reproduit ici comme un
controle positif : le defaut historique est FABRIQUE dans un depot temporaire,
puis l'outil doit le traiter sans le reproduire. Un test qui ne construirait
pas le defaut passerait au vert sur un outil casse.

  1. cellule ancienne restauree (#17363)  -> TestI1ByteIdentity
  2. abrege rate                          -> TestAbbreviatedKernelForm
  3. fixture corrompue                    -> TestDeclaredFixtureUntouched
  4. entree Quarto oubliee                -> TestQuartoEntryRewritten
  5. reference nue                        -> TestBareStemReference
  6. reference en cellule de code         -> TestCodeCellNeverRewritten
  7. sortie intacte                       -> TestCommittedOutputUntouched

Plus les invariants structurants : fail-closed sur surfaces melangees,
reference fragmentee listee, discipline des 2 commits, registre, rebase-helper.
Et #16231 : hashs des CSV de traduction rafraichis avec les textes reecrits
(`TestTranslationCsvHashRefresh`).
"""
from __future__ import annotations

import csv
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

_TOOLS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(_TOOLS))

import rename_notebooks as rn  # noqa: E402

# Modules du pipeline de traduction (T1 extraction, T2 controle, T3
# traduction) : import inertes au niveau module, ils servent de source pour
# le schema du CSV et pour ``cell_hash`` (l'organe ne le reimplante pas).
_TRANSLATION = _TOOLS.parent / "translation"
sys.path.insert(0, str(_TRANSLATION))

import check_translation_sync as t2  # noqa: E402
import extract_cells_to_csv as t1  # noqa: E402
import translate_csv as t3  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    r = subprocess.run(["git", "-c", "core.quotePath=false"] + list(args), cwd=str(repo), capture_output=True,
                       text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise AssertionError("git %s -> %s" % (" ".join(args), r.stderr[:200]))
    return r.stdout


def _nb(cells: list[dict], kernelspec: str = "python3") -> dict:
    return {"cells": cells, "nbformat": 4, "nbformat_minor": 5,
            "metadata": {"kernelspec": {"name": kernelspec,
                                         "display_name": kernelspec}}}


def _md(text: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "source": text.splitlines(keepends=True)}


def _code(src: str, outputs: list[dict] | None = None, exec_count: int = 1) -> dict:
    return {"cell_type": "code", "execution_count": exec_count, "metadata": {},
            "outputs": outputs or [], "source": src.splitlines(keepends=True)}


def _write(repo: Path, rel: str, body: str) -> Path:
    p = repo / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body, encoding="utf-8", newline="")
    return p


def _write_nb(repo: Path, rel: str, nb: dict) -> Path:
    return _write(repo, rel, json.dumps(nb, indent=1, ensure_ascii=False) + "\n")


def _init_repo(repo: Path) -> str:
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    _write_nb(repo, "MyIA.AI.Notebooks/S/S-01-Alpha.ipynb", _nb([_md("Base.")]))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "base")
    return _git(repo, "rev-parse", "HEAD").strip()


OLD = "MyIA.AI.Notebooks/S/S-01-Alpha.ipynb"
NEW = "MyIA.AI.Notebooks/S/S-01-Alpha-Python.ipynb"


def _forms() -> list[rn.RefForms]:
    return [rn.ref_forms(OLD, NEW)]


class TestI1ByteIdentity(unittest.TestCase):
    """Defaut 1 (#17363) : une cellule ancienne est revenue parce que le
    renommage avait serialise le notebook via json.load/json.dump -- format,
    ordre de cles et cellules restaures d'une version anterieure. L'editeur AU
    TEXTE garantit l'identite octet par octet hors sous-chaines remplacees."""

    def test_markdown_ref_edit_is_bytewise_outside_replacements(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md(f"Voir [S-01]({OLD}) pour la suite."),
                      _code("print('hello')", exec_count=3)])
            p = _write_nb(repo, OLD, nb)
            before = p.read_bytes()

            n = rn.rewrite_file(p, _forms())
            after = p.read_bytes()

            self.assertGreaterEqual(n, 1)
            # Equivalence avec un remplacement de sous-chaine pure : c'est la
            # definition meme de l'edition au texte (I1).
            self.assertEqual(after.decode("utf-8"),
                             before.decode("utf-8").replace(OLD, NEW))
            # La cellule de code et son execution_count traversent intacts.
            got = json.loads(after)
            self.assertEqual(got["cells"][1]["source"], ["print('hello')"])
            self.assertEqual(got["cells"][1]["execution_count"], 3)

    def test_relative_subdir_link_and_papermill_path_are_matched(self):
        """Le lookbehind n'exclut pas `/` : un referent embarque dans un chemin
        relatif ou un metadata.papermill est un referent comme un autre
        (angle mort du premier jet de l'outil, couvert ici)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("Voir [voisin](sub/S-01-Alpha.ipynb).")])
            p = _write_nb(repo, "MyIA.AI.Notebooks/S/S-02-Beta.ipynb", nb)
            rn.rewrite_file(p, _forms())
            got = json.loads(p.read_text(encoding="utf-8"))
            self.assertIn("sub/S-01-Alpha-Python.ipynb",
                          "".join(got["cells"][0]["source"]))

    def test_structure_guard_refuses_rather_than_writes(self):
        """Si la garde structurelle echoue, rien n'est ecrit (fail-closed I1)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write_nb(repo, OLD, _nb([_md(f"Voir {OLD}")]))
            before = p.read_bytes()
            with mock.patch.object(rn.json, "loads",
                                   side_effect=ValueError("corrompu")):
                with self.assertRaises(SystemExit):
                    rn.rewrite_file(p, _forms())
            self.assertEqual(p.read_bytes(), before)


class TestAbbreviatedKernelForm(unittest.TestCase):
    """Defaut 2 : les abregees portant le suffixe (`Prefixe-NN-Csharp`) dans un
    README n'etaient pas reecrites."""

    def test_abbreviated_kernel_form_in_readme_is_rewritten(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            # Cas reel de tranche : la serie porte deja le suffixe en casse
            # heritee, le README cite l'abregee portante.
            old_rel = "MyIA.AI.Notebooks/S/S-01-Alpha-Csharp.ipynb"
            new_rel = "MyIA.AI.Notebooks/S/S-01-Alpha-CSharp.ipynb"
            p = _write(repo, "MyIA.AI.Notebooks/S/README.md",
                       "Le cours [S-01-Csharp](S-01-Alpha-Csharp.ipynb) ouvre.")
            forms = [rn.ref_forms(old_rel, new_rel)]
            n = rn.rewrite_file(p, forms)
            body = p.read_text(encoding="utf-8")
            self.assertIn("[S-01-CSharp](S-01-Alpha-CSharp.ipynb)", body)
            self.assertNotIn("Csharp", body)
            self.assertGreaterEqual(n, 2)


class TestDeclaredFixtureUntouched(unittest.TestCase):
    """Defaut 3 : une fixture declaree avait ete reecrite et le test qui la
    fixait a echoue. Les fixtures declarees et le repertoire scripts/tests
    sont exclus du balayage des referents."""

    def test_declared_fixture_is_scanned_out(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write(repo, "docs/fixture.json", json.dumps({"cite": OLD}))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "fixture")

            with mock.patch.object(rn, "FIXTURES_DECLARED", ("docs/fixture.json",)):
                plan = rn.scan_referents(_forms(), repo)
            self.assertNotIn("docs/fixture.json", plan.rewrites)

    def test_scripts_tests_are_excluded_but_live_references_are_scanned(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write(repo, "scripts/tests/test_sample.py", f'path = "{OLD}"\n')
            _write(repo, "scripts/tests/fixtures/sample.json", json.dumps({"cite": OLD}))
            _write(repo, "docs/live.md", OLD)
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "references")

            plan = rn.scan_referents(_forms(), repo)
            self.assertNotIn("scripts/tests/test_sample.py", plan.rewrites)
            self.assertNotIn("scripts/tests/fixtures/sample.json", plan.rewrites)
            self.assertIn("docs/live.md", plan.rewrites)


class TestHistoryAndCatalogScannedOut(unittest.TestCase):
    """Dry-run de la tranche Lean (#17545) : les marqueurs d'historique a deux
    composantes (``docs/archive``, ``docs/ledgers``) ne correspondaient jamais a
    une composante de chemin, et le catalogue genere n'etait exclu que du mode
    --propose. Les deux auraient ete reecrits."""

    def test_multi_component_history_markers_and_catalog_are_skipped(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            for rel in ("docs/archive/old.md", "docs/ledgers/l.md",
                        "scripts/results/r.md", "COURSE_CATALOG.generated.md",
                        "docs/reference/live.md"):
                _write(repo, rel, f"voir {OLD}\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "refs")

            plan = rn.scan_referents(_forms(), repo)
            self.assertEqual(sorted(plan.rewrites), ["docs/reference/live.md"])

    def test_le_registre_des_renommages_n_est_pas_reecrit(self):
        """#31009 : le REGISTRE est l'historique du geste. Le marqueur
        ``docs/reference/rename-ledger.d`` couvrait une forme DIRECTOIRE qui
        n'existe pas a l'arbre ; le registre lui-meme est un FICHIER
        (``docs/reference/rename-ledger.tsv``) et n'etait pas exclu. Sa ligne
        porte l'ancien nom ET le nouveau -- l'ancien nom y est un fait passe,
        pas un nom a mettre a jour."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write(repo, rn.LEDGER_RELPATH,
                   f"{OLD}\t{OLD.replace('S-01-Alpha', 'S-01-Alpha-Python')}\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "ledger")

            plan = rn.scan_referents(_forms(), repo)
            self.assertNotIn(rn.LEDGER_RELPATH, plan.rewrites)

    def test_les_rapports_dates_figes_ne_sont_pas_reecrits(self):
        """#31009 : ``docs/transients`` porte des rapports DATE et FIGES ; ils
        citent les noms de carnets tels qu'ils s'appelaient le jour de l'audit."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write(repo, "docs/transients/2026-08-13-audit.md", f"voir {OLD}\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "transient")

            plan = rn.scan_referents(_forms(), repo)
            self.assertNotIn("docs/transients/2026-08-13-audit.md", plan.rewrites)

    def test_history_marker_must_be_a_directory_not_the_file(self):
        self.assertTrue(rn._is_history("docs/archive/sub/x.md"))
        self.assertFalse(rn._is_history("docs/archive.md"))
        self.assertFalse(rn._is_history("docs/reference/archive/x.md"))


class TestMappingGrammarOnBasename(unittest.TestCase):
    """La table porte des chemins complets : la grammaire se juge sur le nom
    de fichier, sinon toute cible canonique est annoncee hors grammaire."""

    def test_canonical_target_path_raises_no_warning(self):
        self.assertIsNone(rn.target_violation("Lean-01-Setup-Lean-Python.ipynb"))
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n", encoding="utf-8")
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch("sys.stdout", new_callable=__import__("io").StringIO) as out:
                    rc = rn.main(["--mapping", str(tsv)])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)
            self.assertNotIn("hors grammaire", out.getvalue())

    def test_target_violation_ignores_posix_path_prefix(self):
        """Site l.364 (#18450) : un chemin complet passe a target_violation
        ne doit pas tomber sur la raison generique « hors grammaire » alors
        que le basename est canonique."""
        full = "MyIA.AI.Notebooks/Probas/Applications/Infer-20-Quotients-Python.ipynb"
        self.assertIsNone(rn.target_violation(full))

    def test_target_violation_ignores_windows_path_prefix(self):
        full = "MyIA.AI.Notebooks\\Probas\\Applications\\Infer-20-Quotients-Python.ipynb"
        self.assertIsNone(rn.target_violation(full))

    def test_target_violation_full_path_still_flags_real_violation(self):
        """L'extraction du basename ne doit pas avaler une vraie violation :
        un basename hors grammaire (separateur _) garde sa raison propre,
        pas la raison generique d'un chemin complet."""
        full = "MyIA.AI.Notebooks/Probas/Applications/Infer_20_Quotients_Python.ipynb"
        viol = rn.target_violation(full)
        self.assertIsNotNone(viol)
        self.assertIn("hors grammaire", viol)

    def test_dash_prefixed_series_target_raises_no_warning(self):
        """#31973 : une serie a prefixe a tiret (`QC-Py`, `QC-Py-Cloud`) est au
        canon. `STEM_RE` lit le prefixe du canon partage, pas un token unique :
        le token unique annoncait les 70 cibles QC-Py « hors grammaire »."""
        for name in ("QC-Py-01-Setup-Python.ipynb",
                     "QC-Py-45-Noyau-Risque-Deterministe-Python.ipynb",
                     "QC-Py-Cloud-10-RL-DQN-Trading-Python.ipynb",
                     "QC-Py-Cloud-03b-RiskParity-Composite-Python.ipynb",
                     "QC-Py-Outils-01-Dataset-Workflow-Python.ipynb"):
            self.assertIsNone(rn.target_violation(name), name)

    def test_dash_prefixed_series_is_one_prefix(self):
        """Le prefixe entier est capture : l'ordinal de serie est le numero qui
        suit, pas un fragment de titre."""
        m = rn.STEM_RE.match("QC-Py-Cloud-10-RL-DQN-Trading-Python")
        self.assertIsNotNone(m)
        self.assertEqual(m.group("prefix"), "QC-Py-Cloud")
        self.assertEqual(m.group("num"), "10")
        self.assertEqual(m.group("title"), "RL-DQN-Trading-Python")

    def test_stem_and_series_num_read_the_same_prefix_fragment(self):
        """#31973 : UN seul organe porte la grammaire du prefixe. Les deux motifs
        compiles incorporent le fragment partage et jugent pareil un nom de
        serie -- jamais une copie, qui avait diverge (`QC-Py` accepte par
        l'un, refuse par l'autre)."""
        from nommage import naming_canon as nc  # noqa: E402
        fragment = "(?P<prefix>" + nc.SERIES_PREFIX_PATTERN + ")"
        self.assertIn(fragment, nc.SERIES_NUM_RE.pattern)
        self.assertIn(fragment, rn.STEM_RE.pattern)
        for name in ("QC-Py-Cloud-10-RL-DQN-Trading-Python",
                     "QC-Py-01-Setup-Python", "ML-07-Intro-Python",
                     "Audio-04-01-Titre-Python"):
            a, b = nc.SERIES_NUM_RE.match(name), rn.STEM_RE.match(name)
            self.assertEqual((a.group("prefix"), a.group("num")),
                             (b.group("prefix"), b.group("num")), name)

    def test_digit_opening_token_stays_out_of_the_prefix(self):
        """Controle negatif : un token qui ouvre par un chiffre est un niveau
        d'index, jamais un token de serie -- la forme d'accretion est inchangee."""
        m = rn.STEM_RE.match("Audio-04-01-Titre-Python")
        self.assertEqual((m.group("prefix"), m.group("num")),
                         ("Audio", "04"))
        self.assertEqual(m.group("title"), "01-Titre-Python")

    def test_dash_prefixed_target_keeps_a_real_violation(self):
        """L'elargissement ne masque pas une vraie violation : un separateur `_`
        entre le prefixe et le numero garde sa raison (forme de
        `test_target_violation_full_path_still_flags_real_violation`)."""
        viol = rn.target_violation("QC-Py_01_Setup_Python.ipynb")
        self.assertIsNotNone(viol)
        self.assertIn("hors grammaire", viol)

    def test_kernel_word_inside_a_multi_token_prefix_stays_arbitrated(self):
        """#31973, controle de non-regression : l'elargissement du prefixe lit
        desormais `Z3-Python-13-UnsatCores` comme une serie (`Z3-Python`), alors
        que la grammaire a un token le refusait. Le verdict doit rester A
        TRANCHER (mot de noyau en infixe, review #17801 point 3), jamais une
        cible proposee."""
        viol = rn.target_violation("Z3-Python-13-UnsatCores-Python.ipynb")
        self.assertIsNotNone(viol)
        self.assertIn("mot de noyau en infixe", viol)
        # Un prefixe a tiret SANS mot de noyau reste canonique.
        self.assertIsNone(
            rn.target_violation("QC-Py-Cloud-10-RL-DQN-Trading-Python.ipynb"))


class TestDeclaredFixturesExist(unittest.TestCase):
    """Une declaration perimee (fichier deplace ou supprime) protegerait un
    chemin qui n'existe plus et laisserait le vrai se faire reecrire."""

    def test_every_declared_fixture_is_a_repo_file(self):
        root = Path(__file__).resolve().parents[3]
        for rel in rn.FIXTURES_DECLARED:
            self.assertTrue((root / rel).is_file(), rel)


class TestFixtures32047AndQmd(unittest.TestCase):
    """#32047 : fixtures/exemples non referents et surface .qmd."""

    SURFACES = (
        "scripts/notebook_tools/tests/test_inventory_names_strict.py",
        "scripts/notebook_tools/tests/test_check_lib_versions.py",
        "scripts/notebook_tools/nommage/naming_canon.py",
        "scripts/notebook_tools/check_duplicate_notebook_index.py",
    )

    def test_les_quatre_surfaces_32047_sont_declarees(self):
        for rel in self.SURFACES:
            self.assertIn(rel, rn.FIXTURES_DECLARED)

    def test_les_surfaces_32047_ne_sont_pas_reecrites(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            for rel in self.SURFACES:
                _write(repo, rel, 'exemple = "' + OLD + '"\n')
            _write(repo, "docs/live.md", "Voir " + OLD + "\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "surfaces")

            plan = rn.scan_referents(_forms(), repo)
            for rel in self.SURFACES:
                self.assertNotIn(rel, plan.rewrites)
            self.assertIn("docs/live.md", plan.rewrites)

    def test_qmd_est_une_surface_de_reference(self):
        self.assertIn(".qmd", rn._TEXT_SUFFIXES)
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write(repo, "docs/parcours.qmd", "Voir " + OLD + "\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "qmd")

            plan = rn.scan_referents(_forms(), repo)
            self.assertIn("docs/parcours.qmd", plan.rewrites)
            rn.rewrite_file(repo / "docs/parcours.qmd", _forms())
            self.assertIn(NEW, (repo / "docs/parcours.qmd").read_text(encoding="utf-8"))


class TestQuartoEntryRewritten(unittest.TestCase):
    """Defaut 4 : l'entree _quarto.yml avait ete oubliee."""

    def test_quarto_chapter_is_rewritten(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write(repo, "_quarto.yml",
                   "chapters:\n  - " + OLD + "\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "quarto")

            plan = rn.scan_referents(_forms(), repo)
            self.assertIn("_quarto.yml", plan.rewrites)
            rn.rewrite_file(repo / "_quarto.yml", _forms())
            self.assertIn(NEW, (repo / "_quarto.yml").read_text(encoding="utf-8"))


class TestBareStemReference(unittest.TestCase):
    """Defaut 5 : la reference nue (stem, sans chemin ni extension) dans une
    cellule markdown."""

    def test_bare_stem_in_markdown_is_rewritten(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("Le precedent carnet S-01-Alpha restait reference."),
                      _md("Voisin non vise : S-01-AlphaBis doit survivre.")])
            p = _write_nb(repo, "MyIA.AI.Notebooks/S/S-02-Beta.ipynb", nb)
            before = p.read_text(encoding="utf-8")
            rn.rewrite_file(p, _forms())
            after = p.read_text(encoding="utf-8")
            self.assertIn("S-01-Alpha-Python restait", after)
            # Word-bounded : le voisin allonge n'est pas mange.
            self.assertIn("S-01-AlphaBis doit survivre", after)
            self.assertNotIn("S-01-AlphaBis-Python", after)
            del before


class TestStemIsNotADirectoryComponent(unittest.TestCase):
    """D1 (#24807) : la forme NUE du stem ne recoiffe pas un COMPOSANT DE
    DOSSIER. Cas mesure : le stem ancien `ICT-12-ValenceFieldsAndAnimats`
    coincide avec le dossier cree par une AUTRE ligne du registre, et le
    reecrire fabriquait 541 chemins morts sur iit.csv."""

    OLD_D1 = ("MyIA.AI.Notebooks/ICT-Series/"
              "ICT-12-ValenceFieldsAndAnimats.ipynb")
    NEW_D1 = ("MyIA.AI.Notebooks/ICT-Series/"
              "ICT-12-ValenceFieldsAndAnimats-Python.ipynb")

    def _forms_d1(self) -> list[rn.RefForms]:
        return [rn.ref_forms(self.OLD_D1, self.NEW_D1)]

    def test_stem_followed_by_path_separator_is_left_alone(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            body = ("MyIA.AI.Notebooks/ICT-Series/ICT-12-ValenceFieldsAndAnimats/"
                    "ICT-12d-InhibitedActionAnimat-Python.ipynb\n")
            p = _write(repo, "translations/iit/iit.csv", body)
            rn.rewrite_file(p, self._forms_d1())
            after = p.read_text(encoding="utf-8")
            # Le dossier du meme nom survit : le chemin reste valide.
            self.assertIn("ICT-12-ValenceFieldsAndAnimats/"
                          "ICT-12d-InhibitedActionAnimat-Python.ipynb", after)
            self.assertNotIn("ICT-12-ValenceFieldsAndAnimats-Python/", after)

    def test_bare_stem_as_plain_reference_is_still_rewritten(self):
        # Garde anti-surrestriction : la frontiere droite ne doit tuer QUE le
        # composant de dossier, pas la mention nue en prose.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "docs/x.md",
                       "L'ancien carnet ICT-12-ValenceFieldsAndAnimats est cite.")
            rn.rewrite_file(p, self._forms_d1())
            after = p.read_text(encoding="utf-8")
            self.assertIn("ICT-12-ValenceFieldsAndAnimats-Python est cite", after)

    def test_filename_with_extension_in_relative_path_still_rewritten(self):
        # Garde du commentaire de build_patterns : un referent EMBARQUE dans
        # un chemin relatif reste un referent quand il porte son extension.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "docs/y.md",
                       "Voir [l'ancien](sub/S-01-Alpha.ipynb) et le suivant.")
            rn.rewrite_file(p, _forms())
            after = p.read_text(encoding="utf-8")
            self.assertIn("(sub/S-01-Alpha-Python.ipynb)", after)


class TestLegacyPrefixShortForms(unittest.TestCase):
    """#31805 : un stem a PREFIXE DE SERIE LEGACY a initiale chiffre
    (`3D-01-NeRF-Depuis-Zero-Python`) est hors `STEM_RE` (initiale chiffre)
    comme d'`INDEXED_RE` (des lettres suivent le chiffre) -- l'outil ne
    reecrivait que sa forme complete. Mesure du 13/12 sur l'arbre d'avant le
    renommage de `GenAI/3D` (10 carnets) : organe de #27170 seul, 23 fichiers /
    110 occurrences reecrits ; formes du prefixe legacy admises, 32 fichiers /
    396 occurrences. L'unicite est mesuree par le meme organe que #27170
    (`unique_name`, dans le scan ET dans le rebase-helper) ; elle seule
    n'ouvre rien (defaut 1 de #28490) : un nom generique unique reste en
    forme complete seule (temoin : TestIndexedStemShortForms)."""

    # Chemins et noms de FIXTURE, tous FICTIFS : cette PR renomme la serie
    # `GenAI/3D`, et la garde extraction-orphelins (#13902) lit, dans un
    # fichier restant, un chemin complet ou une cible de lien `](nom)`
    # designant un fichier deplace comme un consommateur orphelin. Les
    # fixtures gardent la FORME du prefixe legacy (`LEGACY_PREFIX_RE`, ce que
    # ces cas mettent a l'epreuve) ; les dix vrais noms, eux, sont dans
    # `LEGACY_3D` ci-dessous, sans extension.
    DIR = "MyIA.AI.Notebooks/Fixture/Serie"
    OLD = f"{DIR}/3D-01-Notion-De-Base-Python.ipynb"
    NEW = f"{DIR}/Gen3D-01-Notion-De-Base-Python.ipynb"

    #: Les dix anciens noms de la serie (arbre d'avant renommage).
    LEGACY_3D = (
        "10-SIG-3D-Tiles-Python",
        "3D-01-NeRF-Depuis-Zero-Python",
        "3D-02-NeRF-Critique-Python",
        "3D-03-Gaussian-Splats-Concepts",
        "3D-04-3DGS-From-Scratch-with-gsplat",
        "3D-05-3DGS-Optimization-Tradeoffs",
        "3D-07-Flow-Matching-Voxel-Joint-Python",
        "3D-08-Rendu-Analytique-vs-Radiance-Field-Python",
        "3D-09-Photogrammetrie-MNT-Python",
        "3D-11-Qualifier-un-MNT-SIG-Python",
    )

    def _repo(self, repo: Path, files: list) -> None:
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        for rel, body in files:
            if isinstance(body, dict):
                _write_nb(repo, rel, body)
            else:
                _write(repo, rel, body)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "base")

    def _forms(self) -> list[rn.RefForms]:
        return [rn.ref_forms(self.OLD, self.NEW)]

    def test_the_ten_old_3d_names_carry_an_identifier(self):
        """Chaque ancien nom de la serie tombe sous une des formes admises --
        la mesure 32 fichiers / 396 occurrences repose la-dessus. Neuf par le
        prefixe legacy, un par l'index de tete."""
        for stem in self.LEGACY_3D:
            self.assertTrue(rn.STEM_RE.match(stem)
                            or rn.INDEXED_RE.match(stem)
                            or rn.LEGACY_PREFIX_RE.match(stem), stem)
        self.assertEqual(sum(1 for s in self.LEGACY_3D
                             if rn.LEGACY_PREFIX_RE.match(s)), 9)
        self.assertEqual(sum(1 for s in self.LEGACY_3D
                             if rn.INDEXED_RE.match(s)), 1)

    def test_generic_names_are_not_legacy_prefixes(self):
        """Un nom sans identifiant de serie ne rentre pas dans la forme du
        prefixe legacy : son unicite ne lui ouvrira pas les formes courtes."""
        for stem in ("Introduction", "Tutoriel-ComfyUI", "Bakeoff-large"):
            self.assertIsNone(rn.STEM_RE.match(stem), stem)
            self.assertIsNone(rn.INDEXED_RE.match(stem), stem)
            self.assertIsNone(rn.LEGACY_PREFIX_RE.match(stem), stem)
        # Deux formes deja prises en charge ailleurs : le prefixe legacy ne
        # les recouvre pas.
        self.assertIsNone(rn.LEGACY_PREFIX_RE.match("10-SIG-3D-Tiles-Python"))
        self.assertIsNone(rn.LEGACY_PREFIX_RE.match("01-1-Video-Operations-Basics"))

    def test_neighbor_links_rewritten_when_legacy_name_is_unique(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            neighbor = f"{self.DIR}/3D-02-Notion-Suivante-Python.ipynb"
            self._repo(repo, [
                (self.OLD, _nb([_md("Base.")])),
                (neighbor, _nb([
                    _md("**Navigation** : [<< precedent](3D-01-Notion-De-Base-Python.ipynb)"
                        " | [Version C#](3D-01-Notion-De-Base-CSharp.ipynb)"),
                    _md("Le carnet 3D-01-Notion-De-Base-Python introduit le modele."),
                ])),
            ])
            forms = self._forms()
            plan = rn.scan_referents(forms, repo)

            self.assertIn(neighbor, plan.rewrites)
            self.assertEqual(plan.mixed_refused, [])
            rn.rewrite_file(repo / neighbor, forms)
            after = (repo / neighbor).read_text(encoding="utf-8")
            self.assertIn("](Gen3D-01-Notion-De-Base-Python.ipynb)", after)
            self.assertIn("Gen3D-01-Notion-De-Base-Python introduit", after)
            # Le jumeau C# n'est pas dans la table : sa mention survit entiere.
            self.assertIn("3D-01-Notion-De-Base-CSharp.ipynb", after)

    def test_legacy_name_shared_by_two_files_keeps_full_path_only(self):
        """Deux carnets de series differentes portent le meme basename : le nom
        nu est AMBIGUE -- seule la forme complete se reecrit."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            other = "MyIA.AI.Notebooks/Fixture/Autre/3D-01-Notion-De-Base-Python.ipynb"
            carrier = "MyIA.AI.Notebooks/GenAI/notes.md"
            self._repo(repo, [
                (self.OLD, _nb([_md("Base.")])),
                (other, _nb([_md("Homonyme.")])),
                (carrier, "nu : (3D-01-Notion-De-Base-Python.ipynb)\n"
                          f"complet : {self.OLD}\n"),
            ])
            forms = self._forms()
            plan = rn.scan_referents(forms, repo)

            self.assertIn(carrier, plan.rewrites)
            rn.rewrite_file(repo / carrier, forms)
            after = (repo / carrier).read_text(encoding="utf-8")
            self.assertIn("nu : (3D-01-Notion-De-Base-Python.ipynb)", after)
            self.assertIn(f"complet : {self.NEW}", after)

    def test_without_uniqueness_only_the_full_path_is_rewritten(self):
        """Une forme construite hors scan ignore l'unicite (FAUX) : elle reste
        en forme complete seule (fail-closed)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("Voir [le voisin](3D-01-Notion-De-Base-Python.ipynb).")])
            p = _write_nb(repo, f"{self.DIR}/Voisin.ipynb", nb)
            rn.rewrite_file(p, [rn.ref_forms(self.OLD, self.NEW)])
            after = p.read_text(encoding="utf-8")
            self.assertIn("(3D-01-Notion-De-Base-Python.ipynb)", after)
            self.assertNotIn("Gen3D-01-Notion-De-Base-Python.ipynb", after)

    def test_rebase_helper_sees_bare_old_name_after_the_move(self):
        """Apres le git mv l'ancien nom a disparu de l'arbre : l'unicite se
        mesure alors sur le nom NOUVEAU. Une ligne AJOUTEE par une branche qui
        cite l'ancien nom nu d'un stem a prefixe legacy est vue, puis
        reecrite."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, self.NEW, _nb([_md("Base.")]))
            _write(repo, rn.LEDGER_RELPATH,
                   "ancien\tnouveau\tdate\tlane\n"
                   f"{self.OLD}\t{self.NEW}\t2026-12-12\ttest\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "apres le renommage")
            base = _git(repo, "rev-parse", "HEAD").strip()
            p = _write(repo, "docs/notes.md",
                       f"a voir : {self.OLD.rsplit('/', 1)[-1]}\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "branche : ligne ajoutee, ancien nom nu")
            _git(repo, "update-ref", "refs/remotes/origin/main", base)

            with mock.patch("sys.stdout", new_callable=io.StringIO) as out:
                self.assertEqual(rn.rebase_helper(apply=False, repo=repo), 0)
            self.assertIn("docs/notes.md", out.getvalue())

            with mock.patch("sys.stdout", new_callable=io.StringIO):
                self.assertEqual(rn.rebase_helper(apply=True, repo=repo), 0)
            self.assertIn(f"a voir : {self.NEW.rsplit('/', 1)[-1]}",
                          p.read_text(encoding="utf-8"))


class TestRenameDocumentationLine(unittest.TestCase):
    """D2 (#24807) : la prose qui DOCUMENTE un renommage garde son membre
    ancien -- le reecrire ferait `nouveau -> nouveau`. Cas mesure :
    PARITY-INVENTORY.md, 21 remplacements, `X -> Y` devenus `Y -> Y`."""

    def test_arrow_line_keeps_its_old_member(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "docs/PARITY-INVENTORY.md",
                       "DecInfer-02-Lean-ExpectedUtility -> "
                       "DecInfer-01b-Lean-ExpectedUtility\n")
            forms = [rn.ref_forms(
                "MyIA.AI.Notebooks/DecInfer/DecInfer-02-Lean-ExpectedUtility.ipynb",
                "MyIA.AI.Notebooks/DecInfer/DecInfer-01b-Lean-ExpectedUtility.ipynb")]
            rn.rewrite_file(p, forms)
            after = p.read_text(encoding="utf-8")
            self.assertIn("DecInfer-02-Lean-ExpectedUtility -> "
                          "DecInfer-01b-Lean-ExpectedUtility", after)

    def test_unicode_arrow_and_deviant_verbs_are_protected_too(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            forms = [rn.ref_forms(
                "MyIA.AI.Notebooks/DecInfer/DecInfer-02-Lean-ExpectedUtility.ipynb",
                "MyIA.AI.Notebooks/DecInfer/DecInfer-01b-Lean-ExpectedUtility.ipynb")]
            for motif in ("A → B", "A devient B"):
                body = motif.replace(
                    "A", "DecInfer-02-Lean-ExpectedUtility").replace(
                    "B", "DecInfer-01b-Lean-ExpectedUtility")
                p = _write(repo, f"docs/{abs(hash(motif))}.md", body + "\n")
                rn.rewrite_file(p, forms)
                self.assertIn(body, p.read_text(encoding="utf-8"))

    def test_same_reference_without_documentation_context_is_rewritten(self):
        # La protection est POSITIONNELLE : le meme stem, hors contexte de
        # documentation, reste un referent perime a reecrire.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "docs/nav.md",
                       "Precedent : DecInfer-02-Lean-ExpectedUtility, voir aussi la suite.")
            forms = [rn.ref_forms(
                "MyIA.AI.Notebooks/DecInfer/DecInfer-02-Lean-ExpectedUtility.ipynb",
                "MyIA.AI.Notebooks/DecInfer/DecInfer-01b-Lean-ExpectedUtility.ipynb")]
            rn.rewrite_file(p, forms)
            after = p.read_text(encoding="utf-8")
            self.assertIn("Precedent : DecInfer-01b-Lean-ExpectedUtility", after)

    def test_preserved_occurrence_does_not_count_as_a_replacement(self):
        # Le compte rendu est celui des remplacements EFFECTUES : une
        # occurrence gardee par le contexte de documentation est un match de
        # `subn` sans ecriture (reserve NanoClaw sur la review de #24819).
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "docs/PARITY-INVENTORY.md",
                       "DecInfer-02-Lean-ExpectedUtility -> "
                       "DecInfer-01b-Lean-ExpectedUtility\n"
                       "Precedent : DecInfer-02-Lean-ExpectedUtility\n")
            forms = [rn.ref_forms(
                "MyIA.AI.Notebooks/DecInfer/DecInfer-02-Lean-ExpectedUtility.ipynb",
                "MyIA.AI.Notebooks/DecInfer/DecInfer-01b-Lean-ExpectedUtility.ipynb")]
            self.assertEqual(rn.rewrite_file(p, forms), 1)
            after = p.read_text(encoding="utf-8")
            self.assertIn("DecInfer-02-Lean-ExpectedUtility -> "
                          "DecInfer-01b-Lean-ExpectedUtility", after)
            self.assertIn("Precedent : DecInfer-01b-Lean-ExpectedUtility", after)

    @unittest.expectedFailure
    def test_dossier_mention_in_prose_is_the_known_limit(self):
        # LIMITE CONNUE, marquee `expectedFailure` et non figee : sans
        # separateur, une mention du DOSSIER en prose reste indistinguable
        # d'un referent de fichier et est recoiffee. Le jour ou un index des
        # dossiers du corpus permet de la proteger, ce test passe au vert
        # inattendu et signale qu'il faut le retourner. Le cas mesure (chemin
        # CSV, avec slash) est couvert par TestDossierComponentNotRewritten.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            body = ("le dossier DecInfer-02-Lean-ExpectedUtility "
                    "contient trois carnets\n")
            p = _write(repo, "docs/nav.md", body)
            forms = [rn.ref_forms(
                "MyIA.AI.Notebooks/DecInfer/DecInfer-02-Lean-ExpectedUtility.ipynb",
                "MyIA.AI.Notebooks/DecInfer/DecInfer-01b-Lean-ExpectedUtility.ipynb")]
            # Comportement ATTENDU (aujourd'hui faux) : la mention du dossier
            # n'est pas un referent de fichier et ne doit pas etre reecrite.
            self.assertEqual(rn.rewrite_file(p, forms), 0)
            self.assertEqual(p.read_text(encoding="utf-8"), body)


class TestDocumentationContextAvecExtension(unittest.TestCase):
    """#28323 : la garde D2 ne voyait pas le contexte de documentation quand
    l'ancien nom etait cite AVEC son extension.

    La forme citee est le plus souvent la TIGNE (sans extension) ; le texte
    continue par `.ipynb devient ...`. La garde lisait `.ipynb` la ou elle
    attendait le marqueur, ne reconnaittait pas `devient`, et la ligne
    d'historique du registre devenait `Y-CSharp.ipynb devient Y-CSharp.ipynb`
    -- une tautologie qui FAUSSAIT l'historique du renommage.

    Mesure : 8 registres de la serie SymbolicLearning (branche de #27309),
    8 lignes d'historique falsifiees avant, 0 apres.
    """

    ANCIEN = "MyIA.AI.Notebooks/SL/SL-8-KnowledgeGraphs-ILP-Csharp.ipynb"
    NOUVEAU = "MyIA.AI.Notebooks/SL/SL-8-KnowledgeGraphs-ILP-CSharp.ipynb"
    ZERO_PAD = "MyIA.AI.Notebooks/SL/SL-08-KnowledgeGraphs-ILP-CSharp.ipynb"

    LIGNE = ('    - "Renommage 2026-11-18 : le jumeau C# '
             "SL-8-KnowledgeGraphs-ILP-Csharp.ipynb devient "
             'SL-08-KnowledgeGraphs-ILP-CSharp.ipynb -- graphie canonique"\n')

    def _paire(self, ancien: str, nouveau: str) -> list[rn.RefForms]:
        return [rn.ref_forms(ancien, nouveau)]

    def test_ligne_d_historique_avec_extension_intacte(self):
        # Cas 1 de l'issue : la ligne d'historique, avant et apres IDENTIQUES,
        # et `rewrite_file` rend 0.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "scripts/notebook_tools/twin_pairs.d/sl-8.yaml",
                       self.LIGNE)
            n = rn.rewrite_file(p, self._paire(self.ANCIEN, self.NOUVEAU))
            self.assertEqual(n, 0)
            self.assertEqual(p.read_text(encoding="utf-8"), self.LIGNE)

    def test_ligne_d_historique_intacte_au_zero_pad_egalement(self):
        # La meme ligne, avec la table qui zero-pade EN PLUS de la casse : le
        # contexte de documentation protege les DEUX formes.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "scripts/notebook_tools/twin_pairs.d/sl-8.yaml",
                       self.LIGNE)
            n = rn.rewrite_file(p, self._paire(self.ANCIEN, self.ZERO_PAD))
            self.assertEqual(n, 0)
            self.assertEqual(p.read_text(encoding="utf-8"), self.LIGNE)

    def test_un_referent_vif_avec_extension_est_reecrit(self):
        # CONTROLE : la protection est POSITIONNELLE. Un referent VIF qui porte
        # l'extension mais aucun contexte de documentation reste un referent
        # perime : il doit etre reecrit.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            p = _write(repo, "docs/nav.md",
                       "Le jumeau C# SL-8-KnowledgeGraphs-ILP-Csharp.ipynb "
                       "est le livre de reference.\n")
            n = rn.rewrite_file(p, self._paire(self.ANCIEN, self.ZERO_PAD))
            self.assertEqual(n, 1)
            self.assertIn("SL-08-KnowledgeGraphs-ILP-CSharp.ipynb",
                          p.read_text(encoding="utf-8"))

    def test_le_contexte_tient_pour_chaque_marqueur(self):
        # Tous les marqueurs de la garde, avec l'extension interposee.
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            for marqueur in ("->", "=>", "→", "⟶", "devient", "renommee en"):
                ligne = (f"SL-8-KnowledgeGraphs-ILP-Csharp.ipynb {marqueur} "
                         "SL-08-KnowledgeGraphs-ILP-CSharp.ipynb\n")
                p = _write(repo, f"docs/{abs(hash(marqueur))}.md", ligne)
                n = rn.rewrite_file(p, self._paire(self.ANCIEN, self.ZERO_PAD))
                with self.subTest(marqueur=marqueur):
                    self.assertEqual(n, 0)
                    self.assertEqual(p.read_text(encoding="utf-8"), ligne)

    def test_les_lignes_d_historique_du_corpus_ne_sont_pas_falsifiees(self):
        """Le corpus reel du depot : chaque registre porte une ligne
        `X.ipynb devient Y.ipynb`. Le pilote, applique a la paire X -> Y, ne
        doit la toucher.

        Mesure du 24/11 sur `main` : 12 lignes de cette forme (serie Planners,
        ConnectFour, DecInfer). Le test echoue si le corpus disparait -- il
        verrait alors la protection sans corpus, ce qui ne prouverait rien.
        """
        registre = Path(__file__).resolve().parents[1] / "twin_pairs.d"
        # Plate ou miroir (#31742) : le corpus se lit par decouverte
        # recursive, sinon les fiches deposees en sous-dossier echappent.
        sys.path.insert(0, str(registre.parent))
        from jumeaux.twin_pairs_layout import discover_fiches  # noqa: E402

        lignes = []
        for p in discover_fiches(registre):
            for ligne in p.read_text(encoding="utf-8").splitlines():
                m = re.search(r"(\S+\.ipynb) devient (\S+\.ipynb)", ligne)
                if m:
                    lignes.append((p.name, m.group(1), m.group(2)))
        self.assertGreaterEqual(len(lignes), 8,
                                "corpus d'historique absent : le test ne prouverait rien")
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            for nom, ancien, nouveau in lignes:
                p = _write(repo, f"registres/{nom}", f"{ancien} devient {nouveau}\n")
                n = rn.rewrite_file(p, [rn.ref_forms(ancien, nouveau)])
                with self.subTest(registre=nom, ancien=ancien):
                    self.assertEqual(n, 0)
                    self.assertIn(f"{ancien} devient {nouveau}",
                                  p.read_text(encoding="utf-8"))


class TestNoyauRust(unittest.TestCase):
    """Le noyau RUST est un noyau de carnet comme les autres : le canon
    partage leDeclare deja (`naming_canon.KERNEL_LANG_SUFFIXES` porte
    "-rust"). Le pilote etait le dernier endroit a l'ignorer : ses 64 carnets
    tombaient en "noyau hors table" (#28323)."""

    def test_le_noyau_rust_est_reconnu(self):
        self.assertEqual(rn.kernel_to_suffix("rust"), "rust")
        self.assertEqual(rn.kernel_to_suffix("RUST"), "rust")

    def test_la_cible_rust_est_canonique(self):
        nom = "GameTheory-04h-Routing-PriceOfAnarchy-Rust.ipynb"
        self.assertEqual(rn.canonical_target(nom, "rust"), nom)
        self.assertIsNone(rn.target_violation(nom))

    def test_le_suffixe_rust_est_appose_et_non_repete(self):
        # Un carnet Rust dont le titre ne porte pas le noyau reçoit le
        # suffixe ; un titre qui le porte ne le reçoit pas DEUX fois.
        self.assertEqual(
            rn.canonical_target("GameTheory-04h-Routing-PriceOfAnarchy.ipynb",
                                "rust"),
            "GameTheory-04h-Routing-PriceOfAnarchy-Rust.ipynb")
        self.assertEqual(
            rn.canonical_target("GameTheory-04h-Routing-PriceOfAnarchy-Rust.ipynb",
                                "rust"),
            "GameTheory-04h-Routing-PriceOfAnarchy-Rust.ipynb")

    def test_propose_ne_tombe_pas_en_noyau_hors_table(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _write_nb(repo, "MyIA.AI.Notebooks/GameTheory/"
                            "GameTheory-04h-Routing-PriceOfAnarchy-Rust.ipynb",
                      _nb([_md("Base.")], kernelspec="rust"))
            table = rn.propose("MyIA.AI.Notebooks/GameTheory", repo)
            self.assertNotIn("noyau hors table", table)
            self.assertIn("CONFORME", table)

    def test_le_noyau_rust_ne_provoque_pas_de_faux_positif_d_infixe(self):
        # Mesure du 24/11 sur les 2098 carnets de l'arbre : AUCUN titre ne
        # porte `Rust` en infixe. Le prix de la regle est donc nul sur l'etat
        # mesure, et le mot reste un mot comme les autres.
        self.assertIsNone(
            rn.target_violation("GameTheory-04h-Routing-PriceOfAnarchy-Rust.ipynb"))
        self.assertEqual(
            rn.target_violation("Tweety-05b-Rust-Argumentation-Rust.ipynb"),
            "mot de noyau en infixe du titre")


class TestNoyauDiaTts(unittest.TestCase):
    """#31009 : l'environnement python `dia-tts` etait un NOYAU HORS TABLE.
    `kernel_to_suffix` renvoyait None, `--propose` ecrivait « A TRANCHER »
    et la regle de padding etait sautee : le carnet ne pouvait pas se nommer
    canoniquement, et la garde de coherence ne le controlait pas
    (`unknown_kernel`, verdict `info`). Arbitrage (voie 2) : l'environnement
    entre dans la table des familles python des DEUX organes."""

    def test_le_noyau_dia_tts_est_reconnu(self):
        self.assertEqual(rn.kernel_to_suffix("dia-tts"), "python")
        self.assertEqual(rn.kernel_to_suffix("DIA-TTS"), "python")

    def test_la_cible_canonique_est_determinee(self):
        # Le carnet de l'arbre : `Audio-02-8-Expressive-TTS-Python.ipynb`.
        # Le zero-pad de l'ORDINAL DE SERIE ne s'applique que si la serie
        # franchit 9 dans le meme dossier (`pad_ordinal`) : le tri
        # lexicographique doit rester correct. La serie Audio va jusqu'a 13.
        self.assertEqual(
            rn.canonical_target("Audio-02-8-Expressive-TTS-Python.ipynb", "python"),
            "Audio-02-8-Expressive-TTS-Python.ipynb")
        self.assertEqual(
            rn.canonical_target("Audio-02-8-Expressive-TTS-Python.ipynb",
                                "python", pad_ordinal=True),
            "Audio-02-08-Expressive-TTS-Python.ipynb")
        self.assertIsNone(
            rn.target_violation("Audio-02-08-Expressive-TTS-Python.ipynb"))

    def test_propose_ne_tombe_pas_en_noyau_hors_table(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _write_nb(repo, "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/"
                            "Audio-02-8-Expressive-TTS-Python.ipynb",
                      _nb([_md("Base.")], kernelspec="dia-tts"))
            # Un carnet d'ordinal 13 dans le MEME dossier : la serie franchit
            # 9, donc l'ordinal a un chiffre est zero-padde (02-08).
            _write_nb(repo, "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/"
                            "Audio-02-13-Foo-Python.ipynb",
                      _nb([_md("Base.")], kernelspec="python3"))
            table = rn.propose("MyIA.AI.Notebooks/GenAI/Audio/02-Advanced", repo)
            self.assertNotIn("noyau hors table", table)
            self.assertIn("RENOMMAGE", table)
            self.assertIn("Audio-02-08-Expressive-TTS-Python.ipynb", table)


class TestNoyauGsplat310(unittest.TestCase):
    """#31805 : `gsplat310` etait un NOYAU HORS TABLE, comme `dia-tts` l'etait
    (#31009). Les deux carnets de `GenAI/3D` qui le portent tombaient en
    « A TRANCHER - noyau hors table » : le suffixe `-Python` ne se decidait
    pas. Le kernelspec mesure dans l'arbre :
    `{"display_name": "Python 3.10 (gsplat)", "language": "python",
    "name": "gsplat310"}`."""

    def test_le_noyau_gsplat310_est_reconnu(self):
        self.assertEqual(rn.kernel_to_suffix("gsplat310"), "python")
        self.assertEqual(rn.kernel_to_suffix("GSPLAT310"), "python")

    def test_la_cible_canonique_est_determinee(self):
        # Le prefixe a initiale lettre (`Gen3D`) vient de la table explicite de
        # l'issue, jamais de l'organe : on mesure ici que le SUFFIXE se decide
        # et que la cible complete satisfait la grammaire.
        self.assertEqual(
            rn.canonical_target("Gen3D-04-3DGS-From-Scratch-with-gsplat.ipynb",
                                "python", pad_ordinal=True),
            "Gen3D-04-3DGS-From-Scratch-with-gsplat-Python.ipynb")
        self.assertIsNone(
            rn.target_violation(
                "Gen3D-04-3DGS-From-Scratch-with-gsplat-Python.ipynb"))

    def test_propose_ne_tombe_pas_en_noyau_hors_table(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _write_nb(repo, "MyIA.AI.Notebooks/GenAI/3D/"
                            "Gen3D-04-3DGS-From-Scratch-with-gsplat.ipynb",
                      _nb([_md("Base.")], kernelspec="gsplat310"))
            table = rn.propose("MyIA.AI.Notebooks/GenAI/3D", repo)
            self.assertNotIn("noyau hors table", table)
            self.assertIn("RENOMMAGE", table)
            self.assertIn("Gen3D-04-3DGS-From-Scratch-with-gsplat-Python.ipynb",
                          table)

    def test_le_nom_reel_de_l_arbre_reste_a_trancher_sur_le_prefixe(self):
        """Temoin du partage des roles : `3D-04-...` (initiale chiffre) est
        hors `STEM_RE`. L'entree du noyau dans la table ne leve PAS ce motif --
        la ligne reste A TRANCHER, pour le prefixe cette fois, et la cible
        lettre porte par la table explicite de l'issue."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _write_nb(repo, "MyIA.AI.Notebooks/GenAI/3D/"
                            "3D-04-3DGS-From-Scratch-with-gsplat.ipynb",
                      _nb([_md("Base.")], kernelspec="gsplat310"))
            table = rn.propose("MyIA.AI.Notebooks/GenAI/3D", repo)
            self.assertNotIn("noyau hors table", table)
            self.assertIn("A TRANCHER", table)
            self.assertIn("cible non canonique", table)


class TestNoyauPy310Gpu(unittest.TestCase):
    """#31802 : `py310-gpu` etait un NOYAU HORS TABLE, comme `gsplat310`
    (#31805) et `dia-tts` (#31009). Le carnet `ML/Vision/4.6c` qui le porte
    tombait en « A TRANCHER - noyau hors table » : le suffixe `-Python` ne se
    decidiait pas. Le kernelspec mesure dans l'arbre :
    `{"display_name": "Py310-Gpu", "language": "py310-gpu",
    "name": "py310-gpu"}`."""

    def test_le_noyau_py310_gpu_est_reconnu(self):
        self.assertEqual(rn.kernel_to_suffix("py310-gpu"), "python")
        self.assertEqual(rn.kernel_to_suffix("PY310-GPU"), "python")

    def test_la_cible_canonique_est_determinee(self):
        # Le prefixe `CV` vient de la table explicite de l'issue, jamais de
        # l'organe : on mesure ici que le SUFFIXE se decide et que la cible
        # complete satisfait la grammaire.
        self.assertEqual(
            rn.canonical_target("CV-06c-Detection-Dazzle-Garment-StyleTransfer.ipynb",
                                "python", pad_ordinal=True),
            "CV-06c-Detection-Dazzle-Garment-StyleTransfer-Python.ipynb")
        self.assertIsNone(
            rn.target_violation(
                "CV-06c-Detection-Dazzle-Garment-StyleTransfer-Python.ipynb"))

    def test_propose_ne_tombe_pas_en_noyau_hors_table(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _write_nb(repo, "MyIA.AI.Notebooks/ML/Vision/"
                            "4.6c-Detection-Dazzle-Garment-StyleTransfer.ipynb",
                      _nb([_md("Base.")], kernelspec="py310-gpu"))
            table = rn.propose("MyIA.AI.Notebooks/ML/Vision", repo)
            self.assertNotIn("noyau hors table", table)


class TestCodeCellNeverRewritten(unittest.TestCase):
    """Defaut 6 : une reference dans une CELLULE DE CODE avait ete reecrite,
    forgeant une source que plus personne n'a executee (C.2). Invariant I2 :
    listee, jamais reecrite ; le fichier entier est refuse (fail-closed) quand
    code et markdown coportent des referents."""

    def test_code_cell_reference_is_listed_and_file_refused(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            nb = _nb([_md(f"Voir {OLD}."),
                      _code(f"path = '{OLD}'")])
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-02-Beta.ipynb", nb)
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "referent code")

            plan = rn.scan_referents(_forms(), repo)
            rel = "MyIA.AI.Notebooks/S/S-02-Beta.ipynb"
            self.assertIn((rel, 1, OLD), plan.code_cells)
            self.assertIn(rel, plan.mixed_refused)
            self.assertNotIn(rel, plan.rewrites)
            # Rien n'est ecrit sur un fichier refuse.
            body = (repo / rel).read_text(encoding="utf-8")
            self.assertIn(OLD, body)


class TestCommittedOutputUntouched(unittest.TestCase):
    """Defaut 7 : une SORTIE commise citant l'ancien nom. Invariant I3 : la
    sortie est un compte-rendu d'execution, jamais un champ d'edition
    (secrets-hygiene regle 6)."""

    def test_output_reference_is_listed_and_never_touched(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            out = {"output_type": "stream", "name": "stdout",
                   "text": [f"lit {OLD}\n"]}
            nb = _nb([_code("print('x')", outputs=[out], exec_count=7)])
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-02-Beta.ipynb", nb)
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "sortie citante")

            plan = rn.scan_referents(_forms(), repo)
            rel = "MyIA.AI.Notebooks/S/S-02-Beta.ipynb"
            self.assertTrue(any(r == rel and i == 0 for r, i, _o in plan.outputs))
            self.assertIn(rel, plan.mixed_refused)
            got = json.loads((repo / rel).read_text(encoding="utf-8"))
            self.assertEqual(got["cells"][0]["outputs"][0]["text"], [f"lit {OLD}\n"])


class TestFragmentedReference(unittest.TestCase):
    """Une reference scindee en elements de liste source JSON
    (["...S-01", "-Alpha..."]) est INVISIBLE au remplacement texte : elle doit
    etre LISTEE (manuel), pas ratee en silence ni cassee."""

    def test_fragmented_reference_is_listed(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            nb = _nb([_md("intro"),
                      {"cell_type": "markdown", "metadata": {},
                       "source": ["Voir S-01", "-Alpha ci-dessus."]}])
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-02-Beta.ipynb", nb)
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "fragmentee")

            plan = rn.scan_referents(_forms(), repo)
            self.assertIn(("MyIA.AI.Notebooks/S/S-02-Beta.ipynb", 1),
                          plan.fragmented)


class TestPapermillMetadataRewritten(unittest.TestCase):
    """metadata.papermill.input_path porte le basename : surface autorisee
    (normalisation tolerate #1), reecrite avec le reste."""

    def test_papermill_path_is_rewritten(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("x")])
            nb["metadata"]["papermill"] = {"input_path": "/abs/old/S-01-Alpha.ipynb",
                                           "output_path": "/abs/old/S-01-Alpha.ipynb"}
            p = _write_nb(repo, "MyIA.AI.Notebooks/S/S-03-Gamma.ipynb", nb)
            rn.rewrite_file(p, _forms())
            got = json.loads(p.read_text(encoding="utf-8"))
            self.assertEqual(got["metadata"]["papermill"]["input_path"],
                             "/abs/old/S-01-Alpha-Python.ipynb")


class TestRelativeLinkDirChangeRefused(unittest.TestCase):
    """#19154 : le prefixe d'un lien relatif n'est PAS recalcule au renommage.
    Quand le renommage change de dossier, reecrire le seul basename fabrique un
    chemin dont le prefixe ne mene plus nulle part (mesure : Search-09d ->
    Discrepancy-02, lien ../../Search/Part1-Foundations/... -> 404 silencieux).
    Refus fail-closed, miroir de I2/I3 : le porteur est liste, jamais reecrit."""

    OLD_X = "MyIA.AI.Notebooks/Search/Part1-Foundations/Search-09d-Komlos.ipynb"
    NEW_X = "MyIA.AI.Notebooks/Discrepancy/Discrepancy-02-Komlos-Lean.ipynb"

    def _forms_x(self):
        return [rn.ref_forms(self.OLD_X, self.NEW_X)]

    def _repo(self, repo, extra_writes):
        _init_repo(repo)
        _write_nb(repo, self.OLD_X, _nb([_md("Cible du renommage.")]))
        for rel, body in extra_writes:
            if rel.endswith(".ipynb"):
                _write_nb(repo, rel, body)
            else:
                _write(repo, rel, body)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "carriers")

    def test_relative_link_dir_change_is_refused(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part2-Structures/notes.md"
            link = "[Komlos](../../Search/Part1-Foundations/Search-09d-Komlos.ipynb)"
            self._repo(repo, [(rel, f"Voir {link} puis conclure.\n")])

            plan = rn.scan_referents(self._forms_x(), repo)

            self.assertIn((rel, "Search-09d-Komlos.ipynb"), plan.path_refused)
            self.assertNotIn(rel, plan.rewrites)
            # Rien n'est ecrit : l'ancien lien survit au scan (passage manuel).
            self.assertIn("../../Search/Part1-Foundations/Search-09d-Komlos.ipynb",
                          (repo / rel).read_text(encoding="utf-8"))

    def test_relative_link_in_notebook_markdown_is_refused(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part2-Structures/Search-10-Zeta.ipynb"
            nb = _nb([_md("Voir [Komlos](../../Search/Part1-Foundations/"
                          "Search-09d-Komlos.ipynb).")])
            self._repo(repo, [(rel, nb)])

            plan = rn.scan_referents(self._forms_x(), repo)

            self.assertIn((rel, "Search-09d-Komlos.ipynb"), plan.path_refused)
            self.assertNotIn(rel, plan.rewrites)
            self.assertNotIn(rel, plan.mixed_refused)

    def test_full_repo_root_path_still_rewritten(self):
        """La forme COMPLETE (chemin depuis la racine) embarque son prefixe :
        remplacee en bloc, elle reste juste -- ce n'est pas un hit."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/README.md"
            self._repo(repo, [(rel, f"chapitres:\n  - {self.OLD_X}\n")])

            plan = rn.scan_referents(self._forms_x(), repo)

            self.assertIn(rel, plan.rewrites)
            self.assertEqual(plan.path_refused, [])
            rn.rewrite_file(repo / rel, self._forms_x())
            self.assertIn(self.NEW_X, (repo / rel).read_text(encoding="utf-8"))

    def test_same_directory_rename_keeps_relative_links_rewritable(self):
        """Regression : meme dossier -> le prefixe relatif reste valide, la
        garde ne doit pas tirer (comportement inchange depuis l'origine)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/S/notes.md"
            _init_repo(repo)
            _write(repo, rel, "[alpha](S/S-01-Alpha.ipynb) voisin.\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "same-dir carrier")

            plan = rn.scan_referents(_forms(), repo)

            self.assertIn(rel, plan.rewrites)
            self.assertEqual(plan.path_refused, [])

    def test_bare_prose_mention_still_rewritten_under_dir_change(self):
        """Frontiere de la garde : une mention de PROSE (nom non precede de
        `/`, porteur HORS du dossier d'origine) reste reecrite -- c'est le nom
        qui change, pas un chemin."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part2-Structures/notes.md"
            self._repo(repo, [(rel, "Le carnet Search-09d-Komlos.ipynb "
                                    "introduisait la borne.\n")])

            plan = rn.scan_referents(self._forms_x(), repo)

            self.assertIn(rel, plan.rewrites)
            self.assertEqual(plan.path_refused, [])

    def test_same_dir_neighbor_bare_link_is_refused(self):
        """Signature (b) : un voisin du dossier d'origine lie le nom NU --
        `(Search-09d-Komlos.ipynb)` resolu contre ce dossier. Apres
        deplacement, la reecriture du basename fabrique un 404 dans le dossier
        d'origine lui-meme (mesure : Search-12a cite Search-11d en nu)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part1-Foundations/Search-10-Tau.ipynb"
            nb = _nb([_md("Precedent : [Komlos](Search-09d-Komlos.ipynb).")])
            self._repo(repo, [(rel, nb)])

            plan = rn.scan_referents(self._forms_x(), repo)

            self.assertIn((rel, "Search-09d-Komlos.ipynb"), plan.path_refused)
            self.assertNotIn(rel, plan.rewrites)

    def test_renamed_file_itself_still_rewritten(self):
        """Le fichier renomme est EXCLU de la signature (b) : ses
        auto-mentions (metadata.papermill, prose) ne sont pas des liens de
        navigation -- les refuser bloquerait la tolerance #1 pour rien."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("Ce carnet Search-09d-Komlos.ipynb etend la borne.")])
            nb["metadata"]["papermill"] = {
                "input_path": "/abs/old/Search-09d-Komlos.ipynb"}
            self._repo(repo, [(self.OLD_X, nb)])

            plan = rn.scan_referents(self._forms_x(), repo)

            self.assertIn(self.OLD_X, plan.rewrites)
            self.assertEqual(plan.path_refused, [])


class TestGenericBasenameDirChangeResolves(unittest.TestCase):
    """#28490 (reserve ai-01 sur la review de #28495) : un basename GENERIQUE
    (README.md, feuille de sous-serie) deplace de dossier ne porte que sa forme
    complete. Un lien RELATIF d'un porteur d'un autre dossier, qui RESOLUT vers
    l'emplacement ANCIEN (`Ancienne/README.md` vu de `ICT/`), ne matche ni un
    pattern de reecriture (raw_total = 0) ni `_path_context_hits` (saute quand
    raw_total vaut 0) : ni reecrit, ni signale, 404 silencieux. Le scan le
    RESOLUT depuis le porteur et le signale (refus, passage manuel) ; un
    `README.md` homonyme dans un autre dossier, NON deplace, n'est pas signe."""

    OLD = "ICT/Ancienne/README.md"
    NEW = "ICT/Nouvelle/Guide.md"

    def _forms(self):
        return [rn.ref_forms(self.OLD, self.NEW)]

    def _repo(self, repo, files):
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        for rel, body in files:
            if isinstance(body, dict):
                _write_nb(repo, rel, body)
            else:
                _write(repo, rel, body)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "base")

    def test_relative_link_resolving_to_moved_generic_file_is_signaled(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            carrier = "ICT/README.md"
            self._repo(repo, [
                (self.OLD, "# Ancienne\n"),
                (carrier, "suite : [suite](Ancienne/README.md)\n"),
            ])

            plan = rn.scan_referents(self._forms(), repo)

            # Le lien relatif resolut vers l'ancien emplacement : SIGNE.
            self.assertIn((carrier, "Ancienne/README.md"), plan.path_refused)
            # ... mais jamais reecrit (basename generique, forme complete seule).
            self.assertNotIn(carrier, plan.rewrites)
            # Rien n'est ecrit : l'ancien lien survit au scan (passage manuel).
            self.assertIn("Ancienne/README.md",
                          (repo / carrier).read_text(encoding="utf-8"))

    def test_homonym_readme_in_other_dir_not_linked_is_ignored(self):
        """Le lien pointe vers un `README.md` homonyme (autre dossier, NON
        deplace) : il ne resout pas vers le fichier deplace -> rien a signaler.
        La precision est structurelle : le chemin reconstitue vers le fichier
        VRAIMENT deplace n'apparait pas dans le porteur."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            carrier = "ICT/README.md"
            self._repo(repo, [
                (self.OLD, "# Ancienne\n"),
                ("ICT/Other/README.md", "# Autre README homonyme\n"),
                (carrier, "autre : [autre](Other/README.md)\n"),
            ])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertEqual(plan.path_refused, [])
            self.assertNotIn(carrier, plan.rewrites)

    def test_markdown_carrier_with_rewritable_occurrence_is_refused(self):
        """Reserve ai-01 (2e tour), volet Markdown : un porteur qui porte AUSSI
        une occurrence reecrivable (la forme complete, raw_total > 0) et un lien
        relatif qui resout vers l'ancien emplacement ne doit jamais etre
        declare reecrivable -- le lien resterait en 404 silencieux. L'ordre des
        branches le garantit par construction (la garde (a)/(b) l'atteint deja
        aujourd'hui ; le volet notebook, lui, etait reellement muet)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            carrier = "ICT/notes.md"
            self._repo(repo, [
                (self.OLD, "# Ancienne\n"),
                (carrier, "cible : " + self.OLD + "\n"
                          "suite : [suite](Ancienne/README.md)\n"),
            ])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertTrue([r for r in plan.path_refused if r[0] == carrier])
            self.assertNotIn(carrier, plan.rewrites)
            # Rien n'est ecrit : passage manuel du fichier entier.
            self.assertIn("Ancienne/README.md",
                          (repo / carrier).read_text(encoding="utf-8"))

    def test_full_form_citation_at_repo_root_still_rewritten(self):
        """Precision du detecteur de liens resolus : un porteur de la RACINE
        cite la forme COMPLETE du fichier deplace. Le chemin reconstitue depuis
        la racine EST cette forme complete, que la reecriture met a jour
        correctement (prefixe et nom ensemble) : le compter comme un lien non
        reecrivable serait un faux refus (mesure en ecrivant le temoin)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            carrier = "notes.md"
            self._repo(repo, [
                (self.OLD, "# Ancienne\n"),
                (carrier, "cible : " + self.OLD + "\n"),
            ])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertIn(carrier, plan.rewrites)
            self.assertEqual(plan.path_refused, [])

    def test_notebook_carrier_relative_link_is_refused(self):
        """Reserve ai-01 (2e tour) : la branche notebook ne consommait pas
        `resolve_hits` -- un carnet dont le SEUL referent est le lien relatif
        resolu (raw_total = det_total = 0, donc pas de motif de reecriture ni
        de detection) etait saute sans aucun signalement."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            carrier = "ICT/Sujet.ipynb"
            self._repo(repo, [
                (self.OLD, "# Ancienne\n"),
                (carrier, _nb([_md("suite : [suite](Ancienne/README.md)\n")])),
            ])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertIn((carrier, "Ancienne/README.md"), plan.path_refused)
            self.assertNotIn(carrier, plan.rewrites)


class TestSameNameDirChangeDetected(unittest.TestCase):
    """#19173 (reserve Hermes sur la review de #19154) : renommage qui change
    de dossier SANS changer de nom. La paire filename y est un no-op,
    eliminee de build_patterns : les citations du nom nu donnaient
    raw_total = 0 et le porteur etait saute AVANT la garde -- ni reecrit, ni
    refuse, 404 silencieux apres le deplacement. Les motifs de detection
    restaurent le refus fail-closed sans fabriquer de reecriture identique :
    un hit de detection seul n'entre jamais dans rewrites ni mixed_refused."""

    OLD = "MyIA.AI.Notebooks/Search/Part1-Foundations/Search-11d-Alpha.ipynb"
    NEW = "MyIA.AI.Notebooks/Search/Part2-Structures/Search-11d-Alpha.ipynb"

    def _forms(self):
        return [rn.ref_forms(self.OLD, self.NEW)]

    def _repo(self, repo, extra_writes):
        _init_repo(repo)
        _write_nb(repo, self.OLD, _nb([_md("Cible du deplacement.")]))
        for rel, body in extra_writes:
            if rel.endswith(".ipynb"):
                _write_nb(repo, rel, body)
            else:
                _write(repo, rel, body)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "carriers")

    def test_neighbor_bare_link_is_refused_not_skipped(self):
        """Le cas mesure par Hermes : un voisin du dossier d'origine lie le
        nom NU -- resolu contre ce dossier, faux apres deplacement. Avant le
        fix, ce porteur n'apparaissait nulle part dans le plan."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part1-Foundations/Search-12-Beta.ipynb"
            nb = _nb([_md("Precedent : [Alpha](Search-11d-Alpha.ipynb).")])
            self._repo(repo, [(rel, nb)])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertIn((rel, "Search-11d-Alpha.ipynb"), plan.path_refused)
            self.assertNotIn(rel, plan.rewrites)

    def test_neighbor_code_cell_citation_is_refused(self):
        """Cellule de code du dossier d'origine citant le nom nu : la
        detection l'allume aussi -- refus et passage manuel plutot qu'un
        open() qui 404 au prochain passage kernel."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part1-Foundations/Search-12-Beta.ipynb"
            nb = _nb([_code('cible = "Search-11d-Alpha.ipynb"')])
            self._repo(repo, [(rel, nb)])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertIn((rel, "Search-11d-Alpha.ipynb"), plan.path_refused)
            self.assertNotIn(rel, plan.rewrites)
            self.assertNotIn(rel, plan.mixed_refused)

    def test_relative_prefix_link_far_away_is_refused(self):
        """Signature (a) sous meme-nom : le lien `../Part1-Foundations/...`
        depuis un tiers dossier -- le prefixe devient faux, refus."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part3-Applications/notes.md"
            link = "[Alpha](../Part1-Foundations/Search-11d-Alpha.ipynb)"
            self._repo(repo, [(rel, f"Voir {link}.\n")])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertIn((rel, "Search-11d-Alpha.ipynb"), plan.path_refused)
            self.assertNotIn(rel, plan.rewrites)

    def test_full_repo_root_path_still_rewritten(self):
        """La forme COMPLETE embarque son prefixe : remplacee en bloc (le
        dossier change), elle reste juste -- pas un hit, une reecriture."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/README.md"
            self._repo(repo, [(rel, f"chapitres:\n  - {self.OLD}\n")])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertIn(rel, plan.rewrites)
            self.assertEqual(plan.path_refused, [])
            rn.rewrite_file(repo / rel, self._forms())
            self.assertIn(self.NEW, (repo / rel).read_text(encoding="utf-8"))

    def test_bare_prose_mention_far_away_is_not_touched(self):
        """Frontiere de la detection : prose hors contexte de chemin, porteur
        hors du dossier d'origine -- le nom ne change pas, la mention reste
        vraie. Ni reecriture identique, ni sur-refus."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            rel = "MyIA.AI.Notebooks/Search/Part3-Applications/notes.md"
            self._repo(repo, [(rel, "Le carnet Search-11d-Alpha.ipynb "
                                    "introduisait la borne.\n")])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertNotIn(rel, plan.rewrites)
            self.assertEqual(plan.path_refused, [])

    def test_renamed_file_itself_is_not_self_refused(self):
        """Le fichier deplace reste exclu des signatures : ses auto-mentions
        ne sont pas des liens de navigation."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("Ce carnet Search-11d-Alpha.ipynb demenage.")])
            self._repo(repo, [(self.OLD, nb)])

            plan = rn.scan_referents(self._forms(), repo)

            self.assertEqual(plan.path_refused, [])
            self.assertNotIn(self.OLD, plan.mixed_refused)


class TestTwoCommitDiscipline(unittest.TestCase):
    """Invariant I6 : commit 1 = git mv purs (R100), commit 2 = referents.
    Le registre est ecrit ; les organes tournent en fin de passe (stubbes ici :
    leur perimetre est le vrai depot, pas le temporaire)."""

    def test_apply_produces_two_commits_ledger_and_clean_renames(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _write(repo, "MyIA.AI.Notebooks/S/README.md",
                   f"La serie ouvre par [{OLD}]({OLD}).")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "referents")
            # La table vit HORS du depot (scratchpad) : le `git add -A` du
            # commit 2 ne doit jamais la capturer.
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n", encoding="utf-8")

            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch.object(rn, "run_organs", return_value=0):
                    rc = rn.main(["--mapping", str(tsv), "--apply",
                                 "--lane", "test-lane",
                                 "--ledger-slug", "test-slug"])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)

            # commit 1 : purs renames R100
            c1 = _git(repo, "diff", "--name-status", base, "HEAD~1")
            self.assertIn(f"R100\t{OLD}\t{NEW}", c1)
            # commit 2 : referents + registre, AUCUN .ipynb re-serialise
            c2 = _git(repo, "diff", "--name-status", "HEAD~1", "HEAD")
            self.assertNotIn(f"R100\t{OLD}\t{NEW}", c2)
            self.assertIn("M\tMyIA.AI.Notebooks/S/README.md", c2)
            # #30717 : un fichier par deplacement, jamais le fichier gele
            self.assertIn("A\tdocs/reference/rename-ledger.d/", c2)
            self.assertNotIn("A\tdocs/reference/rename-ledger.tsv", c2)
            # le notebook renomme n'est PAS re-serialise au commit 2
            self.assertNotIn(f"M\t{NEW}", c2)
            # le registre porte la paire et la lane
            written = list((repo / "docs/reference/rename-ledger.d").glob("*-test-slug.tsv"))
            self.assertEqual(len(written), 1)
            ledger = written[0].read_text(encoding="utf-8")
            self.assertIn(f"{OLD}\t{NEW}", ledger)
            self.assertIn("test-lane", ledger)


    def test_moved_notebook_citing_a_moved_sibling_is_rewritten_in_place(self):
        """#18015 : le plan de referents est scanne avant les git mv. Un
        notebook renomme qui cite un voisin renomme figurait a son ancien
        chemin et l'application echouait (FileNotFoundError) apres le
        commit 1."""
        old2 = "MyIA.AI.Notebooks/S/S-2-Beta.ipynb"
        new2 = "MyIA.AI.Notebooks/S/S-02-Beta-Python.ipynb"
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, old2, _nb([_md(
                "Suite de [S-01-Alpha](S-01-Alpha.ipynb).")]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "voisin")
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n{old2}\t{new2}\n", encoding="utf-8")

            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch.object(rn, "run_organs", return_value=0):
                    rc = rn.main(["--mapping", str(tsv), "--apply",
                                 "--lane", "test-lane"])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)
            self.assertFalse((repo / old2).exists())
            body = (repo / new2).read_text(encoding="utf-8")
            self.assertIn("S-01-Alpha-Python.ipynb", body)
            self.assertNotIn("(S-01-Alpha.ipynb)", body)
            c2 = _git(repo, "diff", "--name-status", "HEAD~1", "HEAD")
            self.assertIn(f"M\t{new2}", c2)


class TestManualGate(unittest.TestCase):
    """Un plan incomplet ne doit jamais demarrer de mouvement implicite."""

    def _exercise(self, field: str, entry: object) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            plan = rn.Plan()
            getattr(plan, field).append(entry)
            output = io.StringIO()
            with mock.patch.object(rn, "repo_root", return_value=repo), \
                 mock.patch.object(rn, "load_mapping", return_value=[(OLD, NEW)]), \
                 mock.patch.object(rn, "scan_referents", return_value=plan), \
                 mock.patch.object(rn, "move_file") as move, \
                 mock.patch("sys.stdout", output):
                rc = rn.main(["--mapping", "test", "--apply"])
            self.assertNotEqual(rc, 0)
            move.assert_not_called()
            self.assertTrue((repo / OLD).exists())
            self.assertFalse((repo / NEW).exists())
            self.assertEqual(_git(repo, "rev-parse", "HEAD").strip(), base)
            self.assertIn(OLD, output.getvalue())
            self.assertIn(f"{field}=1", output.getvalue())

    def test_mixed_refused_blocks(self):
        self._exercise("mixed_refused", OLD)

    def test_path_refused_blocks(self):
        self._exercise("path_refused", (OLD, "ancien.ipynb"))

    def test_code_cell_blocks(self):
        self._exercise("code_cells", (OLD, 1, "ancien.ipynb"))

    def test_fragmented_blocks(self):
        self._exercise("fragmented", (OLD, 1))

    def test_real_code_reference_blocks_before_move(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            carrier = "MyIA.AI.Notebooks/S/S-02-Beta.ipynb"
            _write_nb(repo, carrier, _nb([_code('open("S-01-Alpha.ipynb")')]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "code reference")
            base = _git(repo, "rev-parse", "HEAD").strip()
            output = io.StringIO()
            with mock.patch.object(rn, "repo_root", return_value=repo), \
                 mock.patch.object(rn, "load_mapping", return_value=[(OLD, NEW)]), \
                 mock.patch("sys.stdout", output):
                rc = rn.main(["--mapping", "test", "--apply"])
            self.assertNotEqual(rc, 0)
            self.assertIn(carrier, output.getvalue())
            self.assertIn("code_cells=1", output.getvalue())
            self.assertTrue((repo / OLD).exists())
            self.assertFalse((repo / NEW).exists())
            self.assertEqual(_git(repo, "rev-parse", "HEAD").strip(), base)

    def test_allow_manual_applies_and_reports_counts(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            plan = rn.Plan()
            plan.code_cells.append((OLD, 1, "ancien.ipynb"))
            output = io.StringIO()
            with mock.patch.object(rn, "repo_root", return_value=repo), \
                 mock.patch.object(rn, "load_mapping", return_value=[(OLD, NEW)]), \
                 mock.patch.object(rn, "scan_referents", return_value=plan), \
                 mock.patch.object(rn, "run_organs", return_value=0), \
                 mock.patch("sys.stdout", output):
                rc = rn.main(["--mapping", "test", "--apply", "--allow-manual"])
            self.assertEqual(rc, 0)
            self.assertTrue((repo / NEW).exists())
            verdict = next(line for line in output.getvalue().splitlines()
                           if line.startswith("VERDICT"))
            self.assertIn("code_cells=1", verdict)
            self.assertIn("mixed_refused=0", verdict)
            self.assertIn("path_refused=0", verdict)
            self.assertIn("fragmented=0", verdict)


class TestMappingRefusals(unittest.TestCase):
    """Gardes d'entree : table perimee, collision interne, cible deja la."""

    def test_missing_source_file_refuses(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text("MyIA.AI.Notebooks/S/S-09-Absent.ipynb\t"
                           "MyIA.AI.Notebooks/S/S-09-Absent-Python.ipynb\n",
                           encoding="utf-8")
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                rc = rn.main(["--mapping", str(tsv)])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 1)

    def test_duplicate_targets_refuse(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-01-Bis.ipynb", _nb([_md("y")]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "bis")
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n"
                           "MyIA.AI.Notebooks/S/S-01-Bis.ipynb\t" + NEW + "\n",
                           encoding="utf-8")
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                rc = rn.main(["--mapping", str(tsv)])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 1)


class TestRebaseHelper(unittest.TestCase):
    """--rebase-helper : reecrire les lignes AJOUTEES d'une branche qui citent
    un ancien nom du registre ; dry-run par defaut ; les notebooks restent
    manuels (C.2 : la lane qui edite une cellule la re-execute)."""

    def _setup(self, repo: Path) -> None:
        base = _init_repo(repo)
        (repo / rn.LEDGER_RELPATH).parent.mkdir(parents=True, exist_ok=True)
        (repo / rn.LEDGER_RELPATH).write_text(
            "ancien\tnouveau\tdate\tlane\n"
            f"{OLD}\t{NEW}\t2026-09-25\ttest\n", encoding="utf-8", newline="")
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "registre")
        _write(repo, "docs/notes.md", f"Nouvelle note citant {OLD}.\n")
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "branche qui cite l'ancien nom")
        # Le helper diff contre origin/main : fabrique la ref sans remote reel.
        _git(repo, "update-ref", "refs/remotes/origin/main", base)

    def test_dry_run_then_apply(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._setup(repo)
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                rc = rn.main(["--rebase-helper"])
                self.assertEqual(rc, 0)
                self.assertIn(OLD, (repo / "docs/notes.md").read_text(encoding="utf-8"))
                rc = rn.main(["--rebase-helper", "--apply"])
                self.assertEqual(rc, 0)
            finally:
                os.chdir(cwd)
            body = (repo / "docs/notes.md").read_text(encoding="utf-8")
            self.assertIn(NEW, body)
            self.assertNotIn(OLD, body)

    def test_repeated_header_is_not_read_as_a_rename(self):
        """#16231 : l'en-tete REPETE du registre ne doit pas devenir un
        renommage « ancien » -> « nouveau ».

        Le registre est appendu par plusieurs branches en parallele : deux
        branches qui le creent chacune ecrivent l'en-tete, et la fusion peut
        en laisser deux dans le meme fichier. Un lecteur qui saute seulement
        la premiere ligne prend l'en-tete repete pour une entree : le motif
        construit sur `ancien`/`nouveau` reconnait alors le mot « ancien »
        dans toute ligne de prose ajoutee, et `--apply` la reecrit en
        « nouveau » sans le signaler.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._setup(repo)
            ledger = repo / rn.LEDGER_RELPATH
            ledger.write_text(
                ledger.read_text(encoding="utf-8") + "ancien\tnouveau\tdate\tlane\n",
                encoding="utf-8", newline="")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "en-tete repete")
            _write(repo, "docs/prose.md", "Le mot ancien reste intact dans la prose.\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "prose")
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                rc = rn.main(["--rebase-helper", "--apply"])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)
            body = (repo / "docs/prose.md").read_text(encoding="utf-8")
            self.assertIn("ancien", body)
            self.assertNotIn("nouveau", body)

    def test_append_ledger_repares_a_missing_trailing_newline(self):
        """#16231 : une entree ajoutee a un registre qui ne finit pas par un
        saut de ligne serait concatenee a la derniere, qui deviendrait
        illisible pour tout lecteur.

        #30717 : le registre ecrit est desormais le fichier du deplacement
        sous `rename-ledger.d/` ; le fichier gele n'est jamais touche."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            frozen = repo / rn.LEDGER_RELPATH
            frozen.parent.mkdir(parents=True, exist_ok=True)
            frozen.write_text(
                "ancien\tnouveau\tdate\tlane\nA\tB\t2026-11-11\tlane",
                encoding="utf-8", newline="")
            target = repo / rn.LEDGER_DIR_RELPATH / "2026-12-06-x.tsv"
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(
                "ancien\tnouveau\tdate\tlane\nA\tB\t2026-11-11\tlane",
                encoding="utf-8", newline="")
            rn.append_ledger([("C", "D")], "lane-x", repo,
                             slug="x", date="2026-12-06")
            lines = target.read_text(encoding="utf-8").splitlines()
            self.assertEqual(len(lines), 3)
            self.assertEqual(lines[1], "A\tB\t2026-11-11\tlane")
            self.assertTrue(lines[2].startswith("C\tD\t"))
            # le fichier gele est reste intact, saut de ligne final compris
            self.assertEqual(
                frozen.read_text(encoding="utf-8"),
                "ancien\tnouveau\tdate\tlane\nA\tB\t2026-11-11\tlane")

    def test_append_ledger_rend_un_chemin_posix(self):
        """Le chemin du registre passe a `git add` : sur Windows, une forme
        `docs\\reference\\...` est lue par git comme un pathspec echappe et
        l'entree est refusee (constate sur la tranche SMT #31812, PR #33184).

        Le chemin rendu doit donc etre POSIX, quel que soit le systeme.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            rel = rn.append_ledger([("C", "D")], "lane-x", repo,
                                   slug="x", date="2026-12-06")
            rendered = str(rel)
            self.assertNotIn("\\", rendered)
            self.assertTrue(rendered.startswith("docs/"))
            self.assertTrue(rendered.endswith(".tsv"))
            # le fichier existe bien a l'emplacement rendu (chemin resolu)
            self.assertTrue((repo / rel).is_file())


class TestPropose(unittest.TestCase):
    """--propose : table canonique, noyaux lus, preuve -Lean-Python citee,
    verdicts CONFORME/EXCLU, collision detectee."""

    def test_propose_table(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-02-Beta-Lean-Native.ipynb",
                      _nb([_md("x")], kernelspec="lean4-wsl"))
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-03-Gamma.ipynb",
                      _nb([_md("x"),
                           _code("import subprocess\nsubprocess.run(['lake','build'])")]))
            _write_nb(repo, "MyIA.AI.Notebooks/S/research.ipynb",
                      _nb([_md("x")]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "serie")

            table = rn.propose("MyIA.AI.Notebooks/S", repo)
            self.assertIn("`MyIA.AI.Notebooks/S/S-02-Beta-Lean-Native.ipynb` | "
                          "`MyIA.AI.Notebooks/S/S-02-Beta-Lean.ipynb`", table)
            self.assertIn("RENOMMAGE", table)
            self.assertIn("cell 1", table)          # preuve lean-python citee
            self.assertIn("EXCLU", table)           # research.ipynb
            self.assertIn("S-03-Gamma-Lean-Python", table)


class TestDashPrefixedSeriesReferents(unittest.TestCase):
    """#31973, second constat : les formes NUE et RELATIVE d'une serie a prefixe
    a tiret n'etaient pas reecrites (980 substitutions a la main sur la tranche
    QuantConnect #31813). `build_patterns` ne juge l'identifiant de serie que
    par `STEM_RE` : la grammaire a un token laissait ces series hors des formes
    courtes, donc seule la forme complete (chemin de depot) etait reecrite."""

    QC_OLD = "MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-01-Setup.ipynb"
    QC_NEW = "MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-01-Setup-Python.ipynb"
    CLOUD_OLD = ("MyIA.AI.Notebooks/QuantConnect/Python/"
                 "QC-Py-Cloud-10-RL-DQN-Trading.ipynb")
    CLOUD_NEW = ("MyIA.AI.Notebooks/QuantConnect/Python/"
                 "QC-Py-Cloud-10-RL-DQN-Trading-Python.ipynb")

    def _forms(self) -> list[rn.RefForms]:
        return [rn.ref_forms(self.QC_OLD, self.QC_NEW),
                rn.ref_forms(self.CLOUD_OLD, self.CLOUD_NEW)]

    def test_bare_stem_and_relative_link_are_rewritten(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("Voir [QC-Py-01](QC-Py-01-Setup.ipynb) "
                          "et QC-Py-01-Setup."),
                      _md("Cloud : [voisin](QC-Py-Cloud-10-RL-DQN-Trading.ipynb).")])
            p = _write_nb(repo, "MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-02-X.ipynb",
                          nb)
            rn.rewrite_file(p, self._forms())
            cells = json.loads(p.read_text(encoding="utf-8"))["cells"]
        text = "".join("".join(c["source"]) for c in cells)
        self.assertIn("[QC-Py-01](QC-Py-01-Setup-Python.ipynb)", text)
        self.assertIn("et QC-Py-01-Setup-Python.", text)
        self.assertIn("[voisin](QC-Py-Cloud-10-RL-DQN-Trading-Python.ipynb)", text)

    def test_abbrev_keeps_the_whole_prefix(self):
        """L'abregee d'une serie a tiret est `Prefixe-NN`, prefixe entier : le
        numero qui suit est l'ordinal de serie, pas un fragment de titre."""
        f = rn.ref_forms(self.CLOUD_OLD, self.CLOUD_NEW)
        self.assertEqual(f.abbrev, "QC-Py-Cloud-10")

    def test_a_longer_name_is_not_recoiffed_by_a_shorter_series(self):
        """`QC-Py-01` ne reecrit pas `QC-Py-01-Setup-Extra` : l'abregee n'est
        portante qu'avec une queue de suffixe, et le stem exige sa frontiere."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            nb = _nb([_md("Voir [autre](QC-Py-01-Setup-Extra.ipynb).")])
            p = _write_nb(repo, "MyIA.AI.Notebooks/QuantConnect/Python/QC-Py-02-X.ipynb",
                          nb)
            rn.rewrite_file(p, self._forms())
            cells = json.loads(p.read_text(encoding="utf-8"))["cells"]
        self.assertIn("[autre](QC-Py-01-Setup-Extra.ipynb)",
                      "".join("".join(c["source"]) for c in cells))


class TestProposePrefixFilter(unittest.TestCase):
    """--propose --prefix : ne proposer que les carnets d'une serie (c0337).

    Le filtre lit le prefixe de serie par `naming_canon.SERIES_NUM_RE` --
    donc il sait lire les prefixees a tiret (QC-Py, Argumentation-Obs) que
    le filtre de repertoire seul ne pouvait pas separer dans un dossier
    multi-series (#31801 : 79 carnets)."""

    def test_prefix_selects_matching_series_only(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, "MyIA.AI.Notebooks/S/QC-Py-05-Foo-Python.ipynb",
                      _nb([_md("x")]))
            _write_nb(repo, "MyIA.AI.Notebooks/S/Other-01-Bar-Python.ipynb",
                      _nb([_md("y")]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "serie")

            table = rn.propose("MyIA.AI.Notebooks/S", repo, prefix="QC-Py")
        self.assertIn("QC-Py-05-Foo-Python", table)
        self.assertNotIn("Other-01-Bar-Python", table)

    def test_no_prefix_includes_all_series(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, "MyIA.AI.Notebooks/S/QC-Py-05-Foo-Python.ipynb",
                      _nb([_md("x")]))
            _write_nb(repo, "MyIA.AI.Notebooks/S/Other-01-Bar-Python.ipynb",
                      _nb([_md("y")]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "serie")

            table = rn.propose("MyIA.AI.Notebooks/S", repo)
        self.assertIn("QC-Py-05-Foo-Python", table)
        self.assertIn("Other-01-Bar-Python", table)


class TestReview17801Guards(unittest.TestCase):
    """Controles positifs des trois points de la review ai-01 (#17801,
    review 5316644366) : chacun FABRIQUE le defaut constate, puis verifie que
    l'outil le ferme au lieu de le reproduire."""

    def _serie_repo(self, repo: Path, files: list[tuple[str, dict]]) -> None:
        _init_repo(repo)
        for rel, nb in files:
            _write_nb(repo, rel, nb)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "serie")

    def test_1_apply_refuses_dirty_tree(self):
        """>--apply` sur un arbre non propre : refus rc=1, RIEN committe.
        Un scratch/un body de PR en cours ne doit jamais partir dans le commit
        de referents d'un renommage."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            (repo / "scratch.txt").write_text("wip d'une autre session",
                                              encoding="utf-8")
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n", encoding="utf-8")
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                rc = rn.main(["--mapping", str(tsv), "--apply"])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 1)
            # aucun commit cree, la tete n'a pas bouge
            self.assertEqual(_git(repo, "rev-parse", "HEAD").strip(), base)
            self.assertTrue((repo / OLD).is_file())
            self.assertFalse((repo / NEW).exists())

    def test_2_lean_tail_python_kernel_without_proof_goes_to_arbitrate(self):
        """`-Lean` sous python3 SANS preuve : A TRANCHER, jamais un -Python
        silencieux qui effacerait l'information de pilotage (l'inverse exact
        du garde check_kernel_suffix_canon de cette meme PR)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._serie_repo(repo, [
                ("MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean.ipynb",
                 _nb([_md("lab"), _code("print('aucun appel lake')")])),
            ])
            table = rn.propose("MyIA.AI.Notebooks/S", repo)
            self.assertIn("`MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean.ipynb` | "
                          "`MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean.ipynb`", table)
            self.assertIn("A TRANCHER", table)
            self.assertIn("sans preuve", table)
            self.assertNotIn("S-01-FOL-Lab-Python", table)

    def test_2b_run_wsl_lake_build_string_counts_as_proof(self):
        """`run_wsl(f"cd ... && lake build X")` : le pilotage indirect via
        chaine de commande compte comme preuve citee (defaut mesure par ai-01
        sur Tweety-02d/3b/5d/5e, invisibles aux quatre motifs d'origine)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._serie_repo(repo, [
                ("MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean.ipynb",
                 _nb([_md("lab"),
                      _code('run_wsl(f"cd {to_wsl(LAKE_DIR)} && '
                            'lake build FormalLogic.FolBridge")')])),
            ])
            table = rn.propose("MyIA.AI.Notebooks/S", repo)
            self.assertIn("`MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean-Python.ipynb`",
                          table)
            self.assertIn("cell 1", table)
            self.assertIn("lake build", table)

    def test_3_non_canonical_target_falls_to_arbitrate(self):
        """Une cible qui ne satisfait pas elle-meme la grammaire (mot de noyau
        en infixe, ou pas de prefixe de serie) tombe en A TRANCHER : la livrer
        promettrait un SECOND renommage."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._serie_repo(repo, [
                # prefixe Z3 suivi de Python puis du numero : STEM_RE ne matche
                # pas, l'ancien code se bornait a apposer le suffixe.
                ("MyIA.AI.Notebooks/Z3/Z3-Python-13-UnsatCores.ipynb",
                 _nb([_md("x")])),
                # pas de prefixe, separateur _ : hors grammaire.
                ("MyIA.AI.Notebooks/Z3-Linq2Z3/01_Linq2Z3_Intro.ipynb",
                 _nb([_md("x")], kernelspec=".net-csharp")),
            ])
            table = rn.propose("MyIA.AI.Notebooks/Z3", repo)
            table += rn.propose("MyIA.AI.Notebooks/Z3-Linq2Z3", repo)
            self.assertNotIn("Z3-Python-13-UnsatCores-Python", table)
            self.assertNotIn("01_Linq2Z3_Intro-CSharp", table)
            self.assertEqual(table.count("A TRANCHER"), 2)
            self.assertIn("non canonique", table)

    def test_4_commit_messages_cite_source_no_hardcoded_attribution(self):
        """Les commits citent la SOURCE de la table (--mapping), sans co-auteur
        ni reference d'issue codes en dur : la lane qui execute n'est pas
        toujours ce modele, la table ne vient pas toujours de la meme issue."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write(repo, "MyIA.AI.Notebooks/S/README.md",
                   f"La serie ouvre par [{OLD}]({OLD}).")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "referents")
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n", encoding="utf-8")
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch.object(rn, "run_organs", return_value=0):
                    rc = rn.main(["--mapping", str(tsv), "--apply",
                                 "--lane", "test-lane"])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)
            log = _git(repo, "log", "--format=%B", "-2")
            self.assertIn(str(tsv), log)          # source citee
            self.assertNotIn("Claude", log)       # pas de co-auteur code en dur
            self.assertNotIn("#17784", log)       # pas d'issue codee en dur

    def test_5_rebase_helper_absent_ledger_is_friendly(self):
        """Registre absent : message clair, rc 0, aucune trace d'erreur."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            self.assertFalse((repo / rn.LEDGER_RELPATH).exists())
            rc = rn.rebase_helper(apply=False, repo=repo)
            self.assertEqual(rc, 0)


class TestPathLengthNotAViolation(unittest.TestCase):
    """#17834 : target_violation recoit un chemin relatif dans main(), et STEM_RE
    est ancree en debut de stem. Resultat avant fix : 31/31 avertissements
    <<prefixe absent>> sur des cibles canoniques (table SmartContracts). Le fix
    (PR #18194, MERGED sur main 28/09) extrait le basename via
    `new.rsplit("/", 1)[-1]` au site d'appel de main() l.828.

    Cette PR n'apporte pas le fix : elle ajoute les tests de non-regression
    qui pincent le site d'appel l.828. Avant ce PR, les tests
    `test_long_path_canonical_returns_none` et `test_long_path_passes_through_main_loop`
    etaient des miroirs auto-coherents : ils appliquaient `os.path.basename`
    eux-memes avant d'appeler `target_violation`, donc ils passaient au vert
    sur le code non corrige exactement comme sur le corrige. Le seul test
    qui pince reellement le site d'appel est `test_main_loop_passes_basename`
    ci-dessous : il passe par `main()` et verifie les appels a
    `target_violation` (controle positif).
    """

    def test_main_loop_passes_basename(self):
        """Le site d'appel l.828 doit passer le BASENAME a target_violation,
        pas le chemin complet.

        Controle positif : si quelqu'un reintroduit `target_violation(new)` au
        lieu de `target_violation(new.rsplit("/", 1)[-1])`, ce test ROUGE --
        le mock enregistre le chemin complet comme argument et leve.
        """
        captured = []
        real_target_violation = rn.target_violation

        def spy(name):
            captured.append(name)
            return real_target_violation(name)

        full_new = (
            "MyIA.AI.Notebooks/SymbolicAI/SmartContracts/"
            "00-Foundations/SC-01-Setup-Foundry-Python.ipynb"
        )
        old_in_repo = "MyIA.AI.Notebooks/S/S-01-Alpha.ipynb"
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{old_in_repo}\t{full_new}\n", encoding="utf-8")
            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch.object(rn, "target_violation",
                                       side_effect=spy), \
                     mock.patch.object(rn, "run_organs", return_value=0):
                    rc = rn.main(["--mapping", str(tsv)])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)
            # L.828 a appele target_violation avec le basename de `new`,
            # pas le chemin complet -- sinon STEM_RE detecterait le prefixe
            # `SymbolicAI/` et imprimerait <<prefixe absent>>.
            self.assertTrue(captured,
                "target_violation doit etre appele au moins une fois sur la cible")
            for arg in captured:
                self.assertNotIn("/", arg,
                    f"target_violation appele avec chemin complet '{arg}' "
                    f"-- le site d'appel l.828 doit extraire le basename")

    def test_infixe_kernel_toujours_detecte_apres_fix(self):
        """Le fix ne casse pas le verdict sur infixe kernel (cas SC-7b ERC20)."""
        self.assertEqual(
            rn.target_violation(
                "SC-07b-ERC20-Lean-Verification-Companion-Python.ipynb"
            ),
            "mot de noyau en infixe du titre",
        )

    def test_non_grammar_toujours_detecte_apres_fix(self):
        """Cible non grammaticale (mauvais prefixe) -> toujours signalee."""
        self.assertIsNotNone(rn.target_violation("not-a-notebook.txt"))


class TestConflictingTargetsCaseOnly(unittest.TestCase):
    """Defaut 8 : sur un FS insensible a la casse (NTFS), un renommage
    case-only (-Csharp -> -CSharp) voyait sa cible « deja presente » parce
    qu'elle EST la source -- --apply refusait toute la vague. Le garde doit
    signaler une cible existante DISTINCTE de sa source, pas la cible
    case-only. Le runner CI etant sensible a la casse, la vue NTFS est
    simulee par un hardlink : deux chemins, un meme inode."""

    def test_case_only_target_same_inode_is_not_a_conflict(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            src_rel = "MyIA.AI.Notebooks/S/S-03-Csharp.ipynb"
            tgt_rel = "MyIA.AI.Notebooks/S/S-03-CSharp.ipynb"
            src = _write_nb(repo, src_rel, _nb([_md("x")]))
            # Sur NTFS la cible case-only « existe » deja (meme fichier) ;
            # sur un FS sensible a la casse (CI), un hardlink produit le
            # meme inode sous les deux chemins.
            if not (repo / tgt_rel).exists():
                os.link(src, repo / tgt_rel)
            self.assertTrue((repo / tgt_rel).exists())
            self.assertEqual(rn.conflicting_targets([(src_rel, tgt_rel)], repo),
                             [])

    def test_foreign_existing_target_is_still_a_conflict(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            # Cible preexistante a un nom SANS collision de casse avec la
            # source : sinon l'ecriture l'ecraserait sur NTFS avant le test.
            src_rel = "MyIA.AI.Notebooks/S/S-03-Csharp.ipynb"
            tgt_rel = "MyIA.AI.Notebooks/S/S-09-Foreign.ipynb"
            _write_nb(repo, src_rel, _nb([_md("source")]))
            _write_nb(repo, tgt_rel, _nb([_md("etranger")]))
            self.assertEqual(rn.conflicting_targets([(src_rel, tgt_rel)], repo),
                             [tgt_rel])


class TestCaseOnlyRenameCommits(unittest.TestCase):
    """Defaut 9 (#19159) : un renommage de casse seule ne se committait pas.

    Le `git mv` reussissait et la vague restait a MOITIE appliquee : le commit 1
    nommait ses deux chemins, et git refuse un pathspec des que l'index porte une
    variante de casse du chemin nomme (`will not add file alias`), meme quand
    l'index porte deja la bonne casse. Trois proprietes sont verifiees ici, et
    la premiere vaut sur toute plateforme : l'index doit finir sur la casse
    CIBLE, `--apply` doit produire un commit, et la garde d'index etranger doit
    survivre a la disparition du pathspec.
    """

    OLD_CASE = "MyIA.AI.Notebooks/S/S-03-Reasoning-Csharp.ipynb"
    NEW_CASE = "MyIA.AI.Notebooks/S/S-03-Reasoning-CSharp.ipynb"

    def _repo_casse(self, repo: Path) -> str:
        """Depot temporaire avec un notebook dont le suffixe est en casse basse."""
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        _git(repo, "config", "core.ignorecase", "true")
        _write_nb(repo, self.OLD_CASE, _nb([_md("Base.")]))
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "base")
        return _git(repo, "rev-parse", "HEAD").strip()

    def test_move_records_the_target_case_in_the_index(self):
        """L'index doit porter la casse CIBLE : c'est ce que le `git mv` direct
        ne faisait pas, et ce qui faisait echouer le commit."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._repo_casse(repo)
            rn.move_file(repo, self.OLD_CASE, self.NEW_CASE)
            suivis = _git(repo, "ls-files")
            self.assertIn(self.NEW_CASE, suivis)
            self.assertNotIn(self.OLD_CASE, suivis)
            self.assertTrue((repo / self.NEW_CASE).is_file())

    def test_apply_commits_a_case_only_rename(self):
        """Le cas fondateur : `--apply` doit rendre 0 et committer la casse cible.

        Le notebook se cite lui-meme et un README le cite : le commit 2 (referents)
        touche donc AUSSI le chemin renomme, ce qui eprouve les deux commits sur
        la casse seule, pas seulement le premier.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._repo_casse(repo)
            nom = self.OLD_CASE.rsplit("/", 1)[-1]
            _write_nb(repo, self.OLD_CASE, _nb([_md(f"Voir {nom}.")]))
            _write(repo, "MyIA.AI.Notebooks/S/README.md", f"Serie : [{nom}]({nom}).")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "referents")
            base = _git(repo, "rev-parse", "HEAD").strip()
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{self.OLD_CASE}\t{self.NEW_CASE}\n", encoding="utf-8")

            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch.object(rn, "run_organs", return_value=0):
                    rc = rn.main(["--mapping", str(tsv), "--apply",
                                  "--lane", "test-lane"])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)

            c1 = _git(repo, "diff", "--name-status", base, "HEAD~1")
            self.assertIn(self.NEW_CASE, c1)
            head = _git(repo, "ls-tree", "-r", "--name-only", "HEAD")
            self.assertIn(self.NEW_CASE, head)
            self.assertNotIn(self.OLD_CASE, head)
            self.assertEqual(_git(repo, "status", "--porcelain").strip(), "")
            # le commit 2 a bien emporte le referent, et le notebook deplace
            c2 = _git(repo, "diff", "--name-status", "HEAD~1", "HEAD")
            self.assertIn("MyIA.AI.Notebooks/S/README.md", c2)

    def test_commit_moves_refuses_a_foreign_staged_path(self):
        """La garde que portait le pathspec doit survivre a son retrait : un
        chemin etranger dans l'index fait refuser la passe, sans rien committer."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._repo_casse(repo)
            rn.move_file(repo, self.OLD_CASE, self.NEW_CASE)
            _write(repo, "Intrus.md", "x\n")
            _git(repo, "add", "Intrus.md")

            rc = rn.commit_moves(repo, {self.OLD_CASE, self.NEW_CASE}, "c1")
            self.assertEqual(rc, 1)
            self.assertEqual(_git(repo, "rev-parse", "HEAD").strip(), base)


class Test19157IdempotenceEtNoyauEnTete(unittest.TestCase):
    """#19157 defauts 1 et 2 : `canonical_target` n'etait pas idempotent sur un
    nom deja en `-Lean-Python`, et un mot de noyau EN TETE de titre passait sous
    le radar de `target_violation`.

    Les tests ci-dessous fabriquent le defaut et pincent le verdict. La
    contre-epreuve d'ensemble est le diff de `--propose` sur tout l'arbre, cite
    dans le body de la PR (critere 5 de l'issue) : 5 cibles mortes qui
    redeviennent CONFORME, 44 cibles qui repetent le noyau qui tombent en
    A TRANCHER.
    """

    SIX_TWEETY = (
        "Tweety-02d-FOL-Lab-Lean-Python.ipynb",
        "Tweety-02e-Preuves-Hilbert-Gentzen-Lean-Python.ipynb",
        "Tweety-02f-Modal-Zoo-Lean-Python.ipynb",
        "Tweety-03b-Modal-Lab-Lean-Python.ipynb",
        "Tweety-05d-Stable-Synthesis-Lean-Python.ipynb",
        "Tweety-05e-Propositional-Lab-Lean-Python.ipynb",
    )

    def test_1_idempotence_sur_tout_l_arbre(self):
        """Critere 1 : `canonical_target(canonical_target(x, k), k) ==
        canonical_target(x, k)` sur tout `MyIA.AI.Notebooks`.

        Les quatre suffixes sont eprouves, pas seulement le noyau detecte : la
        propriete doit tenir pour tout appel, y compris ceux qu'un appelant
        ferait avec un autre noyau.
        """
        root = Path(__file__).resolve().parents[3] / "MyIA.AI.Notebooks"
        noms = sorted({p.name for p in root.rglob("*.ipynb")})
        self.assertGreater(len(noms), 1000, f"arbre de notebooks absent sous {root}")
        for nom in noms:
            for noyau in ("python", "csharp", "lean", "lean-python"):
                une_fois = rn.canonical_target(nom, noyau)
                with self.subTest(notebook=nom, noyau=noyau):
                    self.assertEqual(rn.canonical_target(une_fois, noyau), une_fois)

    def test_1b_idempotence_hors_grammaire(self):
        """Le retour anticipe (nom hors grammaire de serie) empilait lui aussi :
        `Diagnostic-Medical` -> `-Python` -> `-Python-Python`."""
        for nom, noyau, cible in (
            ("Diagnostic-Medical.ipynb", "python", "Diagnostic-Medical-Python.ipynb"),
            ("Diagnostic-Medical-Python.ipynb", "python", "Diagnostic-Medical-Python.ipynb"),
            ("SmartGrid-Energy-Lean.ipynb", "lean", "SmartGrid-Energy-Lean.ipynb"),
        ):
            with self.subTest(notebook=nom):
                self.assertEqual(rn.canonical_target(nom, noyau), cible)

    def test_2_les_six_noms_tweety_sortent_conformes(self):
        """Critere 2 : les six cibles de la serie Tweety sont deja canoniques."""
        for nom in self.SIX_TWEETY:
            with self.subTest(notebook=nom):
                self.assertEqual(rn.canonical_target(nom, "lean-python"), nom)
                self.assertIsNone(rn.target_violation(nom))

    def test_3_noyau_en_tete_de_titre_detecte(self):
        """Critere 3 : un mot de noyau en tete de titre est un infixe comme un
        autre -- `_KERNEL_INFIX_RE` exigeait un separateur AVANT le mot."""
        self.assertEqual(
            rn.target_violation("Tweety-05b-Lean-Argumentation-Lean.ipynb"),
            "mot de noyau en infixe du titre",
        )
        # Le nom d'avant #19150 produit exactement cette cible : le meme verdict
        # doit tomber sur le nom reellement present dans l'arbre au moment du
        # --propose.
        self.assertEqual(
            rn.canonical_target("Tweety-5b-Lean-Argumentation.ipynb", "lean"),
            "Tweety-05b-Lean-Argumentation-Lean.ipynb",
        )

    def test_3b_pas_de_faux_positif_sur_un_mot_qui_contient_le_noyau(self):
        """Le mot doit etre ENTIER : `Pythonic` et `Lean4` ne sont pas des mots
        de noyau, et un titre qui commence par autre chose reste conforme."""
        for nom in ("GameTheory-02-NormalForm-Python.ipynb",
                    "X-01-Pythonic-Intro-Python.ipynb",
                    "X-01-Lean4-Intro-Lean.ipynb",
                    "Tweety-02d-FOL-Lab-Lean-Python.ipynb"):
            with self.subTest(notebook=nom):
                self.assertIsNone(rn.target_violation(nom))

    def test_4_lean_python_sans_preuve_ne_devient_pas_python(self):
        """Le retrait en point fixe ne doit pas EFFACER une revendication Lean :
        un nom en `-Lean-Python` sous noyau python SANS preuve citee tombe en
        A TRANCHER, comme la queue `-Lean` (#17801 point 2) -- jamais un
        `-Python` silencieux."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-01-Swaps-Lean-Python.ipynb",
                      _nb([_md("swaps"), _code("print('aucun appel lake')")]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "serie")
            table = rn.propose("MyIA.AI.Notebooks/S", repo)
            self.assertIn("A TRANCHER", table)
            self.assertIn("sans preuve", table)
            self.assertNotIn("S-01-Swaps-Python.ipynb", table)

    def test_4b_la_preuve_citee_rend_le_suffixe_lean_python_stable(self):
        """Controle symetrique : AVEC la preuve, la cible garde `-Lean-Python`
        et n'est plus empilee -- c'est le cas des six Tweety."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, "MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean-Python.ipynb",
                      _nb([_md("lab"),
                           _code('run_wsl(f"cd {to_wsl(LAKE_DIR)} && '
                                 'lake build FormalLogic.FolBridge")')]))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "serie")
            table = rn.propose("MyIA.AI.Notebooks/S", repo)
            self.assertIn("`MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean-Python.ipynb` | "
                          "`MyIA.AI.Notebooks/S/S-01-FOL-Lab-Lean-Python.ipynb`", table)
            self.assertIn("CONFORME", table)


def _translation_row(**over: str) -> dict[str, str]:
    """Ligne coherente d'un CSV de synchro (schema T1) : ``hash_<lang>`` et
    ``src_hash`` valent ``cell_hash`` des textes poses, sauf ecrasement nomme
    (``hash_en=""`` fabrique une cellule de hash vide, etat pre-T3)."""
    row: dict[str, str] = {c: "" for c in t1.COLUMNS}
    row.update(notebook=OLD, cell_id="c1", cell_type="markdown", src_lang="fr",
               text_fr="Voir S-01-Alpha.ipynb pour la suite.",
               text_en="See S-01-Alpha.ipynb for the rest.")
    row.update(over)
    for lang in ("fr", "en"):
        row[f"hash_{lang}"] = t2.cell_hash(row[f"text_{lang}"])
    row["src_hash"] = row["hash_fr"]
    for name in ("hash_fr", "hash_en", "src_hash"):
        if name in over:
            row[name] = over[name]
    return row


def _translation_csv(rows: list[dict[str, str]]) -> str:
    """Serialise comme T1 : colonnes du schema, QUOTE_MINIMAL, LF, sans BOM."""
    buf = io.StringIO(newline="")
    writer = csv.DictWriter(buf, fieldnames=t1.COLUMNS, lineterminator="\n")
    writer.writeheader()
    for row in rows:
        writer.writerow(row)
    return buf.getvalue()


def _read_csv(path: Path) -> list[dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


class TestTranslationCsvHashRefresh(unittest.TestCase):
    """#16231 : le renommage reecrit un nom de carnet dans ``text_<lang>`` d'un
    CSV de traduction sans rafraichir ``hash_<lang>`` ; la ligne devient
    incoherente pour ``check_translation_sync`` (PIVOT_HASH_MISMATCH, puis
    SRC_DRIFT -- mesure reelle : 45 anomalies nouvelles sur ``audio.csv`` pour
    30 carnets renommes).

    Le defaut est FABRIQUE ici comme controle positif : la meme substitution
    SANS rafraichissement doit lever les verdicts T2, la reecriture de l'organe
    ne doit en lever aucun. Sont epingles en plus les trois limites du geste :
    un chemin reecrit dans ``notebook`` ne touche a aucun hash, une ligne non
    reecrite reste identique octet par octet, et rien d'autre que les colonnes
    de hash invalidees ne bouge."""

    CSV = "translations/genai/s.csv"

    def test_rewritten_texts_get_their_hashes_recomputed(self):
        """``text_fr`` et ``text_en`` reecrits -> ``hash_fr``, ``src_hash`` et
        ``hash_en`` valent le hash du NOUVEAU texte ; aucune autre colonne ne
        bouge ; en-tete, ordre des colonnes, LF et absence de BOM conserves."""
        rows = [_translation_row()]
        with tempfile.TemporaryDirectory() as td:
            p = _write(Path(td), self.CSV, _translation_csv(rows))

            self.assertGreaterEqual(rn.rewrite_file(p, _forms()), 1)

            out = p.read_bytes().decode("utf-8")
            got = _read_csv(p)[0]
            self.assertEqual(got["notebook"], NEW)
            self.assertIn("S-01-Alpha-Python.ipynb", got["text_fr"])
            self.assertIn("S-01-Alpha-Python.ipynb", got["text_en"])
            self.assertNotIn("S-01-Alpha.ipynb", got["text_fr"] + got["text_en"])
            self.assertEqual(got["hash_fr"], t2.cell_hash(got["text_fr"]))
            self.assertEqual(got["src_hash"], got["hash_fr"])
            self.assertEqual(got["hash_en"], t2.cell_hash(got["text_en"]))
            self.assertNotEqual(got["hash_fr"], rows[0]["hash_fr"])
            # Seules les colonnes invalidees par la reecriture ont bouge.
            self.assertEqual({c for c in got if got[c] != rows[0][c]},
                             {"notebook", "text_fr", "text_en",
                              "hash_fr", "hash_en", "src_hash"})
            self.assertTrue(out.startswith(",".join(t1.COLUMNS) + "\n"))
            self.assertNotIn("\r", out)
            self.assertFalse(out.startswith("\ufeff"))

    def test_notebook_path_only_change_leaves_every_hash_alone(self):
        """Chemin seul dans ``notebook`` : le fichier est exactement la
        substitution de sous-chaine, toutes les colonnes de hash incluses."""
        rows = [_translation_row(text_fr="Un texte qui ne cite pas le nom.",
                                 text_en="A text that does not cite it.")]
        with tempfile.TemporaryDirectory() as td:
            raw = _translation_csv(rows)
            p = _write(Path(td), self.CSV, raw)
            self.assertGreaterEqual(rn.rewrite_file(p, _forms()), 1)
            self.assertEqual(p.read_bytes().decode("utf-8"), raw.replace(OLD, NEW))
            got = _read_csv(p)[0]
            for name in t1.COLUMNS:
                if name.startswith(("hash_", "src_hash")):
                    self.assertEqual(got[name], rows[0][name], name)

    def test_untouched_line_is_byte_identical_beside_a_rewritten_one(self):
        """Une ligne qui ne cite pas le nom reste identique octet par octet
        dans un fichier ou une autre ligne est reecrite ; un fichier sans
        occurrence n'est pas ecrit."""
        other = _translation_row(cell_id="c2",
                                 notebook="MyIA.AI.Notebooks/S/S-02-Beta.ipynb",
                                 text_fr="Un texte qui ne cite pas le nom.",
                                 text_en="A text that does not cite it.")
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            raw = _translation_csv([_translation_row(), other])
            self.assertEqual(len(raw.split("\n")), 4)      # en-tete, 2 lignes, fin
            p = _write(repo, self.CSV, raw)
            self.assertGreaterEqual(rn.rewrite_file(p, _forms()), 1)
            out = p.read_bytes().decode("utf-8")
            self.assertEqual(out.split("\n")[2], raw.split("\n")[2])
            self.assertEqual(_read_csv(p)[1], other)

            lone = _write(repo, "translations/genai/other.csv",
                          _translation_csv([other]))
            body = lone.read_bytes()
            self.assertEqual(rn.rewrite_file(lone, _forms()), 0)
            self.assertEqual(lone.read_bytes(), body)

    def test_csv_outside_the_translation_schema_keeps_plain_text_behaviour(self):
        """Seul un CSV signe par l'en-tete du schema T1 est traite ; tout autre
        ``.csv`` reste une reecriture au texte brut, comme avant #16231."""
        raw = "nom,note\nS-01-Alpha.ipynb,voir S-01-Alpha.ipynb\n"
        with tempfile.TemporaryDirectory() as td:
            p = _write(Path(td), "translations/genai/notes.csv", raw)
            self.assertGreaterEqual(rn.rewrite_file(p, _forms()), 1)
            self.assertEqual(p.read_bytes().decode("utf-8"),
                             raw.replace("S-01-Alpha.ipynb", "S-01-Alpha-Python.ipynb"))
        self.assertEqual(rn._refresh_translation_hashes(raw, "x"), ("x", 0))

    def test_cell_hash_is_the_translation_pipeline_own_function(self):
        """L'organe n'implante pas sa propre fonction de hash : il appelle celle
        de T2. Les trois modules du pipeline doivent rester d'accord entre eux
        et avec l'organe -- une divergence ici est le defaut #16231 a rebours."""
        organ_hash = rn._translation_hash_module().cell_hash
        for text in ("a  b \n c\n",
                     "Unicode : ete, é, 中文, "
                     "العربية.\n\n",
                     "  espace en tete", "fin  \n\n\n", "x\ny", ""):
            with self.subTest(text=text):
                self.assertEqual(organ_hash(text), t2.cell_hash(text))
                self.assertEqual(t1.cell_hash(text), t2.cell_hash(text))
                self.assertEqual(t3.cell_hash(text), t2.cell_hash(text))

    def test_csv_scanner_agrees_with_the_csv_module(self):
        """Le scanner de bornes decoupe exactement comme ``csv.reader`` (seul
        decoupage qui vaut pour T1-T3) ; ce qu'il ne peut pas lire exactement
        est refuse (ValueError), jamais devine."""
        for text in ("a,b\n1,2\n", "a,b\n1,2", 'a,b\n"x,\ny""z",2\n',
                     'a,b\n"",\n', "a,b\n\n1,2\n"):
            with self.subTest(text=text):
                values, spans = rn._csv_records(text)
                self.assertEqual(values, list(csv.reader(io.StringIO(text, newline=""))))
                self.assertEqual([len(s) for s in spans], [len(v) for v in values])
        for text in ('a,b\n"x,y\n', "a,b\r\n1,2\r\n"):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    rn._csv_records(text)

    def test_multiline_field_with_comma_and_doubled_quote_is_refreshed_in_place(self):
        """Un champ multi-lignes (virgule, guillemet double) est UN enregistrement
        pour ``csv`` : son hash est recalcule sur la valeur relue et le champ
        garde exactement ses guillemets d'origine."""
        text = ('Intro, avec virgule,\npuis un "guillemet" sur S-01-Alpha.ipynb\n'
                "et une ligne vide.\n\nFin.")
        with tempfile.TemporaryDirectory() as td:
            raw = _translation_csv([_translation_row(text_fr=text)])
            self.assertEqual(raw.count("\n"), 6)     # en-tete + 4 fins internes + fin
            p = _write(Path(td), self.CSV, raw)
            self.assertGreaterEqual(rn.rewrite_file(p, _forms()), 1)
            out = p.read_bytes().decode("utf-8")
            got = _read_csv(p)[0]
            self.assertEqual(got["text_fr"],
                             text.replace("S-01-Alpha.ipynb", "S-01-Alpha-Python.ipynb"))
            self.assertEqual(got["hash_fr"], t2.cell_hash(got["text_fr"]))
            self.assertEqual(got["src_hash"], got["hash_fr"])
            self.assertIn('"Intro, avec virgule,\npuis un ""guillemet"" sur '
                          "S-01-Alpha-Python.ipynb", out)

    def test_empty_hash_cells_stay_empty(self):
        """On ne fabrique pas de trace : une cellule de hash vide le reste."""
        rows = [_translation_row(hash_en="", src_hash="")]
        with tempfile.TemporaryDirectory() as td:
            p = _write(Path(td), self.CSV, _translation_csv(rows))
            rn.rewrite_file(p, _forms())
            got = _read_csv(p)[0]
            self.assertEqual(got["hash_en"], "")
            self.assertEqual(got["src_hash"], "")
            self.assertEqual(got["hash_fr"], t2.cell_hash(got["text_fr"]))

    def test_trace_src_hash_lang_advances_only_with_a_coherent_rewritten_pair(self):
        """``src_hash_<lang>`` date la traduction du pivot dont elle est issue
        (#20836). Il suit le nouveau pivot si le pivot ET ``text_<lang>`` ont
        ete reecrits et que la trace etait coherente ; sinon il ne bouge pas :
        une trace deja perimee n'est pas blanchie, et une traduction dont le
        texte n'a pas change reste datee de l'avant-renommage (T2 la signale
        STALE_TRAD, comme apres un ``--update`` de T1)."""
        old_src = _translation_row()["src_hash"]
        rows = [
            _translation_row(cell_id="coherente", src_hash_en=old_src),
            _translation_row(cell_id="perimee", src_hash_en="0" * 16),
            _translation_row(cell_id="cible-fixe",
                             text_en="A text that does not cite it.",
                             src_hash_en=old_src),
        ]
        with tempfile.TemporaryDirectory() as td:
            p = _write(Path(td), self.CSV, _translation_csv(rows))
            rn.rewrite_file(p, _forms())
            got = _read_csv(p)
            self.assertNotEqual(got[0]["src_hash"], old_src)
            self.assertEqual(got[0]["src_hash_en"], got[0]["src_hash"])
            self.assertEqual(got[1]["src_hash_en"], "0" * 16)
            self.assertEqual(got[2]["src_hash_en"], old_src)
            self.assertEqual(got[2]["hash_en"], rows[2]["hash_en"])

    def test_structure_change_refuses_and_writes_nothing(self):
        """Un nom neuf portant une virgule, insere dans un champ sans
        guillemets, ajouterait un champ : refus (SystemExit), fichier intact."""
        with tempfile.TemporaryDirectory() as td:
            p = _write(Path(td), self.CSV, _translation_csv([_translation_row()]))
            before = p.read_bytes()
            forms = [rn.ref_forms(OLD, "MyIA.AI.Notebooks/S/S-01-Alpha,Python.ipynb")]
            with self.assertRaises(SystemExit):
                rn.rewrite_file(p, forms)
            self.assertEqual(p.read_bytes(), before)

    def test_sync_organ_reports_nothing_after_the_rename(self):
        """Oracle de bout en bout : la ligne renomme par l'organe ne leve plus
        aucun verdict de ``check_translation_sync``, alors que la meme
        substitution sans rafraichissement en leve (defaut fabrique)."""
        pre = "Voir S-01-Alpha.ipynb pour la suite."
        post = "Voir S-01-Alpha-Python.ipynb pour la suite."
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            for rel, text in ((OLD, pre), (NEW, post)):
                cell = _md(text)
                cell["id"] = "c1"
                _write_nb(repo, rel, _nb([cell]))
            row = _translation_row(text_fr=pre, text_en="", hash_en="")
            p = _write(repo, self.CSV, _translation_csv([row]))
            self.assertEqual(t2.check_csv(p, repo), [])

            p.write_text(p.read_text(encoding="utf-8").replace(
                "S-01-Alpha.ipynb", "S-01-Alpha-Python.ipynb"),
                encoding="utf-8", newline="")
            verdicts = sorted({a["verdict"] for a in t2.check_csv(p, repo)})
            self.assertEqual(verdicts, ["PIVOT_HASH_MISMATCH", "SRC_DRIFT"])

            _write(repo, self.CSV, _translation_csv([row]))
            self.assertGreaterEqual(rn.rewrite_file(p, _forms()), 1)
            self.assertEqual(t2.check_csv(p, repo), [])

    def test_mapping_apply_refreshes_hashes_in_commit_2_and_dry_run_writes_nothing(self):
        """Mode ``--mapping`` : le dry-run n'ecrit rien ; ``--apply`` livre le
        CSV avec ses hashs rafraichis dans le commit 2 (referents)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            p = _write(repo, self.CSV, _translation_csv([_translation_row()]))
            raw = p.read_bytes()
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "csv de traduction")
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n", encoding="utf-8")

            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch.object(rn, "run_organs", return_value=0):
                    self.assertEqual(
                        rn.main(["--mapping", str(tsv), "--lane", "test-lane"]), 0)
                    self.assertEqual(p.read_bytes(), raw)
                    self.assertEqual(
                        rn.main(["--mapping", str(tsv), "--apply",
                                 "--lane", "test-lane"]), 0)
            finally:
                os.chdir(cwd)

            got = _read_csv(p)[0]
            self.assertEqual(got["notebook"], NEW)
            self.assertEqual(got["hash_fr"], t2.cell_hash(got["text_fr"]))
            self.assertEqual(got["src_hash"], got["hash_fr"])
            self.assertEqual(got["hash_en"], t2.cell_hash(got["text_en"]))
            c2 = _git(repo, "diff", "--name-status", "HEAD~1", "HEAD")
            self.assertIn(f"M\t{self.CSV}", c2)

    def test_rebase_helper_apply_refreshes_hashes(self):
        """Second appelant (``--rebase-helper``) : un CSV de traduction ajoute
        par une branche qui cite un ancien nom du registre repart coherent."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _write(repo, rn.LEDGER_RELPATH,
                   "ancien\tnouveau\tdate\tlane\n"
                   f"{OLD}\t{NEW}\t2026-11-24\ttest\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "registre")
            p = _write(repo, self.CSV, _translation_csv([_translation_row()]))
            raw = p.read_bytes()
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "branche : csv qui cite l'ancien nom")
            _git(repo, "update-ref", "refs/remotes/origin/main", base)

            cwd = os.getcwd()
            os.chdir(repo)
            try:
                self.assertEqual(rn.main(["--rebase-helper"]), 0)
                self.assertEqual(p.read_bytes(), raw)
                self.assertEqual(rn.main(["--rebase-helper", "--apply"]), 0)
            finally:
                os.chdir(cwd)

            got = _read_csv(p)[0]
            self.assertEqual(got["notebook"], NEW)
            self.assertEqual(got["hash_fr"], t2.cell_hash(got["text_fr"]))
            self.assertEqual(got["src_hash"], got["hash_fr"])
            self.assertEqual(got["hash_en"], t2.cell_hash(got["text_en"]))


class TestFormeAccretion(unittest.TestCase):
    """#28827 : la forme d'ACCRETION `Prefix-NN-NN-Titre` (deux niveaux
    numeriques) etait INVISIBLE a l'organe.

    `STEM_RE` (un seul niveau) capturait `Audio-02-1-Chatterbox-TTS` comme
    `prefix=Audio, num=02` : l'ordinal REEL (1) passait dans le titre, n'etait
    jamais paddable, et le verdict restait CONFORME. Le grain exigeait alors
    un renommage a la main -- interdit par sa propre contrainte.

    La regle de padding est **consciente de la serie** : le renommage n'a de
    sens que si la serie franchit 9 DANS LE MEME DOSSIER (sinon l'ordre
    lexicographique reste correct et le renommage serait du churn)."""

    AUDIO = "MyIA.AI.Notebooks/GenAI/Audio"

    def test_forme_simple_inchangee_sans_pad_ordinal(self):
        """Le comportement par defaut est STRICTEMENT conserve : sans
        `pad_ordinal`, la forme d'accretion rend exactement la cible
        d'aujourd'hui (le dossier garde son zero-pad, l'ordinal traverse)."""
        self.assertEqual(
            rn.canonical_target("Audio-02-1-Chatterbox-TTS-Python.ipynb", "python"),
            "Audio-02-1-Chatterbox-TTS-Python.ipynb")
        self.assertEqual(
            rn.canonical_target("Audio-02-12-SVS-Singing-Voice-RVC-Python.ipynb",
                                "python"),
            "Audio-02-12-SVS-Singing-Voice-RVC-Python.ipynb")

    def test_pad_ordinal_padd_le_second_niveau(self):
        self.assertEqual(
            rn.canonical_target("Audio-02-1-Chatterbox-TTS-Python.ipynb",
                                "python", pad_ordinal=True),
            "Audio-02-01-Chatterbox-TTS-Python.ipynb")
        # Le numero de DOSSIER garde son propre zero-pad.
        self.assertEqual(
            rn.canonical_target("Audio-4-3-Lecture-Analytique-Python.ipynb",
                                "python", pad_ordinal=True),
            "Audio-04-03-Lecture-Analytique-Python.ipynb")

    def test_idempotence_du_padding(self):
        """Une cible paddée reste stable : la re-canonisation ne la change
        plus (l'organe ne peut pas proposer un aller-retour)."""
        une_fois = rn.canonical_target("Audio-02-1-Chatterbox-TTS-Python.ipynb",
                                       "python", pad_ordinal=True)
        self.assertEqual(
            rn.canonical_target(une_fois, "python", pad_ordinal=True), une_fois)
        self.assertEqual(rn.canonical_target(une_fois, "python"), une_fois)

    def test_la_forme_simple_n_est_pas_touchee(self):
        """La forme `PREFIX-NUM-Titre` est DEJA paddée par l'organe (zfill sur
        le numero de serie) : `pad_ordinal` ne doit rien y changer."""
        self.assertEqual(
            rn.canonical_target("CSP-01-Intro-Python.ipynb", "python",
                                pad_ordinal=True),
            "CSP-01-Intro-Python.ipynb")

    def _serie(self, repo: Path, noms: list[str]) -> None:
        for n in noms:
            _write_nb(repo, f"{self.AUDIO}/02-Advanced/{n}",
                      _nb([_md("x")]))

    def test_propose_padd_quand_la_serie_franchit_neuf(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._serie(repo, ["Audio-02-1-Chatterbox-TTS-Python.ipynb",
                               "Audio-02-12-SVS-Singing-Voice-RVC-Python.ipynb"])
            table = rn.propose(self.AUDIO, repo)
            self.assertIn("Audio-02-01-Chatterbox-TTS-Python.ipynb", table)
            self.assertIn("RENOMMAGE", table)
            self.assertIn("padding d'ordinal", table)

    def test_propose_ne_padd_pas_quand_la_serie_reste_sous_dix(self):
        """Sous 10, l'ordre lexicographique est deja correct : renommer serait
        du churn. La regle est donc consciente de la serie, pas du carnet."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._serie(repo, ["Audio-02-1-Chatterbox-TTS-Python.ipynb",
                               "Audio-02-9-AceStep-Music-Generation-Python.ipynb"])
            table = rn.propose(self.AUDIO, repo)
            self.assertNotIn("Audio-02-01-Chatterbox-TTS-Python.ipynb", table)
            self.assertNotIn("RENOMMAGE", table)
            self.assertIn("CONFORME", table)

    def test_la_regle_est_ignoree_hors_forme_d_accretion(self):
        """Un carnet de forme simple dont la serie franchit 9 n'est PAS
        propose au padding : son numero de serie est deja paddé."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _write_nb(repo, "MyIA.AI.Notebooks/CSP/CSP-1-Intro-Python.ipynb",
                      _nb([_md("x")]))
            _write_nb(repo, "MyIA.AI.Notebooks/CSP/CSP-12-Suffixes-Python.ipynb",
                      _nb([_md("x")]))
            table = rn.propose("MyIA.AI.Notebooks/CSP", repo)
            self.assertNotIn("padding d'ordinal", table)

    def test_la_preuve_de_pilotage_lean_survit_au_padding(self):
        """La colonne de preuve porte le TEMOIN du pilotage Lean : le padding
        s'y AJOUTE, il ne la remplace pas (sinon la table perd la preuve qui
        autorise le suffixe `-Lean-Python`)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _write_nb(repo, f"{self.AUDIO}/02-Advanced/Audio-02-1-Foo-Lean.ipynb",
                      _nb([_md("x"),
                           _code('run_wsl(f"cd {to_wsl(LAKE_DIR)} && '
                                 'lake build FormalLogic.FolBridge")')]))
            _write_nb(repo,
                      f"{self.AUDIO}/02-Advanced/Audio-02-12-Bar-Python.ipynb",
                      _nb([_md("x")]))
            table = rn.propose(self.AUDIO, repo)
            self.assertIn("Audio-02-01-Foo-Lean-Python.ipynb", table)
            self.assertIn("lake build", table)
            self.assertIn("padding d'ordinal", table)


class TestIndexedStemShortForms(unittest.TestCase):
    """#27170 : un stem INDEXE EN TETE (`2.3b-Naive-Bayes-Generatif`) est hors
    `STEM_RE` -- l'outil ne reecrivait que sa forme complete. Mesure du 09/12
    sur `02-ML-Cours` (53 carnets) : 440 liens de navigation voisins restaient
    pendants (`](2.3b-Naive-Bayes-Generatif.ipynb)`). Les formes courtes y
    sont admises ssi le basename ancien est UNIQUE dans l'arbre, mesure AVANT
    le git mv ; l'unicite seule n'ouvre rien (defaut 1 de #28490, garde ferme).
    """

    OLD_I = "MyIA.AI.Notebooks/S/02-Cours/2.3b-Naive-Bayes-Generatif.ipynb"
    NEW_I = "MyIA.AI.Notebooks/S/02-Cours/2-03b-Naive-Bayes-Generatif.ipynb"

    def _repo(self, repo: Path, files: list) -> None:
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        for rel, body in files:
            if isinstance(body, dict):
                _write_nb(repo, rel, body)
            else:
                _write(repo, rel, body)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "base")

    def _forms(self) -> list[rn.RefForms]:
        return [rn.ref_forms(self.OLD_I, self.NEW_I)]

    def test_neighbor_links_rewritten_when_indexed_stem_is_unique(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            neighbor = "MyIA.AI.Notebooks/S/02-Cours/2.3c-Regression.ipynb"
            self._repo(repo, [
                (self.OLD_I, _nb([_md("Base.")])),
                (neighbor, _nb([
                    _md("**Navigation** : [<< precedent](2.3b-Naive-Bayes-Generatif.ipynb)"
                        " | [Version C#](2.3b-Naive-Bayes-Generatif-CSharp.ipynb)"),
                    _md("Le carnet 2.3b-Naive-Bayes-Generatif introduit la generation."),
                ])),
            ])
            forms = self._forms()
            plan = rn.scan_referents(forms, repo)

            self.assertIn(neighbor, plan.rewrites)
            self.assertEqual(plan.mixed_refused, [])
            rn.rewrite_file(repo / neighbor, forms)
            after = (repo / neighbor).read_text(encoding="utf-8")
            self.assertIn("](2-03b-Naive-Bayes-Generatif.ipynb)", after)
            self.assertIn("2-03b-Naive-Bayes-Generatif introduit", after)
            # Le jumeau C# n'est pas dans la table : sa mention survit entiere.
            self.assertIn("2.3b-Naive-Bayes-Generatif-CSharp.ipynb", after)

    def test_indexed_stem_shared_by_two_files_keeps_full_path_only(self):
        """Deux carnets de series differentes portent le meme basename : le nom
        nu est AMBIGUE -- seule la forme complete se reecrit."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            other = "MyIA.AI.Notebooks/S/Autre/2.3b-Naive-Bayes-Generatif.ipynb"
            carrier = "MyIA.AI.Notebooks/S/notes.md"
            self._repo(repo, [
                (self.OLD_I, _nb([_md("Base.")])),
                (other, _nb([_md("Homonyme.")])),
                (carrier, "nu : (2.3b-Naive-Bayes-Generatif.ipynb)\n"
                          f"complet : {self.OLD_I}\n"),
            ])
            forms = self._forms()
            plan = rn.scan_referents(forms, repo)

            self.assertIn(carrier, plan.rewrites)
            rn.rewrite_file(repo / carrier, forms)
            after = (repo / carrier).read_text(encoding="utf-8")
            self.assertIn("nu : (2.3b-Naive-Bayes-Generatif.ipynb)", after)
            self.assertIn(f"complet : {self.NEW_I}", after)

    def test_unique_generic_name_still_gets_full_path_only(self):
        """Defaut 1 de #28490 : un basename generique UNIQUE
        (`Introduction.ipynb`) ne gagne pas les formes courtes pour autant."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            old = "MyIA.AI.Notebooks/S/Introduction.ipynb"
            new = "MyIA.AI.Notebooks/S/S-00-Introduction.ipynb"
            carrier = "MyIA.AI.Notebooks/S/notes.md"
            self._repo(repo, [
                (old, _nb([_md("Base.")])),
                (carrier, f"nu : [intro](Introduction.ipynb)\ncomplet : {old}\n"),
            ])
            forms = [rn.ref_forms(old, new)]
            self.assertIn(carrier, rn.scan_referents(forms, repo).rewrites)
            rn.rewrite_file(repo / carrier, forms)
            after = (repo / carrier).read_text(encoding="utf-8")
            self.assertIn("nu : [intro](Introduction.ipynb)", after)
            self.assertIn(f"complet : {new}", after)

    def test_forms_built_outside_a_scan_stay_fail_closed(self):
        """Sans passe de scan, `unique_name` est inconnu (FAUX) : un stem
        indexe ne produit que le motif du chemin complet."""
        olds = [old for _, _, old, _ in rn.build_patterns(self._forms())]
        self.assertEqual(olds, [self.OLD_I])

    def test_code_cell_reference_is_never_rewritten(self):
        """I2 : une reference en cellule de code est LISTEE, jamais reecrite --
        l'ouverture des formes courtes ne desserre pas l'invariant."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            neighbor = "MyIA.AI.Notebooks/S/02-Cours/2.3c-Regression.ipynb"
            self._repo(repo, [
                (self.OLD_I, _nb([_md("Base.")])),
                (neighbor, _nb([
                    _md("[precedent](2.3b-Naive-Bayes-Generatif.ipynb)"),
                    _code('nb = nbformat.read("2.3b-Naive-Bayes-Generatif.ipynb",'
                          ' as_version=4)\n'),
                ])),
            ])
            plan = rn.scan_referents(self._forms(), repo)

            self.assertIn(neighbor, plan.mixed_refused)
            self.assertNotIn(neighbor, plan.rewrites)
            self.assertEqual([c[0] for c in plan.code_cells], [neighbor])

    def test_rebase_helper_sees_bare_old_name_after_the_move(self):
        """Apres le git mv l'ancien nom a disparu de l'arbre : l'unicite se
        mesure alors sur le nom NOUVEAU. Une ligne AJOUTEE par une branche qui
        cite l'ancien nom nu est vue, puis reecrite."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, self.NEW_I, _nb([_md("Base.")]))
            _write(repo, rn.LEDGER_RELPATH,
                   "ancien\tnouveau\tdate\tlane\n"
                   f"{self.OLD_I}\t{self.NEW_I}\t2026-12-09\ttest\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "apres le renommage")
            base = _git(repo, "rev-parse", "HEAD").strip()
            p = _write(repo, "docs/notes.md",
                       f"a voir : {self.OLD_I.rsplit('/', 1)[-1]}\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "branche : ligne ajoutee, ancien nom nu")
            _git(repo, "update-ref", "refs/remotes/origin/main", base)

            with mock.patch("sys.stdout", new_callable=io.StringIO) as out:
                self.assertEqual(rn.rebase_helper(apply=False, repo=repo), 0)
            self.assertIn("docs/notes.md", out.getvalue())

            with mock.patch("sys.stdout", new_callable=io.StringIO):
                self.assertEqual(rn.rebase_helper(apply=True, repo=repo), 0)
            self.assertIn(f"a voir : {self.NEW_I.rsplit('/', 1)[-1]}",
                          p.read_text(encoding="utf-8"))


class TestDependencyManifestHorsRenommage(unittest.TestCase):
    """#34971 : le manifeste de dependances et ses projections sont un fichier
    GENERE a partir de l'arbre entier, et appartiennent a leur regeneration
    planifiee (`.github/workflows/catalog-cron.yml`), comme
    `COURSE_CATALOG.generated*` appartient au catalogue. Une PR de renommage les
    prend dans la version de `main` : l'organe ne les reecrit pas, et sa sortie
    le dit en une ligne."""

    #: Liste litterale, independante de la constante de l'organe : le test doit
    #: echouer sur le code d'avant (ou l'organe reecrivait bien ces quatre
    #: fichiers), pas seulement sur l'absence de la constante.
    FICHIERS = (
        "docs/curriculum/manifeste-dependances.json",
        "docs/curriculum/manifeste-dependances.md",
        "docker-configurations/notebook-runner/requirements-learning.txt",
        "docker-configurations/notebook-runner/requirements-learning.lock.txt",
    )

    def _quatre_generes(self, repo: Path) -> None:
        _write(repo, "docs/curriculum/manifeste-dependances.json",
               json.dumps({"needs": {"gpu_notebooks": [OLD]}}) + "\n")
        _write(repo, "docs/curriculum/manifeste-dependances.md",
               f"| carnet |\n| {OLD} |\n")
        _write(repo, "docker-configurations/notebook-runner/requirements-learning.txt",
               f"# emis depuis {OLD}\n")
        _write(repo, "docker-configurations/notebook-runner/requirements-learning.lock.txt",
               f"# {OLD} sha256 : 0\n")

    def test_les_quatre_fichiers_generes_sont_laisses_de_cote(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            self._quatre_generes(repo)
            _write(repo, "MyIA.AI.Notebooks/S/README.md", f"Voir [{OLD}]({OLD}).\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "generes")

            plan = rn.scan_referents(_forms(), repo)
            self.assertIn("MyIA.AI.Notebooks/S/README.md", plan.rewrites)
            for rel in self.FICHIERS:
                self.assertNotIn(rel, plan.rewrites)

    def test_renommage_applique_laisse_les_quatre_fichiers_octet_pour_octet(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            self._quatre_generes(repo)
            _write(repo, "MyIA.AI.Notebooks/S/README.md", f"Voir [{OLD}]({OLD}).\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "generes")
            avant = {rel: (repo / rel).read_bytes() for rel in self.FICHIERS}
            tsv = Path(str(repo) + ".table.tsv")
            tsv.write_text(f"{OLD}\t{NEW}\n", encoding="utf-8")

            cwd = os.getcwd()
            os.chdir(repo)
            try:
                with mock.patch.object(rn, "run_organs", return_value=0):
                    rc = rn.main(["--mapping", str(tsv), "--apply",
                                  "--lane", "essai-34971"])
            finally:
                os.chdir(cwd)
            self.assertEqual(rc, 0)
            for rel in self.FICHIERS:
                self.assertEqual((repo / rel).read_bytes(), avant[rel], rel)
            c2 = _git(repo, "diff", "--name-status", "HEAD~1", "HEAD")
            self.assertIn("M\tMyIA.AI.Notebooks/S/README.md", c2)
            for rel in self.FICHIERS:
                self.assertNotIn(rel, c2)

    def test_la_sortie_dit_en_une_ligne_que_les_generes_sont_hors_renommage(self):
        with mock.patch("sys.stdout", new_callable=io.StringIO) as out:
            rn.report(rn.Plan(), [])
        lignes = [l for l in out.getvalue().splitlines() if "hors renommage" in l]
        self.assertEqual(len(lignes), 1)
        for rel in self.FICHIERS:
            self.assertIn(rel, lignes[0])

    def test_rebase_helper_ne_reecrit_pas_le_manifeste(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            _write_nb(repo, NEW, _nb([_md("Base.")]))
            _write(repo, rn.LEDGER_RELPATH,
                   "ancien\tnouveau\tdate\tlane\n"
                   f"{OLD}\t{NEW}\t2026-12-30\ttest\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "apres le renommage")
            base = _git(repo, "rev-parse", "HEAD").strip()
            _write(repo, "docs/curriculum/manifeste-dependances.json",
                   json.dumps({"needs": {"gpu_notebooks": [OLD]}}) + "\n")
            _write(repo, "docs/notes.md", f"a voir : {OLD}\n")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "branche : manifeste regenere et ligne ajoutee")
            _git(repo, "update-ref", "refs/remotes/origin/main", base)
            manifeste = (repo / "docs/curriculum/manifeste-dependances.json").read_bytes()

            with mock.patch("sys.stdout", new_callable=io.StringIO) as out:
                self.assertEqual(rn.rebase_helper(apply=True, repo=repo), 0)
            self.assertEqual(
                (repo / "docs/curriculum/manifeste-dependances.json").read_bytes(),
                manifeste)
            self.assertIn("docs/notes.md", out.getvalue())


if __name__ == "__main__":
    unittest.main()
