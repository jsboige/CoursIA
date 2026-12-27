#!/usr/bin/env python3
"""Tests du garde de collision d'index, angle mort des renames (#15489).

Le defaut corrige est un angle mort de la VUE `git diff` : un `git mv` vers un
index deja tenu sort en `R100` et `--diff-filter=A` l'ecarte. Le tester sur une
liste d'ajouts fabriquee ne prouverait rien -- la liste fabriquee n'a pas de
renames, c'est-a-dire pas de defaut. Les deux controles de l'acceptance sont donc
joues contre un **vrai depot git temporaire**, et le positif commence par
verifier que Git voit effectivement un rename : sans cette assertion, le test
passerait au vert meme sur un garde aveugle, et ne controlerait rien.

    positif : git mv <fichier> -> index deja pris  => le garde rougit
    negatif : git mv <fichier> -> index libre      => le garde reste vert
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

_SCRIPT = Path(__file__).resolve().parent.parent / "notebook_tools" / \
    "check_duplicate_notebook_index.py"


def _git(repo: Path, *args: str) -> str:
    r = subprocess.run(["git"] + list(args), cwd=str(repo), capture_output=True,
                       text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise AssertionError("git %s -> %s" % (" ".join(args), r.stderr.strip()[:200]))
    return r.stdout


def _write(repo: Path, rel: str, body: str = "{}\n") -> None:
    p = repo / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body, encoding="utf-8")


def _init_repo(repo: Path) -> str:
    """Depot initial avec deux notebooks d'index distincts. Rend le sha de base."""
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    _git(repo, "config", "diff.renames", "true")
    _write(repo, "a/03-DL/3.1-Retropropagation.ipynb")
    _write(repo, "a/03-DL/5.2-Annexe.ipynb", '{"cells": []}\n')
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "base")
    return _git(repo, "rev-parse", "HEAD").strip()


def _run_guard(repo: Path, base: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(_SCRIPT), "--base", base, "--head", "HEAD"],
        cwd=str(repo), capture_output=True, text=True, encoding="utf-8",
        errors="replace")


class TestSelfTest(unittest.TestCase):
    """Le jeu autonome de cas doit aussi tourner dans la suite CI."""

    def test_self_test_cases_are_wired_into_the_test_suite(self):
        result = subprocess.run(
            [sys.executable, str(_SCRIPT), "--self-test"],
            capture_output=True, text=True, encoding="utf-8", errors="replace")
        self.assertEqual(result.returncode, 0,
                         "l'autotest du garde doit rester vert\nstdout:\n%s\nstderr:\n%s"
                         % (result.stdout, result.stderr))
        self.assertIn("SUCCES : 67 cas, 0 echec(s)", result.stdout)


class TestRenameAwareness(unittest.TestCase):
    """Acceptance #15489 : un rename ne doit plus etre un trou dans le garde."""

    def test_positive_control_rename_onto_taken_index_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _git(repo, "mv", "a/03-DL/5.2-Annexe.ipynb",
                 "a/03-DL/3.1-Autre.ipynb")
            _git(repo, "commit", "-qm", "rename onto taken index")

            # Le controle n'a de valeur que si Git classe bien ce commit comme un
            # rename : c'est ce classement qui rendait le defaut invisible.
            status = _git(repo, "diff", "--name-status", base, "HEAD")
            self.assertIn("R", status,
                          "Git ne classe pas ce commit en rename : le controle "
                          "positif ne reproduit plus la condition du defaut.")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 1,
                             "un rename vers un index deja tenu doit rougir\n"
                             "stdout:\n%s\nstderr:\n%s" % (r.stdout, r.stderr))
            self.assertIn("3.1-Autre.ipynb", r.stdout)
            self.assertIn("COLLISION", r.stdout)

    def test_negative_control_rename_onto_free_index_stays_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _git(repo, "mv", "a/03-DL/5.2-Annexe.ipynb",
                 "a/03-DL/5.3-Annexe.ipynb")
            _git(repo, "commit", "-qm", "rename onto free index")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0,
                             "un rename vers un index libre doit rester vert\n"
                             "stdout:\n%s\nstderr:\n%s" % (r.stdout, r.stderr))
            self.assertIn("OK", r.stdout)

    def test_plain_addition_onto_taken_index_reddens(self):
        """Le chemin historique (ajout pur) ne doit pas regresser."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _write(repo, "a/03-DL/3.1-Retropropagation-From-Scratch.ipynb")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "addition onto taken index")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("COLLISION", r.stdout)

    def test_language_sibling_rename_stays_green(self):
        """Un rename vers le rendu de langue du meme item reste legitime."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _git(repo, "mv", "a/03-DL/5.2-Annexe.ipynb",
                 "a/03-DL/3.1-Retropropagation-Csharp.ipynb")
            _git(repo, "commit", "-qm", "rename to language sibling")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)


class TestAddedAgainstAdded(unittest.TestCase):
    """Acceptance #22059 : deux AJOUTS de la meme revision se comparent entre eux.

    Le defaut n'est pas une erreur de lecture mais une comparaison absente : chaque
    ajout etait confronte a la base, ou son index etait libre, et aucun ne voyait
    l'autre. Les deux carnets `04-17` de `GenAI/Audio/04-Applications` sont passes
    ainsi. Les fixtures portent un commit reel avec les DEUX ajouts, comme le test
    de rename : une liste fabriquee ne prouverait pas que `git diff` les rend dans
    la meme fenetre.
    """

    def test_positive_control_two_additions_same_slot_redden(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _write(repo, "a/03-DL/4.1-Alpha.ipynb")
            _write(repo, "a/03-DL/4.1-Beta.ipynb")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "two additions on the same slot")

            # Sans cette assertion, un garde qui n'aurait rien examine passerait le
            # test pour la mauvaise raison.
            status = _git(repo, "diff", "--name-status", "--no-renames",
                          "--diff-filter=A", base, "HEAD")
            self.assertEqual(len(status.strip().splitlines()), 2,
                             "la fenetre de diff ne porte pas les deux ajouts : "
                             "le controle positif ne reproduit plus la condition.")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 1,
                             "deux ajouts au meme index doivent rougir\n"
                             "stdout:\n%s\nstderr:\n%s" % (r.stdout, r.stderr))
            self.assertIn("COLLISION", r.stdout)
            self.assertIn("4.1-Alpha.ipynb", r.stdout)
            self.assertIn("4.1-Beta.ipynb", r.stdout)
            self.assertIn("MEME revision", r.stdout)

    def test_negative_control_two_additions_language_siblings_stay_green(self):
        """Deux rendus du meme item ajoutes ensemble restent legitimes."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _write(repo, "a/03-DL/4.1-Alpha.ipynb")
            _write(repo, "a/03-DL/4.1-Alpha_en.ipynb")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "two language renderings")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("OK", r.stdout)

    def test_negative_control_two_additions_different_directories_stay_green(self):
        """Le meme index dans deux series differentes n'est pas une collision."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            _write(repo, "a/03-DL/4.1-Alpha.ipynb")
            _write(repo, "b/03-DL/4.1-Beta.ipynb")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "same index, distinct series")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)


class TestPerimeterIsStated(unittest.TestCase):
    """Acceptance #16040 : la portee du LECTEUR est imprimee avant le verdict.

    Le defaut ferme n'est pas un faux vert mais un vert MAL LU : le garde ne
    compare que les noms dont l'index ouvre le nom, or la convention majoritaire
    du depot est `<Prefixe>-<num>`. Sans denombrement, « OK » se lisait « aucune
    collision dans cette serie » au lieu de « aucune collision dans mon
    perimetre ». Les deux tests ci-dessous portent sur le COMPTE (il doit tirer,
    pas etre decoratif) et sur sa PRESENCE quand il n'y a rien a verifier.
    """

    def test_perimeter_line_printed_even_with_no_addition(self):
        """Le cas ou l'on croit n'avoir rien a verifier est celui ou la portee
        manque le plus : la ligne sort malgre `added == 0`."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("aucun notebook ajoute", r.stdout)
            self.assertIn("PERIMETRE du lecteur d'index", r.stdout)
            # Les deux notebooks de la fixture portent un index ouvrant : le
            # compte doit etre MESURE sur la base, pas ecrit en dur.
            self.assertIn("2/2 notebooks lisibles", r.stdout)
            self.assertIn("0 a prefixe de serie", r.stdout)

    def test_perimeter_counts_the_majority_convention_in_scope(self):
        """La convention majoritaire (`<Prefixe>-<num>`) est lue depuis #33789 :
        elle compte DANS la portee, et le nom sans index reste dehors. Avant, ce
        test epinglait l'angle mort (`0/3 notebooks lisibles`)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _git(repo, "init", "-q")
            _git(repo, "config", "user.email", "test@example.invalid")
            _git(repo, "config", "user.name", "test")
            _write(repo, "g/GameTheory-04c-NashExistence.ipynb")
            _write(repo, "g/GameTheory-04d-Pareto.ipynb")
            _write(repo, "g/README-notes.ipynb")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "base")
            base = _git(repo, "rev-parse", "HEAD").strip()

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("2/3 notebooks lisibles", r.stdout)
            self.assertIn("dont 0 a index nu et 2 a prefixe de serie", r.stdout)
            self.assertIn("1 sans index sont HORS de portee", r.stdout)

            # Un ajout reel a index LIBRE : la comparaison a effectivement lieu
            # et ne trouve rien -- c'est le seul vert qui pouvait se mal lire
            # comme « aucune collision dans cette serie ». Il doit porter sa
            # borne, la ou le vert « rien a verifier » (added == 0) n'a pas
            # besoin de la porter puisqu'il ne dit deja rien d'autre.
            _write(repo, "g/GameTheory-05a-Nouveau.ipynb")
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "addition onto free index")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("aucun index de serie en conflit", r.stdout)
            self.assertIn("DANS LE PERIMETRE", r.stdout)


class TestSeriesPrefixReader(unittest.TestCase):
    """Acceptance #33789 point 2 : la forme `<Prefixe>-<num>` est jugee.

    Les fixtures sont des commits reels, comme pour les renames : c'est la sortie
    du garde appele en sous-processus qui est lue, pas une fonction interne. Le
    slot `Serie-03` de la base porte DEUX carnets distincts -- la dette
    preexistante mesuree sur `main` (`Tweety-03` en porte cinq) -- pour que les
    controles negatifs passent par le cas qui aurait rougi a tort.
    """

    def _base(self, repo: Path) -> str:
        _git(repo, "init", "-q")
        _git(repo, "config", "user.email", "test@example.invalid")
        _git(repo, "config", "user.name", "test")
        _write(repo, "s/Serie-03-Dung-CSharp.ipynb")
        _write(repo, "s/Serie-03-QBF-CSharp.ipynb", '{"cells": []}\n')
        _write(repo, "s/Serie-04-Long-Python.ipynb", '{"cells": [], "nbformat": 4}\n')
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "base")
        return _git(repo, "rev-parse", "HEAD").strip()

    def _add(self, repo: Path, *names: str) -> None:
        for i, name in enumerate(names):
            _write(repo, "s/" + name, '{"cells": [], "metadata": {"n": %d}}\n' % i)
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "addition")

    def test_positive_control_new_tenant_on_taken_prefixed_slot_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._base(repo)
            self._add(repo, "Serie-04-Autre-Sujet-Python.ipynb")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 1,
                             "un carnet neuf sur un index prefixe deja tenu doit "
                             "rougir\nstdout:\n%s\nstderr:\n%s" % (r.stdout, r.stderr))
            self.assertIn("COLLISION", r.stdout)
            self.assertIn("index serie:4 deja tenu par s/Serie-04-Long-Python.ipynb",
                          r.stdout)

    def test_negative_control_free_prefixed_slot_stays_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._base(repo)
            self._add(repo, "Serie-05-Autre-Sujet-Python.ipynb",
                      "Serie-04b-Variante-Python.ipynb")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            # Le vert n'a de valeur que si les deux ajouts ont ete LUS.
            self.assertIn("index=serie:5", r.stdout)
            self.assertIn("index=serie:4b", r.stdout)

    def test_negative_control_renderings_of_a_tenant_stay_green(self):
        """Portage, traduction, rendu execute et partie suivante d'un carnet en
        place : aucun ne prend de position neuve, meme sur un slot a deux tenants."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._base(repo)
            self._add(repo,
                      "Serie-03-Dung-Python.ipynb",
                      "Serie-03-Dung-Python_en.ipynb",
                      "Serie-04-Long-output-Python.ipynb",
                      "Serie-04-Long-Part2-Suite-Python.ipynb")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("index=serie:3", r.stdout)
            self.assertIn("aucun index de serie en conflit", r.stdout)

    def test_positive_control_new_tenant_on_multi_tenant_slot_reddens(self):
        """La regle qui absout le portage n'absout pas un TROISIEME carnet."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._base(repo)
            self._add(repo, "Serie-03-Revision-Python.ipynb")

            r = _run_guard(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("VERDICT: COLLISION D'INDEX (2)", r.stdout)


if __name__ == "__main__":
    unittest.main()
