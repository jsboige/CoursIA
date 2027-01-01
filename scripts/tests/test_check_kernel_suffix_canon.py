#!/usr/bin/env python3
"""Tests du garde de casse canonique des suffixes de noyau (#15489, defaut 3).

Deux pieges sont tendus a ce garde, et chaque test en couvre un :

1. **Crier a tort.** La mesure de l'arbre donne 114 `-Csharp` contre 16 `-CSharp` :
   si le garde rougissait sur tout `-Csharp` il condamnerait la majorite du
   corpus et serait desactive dans la semaine. Les negatifs -- casse heritee hors
   serie adoptee, convention minuscule assumee (`-python` + noyau python),
   suffixe absent, `-Lean` -- sont donc aussi importants que les positifs.

2. **Se taire a tort.** Un garde qui ne denombre pas ce qu'il a regarde rend le
   meme verdict sur "tout est conforme" et sur "je n'ai rien lu". Chaque test
   assert donc un ETAT nomme dans la sortie, pas seulement un code retour.

Les scenarios tournent contre un **vrai depot git temporaire** : le defaut
d'origine (#5081) etait un angle mort de la vue `git diff` -- un `git mv` vers
une casse non canonique sort en `R100`, invisible sous `--diff-filter=A`. Le
dernier test exige donc d'abord que Git classe bien le commit en rename, faute de
quoi il ne reproduirait plus la condition du defaut et passerait au vert a vide.
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

_SCRIPT = (Path(__file__).resolve().parent.parent / "notebook_tools"
           / "check_kernel_suffix_canon.py")

ADOPTED = "MyIA.AI.Notebooks/Search/Applications"


def _git(repo: Path, *args: str) -> str:
    r = subprocess.run(["git"] + list(args), cwd=str(repo), capture_output=True,
                       text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise AssertionError("git %s -> %s"
                             % (" ".join(args), r.stderr.strip()[:200]))
    return r.stdout


def _notebook(kernelspec: str | None = "python3", with_kernelspec: bool = True) -> str:
    """Notebook minimal valide, kernelspec absent ou nomme."""
    meta: dict = {}
    if with_kernelspec:
        meta["kernelspec"] = {"name": kernelspec, "display_name": kernelspec or "",
                              "language": "python"}
    return json.dumps({"cells": [], "metadata": meta,
                       "nbformat": 4, "nbformat_minor": 5}, indent=1) + "\n"


def _write(repo: Path, rel: str, body: str) -> None:
    p = repo / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body, encoding="utf-8")


def _write_config(repo: Path, adopted_globs: list[str],
                  exceptions: list[dict] | None = None) -> Path:
    cfg = repo / "kernel_suffix_canon.test.json"
    cfg.write_text(json.dumps({
        "adopted": [{"path_glob": g, "note": "test"} for g in adopted_globs],
        "exceptions": exceptions or [],
    }, indent=1), encoding="utf-8")
    return cfg


def _init_repo(repo: Path) -> str:
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    _git(repo, "config", "diff.renames", "true")
    _write(repo, ADOPTED + "/CSP/App-05-Timetabling-CSharp.ipynb",
           _notebook(".net-csharp"))
    _write(repo, "MyIA.AI.Notebooks/GameTheory/GameTheory-04-Nash.ipynb",
           _notebook(".net-csharp"))
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "base")
    return _git(repo, "rev-parse", "HEAD").strip()


def _run_guard(repo: Path, cfg: Path, base: str | None = None) -> subprocess.CompletedProcess:
    """Lance le garde, et refuse de rendre un resultat muet.

    Le garde imprime TOUJOURS au moins son denominateur ("notebooks examines : N",
    ou son equivalent JSON) avant tout verdict, y compris quand il n'a rien trouve.
    Un stdout vide n'est donc jamais un verdict : c'est un plantage -- et son code
    de sortie 1 est alors indiscernable d'un rouge legitime tant que le stderr
    reste jete. Meme chose pour une trace laissee sur stderr apres une sortie
    partielle : le contenu attendu manque, l'assertion de contenu echoue, et la
    cause reelle est perdue.

    Les deux se verifient ici, une fois, pour les treize tests du fichier : c'est
    le point de passage unique. Cela ne repare pas la cause racine d'un plantage ;
    cela garantit que sa prochaine occurrence la NOMME, au lieu de couter un cycle
    de diagnostic a chaque lane qui la croise.
    """
    args = [sys.executable, str(_SCRIPT), "--config", str(cfg)]
    if base is None:
        args += ["--scan-all"]
    else:
        args += ["--base", base, "--head", "HEAD"]
    r = subprocess.run(args, cwd=str(repo), capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if not r.stdout.strip():
        raise AssertionError(
            "le garde n'a rien ecrit sur stdout (rc=%s) : plantage, pas verdict.\n"
            "--- stderr ---\n%s" % (r.returncode, r.stderr))
    if "Traceback (most recent call last)" in r.stderr:
        raise AssertionError(
            "le garde a plante apres avoir commence a parler (rc=%s).\n"
            "--- stdout ---\n%s\n--- stderr ---\n%s"
            % (r.returncode, r.stdout, r.stderr))
    return r


class TestCaseCanonInAdoptedSeries(unittest.TestCase):
    """Acceptance #15489 defaut 3 : la casse canonique est imposee la ou la serie
    a adopte, et seulement la."""

    def test_positive_new_lowercase_csharp_in_adopted_series_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            _write(repo, ADOPTED + "/CSP/App-21-Foo-Csharp.ipynb",
                   _notebook(".net-csharp"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "new notebook, casse hors canon")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1,
                             "un nouveau -Csharp dans une serie adoptee doit rougir\n"
                             + r.stdout + r.stderr)
            self.assertIn("case_deviation", r.stdout)
            self.assertIn("App-21-Foo-Csharp.ipynb", r.stdout)
            self.assertIn("attendue CSharp", r.stdout)

    def test_negative_canonical_case_in_adopted_series_stays_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            _write(repo, ADOPTED + "/CSP/App-22-Bar-CSharp.ipynb",
                   _notebook(".net-csharp"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "new notebook, casse canonique")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("canonical=1", r.stdout)

    def test_negative_legacy_case_outside_adopted_series_stays_green(self):
        """Le corpus herite ne doit pas etre condamne : c'est la raison d'etre du
        perimetre delta, et la lecon du garde de zero-pad (#12586)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            _write(repo, "MyIA.AI.Notebooks/GameTheory/GameTheory-28-Foo-Csharp.ipynb",
                   _notebook(".net-csharp"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "nouveau -Csharp dans une serie non adoptee")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("case_deviation_unadopted=1", r.stdout)

    def test_negative_assumed_lowercase_python_series_stays_green(self):
        """Forme bassee : `-python` minuscule comme convention assumee d'une
        serie entiere (paire `exemple-python` / `exemple-csharp`)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            _write(repo, "MyIA.AI.Notebooks/GenAI/Fort-Boyard/exemple-python.ipynb",
                   _notebook("python3"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "convention minuscule assumee")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("case_deviation_unadopted=1", r.stdout)


class TestKernelCoherence(unittest.TestCase):
    """Le suffixe dit quel moteur execute le notebook. S'il ment, c'est un defaut
    factuel -- independant de toute adoption de casse."""

    def test_positive_python_suffix_on_csharp_kernel_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            # Hors serie adoptee : la violation vient de la coherence, pas de la
            # casse. Le controle n'a de valeur que si le perimetre est neutre ici.
            _write(repo, "MyIA.AI.Notebooks/GenAI/Workbook-Template-Python.ipynb",
                   _notebook(".net-csharp"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "suffixe en desaccord avec le noyau")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("kernel_mismatch", r.stdout)
            self.assertIn(".net-csharp", r.stdout)

    def test_negative_csharp_suffix_on_csharp_kernel_stays_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/GenAI/Notebook-CSharp.ipynb",
                   _notebook(".net-csharp"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "coherent")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("canonical=1", r.stdout)

    def test_lean_suffix_on_python_kernel_reddens_post_17784(self):
        """Inversion de l'exclusion mesuree : l'arbitrage mainteneur 25/09
        (#17784 / #16231 c.5829840595) fait de `-Lean` un suffixe de NOYAU.
        Un `-Lean` sous kernelspec python3 ment desormais sur le moteur : le
        notebook Python qui pilote Lean porte `-Lean-Python`, pas `-Lean`.
        L'ancienne contre-epreuve (`-Lean` toleré sous python3) encoderait
        l'etat d'avant la decision ; ce test encode l'etat d'apres."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-16b-Foo-Lean.ipynb",
                   _notebook("python3"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "suffixe lean sur noyau python")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1,
                             "un -Lean sous python3 doit rougir (cible : "
                             "-Lean-Python)\n" + r.stdout + r.stderr)
            self.assertIn("kernel_mismatch", r.stdout)

    def test_lean_python_suffix_on_python_kernel_is_canonical(self):
        """`-Lean-Python` = notebook PYTHON pilotant Lean : kernelspec python3
        coherent (table SUFFIX_KERNEL_COMPAT, pas egalite naive)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-16c-Foo-Lean-Python.ipynb",
                   _notebook("python3"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "python pilote lean")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("canonical=1", r.stdout)

    def test_lean_suffix_on_lean_kernel_is_canonical(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-16d-Foo-Lean.ipynb",
                   _notebook("lean4-wsl"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "lean natif")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("canonical=1", r.stdout)

    def test_lean_python_suffix_on_lean_kernel_reddens(self):
        """Un kernelspec lean4 n'a pas besoin de suffixe compose : `-Lean-Python`
        sur un noyau Lean ment (le compose nomme un pilote Python)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-16e-Foo-Lean-Python.ipynb",
                   _notebook("lean4-wsl"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "compose sur noyau lean")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("kernel_mismatch", r.stdout)

    def test_leandojo_env_is_a_python_kernel_not_a_lean_kernel(self):
        """Un nom de noyau n'est pas une preuve du moteur qui execute (#29040).

        `leandojo-v2` est un Python 3.12 (paquet `lean_dojo_v2` installe) qui
        PILOTE Lean depuis Python : son suffixe canonique est `-Lean-Python`, et
        l'organe le rendait `lean` -- un `kernel_mismatch` sur un carnet
        parfaitement canonique, et une contradiction avec sa propre docstring.
        Mesure du 28/11 sur les 2257 carnets de l'arbre : les 76 carnets sous
        `lean4-wsl*` declarent `language_info.name = lean4`, le seul carnet sous
        `leandojo-v2` declare `python`."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo,
                   "MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb",
                   _notebook("leandojo-v2"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "python leandojo pilotant lean")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("canonical=1", r.stdout)

    def test_leandojo_env_under_lean_suffix_reddens(self):
        """Controle negatif symetrique : si l'environnement etait lu comme Lean,
        `-Lean` passerait sans bruit. Le verdict doit nommer le desaccord."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo,
                   "MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-10c-Foo-Lean.ipynb",
                   _notebook("leandojo-v2"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "suffixe lean sur un noyau python")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("kernel_mismatch", r.stdout)

    def test_rust_suffix_on_rust_kernel_is_canonical(self):
        """Premier jumeau Rust de l'arbre (#26622, #26512) : `-Rust` + kernelspec
        `rust` = cas canonique. Controle negatif symetrique du mismatch."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/Sudoku/Sudoku-02-DancingLinks-Rust.ipynb",
                   _notebook("rust"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "jumeau rust natif")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("canonical=1", r.stdout)

    def test_rust_suffix_on_python_kernel_reddens(self):
        """`-Rust` sous kernelspec python3 ment sur le moteur : kernel_mismatch."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/Sudoku/Sudoku-03-Foo-Rust.ipynb",
                   _notebook("python3"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "suffixe rust sur noyau python")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("kernel_mismatch", r.stdout)

    def test_lowercase_rust_in_adopted_series_reddens(self):
        """Garde de casse : `-rust` minuscule dans une serie adoptee rougit
        (canon `Rust`, par analogie CSharp/Python)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            _write(repo, ADOPTED + "/CSP/App-24-Baz-rust.ipynb",
                   _notebook("rust"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "casse rust hors canon")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("case_deviation", r.stdout)
            self.assertIn("attendue Rust", r.stdout)


class TestSuffixCliquet(unittest.TestCase):
    """Cliquet #17784 : le suffixe de noyau est cense etre TOUJOURS present sur
    un ajout. Advisory d'abord (ligne visible, rc 0), bloquant sous
    `--require-suffix`. Le corpus herite (~86 % sans suffixe) ne rougit pas :
    le cliquet ne juge que le delta."""

    def _added_plain(self, repo: Path) -> None:
        _write(repo, "MyIA.AI.Notebooks/GameTheory/GameTheory-31-Plain.ipynb",
               _notebook("python3"))
        _git(repo, "add", "-A")
        _git(repo, "commit", "-qm", "ajout sans suffixe")

    def test_advisory_by_default_keeps_rc_zero_but_lists(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            self._added_plain(repo)

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0,
                             "phase advisory : la ligne est visible, le rc "
                             "reste vert\n" + r.stdout + r.stderr)
            self.assertIn("[advisory:no_kernel_suffix]", r.stdout)
            self.assertIn("GameTheory-31-Plain.ipynb", r.stdout)
            self.assertIn("no_kernel_suffix=1", r.stdout)

    def test_require_suffix_reddens_on_added_without_suffix(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            self._added_plain(repo)

            r = subprocess.run(
                [sys.executable, str(_SCRIPT), "--config", str(cfg),
                 "--base", base, "--head", "HEAD", "--require-suffix"],
                cwd=str(repo), capture_output=True, text=True,
                encoding="utf-8", errors="replace")
            self.assertEqual(r.returncode, 1,
                             "phase bloquante : l'ajout sans suffixe rougit\n"
                             + r.stdout + r.stderr)
            self.assertIn("[no_kernel_suffix] "
                          "MyIA.AI.Notebooks/GameTheory/GameTheory-31-Plain.ipynb",
                          r.stdout)

    def test_scan_all_stays_census_not_cliquet(self):
        """Le census ne liste pas ~1100 lignes : le cliquet est un jugement de
        DELTA, le scan-all reste un denombrement."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            cfg = _write_config(repo, [])
            r = subprocess.run(
                [sys.executable, str(_SCRIPT), "--config", str(cfg),
                 "--scan-all", "--require-suffix"],
                cwd=str(repo), capture_output=True, text=True,
                encoding="utf-8", errors="replace")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn("[advisory:no_kernel_suffix]", r.stdout)


class TestDistinctStates(unittest.TestCase):
    """'rien trouve' et 'rien regarde' ne doivent jamais partager la meme sortie."""

    def test_no_suffix_is_reported_not_silent(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/GameTheory/GameTheory-29-Plain.ipynb",
                   _notebook("python3"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "rendu unique, sans suffixe de noyau")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("no_kernel_suffix=1", r.stdout)
            self.assertIn("notebooks examines : 1", r.stdout)

    def test_missing_kernelspec_is_a_distinct_state(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/GameTheory/GameTheory-30-NoKs-CSharp.ipynb",
                   _notebook(with_kernelspec=False))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "metadata sans kernelspec")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0,
                             "un kernelspec absent est INVERIFIABLE, pas fautif\n"
                             + r.stdout + r.stderr)
            self.assertIn("kernelspec_missing=1", r.stdout)

    def test_exception_suppresses_a_violation(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            rel = ADOPTED + "/CSP/App-23-Excused-Csharp.ipynb"
            cfg = _write_config(repo, [ADOPTED + "/**"],
                                [{"path": rel, "reason": "derive documentee"}])
            _write(repo, rel, _notebook(".net-csharp"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "derive declaree")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("exception=1", r.stdout)

    def test_denominator_is_printed_when_nothing_was_added(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("notebooks examines : 0", r.stdout)

    def test_scan_all_reports_the_whole_tree(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            r = _run_guard(repo, cfg, None)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("notebooks examines : 2", r.stdout)


class TestRenameAwareness(unittest.TestCase):
    """Le defaut d'origine est un angle mort de la vue `git diff` : un rename sort
    en `R100` et `--diff-filter=A` l'ecarte. Le garde lit en `--no-renames`."""

    def test_rename_to_noncanonical_case_in_adopted_series_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [ADOPTED + "/**"])
            _git(repo, "mv",
                 ADOPTED + "/CSP/App-05-Timetabling-CSharp.ipynb",
                 ADOPTED + "/CSP/App-5-Timetabling-Csharp.ipynb")
            _git(repo, "commit", "-qm", "rename vers une casse hors canon")

            # Sans rename classe par Git, le test ne reproduirait plus le defaut
            # et passerait au vert sur un garde aveugle.
            status = _git(repo, "diff", "--name-status", base, "HEAD")
            self.assertIn("R", status,
                          "Git ne classe pas ce commit en rename : le controle "
                          "positif ne reproduit plus la condition du defaut.")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 1,
                             "un rename vers une casse non canonique dans une "
                             "serie adoptee doit rougir\n" + r.stdout + r.stderr)
            self.assertIn("case_deviation", r.stdout)
            self.assertIn("App-5-Timetabling-Csharp.ipynb", r.stdout)


class TestKernelFamilyTable(unittest.TestCase):
    """La table de familles est le coeur de l'organe : elle est verifiee
    directement, et pas seulement par le verdict de bout en bout (#29040).

    Un nom de kernelspec ne prouve pas le moteur : `leandojo-v2` commence par
    `lean` mais est un Python qui pilote Lean."""

    @classmethod
    def setUpClass(cls):
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "cksc_family_under_test", _SCRIPT)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        cls.g = mod

    def test_measured_families(self):
        g = self.g
        for ks, want in (("python3", "python"), ("python3-lean", "python"),
                         ("leandojo-v2", "python"),
                         ("coursia-ml-training", "python"),
                         ("dia-tts", "python"), ("gsplat310", "python"),
                         ("lean4-wsl", "lean"), ("lean4-wsl-linear", "lean"),
                         ("lean4-wsl-perc", "lean"), (".net-csharp", "csharp"),
                         ("rust", "rust")):
            with self.subTest(kernelspec=ks):
                self.assertEqual(g.kernel_family(ks), want)

    def test_python_env_is_read_before_the_lean_prefix(self):
        """L'ordre des tests est une decision de l'organe, pas un accident."""
        g = self.g
        self.assertTrue(g.PYTHON_ENV_PREFIXES,
                        "l'organe doit declarer les environnements Python dont "
                        "le nom commence par 'lean'")
        for prefix in g.PYTHON_ENV_PREFIXES:
            self.assertEqual(g.kernel_family(prefix + "-v2"), "python")


class TestDiaTtsEnvironment(unittest.TestCase):
    """#31009 : `dia-tts` est un environnement PYTHON reel -- le kernelspec
    `{"display_name": "Python (dia-tts)", "language": "python", "name":
    "dia-tts"}` du carnet `Audio-02-8-Expressive-TTS-Python`. Avant son entree
    dans la table miroir, ce noyau etait `unknown_kernel` (verdict `info`) :
    le carnet ECHAPPAIT a la garde, son suffixe n'etait pas verifie. Apres,
    le suffixe `-Python` est controle contre la famille python."""

    def test_le_noyau_dia_tts_appartient_a_la_famille_python(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "cksc_dia_tts_under_test", _SCRIPT)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        self.assertEqual(mod.kernel_family("dia-tts"), "python")

    def test_le_carnet_dia_tts_est_controle_par_la_garde(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/"
                         "Audio-02-08-Expressive-TTS-Python.ipynb",
                   _notebook("dia-tts"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "carnet dia-tts")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn("unknown_kernel", r.stdout)


class TestGsplat310Environment(unittest.TestCase):
    """#31805 : `gsplat310` est l'environnement PYTHON des carnets `3D-04` et
    `3D-05` de `GenAI/3D` -- kernelspec `{"display_name": "Python 3.10
    (gsplat)", "language": "python", "name": "gsplat310"}`. Avant son entree
    dans la table miroir, le noyau etait `unknown_kernel` (verdict `info`) : le
    suffixe `-Python` que leur donne le renommage canonique n'etait pas
    verifie."""

    def test_le_noyau_gsplat310_appartient_a_la_famille_python(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "cksc_gsplat310_under_test", _SCRIPT)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        self.assertEqual(mod.kernel_family("gsplat310"), "python")

    def test_le_carnet_gsplat310_est_controle_par_la_garde(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/GenAI/3D/"
                         "Gen3D-04-3DGS-From-Scratch-with-gsplat-Python.ipynb",
                   _notebook("gsplat310"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "carnet gsplat310")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn("unknown_kernel", r.stdout)
            self.assertNotIn("no_kernel_suffix", r.stdout)

    def test_un_suffixe_absent_est_un_defaut_visible(self):
        """Le temoin negatif : le suffixe canonique manque, la garde le voit.

        Mesure : l'etat rendu est `[advisory:no_kernel_suffix]`, et l'exit
        reste 0 -- le cliquet #17784 veut le suffixe PRESENT sans bloquer sur
        son absence. Ce qui distingue un noyau connu d'un noyau inconnu, c'est
        l'ETAT rendu : `no_kernel_suffix` (defaut vu) contre `unknown_kernel`
        (carnet echappe a la garde)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/GenAI/3D/"
                         "Gen3D-04-3DGS-From-Scratch-with-gsplat.ipynb",
                   _notebook("gsplat310"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "carnet gsplat310 sans suffixe")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("[advisory:no_kernel_suffix]", r.stdout)
            self.assertNotIn("unknown_kernel", r.stdout)


class TestPy310GpuEnvironment(unittest.TestCase):
    """#31802 : `py310-gpu` est l'environnement PYTHON du carnet `ML/Vision/4.6c`
    -- kernelspec `{"display_name": "Py310-Gpu", "language": "py310-gpu",
    "name": "py310-gpu"}`. Avant son entree dans la table miroir, le noyau etait
    `unknown_kernel` (verdict `info`) : le suffixe `-Python` que lui donne le
    renommage canonique n'etait pas verifie."""

    def test_le_noyau_py310_gpu_appartient_a_la_famille_python(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "cksc_py310gpu_under_test", _SCRIPT)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        self.assertEqual(mod.kernel_family("py310-gpu"), "python")

    def test_le_carnet_py310_gpu_est_controle_par_la_garde(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo)
            cfg = _write_config(repo, [])
            _write(repo, "MyIA.AI.Notebooks/ML/Vision/"
                         "CV-06c-Detection-Dazzle-Garment-StyleTransfer-Python.ipynb",
                   _notebook("py310-gpu"))
            _git(repo, "add", "-A")
            _git(repo, "commit", "-qm", "carnet py310-gpu")

            r = _run_guard(repo, cfg, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn("unknown_kernel", r.stdout)
            self.assertNotIn("no_kernel_suffix", r.stdout)


class TestGitTransientSpawnRetry(unittest.TestCase):
    """EAGAIN au spawn = contention de processus transitoire (pytest-xdist
    -n 4 sur le runner). Sans reprise, le garde crashait en traceback : exit 1,
    stdout vide -- le flake #16125, tentative 1. Reprise borne ; les autres
    OSError propagent comme avant."""

    @classmethod
    def setUpClass(cls):
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "cksc_retry_under_test", _SCRIPT)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        cls.g = mod

    def _faux_run_eagain(self, appels, echecs):
        import errno

        def faux_run(*args, **kwargs):
            appels["n"] += 1
            if appels["n"] <= echecs:
                raise BlockingIOError(errno.EAGAIN,
                                      "Resource temporarily unavailable")
            return subprocess.CompletedProcess(args=(), returncode=0,
                                                stdout="ok\n")
        return faux_run

    def test_eagain_retente_puis_passe(self):
        from unittest import mock
        g = self.g
        appels, dors = {"n": 0}, []
        with mock.patch.object(g.subprocess, "run",
                               self._faux_run_eagain(appels, 2)), \
             mock.patch.object(g.time, "sleep", lambda s: dors.append(s)):
            self.assertEqual(g._git(["status"]), "ok\n")
        self.assertEqual(appels["n"], 3)
        self.assertEqual(dors, list(g._EAGAIN_BACKOFF))

    def test_eagain_epuise_propage_apres_backoff_complet(self):
        from unittest import mock
        g = self.g
        appels, dors = {"n": 0}, []
        with mock.patch.object(g.subprocess, "run",
                               self._faux_run_eagain(appels, 99)), \
             mock.patch.object(g.time, "sleep", lambda s: dors.append(s)):
            with self.assertRaises(BlockingIOError):
                g._git(["status"])
        self.assertEqual(appels["n"], g._EAGAIN_ATTEMPTS)
        self.assertEqual(dors, list(g._EAGAIN_BACKOFF))

    def test_autre_oserror_propage_immediatement(self):
        import errno
        from unittest import mock
        g = self.g
        appels, dors = {"n": 0}, []

        def faux_run(*args, **kwargs):
            appels["n"] += 1
            raise OSError(errno.ENOENT, "git introuvable")

        with mock.patch.object(g.subprocess, "run", faux_run), \
             mock.patch.object(g.time, "sleep", lambda s: dors.append(s)):
            with self.assertRaises(OSError):
                g._git(["status"])
        self.assertEqual(appels["n"], 1)
        self.assertEqual(dors, [])


if __name__ == "__main__":
    unittest.main()
