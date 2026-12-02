#!/usr/bin/env python3
"""Tests du preflight de reservation de slot (#15489, defaut 4).

Le defaut que cette tranche ferme a ete **mesure par execution**, pas lu : la
fonction `collisions(added, base_files)` de l'organe frere compare les ajouts a
la base, jamais les ajouts ENTRE EUX, donc deux notebooks neufs au meme index
dans une meme revision sortent a zero hit. Le premier test ci-dessous est la
non-regression de cette mesure : si quelqu'un re-branche l'organe sur la seule
comparaison a la base, il rougit.

Trois pieges sont tendus, et chaque classe de test en couvre un :

1. **Crier a tort.** Les negatifs portent le poids : paires de langue
   (`-Csharp`, `_en`), series a deux niveaux (`04-1` contre `04-2`), meme index
   dans un autre repertoire, lettre d'accretion (`2.8b` contre `2.8c`). Un
   organe qui signale ces cas-la est un organe qu'on desactive.

2. **Se taire a tort.** Chaque test assert un ETAT nomme et un code retour, pas
   seulement « pas d'erreur ». Le denombrement des sources est verifie imprime
   meme quand la reponse est zero, et une source indisponible doit se dire
   indisponible.

3. **Diverger en silence de l'organe frere.** Ce preflight-ci ne compte pas
   comme occupant un fichier que la revision examinee libere -- un retitle dans
   le meme slot n'est pas un conflit, l'organe d'index le signale pourtant
   (mesure : 1 hit). Le test exige d'abord que Git classe bien le commit en
   rename, faute de quoi il ne reproduirait plus la condition et passerait au
   vert a vide.
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

_SCRIPT = (Path(__file__).resolve().parent.parent / "notebook_tools"
           / "check_slot_reservation.py")

# Le module est importe pour eprouver ses fonctions pures (`pr_claims`,
# `ambiguous_pr_numbers`) et son lecteur `gh`, que le harnais `--offline`
# ci-dessus ne peut pas atteindre.
sys.path.insert(0, str(_SCRIPT.parent))
import check_slot_reservation as csr  # noqa: E402

SERIES = "MyIA.AI.Notebooks/GenAI/Audio"


def _git(repo: Path, *args: str) -> str:
    r = subprocess.run(["git"] + list(args), cwd=str(repo), capture_output=True,
                       text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise AssertionError("git %s -> %s"
                             % (" ".join(args), r.stderr.strip()[:200]))
    return r.stdout


def _notebook() -> str:
    return json.dumps({"cells": [], "metadata": {},
                       "nbformat": 4, "nbformat_minor": 5}, indent=1) + "\n"


def _write(repo: Path, rel: str, body: str | None = None) -> None:
    p = repo / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(body if body is not None else _notebook(), encoding="utf-8")


def _init_repo(repo: Path, base_files: list[str]) -> str:
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.invalid")
    _git(repo, "config", "user.name", "test")
    _git(repo, "config", "diff.renames", "true")
    for rel in base_files:
        _write(repo, rel)
    _git(repo, "add", "-A")
    _git(repo, "commit", "-qm", "base")
    return _git(repo, "rev-parse", "HEAD").strip()


def _commit(repo: Path, msg: str = "rev") -> None:
    _git(repo, "add", "-A")
    # --allow-empty : plusieurs scenarios eprouvent le mode `--target`, ou la
    # revision examinee n'apporte aucun fichier -- le commit vide fixe la
    # reference sans rien changer a l'arbre.
    _git(repo, "commit", "-qm", msg, "--allow-empty")


def _run(repo: Path, base: str, *extra: str,
         reservations: str | None = None) -> subprocess.CompletedProcess:
    """Toujours --offline : un test ne depend jamais du reseau ni de `gh`.

    La table declaree pointe par defaut sur un chemin INEXISTANT du depot
    temporaire : la source doit se dire absente sans jamais lire la vraie table
    du depot, sinon un test dependrait d'un contenu qui peut changer.
    """
    args = [sys.executable, str(_SCRIPT), "--base", base, "--head", "HEAD",
            "--offline",
            "--reservations", reservations or str(repo / "no_such_reservations.json")
            ] + list(extra)
    return subprocess.run(args, cwd=str(repo), capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


class TestTwoClaimsInOneRevision(unittest.TestCase):
    """Le trou mesure : deux cibles du meme slot dans une meme revision."""

    def test_two_additions_sharing_a_slot_are_flagged(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _write(repo, SERIES + "/04-2-Beta.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1,
                             "deux ajouts du meme slot doivent rougir\n" + r.stdout + r.stderr)
            self.assertEqual(r.stdout.count("duplicate_within_revision"), 2,
                             r.stdout)

    def test_language_siblings_sharing_a_slot_stay_green(self):
        """Deux rendus du meme item, pas deux items : aucun conflit."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _write(repo, SERIES + "/04-2-Alpha-Csharp.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("exempt_sibling", r.stdout)
            self.assertNotIn("duplicate_within_revision", r.stdout)

    def test_single_addition_in_a_free_slot_stays_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("free", r.stdout)


class TestBaseReservation(unittest.TestCase):
    """L'arbre : la source que l'organe frere couvre deja -- verifiee ici pour
    que la scission de responsabilite soit mesurable, pas affirmee."""

    def test_addition_on_a_slot_taken_on_base_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-2-Existing.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)
            self.assertIn("04-2-Existing.ipynb", r.stdout)

    def test_same_index_in_another_directory_stays_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, ["MyIA.AI.Notebooks/Other/04-2-Existing.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_two_level_series_stays_green(self):
        """`04-1` et `04-2` sont deux items, pas une collision : le faux positif
        que le premier jet de l'organe frere produisait sur 13 notebooks."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Following.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_accretion_letter_variants_stay_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            d = "MyIA.AI.Notebooks/ML/02-ML-Cours"
            base = _init_repo(repo, [d + "/2.8b-Theorie.ipynb"])
            _write(repo, d + "/2.8c-Borne.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)


class TestReleaseAwareness(unittest.TestCase):
    """La divergence deliberee avec l'organe frere : un slot que la revision
    libere n'est pas un slot tenu par quelqu'un d'autre."""

    def test_rename_within_the_same_slot_is_not_a_conflict(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            old = SERIES + "/04-2-Old-Title.ipynb"
            base = _init_repo(repo, [old])
            _git(repo, "mv", old, SERIES + "/04-2-New-Title.ipynb")
            _commit(repo, "retitle dans le meme slot")

            # Controle de la condition : sans rename detecte, le test ne
            # reproduirait plus le cas et passerait au vert a vide.
            status = _git(repo, "diff", "--name-status", "%s...HEAD" % base).strip()
            self.assertIn("R", status,
                          "Git doit classer ce commit en rename, sinon le test ne "
                          "couvre plus rien : %r" % status)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0,
                             "un retitle dans le meme slot n'est pas une collision\n"
                             + r.stdout + r.stderr)

    def test_rename_into_an_occupied_slot_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            moving = SERIES + "/04-1-Moving.ipynb"
            base = _init_repo(repo, [moving, SERIES + "/04-2-Taken.ipynb"])
            _git(repo, "mv", moving, SERIES + "/04-2-New-Name.ipynb")
            _commit(repo, "rename vers un slot occupe")

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)


class TestTargetPreflight(unittest.TestCase):
    """Le mode preflight : la question posee AVANT d'editer."""

    def test_free_target_stays_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _commit(repo, "vide")

            r = _run(repo, base, "--target", SERIES + "/04-3-Nouveau.ipynb")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("free", r.stdout)

    def test_target_taken_on_base_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-2-Existing.ipynb"])
            _commit(repo, "vide")

            r = _run(repo, base, "--target", SERIES + "/04-2-Alpha.ipynb")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)

    def test_target_matching_a_base_file_by_exact_name_is_taken(self):
        """Regression mesuree sur le pool vivant : une cible qui porte exactement
        le nom d'un fichier deja sur la base n'est pas « soi-meme », c'est un
        slot tenu. La confondre avec un rendu alternatif du meme item la faisait
        passer au vert."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            existing = SERIES + "/04-2-Existing.ipynb"
            base = _init_repo(repo, [existing])
            _commit(repo, "vide")

            r = _run(repo, base, "--target", existing)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)

    def test_same_target_stays_green_when_the_branch_itself_added_it(self):
        """Le pendant du test precedent : en mode cible, une cible que MA propre
        revision porte deja est la mienne, pas celle d'un autre."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            mine = SERIES + "/04-3-Mine.ipynb"
            _write(repo, mine)
            _commit(repo)

            r = _run(repo, base, "--target", mine)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("free", r.stdout)

    def test_target_already_claimed_by_the_branch_itself_reddens(self):
        """« Ma branche prend deja ce slot sous un autre nom » : la source
        revision doit repondre, meme quand la cible n'est pas encore ecrite."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-3-Premier.ipynb")
            _commit(repo)

            r = _run(repo, base, "--target", SERIES + "/04-3-Second.ipynb")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("duplicate_within_revision", r.stdout)

    def test_declared_reservation_reddens(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _commit(repo, "vide")
            cfg = repo / "reservations.test.json"
            cfg.write_text(json.dumps({"reserved": [
                {"dir": SERIES, "index": "4.3", "holder": "lane X",
                 "note": "sommaire de cours", "since": "2026-09-11"}]}), encoding="utf-8")

            r = _run(repo, base, "--target", SERIES + "/04-3-Nouveau.ipynb",
                     reservations=str(cfg))
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("declared_reserved", r.stdout)
            self.assertIn("lane X", r.stdout)


class TestDistinctStates(unittest.TestCase):
    """Rien regarde n'est pas rien trouve, et une source absente doit se dire."""

    def test_slotless_target_is_reported_not_silent(self):
        """Une cible qui ne porte NI serie NI index doit se dire telle.

        Le nom employe ici ne porte volontairement aucun chiffre de tete :
        depuis #21959, `MGS-27` (prefixe de serie alphabetique) PORTE une
        position, et l'echantillon qui portait ce nom verifiait le cas
        inverse -- il ne verifiait plus rien.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, ["MyIA.AI.Notebooks/Sudoku/MGS-26-Equilibrium.ipynb"])
            _commit(repo, "vide")

            r = _run(repo, base, "--target", "MyIA.AI.Notebooks/Sudoku/notes-Sans-Position.ipynb")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("sans slot", r.stdout)

    def test_every_source_is_counted_even_when_nothing_is_added(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _commit(repo, "vide")

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("base      : 1 notebooks", r.stdout)
            self.assertIn("revision  : 0 cible(s) examinee(s)", r.stdout)
            self.assertIn("aucune cible", r.stdout)

    def test_unavailable_source_is_named_never_silent(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _commit(repo, "vide")

            r = _run(repo, base)
            self.assertIn("open_prs  : INDISPONIBLE (--offline)", r.stdout)
            self.assertIn("declared  : absent", r.stdout)

    def test_json_payload_carries_sources_and_states(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _write(repo, SERIES + "/04-2-Beta.ipynb")
            _commit(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["conflicts"], 2)
            self.assertEqual(doc["mode"], "revision")
            self.assertEqual(doc["states"]["duplicate_within_revision"], 2)
            self.assertEqual(doc["sources"]["open_prs"]["status"], "unavailable")
            # La lecture de `status` est une source a part, et elle se dit
            # indisponible elle aussi : une source muette n'est pas une source
            # absente (cf #15734).
            self.assertEqual(doc["sources"]["open_prs_removed"]["status"],
                             "unavailable")
            self.assertEqual(doc["sources"]["base"]["notebooks"], 1)


class TestOpenPrsUnavailableInOnlineModeIsFailClosed(unittest.TestCase):
    """#20913-fixes -- fail-closed en mode en ligne quand `gh pr list` echoue.

    En mode en ligne, la source `open_prs` est lue par `subprocess` (vs `--offline`
    qui rend la source indisponible par construction). Si `gh` echoue (reseau, auth,
    jeton expire), l'organe NE doit PAS continuer son verdict sur sources
    residuelles (base + revision + declared) en rendant rc=0 ou rc=1 : la
    detection de collision cross-PR est incomplete et une collision pourrait
    passer au merge exactement comme avant #20774 dans ce scenario. On rend
    rc=2 pour ramener le consommateur (merge_ready etape 5bis.bis) en mode
    `slot-collision-unreadable`.
    """

    def _run_online_with_failing_gh(self, repo: Path, base: str) -> subprocess.CompletedProcess:
        """Run l'organe SANS `--offline`, avec `gh` qui echoue (rc != 0)."""
        from unittest import mock
        from scripts.notebook_tools import check_slot_reservation as csr
        import subprocess as _real_sp

        # Capture la reference reelle de `subprocess.run` AVANT le patch.
        # `csr.subprocess` est le meme module que `_real_sp` (singleton), donc
        # appeler `_real_sp.run` apres `mock.patch.object(csr.subprocess, "run", ...)`
        # passe par le mock -- il faut capturer la fonction elle-meme.
        _real_run = _real_sp.run

        def fake_gh(argv, **kwargs):
            # Toute commande `gh` en mode revision echoue (rc=1) avec stderr
            # explicite -- simule un crash reseau ou un auth refuse.
            if argv and argv[0] == "gh" and "pr" in argv[:3]:
                return _real_sp.CompletedProcess(
                    argv, returncode=1,
                    stdout="", stderr="gh: GraphQL: Could not resolve to a Repository",
                )
            # Delegue tout autre subprocess (git, etc.) au vrai `run`,
            # qui est la fonction ORIGINALE capturee avant le patch.
            return _real_run(argv, **kwargs)

        with mock.patch.object(csr.subprocess, "run", fake_gh):
            args = [sys.executable, str(_SCRIPT), "--base", base, "--head", "HEAD",
                    "--reservations", str(repo / "no_such_reservations.json"),
                    "--json"]
            return _real_run(args, cwd=str(repo), capture_output=True, text=True,
                             encoding="utf-8", errors="replace")

    def test_online_mode_with_failing_gh_returns_rc2_when_targets_exist(self):
        """Mode en ligne + au moins un carnet vise + `gh` en echec => rc=2."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _commit(repo)

            r = self._run_online_with_failing_gh(repo, base)
            self.assertEqual(r.returncode, 2,
                             "mode en ligne + targets + gh en echec => fail-closed rc=2\n"
                             + r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertTrue(doc.get("unavailable_open_prs"),
                            "le payload doit signaler unavailable_open_prs=True\n"
                            + r.stdout)
            self.assertEqual(doc["sources"]["open_prs"]["status"], "unavailable",
                             "le statut de la source open_prs doit etre 'unavailable'")

    def test_online_mode_with_failing_gh_returns_rc0_when_no_targets(self):
        """Mode en ligne + aucun carnet vise + `gh` en echec => rc=0 (rien a verifier).

        Si la PR ne touche aucun carnet, la source `open_prs` n'est pas requise :
        l'organe rend rc=0 avec verdict vide, comme en mode revision sans cible.
        Ce test protege contre une regression qui fail-closed a tort.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, "README.md")
            _commit(repo)

            r = self._run_online_with_failing_gh(repo, base)
            self.assertEqual(r.returncode, 0,
                             "mode en ligne + SANS targets + gh en echec => rc=0 (rien a verifier)\n"
                             + r.stdout + r.stderr)


class TestOpenPrSourceDiscriminatesOnStatus(unittest.TestCase):
    """#15734 -- « une entree a `additions == 0` » ne veut pas dire « suppression ».

    Mesure du 2026-09-12, 54 PRs ouvertes / 101 entrees `.ipynb`, les deux API
    croisees (0 desaccord de compteur) : `modified` 70, `renamed` 27, `added` 4,
    `removed` **0**. La source n'avait donc jamais vu la seule chose que son
    filtre `additions > 0` pretendait ecarter.

    Severite honnete : **latente, nulle sur ce pool**. La seule entree vivante a
    `additions == 0` (#15729) porte un nom sans index, que `slot_of` ecartait
    deja -- l'ancien filtre et le nouveau rendent le meme verdict sur elle. Ce
    qui est faux est la REGLE, et la classe qu'elle rouvre est celle d'un
    `git mv` pur (`(0, 0)`) sur un `NN-N-Nom.ipynb` indexe, c'est-a-dire le
    premier commit d'une tranche de renumeration.

    La charge `gh pr list --json files` ne permet PAS de trancher -- c'est
    exactement pourquoi `removed` est un parametre, resolu par `status`
    ailleurs, et pourquoi son absence veut dire « reserver ».
    """

    SLOT = SERIES + "/04-2-Alpha.ipynb"

    def _claims(self, prs, removed):
        return csr.pr_claims(prs, removed).get(csr.slot_of(self.SLOT), [])

    def test_modification_that_only_deletes_lines_holds_the_slot(self):
        """La forme vivante dans le pool : #15729, `(0, 12)`, `status=modified`.

        Le nom de ce notebook ne porte pas d'index, donc l'impact du defaut est
        latent -- c'est la regle qui est fautive, et elle l'est pour tout
        `NN-N-Nom.ipynb` (cf docstring du module)."""
        prs = [{"number": 15729, "files": [
            {"path": self.SLOT, "additions": 0, "deletions": 12}]}]
        self.assertEqual(len(self._claims(prs, {15729: set()})), 1,
                         "retirer 12 lignes d'un notebook, c'est l'EDITER, pas "
                         "le supprimer : le slot reste tenu")

    def test_byte_identical_rename_holds_the_slot(self):
        """Le cas nomme par #15734 : `(0, 0)`. Aucune instance vivante, mais a
        couvert par la meme regle -- c'est la forme d'un `git mv` pur."""
        prs = [{"number": 1, "files": [
            {"path": self.SLOT, "additions": 0, "deletions": 0}]}]
        self.assertEqual(len(self._claims(prs, {1: set()})), 1)

    def test_unresolved_status_reserves_rather_than_releases(self):
        """Sens d'echec : cet organe est un preflight, sous-reserver en silence
        est son seul mode de panne non rattrapable."""
        prs = [{"number": 2, "files": [
            {"path": self.SLOT, "additions": 0, "deletions": 12}]}]
        self.assertEqual(len(self._claims(prs, None)), 1)
        self.assertEqual(len(self._claims(prs, {})), 1)
        self.assertEqual(len(self._claims(prs, {2: set()})), 1)

    def test_real_removal_releases(self):
        """Le seul cas ou le slot est REELLEMENT libere : `status=removed`."""
        prs = [{"number": 3, "files": [
            {"path": self.SLOT, "additions": 0, "deletions": 12}]}]
        self.assertEqual(self._claims(prs, {3: {self.SLOT}}), [])

    def test_written_entries_are_untouched_by_the_change(self):
        """Non-regression : les 100/101 entrees a `additions > 0` reservent
        exactement comme avant, `removed` vide ou non."""
        prs = [{"number": 4, "files": [
            {"path": self.SLOT, "additions": 8, "deletions": 2}]}]
        self.assertEqual(len(self._claims(prs, {4: set()})), 1)
        self.assertEqual(len(self._claims(prs, {})), 1)

    def test_ambiguous_set_is_exactly_the_zero_addition_notebooks(self):
        prs = [
            {"number": 1, "files": [{"path": self.SLOT, "additions": 0, "deletions": 1}]},
            {"number": 2, "files": [{"path": self.SLOT, "additions": 4, "deletions": 0}]},
            {"number": 3, "files": [{"path": "docs/x.md", "additions": 0, "deletions": 4}]},
            {"number": 4, "files": [{"path": self.SLOT, "additions": 0, "deletions": 4},
                                    {"path": self.SLOT, "additions": 2, "deletions": 0}]},
        ]
        self.assertEqual(csr.ambiguous_pr_numbers(prs), [1, 4],
                         "seules les PRs a entree .ipynb `additions == 0` exigent "
                         "une lecture de `status` ; un .md n'en est pas une, et "
                         "une PR ne compte qu'une fois")


class TestRemovalReaderContract(unittest.TestCase):
    """Le contrat du LECTEUR de `status`, epingle.

    Lecon de #15759 : un test qui devine la forme du producteur, ou qui la lui
    fournit a la main, passe vert par construction. Ici on epingle donc les
    arguments `gh` reellement passes ET le sens d'echec -- pas seulement la
    fonction de parsing.
    """

    def _patched(self, stdout, returncode=0):
        seen = {}

        class _Result:
            def __init__(self):
                self.stdout = stdout
                self.stderr = "boom" if returncode else ""
                self.returncode = returncode

        def fake(argv, **kwargs):
            seen["argv"] = list(argv)
            return _Result()

        status: dict = {}
        with mock.patch.object(csr.subprocess, "run", fake):
            removed = csr.load_removed_paths([15729], None, status)
        return removed, status, seen

    def test_reader_asks_the_files_endpoint_for_status_and_paginates(self):
        removed, _status, seen = self._patched("")
        argv = seen["argv"]
        joined = " ".join(argv)
        self.assertEqual(argv[0], "gh")
        self.assertEqual(argv[1], "api")
        self.assertIn("pulls/15729/files", argv[2])
        self.assertIn("--paginate", argv,
                      "un PR a plus de 100 fichiers doit rendre toutes ses pages")
        self.assertIn(".status", joined,
                      "le discriminant est `status` ; le lire est tout l'objet "
                      "de cette lecture")

    def test_reader_uses_the_repo_placeholder_when_no_repo_is_imposed(self):
        _removed, _status, seen = self._patched("")
        self.assertIn("{owner}/{repo}", seen["argv"][2],
                      "sans --repo explicite, `gh` doit resoudre le depot courant "
                      "comme le fait deja la source PRs")

    def test_only_removed_rows_are_collected(self):
        out = ("MyIA.AI.Notebooks/GenAI/Audio/04-1-Gone.ipynb\tremoved\n"
               "MyIA.AI.Notebooks/GenAI/Audio/04-2-Edited.ipynb\tmodified\n")
        removed, status, _seen = self._patched(out)
        self.assertEqual(removed, {15729: {
            "MyIA.AI.Notebooks/GenAI/Audio/04-1-Gone.ipynb"}})
        self.assertEqual(status["open_prs_removed"]["status"], "ok")
        self.assertEqual(status["open_prs_removed"]["removed"], 1)

    def test_a_failed_read_keeps_the_slots_reserved_and_says_so(self):
        removed, status, _seen = self._patched("", returncode=1)
        self.assertEqual(removed, {},
                         "aucune PR dans la carte => ses slots restent RESERVES")
        self.assertEqual(status["open_prs_removed"]["status"], "partial")
        self.assertEqual(status["open_prs_removed"]["failed"], [15729])

    def test_no_ambiguous_pr_costs_no_call(self):
        called = []

        def fake(argv, **kwargs):
            called.append(argv)
            raise AssertionError("aucun appel `gh` ne doit partir sans PR ambigue")

        status: dict = {}
        with mock.patch.object(csr.subprocess, "run", fake):
            removed = csr.load_removed_paths([], None, status)
        self.assertEqual(removed, {})
        self.assertEqual(called, [])
        self.assertEqual(status["open_prs_removed"]["status"], "not_needed")


_REPO_ROOT = _SCRIPT.parent.parent.parent


def _has_history(*shas: str) -> bool:
    """Le clone porte-t-il ces commits ? (les checkouts CI sont souvent superficiels)

    Un temoin d'historique absent se DIT -- `skipTest` -- plutot que de rendre un
    vert qui ne prouve rien : c'est la meme discipline que le garde lui-meme.
    """
    for sha in shas:
        r = subprocess.run(["git", "cat-file", "-e", sha + "^{commit}"],
                           cwd=str(_REPO_ROOT), capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        if r.returncode != 0:
            return False
    return True


class TestAccretionEndToEnd(unittest.TestCase):
    """Les trois constats d'accretion (#19144), de bout en bout par le CLI.

    Le contrat qui porte tout le reste : **advisory**. Aucun constat ne change le
    code retour -- un organe advisory qui rougit est un organe qu'on desactive,
    et c'est exactement ce que #16762 -> #16786 a mis deux iterations a montrer.
    """

    def test_depth_is_reported_while_the_exit_code_stays_zero(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/Search-03-Informed.ipynb",
                                     SERIES + "/Search-03f-Reparer.ipynb"])
            _write(repo, SERIES + "/Search-03g-Neuf.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0,
                             "un constat advisory ne rougit JAMAIS le garde\n"
                             + r.stdout + r.stderr)
            self.assertIn("DEPTH", r.stdout)

    def test_accretion_only_says_nothing_about_a_real_slot_conflict(self):
        """Le check-run dedie ne redit pas le verdict du garde bloquant."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _write(repo, SERIES + "/04-2-Beta.ipynb")
            _commit(repo)

            plain = _run(repo, base)
            self.assertEqual(plain.returncode, 1, plain.stdout + plain.stderr)

            only = _run(repo, base, "--accretion-only")
            self.assertEqual(only.returncode, 0,
                             "le mode advisory ne porte aucun verdict de slot\n"
                             + only.stdout + only.stderr)
            self.assertNotIn("CONFLIT DE SLOT", only.stdout)

    def test_accretion_only_is_honoured_in_json_too(self):
        """Le mode advisory ne porte aucun verdict -- y compris en sortie machine."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _write(repo, SERIES + "/04-2-Alpha.ipynb")
            _write(repo, SERIES + "/04-2-Beta.ipynb")
            _commit(repo)

            r = _run(repo, base, "--accretion-only", "--json")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual(json.loads(r.stdout)["conflicts"], 2,
                             "le conflit reste RAPPELE, il ne fait plus rougir")

    def test_a_declared_pending_table_fires_on_a_readme_only_revision(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [SERIES + "/Tweety-01-Setup-Python.ipynb"])
            _write(repo, SERIES + "/README.md", "# Serie\n")
            _commit(repo)

            table = Path(td) / "res.json"
            table.write_text(json.dumps({"reserved": [
                {"kind": "pending_table", "dir": SERIES, "note": "#16231"}]}),
                encoding="utf-8")
            r = _run(repo, base, reservations=str(table))
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("PENDING_TABLE", r.stdout)


class TestSelfTestTable(unittest.TestCase):
    """La table d'auto-controle est un GATE, pas une commande qu'on pense a lancer."""

    def test_self_test_passes(self):
        r = subprocess.run([sys.executable, str(_SCRIPT), "--self-test"],
                           capture_output=True, text=True, encoding="utf-8",
                           errors="replace")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("SUCCES", r.stdout)


# Temoins NOMMES par l'issue #19144, rejoues sur l'historique REEL du depot. Le
# SHA est celui du commit qui AJOUTE le carnet : la base est son parent, donc le
# temoin ne depend pas de l'etat courant de `main` (un `main` qui avance ne peut
# pas lui faire perdre son sens -- seulement un clone superficiel, qui se DIT).
_HISTORY_CASES = [
    ("520539d70f05a824bed946ec46d6ce5ae5aab1ce", "DEPTH",
     "GameTheory-06g-Simulation-Based-Program-Equilibria.ipynb"),
    ("44f7bb55f792e6998bc0db380a5e2734e7fe989a", "NO_BASE",
     "Search-12a-Composer-Regards.ipynb"),
    ("ad17a578365b68eafbda7aa8c374b28af9c1b940", "NO_BASE",
     "Search-13a-Traverser-Murs-Certifies.ipynb"),
]


class TestAccretionOnRealHistory(unittest.TestCase):
    """Les temoins du 04/10, rejoues : positifs nommes, negatifs nommes.

    Un jeu de cas ecrit a la main ne contient que les formes auxquelles on a
    pense ; ces cinq-la viennent du depot, pas de l'imagination du redacteur.
    """

    def _findings(self, sha):
        r = subprocess.run([sys.executable, str(_SCRIPT), "--offline", "--json",
                            "--base", sha + "^", "--head", sha],
                           cwd=str(_REPO_ROOT), capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        self.assertIn(r.returncode, (0, 1), r.stdout + r.stderr)
        return json.loads(r.stdout)["accretion"]

    def test_named_positive_controls(self):
        missing = [s for s, _, _ in _HISTORY_CASES if not _has_history(s)]
        if missing:
            self.skipTest("historique absent (clone superficiel ?) : %s" % missing)
        for sha, kind, name in _HISTORY_CASES:
            kinds = {f["kind"] for f in self._findings(sha) if f["path"].endswith(name)}
            self.assertIn(kind, kinds,
                          "le temoin %s devait sortir %s sur %s" % (sha[:10], kind, name))

    def test_the_csharp_twin_of_an_existing_python_notebook_is_not_an_accretion(self):
        sha = "35695217e99b1b9da9c7d5c265f2f848266dab07"
        if not _has_history(sha):
            self.skipTest("historique absent")
        self.assertEqual(self._findings(sha), [],
                         "un jumeau C# ajoute au slot de son Python n'est pas une accretion (§7)")

    def test_a_clean_reclassification_reports_nothing(self):
        sha = "34f95b718e42c2044770241fdce68b6cd1b0c3ae"
        if not _has_history(sha):
            self.skipTest("historique absent")
        self.assertEqual(self._findings(sha), [],
                         "le reclassement 42 -> 41b (#18986) est propre")


# ---------------------------------------------------------------- series alphabetiques (#21959)

Z3 = "MyIA.AI.Notebooks/SymbolicAI/SMT/Z3-API"
GT = "MyIA.AI.Notebooks/GameTheory"


class TestAlphabeticSeriesSlots(unittest.TestCase):
    """#21959 -- le verdict par PR voit enfin les series a prefixe alphabetique.

    Le chemin de verdict passait par `slot_of(index_key)`, qui ne produit
    d'index que pour un stem COMMENCANT PAR UN CHIFFRE : tout carnet de serie
    alphabetique (`Z3-19`, `GameTheory-04c`, `ICT-48`) sortait `no_slot`, et
    deux PRs qui revendiquaient le meme numero ne se voyaient qu'au conflit de
    merge (#20664 contre #20922, sur `Z3-19`).

    Les controles positifs reprennent les formes nommees dans l'issue ; les
    controles negatifs prouvent que la cle ne confond ni `3D-01`/`3D-02` (que
    `index_key` mettait sous `3d`) ni deux rendus du meme item.
    """

    def test_two_additions_sharing_a_series_number_are_flagged(self):
        """Controle positif de l'issue : `Z3-19` x2 dans la meme revision."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [Z3 + "/Z3-18-Ancien-Sujet-Python.ipynb"])
            _write(repo, Z3 + "/Z3-19-Machine-de-Goedel-Python.ipynb")
            _write(repo, Z3 + "/Z3-19-Optimization-Lexicographic-Python.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1,
                             "deux ajouts du meme numero de serie doivent rougir\n"
                             + r.stdout + r.stderr)
            self.assertEqual(r.stdout.count("duplicate_within_revision"), 2, r.stdout)

    def test_a_series_number_taken_on_base_reddens(self):
        """Controle positif : le numero est deja sur la base, sous un autre titre."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [Z3 + "/Z3-19-Optimization-Lexicographic-Python.ipynb"])
            _write(repo, Z3 + "/Z3-19-Machine-de-Goedel-Python.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)

    def test_a_series_number_reserved_by_an_open_pr_reddens(self):
        """Controle positif : la source `open_prs` voit les series aussi."""
        claims = csr.pr_claims([{"number": 20664, "files": [
            {"path": Z3 + "/Z3-19-Optimization-Lexicographic-Python.ipynb",
             "additions": 4, "deletions": 0}]}])
        self.assertTrue(claims, "la serie alphabetique doit tenir un slot")
        slot = csr._scan_slot(Z3 + "/Z3-19-Machine-de-Goedel-Python.ipynb")
        self.assertIn(slot, claims, "les deux notebooks visent le meme slot")

    def test_a_declared_series_reservation_reddens(self):
        """Controle positif de la table DECLAREE sur une serie : une entree qui
        nomme la position d'un carnet de serie doit le reserver.

        C'est le mode de panne mesure par la revue du 2026-10-22 : la cle de la
        table etait comparée par egalite stricte a la position analysee, dont
        la casse est celle du nom de fichier. Une entree qui ecrit la position
        autrement ne declarait RIEN, sans erreur -- une table de slots declares
        qui ne declare rien en silence.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [Z3 + "/Z3-18-Ancien-Sujet-Python.ipynb"])
            _commit(repo, "vide")
            cfg = repo / "reservations.test.json"
            cfg.write_text(json.dumps({"reserved": [
                {"dir": Z3, "index": "Z3-19", "holder": "lane X",
                 "note": "serie complete", "since": "2026-09-11"}]}), encoding="utf-8")

            r = _run(repo, base, "--target", Z3 + "/Z3-19-Machine-de-Goedel-Python.ipynb",
                     reservations=str(cfg))
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("declared_reserved", r.stdout)
            self.assertIn("lane X", r.stdout)

    def test_a_declared_series_reservation_ignores_the_case(self):
        """Le meme slot, ecrit autrement : la reservation tient quand meme.

        C'est la decision explicite (comparaison sans egard a la casse, des
        deux cotes) -- l'autre voie, une convention documentee, laissait le
        mode de panne muet intact.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [Z3 + "/Z3-18-Ancien-Sujet-Python.ipynb"])
            _commit(repo, "vide")
            cfg = repo / "reservations.test.json"
            cfg.write_text(json.dumps({"reserved": [
                {"dir": Z3.lower(), "index": "z3-19", "holder": "lane X",
                 "note": "serie complete", "since": "2026-09-11"}]}), encoding="utf-8")

            r = _run(repo, base, "--target", Z3 + "/Z3-19-Machine-de-Goedel-Python.ipynb",
                     reservations=str(cfg))
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("declared_reserved", r.stdout)
            self.assertIn("lane X", r.stdout)

    def test_an_accretion_letter_is_part_of_the_series_slot(self):
        """`GameTheory-04c` contre `GameTheory-04c` : meme position, sujets
        differents -- c'est le second controle positif de l'issue."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [GT + "/GameTheory-04b-Twins-Python.ipynb"])
            _write(repo, GT + "/GameTheory-04c-NashExistence-Python.ipynb")
            _write(repo, GT + "/GameTheory-04c-NashEquilibrium-Python.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertEqual(r.stdout.count("duplicate_within_revision"), 2, r.stdout)

    def test_two_different_series_numbers_stay_green(self):
        """Controle negatif : `Z3-19` et `Z3-20` sont deux positions."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [Z3 + "/Z3-19-Optimization-Lexicographic-Python.ipynb"])
            _write(repo, Z3 + "/Z3-20-Autre-Sujet-Python.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("free", r.stdout)

    def test_digit_leading_numbers_do_not_collide(self):
        """Controle negatif de l'issue : `3D-01` et `3D-02` sont DEUX
        positions -- `index_key` les confondait sous `3d`."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, ["MyIA.AI.Notebooks/GenAI/3D/3D-01-NeRF-From-Scratch.ipynb"])
            _write(repo, "MyIA.AI.Notebooks/GenAI/3D/3D-02-NeRF-Critic.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("free", r.stdout)

    def test_language_siblings_in_a_series_stay_green(self):
        """Controle negatif de l'issue : deux rendus du meme item restent non
        concurrents (le suffixe de langue seul differe)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [GT + "/GameTheory-04c-NashExistence-Python.ipynb"])
            _write(repo, GT + "/GameTheory-04c-NashExistence-CSharp.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("exempt_sibling", r.stdout)

    def test_a_series_target_is_no_longer_slotless(self):
        """La non-regression directe du defaut : la cible porte une position."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [Z3 + "/Z3-18-Ancien-Sujet-Python.ipynb"])
            _commit(repo, "vide")

            r = _run(repo, base, "--target", Z3 + "/Z3-19-Machine-de-Goedel-Python.ipynb")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn("sans slot", r.stdout)
            self.assertIn("Z3-19", r.stdout)

    def test_slot_of_keeps_its_historical_behaviour(self):
        """`slot_of` reste l'API historique : une serie alphabetique n'y porte
        AUCUN index. C'est ce que les autres gardes qui l'importent attendent."""
        self.assertIsNone(csr.slot_of("MGS-26-Equilibrium.ipynb"))
        self.assertEqual(csr.slot_of("04-2-Alpha.ipynb"), ("", "4.2"))


# ---------------------------------------------------------------- scan-main (#20774)

class ScanMainCollisionTests(unittest.TestCase):
    """Le balayage main detecte les numeros occupes par 2+ sujets differents
    dans une meme serie, en excluant les jumeaux (suffixe ou noyau en milieu
    de nom) et les sorties papermill. Les controles positifs utilisent des
    collisions documentees ; les controles negatifs verifient que la cle
    de slot distingue ce que `index_key` confond (3D-01 / 3D-02) et que
    `_same_item_scan` apparie les formes que `same_item` rate (compose
    `-Python_en`, kernel en milieu de nom).
    """

    def test_scan_slot_distinguishes_digit_leading_numbers(self):
        # 3D-01 et 3D-02 sont DEUX positions distinctes ; `index_key` les
        # confond sous `3d`, le scan les separe.
        a = "MyIA.AI.Notebooks/GenAI/3D/3D-01-NeRF-From-Scratch.ipynb"
        b = "MyIA.AI.Notebooks/GenAI/3D/3D-02-NeRF-Critic.ipynb"
        self.assertNotEqual(csr._scan_slot(a), csr._scan_slot(b),
                            "3D-01 et 3D-02 ne peuvent pas bucketer ensemble")

    def test_scan_slot_handles_series_leading_files(self):
        # ICT-48 et ICT-49 sont deux positions distinctes ; `index_key`
        # rendait None sur les deux avant le fix.
        a = "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-48-Onset9B-Aggregate-Python.ipynb"
        b = "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-49-Other-Topic.ipynb"
        sa = csr._scan_slot(a)
        sb = csr._scan_slot(b)
        self.assertIsNotNone(sa, "ICT-48 doit produire un slot")
        self.assertIsNotNone(sb, "ICT-49 doit produire un slot")
        self.assertNotEqual(sa, sb)

    def test_scan_slot_collapses_accented_letter(self):
        # SL-12b (avec lettre d'accretion 'b') produit un slot qui inclut
        # la lettre : SL-12b, pas SL-12.
        a = "MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning/SL-12b-PavlovDLS-Reproduction-Python.ipynb"
        slot = csr._scan_slot(a)
        self.assertEqual(slot, ("MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning", "SL-12b"))

    def test_same_item_scan_matches_compound_lang_suffix(self):
        # FT-01-...-Python et FT-01-...-Python_en sont le MEME item ;
        # `same_item` (canon) rate le compose, `_same_item_scan` le couvre.
        a = "MyIA.AI.Notebooks/GenAI/FineTuning/FT-01-Introduction-FineTuning-Python.ipynb"
        b = "MyIA.AI.Notebooks/GenAI/FineTuning/FT-01-Introduction-FineTuning-Python_en.ipynb"
        self.assertFalse(csr.same_item(a, b),
                         "le canon `same_item` rate le compose `-Python_en` (limitation connue)")
        self.assertTrue(csr._same_item_scan(a, b),
                        "_same_item_scan doit reconnaitre le compose")

    def test_same_item_scan_matches_kernel_in_middle(self):
        # SW-10-RDFStar-CSharp et SW-10-RDFStar-Python : le kernel
        # (`CSharp` / `Python`) est en milieu de nom, pas en suffixe.
        a = "MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-10-RDFStar-CSharp.ipynb"
        b = "MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-10-RDFStar-Python.ipynb"
        self.assertTrue(csr._same_item_scan(a, b),
                        "le kernel en milieu de nom doit etre neutralise")

    def test_same_item_scan_does_not_match_different_topics(self):
        # App-14-ConnectFour-Adversarial-Python et App-14-ConnectFour-CSharp :
        # `Adversarial` n'est PAS un token noyau, le strip ne le touche
        # pas, et la collision reste un vrai conflit de sujet.
        a = "MyIA.AI.Notebooks/Search/Applications/Search/App-14-ConnectFour-Adversarial-Python.ipynb"
        b = "MyIA.AI.Notebooks/Search/Applications/Search/App-14-ConnectFour-CSharp.ipynb"
        self.assertFalse(csr._same_item_scan(a, b),
                         "deux sujets differents ne sont PAS un jumeau")

    def test_same_item_scan_matches_renamed_app14_pair(self):
        # #12933 : apres renommage du jumeau C# en -Adversarial-CSharp,
        # le stem (suffixe -CSharp strippe) devient identique au Python :
        # la paire est reconnue jumeau, pas collision de slot.
        a = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-14-ConnectFour-Adversarial-Python.ipynb"
        b = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-14-ConnectFour-Adversarial-CSharp.ipynb"
        self.assertTrue(csr._same_item_scan(a, b),
                        "la paire renommee doit etre reconnue comme jumeau")

    def test_same_item_scan_matches_renamed_app12_pair(self):
        # #12933 : App-12c -> App-12-ConnectFour-CSharp, meme slot 12b
        # que le jumeau Python : paire reconnue, pas collision.
        a = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-12-ConnectFour.ipynb"
        b = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques/App-12-ConnectFour-CSharp.ipynb"
        self.assertTrue(csr._same_item_scan(a, b),
                        "la paire renommee doit etre reconnue comme jumeau")

    # Les deux collisions documentees se rejouent sur un arbre FIGE, pas
    # sur `origin/main` : une collision connue est faite pour etre reparee,
    # et un test qui exige qu'elle reste sur `main` rougit le jour ou elle
    # l'est (#27434 : ICT-48 reparee par #26757, `main` rouge, tous les
    # merges retenus). Le contrat teste reste le meme : sur un arbre de
    # cette forme, le balayage DOIT remonter la collision.
    _ICT_DIR = "MyIA.AI.Notebooks/IIT/ICT-Series"
    _SL_DIR = "MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning"
    _FROZEN_TREE = "\n".join([
        # Etat de `main` avant #26757 : deux sujets au slot ICT-48.
        _ICT_DIR + "/ICT-47-PainAxisDistillation-Python.ipynb",
        _ICT_DIR + "/ICT-48-Onset9B-Aggregate-Python.ipynb",
        _ICT_DIR + "/ICT-48-WolframClasses-ThermoSignature-Python.ipynb",
        # SL-12b : deux sujets, plus la sortie papermill de l'un d'eux.
        _SL_DIR + "/SL-12b-PavlovDLS-Reproduction-output-Python.ipynb",
        _SL_DIR + "/SL-12b-PavlovDLS-Reproduction-Python.ipynb",
        _SL_DIR + "/SL-12b-SpectralLogicSynthesis-Python.ipynb",
        # Un jumeau de noyau : meme item, jamais une collision.
        "MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-10-RDFStar-CSharp.ipynb",
        "MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/SW-10-RDFStar-Python.ipynb",
    ]) + "\n"

    def _scan_frozen_tree(self):
        seen = []

        def fake_git(args):
            seen.append(list(args))
            return self._FROZEN_TREE

        with mock.patch.object(csr, "_git", fake_git):
            collisions = csr.scan_main_collisions("frozen-tree")
        self.assertEqual(seen, [["ls-tree", "-r", "--name-only", "frozen-tree"]])
        return collisions

    def test_scan_main_finds_known_collision_ict48(self):
        # ICT-48 est la collision documentee de la tranche 1. Si le
        # balayage la manque, la garde regresse.
        collisions = self._scan_frozen_tree()
        ict48 = [c for c in collisions
                 if c["slot"] == "ICT-48"
                 and c["dir"].endswith("IIT/ICT-Series")]
        self.assertEqual(len(ict48), 1, "ICT-48 doit remonter comme collision documentee")
        self.assertEqual(ict48[0]["paths"], [
            self._ICT_DIR + "/ICT-48-Onset9B-Aggregate-Python.ipynb",
            self._ICT_DIR + "/ICT-48-WolframClasses-ThermoSignature-Python.ipynb",
        ])

    def test_scan_main_finds_known_collision_sl12b(self):
        # SL-12b : PavlovDLS-Reproduction vs SpectralLogicSynthesis. La
        # sortie papermill du premier n'est pas un occupant du slot.
        collisions = self._scan_frozen_tree()
        sl12b = [c for c in collisions
                 if c["slot"] == "SL-12b"
                 and c["dir"].endswith("SymbolicAI/SymbolicLearning")]
        self.assertEqual(len(sl12b), 1, "SL-12b doit remonter comme collision documentee")
        self.assertEqual(sl12b[0]["paths"], [
            self._SL_DIR + "/SL-12b-PavlovDLS-Reproduction-Python.ipynb",
            self._SL_DIR + "/SL-12b-SpectralLogicSynthesis-Python.ipynb",
        ])

    def test_scan_frozen_tree_reports_only_real_collisions(self):
        # Le jumeau de noyau (SW-10 CSharp / Python) et le carnet seul a
        # son slot (ICT-47) ne remontent pas : deux constats, pas plus.
        collisions = self._scan_frozen_tree()
        self.assertEqual(sorted(c["slot"] for c in collisions), ["ICT-48", "SL-12b"])

    def test_scan_main_filters_papermill_outputs(self):
        # Aucune collision ne peut etre uniquement des sorties papermill
        # (`-output.ipynb` ou `_output.ipynb`) : le filtre du scan les
        # elimine avant le bucket.
        try:
            collisions = csr.scan_main_collisions("origin/main")
        except RuntimeError:
            self.skipTest("origin/main indisponible")
        for c in collisions:
            output_only = all(
                p.lower().endswith("-output.ipynb") or p.lower().endswith("_output.ipynb")
                for p in c["paths"]
            )
            self.assertFalse(output_only,
                             "collision %s ne peut pas etre uniquement des sorties papermill"
                             % c["slot"])

    def test_scan_main_returns_json_serializable(self):
        # La sortie machine passe par `json.dumps` ; les structures
        # doivent etre serialisables sans aide.
        try:
            collisions = csr.scan_main_collisions("origin/main")
        except RuntimeError:
            self.skipTest("origin/main indisponible")
        payload = {"ref": "origin/main", "count": len(collisions), "collisions": collisions}
        encoded = json.dumps(payload, ensure_ascii=False)
        decoded = json.loads(encoded)
        self.assertEqual(decoded["count"], len(collisions))
        for c in decoded["collisions"]:
            self.assertIn("kind", c)
            self.assertIn("dir", c)
            self.assertIn("slot", c)
            self.assertIn("paths", c)
            self.assertIn("ref", c)


class TestSquashArtifact(unittest.TestCase):
    """Fix (a) : un « ajout » byte-identique a la base est un artefact de squash.

    Mesure fondatrice : #25027 -- branche empilee sur #25025 deja squash-mergee.
    `added_notebooks` calcule depuis le merge-base, donc `Chaines-04` remontait
    comme « ajout » alors que son blob exact vit deja sur origin/main : le garde
    refusait une PR qui ne prend aucun numero, et bloquait toute la pile.
    """

    SAME = SERIES + "/04-2-Alpha.ipynb"

    def _stacked_repo(self, repo: Path, diverge: bool) -> None:
        """Base A ; branche topic ajoute 04-2 ; mainline pose le meme fichier
        par un commit DISTINCT (squash de la mere) puis avance.

        merge-base(mainline, topic) == A : le diff mainline...topic voit donc
        04-2 comme un AJOUT alors qu'il vit aussi sur mainline. `diverge=True`
        pose un contenu DIFFERENT sur mainline (temoin negatif : reecriture).
        """
        root = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
        _git(repo, "checkout", "-qb", "topic", root)
        _write(repo, self.SAME)                      # contenu C1 sur topic
        _commit(repo, "topic ajoute 04-2")
        _git(repo, "checkout", "-qb", "mainline", root)
        if diverge:
            _write(repo, self.SAME, json.dumps(      # contenu C2 != C1
                {"cells": [], "metadata": {"autre": True},
                 "nbformat": 4, "nbformat_minor": 5}, indent=1) + "\n")
        else:
            _write(repo, self.SAME)                  # C1 aussi : blob identique
        _commit(repo, "squash de la mere : pose 04-2 sur main")
        _write(repo, "README.md", "# avance de mainline\n")
        _commit(repo, "mainline avance")
        _git(repo, "checkout", "-q", "topic")

    def test_stacked_branch_with_identical_blob_is_an_artifact(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._stacked_repo(repo, diverge=False)

            r = _run(repo, "mainline")
            self.assertEqual(r.returncode, 0,
                             "un ajout byte-identique a la base ne prend aucun slot\n"
                             + r.stdout + r.stderr)
            self.assertIn("1 artefact(s) de squash ecarte(s)", r.stdout, r.stdout)
            self.assertNotIn("taken_on_base", r.stdout)

    def test_artifact_is_reported_in_json(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._stacked_repo(repo, diverge=False)

            r = _run(repo, "mainline", "--json")
            doc = json.loads(r.stdout)
            self.assertEqual(doc["sources"]["revision"]["added"], 1)
            self.assertEqual(doc["sources"]["revision"]["squash_artifacts"], 1)
            self.assertEqual(doc["targets_examined"], 0,
                             "l'artefact ne doit plus etre une cible examinee")
            self.assertEqual(doc["conflicts"], 0)

    def test_same_path_with_different_content_still_taken_on_base(self):
        """Temoin negatif du dispatch : meme chemin, contenu DIFFERENT = reecriture."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            self._stacked_repo(repo, diverge=True)

            r = _run(repo, "mainline")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)
            self.assertNotIn("artefact(s) de squash", r.stdout)

    def test_target_mode_keeps_exact_name_on_base_taken(self):
        """Le mode --target n'est pas touche : viser le nom exact d'un fichier
        de la base reste une prise, meme byte-identique (preflight avant edition)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            root = _init_repo(repo, [SERIES + "/04-1-Previous.ipynb"])
            _commit(repo, "rev vide")      # HEAD n'apporte rien
            r = _run(repo, root, "--target", SERIES + "/04-1-Previous.ipynb")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)


class TestOpenPrAgeRule(unittest.TestCase):
    """Fix (b) : une PR ouverte ne reserve un numero que contre une PR plus jeune.

    Mesure fondatrice : #26585 (ouverte le 14/11, approuvee) et #26710 (ouverte
    le 15/11) revendiquaient toutes deux `02-Advanced/02-11` -- chaque examen
    voyait l'autre comme occupant, aucune ne pouvait merger. Cle d'anciennete :
    le NUMERO de PR (allocation sequentielle a la creation = ordre d'ouverture).
    """

    SLOT = "MyIA.AI.Notebooks/ML/02-Advanced/02-11-Comparaisons-Python.ipynb"
    OCC = "MyIA.AI.Notebooks/ML/02-Advanced/02-11-Autre-Sujet-Python.ipynb"

    def _claims(self, prs, examined):
        slot = csr._scan_slot(self.SLOT)
        self.assertIsNotNone(slot, "le temoin doit porter un slot lisible")
        return csr.pr_claims(prs, None, examined_pr=examined).get(slot, [])

    @staticmethod
    def _pr(num, path, additions=10, deletions=0):
        return {"number": num, "files": [
            {"path": path, "additions": additions, "deletions": deletions}]}

    def test_younger_claimant_does_not_block_the_older_pr(self):
        """Examiner l'ainnee (#26585) : la plus jeune (#26710) ne reserve pas."""
        claims = self._claims([self._pr(26710, self.OCC)], 26585)
        self.assertEqual(claims, [],
                         "#26710 est plus jeune que #26585 : elle ne bloque pas l'ainnee")

    def test_older_claimant_still_blocks_the_younger_pr(self):
        """Examiner la plus jeune (#26710) : l'ainnee (#26585) garde la main."""
        claims = self._claims([self._pr(26585, self.OCC)], 26710)
        self.assertEqual(len(claims), 1,
                         "#26585 est plus ancienne : la plus jeune cede")

    def test_without_examined_pr_every_claimant_reserves(self):
        """Sans reference d'age (preflight hors PR), tout claimant reserve."""
        claims = self._claims([self._pr(26710, self.OCC)], None)
        self.assertEqual(len(claims), 1)

    def test_examined_pr_never_reserves_against_itself(self):
        """L'egalite est l'examinee elle-meme : jamais d'auto-blocage."""
        claims = self._claims([self._pr(26585, self.OCC)], 26585)
        self.assertEqual(claims, [])

    def test_malformed_number_stays_fail_closed(self):
        """Un claimant sans numero lisible ne saute pas la regle : il reserve."""
        claims = self._claims([{"files": [
            {"path": self.OCC, "additions": 10, "deletions": 0}]}], 26585)
        self.assertEqual(len(claims), 1,
                         "numero illisible = pas d'age connu = reserve (fail-closed)")


# ------------------------------------------- collision preexistante de la base (#27576)

APP = "MyIA.AI.Notebooks/Search/Part3-Cas-pratiques"
SL = "MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning"


class TestPreexistingBaseCollision(unittest.TestCase):
    """#27576 -- le jumeau d'un item deja assis ne HERITE pas la collision.

    Mesure fondatrice : #26603 ajoute le jumeau C# de
    `App-02-GraphColoring-Statistical-Validity-Python.ipynb` (deja sur main)
    et se voyait imputer `App-02-GraphColoring-CSharp` / `-Python`, occupants
    d'AUTRES sujets du meme slot -- une double occupation LIVREE sur main,
    AVANT la PR. Idem #26617 sur SL-12b (`SL-12b-PavlovDLS-Reproduction-Python`).
    Le passeur `merge_ready` ecartait deux PRs approuvees en
    `slot-collision-on-merge:taken_on_base`.

    Le contrat : quand le jumeau de la cible siege deja dans le slot sur la
    base, les autres occupants de la base forment une collision PREEXISTANTE
    -- etat distinct `preexisting_on_base`, NON bloquant, imprime avec ses
    chemins. Les autres sources restent bloquantes, et un item NEUF sur un
    slot occupe reste `taken_on_base`.
    """

    def test_app02_twin_joins_its_sibling_without_inheriting_the_collision(self):
        """Cas reel #26603 : jumeau C# d'un item assis, deux autres sujets herites."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [
                APP + "/App-02-GraphColoring-Statistical-Validity-Python.ipynb",
                APP + "/App-02-GraphColoring-CSharp.ipynb",
                APP + "/App-02-GraphColoring-Python.ipynb",
            ])
            _write(repo, APP + "/App-02-GraphColoring-Statistical-Validity-CSharp.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0,
                             "une PR de jumeau n'herite pas la collision preexistante\n"
                             + r.stdout + r.stderr)
            self.assertIn("preexisting_on_base", r.stdout)
            # Signalement : la collision heritee est imprimee AVEC ses chemins.
            self.assertIn("App-02-GraphColoring-CSharp.ipynb", r.stdout)
            self.assertIn("App-02-GraphColoring-Python.ipynb", r.stdout)
            self.assertNotIn("TAKEN_ON_BASE", r.stdout)

    def test_sl12b_twin_joins_its_sibling_without_inheriting_the_collision(self):
        """Cas reel #26617 : jumeau C# de SL-12b-SpectralLogicSynthesis, PavlovDLS herite."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [
                SL + "/SL-12b-PavlovDLS-Reproduction-Python.ipynb",
                SL + "/SL-12b-PavlovDLS-Reproduction-output-Python.ipynb",
                SL + "/SL-12b-SpectralLogicSynthesis.ipynb",
            ])
            _write(repo, SL + "/SL-12b-SpectralLogicSynthesis-CSharp.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0,
                             "une PR de jumeau n'herite pas la collision preexistante\n"
                             + r.stdout + r.stderr)
            self.assertIn("preexisting_on_base", r.stdout)
            self.assertIn("SL-12b-PavlovDLS-Reproduction-Python.ipynb", r.stdout)
            self.assertNotIn("TAKEN_ON_BASE", r.stdout)

    def test_new_item_on_an_occupied_slot_stays_taken_on_base(self):
        """Temoin negatif : sans jumeau dans la base, la collision est imputee.

        C'est exactement la forme du controle positif historique
        (`test_addition_on_a_slot_taken_on_base_reddens`), rejoue sur la
        forme App-02 : le slot porte d'autres sujets, la cible n'y a AUCUN
        jumeau -- l'etat doit rester `taken_on_base` et rougir."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [
                APP + "/App-02-GraphColoring-CSharp.ipynb",
                APP + "/App-02-GraphColoring-Python.ipynb",
            ])
            _write(repo, APP + "/App-02-NouveauSujet-CSharp.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)
            self.assertNotIn("preexisting_on_base", r.stdout)

    def test_twin_of_base_item_with_open_pr_claim_stays_blocking(self):
        """Temoin negatif : une PR OUVERTE sur le slot reste bloquante, jumeau ou pas.

        Le jumeau Python siege deja sur la base (condition #27576 remplie),
        mais une PR ouverte ecrit un autre sujet du slot : le conflit
        `reserved_by_open_pr` doit tenir -- le statut non bloquant ne vaut
        que pour les occupants de la BASE."""
        target = APP + "/App-02-GraphColoring-Statistical-Validity-CSharp.ipynb"
        twin = APP + "/App-02-GraphColoring-Statistical-Validity-Python.ipynb"
        other = APP + "/App-02-GraphColoring-CSharp.ipynb"
        claims = csr.pr_claims([{"number": 27000, "files": [
            {"path": other, "additions": 8, "deletions": 0}]}])
        occ = csr.merge(csr.group_by_slot([twin], csr.SOURCE_BASE), claims)

        v = csr.verdict_for(target, occ, set())
        self.assertEqual(v["verdict"], "conflict")
        self.assertEqual(v["state"], "reserved_by_open_pr")
        # merge_ready nomme la cause par conflicts[0] : ce doit etre le
        # bloquant, jamais le rappel informatif.
        self.assertEqual(v["conflicts"][0]["state"], "reserved_by_open_pr")

    def test_preexisting_state_is_carried_in_json_without_conflict_count(self):
        """Le payload machine : etat distinct present, compteur de conflits a zero.

        merge_ready ecarte sur `verdict == "conflict"` et nomme par
        `conflicts[0]["state"]` : la collision heritee ne doit alimenter ni
        l'un ni l'autre, tout en restant lisible dans `verdicts`."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [
                APP + "/App-02-GraphColoring-Statistical-Validity-Python.ipynb",
                APP + "/App-02-GraphColoring-CSharp.ipynb",
            ])
            _write(repo, APP + "/App-02-GraphColoring-Statistical-Validity-CSharp.ipynb")
            _commit(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["conflicts"], 0)
            self.assertEqual(doc["states"].get("preexisting_on_base"), 1)
            self.assertEqual(doc["verdicts"][0]["verdict"], "ok")
            self.assertEqual(doc["verdicts"][0]["state"], "preexisting_on_base")
            self.assertEqual(
                len(doc["verdicts"][0]["conflicts"]), 1,
                "la collision heritee reste rappelee avec ses chemins")


class TestPapermillOutputIsNotAnItem(unittest.TestCase):
    """#28410 : la sortie papermill ne prend aucun slot en mode revision.

    Cas reel : la PR #28392 renomme `SL-12b-PavlovDLS-Reproduction.ipynb` en
    `SL-12c-PavlovDLS-Reproduction.ipynb` ET sa sortie `-output.ipynb` avec
    lui. En mode revision, `added_notebooks()` retenait les DEUX ajouts, et
    `_scan_slot()` leur donnait la meme cle (`SL-12c`) : le carnet et sa
    propre sortie se signalaient l'un l'autre en `duplicate_within_revision`,
    et la porte de merge retenait une PR qui ne prend aucun numero.

    Le filtre `_is_source_ipynb` existe deja pour le balayage `--scan-main` ;
    il est ici applique au mode revision (cibles, occupants, base). Une seule
    definition d'item : un carnet source.
    """

    DIR = "MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning"
    OLD = DIR + "/SL-12b-PavlovDLS-Reproduction.ipynb"
    OLD_OUT = DIR + "/SL-12b-PavlovDLS-Reproduction-output.ipynb"
    NEW = DIR + "/SL-12c-PavlovDLS-Reproduction.ipynb"
    NEW_OUT = DIR + "/SL-12c-PavlovDLS-Reproduction-output.ipynb"

    def _moved_repo(self, repo: Path) -> str:
        base = _init_repo(repo, [self.OLD, self.OLD_OUT])
        _git(repo, "mv", self.OLD, self.NEW)
        _git(repo, "mv", self.OLD_OUT, self.NEW_OUT)
        _commit(repo, "renomme le carnet et sa sortie papermill")
        return base

    def test_rename_of_notebook_and_its_output_is_green(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._moved_repo(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertNotIn("duplicate_within_revision", r.stdout)

    def test_output_is_not_examined_as_a_target(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._moved_repo(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["targets_examined"], 1,
                             "seule la SOURCE est une cible : %s" % r.stdout)
            self.assertEqual(doc["conflicts"], 0, r.stdout)
            examined = [v.get("target") or v.get("path")
                        for v in doc.get("verdicts", [])]
            self.assertNotIn(self.NEW_OUT, examined, r.stdout)

    def test_output_alone_is_not_a_target(self):
        """Un `-output.ipynb` ajoute seul ne prend aucun slot non plus."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [self.OLD])
            _write(repo, self.NEW_OUT)
            _commit(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["targets_examined"], 0, r.stdout)
            self.assertEqual(doc["conflicts"], 0, r.stdout)

    def test_output_with_kernel_suffix_is_not_a_target(self):
        """`-output-Python.ipynb` (sweep de nomenclature) reste une sortie.

        Variante reprise de #27309 : la marque `-output` n'est plus terminale
        quand un suffixe de noyau la suit. Le mode revision doit l'ecarter
        comme le balayage `--scan-main`, sans quoi la definition unique de
        l'item ne tient plus.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [self.OLD])
            _write(repo, self.DIR + "/SL-12c-PavlovDLS-Reproduction-output-Python.ipynb")
            _commit(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["targets_examined"], 0, r.stdout)
            self.assertEqual(doc["conflicts"], 0, r.stdout)

    def test_source_is_still_a_target(self):
        """Temoin negatif du dispatch : le SOURCE garde toute sa vigilance.

        Deux sources distinctes du meme slot (pas deux rendus du meme item)
        doivent toujours rougir : le filtre porte sur la NATURE du fichier,
        pas sur le slot.
        """
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [self.OLD])
            _write(repo, self.NEW)
            _write(repo, self.DIR + "/SL-12c-Other.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1,
                             "deux sources du meme slot doivent toujours rougir\n"
                             + r.stdout + r.stderr)
            self.assertIn("duplicate_within_revision", r.stdout)


# ------------------------------------------- series a numerotation sur deux niveaux

AUD = "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced"


class TestTwoLevelSeriesSlots(unittest.TestCase):
    """Le quatrieme faux refus : `Audio-02-N-...` etait lu comme le slot `Audio-02`.

    Mesure fondatrice : #29328 (02/12/2026), huit renommages de titre dans
    `Audio/02-Advanced`, aucun numero deplace -- retenue en
    `duplicate_within_revision` par `merge_ready` (etape 5bis.bis,
    `slot-collision-on-merge`). La cle `_scan_slot` rangeait les ONZE carnets
    `Audio-02-N-...-Python` de la categorie sous une seule position
    `Audio-02` : chaque paire d'indices distincts etait un « doublon », et
    `--scan-main` declarait cinq collisions Audio sur `main` sans indice
    dedouble.

    La lecture attendue est celle du canon (`naming_canon`) : le numero de
    serie est la categorie, l'index qui le suit est la position du carnet
    (`Audio-04-1-...` = « index a deux niveaux (categorie.item) »). Les
    controles positifs prouvent que la vigie reste armee sur la position :
    deux sujets au meme indice, un item neuf pose sur l'indice d'un carnet
    deja livre, une reservation ouverte ou declaree.
    """

    def _nb(self, stem: str) -> str:
        """Un carnet dont le contenu depend du nom : deux fichiers ne sont
        jamais byte-identiques, donc Git apparie chaque renommage a son
        propre ancien chemin."""
        return json.dumps({"cells": [], "metadata": {"tag": stem},
                           "nbformat": 4, "nbformat_minor": 5}, indent=1) + "\n"

    # Les huit renommages de #29328, puis ce que la PR laissait sur place.
    _RENAMES = (
        ("Audio-02-1-Chatterbox-TTS-Python",
         "Audio-02-1-TTS-Expressif-Controle-Emotion-Python"),
        ("Audio-02-7-YuE2-Song-Generation-Python",
         "Audio-02-7-Generation-Chanson-Complete-Python"),
        ("Audio-02-9-AceStep-Music-Generation-Python",
         "Audio-02-9-Text-to-Song-Multilingue-Python"),
        ("Audio-02-10-Effets-Sonores-AudioLDM2-Python",
         "Audio-02-10-Effets-Sonores-Diffusion-Latente-Python"),
        ("Audio-02-12-SVS-Singing-Voice-RVC-Python",
         "Audio-02-12-Conversion-Voix-Chantee-Python"),
        ("Audio-02-13-Audio-LLM-Omni-Modal-Qwen2Audio-Python",
         "Audio-02-13-Dialogue-Audio-LLM-Python"),
        ("Audio-02-14-Transcription-Audio-Qwen3-Python",
         "Audio-02-14-Transcription-Audio-ASR-Python"),
        ("Audio-02-15-Omni-Modal-Qwen3-Python",
         "Audio-02-15-Comprehension-Audio-Omni-Modale-Python"),
    )
    _UNTOUCHED = (
        "Audio-02-5-Multi-Model-TTS-Gateway-Python",
        "Audio-02-6-MIDI-Generation-Python",
        "Audio-02-11-Text-to-Audio-Bruitages-Python",
        "02-2-XTTS-Voice-Cloning", "02-3-MusicGen-Generation",
        "02-4-Demucs-Source-Separation", "02-8-Expressive-TTS",
    )

    def _replay_29328(self, repo: Path) -> str:
        """L'etat de `main`, puis les huit renommages de la PR ; rend la base."""
        stems = [old for old, _ in self._RENAMES] + list(self._UNTOUCHED)
        _init_repo(repo, [AUD + "/" + stems[0] + ".ipynb"])
        for stem in stems:
            _write(repo, AUD + "/" + stem + ".ipynb", self._nb(stem))
        _commit(repo, "etat de main")
        base = _git(repo, "rev-parse", "HEAD").strip()
        for old, new in self._RENAMES:
            _git(repo, "mv", AUD + "/" + old + ".ipynb", AUD + "/" + new + ".ipynb")
        _commit(repo, "huit renommages de titre")
        return base

    def test_scan_slot_reads_the_index_as_the_position(self):
        self.assertEqual(
            csr._scan_slot(AUD + "/Audio-02-1-TTS-Expressif-Python.ipynb"), (AUD, "2.1"))
        self.assertEqual(
            csr._scan_slot(AUD + "/Audio-02-15-Comprehension-Audio-Python.ipynb"),
            (AUD, "2.15"))
        self.assertNotEqual(
            csr._scan_slot(AUD + "/Audio-02-1-A-Python.ipynb"),
            csr._scan_slot(AUD + "/Audio-02-10-B-Python.ipynb"))

    def test_the_series_prefix_does_not_move_a_notebook(self):
        """`02-1-X` et `Audio-02-1-X-Python` designent la meme position."""
        self.assertEqual(csr._scan_slot(AUD + "/02-1-X.ipynb"),
                         csr._scan_slot(AUD + "/Audio-02-1-X-Python.ipynb"))

    def test_single_level_series_keep_their_reading(self):
        """Non-regression : une serie a un seul niveau garde `<series>-<number>`."""
        sl = "MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning"
        ict = "MyIA.AI.Notebooks/IIT/ICT-Series"
        self.assertEqual(
            csr._scan_slot(sl + "/SL-12b-PavlovDLS-Reproduction-Python.ipynb"),
            (sl, "SL-12b"))
        self.assertEqual(
            csr._scan_slot(Z3 + "/Z3-19-Machine-de-Goedel-Python.ipynb"), (Z3, "Z3-19"))
        self.assertEqual(
            csr._scan_slot(ict + "/ICT-48-Onset9B-Aggregate-Python.ipynb"),
            (ict, "ICT-48"))
        self.assertEqual(
            csr._scan_slot(GT + "/GameTheory-04c-NashExistence-Python.ipynb"),
            (GT, "GameTheory-04c"))

    def test_an_accretion_letter_at_the_second_level_is_part_of_the_position(self):
        self.assertEqual(csr._scan_slot(AUD + "/Audio-02-16a-Variante-Python.ipynb"),
                         (AUD, "2.16a"))
        self.assertNotEqual(
            csr._scan_slot(AUD + "/Audio-02-16a-Variante-Python.ipynb"),
            csr._scan_slot(AUD + "/Audio-02-16-Sujet-Python.ipynb"))

    def test_the_29328_renames_do_not_collide_with_each_other(self):
        """Le defaut rejoue : huit indices distincts ne sont pas un doublon."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = self._replay_29328(repo)

            # Controle de la condition : sans renommages detectes, le test ne
            # reproduirait plus le cas et passerait au vert a vide.
            status = _git(repo, "diff", "--name-status", "%s...HEAD" % base)
            self.assertEqual(sum(1 for line in status.splitlines()
                                 if line.startswith("R")), len(self._RENAMES),
                             "Git doit classer les huit changements en renommages : %r"
                             % status)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 0,
                             "huit indices distincts ne sont pas un doublon\n"
                             + r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["targets_examined"], len(self._RENAMES), r.stdout)
            self.assertEqual(doc["states"], {"free": len(self._RENAMES)}, r.stdout)
            self.assertEqual(doc["conflicts"], 0, r.stdout)

    def test_two_subjects_of_one_category_at_the_same_index_redden(self):
        """Controle positif : l'indice est deja pris sur la base."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [AUD + "/Audio-02-1-Sujet-A-Python.ipynb"])
            _write(repo, AUD + "/Audio-02-1-Sujet-B-Python.ipynb")
            _commit(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["states"], {"taken_on_base": 1}, r.stdout)

    def test_a_new_item_at_the_index_of_an_unprefixed_notebook_reddens(self):
        """Controle positif : le prefixe de serie ne fabrique pas un numero neuf."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            held = AUD + "/02-3-MusicGen-Generation.ipynb"
            base = _init_repo(repo, [held])
            _write(repo, AUD + "/Audio-02-3-Autre-Sujet-Python.ipynb")
            _commit(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            doc = json.loads(r.stdout)
            self.assertEqual(doc["states"], {"taken_on_base": 1}, r.stdout)
            self.assertEqual(doc["verdicts"][0]["conflicts"][0]["path"], held, r.stdout)

    def test_two_additions_at_the_same_index_redden(self):
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [AUD + "/Audio-02-2-Sujet-C-Python.ipynb"])
            _write(repo, AUD + "/Audio-02-1-Sujet-A-Python.ipynb")
            _write(repo, AUD + "/Audio-02-1-Sujet-B-Python.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1,
                             "deux ajouts du meme indice doivent rougir\n"
                             + r.stdout + r.stderr)
            self.assertEqual(r.stdout.count("duplicate_within_revision"), 2, r.stdout)

    def test_posing_the_series_prefix_does_not_move_a_notebook(self):
        """#28434 : poser le prefixe de serie sur un carnet deja livre n'est
        pas une prise de numero."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            old = AUD + "/02-2-XTTS-Voice-Cloning.ipynb"
            new = AUD + "/Audio-02-2-XTTS-Voice-Cloning-Python.ipynb"
            base = _init_repo(repo, [old])
            _git(repo, "mv", old, new)
            _commit(repo, "prefixe de serie pose")

            status = _git(repo, "diff", "--name-status", "%s...HEAD" % base).strip()
            self.assertTrue(status.startswith("R"), status)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual(json.loads(r.stdout)["states"], {"free": 1}, r.stdout)

    def test_language_siblings_stay_green(self):
        """Controle negatif : deux rendus du meme item restent non concurrents."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [AUD + "/Audio-02-1-Sujet-A-Python.ipynb"])
            _write(repo, AUD + "/Audio-02-1-Sujet-A-Python_en.ipynb")
            _commit(repo)

            r = _run(repo, base, "--json")
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertEqual(json.loads(r.stdout)["states"], {"exempt_sibling": 1},
                             r.stdout)

    def test_an_index_held_by_an_open_pr_reserves_it(self):
        """Controle positif : la source `open_prs` voit l'indice, pas la categorie."""
        claims = csr.pr_claims([{"number": 28434, "files": [
            {"path": AUD + "/Audio-02-1-Sujet-A-Python.ipynb",
             "additions": 4, "deletions": 0}]}])
        self.assertIn((AUD, "2.1"), claims)
        self.assertNotIn((AUD, "2.7"), claims,
                         "un autre indice de la categorie n'est pas reserve")
        self.assertNotIn((AUD, "Audio-02"), claims,
                         "la categorie entiere n'est plus la position")

    def test_a_declared_reservation_names_the_index(self):
        """Controle positif : la table DECLAREE reserve la position, ecrite
        selon la convention de `index_key` (`2.1`, zero-pad resorbe)."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [AUD + "/Audio-02-2-Sujet-C-Python.ipynb"])
            _commit(repo, "vide")
            cfg = repo / "reservations.test.json"
            cfg.write_text(json.dumps({"reserved": [
                {"dir": AUD, "index": "2.1", "holder": "lane X",
                 "note": "item reserve", "since": "2026-12-02"}]}), encoding="utf-8")

            r = _run(repo, base, "--target",
                     AUD + "/Audio-02-1-TTS-Expressif-Python.ipynb",
                     "--json", reservations=str(cfg))
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertEqual(json.loads(r.stdout)["states"], {"declared_reserved": 1},
                             r.stdout)

    # Etat fige de `Audio/02-Advanced` sur `main` au 02/12/2026 (07c179d02a) :
    # quinze carnets, onze au prefixe de serie, quinze indices distincts.
    _FROZEN_02 = "\n".join([AUD + "/" + stem + ".ipynb" for stem in (
        "02-2-XTTS-Voice-Cloning", "02-3-MusicGen-Generation",
        "02-4-Demucs-Source-Separation", "02-8-Expressive-TTS",
        "Audio-02-1-Chatterbox-TTS-Python",
        "Audio-02-5-Multi-Model-TTS-Gateway-Python",
        "Audio-02-6-MIDI-Generation-Python",
        "Audio-02-7-YuE2-Song-Generation-Python",
        "Audio-02-9-AceStep-Music-Generation-Python",
        "Audio-02-10-Effets-Sonores-AudioLDM2-Python",
        "Audio-02-11-Text-to-Audio-Bruitages-Python",
        "Audio-02-12-SVS-Singing-Voice-RVC-Python",
        "Audio-02-13-Audio-LLM-Omni-Modal-Qwen2Audio-Python",
        "Audio-02-14-Transcription-Audio-Qwen3-Python",
        "Audio-02-15-Omni-Modal-Qwen3-Python",
    )]) + "\n"

    def _scan(self, tree: str):
        with mock.patch.object(csr, "_git", lambda args: tree):
            return csr.scan_main_collisions("frozen-tree")

    def test_scan_main_sees_fifteen_positions_in_the_frozen_category(self):
        self.assertEqual(self._scan(self._FROZEN_02), [])

    def test_scan_main_still_reports_two_subjects_at_one_index(self):
        tree = self._FROZEN_02 + AUD + "/Audio-02-1-Autre-Sujet-Python.ipynb\n"
        collisions = self._scan(tree)
        self.assertEqual([(c["dir"], c["slot"]) for c in collisions], [(AUD, "2.1")])
        self.assertEqual(sorted(collisions[0]["paths"]), sorted([
            AUD + "/Audio-02-1-Chatterbox-TTS-Python.ipynb",
            AUD + "/Audio-02-1-Autre-Sujet-Python.ipynb"]))


class TestSubAccretionSlot(unittest.TestCase):
    """#29994 -- une sous-accretion ne concurrence pas sa base.

    Mesure fondatrice (2026-12-02) : la sous-accretion s'ecrit
    `<position>-<lettre>-<titre>` (`Complexity-03j-b-Stoquastique-Python`),
    la ou le canon colle la lettre au numero (`03j`). La grammaire
    `parse_name` (#5081) lit une seule lettre : le `-b` tombe dans le
    titre, la sous-accretion recoit donc la cle de sa base.

    Consequence mesuree, sur deux PRs reelles :

    - la base et sa sous-accretion se declarent **mutuellement**
      concurrentes (`taken_on_base`) ;
    - le verdict du MEME fichier depend de sa source : ouvert, il bloque
      une PR qui ajoute le jumeau C# de la base (`reserved_by_open_pr`) ;
      fusionne, il passe en `preexisting_on_base` et ne bloque plus.

    Une sous-accretion est un **sous-item** : elle ne prend pas la
    position de sa base. Elle porte donc sa propre cle de slot
    (`Complexity-03j-b`), et la protection reste armee pour les vrais
    concurrents (deux sujets differents de la meme position, deux
    sous-accretions de meme lettre).
    """

    CX = "MyIA.AI.Notebooks/InformationCalcul/Complexity"
    BASE_ITEM = CX + "/Complexity-03j-QIP-Deux-Messages-Python.ipynb"
    BRANCH = CX + "/Complexity-03j-b-Stoquastique-Python.ipynb"
    TWIN = CX + "/Complexity-03j-QIP-Deux-Messages-CSharp.ipynb"

    def test_a_sub_accretion_does_not_compete_with_its_base(self):
        """Cas reel #29722 : la sous-accretion ne se bloque pas sur sa base."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [self.BASE_ITEM])
            _write(repo, self.BRANCH)
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0,
                             "une sous-accretion ne concurrence pas sa base\n"
                             + r.stdout + r.stderr)
            self.assertIn("free", r.stdout)
            self.assertNotIn("taken_on_base", r.stdout)

    def test_a_twin_joins_its_base_while_a_branch_stands_beside(self):
        """Cas reel #29759 : le jumeau C# de la base n'est pas concurrence
        par la sous-accretion voisine."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [self.BASE_ITEM, self.BRANCH])
            _write(repo, self.TWIN)
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 0,
                             "le jumeau C# de la base n'est pas bloque\n"
                             + r.stdout + r.stderr)
            self.assertIn("VERDICT: OK", r.stdout)
            self.assertNotIn("taken_on_base", r.stdout)
            self.assertNotIn("reserved_by_open_pr", r.stdout)

    def test_two_subjects_at_the_same_position_still_collide(self):
        """Temoin NEGATIF : la protection reste armee.

        Un item NEUF d'un sujet different, a la meme position que la base,
        concurrence toujours la base : c'est le cas que la regle des
        jumeaux laisse passer parce que la cible a son jumeau dans la
        base. Il doit rester bloquant."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [self.BASE_ITEM])
            _write(repo, self.CX + "/Complexity-03j-AutreSujet-Python.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertIn("taken_on_base", r.stdout)

    def test_two_branches_of_the_same_letter_still_collide(self):
        """Temoin NEGATIF : deux sous-accretions de MEME lettre se
        concurrencent -- la lettre de branche n'est pas un passe-droit."""
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td)
            base = _init_repo(repo, [self.BASE_ITEM])
            _write(repo, self.CX + "/Complexity-03j-b-UnSujet-Python.ipynb")
            _write(repo, self.CX + "/Complexity-03j-b-AutreSujet-Python.ipynb")
            _commit(repo)

            r = _run(repo, base)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertEqual(r.stdout.count("duplicate_within_revision"), 2, r.stdout)

    def test_scan_slot_gives_a_branch_its_own_key(self):
        """La cle : la branche porte sa lettre, la base garde la sienne."""
        base = csr._scan_slot(self.BASE_ITEM)
        branche = csr._scan_slot(self.BRANCH)
        jumeau = csr._scan_slot(self.TWIN)
        self.assertEqual(base[1], "Complexity-03j")
        self.assertEqual(branche[1], "Complexity-03j-b")
        self.assertEqual(jumeau[1], "Complexity-03j")
        self.assertNotEqual(base, branche)

    def test_the_two_level_series_form_is_untouched(self):
        """Temoin NEGATIF : la numerotation a deux niveaux (#29939) garde
        sa lecture -- une categorie et son indice ne sont pas une branche."""
        chemin = "MyIA.AI.Notebooks/GenAI/Audio/02-Advanced/Audio-02-1-Chatterbox-TTS-Python.ipynb"
        self.assertEqual(csr._scan_slot(chemin), ("MyIA.AI.Notebooks/GenAI/Audio/02-Advanced", "2.1"))

    def test_a_position_without_accretion_letter_is_untouched(self):
        """Temoin NEGATIF : la forme hors canon `<position>-<lettre>-...`
        sur une position NUE reste lue comme la position -- la correction
        est resserree sur les positions qui portent deja une lettre."""
        chemin = "MyIA.AI.Notebooks/InformationCalcul/Complexity/Complexity-03-b-Quoi-Python.ipynb"
        self.assertEqual(csr._scan_slot(chemin)[1], "Complexity-03")

    def test_a_different_item_in_an_open_pr_still_blocks_a_language_variant(self):
        """Temoin NEGATIF -- la protection que la requalification « large »
        aurait supprimee.

        Mesure du 2026-12-02 : l'idee « le jumeau est sur la base, donc
        l'occupant d'une PR ouverte ne bloque pas » debloque bien les deux PRs
        du motif (#29722, #29759) -- mais elle debloque AUSSI le cas ou la PR
        ouverte ajoute un **sujet DIFFERENT** a la meme position. La variante
        de langue passe alors, et deux items distincts coexistent sur 03j.

        La correction livree ne touche pas ce cas : elle donne a la
        sous-accretion sa PROPRE cle, et laisse l'occupant d'une PR ouverte
        bloquant.
        """
        A = "MyIA.AI.Notebooks/InformationCalcul/Complexity/Complexity-03j-QIP-Deux-Messages-Python.ipynb"
        B = "MyIA.AI.Notebooks/InformationCalcul/Complexity/Complexity-03j-AutreSujet-Python.ipynb"
        T = "MyIA.AI.Notebooks/InformationCalcul/Complexity/Complexity-03j-QIP-Deux-Messages-CSharp.ipynb"

        occ = csr.merge(
            csr.group_by_slot([A], csr.SOURCE_BASE),
            csr.group_by_slot([T], csr.SOURCE_REVISION),
            csr.pr_claims([{"number": 100, "files": [
                {"path": B, "additions": 4, "deletions": 0}]}],
                removed={}, examined_pr=200),
            {})
        v = csr.examine([T], occ, set())[0]
        self.assertEqual(v["verdict"], "conflict", v)
        self.assertEqual(v["state"], "reserved_by_open_pr", v)


if __name__ == "__main__":
    unittest.main()
