"""Tests for scripts/notebook_tools/cell_order_ci.py — per-PR regression gate.

The gate fails only on a *regression* (a HIGH finding in head that was not in
base). Pre-existing findings do not block; a new notebook (no base) must be clean.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from cell_order_ci import regressions, high_signatures, main, signatures, signatures_from_ref  # noqa: E402


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source]}


def _write(path: Path, cells: list[dict]) -> Path:
    nb = {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


# A notebook with a genuine backwards section jump (## 2 after ## 3).
_BAD = [_md("## 2. A"), _md("## 3. B"), _md("## 2. oops")]
# A clean notebook.
_CLEAN = [_md("## 1. A"), _md("## 2. B"), _md("## 3. C")]


class TestHighSignatures:
    def test_none_base_is_empty(self):
        assert high_signatures("NONE") == set()
        assert high_signatures(None) == set()

    def test_missing_path_raises(self, tmp_path):
        # A provided path that does not exist is a usage error (git refs are
        # not file paths): fail loudly, never report "no regression" silently.
        with pytest.raises(SystemExit, match="n'existe pas"):
            high_signatures(str(tmp_path / "absent.ipynb"))

    def test_clean_has_no_high(self, tmp_path):
        p = _write(tmp_path / "c.ipynb", _CLEAN)
        assert high_signatures(str(p)) == set()

    def test_bad_has_high(self, tmp_path):
        p = _write(tmp_path / "b.ipynb", _BAD)
        sigs = high_signatures(str(p))
        assert any(cat == "SECTION_ORDER" for cat, _ in sigs)


class TestRegressions:
    def test_new_clean_notebook_no_regression(self, tmp_path):
        head = _write(tmp_path / "h.ipynb", _CLEAN)
        assert regressions("NONE", str(head)) == []

    def test_new_bad_notebook_is_regression(self, tmp_path):
        head = _write(tmp_path / "h.ipynb", _BAD)
        assert len(regressions("NONE", str(head))) >= 1

    def test_preexisting_high_does_not_block(self, tmp_path):
        # Same HIGH finding in base and head -> not a regression.
        base = _write(tmp_path / "base.ipynb", _BAD)
        head = _write(tmp_path / "head.ipynb", _BAD)
        assert regressions(str(base), str(head)) == []

    def test_new_high_introduced_is_regression(self, tmp_path):
        base = _write(tmp_path / "base.ipynb", _CLEAN)
        head = _write(tmp_path / "head.ipynb", _BAD)
        assert len(regressions(str(base), str(head))) >= 1

    def test_fixing_high_is_not_regression(self, tmp_path):
        base = _write(tmp_path / "base.ipynb", _BAD)
        head = _write(tmp_path / "head.ipynb", _CLEAN)
        assert regressions(str(base), str(head)) == []

    def test_malformed_head_raises_not_silent_clean(self, tmp_path):
        # Réserve #32114 (cas 2) : une tête illisible n'est PAS « scan propre ».
        # Le gate refuse de rapporter « aucune régression » sur un carnet qu'il
        # ne peut pas lire -- sinon une tête corrompue passerait en silence.
        base = _write(tmp_path / "base.ipynb", _CLEAN)
        head = tmp_path / "head.ipynb"
        head.write_text("{not json", encoding="utf-8")
        with pytest.raises(SystemExit, match="scan impossible"):
            regressions(str(base), str(head))


class TestMainExitCodes:
    def test_exit_zero_on_clean(self, tmp_path):
        head = _write(tmp_path / "h.ipynb", _CLEAN)
        assert main(["--base", "NONE", "--head", str(head)]) == 0

    def test_exit_one_on_regression(self, tmp_path):
        head = _write(tmp_path / "h.ipynb", _BAD)
        assert main(["--base", "NONE", "--head", str(head)]) == 1

    def test_ref_git_head_raises(self, tmp_path):
        # --head HEAD (a git ref, not a path) must fail loudly, not exit 0.
        with pytest.raises(SystemExit, match="n'existe pas"):
            main(["--base", "NONE", "--head", "HEAD"])


def _nb_bytes(cells: list[dict]) -> bytes:
    return json.dumps(
        {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    ).encode("utf-8")


def _fake_git_show(monkeypatch, *, rc=0, blob=b""):
    """Remplace subprocess.run pour `git show <ref>:<path>`.

    Enregistre les appels et rend le blob (ou l'echec rc!=0 = blob absent de
    la ref). Les autres usages de subprocess ne sont pas attendus par ces
    tests : tout appel imprévu fait echouer le test (args inattendus).
    """
    import cell_order_ci

    calls = []

    def fake_run(args, **kwargs):
        calls.append(args)
        import subprocess as _sp
        return _sp.CompletedProcess(args, rc, blob, b"")

    monkeypatch.setattr(cell_order_ci.subprocess, "run", fake_run)
    return calls


class TestBaseRefMode:
    """#22209 -- le mode `--base-ref` de la voie rapide : la base est lue dans
    le blob `<ref>:<head path>`, reproduisant la boucle du workflow d'origine
    (`git cat-file -e` puis `git show $BASE:$nb`)."""

    def test_absent_blob_is_a_new_file(self, monkeypatch, tmp_path):
        # rc!=0 de git show = blob absent de la ref = NOUVEAU carnet : base
        # vide, chaque HIGH compte (semantique NONE de la boucle d'origine).
        import cell_order_ci

        _fake_git_show(monkeypatch, rc=128, blob=b"fatal: path not in ref")
        head = _write(tmp_path / "h.ipynb", _BAD)
        assert cell_order_ci.high_signatures_from_ref(
            "origin/main", str(head)) == set()
        assert main(["--base-ref", "origin/main", "--head", str(head)]) == 1

    def test_renamed_notebook_attributes_inherited_stock(self, monkeypatch, tmp_path):
        # Réserve #32114 (cas 1) : un carnet déplacé (renommé) entre la base et
        # la PR a son ancien chemin dans la ref. Git CONFIRME le renommage via
        # `git diff -M` (ligne R : ancien chemin supprimé, destination ajoutée).
        # La sonde doit lire le blob de l'ancien chemin (stock hérité imputé)
        # plutôt que de rapporter le stock comme « nouveau ».
        import cell_order_ci
        import subprocess as _sp

        basename = "MIMO-04-Capstone-Digestion-Python.ipynb"
        old_path = f"SymbolicAI/Lean/MIMO/{basename}"
        blob = _nb_bytes(_BAD)  # la base porte le stock hérité (HIGH)
        head = _write(tmp_path / basename, _BAD)
        head_str = str(head)

        calls = []

        def fake_run(args, **kwargs):
            calls.append(args)
            if args[:2] == ["git", "show"]:
                if args[2] == f"origin/main:{old_path}":
                    return _sp.CompletedProcess(args, 0, blob, b"")
                return _sp.CompletedProcess(args, 128, b"", b"fatal: path not in ref")
            if args[:2] == ["git", "diff"]:
                # Git confirme le renommage : R<score>\0<ancien>\0<nouveau==head>\0
                # (-z : champs NUL, chemins bruts -- cf contre-epreuve adjoint).
                assert "-z" in args, "la sonde doit lire --name-status -z"
                return _sp.CompletedProcess(
                    args, 0, f"R100\0{old_path}\0{head_str}\0".encode(), b"")
            raise AssertionError(f"unexpected subprocess call: {args}")

        monkeypatch.setattr(cell_order_ci.subprocess, "run", fake_run)
        # Stock hérité (même HIGH en base et en tête) -> pas de régression (rc 0).
        assert main(["--base-ref", "origin/main", "--head", head_str]) == 0
        # Preuve que la détection de renommage a lu l'ancien chemin.
        assert ["git", "show", f"origin/main:{old_path}"] in calls

    def test_homonym_with_old_path_present_is_not_a_rename(self, monkeypatch, tmp_path):
        # Contre-épreuve adjoint (réserve #32114) : old/same.ipynb DEMEURE dans
        # la base ET new/same.ipynb est ajouté -- une HOMONYMIE, pas un
        # renommage. `git diff -M` ne voit qu'une addition (A), jamais un R
        # (l'ancien chemin n'est pas supprimé) -> base vide -> le carnet neuf
        # compte (+1). La détection par basename seule imputait à tort le stock
        # d'old/same.ipynb à new/same.ipynb (faux delta=0).
        import cell_order_ci
        import subprocess as _sp

        head = _write(tmp_path / "same.ipynb", _BAD)  # new/same.ipynb ajouté
        head_str = str(head)

        calls = []

        def fake_run(args, **kwargs):
            calls.append(args)
            if args[:2] == ["git", "show"]:
                # new/same.ipynb absent de la base -> rc 128.
                return _sp.CompletedProcess(args, 128, b"", b"fatal: path not in ref")
            if args[:2] == ["git", "diff"]:
                # Homonymie : old/same.ipynb DEMEURE -> git diff -M rend une
                # addition (A), pas un R. Format -z : champs NUL.
                assert "-z" in args, "la sonde doit lire --name-status -z"
                return _sp.CompletedProcess(args, 0, f"A\0{head_str}\0".encode(), b"")
            raise AssertionError(f"unexpected subprocess call: {args}")

        monkeypatch.setattr(cell_order_ci.subprocess, "run", fake_run)
        # Base vide (homonyme non reconnu comme renommage) -> head HIGH=1 -> +1.
        assert main(["--base-ref", "origin/main", "--head", head_str]) == 1
        # Preuve : la détection de renommage Git a bien tourné (git diff -M).
        assert any(a[:2] == ["git", "diff"] for a in calls)

    def _make_moved_accented_repo(self, tmp_path):
        """Depot git reel : carnet deplace vers une destination accentuee.

        Rend (repo, git, base_ref, head_path). `core.quotePath` est epingle a
        true (defaut de git) pour que le temoin du piege soit deterministe.
        """
        import subprocess as _sp

        repo = tmp_path / "repo"
        (repo / "old").mkdir(parents=True)

        def _git(*args: str) -> _sp.CompletedProcess:
            # Pas de `core.quotePath=false` ici : ce fichier est un TEMOIN du
            # cite octal, et le drapeau neutraliserait le piege qu'il mesure
            # (l'invariant #30957 l'exempte : `WITNESS_FILES`).
            return _sp.run(["git", "-C", str(repo), *args],
                           capture_output=True, check=True)

        _git("init", "-q")
        _git("config", "user.email", "test@example")
        _git("config", "user.name", "test")
        _git("config", "core.quotePath", "true")
        (repo / "old" / "same.ipynb").write_bytes(_nb_bytes(_BAD))
        _git("add", "-A")
        _git("commit", "-qm", "base")

        # Deplacement vers une destination accentuee (contenu identique -> R100).
        (repo / "Sciences").mkdir()
        (repo / "Sciences" / "Algèbre").mkdir()
        _git("mv", "old/same.ipynb", "Sciences/Algèbre/same.ipynb")
        _git("commit", "-qm", "move")

        base_ref = _git("rev-parse", "HEAD~1").stdout.decode().strip()
        return repo, _git, base_ref, "Sciences/Algèbre/same.ipynb"

    def test_renamed_blob_accented_destination_recognized(self, tmp_path, monkeypatch):
        # Contre-epreuve adjoint (reserve #32114) -- TEMOIN GIT REEL : avec
        # `core.quotePath=true` (defaut), git quote une destination accentuee
        # en escapes octal dans `git diff --name-status` (sans -z). Sans -z, la
        # comparaison texte echouerait : le stock hérité serait traité comme
        # neuf. Le -z rend les chemins bruts.
        import cell_order_ci

        repo, _git, base_ref, head_path = self._make_moved_accented_repo(tmp_path)

        # Le temoin du piege : sans -z, la destination est quotee en octal.
        plain = _git("diff", "--name-status", "-M", base_ref, "HEAD")
        plain_text = plain.stdout.decode("utf-8", "replace")
        # Le chemin rendu est CITE : la colonne du chemin commence par un
        # guillemet. C'est cette assertion qui autorise ce fichier a garder
        # une invocation `git` nue (l'invariant #30957 l'exempte).
        cite = [ligne.split("\t")[-1] for ligne in plain_text.splitlines()
                if "\t" in ligne and ligne.split("\t")[-1].startswith('"')]
        assert cite, (
            "le temoin suppose core.quotePath=true : la destination accentuee "
            f"doit etre citee, recu {plain_text!r}")
        assert "\\303" in plain_text, (
            "le temoin suppose core.quotePath=true : la destination accentuee "
            f"doit etre quotee en octal, recu {plain_text!r}")
        # Avec -z, le chemin brut est rendu.
        z = _git("diff", "--name-status", "-M", "-z", base_ref, "HEAD")
        assert head_path in z.stdout.decode("utf-8")

        # La sonde recoit le renommage malgre la destination accentuee.
        monkeypatch.setattr(cell_order_ci, "REPO_ROOT", repo)
        assert cell_order_ci._find_renamed_blob(base_ref, head_path) == "old/same.ipynb"

    def test_moved_accented_notebook_attributes_inherited_stock(self, tmp_path, monkeypatch):
        # Bout-en-bout sur le depot reel : le carnet deplace vers une
        # destination accentuee porte le meme stock que la base -> pas de
        # regression (le stock herite est impute, jamais annonce comme neuf).
        import cell_order_ci

        repo, _git, base_ref, head_path = self._make_moved_accented_repo(tmp_path)
        # Contrat de production : --head est un chemin RELATIF au dépôt
        # (la voie rapide passe les chemins depuis la racine du dépôt).
        monkeypatch.setattr(cell_order_ci, "REPO_ROOT", repo)
        monkeypatch.chdir(repo)
        assert main(["--base-ref", base_ref, "--head", head_path]) == 0

    def test_blob_present_is_scanned_as_base(self, monkeypatch, tmp_path):
        # La base portait deja le defect, la tete l'a corrigee -> pas de
        # regression : le blob EST la base, pas un fichier vide.
        import cell_order_ci

        _fake_git_show(monkeypatch, rc=0, blob=_nb_bytes(_BAD))
        head = _write(tmp_path / "h.ipynb", _CLEAN)
        assert main(["--base-ref", "origin/main", "--head", str(head)]) == 0

    def test_blob_clean_base_with_bad_head_is_regression(self, monkeypatch, tmp_path):
        import cell_order_ci

        _fake_git_show(monkeypatch, rc=0, blob=_nb_bytes(_CLEAN))
        head = _write(tmp_path / "h.ipynb", _BAD)
        assert main(["--base-ref", "origin/main", "--head", str(head)]) == 1

    def test_blob_unreadable_raises_not_empty_base(self, monkeypatch, tmp_path):
        # Réserve #32114 (cas 2) : un blob de base illisible (JSON casse) n'est
        # pas une base vide. Le gate refuse d'imputer le stock hérité sur une
        # base qu'il ne peut pas lire -- il lève au lieu de rapporter « propre ».
        import cell_order_ci

        _fake_git_show(monkeypatch, rc=0, blob=b"{not json")
        head = _write(tmp_path / "h.ipynb", _BAD)
        with pytest.raises(SystemExit, match="scan impossible"):
            main(["--base-ref", "origin/main", "--head", str(head)])

    def test_git_show_reads_the_head_path_under_the_ref(self, monkeypatch, tmp_path):
        import cell_order_ci

        calls = _fake_git_show(monkeypatch, rc=0, blob=_nb_bytes(_CLEAN))
        head = _write(tmp_path / "h.ipynb", _BAD)
        main(["--base-ref", "origin/main", "--head", str(head)])
        assert calls and calls[0] == [
            "git", "show", f"origin/main:{head}"
        ], "la base doit etre lue a <ref>:<head path>, comme la boucle d'origine"

    def test_base_and_base_ref_are_exclusive(self, tmp_path):
        head = _write(tmp_path / "h.ipynb", _CLEAN)
        with pytest.raises(SystemExit) as exc:
            main(["--base", "NONE", "--base-ref", "origin/main",
                  "--head", str(head)])
        assert exc.value.code == 2, "argparse refuse la double specification de base"


def _code(source: str) -> dict:
    return {"cell_type": "code", "source": [source], "outputs": [],
            "execution_count": None}


# MED fixtures (#32038, T4 de #31426) : DANGLING_INTRO (une markdown annonce
# le code mais la cellule suivante n'est pas du code) et INTERP_BEFORE_CODE
# (une interpretation precede le code qu'elle commente).
_MED_DANGLING = [_md("## 1. A"), _md("Voici le code :"), _md("## 2. B")]
_MED_INTERP = [_md("## 1. A"), _md("On observe que la valeur descend."),
               _code("x = 1")]
# P2-1 (revue NanoClaw, tete bdd9d655) : les deux messages MED sont des chaines
# constantes (scan_cell_ordering.py l.522-548) -- un 2e DANGLING_INTRO porte la
# MEME paire (category, message) que le premier. Une comparaison par ensemble le
# garderait muet ; le cliquet compare les multiplicites.
_MED_DANGLING_X2 = [_md("## 1. A"), _md("Voici le code :"), _md("## 2. B"),
                    _md("Voici le code :"), _md("## 3. C")]


class TestMedAdvisoryLeg:
    """#32038 -- la jambe MED advisory du meme cliquet : seuls les constats
    MED NOUVEAUX sont reportes, le stock herite ne l'est jamais, et la jambe
    HIGH bloquante garde son comportement (defaut = HIGH, rc 1)."""

    def test_signatures_med_catches_dangling_intro(self, tmp_path):
        p = _write(tmp_path / "d.ipynb", _MED_DANGLING)
        sigs = signatures(str(p), "MED")
        assert any(cat == "DANGLING_INTRO" for cat, _ in sigs)

    def test_signatures_med_catches_interp_before_code(self, tmp_path):
        p = _write(tmp_path / "i.ipynb", _MED_INTERP)
        sigs = signatures(str(p), "MED")
        assert any(cat == "INTERP_BEFORE_CODE" for cat, _ in sigs)

    def test_med_findings_are_not_high(self, tmp_path):
        # Critere 3 : la jambe HIGH ne voit pas les MED -- un carnet MED pur
        # reste vert pour le gate bloquant (comportement inchange).
        p = _write(tmp_path / "d.ipynb", _MED_DANGLING)
        assert high_signatures(str(p)) == set()
        assert main(["--base", "NONE", "--head", str(p)]) == 0

    def test_new_med_finding_is_reported(self, tmp_path):
        # Critere 1 : un MED nouveau (carnet neuf, base vide) est reportes.
        p = _write(tmp_path / "d.ipynb", _MED_DANGLING)
        assert len(regressions("NONE", str(p), "MED")) >= 1
        assert main(["--base", "NONE", "--severity", "MED",
                     "--head", str(p)]) == 1

    def test_inherited_med_is_not_attributed(self, tmp_path):
        # Critere 2 : le meme MED en base et en tete = stock herite, jamais
        # impute a la PR (cliquet).
        base = _write(tmp_path / "base.ipynb", _MED_DANGLING)
        head = _write(tmp_path / "head.ipynb", _MED_DANGLING)
        assert regressions(str(base), str(head), "MED") == []

    def test_aggravated_med_is_reported(self, tmp_path):
        # Un MED ajoute a un stock herite : le NOUVEAU est reporte.
        base = _write(tmp_path / "base.ipynb", _MED_DANGLING)
        head = _write(tmp_path / "head.ipynb",
                      _MED_DANGLING + [_md("On observe la fin."), _code("y = 2")])
        assert len(regressions(str(base), str(head), "MED")) >= 1

    def test_advisory_exits_zero_even_with_new_med(self, tmp_path):
        # --advisory : le constat est publie, le rc reste 0 -- la jambe ne
        # gate jamais (le garde du registre est aussi non bloquant).
        p = _write(tmp_path / "d.ipynb", _MED_DANGLING)
        assert main(["--base", "NONE", "--severity", "MED", "--advisory",
                     "--head", str(p)]) == 0

    def test_severity_from_ref_mode(self, monkeypatch, tmp_path):
        # Le mode --base-ref porte aussi la severity : base propre + tete MED
        # = MED nouveau (rc 1) ; base MED identique = stock herite (rc 0).
        import cell_order_ci

        _fake_git_show(monkeypatch, rc=0, blob=_nb_bytes(_CLEAN))
        head = _write(tmp_path / "d.ipynb", _MED_DANGLING)
        assert main(["--base-ref", "origin/main", "--severity", "MED",
                     "--head", str(head)]) == 1

        _fake_git_show(monkeypatch, rc=0, blob=_nb_bytes(_MED_DANGLING))
        assert main(["--base-ref", "origin/main", "--severity", "MED",
                     "--head", str(head)]) == 0

    def test_signatures_from_ref_defaults_to_high(self, monkeypatch, tmp_path):
        # P3 (revue NanoClaw) : l'ancienne sonde utilisait une ref dont le blob
        # est absent (git show echoue, les deux niveaux rendent l'ensemble vide
        # -- le test ne pouvait pas echouer). Des blobs reels desormais : un
        # depot temporaire dont le carnet porte un constat HIGH ; le wrapper doit
        # rendre l'ensemble HIGH, un wrapper bascule vers MED rendrait l'ensemble
        # MED (vide pour ce carnet) a la place.
        import subprocess

        import cell_order_ci

        repo = tmp_path / "repo"
        repo.mkdir()
        _write(repo / "nb.ipynb", _BAD)
        git = ["git", "-C", str(repo)]
        subprocess.run(git + ["init", "-q"], check=True)
        subprocess.run(git + ["add", "nb.ipynb"], check=True)
        subprocess.run(git + ["-c", "user.email=t@t", "-c", "user.name=t",
                              "commit", "-qm", "fixture"], check=True)
        monkeypatch.setattr(cell_order_ci, "REPO_ROOT", repo)
        sigs = cell_order_ci.high_signatures_from_ref("HEAD", "nb.ipynb")
        assert any(cat == "SECTION_ORDER" for cat, _ in sigs)
        assert cell_order_ci.signatures_from_ref("HEAD", "nb.ipynb") == sigs


class TestMedMultiplicity:
    """P2-1 (revue NanoClaw) : un 2e constat d'une categorie deja en stock herite
    est un constat NOUVEAU -- la comparaison est par multiplicite, pas par
    ensemble (les messages MED sont des chaines constantes)."""

    def test_aggravated_same_category_is_reported(self, tmp_path):
        # Base : 1 DANGLING_INTRO herite. Tete : 2. La partie positive
        # (2 - 1) est une regression -- le critere 1 tient au-dela de la
        # premiere occurrence de chaque categorie.
        base = _write(tmp_path / "base.ipynb", _MED_DANGLING)
        head = _write(tmp_path / "head.ipynb", _MED_DANGLING_X2)
        regs = regressions(str(base), str(head), "MED")
        assert len(regs) == 1
        assert regs[0][0] == "DANGLING_INTRO"

    def test_aggravated_same_category_from_ref_mode(self, monkeypatch, tmp_path):
        # Memme cliquet via --base-ref (l'entree de la voie rapide).
        import cell_order_ci

        _fake_git_show(monkeypatch, rc=0, blob=_nb_bytes(_MED_DANGLING))
        head = _write(tmp_path / "d.ipynb", _MED_DANGLING_X2)
        assert main(["--base-ref", "origin/main", "--severity", "MED",
                     "--head", str(head)]) == 1


class TestMedSignalIsTested:
    """P2-3 (revue NanoClaw) : la seule sortie de la jambe advisory est stdout --
    un mutant 'ne rien imprimer' ne doit pas survivre."""

    def test_new_med_finding_is_printed(self, tmp_path, capsys):
        p = _write(tmp_path / "d.ipynb", _MED_DANGLING)
        assert main(["--base", "NONE", "--severity", "MED",
                     "--head", str(p)]) == 1
        out = capsys.readouterr().out
        assert "REGRESSION" in out
        assert "DANGLING_INTRO" in out

    def test_advisory_prints_findings_and_exits_zero(self, tmp_path, capsys):
        p = _write(tmp_path / "d.ipynb", _MED_DANGLING)
        assert main(["--base", "NONE", "--severity", "MED", "--advisory",
                     "--head", str(p)]) == 0
        out = capsys.readouterr().out
        assert "ADVISORY" in out
        assert "DANGLING_INTRO" in out
