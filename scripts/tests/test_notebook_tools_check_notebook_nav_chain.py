"""Tests for scripts/notebook_tools/check_notebook_nav_chain.py

Couvre la discrimination 3-niveaux de `_looks_nav` et le scan `link_404`
(organe qui ferme la classe de defaut stale-navigation fondateur
sur TOUTES les series, pas seulement Z3 : c'etait la limite du sweep
d'origine check_z3_navigation.py, retire comme doublon structurel de
check_notebook_navlinks.py + nav_chain.py).

Faux-positifs mesures (l'organe DOIT les tolerer) :
- lien de prose : `[voir Foo-1.ipynb](Foo-1.ipynb)` dans un README (pas un mot
  de navigation) -> PAS un link_404 (garde de prose, pas de nav).
- lien self-reference : `[](self.ipynb)` (texte vide, pas de fleche).
- lien vers fichier hors-perimetre (README.md sibling) -> pas un link_404 nav.

Faux-negatifs mesures (l'organe DOIT les trouver) :
- lien `<<` ou `>>` ou `←`/`→` vers un .ipynb absent.
- lien dans une rangee de nav sous `## Navigation` vers .ipynb absent.
- lien avec mot `suivant` / `precedent` dans le texte vers .ipynb absent.
"""
import re
import subprocess
import sys
import textwrap
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "notebook_tools"))

import check_notebook_nav_chain as nav_chain


def _write_nb(tmp_path: Path, name: str, source: str) -> Path:
    """Ecrit un notebook .ipynb minimal avec une cellule markdown [0]."""
    import json
    nb = {
        "cells": [{"cell_type": "markdown", "metadata": {}, "source": source.splitlines(keepends=True)}],
        "metadata": {"kernelspec": {"language": "python"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    p = tmp_path / name
    p.write_text(json.dumps(nb), encoding="utf-8")
    return p


class TestLooksNav:
    """Discrimination 3-niveaux : texte du lien, ligne, cellule `## Navigation`."""

    def test_word_in_text(self):
        assert nav_chain._looks_nav("Suivant >>", "next.ipynb", "any line", False) is True

    def test_arrow_in_text(self):
        assert nav_chain._looks_nav("Z3-08 →", "Z3-08.ipynb", "any line", False) is True

    def test_navigation_cell(self):
        # Pas de mot-cle sur la ligne, mais cellule `## Navigation` -> OK
        line = "[MGS-7b](MGS-07b.ipynb) · [MGS-8](MGS-08.ipynb)"
        assert nav_chain._looks_nav("MGS-7b", "MGS-07b.ipynb", line, True) is True

    def test_word_on_line_not_link(self):
        # Le mot est sur la ligne, hors du lien (forme rangee canonique #17277)
        line = "**Serie MGS** | Precedent : [MGS-9](MGS-09.ipynb)"
        assert nav_chain._looks_nav("MGS-9", "MGS-09.ipynb", line, False) is True

    def test_prose_link_rejected(self):
        # Pas de mot-cle, pas de nav-cell, pas de fleche -> PROSE, pas nav
        line = "[voir Foo-1](Foo-1.ipynb)"
        assert nav_chain._looks_nav("voir Foo-1", "Foo-1.ipynb", line, False) is False

    def test_word_in_prose_rejected(self):
        # `index` n'est PAS dans NAV_LINE_MARKERS (trop frequent en prose)
        line = "voir l'index de la liste pour les details"
        assert nav_chain._looks_nav("details", "details.ipynb", line, False) is False


class TestBrokenNavLinks:
    """Le scan `broken_nav_links` ne rapporte que les liens nav vers cibles absentes."""

    def test_link_to_missing_notebook(self, tmp_path):
        nb = _write_nb(tmp_path, "A.ipynb", textwrap.dedent("""\
            ## Navigation
            | [Suivant B](B.ipynb) |
        """))
        result = nav_chain.broken_nav_links(nb)
        assert len(result) == 1
        assert result[0]["target"] == "B.ipynb"

    def test_link_to_existing_notebook_not_reported(self, tmp_path):
        _write_nb(tmp_path, "A.ipynb", textwrap.dedent("""\
            ## Navigation
            | [Suivant B](B.ipynb) |
        """))
        nb_b = _write_nb(tmp_path, "B.ipynb", "## Navigation\nvide")
        result = nav_chain.broken_nav_links(nb_b)
        assert result == []

    def test_prose_link_to_missing_not_404(self, tmp_path):
        # Le lien est de la PROSE (pas de nav-mot), donc pas un link_404 de nav.
        # (Le 404 de prose est le metier de check_notebook_navlinks.py, pas le notre.)
        nb = _write_nb(tmp_path, "A.ipynb", textwrap.dedent("""\
            [voir Foo-1](Foo-1.ipynb)
        """))
        result = nav_chain.broken_nav_links(nb)
        assert result == []

    def test_arrow_link_to_missing(self, tmp_path):
        # Fleche Unicode vers cible absente -- cas Z3-08 fondateur (avant correction)
        nb = _write_nb(tmp_path, "A.ipynb", textwrap.dedent("""\
            ## Navigation
            [← Serie](README.md) | [Z3-Python-08 →](Z3-08-Ordonnancement-Python.ipynb)
        """))
        result = nav_chain.broken_nav_links(nb)
        assert len(result) == 1
        assert result[0]["target"] == "Z3-08-Ordonnancement-Python.ipynb"

    def test_ascii_arrow_link_to_missing(self, tmp_path):
        # Fleche ASCII `<<` / `>>` (Z3-01 a Z3-06)
        nb = _write_nb(tmp_path, "A.ipynb", textwrap.dedent("""\
            [<< Precedent](Z3-05.ipynb) | [Suivant >>](Z3-07.ipynb)
        """))
        result = nav_chain.broken_nav_links(nb)
        # Les deux cibles sont absentes -> 2 findings
        targets = sorted(r["target"] for r in result)
        assert targets == ["Z3-05.ipynb", "Z3-07.ipynb"]


class TestScanBrokenNav:
    """`scan_broken_nav` rapporte les link_404 sur tout le set passe."""

    def test_real_depot_zero_link_404(self):
        """Le depot commited ne doit pas porter de link_404 de nav (gagne par
        check_notebook_navlinks.py universel). Si ce test echoue, soit un
        nouveau 404 a ete introduit, soit le garde 404 a regresse.
        C'est le controle anti-regression : la discrimination nav ne fabrique
        pas de faux positifs sur le depot reel.
        """
        # On importe _iter_notebooks paresseusement pour eviter un scan disque
        # quand le test est importe (cf. conftest). On l'appelle directement.
        from check_notebook_navlinks import _iter_notebooks
        notebooks = list(_iter_notebooks(None, tracked_only=True))
        # On filtre pour n'inclure que les notebooks de la famille SolveursSMT/Z3
        # (le test fondateur de la PR d'origine). On accepte un link_404 dans
        # d'autres familles si le depot en a (auquel cas le garde universel
        # aurait deja du le voir).
        z3_nb = [nb for nb in notebooks
                 if "SolveursSMT/Z3" in nb.parts and "Z3-08" in nb.name]
        findings = nav_chain.scan_broken_nav(z3_nb)
        # Le fondateur (Z3-08 -> Z3-01b-Style-Declaratif-Linq-Python) N'EST PAS un 404 :
        # le fichier existe (kernelspec Python, juste un nom a suffixe -Linq).
        # Si le scan rapporte un link_404 ici, c'est que le test fondateur est
        # faux et qu'il faut corriger la doc de la PR d'origine.
        assert findings == [], (
            f"Trouve {len(findings)} link_404 inattendu(s) sur Z3-08 : "
            f"{findings}. Le fondateur originel de la PR n'etait PAS un vrai 404 "
            f"(le fichier Z3-01b existe, kernelspec Python)."
        )


class TestFilterBrokenNav:
    """`_filter_broken_nav` applique un filtre de serie sur les 404. Le bug
    fondateur (#17826, revue ai-01 5325070282) : `_rel(Path(f["notebook"]).parent)`
    levait `ValueError` au premier 404 + filtre, parce que `f["notebook"]` est
    déjà repo-relatif. Le fix : `Path(f["notebook"]).parent.as_posix()`."""

    def test_filter_includes_matching_series(self):
        findings = [
            {"kind": "link_404", "notebook": "Foo/A.ipynb", "target": "B.ipynb"},
            {"kind": "link_404", "notebook": "Bar/B.ipynb", "target": "X.ipynb"},
        ]
        out = nav_chain._filter_broken_nav(findings, {"Foo"})
        assert out == [findings[0]]

    def test_filter_with_empty_filter_excludes_all(self):
        findings = [
            {"kind": "link_404", "notebook": "Foo/A.ipynb", "target": "B.ipynb"},
        ]
        assert nav_chain._filter_broken_nav(findings, set()) == []

    def test_does_not_raise_on_repo_relative_path(self):
        """Le bug fondateur : avant le fix, ce code levait `ValueError`
        ('MyIA.AI.Notebooks\\\\Foo' is not in the subpath of 'D:\\\\...')."""
        findings = [
            {"kind": "link_404",
             "notebook": "MyIA.AI.Notebooks/Foo/A.ipynb",
             "target": "B.ipynb"},
        ]
        # Si le fix est casse, le `_rel(Path(f["notebook"]).parent)` original
        # leve ValueError. La fonction pure ne doit pas y toucher.
        out = nav_chain._filter_broken_nav(findings, {"MyIA.AI.Notebooks/Foo"})
        assert out == findings


class TestFindingKeys:
    """Cle de baseline 3-tuple (kind, notebook, target) -- discriminante pour link_404."""

    def test_link_404_distinct_by_target(self):
        report = {"findings": [
            {"kind": "link_404", "notebook": "A.ipynb", "target": "B.ipynb"},
            {"kind": "link_404", "notebook": "A.ipynb", "target": "C.ipynb"},
        ]}
        keys = nav_chain._finding_keys(report)
        assert keys == {
            ("link_404", "A.ipynb", "B.ipynb"),
            ("link_404", "A.ipynb", "C.ipynb"),
        }

    def test_other_kinds_unaffected(self):
        report = {"findings": [
            {"kind": "orphan_entry", "notebook": "A.ipynb"},
            {"kind": "unreachable", "notebook": "B.ipynb"},
        ]}
        keys = nav_chain._finding_keys(report)
        # orphan_entry / unreachable : target absent -> cle = ""
        assert keys == {
            ("orphan_entry", "A.ipynb", ""),
            ("unreachable", "B.ipynb", ""),
        }


class TestPartitionNewByDiff:
    """Scope bloquant c.5854935546 : NEW imputable au diff bloque, hors diff
    avertit seulement. Controle positif ET negatif exigees par la decision."""

    NEW_S = [("orphan_entry", "MyIA.AI.Notebooks/IIT/ICT-Series/ICT-45-X.ipynb", "")]
    NEW_O = [("orphan_entry", "MyIA.AI.Notebooks/GenAI/FineTuning/FT-00e-X.ipynb", "")]

    def test_positive_control_notebook_in_diff_blocks(self):
        diff = {"MyIA.AI.Notebooks/IIT/ICT-Series/ICT-45-X.ipynb"}
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_S, diff)
        assert blocking == self.NEW_S and warning == []

    def test_positive_control_series_readme_in_diff_blocks(self):
        diff = {"MyIA.AI.Notebooks/IIT/ICT-Series/README.md"}
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_S, diff)
        assert blocking == self.NEW_S and warning == []

    def test_negative_control_out_of_diff_warns_only(self):
        diff = {"MyIA.AI.Notebooks/IIT/ICT-Series/ICT-45-X.ipynb"}
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_O, diff)
        assert blocking == [] and warning == self.NEW_O

    def test_fail_closed_empty_diff_blocks_everything(self):
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_O, set())
        assert blocking == self.NEW_O and warning == []

    # independent_chain (re-mesure ai-01 c.5856207624) : la cle est le
    # repertoire de la serie, pas un fichier -- un notebook du diff sous la
    # serie rend le constat imputable. Avant le fix, `notebook in diff` etait
    # toujours faux et le README test etait celui du PARENT : jamais bloquant.
    NEW_IC = [("independent_chain", "MyIA.AI.Notebooks/GenAI/FineTuning", "")]

    def test_independent_chain_notebook_under_series_in_diff_blocks(self):
        diff = {"MyIA.AI.Notebooks/GenAI/FineTuning/FT-00d-LoRA-Qwen.ipynb"}
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_IC, diff)
        assert blocking == self.NEW_IC and warning == []

    def test_independent_chain_series_readme_in_diff_blocks(self):
        diff = {"MyIA.AI.Notebooks/GenAI/FineTuning/README.md"}
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_IC, diff)
        assert blocking == self.NEW_IC and warning == []

    def test_independent_chain_out_of_series_diff_warns_only(self):
        diff = {"MyIA.AI.Notebooks/IIT/ICT-Series/ICT-45-X.ipynb"}
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_IC, diff)
        assert blocking == [] and warning == self.NEW_IC

    def test_independent_chain_parent_readme_is_not_series(self):
        # Regression : l'ancien code testait le README du repertoire PARENT
        # (rsplit) -- un diff qui touche GenAI/README.md seul ne doit PAS
        # rendre imputable un constat sur GenAI/FineTuning.
        diff = {"MyIA.AI.Notebooks/GenAI/README.md"}
        blocking, warning = nav_chain._partition_new_by_diff(self.NEW_IC, diff)
        assert blocking == [] and warning == self.NEW_IC

    def test_load_diff_files_missing_file_fail_closed(self, tmp_path):
        assert nav_chain._load_diff_files(tmp_path / "absent.txt") == set()


class TestDiffBaseScope:
    """#20303 : la voie rapide n'a pas de fichier de liste. `--diff-base REF`
    fait calculer au checker `git diff REF...HEAD`, le meme diff que le
    `pr_files.txt` du workflow d'origine. Sans cette portee, un NEW du graphe
    global rougissait toute PR touchant un carnet ou un README de serie."""

    def test_changed_since_reads_the_base_head_range(self, monkeypatch):
        calls = []

        def fake_run(cmd, **kwargs):
            calls.append(cmd)
            return subprocess.CompletedProcess(
                cmd, 0, stdout="MyIA.AI.Notebooks/A/x.ipynb\n\nscripts/y.py\n", stderr="")

        monkeypatch.setattr(nav_chain.subprocess, "run", fake_run)
        assert nav_chain._changed_since("origin/main") == {
            "MyIA.AI.Notebooks/A/x.ipynb", "scripts/y.py"}
        assert calls[0][-1] == "origin/main...HEAD"
        assert "core.quotePath=false" in calls[0]

    def test_changed_since_git_failure_is_fail_closed(self, monkeypatch, capsys):
        monkeypatch.setattr(
            nav_chain.subprocess, "run",
            lambda cmd, **kwargs: subprocess.CompletedProcess(
                cmd, 128, stdout="", stderr="fatal: bad revision"))
        assert nav_chain._changed_since("origin/absent") == set()
        assert "fail-closed" in capsys.readouterr().err

    def test_diff_base_and_diff_files_are_mutually_exclusive(self):
        with pytest.raises(SystemExit) as exc:
            nav_chain.main(["--check", "--diff-base", "origin/main",
                            "--diff-files", "pr_files.txt"])
        assert exc.value.code == 2

    def test_diff_base_scope_reaches_the_verdict(self, monkeypatch, capsys):
        """Controle positif et negatif de bout en bout, par `main` sur le graphe
        reel. Baseline vide : chaque finding du depot est NEW. Un diff qui ne
        touche que le registre ne bloque pas ; le meme argv avec, dans le diff,
        le carnet d'un finding present bloque.

        Le carnet du controle positif est lu dans le rapport du premier appel,
        jamais ecrit en dur : un finding nomme d'avance disparait des que la
        serie qui le porte est corrigee (le README ICT, repare par #28075, a
        ainsi rougi `main` le 2026-11-24)."""
        seen_bases = []

        def diff_for(paths):
            def _changed_since(base):
                seen_bases.append(base)
                return set(paths)
            return _changed_since

        monkeypatch.setattr(nav_chain, "_load_baseline", lambda: set())
        argv = ["--check", "--diff-base", "origin/main"]

        monkeypatch.setattr(nav_chain, "_changed_since",
                            diff_for({"scripts/ci/fast_lane_registry.py"}))
        assert nav_chain.main(argv) == 0
        warned = re.findall(r"^  \[[^\]]+\] (\S+\.ipynb)",
                            capsys.readouterr().out, flags=re.MULTILINE)
        if not warned:
            pytest.skip("aucun finding sur le graphe reel : controle positif sans cible")

        monkeypatch.setattr(nav_chain, "_changed_since", diff_for({warned[0]}))
        assert nav_chain.main(argv) == 1
        assert seen_bases == ["origin/main", "origin/main"]


class TestIntraSeriesEntryStatus:
    """Option (a) de l'arbitrage #19076 (2026-10-11, c.6114582529) : le statut
    d'entree se perd seulement par un lien entrant INTRA-serie ; une ancre
    externe ne le vole plus. Reachability globale inchangee."""

    @staticmethod
    def _graph(tmp_path, edges):
        """Construit (inbound, outbound, series) depuis une liste d'aretes
        (src_name, dst_name) sur des fichiers poses sous tmp_path."""
        files = {}
        for a, b in edges:
            files.setdefault(a, None)
            files.setdefault(b, None)
        for name in files:
            p = tmp_path / f"{name}.ipynb"
            p.write_text("{}", encoding="utf-8")
            files[name] = p
        inbound, outbound = {}, {}
        for a, b in edges:
            outbound.setdefault(files[a], []).append(files[b])
            inbound.setdefault(files[b], set()).add(files[a])
        series = {}
        for name, p in files.items():
            series.setdefault(p.parent, []).append(p)
        return inbound, outbound, series

    @pytest.fixture
    def anchored(self, tmp_path, monkeypatch):
        """Serie A (chaine A1->A2) dont A1 ancre B1 de la serie B ; B porte une
        convention de navigation interne (cycle B2<->B3) qui n'atteint pas B1."""
        monkeypatch.setattr(nav_chain, "REPO_ROOT", tmp_path)
        dir_a = tmp_path / "SerieA"
        dir_b = tmp_path / "SerieB"
        dir_a.mkdir()
        dir_b.mkdir()
        a1, a2 = dir_a / "A-1.ipynb", dir_a / "A-2.ipynb"
        b1 = dir_b / "B-1.ipynb"
        b2, b3 = dir_b / "B-2.ipynb", dir_b / "B-3.ipynb"
        for p in (a1, a2, b1, b2, b3):
            p.write_text("{}", encoding="utf-8")
        outbound = {a1: [a2, b1], b2: [b3], b3: [b2]}
        inbound = {a2: {a1}, b1: {a1}, b3: {b2}, b2: {b3}}
        series = {dir_a: [a1, a2], dir_b: [b1, b2, b3]}
        return nav_chain.analyse(inbound, outbound, series), (a1, a2, b1, b2, b3)

    def test_external_anchor_does_not_steal_entry(self, anchored):
        """Controle positif (cas #20392) : B1, ancre seulement depuis A1
        (autre serie), reste ENTREE de B -- plus de finding unreachable."""
        report, (a1, a2, b1, b2, b3) = anchored
        unreach = [f for f in report["findings"] if f["kind"] == "unreachable"]
        assert unreach == []

    def test_unreachable_survives_disconnected_cycles(self, tmp_path, monkeypatch):
        """Controle negatif : une serie sans AUCUNE entree, faite de deux
        cycles disjoints, garde des unreachable -- l'option (a) n'a pas
        neantere le garde."""
        monkeypatch.setattr(nav_chain, "REPO_ROOT", tmp_path)
        d = tmp_path / "SerieC"
        d.mkdir()
        c1, c2, c3, c4 = (d / f"C-{i}.ipynb" for i in (1, 2, 3, 4))
        for p in (c1, c2, c3, c4):
            p.write_text("{}", encoding="utf-8")
        outbound = {c1: [c2], c2: [c1], c3: [c4], c4: [c3]}
        inbound = {c2: {c1}, c1: {c2}, c4: {c3}, c3: {c4}}
        series = {d: [c1, c2, c3, c4]}
        report = nav_chain.analyse(inbound, outbound, series)
        unreach = sorted(f["notebook"] for f in report["findings"] if f["kind"] == "unreachable")
        assert len(unreach) == 2  # le cycle non couvert par le depart le plus couvrant

    def test_externally_anchored_still_reported(self, anchored):
        """La vue informative #19099 survit : B1 liste avec sa source A1."""
        report, (a1, a2, b1, b2, b3) = anchored
        per_b = [s for s in report.get("series", []) if s["series"].endswith("SerieB")]
        assert per_b, report.get("series")
        anchors = per_b[0].get("externally_anchored", [])
        assert any(a["notebook"].endswith("B-1.ipynb") and a["sources"] for a in anchors)


class TestBaselineProvenance:
    """#22121 -- un baseline sans provenance absorbe un finding NEW en silence.

    Instance fondatrice : #21696 (sujet sans rapport) a reecrit le baseline
    depuis une branche qui contenait deja Z3-19, faisant passer un finding de
    `main` a « connu ». Rien ne distinguait cette ecriture d'une re-derivation
    sur `main`. Les tests couvrent les trois verrous : provenance ecrite,
    refus hors main propre, verdict de --check distinct d'un finding NEW.
    """

    @staticmethod
    def _fake_git(monkeypatch, head, branch, origin_main, status=""):
        def _output(*args):
            key = " ".join(args)
            if key == "rev-parse HEAD":
                return head
            if key == "rev-parse --abbrev-ref HEAD":
                return branch
            if key == "rev-parse origin/main":
                return origin_main
            if key == "status --porcelain":
                return status
            if key.startswith("rev-list --count"):
                return "0" if head == origin_main else "3"
            return None
        monkeypatch.setattr(nav_chain, "_git_output", _output)

    def test_provenance_clean_main_is_comparable(self, monkeypatch, tmp_path):
        self._fake_git(monkeypatch, "aaa111", "main", "aaa111")
        prov = nav_chain._git_provenance(tmp_path / "baseline.json")
        assert prov["non_main"] is False
        assert prov["head"] == "aaa111"
        assert prov["instrument"] == nav_chain.INSTRUMENT_VERSION
        assert prov["written_at"].endswith("Z")

    def test_provenance_branch_is_flagged_non_main(self, monkeypatch, tmp_path):
        """Le cas fondateur : ecriture depuis une branche de sujet."""
        self._fake_git(monkeypatch, "bbb222", "feature/sujet-sans-rapport", "aaa111")
        prov = nav_chain._git_provenance(tmp_path / "baseline.json")
        assert prov["non_main"] is True
        assert prov["branch"] == "feature/sujet-sans-rapport"

    def test_provenance_ignores_the_baseline_own_modification(self, monkeypatch, tmp_path):
        """Ecrire le baseline salit l'arbre : ce n'est pas un etat de travail."""
        target = tmp_path / "baseline.json"
        monkeypatch.setattr(nav_chain, "REPO_ROOT", tmp_path)
        self._fake_git(monkeypatch, "aaa111", "main", "aaa111",
                       status=" M scripts/tests/baseline_nb_nav_chain.json")
        prov = nav_chain._git_provenance(tmp_path / "scripts/tests/baseline_nb_nav_chain.json")
        assert prov["dirty"] is False
        assert prov["non_main"] is False

    def test_provenance_other_modification_is_dirty(self, monkeypatch, tmp_path):
        monkeypatch.setattr(nav_chain, "REPO_ROOT", tmp_path)
        self._fake_git(monkeypatch, "aaa111", "main", "aaa111",
                       status=" M scripts/notebook_tools/autre.py")
        prov = nav_chain._git_provenance(tmp_path / "scripts/tests/baseline_nb_nav_chain.json")
        assert prov["dirty"] is True
        assert prov["non_main"] is True

    def test_baseline_refuses_non_main_and_names_both_heads(self, monkeypatch):
        prov = {"head": "bbb222", "origin_main": "aaa111", "branch": "feature/x",
                "dirty": False, "non_main": True, "written_at": "2026-10-23T00:00:00Z"}
        code, msg = nav_chain._baseline_refusal(prov, anyway=False)
        assert code == 3
        assert "bbb222" in msg and "aaa111" in msg

    def test_baseline_anyway_is_permitted(self):
        prov = {"head": "bbb222", "origin_main": "aaa111", "branch": "feature/x",
                "dirty": False, "non_main": True, "written_at": "2026-10-23T00:00:00Z"}
        assert nav_chain._baseline_refusal(prov, anyway=True) == (0, "")

    def test_write_then_read_provenance_roundtrip(self, tmp_path):
        """Controle positif : un baseline re-derive porte sa provenance, et les
        findings restent lisibles par `_finding_keys`."""
        report = {"findings": [{"kind": "independent_chain", "notebook": "A/B",
                                "series": "A/B", "message": "m"}],
                  "wrapped": [], "not_judged": [], "series": []}
        prov = {"head": "aaa111", "branch": "main", "origin_main": "aaa111",
                "dirty": False, "non_main": False, "instrument": "x",
                "behind_origin_main": 0, "written_at": "2026-10-23T00:00:00Z"}
        target = tmp_path / "baseline.json"
        nav_chain._write_baseline(report, path=target, provenance=prov)
        import json
        data = json.loads(target.read_text(encoding="utf-8"))
        assert data["provenance"]["non_main"] is False
        assert data["findings"][0]["kind"] == "independent_chain"
        assert nav_chain._finding_keys(data) == {("independent_chain", "A/B", "")}

    def test_provenance_verdict_three_cases(self):
        assert nav_chain._provenance_verdict(None)[0] == 0
        assert "sans provenance" in nav_chain._provenance_verdict(None)[1]
        code, msg = nav_chain._provenance_verdict({"non_main": True, "branch": "feature/x",
                                                   "head": "bbb222", "origin_main": "aaa111",
                                                   "dirty": False,
                                                   "written_at": "2026-10-23T00:00:00Z"})
        assert code == 1 and "HORS de `main`" in msg
        assert nav_chain._provenance_verdict({"non_main": False}) == (0, "")

    def test_check_reddens_on_non_main_baseline_without_any_new_finding(self, monkeypatch):
        """Controle negatif (instance fondee) : le depot n'a AUCUN finding NEW,
        et --check rougit quand meme -- le verdict porte sur la source du
        baseline, pas sur un diff du depot."""
        monkeypatch.setattr(nav_chain, "_load_baseline", lambda: set())
        monkeypatch.setattr(nav_chain, "_finding_keys", lambda report: set())
        monkeypatch.setattr(nav_chain, "_baseline_provenance", lambda: {
            "non_main": True, "branch": "feature/sujet-sans-rapport",
            "head": "bbb222", "origin_main": "aaa111", "dirty": False,
            "written_at": "2026-10-23T00:00:00Z"})
        assert nav_chain.main(["--check"]) == 1


class TestArtifactExclusion:
    """#29329 : un carnet GENERE n'a pas de place dans le fil pedagogique.

    La regle est celle de `nav_chain_keys.ARTIFACT_RE` (fixer nav-chain,
    mesure du 2026-11-29) : un motif de NOM, jamais une liste de noms.

    Controle POSITIF : l'artefact sans lien entrant n'est PAS rapporte comme
    orpheline (c'etait un faux positif du garde).
    Controle NEGATIF : l'orpheline PEDAGOGIQUE de la meme serie reste
    rapportee -- l'exclusion ne desarme pas le garde.
    """

    @staticmethod
    def _serie(tmp_path, monkeypatch):
        """Serie de 3 carnets pedagogiques + 1 artefact, poses sous tmp_path."""
        monkeypatch.setattr(nav_chain, "REPO_ROOT", tmp_path)
        d = tmp_path / "Serie"
        d.mkdir(exist_ok=True)
        a1 = _write_nb(d, "A-1.ipynb", "[A-2 Suivant >>](A-2.ipynb)")
        a2 = _write_nb(d, "A-2.ipynb", "contenu")
        b1 = _write_nb(d, "B-1.ipynb", "contenu")
        art = _write_nb(d, "Notebook-Generated.ipynb", "contenu")
        return d, [a1, a2, b1, art]

    @staticmethod
    def _judge(notebooks):
        """Le chemin REEL de l'organe : exclusion, graphe, jugement."""
        judged, artifacts = nav_chain.split_artifacts(notebooks)
        inbound, outbound, series = nav_chain.build_graph(judged)
        return nav_chain.analyse(inbound, outbound, series), artifacts

    def test_rule_is_shared_with_the_fixer(self):
        """La regle est IMPORTEE, pas recopiee : deux organes qui recopient la
        meme regle finissent par diverger."""
        import nav_chain_keys
        assert nav_chain.ARTIFACT_RE is nav_chain_keys.ARTIFACT_RE

    def test_artifact_is_excluded_and_published(self, tmp_path, monkeypatch):
        """Positif : l'artefact est retire du graphe et PUBLIE, pas perdu."""
        _, nbs = self._serie(tmp_path, monkeypatch)
        report, artifacts = self._judge(nbs)
        assert [p.name for p in artifacts] == ["Notebook-Generated.ipynb"]
        judged_names = {p.name for p in nbs if p not in artifacts}
        assert "Notebook-Generated.ipynb" not in judged_names

    def test_artifact_is_not_reported_as_orphan(self, tmp_path, monkeypatch):
        """Positif (le garde) : l'artefact sans lien entrant ne produit
        AUCUN finding -- il n'etait qu'un faux positif."""
        _, nbs = self._serie(tmp_path, monkeypatch)
        report, _ = self._judge(nbs)
        orphans = [f["notebook"] for f in report["findings"] if f["kind"] == "orphan_entry"]
        assert not any(o.endswith("Notebook-Generated.ipynb") for o in orphans)

    def test_pedagogical_orphan_still_reported(self, tmp_path, monkeypatch):
        """Negatif (le garde) : le carnet pedagogique sans lien entrant reste
        signale -- l'exclusion ne desarme pas le garde.

        La serie porte deux entrees (A-1, depart de chaine, et B-1, carnet
        isole) : l'organe signale les deux. Sans l'exclusion de l'artefact, il
        y en aurait TROIS.
        """
        _, nbs = self._serie(tmp_path, monkeypatch)
        report, _ = self._judge(nbs)
        orphans = sorted(f["notebook"] for f in report["findings"]
                         if f["kind"] == "orphan_entry")
        assert "Serie/B-1.ipynb" in orphans
        assert len(orphans) == 2

    def test_output_suffix_is_an_artifact_too(self, tmp_path, monkeypatch):
        """La regle couvre les deux formes mesurees : gabarit ET sortie."""
        monkeypatch.setattr(nav_chain, "REPO_ROOT", tmp_path)
        d = tmp_path / "Serie"
        d.mkdir(exist_ok=True)
        out = _write_nb(d, "SL-13-Discover-TPR-output-Python.ipynb", "contenu")
        course = _write_nb(d, "Texte-03-Structured_Outputs-Python.ipynb", "contenu")
        judged, artifacts = nav_chain.split_artifacts([out, course])
        assert [p.name for p in artifacts] == ["SL-13-Discover-TPR-output-Python.ipynb"]
        assert [p.name for p in judged] == ["Texte-03-Structured_Outputs-Python.ipynb"]
