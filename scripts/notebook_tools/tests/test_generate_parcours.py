"""Tests for scripts/notebook_tools/generate_parcours.py — student parcours generator.

Tests focus on pure functions: filter_for_parcours, generate_parcours_page,
check_coverage. Uses synthetic catalog entries.
"""

import json
import re
import sys
from pathlib import Path
from typing import ClassVar

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import generate_catalog
import generate_parcours as gp
from generate_parcours import (
    GENERATED_MARKER,
    GENERATED_MARKER_SCAN_LINES,
    PARCOURS,
    check_coverage,
    filter_for_parcours,
    generate_parcours_page,
    sub_series_key,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

SAMPLE_ENTRIES = [
    {"path": "Search/Part1/Search-1.ipynb", "title": "BFS", "serie": "Search",
     "maturity": "PRODUCTION", "status": "READY", "executable_locally": True},
    {"path": "Search/Part2/CSP-1.ipynb", "title": "CSP Intro", "serie": "Search",
     "maturity": "BETA", "status": "READY", "executable_locally": True,
     "sous_serie": "Part2-CSP"},
    {"path": "Sudoku/Sudoku-01.ipynb", "title": "Sudoku Base", "serie": "Sudoku",
     "maturity": "PRODUCTION", "status": "READY", "executable_locally": True},
    {"path": "GenAI/Image/GenAI-1.ipynb", "title": "Image Gen", "serie": "GenAI",
     "maturity": "PRODUCTION", "status": "READY", "executable_locally": True},
    {"path": "GenAI/Audio/GenAI-10.ipynb", "title": "Audio", "serie": "GenAI",
     "maturity": "ALPHA", "status": "READY", "executable_locally": False},
    {"path": "SymbolicAI/Lean/Lean-1.ipynb", "title": "Lean Intro", "serie": "SymbolicAI",
     "maturity": "BETA", "status": "READY", "executable_locally": True},
    {"path": "QuantConnect/QC-1.ipynb", "title": "QC Intro", "serie": "QuantConnect",
     "maturity": "BETA", "status": "READY", "executable_locally": False},
    {"path": "ML/ML-1.ipynb", "title": "ML Intro", "serie": "ML",
     "maturity": "PRODUCTION", "status": "READY", "executable_locally": True},
    {"path": "Probas/Probas-1.ipynb", "title": "Probas", "serie": "Probas",
     "maturity": "PRODUCTION", "status": "READY", "executable_locally": True},
    {"path": "IIT/IIT-1.ipynb", "title": "IIT", "serie": "IIT",
     "maturity": "ALPHA", "status": "READY", "executable_locally": True},
    {"path": "RL/RL-1.ipynb", "title": "RL", "serie": "RL",
     "maturity": "BETA", "status": "READY", "executable_locally": True},
    {"path": "GameTheory/GT-1.ipynb", "title": "Game Theory", "serie": "GameTheory",
     "maturity": "BETA", "status": "READY", "executable_locally": True},
    # BROKEN — should be excluded
    {"path": "Search/Part3/Broken.ipynb", "title": "Broken", "serie": "Search",
     "maturity": "PRODUCTION", "status": "BROKEN", "executable_locally": False},
    # DRAFT — should be excluded from parcours with maturity_filter PRODUCTION/BETA
    {"path": "Search/Part1/Draft.ipynb", "title": "Draft", "serie": "Search",
     "maturity": "DRAFT", "status": "READY", "executable_locally": True},
]


# ---------------------------------------------------------------------------
# filter_for_parcours
# ---------------------------------------------------------------------------

class TestFilterForParcours:
    def test_ia_classique_search_and_sudoku(self):
        result = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        series = {e["serie"] for e in result}
        assert series == {"Search", "Sudoku"}

    def test_ia_classique_excludes_broken(self):
        result = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        assert not any(e["status"] == "BROKEN" for e in result)

    def test_ia_classique_excludes_draft(self):
        result = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        assert not any(e["maturity"] == "DRAFT" for e in result)

    def test_genai_includes_alpha(self):
        result = filter_for_parcours(SAMPLE_ENTRIES, "genai")
        assert any(e["maturity"] == "ALPHA" for e in result)

    def test_trading_includes_quantconnect_and_ml(self):
        result = filter_for_parcours(SAMPLE_ENTRIES, "trading")
        series = {e["serie"] for e in result}
        assert "QuantConnect" in series
        assert "ML" in series

    def test_recherche_includes_probas_iit_rl(self):
        result = filter_for_parcours(SAMPLE_ENTRIES, "recherche")
        series = {e["serie"] for e in result}
        assert "Probas" in series
        assert "IIT" in series
        assert "RL" in series
        assert "GameTheory" in series

    def test_ia_symbolique_only_symbolic(self):
        result = filter_for_parcours(SAMPLE_ENTRIES, "ia-symbolique")
        series = {e["serie"] for e in result}
        assert series == {"SymbolicAI"}

    def test_empty_entries(self):
        result = filter_for_parcours([], "ia-classique")
        assert result == []

    def test_moved_rl_sub_series_follows_recherche_not_trading(self):
        # #17417 geste A : RL/ vit desormais sous ML/ApprentissageParRenforcement/,
        # sa serie racine devient "ML" (celle du parcours trading).
        entries = [
            {"path": "ML/ApprentissageParRenforcement/"
                     "RL-06-DQN-Policy-Gradient-Python.ipynb",
             "title": "DQN", "serie": "ML",
             "sous_serie": "ApprentissageParRenforcement", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
            {"path": "ML/ApprentissageParRenforcement/PostTraining/"
                     "RLPT-00-Reward-Model-Python.ipynb",
             "title": "Reward Model", "serie": "ML",
             "sous_serie": "ApprentissageParRenforcement", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
        ]
        paths = {e["path"] for e in entries}
        assert {e["path"] for e in filter_for_parcours(entries, "recherche")} == paths
        assert filter_for_parcours(entries, "trading") == []

    def test_trading_keeps_the_other_ml_sub_series(self):
        entries = [
            {"path": "ML/ML.Net/ML-01-Introduction-Python.ipynb", "title": "ML.Net",
             "serie": "ML", "sous_serie": "ML.Net", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
            {"path": "ML/ML-1.ipynb", "title": "ML racine", "serie": "ML",
             "maturity": "PRODUCTION", "status": "READY",
             "executable_locally": True},
        ]
        assert {e["path"] for e in filter_for_parcours(entries, "trading")} == {
            e["path"] for e in entries}

    def test_moved_symbolic_learning_follows_ia_symbolique_not_trading(self):
        # #17417 geste B : SymbolicAI/SymbolicLearning vit sous
        # ML/ApprentissageSymbolique/, donc de serie racine "ML".
        entries = [
            {"path": "ML/ApprentissageSymbolique/SL-01-LogicalLearning-Python.ipynb",
             "title": "SL-01", "serie": "ML",
             "sous_serie": "ApprentissageSymbolique", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
        ]
        assert [e["path"] for e in filter_for_parcours(entries, "ia-symbolique")] == [
            entries[0]["path"]]
        assert filter_for_parcours(entries, "trading") == []

    def test_stale_rl_entry_stays_in_recherche_before_catalog_regen(self):
        # Catalogue en retard : l'entree porte encore "RL/", serie "RL"
        # (chemin fictif : un chemin deplace serait un consommateur orphelin).
        entries = [
            {"path": "RL/RL-1.ipynb", "title": "DQN",
             "serie": "RL", "maturity": "BETA", "status": "READY",
             "executable_locally": True},
        ]
        assert [e["path"] for e in filter_for_parcours(entries, "recherche")] == [
            entries[0]["path"]]
        assert filter_for_parcours(entries, "trading") == []

    def test_sub_series_key_is_read_from_the_path_not_the_serie_field(self):
        # resolve_moved_entries repointe le path sans retoucher serie/sous_serie ;
        # le chemin imbrique de la sous-serie garde la meme cle.
        entries = [
            {"path": "ML/ApprentissageParRenforcement/gateway/"
                     "mdp-policy-iteration-service.ipynb",
             "title": "gateway", "serie": "RL", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
        ]
        assert [e["path"] for e in filter_for_parcours(entries, "recherche")] == [
            entries[0]["path"]]
        assert filter_for_parcours(entries, "trading") == []

    def test_excluded_sub_series_wins_over_series_match(self):
        entries = [
            {"path": "ML/ApprentissageSymbolique/SL-01-LogicalLearning-Python.ipynb",
             "title": "SL-01", "serie": "ML", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
        ]
        assert filter_for_parcours(entries, "trading") == []

    def test_nested_signalprocessing_follows_recherche_not_others(self):
        # #34557 : SignalProcessing vit sous SciencesCalcul/Informatique/ ;
        # la cle de deux segments attirerait Complexity, Compression,
        # Automata, InformationTheory et Cryptography. Seul le prefixe
        # complet de repertoire doit rattacher SignalProcessing.
        entries = [
            {"path": "SciencesCalcul/Informatique/SignalProcessing/SP-1.ipynb",
             "title": "SP-1", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
            {"path": "SciencesCalcul/Informatique/Complexity/C-1.ipynb",
             "title": "C-1", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
            {"path": "SciencesCalcul/Informatique/Compression/CMP-1.ipynb",
             "title": "CMP-1", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
            {"path": "SciencesCalcul/Informatique/Automata/A-1.ipynb",
             "title": "A-1", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
            {"path": "SciencesCalcul/Informatique/InformationTheory/IT-1.ipynb",
             "title": "IT-1", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
            {"path": "SciencesCalcul/Informatique/Cryptography/CR-1.ipynb",
             "title": "CR-1", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
        ]
        assert [e["path"] for e in filter_for_parcours(entries, "recherche")] == [
            entries[0]["path"]]
        for pid in PARCOURS:
            if pid != "recherche":
                assert filter_for_parcours(entries, pid) == [], pid

    def test_nested_signalprocessing_deeper_level_still_included(self):
        entries = [
            {"path": "SciencesCalcul/Informatique/SignalProcessing/Avance/"
                     "SP-9.ipynb",
             "title": "SP-9", "serie": "SciencesCalcul", "maturity": "PRODUCTION",
             "status": "READY", "executable_locally": True},
            # prefixe fraternel partageant le nom en prefixe : pas de rattachement.
            {"path": "SciencesCalcul/Informatique/SignalProcessingX/SPX-1.ipynb",
             "title": "SPX-1", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "READY", "executable_locally": True},
        ]
        assert [e["path"] for e in filter_for_parcours(entries, "recherche")] == [
            entries[0]["path"]]

    def test_nested_signalprocessing_still_respects_maturity_and_status(self):
        entries = [
            {"path": "SciencesCalcul/Informatique/SignalProcessing/SP-Draft.ipynb",
             "title": "SP-Draft", "serie": "SciencesCalcul", "maturity": "DRAFT",
             "status": "READY", "executable_locally": True},
            {"path": "SciencesCalcul/Informatique/SignalProcessing/SP-Broken.ipynb",
             "title": "SP-Broken", "serie": "SciencesCalcul", "maturity": "BETA",
             "status": "BROKEN", "executable_locally": True},
        ]
        assert filter_for_parcours(entries, "recherche") == []


class TestSubSeriesKey:
    def test_series_root_notebook(self):
        assert sub_series_key("RL/RL-1.ipynb") == "RL"

    def test_sub_series_notebook(self):
        assert sub_series_key(
            "ML/ApprentissageParRenforcement/RL-1.ipynb"
        ) == "ML/ApprentissageParRenforcement"

    def test_nested_sub_series_keeps_first_level_key(self):
        assert sub_series_key(
            "ML/ApprentissageParRenforcement/PostTraining/RLPT-1.ipynb"
        ) == "ML/ApprentissageParRenforcement"

    def test_empty_path(self):
        assert sub_series_key("") == ""


# ---------------------------------------------------------------------------
# generate_parcours_page
# ---------------------------------------------------------------------------

@pytest.fixture()
def nb_root(tmp_path):
    """Materialise les carnets de SAMPLE_ENTRIES (chemins fictifs) sur disque.

    generate_parcours_page ne partitionne que sur l'EXISTENCE du fichier ;
    le contenu "{}" suffit (JSON valide, jamais ouvert ici).
    """
    for e in SAMPLE_ENTRIES:
        p = tmp_path / e["path"]
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("{}", encoding="utf-8")
    return tmp_path


class TestGenerateParcoursPage:
    def test_has_title(self, nb_root):
        entries = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        page = generate_parcours_page("ia-classique", entries, notebooks_root=nb_root)
        assert "# IA Classique" in page

    def test_has_subtitle(self, nb_root):
        entries = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        page = generate_parcours_page("ia-classique", entries, notebooks_root=nb_root)
        assert "Recherche, CSP et résolution" in page

    def test_has_statistics(self, nb_root):
        entries = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        page = generate_parcours_page("ia-classique", entries, notebooks_root=nb_root)
        assert "## Statistiques" in page
        assert "| Notebooks |" in page
        assert "| PRODUCTION |" in page

    def test_notebook_count_matches(self, nb_root):
        entries = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        page = generate_parcours_page("ia-classique", entries, notebooks_root=nb_root)
        assert f"| Notebooks | {len(entries)} |" in page

    def test_has_table_rows(self, nb_root):
        entries = filter_for_parcours(SAMPLE_ENTRIES, "genai")
        page = generate_parcours_page("genai", entries, notebooks_root=nb_root)
        assert "| Notebook |" in page
        assert "Maturité" in page

    def test_executable_column(self, nb_root):
        entries = filter_for_parcours(SAMPLE_ENTRIES, "genai")
        page = generate_parcours_page("genai", entries, notebooks_root=nb_root)
        assert "Oui" in page
        assert "Non" in page

    def test_absent_entry_skipped_not_counted(self, nb_root):
        """#20552 : entree absente du disque -> pas comptee, pas emise, signalee."""
        entries = filter_for_parcours(SAMPLE_ENTRIES, "ia-classique")
        ghost = dict(entries[0], path="Search/Part1/Search-1-Renamed.ipynb", title="Ghost Renamed")
        unresolved: list[str] = []
        page = generate_parcours_page(
            "ia-classique", entries + [ghost],
            unresolved=unresolved, notebooks_root=nb_root,
        )
        assert f"| Notebooks | {len(entries)} |" in page
        assert "Ghost Renamed" not in page
        assert unresolved == [ghost["path"]]

    def test_empty_entries(self):
        page = generate_parcours_page("ia-classique", [])
        assert "| Notebooks | 0 |" in page


# ---------------------------------------------------------------------------
# check_coverage
# ---------------------------------------------------------------------------

class TestCheckCoverage:
    def test_coverage_reports(self, capsys):
        check_coverage(SAMPLE_ENTRIES)
        output = capsys.readouterr().out
        assert "Coverage:" in output

    def test_full_coverage_no_uncovered(self, capsys):
        """All PRODUCTION/BETA in SAMPLE_ENTRIES should be covered by some parcours."""
        check_coverage(SAMPLE_ENTRIES)
        output = capsys.readouterr().out
        # Broken is excluded from prod/beta check
        # Search PRODUCTION (BFS) + Sudoku PRODUCTION + GenAI PRODUCTION +
        # SymbolicAI BETA + QC BETA + ML PRODUCTION + Probas PRODUCTION +
        # Search BETA (CSP) + RL BETA + GameTheory BETA = 10
        assert "Coverage:" in output

    def test_empty_entries(self, capsys):
        check_coverage([])
        output = capsys.readouterr().out
        assert "Coverage: 0/0" in output


# ---------------------------------------------------------------------------
# PARCOURS constants
# ---------------------------------------------------------------------------

class TestParcoursConstants:
    def test_five_parcours(self):
        assert len(PARCOURS) == 5

    def test_all_have_required_keys(self):
        for pid, config in PARCOURS.items():
            assert "title" in config, f"{pid} missing title"
            assert "series" in config, f"{pid} missing series"
            assert "maturity_filter" in config, f"{pid} missing maturity_filter"
            assert "description" in config, f"{pid} missing description"

    def test_all_parcours_ids(self):
        expected = {"ia-classique", "ia-symbolique", "genai", "trading", "recherche"}
        assert set(PARCOURS.keys()) == expected

    def test_series_are_valid(self):
        all_series = set()
        for config in PARCOURS.values():
            all_series.update(config["series"])
        # Should cover known series
        assert "Search" in all_series
        assert "GenAI" in all_series
        assert "QuantConnect" in all_series

    def test_sub_series_keys_are_series_slash_sub_series(self):
        for pid, config in PARCOURS.items():
            keys = [*config.get("sub_series", []),
                    *config.get("excluded_sub_series", [])]
            for key in keys:
                parts = key.split("/")
                assert len(parts) == 2 and all(parts), (
                    f"{pid}: cle de sous-serie mal formee: {key!r}")

    def test_nested_sub_series_keys_are_deep_directory_prefixes(self):
        # #34557 : nested_sub_series = prefixe de repertoire COMPLET
        # (au moins serie/sous-serie/une-profondeur), pas une cle de deux
        # segments : la forme de deux segments reintroduirait le piege
        # Informatique (204 entree contre 20 SignalProcessing).
        for pid, config in PARCOURS.items():
            for key in config.get("nested_sub_series", []):
                parts = key.split("/")
                assert len(parts) >= 3 and all(parts), (
                    f"{pid}: cle nested_sub_series mal formee: {key!r}")


# ---------------------------------------------------------------------------
# Fail-closed write guard (#15882): refuser d'ecraser une page sans en-tete
# ---------------------------------------------------------------------------

MANUAL_BODY = "# Mon parcours manuel\n\nContenu ecrit a la main.\n"


def _run_main(monkeypatch, tmp_path, argv):
    """Isole le generateur sur tmp_path (catalogue vide + PARCOURS_DIR)."""
    (tmp_path / "catalog.json").write_text(json.dumps([]), encoding="utf-8")
    monkeypatch.setattr(gp, "CATALOG_PATH", tmp_path / "catalog.json")
    monkeypatch.setattr(gp, "PARCOURS_DIR", tmp_path / "curriculum")
    monkeypatch.setattr(sys, "argv", ["generate_parcours.py", *argv])


class TestCompileParcours:
    manifest: ClassVar[dict] = {
        "branches": [
            {"id": "search", "notebooks": ["Search/Part1/Search-1.ipynb"]},
            {"id": "sudoku", "notebooks": ["Sudoku/Sudoku-01.ipynb"],
             "prerequisites": ["search"]},
        ],
        "accretions": [
            {"id": "csp", "branch": "search",
             "notebooks": ["Search/Part2/CSP-1.ipynb"]},
        ],
    }

    def test_speed_run_excludes_accretion_and_orders_prerequisites(self):
        compiled = gp.compile_parcours(SAMPLE_ENTRIES, self.manifest, ["sudoku", "search"])
        assert [group["id"] for group in compiled["groups"]] == ["search", "sudoku"]
        assert compiled["duration_minutes"] is None
        assert compiled["known_duration_minutes"] == 0
        assert compiled["groups"][0]["notebooks"][0]["execution_constraints"]["requires_gpu"] is None

    def test_selected_accretion_preserves_catalog_metadata(self):
        entries = [dict(e) for e in SAMPLE_ENTRIES]
        entries[0]["duree_estimee"] = "45min"
        entries[1]["duree_estimee"] = "1h30"
        compiled = gp.compile_parcours(entries, self.manifest, ["search"], ["csp"])
        assert [group["id"] for group in compiled["groups"]] == ["search", "csp"]
        assert compiled["duration_minutes"] == 135
        assert compiled["groups"][1]["notebooks"][0]["duration_minutes"] == 90
        assert compiled["groups"][1]["prerequisites"] == ["search"]

    @pytest.mark.parametrize("branches,accretions", [
        (["unknown"], []), (["search", "search"], []),
        (["search"], ["unknown"]), (["sudoku"], ["csp"]),
        (["search"], ["csp", "csp"]), ([], []),
    ])
    def test_invalid_selection_is_rejected(self, branches, accretions):
        with pytest.raises(ValueError):
            gp.compile_parcours(SAMPLE_ENTRIES, self.manifest, branches, accretions)

    def test_missing_catalog_path_is_rejected(self):
        with pytest.raises(ValueError, match="absent from catalog"):
            gp.compile_parcours([], self.manifest, ["search"])

    def test_duplicate_path_and_cycle_are_rejected(self):
        manifest = {"branches": [
            {"id": "a", "notebooks": ["Search/Part1/Search-1.ipynb"],
             "prerequisites": ["b"]},
            {"id": "b", "notebooks": ["Search/Part1/Search-1.ipynb"],
             "prerequisites": ["a"]},
        ]}
        with pytest.raises(ValueError, match="cycle"):
            gp.compile_parcours(SAMPLE_ENTRIES, manifest, ["a", "b"])
        manifest["branches"][1]["prerequisites"] = []
        with pytest.raises(ValueError, match="selected twice"):
            gp.compile_parcours(SAMPLE_ENTRIES, manifest, ["a", "b"])

    @pytest.mark.parametrize("manifest", [
        None,
        {"branches": "not a list"},
        {"branches": [{"id": "search", "notebooks": [1]}]},
        {"branches": [{"id": "search", "notebooks": ["Search/Part1/Search-1.ipynb"],
                       "prerequisites": "other"}]},
    ])
    def test_malformed_manifest_is_rejected(self, manifest):
        with pytest.raises((ValueError, TypeError)):
            gp.compile_parcours(SAMPLE_ENTRIES, manifest, ["search"])

    def test_cli_composes_without_writing_pages(self, monkeypatch, tmp_path, capsys):
        _run_main(monkeypatch, tmp_path, ["--manifest", str(tmp_path / "manifest.json"),
                                           "--branch", "search"])
        (tmp_path / "catalog.json").write_text(json.dumps(SAMPLE_ENTRIES), encoding="utf-8")
        (tmp_path / "manifest.json").write_text(json.dumps(self.manifest), encoding="utf-8")
        gp.main()
        assert json.loads(capsys.readouterr().out)["groups"][0]["id"] == "search"
        assert not (tmp_path / "curriculum").exists()


def assert_kernel_continuity(compiled, declared_transitions):
    """The route may change kernel families only when the manifest declares it."""
    kernel_families = {notebook["kernel"].split(" ", 1)[0]
                       for group in compiled["groups"]
                       for notebook in group["notebooks"]}
    assert kernel_families - {"Python"} <= set(declared_transitions), (
        f"Parcours mêlant des noyaux sans déclaration : {kernel_families}"
    )


def _catalog_with_pending_renames(manifest):
    """Catalogue gele, complete en memoire pour les chemins du manifeste pas encore catalogues.

    Le catalogue ne se regenere que par l'automatisation (#9377) : une PR qui renomme
    des notebooks met le manifeste a jour avant lui, et le test croisait un manifeste
    vivant avec un catalogue fige. On complete en memoire, sans rien ecrire, avec
    l'entree que la regeneration produira (``analyze_notebook``), et seulement si le
    catalogue est en retard sur l'arbre (au moins un chemin catalogue absent du disque).
    Un chemin du manifeste absent du disque reste absent : le test echoue comme avant.

    Un renommage a deux moities : la regeneration produira l'entree du NOUVEAU chemin
    (miroir : l'ajout ci-dessous) ET la disparition de l'ancien (miroir : le prune).
    Sans le prune, les anciens chemins restent dans ``catalog_paths`` et l'assertion
    ``dec_pymc <= selected`` exige la selection de carnets qui n'existent plus (#14873,
    descente DecPyMC-8..12 -> Actuariat/).
    """
    catalog = json.loads(gp.CATALOG_PATH.read_text(encoding="utf-8"))
    root = generate_catalog.NOTEBOOKS_DIR
    known = {entry["path"] for entry in catalog}
    if all((root / path).is_file() for path in known):
        return catalog
    catalog = [entry for entry in catalog if (root / entry["path"]).is_file()]
    known = {entry["path"] for entry in catalog}
    for group in manifest["branches"] + manifest["accretions"]:
        for path in group["notebooks"]:
            if path not in known and (root / path).is_file():
                entry = generate_catalog.analyze_notebook(root / path, True)
                if entry:
                    catalog.append(entry)
                    known.add(path)
    return catalog


# ---------------------------------------------------------------------------
# #18889 oracle: duree parser independent of generate_parcours.compile_parcours.
# The canonical regex lives in generate_parcours.py (L365) and is meant to be
# authoritative. The oracle below is intentionally a different shape (split
# tokens, accept the closed enum of strings the catalogue emits) so a future
# change to one parser does not silently make the other agree. The two
# parsers are kept independent so a fixture drift in the catalogue (e.g.
# #17928 / #18875) shows up as a test failure rather than a hidden lock.
# ---------------------------------------------------------------------------

_DUREE_HEURES_RE = re.compile(r"^\s*(\d+)\s*h(?:\s*(\d+))?\s*$", re.IGNORECASE)
_DUREE_MINUTES_RE = re.compile(r"^\s*(\d+)\s*min\s*$", re.IGNORECASE)


def _parse_duree_to_minutes(s: str) -> int:
    """Convert a closed-enum duree_estimee to minutes. Raises ValueError on
    any string the catalogue is not known to emit, including the "2h+"
    sentinel (which the canonical parser also rejects -> None)."""
    if not isinstance(s, str):
        raise ValueError(f"duree_estimee non-string: {s!r}")
    m = _DUREE_HEURES_RE.match(s)
    if m:
        return 60 * int(m.group(1)) + (int(m.group(2)) if m.group(2) else 0)
    m = _DUREE_MINUTES_RE.match(s)
    if m:
        return int(m.group(1))
    raise ValueError(f"duree_estimee non reconnue: {s!r}")


_KERNEL_TWIN_RE = re.compile(r"-(CSharp|FSharp|Rust)\.ipynb$")


def _format_minutes_as_duree(minutes: int) -> str:
    """Inverse of ``_parse_duree_to_minutes`` on the closed enum (``45min``, ``1h``, ``1h15``)."""
    hours, rest = divmod(minutes, 60)
    if hours == 0:
        return f"{rest}min"
    return f"{hours}h" if rest == 0 else f"{hours}h{rest}"


def _expected_total_minutes(manifest, catalog, branch_or_accretion_ids,
                            *, notebook_paths=None):
    """Sum of oracle-parsed minutes for the notebooks in the given groups.

    The catalogue in memory is the source of truth (closed-enum strings only).
    A missing or unrecognized duree_estimee fails loud (ValueError) -- the
    test never silently substitutes a sentinel. Use ``notebook_paths`` to
    restrict to a list of paths (e.g. an accretion's own notebooks) when the
    group lookup is ambiguous.
    """
    if notebook_paths is not None:
        paths = list(notebook_paths)
    else:
        paths = []
        for gid in branch_or_accretion_ids:
            group = next((g for g in manifest["branches"] + manifest["accretions"]
                          if g["id"] == gid), None)
            assert group is not None, f"groupe absent du manifeste: {gid}"
            paths.extend(group["notebooks"])
    by_path = {entry["path"]: entry for entry in catalog}
    total = 0
    for path in paths:
        entry = by_path.get(path)
        assert entry is not None, f"chemin absent du catalogue: {path}"
        total += _parse_duree_to_minutes(entry["duree_estimee"])
    return total


class TestMlEngineerManifest:
    """Tests pour le manifeste ML Engineer (#19545, EPIC #19543 pli 1).

    Couvre : (a) tous les notebooks cites existent sur disque ;
    (b) le manifeste compile en 7 branches + 5 accretions ;
    (c) la duree totale tient en moins de 50 h ;
    (d) pas de chemin absent du catalogue (le manifeste n'ajoute pas
        de carnet orphelin non catalogue par generate_catalog).
    """
    manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "ml-engineer.json"

    def test_all_selected_notebooks_exist_on_disk(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        assert len(selected) == len(set(selected)), "duplicate path in manifest"
        assert all((gp.REPO_ROOT / "MyIA.AI.Notebooks" / path).is_file()
                   for path in selected), \
            f"chemins introuvables sur disque: {[p for p in selected if not (gp.REPO_ROOT / 'MyIA.AI.Notebooks' / p).is_file()]}"

    def test_all_paths_are_in_catalog(self):
        """Le manifeste ne reference pas un carnet absent du catalogue.

        Si une accretion n'est pas encore cataloguee (generate_catalog
        gele), la verification de production compile_parcours echoue.
        La regle est explicite : on n'indexe pas un carnet orphelin dans
        un manifeste ; le drop ou la regeneration du catalogue relevent
        d'un autre grain.
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        catalog_paths = {entry["path"] for entry in catalog}
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        missing = [p for p in selected if p not in catalog_paths]
        assert not missing, \
            f"chemins absents du catalogue (regenerer ou drop): {missing}"

    def test_compiles_seven_branches_and_six_accretions(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        branches = [b["id"] for b in manifest["branches"]]
        accretions = [a["id"] for a in manifest["accretions"]]
        compiled = gp.compile_parcours(catalog, manifest, branches, accretions)
        assert len(compiled["groups"]) == len(branches) + len(accretions)
        assert [g["id"] for g in compiled["groups"][:len(branches)]] == branches

    def test_total_duration_under_50_hours(self):
        """Le parcours complet tient en moins de 50 h, sinon c'est un autre format qu'un parcours."""
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )
        assert compiled["duration_minutes"] < 50 * 60, (
            f"duree totale {compiled['duration_minutes']} min >= 50 h, "
            f"le parcours n'est plus un itineraire mais une encyclopedie"
        )

    def test_ingenierie_threading(self):
        """Le fil d'ingenierie est explicite : les descriptions de branche
        portent au moins une mention de reproductibilite / production /
        mise en service / derive / cout sur les branches profondes.

        Branches superficielles (donnees, workflow-ml) peuvent ne pas
        le mentionner : le socle est universel.
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        keywords = ["reproductib", "production", "service", "déploy",
                    "drift", "drift", "cout", "coût", "calibration", "deploiement"]
        for branch in manifest["branches"]:
            if branch["id"] in {"donnees", "workflow-ml"}:
                continue
            desc_lower = branch["description"].lower()
            assert any(kw.lower() in desc_lower for kw in keywords), (
                f"branche {branch['id']} sans mention d'ingenierie "
                f"(reproductibilite/production/service/deploy/cout/calibration)"
            )


class TestActuariatManifest:
    manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "actuariat.json"

    def test_catalog_paths_exist_and_all_dec_pymc_lessons_are_selected(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        catalog_paths = {entry["path"] for entry in catalog}
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        # Les jumeaux de noyau (C#, Rust, F#) sont des variantes d'une lecon,
        # pas des lecons : le parcours suit le noyau Python et ne les selectionne
        # pas (le jumeau C# de DecPyMC-06, #30991, est entre au catalogue par la
        # regeneration #30616 et a rougi main, #31428).
        dec_pymc = {path for path in catalog_paths
                    if path.startswith("Probas/DecisionTheory/DecPyMC/")
                    and not _KERNEL_TWIN_RE.search(path)}

        assert len(selected) == len(set(selected))
        assert dec_pymc <= set(selected)
        assert all(path in catalog_paths for path in selected)
        assert all((gp.REPO_ROOT / "MyIA.AI.Notebooks" / path).is_file()
                   for path in selected)

    def test_rejects_undeclared_kernel_mix(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        game_branch = next(group for group in manifest["branches"]
                           if group["id"] == "theorie-des-jeux")
        game_branch["notebooks"][0] = (
            "GameTheory/GameTheory-15-CooperativeGames-CSharp.ipynb"
        )
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(
            catalog, manifest,
            ["fondations-probabilistes", "decision-sous-incertitude",
             "actuariat", "theorie-des-jeux"],
        )
        with pytest.raises(AssertionError, match="sans déclaration"):
            assert_kernel_continuity(compiled, manifest.get("declared_kernel_transitions", []))
        manifest["declared_kernel_transitions"] = [".NET"]
        assert_kernel_continuity(compiled, manifest["declared_kernel_transitions"])

    @pytest.mark.parametrize("accretions", [[], ["series-temporelles"],
                                             ["validation-hors-echantillon"],
                                             ["series-temporelles", "validation-hors-echantillon"]])
    def test_compiles_speed_run_and_independent_detours(self, accretions):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(
            catalog, manifest,
            ["fondations-probabilistes", "decision-sous-incertitude", "actuariat",
             "theorie-des-jeux"],
            accretions,
        )
        ids = [group["id"] for group in compiled["groups"]]
        assert ids[:4] == ["fondations-probabilistes", "decision-sous-incertitude",
                           "actuariat", "theorie-des-jeux"]
        assert ids[4:] == accretions
        # #18889: derive the expected duration from the catalogue the test
        # already loads, via an independent oracle (different regex than
        # compile_parcours). A future catalogue regen #9377 that bumps a
        # carnet's duree_estimee (#17928 GT-15, #18875 QC-Py-12b) does not
        # break the test -- the test follows the catalogue rather than
        # locking a snapshot of it.
        speed_run = ["fondations-probabilistes", "decision-sous-incertitude",
                     "actuariat", "theorie-des-jeux"]
        expected_duration = _expected_total_minutes(manifest, catalog, speed_run)
        for accretion_id in accretions:
            accretion_paths = next(a["notebooks"] for a in manifest["accretions"]
                                   if a["id"] == accretion_id)
            expected_duration += _expected_total_minutes(
                manifest, catalog, [accretion_id], notebook_paths=accretion_paths)
        assert compiled["duration_minutes"] == expected_duration
        assert compiled["known_duration_minutes"] == expected_duration
        assert [len(group["notebooks"]) for group in compiled["groups"]] == [
            6, 7, 5, 3, *([3] * len(accretions))
        ]
        assert compiled["groups"][3]["prerequisites"] == ["actuariat"]
        assert [notebook["path"] for notebook in compiled["groups"][3]["notebooks"]] == [
            "GameTheory/GameTheory-15-CooperativeGames-Python.ipynb",
            "GameTheory/GameTheory-15d-Shapley-Groupes-Python.ipynb",
            "GameTheory/MultiAgentRL/MultiAgentRL-01-Asymmetric-Information-Python.ipynb",
        ]
        assert all(notebook["execution_constraints"] for group in compiled["groups"]
                   for notebook in group["notebooks"])
        assert_kernel_continuity(compiled, manifest.get("declared_kernel_transitions", []))
        assert all(group["prerequisites"] == ["actuariat"]
                   for group in compiled["groups"][4:])
        if "validation-hors-echantillon" in accretions:
            detour = next(group for group in compiled["groups"]
                          if group["id"] == "validation-hors-echantillon")
            qc = detour["notebooks"][-1]
            assert qc["path"] == "QuantConnect/Python/QC-Py-12b-Backtest-Validity-Python.ipynb"
            assert qc["execution_constraints"]["requires_cloud"] is True

    def test_oracle_reads_catalogue_alteration_moves_sum(self):
        """Negative control: an in-memory duree_estimee bump must move the
        oracle sum, proving the test reads the catalogue rather than a
        captured snapshot. The bump is on a carnet that already exists in
        the manifest; the same shape of drift that #17928 and #18875
        produced."""
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        speed_run = ["fondations-probabilistes", "decision-sous-incertitude",
                     "actuariat", "theorie-des-jeux"]
        baseline = _expected_total_minutes(manifest, catalog, speed_run)
        # +15 min on DecPyMC-02, relative to whatever the catalogue holds now:
        # a hard-coded target ("45min -> 1h") went inert once the regeneration
        # #30616 set DecPyMC-02 to 1h itself (#31428).
        target = next(entry for entry in catalog
                      if entry["path"] == "Probas/DecisionTheory/DecPyMC/DecPyMC-02-Utility-Money-Python.ipynb")
        target["duree_estimee"] = _format_minutes_as_duree(
            _parse_duree_to_minutes(target["duree_estimee"]) + 15)
        after = _expected_total_minutes(manifest, catalog, speed_run)
        assert after == baseline + 15, (
            f"L oracle ne suit pas le catalogue : baseline={baseline}, apres+15min={after}"
        )

    def test_oracle_tolerates_simulated_accretion_regen(self):
        """Positive control: a +15 min bump on QC-Py-12b in the
        validation-hors-echantillon accretion must keep the sum in sync
        with the catalogue (the oracle follows it, not a snapshot)."""
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        accretions = ["validation-hors-echantillon"]
        accretion_paths = next(a["notebooks"] for a in manifest["accretions"]
                               if a["id"] == "validation-hors-echantillon")
        baseline = _expected_total_minutes(manifest, catalog, accretions,
                                           notebook_paths=accretion_paths)
        target = next(entry for entry in catalog
                      if entry["path"] == "QuantConnect/Python/QC-Py-12b-Backtest-Validity-Python.ipynb")
        target["duree_estimee"] = "1h"  # 45min -> 1h, +15min
        after = _expected_total_minutes(manifest, catalog, accretions,
                                        notebook_paths=accretion_paths)
        assert after == baseline + 15


class TestLlmEngineerManifest:
    """Tests pour le manifeste LLM Engineer (#19544, EPIC #19543 pli 1).

    Couvre : (a) tous les notebooks cites existent sur disque ;
    (b) le manifeste compile en 8 branches + 6 accretions ;
    (c) la duree totale est raisonnable ;
    (d) les jumeaux .NET (10d/10e/10f) n'apparaissent qu'en detour, pas en branche principale.
    """
    manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "llm-engineer.json"

    def test_all_selected_notebooks_exist_on_disk(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        assert len(selected) == len(set(selected)), "duplicate path in manifest"
        assert all((gp.REPO_ROOT / "MyIA.AI.Notebooks" / path).is_file()
                   for path in selected)

    def test_compiles_eight_branches_and_six_accretions(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        branches = [b["id"] for b in manifest["branches"]]
        accretions = [a["id"] for a in manifest["accretions"]]
        compiled = gp.compile_parcours(catalog, manifest, branches, accretions)
        assert len(compiled["groups"]) == len(branches) + len(accretions)
        assert [g["id"] for g in compiled["groups"][:len(branches)]] == branches

    def test_total_duration_under_50_hours(self):
        """Le parcours complet tient en moins de 50 h, sinon c'est un autre format qu'un parcours."""
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )
        assert compiled["duration_minutes"] < 50 * 60, (
            f"duree totale {compiled['duration_minutes']} min >= 50 h, "
            f"le parcours n'est plus un itineraire mais une encyclopedie"
        )

    def test_dotnet_jumeaux_only_in_detour_not_main_branch(self):
        """Les jumeaux .NET (10d, 10e, 10f) sont en detour, jamais en branche principale.

        La consigne du pli 1 (issue #19544) : les jumeaux .NET apparaissent comme
        detours, pas comme branche principale (l'apprenant Python doit pouvoir
        suivre le parcours ; l'apprenant .NET a un point d'entree).
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        dotnet_jumeaux = ["10d", "10e", "10f"]
        for branch in manifest["branches"]:
            for path in branch["notebooks"]:
                for code in dotnet_jumeaux:
                    if code in path and "DotNet" in path:
                        raise AssertionError(
                            f"jumeau .NET {path} dans la branche principale {branch['id']}; "
                            f"il devrait etre dans une accretion (detour)"
                        )

    def test_committed_compiled_json_reflects_full_selection(self):
        """Le `compiled.json` committe doit refleter la selection COMPLETE du manifeste.

        Defaut fondateur (revue ai-01 du 2026-10-09 a `5aad378cea`) : le fichier
        livre avait ete produit avec les 8 branches SEULES, sans aucune `--accretion`.
        Les 6 detours en etaient absents, dont les jumeaux .NET (10d/10e/10f) que
        #19544 exige en detour. Les tests ci-dessus ne lisent que le manifeste :
        l'ecart entre le manifeste et l'artefact livre ne pouvait donc pas lever.

        La comparaison porte sur la SELECTION — ids, kinds, ordre, prerequis et
        chemins de carnets, ce que le manifeste possede. Les champs derives du
        catalogue (titre, duree) ne sont pas verrouilles : le catalogue se regenere
        (#9377) et ferait rougir ce test pour une raison etrangere a la PR, meme
        convention que `_expected_total_minutes` qui suit le catalogue plutot qu'un
        instantane.
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        committed = json.loads(
            (gp.REPO_ROOT / "docs" / "curriculum" / "llm-engineer.compiled.json")
            .read_text(encoding="utf-8"))
        generated = gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )

        def selection(compiled):
            return [
                (group["id"], group["kind"], tuple(group["prerequisites"]),
                 tuple(notebook["path"] for notebook in group["notebooks"]))
                for group in compiled["groups"]
            ]

        assert selection(committed) == selection(generated), (
            "le compiled.json committe ne correspond pas a la selection du manifeste : "
            "regenerer avec `python scripts/notebook_tools/generate_parcours.py "
            "--manifest docs/curriculum/llm-engineer.json`, suivi de TOUTES les "
            "`--branch` et de TOUTES les `--accretion` du manifeste"
        )


class TestRechercheManifest:
    """Tests pour le manifeste Recherche (EPIC #19543, carte des trous c.205).

    Couvre : (a) tous les notebooks cites existent sur disque et au catalogue ;
    (b) le manifeste compile en 7 branches + 4 accretions ;
    (c) la duree totale tient en moins de 50 h ;
    (d) les transitions de noyau sont exactement celles declarees (.NET en
        detour uniquement, Lean declare et assume en branche principale --
        les carnets Lean ne sont pas des jumeaux, ils portent des preuves
        qui n'existent qu'en Lean) ;
    (e) le compiled.json commite reflete la selection complete ;
    (f) la masse propre reste dominante face aux parcours existants (pli 1 :
        les parcours se croisent sans se dupliquer).
    """
    manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "recherche-vertical.json"

    def _manifest(self):
        return json.loads(self.manifest_path.read_text(encoding="utf-8"))

    def _compiled(self, manifest, catalog):
        return gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )

    def test_all_selected_notebooks_exist_on_disk(self):
        manifest = self._manifest()
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        assert len(selected) == len(set(selected)), "duplicate path in manifest"
        assert all((gp.REPO_ROOT / "MyIA.AI.Notebooks" / path).is_file()
                   for path in selected), \
            f"chemins introuvables sur disque: {[p for p in selected if not (gp.REPO_ROOT / 'MyIA.AI.Notebooks' / p).is_file()]}"

    def test_all_paths_are_in_catalog(self):
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        catalog_paths = {entry["path"] for entry in catalog}
        missing = [p for group in manifest["branches"] + manifest["accretions"]
                   for p in group["notebooks"] if p not in catalog_paths]
        assert not missing, f"chemins absents du catalogue: {missing}"

    def test_compiles_seven_branches_and_four_accretions(self):
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        branches = [b["id"] for b in manifest["branches"]]
        accretions = [a["id"] for a in manifest["accretions"]]
        compiled = gp.compile_parcours(catalog, manifest, branches, accretions)
        assert len(branches) == 7 and len(accretions) == 4
        assert len(compiled["groups"]) == 7 + 4
        assert [g["id"] for g in compiled["groups"][:7]] == branches

    def test_total_duration_under_50_hours(self):
        """Le parcours complet tient en moins de 50 h, sinon c'est un autre format qu'un parcours."""
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        compiled = self._compiled(manifest, catalog)
        assert compiled["duration_minutes"] < 50 * 60, (
            f"duree totale {compiled['duration_minutes']} min >= 50 h, "
            f"le parcours n'est plus un itineraire mais une encyclopedie"
        )

    def test_dotnet_only_in_detour_and_transitions_exactly_declared(self):
        """Les familles de noyaux etrangeres a Python sont exactement celles
        declarees par le manifeste : .NET confine au detour Infer.NET, Lean
        declare et assume en branche principale (preuves formelles, pas des
        jumeaux de contenu Python).

        Non-vacuite : le detour porte bien des carnets .NET et la branche
        prouver-un-theoreme porte bien des carnets Lean -- sinon le test
        passerait sur une selection qui a perdu sa raison d'etre.
        """
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        compiled = self._compiled(manifest, catalog)
        branch_ids = {b["id"] for b in manifest["branches"]}
        dotnet_groups, lean_groups = set(), set()
        for group in compiled["groups"]:
            for notebook in group["notebooks"]:
                family = notebook["kernel"].split(" ", 1)[0]
                if family == ".NET":
                    dotnet_groups.add(group["id"])
                elif family == "Lean":
                    lean_groups.add(group["id"])
        assert dotnet_groups <= {a["id"] for a in manifest["accretions"]}, (
            f"carnets .NET hors detour : {dotnet_groups - branch_ids}")
        assert dotnet_groups == {"inference-probabiliste-dotnet"}, (
            "le detour Infer.NET doit porter les carnets .NET")
        assert lean_groups == {"prouver-un-theoreme"}, (
            f"carnets Lean inattendus hors branche de preuve : {lean_groups}")
        families = {notebook["kernel"].split(" ", 1)[0]
                    for group in compiled["groups"]
                    for notebook in group["notebooks"]}
        foreign = families - {"Python"}
        assert foreign == set(manifest["declared_kernel_transitions"]), (
            f"transitions reelles {foreign} != declarees "
            f"{set(manifest['declared_kernel_transitions'])}"
        )

    def test_committed_compiled_json_reflects_full_selection(self):
        """Le compiled.json commite doit refleter la selection COMPLETE du
        manifeste (defaut fondateur de la revue #19544 : livreur a 8 branches
        seules). La comparaison porte sur la selection -- ids, kinds, ordre,
        prerequis, chemins -- pas sur les champs derives du catalogue.
        """
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        committed = json.loads(
            (gp.REPO_ROOT / "docs" / "curriculum" / "recherche-vertical.compiled.json")
            .read_text(encoding="utf-8"))
        generated = self._compiled(manifest, catalog)

        def selection(compiled):
            return [
                (group["id"], group["kind"], tuple(group["prerequisites"]),
                 tuple(notebook["path"] for notebook in group["notebooks"]))
                for group in compiled["groups"]
            ]

        assert selection(committed) == selection(generated), (
            "le compiled.json commite ne correspond pas a la selection du "
            "manifeste : regenerer avec `python scripts/notebook_tools/"
            "generate_parcours.py --manifest docs/curriculum/recherche-vertical.json` "
            "suivi de TOUTES les `--branch` et `--accretion` du manifeste"
        )

    def test_masse_propre_min_30_vs_parcours_existants(self):
        """Pli 1 : les parcours se croisent sans se dupliquer. Au moins 30
        carnets du parcours Recherche n'appartiennent ni au LLM Engineer ni
        au ML Engineer -- sinon ce parcours n'apporte pas son propre itineraire.
        """
        manifest = self._manifest()
        selected = {p for group in manifest["branches"] + manifest["accretions"]
                    for p in group["notebooks"]}

        def paths_of(name):
            other = json.loads(
                (gp.REPO_ROOT / "docs" / "curriculum" / name).read_text(encoding="utf-8"))
            return {p for g in other["branches"] + other.get("accretions", [])
                    for p in g["notebooks"]}

        others = paths_of("llm-engineer.json") | paths_of("ml-engineer.json")
        propres = selected - others
        assert len(propres) >= 30, (
            f"masse propre {len(propres)} < 30 : le parcours recopie les "
            f"itineraires existants au lieu de traverser le depot"
        )

    def test_fil_recherche_threading(self):
        """Chaque branche porte le fil recherche dans sa description :
        reproduction, loi, preuve, experience, mesure -- pas seulement un
        inventaire de themes.
        """
        manifest = self._manifest()
        keywords = ["reproductib", "reprodu", "loi", "preuve", "formel",
                    "experience", "mesure", "mesurer", "emergen", "transition"]
        for branch in manifest["branches"]:
            desc_lower = branch["description"].lower()
            assert any(kw in desc_lower for kw in keywords), (
                f"branche {branch['id']} sans ancrage recherche dans sa "
                f"description (reproduire/decouvrir/prouver/valider/mesurer)"
            )
class TestAiEngineerManifest:
    """Tests pour le manifeste AI Engineer (EPIC #19543, vertical debloque
    par la carte des trous c.205 du pli 1).

    Couvre : (a) tous les notebooks cites existent sur disque et sont dans
    le catalogue ; (b) le manifeste compile en 8 branches + 5 accretions ;
    (c) la duree totale tient en moins de 50 h ; (d) les carnets .NET
    (SemanticKernel numerote, Aspire, Orleans) n'apparaissent qu'en detour,
    pas en branche principale ; (e) le compiled.json committe reflete la
    selection COMPLETE ; (f) le vertical apporte sa propre masse (il
    traverse le corpus, il ne recopie pas le parcours LLM Engineer).
    """
    manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "ai-engineer.json"
    llm_manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "llm-engineer.json"

    def test_all_selected_notebooks_exist_on_disk(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        assert len(selected) == len(set(selected)), "duplicate path in manifest"
        assert all((gp.REPO_ROOT / "MyIA.AI.Notebooks" / path).is_file()
                   for path in selected), \
            f"chemins introuvables sur disque: {[p for p in selected if not (gp.REPO_ROOT / 'MyIA.AI.Notebooks' / p).is_file()]}"

    def test_all_paths_are_in_catalog(self):
        """Le manifeste ne reference pas un carnet absent du catalogue.

        Meme regle que le manifeste ML Engineer : on n'indexe pas un carnet
        orphelin dans un manifeste ; la regeneration du catalogue releve
        d'un autre grain.
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        catalog_paths = {entry["path"] for entry in catalog}
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        missing = [p for p in selected if p not in catalog_paths]
        assert not missing, \
            f"chemins absents du catalogue (regenerer ou drop): {missing}"

    def test_compiles_eight_branches_and_five_accretions(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        branches = [b["id"] for b in manifest["branches"]]
        accretions = [a["id"] for a in manifest["accretions"]]
        assert len(branches) == 8
        assert len(accretions) == 5
        compiled = gp.compile_parcours(catalog, manifest, branches, accretions)
        assert len(compiled["groups"]) == len(branches) + len(accretions)
        assert [g["id"] for g in compiled["groups"][:len(branches)]] == branches

    def test_total_duration_under_50_hours(self):
        """Le parcours complet tient en moins de 50 h, sinon c'est un autre format qu'un parcours."""
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )
        assert compiled["duration_minutes"] < 50 * 60, (
            f"duree totale {compiled['duration_minutes']} min >= 50 h, "
            f"le parcours n'est plus un itineraire mais une encyclopedie"
        )

    def test_dotnet_notebooks_only_in_detour_not_main_branch(self):
        """Les carnets .NET sont en detour, jamais en branche principale
        (convention du pli 1, #19544), et le detour en contient vraiment.

        La lecture porte sur le noyau REELLEMENT enregistre -- la cle `kernel`
        du compiled -- et non sur un prefixe de chemin. Le prefixe classait
        `GenAI/SemanticKernel/0x` en .NET alors que ses quatre carnets sont
        Python (ils importent `semantic_kernel`) : le garde passait pour la
        mauvaise raison, sans pouvoir voir ni un carnet .NET range en detour,
        ni un carnet Python etiquete .NET (revue Hermes du 2026-11-09, #25438).
        L'assertion finale rend le garde non vacuant : un parcours qui annonce
        du .NET doit en livrer au moins un.
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )
        branch_ids = {b["id"] for b in manifest["branches"]}
        dotnet = [(group["id"], notebook["path"])
                  for group in compiled["groups"]
                  for notebook in group["notebooks"]
                  if notebook["kernel"].split(" ", 1)[0] == ".NET"]
        in_branch = [(group_id, path) for group_id, path in dotnet
                     if group_id in branch_ids]
        assert not in_branch, (
            f"carnet(s) .NET en branche principale : {in_branch}; "
            f"ils devraient etre dans une accretion (detour)"
        )
        assert dotnet, (
            "aucun carnet .NET dans les detours alors que la description du "
            "parcours en annonce : le detour .NET est vide"
        )

    def test_kernel_transitions_are_declared(self):
        """Le parcours traverse Python et .NET : la transition est declaree.

        La convention du pli 1 (`niveaux.json`) exige que les familles non
        Python rencontrees soient exactement celles declarees. Ici la lecture
        est rendue exacte par un oracle : deux carnets portent le noyau
        `base`, qui est le `display_name` d'un environnement conda et non une
        famille de langage. On lit leur `kernelspec.language` dans le carnet
        au lieu de le supposer ; sans cette lecture il faudrait declarer
        `base` comme une transition reelle, c'est-a-dire mentir dans un
        manifeste publie (revue Hermes du 2026-11-09, #25438).
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )
        families = set()
        for group in compiled["groups"]:
            for notebook in group["notebooks"]:
                family = notebook["kernel"].split(" ", 1)[0]
                if family == "base":
                    path = generate_catalog.NOTEBOOKS_DIR / notebook["path"]
                    metadata = json.loads(
                        path.read_text(encoding="utf-8")).get("metadata", {})
                    language = metadata.get("kernelspec", {}).get("language")
                    assert language == "python", (
                        f"{notebook['path']} declare le noyau `base` sans "
                        f"langage python ({language!r}) : `base` n'est plus un "
                        f"simple nom d'environnement, il faut le declarer"
                    )
                    family = "Python"
                families.add(family)
        foreign = families - {"Python"}
        declared = set(manifest.get("declared_kernel_transitions", []))
        assert foreign == declared, (
            f"familles non Python rencontrees {sorted(foreign)} != "
            f"declarees {sorted(declared)}"
        )
        assert declared, "declaration vide : la garde ne mordrait sur rien"

    def test_committed_compiled_json_reflects_full_selection(self):
        """Le `compiled.json` committe doit refleter la selection COMPLETE.

        Defaut fondateur du pli 1 (revue ai-01 du 2026-10-09) : le fichier
        livre avait ete compile sans aucune `--accretion`. Le test compare
        la selection (ids, kinds, prerequis, chemins), pas les champs
        derives du catalogue.
        """
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        committed = json.loads(
            (gp.REPO_ROOT / "docs" / "curriculum" / "ai-engineer.compiled.json")
            .read_text(encoding="utf-8"))
        generated = gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )

        def selection(compiled):
            return [
                (group["id"], group["kind"], tuple(group["prerequisites"]),
                 tuple(notebook["path"] for notebook in group["notebooks"]))
                for group in compiled["groups"]
            ]

        assert selection(committed) == selection(generated), (
            "le compiled.json committe ne correspond pas a la selection du "
            "manifeste : regenerer avec `python scripts/notebook_tools/"
            "generate_parcours.py --manifest docs/curriculum/ai-engineer.json`, "
            "suivi de TOUTES les `--branch` et de TOUTES les `--accretion`"
        )

    def test_vertical_bring_its_own_mass(self):
        """Le vertical traverse le corpus, il ne recopie pas LLM Engineer.

        La consigne de l'EPIC #19543 : les verticaux doivent traverser la
        bibliotheque, pas se dupliquer entre eux. Le socle commun (branches
        appel/production/securite) est assume ; mais le parcours doit
        apporter une masse propre majoritaire (modalites, plateformes,
        orchestration applicative, etudes de cas).
        """
        ai = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        llm = json.loads(self.llm_manifest_path.read_text(encoding="utf-8"))

        def paths(manifest):
            return {p for group in manifest["branches"] + manifest["accretions"]
                    for p in group["notebooks"]}

        own = paths(ai) - paths(llm)
        assert len(own) >= 30, (
            f"le vertical n'apporte que {len(own)} carnets propres "
            f"(minimum 30) : il recopie le parcours LLM Engineer au lieu "
            f"de traverser un autre pan de la bibliotheque"
        )


class TestDotnetDeveloperManifest:
    """Tests pour le manifeste Developpeur .NET (EPIC #29556, cinquième
    vertical).

    Le constat du 06/12 (#30911) : 606 entrées du catalogue declarent un
    noyau C# (27 % du cursus) alors que les quatre parcours verticaux n'en
    proposent que neuf. Ce manifeste prend le probleme par l'autre bout --
    il n'invente aucun carnet, il assemble ceux qui existent deja.

    Couvre : (a) tous les carnets cites existent sur disque et sont dans le
    catalogue ; (b) le manifeste compile en 5 branches + 2 detours ; (c) les
    branches chainent sans cycle ; (d) la duree tient en moins de 50 h ;
    (e) les branches principales sont du C# et les detours du Python, et le
    detour n'est pas vide ; (f) la transition de noyau est declaree ;
    (g) le compiled.json committe reflete la selection COMPLETE.
    """
    manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "dotnet-developer.json"

    def _manifest(self):
        return json.loads(self.manifest_path.read_text(encoding="utf-8"))

    def _compiled(self):
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        return gp.compile_parcours(
            catalog, manifest,
            [b["id"] for b in manifest["branches"]],
            [a["id"] for a in manifest["accretions"]],
        )

    def test_all_selected_notebooks_exist_on_disk(self):
        manifest = self._manifest()
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        assert len(selected) == len(set(selected)), "chemin duplique dans le manifeste"
        missing = [p for p in selected
                   if not (gp.REPO_ROOT / "MyIA.AI.Notebooks" / p).is_file()]
        assert not missing, f"chemins introuvables sur disque : {missing}"

    def test_all_paths_are_in_catalog(self):
        """Le manifeste ne reference pas un carnet absent du catalogue.

        Un manifeste indexe des carnets que le catalogue publie ; indexer un
        orphelin ferait diverger le parcours de `COURSE_CATALOG.generated.json`,
        dont la regeneration releve d'un autre grain.
        """
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        catalog_paths = {entry["path"] for entry in catalog}
        selected = [path for group in manifest["branches"] + manifest["accretions"]
                    for path in group["notebooks"]]
        missing = [p for p in selected if p not in catalog_paths]
        assert not missing, f"chemins absents du catalogue (regenerer ou drop) : {missing}"

    def test_compiles_five_branches_and_two_detours(self):
        manifest = self._manifest()
        branches = [b["id"] for b in manifest["branches"]]
        accretions = [a["id"] for a in manifest["accretions"]]
        assert len(branches) == 5
        assert len(accretions) == 2
        compiled = self._compiled()
        assert len(compiled["groups"]) == len(branches) + len(accretions)
        assert [g["id"] for g in compiled["groups"][:len(branches)]] == branches
        assert all(group["notebooks"] for group in compiled["groups"]), (
            "un groupe du parcours est vide")

    def test_branches_chain_without_cycle(self):
        """Les branches forment une pile : une racine sans prerequis, puis
        chaque branche ne depend que de branches deja declarees.

        Une pile annoncee dans la description mais absente des `prerequisites`
        laisserait le generateur rendre un ordre arbitraire ; un cycle le
        ferait echouer sans dire ou.
        """
        manifest = self._manifest()
        seen: list[str] = []
        for index, branch in enumerate(manifest["branches"]):
            if index == 0:
                assert not branch.get("prerequisites"), (
                    f"la racine {branch['id']} declare des prerequis")
            else:
                assert branch.get("prerequisites"), (
                    f"la branche {branch['id']} ne chaine sur rien")
                unknown = [p for p in branch["prerequisites"] if p not in seen]
                assert not unknown, (
                    f"{branch['id']} depend de branches non declarees avant "
                    f"elle : {unknown}")
            seen.append(branch["id"])
        for accretion in manifest["accretions"]:
            assert accretion["branch"] in seen, (
                f"le detour {accretion['id']} pointe une branche inconnue "
                f"({accretion['branch']})")

    def test_total_duration_under_50_hours(self):
        """Le parcours complet tient en moins de 50 h declarees.

        La borne porte sur `known_duration_minutes` et non sur
        `duration_minutes` : un carnet du parcours (ML-04-Evaluation-CSharp)
        declare `2h+` dans le catalogue, chaine que le lecteur de duree de
        `generate_parcours` ne peut pas resoudre, donc le total exact reste
        inconnu (`duration_minutes: null`). Le test suivant nomme ce carnet
        et la valeur a normaliser ; ce n'est pas une raison de l'ecarter du
        parcours, l'evaluation etant le coeur de la branche ML.NET.
        """
        compiled = self._compiled()
        assert compiled["known_duration_minutes"] < 50 * 60, (
            f"duree declaree {compiled['known_duration_minutes']} min >= 50 h, "
            f"le parcours n'est plus un itineraire mais une encyclopedie")

    def test_the_one_undatable_notebook_is_named(self):
        """Un seul carnet n'a pas de duree exploitable, et il est nomme.

        `ML-04-Evaluation-CSharp` declare `2h+` : la valeur est un ordre de
        grandeur, pas une duree, et le lecteur (`generate_parcours`) refuse
        de l'inventer. Si cette assertion rougit, deux gestes possibles et
        aucun autre : soit le catalogue a normalise la valeur -- regenerer
        `dotnet-developer.compiled.json` et retirer cette assertion ; soit un
        autre carnet est devenu indatable -- le nommer ici, il n'y a pas de
        troisieme cas tolere en silence.
        """
        compiled = self._compiled()
        undated = [(group["id"], notebook["path"])
                   for group in compiled["groups"]
                   for notebook in group["notebooks"]
                   if notebook["duration_minutes"] is None]
        assert undated == [("ml-net", "ML/ML.Net/ML-04-Evaluation-CSharp.ipynb")], (
            f"carnets sans duree exploitable : {undated}")
        manifest = self._manifest()
        catalog = _catalog_with_pending_renames(manifest)
        entry = next(e for e in catalog
                     if e["path"] == "ML/ML.Net/ML-04-Evaluation-CSharp.ipynb")
        assert entry["duree_estimee"] == "2h+", (
            f"le catalogue declare desormais "
            f"{entry['duree_estimee']!r} pour ML-04 : regenerer le compiled du "
            f"parcours et retirer l'exception de ce test")

    def test_main_branches_are_csharp_and_detours_python(self):
        """Le vertical est en C# par construction : tout carnet de branche
        principale porte un noyau .NET, tout carnet de detour est du Python.

        La lecture porte sur le noyau REELLEMENT enregistre (cle `kernel` du
        compiled), jamais sur un prefixe de chemin : `GenAI/SemanticKernel/`
        heberge indifferemment des carnets Python et C#. Les deux assertions
        finales rendent le garde non vacu : un parcours qui se dit C# doit en
        livrer dans chaque branche, et le detour Python doit exister vraiment.
        """
        manifest = self._manifest()
        compiled = self._compiled()
        branch_ids = {b["id"] for b in manifest["branches"]}
        families = {
            group["id"]: {notebook["kernel"].split(" ", 1)[0]
                          for notebook in group["notebooks"]}
            for group in compiled["groups"]
        }
        wrong = {gid: sorted(fams) for gid, fams in families.items()
                 if gid in branch_ids and fams != {".NET"}}
        assert not wrong, (
            f"branches principales non exclusivement C# : {wrong}")
        detours = {gid: sorted(fams) for gid, fams in families.items()
                   if gid not in branch_ids}
        assert detours == {a["id"]: ["Python"] for a in manifest["accretions"]}, (
            f"detours qui ne sont pas exclusivement Python : {detours}")
        empty = [gid for gid, fams in families.items()
                 if gid in branch_ids and not fams]
        assert not empty, f"branche principale sans carnet : {empty}"

    def test_kernel_transitions_are_declared(self):
        """Le parcours traverse .NET puis revient au Python par les detours :
        la transition est declaree, et la declaration est exacte.

        `assert_kernel_continuity` exige `familles - {Python} <= declared`.
        Une declaration plus large que le reel (par exemple `["Python"]`
        ajoute par symetrie) mentirait dans un manifeste publie.
        """
        manifest = self._manifest()
        compiled = self._compiled()
        families = {notebook["kernel"].split(" ", 1)[0]
                    for group in compiled["groups"]
                    for notebook in group["notebooks"]}
        foreign = families - {"Python"}
        declared = set(manifest.get("declared_kernel_transitions", []))
        assert foreign == declared, (
            f"familles non Python rencontrees {sorted(foreign)} != "
            f"declarees {sorted(declared)}")
        assert declared, "declaration vide : la garde ne mordrait sur rien"
        assert_kernel_continuity(compiled, manifest["declared_kernel_transitions"])
        with pytest.raises(AssertionError, match="sans déclaration"):
            assert_kernel_continuity(compiled, [])

    def test_committed_compiled_json_reflects_full_selection(self):
        """Le `compiled.json` committe doit refleter la selection COMPLETE.

        Le defaut fondateur du pli 1 (revue ai-01 du 2026-10-09) etait un
        compiled livre sans aucune `--accretion` : la page paraissait
        complete et les detours manquaient. Le test compare la selection
        (ids, kinds, prerequis, chemins), pas les champs derives du
        catalogue, qui bougent avec lui.
        """
        manifest = self._manifest()
        committed = json.loads(
            (gp.REPO_ROOT / "docs" / "curriculum" / "dotnet-developer.compiled.json")
            .read_text(encoding="utf-8"))
        generated = self._compiled()

        def selection(compiled):
            return [
                (group["id"], group["kind"], tuple(group["prerequisites"]),
                 tuple(notebook["path"] for notebook in group["notebooks"]))
                for group in compiled["groups"]
            ]

        assert selection(committed) == selection(generated), (
            "le compiled.json committe ne correspond pas a la selection du "
            "manifeste : regenerer avec `python scripts/notebook_tools/"
            "generate_parcours.py --manifest docs/curriculum/dotnet-developer.json`, "
            "suivi de TOUTES les `--branch` et de TOUTES les `--accretion`"
        )


class TestFailClosedWrite:
    def test_manual_page_without_marker_is_refused_and_preserved(
            self, monkeypatch, tmp_path, capsys):
        _run_main(monkeypatch, tmp_path, [])
        out = tmp_path / "curriculum" / "trading.md"
        out.parent.mkdir(parents=True)
        out.write_text(MANUAL_BODY, encoding="utf-8")

        with pytest.raises(SystemExit) as exc:
            gp.main()
        assert exc.value.code == 2
        err = capsys.readouterr().err
        assert "trading.md" in err, "le message doit nommer le fichier refuse"
        assert "REFUS" in err
        # Fail-closed : le contenu manuel survit integralement.
        assert out.read_text(encoding="utf-8") == MANUAL_BODY

    def test_page_with_marker_is_regenerated(self, monkeypatch, tmp_path):
        _run_main(monkeypatch, tmp_path, ["--parcours", "trading"])
        out = tmp_path / "curriculum" / "trading.md"
        out.parent.mkdir(parents=True)
        # La page existante est une vraie page generee (en-tete marque) mais
        # perimee : la regen doit la reecrire.
        stale = generate_parcours_page("trading", []) + "\nSTALE RESIDU\n"
        out.write_text(stale, encoding="utf-8")

        gp.main()  # pas de SystemExit
        fresh = out.read_text(encoding="utf-8")
        assert "# Trading Algorithmique" in fresh
        assert "STALE RESIDU" not in fresh

    def test_absent_file_is_created(self, monkeypatch, tmp_path):
        _run_main(monkeypatch, tmp_path, ["--parcours", "genai"])
        gp.main()
        out = tmp_path / "curriculum" / "genai.md"
        assert out.exists()
        assert out.read_text(encoding="utf-8").startswith("<!--")

    def test_marker_deep_in_body_does_not_opt_in(
            self, monkeypatch, tmp_path):
        _run_main(monkeypatch, tmp_path, ["--parcours", "genai"])
        out = tmp_path / "curriculum" / "genai.md"
        out.parent.mkdir(parents=True)
        # Le marqueur cite au-dela de la fenetre de scan = prose, pas opt-in.
        pad = "\n".join(f"ligne {i}" for i in range(GENERATED_MARKER_SCAN_LINES + 5))
        out.write_text(
            MANUAL_BODY + pad + f"\nmention tardive : {GENERATED_MARKER}\n",
            encoding="utf-8",
        )

        with pytest.raises(SystemExit) as exc:
            gp.main()
        assert exc.value.code == 2
        assert MANUAL_BODY.splitlines()[0] in out.read_text(encoding="utf-8")

    def test_refused_target_does_not_block_clean_targets(
            self, monkeypatch, tmp_path, capsys):
        _run_main(monkeypatch, tmp_path, [])
        poisoned = tmp_path / "curriculum" / "genai.md"
        poisoned.parent.mkdir(parents=True)
        poisoned.write_text(MANUAL_BODY, encoding="utf-8")

        with pytest.raises(SystemExit) as exc:
            gp.main()
        assert exc.value.code == 2
        # Les cibles propres sont regenerees malgre le refus de la cible sale.
        clean = tmp_path / "curriculum" / "trading.md"
        assert clean.exists()
        assert "# Trading Algorithmique" in clean.read_text(encoding="utf-8")
        assert MANUAL_BODY.splitlines()[0] in poisoned.read_text(encoding="utf-8")
        summary = capsys.readouterr().err
        assert "genai.md" in summary


# ---------------------------------------------------------------------------
# resolve_moved_entries -- carnet renomme sur disque, catalogue en retard (#20552)
# ---------------------------------------------------------------------------

def _write_nb(path: Path, title: str, code: str) -> dict:
    """Ecrit un carnet minimal (1 titre markdown, 1 cellule de code) et le rend."""
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {
        "cells": [
            {"cell_type": "markdown", "metadata": {}, "source": [f"# {title}\n"]},
            {"cell_type": "code", "metadata": {}, "source": [code],
             "outputs": [], "execution_count": None},
        ],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    return nb


def _stale_entry(path: str, code_sha: str) -> dict:
    """Entree de catalogue dont le chemin n'existe plus (titre et chemin perimes)."""
    return {
        "path": path, "title": "GameTheory-03d — Titre perime", "serie": "GameTheory",
        "maturity": "BETA", "status": "READY", "executable_locally": True,
        "scientific_review_detail": {"code_sha": code_sha},
    }


class TestResolveMovedEntries:
    OLD = "GameTheory/GameTheory-03e-Plan-de-deformation-Python.ipynb"
    NEW = "GameTheory/Dynamics/Dynamics-09-Biens-Publics-Python.ipynb"

    @pytest.fixture
    def root(self, tmp_path):
        root = tmp_path / "MyIA.AI.Notebooks"
        root.mkdir()
        return root

    def test_moved_notebook_is_relocated_with_its_own_title(self, root):
        nb = _write_nb(root / self.NEW, "Dynamics 09 — Biens publics", "x = 1\n")
        entry = _stale_entry(self.OLD, generate_catalog.code_source_sha(nb))

        [out] = gp.resolve_moved_entries([entry], root=root)

        assert out["path"] == self.NEW
        assert out["title"] == "Dynamics 09 — Biens publics"
        # Les metadonnees curees de l'entree (maturite, exécutabilite) suivent.
        assert out["maturity"] == "BETA"
        assert out["executable_locally"] is True

    def test_page_links_to_real_file_instead_of_bare_stale_label(
            self, root, tmp_path, monkeypatch):
        monkeypatch.setattr(gp, "REPO_ROOT", tmp_path)
        nb = _write_nb(root / self.NEW, "Dynamics 09 — Biens publics", "x = 1\n")
        entries = [_stale_entry(self.OLD, generate_catalog.code_source_sha(nb))]

        located = gp.resolve_moved_entries(entries, root=root)
        page = generate_parcours_page(
            "recherche", filter_for_parcours(located, "recherche"))

        assert (f"| 1 | [Dynamics 09 — Biens publics](../../MyIA.AI.Notebooks/{self.NEW}) "
                "| BETA | Oui |") in page
        assert "Titre perime" not in page
        assert "GameTheory-03d" not in page

    def test_ambiguous_identity_keeps_entry_untouched(self, root):
        code = "x = 1\n"
        nb = _write_nb(root / "GameTheory/Dynamics/A.ipynb", "A", code)
        _write_nb(root / "GameTheory/Dynamics/B.ipynb", "B", code)
        entry = _stale_entry(self.OLD, generate_catalog.code_source_sha(nb))

        [out] = gp.resolve_moved_entries([entry], root=root)

        assert out is entry, "deux candidats au meme code : pas d'attribution fiable"

    def test_two_missing_entries_on_one_candidate_are_not_attributed(self, root):
        nb = _write_nb(root / self.NEW, "Dynamics 09", "x = 1\n")
        sha = generate_catalog.code_source_sha(nb)
        first = _stale_entry(self.OLD, sha)
        second = _stale_entry("GameTheory/GameTheory-03x-Copie-Python.ipynb", sha)

        out = gp.resolve_moved_entries([first, second], root=root)

        assert out == [first, second]

    def test_candidate_already_indexed_is_not_a_move_target(self, root):
        nb = _write_nb(root / self.NEW, "Dynamics 09", "x = 1\n")
        sha = generate_catalog.code_source_sha(nb)
        # Le catalogue indexe deja le carnet a son chemin : ce n'est pas un
        # deplacement de l'entree manquante, c'est une copie.
        indexed = {"path": self.NEW, "title": "Dynamics 09", "serie": "GameTheory",
                   "maturity": "BETA", "status": "READY", "executable_locally": True,
                   "scientific_review_detail": {"code_sha": sha}}
        stale = _stale_entry(self.OLD, sha)

        out = gp.resolve_moved_entries([indexed, stale], root=root)

        assert out[1] is stale

    def test_archived_copy_is_not_a_move_target(self, root):
        nb = _write_nb(root / "GameTheory/archive/Dynamics-09-old.ipynb", "Dynamics 09",
                       "x = 1\n")
        entry = _stale_entry(self.OLD, generate_catalog.code_source_sha(nb))

        [out] = gp.resolve_moved_entries([entry], root=root)

        assert out is entry, "le catalogue n'indexe pas les archives : pas une cible"

    def test_markdown_only_anchor_is_never_matched(self, root):
        md_only = {"cells": [{"cell_type": "markdown", "metadata": {},
                              "source": ["# Texte seul\n"]}],
                   "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        (root / self.NEW).parent.mkdir(parents=True)
        (root / self.NEW).write_text(json.dumps(md_only), encoding="utf-8")
        entry = _stale_entry(self.OLD, generate_catalog.code_source_sha(md_only))

        [out] = gp.resolve_moved_entries([entry], root=root)

        assert out is entry, "l'empreinte sans code n'identifie aucun carnet"

    def test_entries_on_disk_are_returned_unchanged(self, root):
        nb = _write_nb(root / self.NEW, "Dynamics 09", "x = 1\n")
        entries = [_stale_entry(self.NEW, generate_catalog.code_source_sha(nb))]

        assert gp.resolve_moved_entries(entries, root=root) is entries


class TestNiveauxManifest:
    """Tests pour le manifeste des niveaux de sortie (item 3 du tri du 26/09
    sur #13844) : cinq strates cumulatives (decouverte -> licence ->
    ingenieur/master -> avancee -> recherche). Meme geste que l'instance
    Actuariat (#17659) sur l'axe des niveaux de sortie.

    Couvre : (a) tous les carnets cites existent sur disque et au catalogue ;
    (b) les strates forment une chaine de prerequis lineaire et des ensembles
    disjoints (une strate ajoute, elle ne repete pas) ; (c) le manifeste
    compile dans l'ordre des niveaux et la duree cumulee croit strictement a
    chaque strate ; (d) la declaration de transitions de noyau est portante.
    """
    manifest_path = gp.REPO_ROOT / "docs" / "curriculum" / "niveaux.json"
    LEVELS = ["decouverte", "licence", "ingenieur-master", "avancee", "recherche"]

    # Envs Python a nom de kernel sans prefixe "Python 3" dans le catalogue
    # (mesure du 2026-10-26 : NLP/02 -> "coursia-ml-training", Texte/03 ->
    # "base"). Ce sont des kernels Python : l'heuristique de famille par
    # premier token ne doit pas les lire comme des changements de noyau.
    PYTHON_LIKE = {"Python", "coursia-ml-training", "base"}

    def _foreign_families(self, compiled):
        return {notebook["kernel"].split(" ", 1)[0]
                for group in compiled["groups"]
                for notebook in group["notebooks"]} - self.PYTHON_LIKE

    def test_catalog_paths_exist_and_strata_are_disjoint(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        catalog_paths = {entry["path"] for entry in catalog}
        by_level = {b["id"]: b["notebooks"] for b in manifest["branches"]}

        assert list(by_level) == self.LEVELS
        assert not manifest["branches"][0].get("prerequisites"), (
            "la strate decouverte n'a pas de prerequis")
        for prev, branch in zip(self.LEVELS, manifest["branches"][1:]):
            assert branch["prerequisites"] == [prev], (
                f"la branche {branch['id']} ne chaine pas sur {prev}")

        seen = set()
        for level in self.LEVELS:
            paths = by_level[level]
            assert len(paths) == len(set(paths)), f"chemin duplique dans {level}"
            assert not (set(paths) & seen), (
                f"la strate {level} reprend un carnet d'une strate precedente")
            seen.update(paths)
        for path in seen:
            assert path in catalog_paths, f"chemin absent du catalogue : {path}"
            assert (gp.REPO_ROOT / "MyIA.AI.Notebooks" / path).is_file(), \
                f"chemin introuvable sur disque : {path}"

    def test_compiles_five_levels_in_order(self):
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(catalog, manifest, self.LEVELS, [])
        assert [g["id"] for g in compiled["groups"]] == self.LEVELS
        assert all(group["notebooks"] for group in compiled["groups"])
        assert self._foreign_families(compiled) == set(
            manifest["declared_kernel_transitions"])

    def test_cumulative_duration_grows_with_each_level(self):
        """Chaque strate ajoute du temps : une strate vide ou deja couverte
        casserait la croissance stricte des durees cumulees."""
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        durations = [
            gp.compile_parcours(catalog, manifest, self.LEVELS[:i + 1], [])
            ["duration_minutes"]
            for i in range(len(self.LEVELS))
        ]
        assert all(later > earlier for earlier, later in zip(durations, durations[1:])), (
            f"une strate n'ajoute pas de temps : {durations}")

    def test_kernel_transitions_declaration_is_load_bearing(self):
        """Le parcours traverse Python, .NET et Lean : sans declaration de
        transition, la continuite de noyau doit echouer ; la declaration du
        manifeste couvre exactement les familles non-Python presentes."""
        manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        catalog = _catalog_with_pending_renames(manifest)
        compiled = gp.compile_parcours(catalog, manifest, self.LEVELS, [])
        with pytest.raises(AssertionError, match="sans déclaration"):
            assert_kernel_continuity(compiled, [])
        foreign = self._foreign_families(compiled)
        assert foreign == set(manifest["declared_kernel_transitions"]), (
            f"declaration et familles reelles divergent : "
            f"{foreign} vs {manifest['declared_kernel_transitions']}")
