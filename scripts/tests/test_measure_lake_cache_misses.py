"""Tests de `scripts/ci/measure_lake_cache_misses.py` (critere de sortie de #27727).

Aucun reseau : les lectures GitHub sont remplacees, l'historique git est joue
sur un depot vide cree dans `tmp_path`. Les lignes de journal prises en
fixture sont copiees **telles quelles** d'archives de journaux Actions
reelles -- run 46236035888 du 2026-11-29 pour les restaurations, fenetre
14->21/11 pour le miss -- pour que le parseur soit eprouve sur la forme
emise par `actions/cache/restore@v4`, pas sur une forme supposee.
"""

from __future__ import annotations

import importlib.util
import io
import json
import os
import subprocess
import sys
import zipfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
ORGAN = REPO_ROOT / "scripts" / "ci" / "measure_lake_cache_misses.py"

# L'organe est charge par chemin sous un nom qui n'entre pas en collision
# avec un import par nom : le verdict de ce fichier ne doit pas dependre de
# l'ordre de collecte (#29306). Il est inscrit dans `sys.modules` avant
# execution pour que le gel d'horloge (freezeclock) recalibre sa liaison
# `datetime` -- sans inscription, `main()` lit l'horloge reelle pendant
# que ce module lit l'horloge gelee (#36374).
spec = importlib.util.spec_from_file_location("measure_lake_cache_misses_27727", ORGAN)
mod = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = mod
spec.loader.exec_module(mod)

# Lignes reelles : run 46236035888, job `lean-matrix _ Lean CI (discrepancy_lean)`.
REV_MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"
RESTAURATION_SOURCE = (
    "2026-11-29T07:02:38.8370884Z Cache restored from key: "
    f"lake-mathlib-src-Linux-{REV_MATHLIB}"
)
CLE_DISCREPANCY = (
    "lake-discrepancy_lean-Linux-"
    "3013f8ddec45858f71b8fad9c1a52c05dbb73cffa71d0a14f5423338846fdeaf"
)
RESTAURATION_LAC = f"2026-11-29T07:02:41.7838769Z Cache restored from key: {CLE_DISCREPANCY}"

# Forme du miss d'apres le releve de depart (#19658, commentaire 7046514879) :
# la cle exacte, puis les prefixes de `restore-keys`, separes par une virgule.
CLE_SUDOKU = "lake-sudoku_lean-Linux-" + "2f" * 32
MISS_LAC = (
    "2026-11-19T10:11:12.3456789Z Cache not found for input keys: "
    f"{CLE_SUDOKU}, lake-sudoku_lean-Linux-"
)
MISS_PIP = (
    "2026-11-19T10:11:12.3456789Z Cache not found for input keys: "
    "setup-python-3.11-linux-18-pip-abc, setup-python-3.11-linux-18-pip-"
)

# Ligne verbatim d'une course reelle (run 44760497694, tentative 1 du
# 2026-11-20, jambe `lean-matrix _ Lean CI (conway_cgt_lean)`) : la forme
# emise par `actions/cache/restore@v4` est `<cle exacte>, <prefixe de
# restauration>`, les deux de la meme famille.
MISS_LAC_VERBATIM = (
    "2026-11-20T15:41:06.7275929Z Cache not found for input keys: "
    "lake-conway_cgt_lean-Linux-"
    "bf28d66db2d84261dcdce6c02dad77a1e0ccf2f1a0561da5fa2f6c9108ebb92f, "
    "lake-conway_cgt_lean-Linux-"
)


def _moment(text: str) -> datetime:
    return datetime.fromisoformat(text.replace("Z", "+00:00"))


def _zip(entries: dict[str, str]) -> bytes:
    """Archive de journaux fictive : {nom d'entree: texte}."""
    tampon = io.BytesIO()
    with zipfile.ZipFile(tampon, "w") as archive:
        for nom, texte in entries.items():
            archive.writestr(nom, texte)
    return tampon.getvalue()


def _run(identifiant: int, cree: str, conclusion: str = "success") -> dict[str, Any]:
    return {
        "id": identifiant,
        "created_at": cree,
        "event": "push",
        "conclusion": conclusion,
    }


def _branche_les_lectures(
    monkeypatch: pytest.MonkeyPatch,
    courses: list[dict[str, Any]],
    archives: dict[int, bytes | None],
    manifeste: dict[str, str] | None = None,
    changes: set[str] | None = None,
) -> None:
    """Branche les quatre lectures de `measure` sur des donnees donnees."""
    monkeypatch.setattr(mod, "list_runs", lambda *a: list(courses))
    monkeypatch.setattr(mod, "fetch_run_logs", lambda i: archives[i])
    monkeypatch.setattr(mod, "lake_manifest", lambda *a: manifeste or {})
    monkeypatch.setattr(mod, "changed_files", lambda *a: set(changes or set()))


# --- famille d'une cle -----------------------------------------------------


def test_family_of_reconnait_les_deux_generations_de_cle():
    assert mod.family_of(CLE_DISCREPANCY) == "discrepancy_lean"
    assert mod.family_of("lake-discrepancy_lean-Linux-") == "discrepancy_lean"
    # Format du releve de depart (sans segment d'os).
    assert mod.family_of("lake-sudoku_lean-1a2b3c4d5e6f7a8b") == "sudoku_lean"
    assert mod.family_of("lake-sudoku_lean-") == "sudoku_lean"
    assert (
        mod.family_of("lake-formal_groups_lean-Windows-0123456789abcdef")
        == "formal_groups_lean"
    )


def test_family_of_isole_la_source_partagee():
    cle = f"lake-mathlib-src-Linux-{REV_MATHLIB}"
    assert mod.family_of(cle) == "mathlib-src"
    assert mod.is_shared_source(cle)
    assert not mod.is_shared_source(CLE_DISCREPANCY)


def test_family_of_ignore_les_cles_hors_lake():
    assert mod.family_of("setup-python-3.11-linux-18-pip-abc") is None
    assert mod.family_of("lake-") is None


# --- lecture d'un journal de jambe ----------------------------------------


def test_parse_log_releve_le_miss_et_ses_prefixes():
    misses, restores = mod.parse_log("\n".join([MISS_LAC, "une ligne sans rapport"]))
    assert misses == [[CLE_SUDOKU, "lake-sudoku_lean-Linux-"]]
    assert restores == []
    # Le premier element est la cle exacte : c'est elle qui sert a la preuve
    # d'eviction ; le second est le prefixe de restauration, meme famille.
    assert mod.family_of(misses[0][0]) == mod.family_of(misses[0][1]) == "sudoku_lean"


def test_parse_log_ne_compte_pas_les_cles_hors_lake():
    assert mod.parse_log(MISS_PIP) == ([], [])


def test_parse_log_sur_une_ligne_verbatim_de_course_reelle():
    """La ligne ci-dessus est copiee telle quelle d'un journal Actions : le
    parseur doit en tirer la cle exacte et le prefixe, de la meme famille."""
    misses, restores = mod.parse_log(MISS_LAC_VERBATIM)
    assert restores == []
    assert len(misses) == 1
    exacte, prefixe = misses[0]
    assert exacte.startswith("lake-conway_cgt_lean-Linux-")
    assert prefixe == "lake-conway_cgt_lean-Linux-"
    assert mod.family_of(exacte) == mod.family_of(prefixe) == "conway_cgt_lean"
    assert mod.family_of(exacte) != "conway_cgt_lean-"


def test_parse_log_releve_les_restauration_reelles():
    misses, restores = mod.parse_log("\n".join([RESTAURATION_SOURCE, RESTAURATION_LAC]))
    assert misses == []
    assert restores == [f"lake-mathlib-src-Linux-{REV_MATHLIB}", CLE_DISCREPANCY]


def test_leg_class_est_une_partition_exclusive():
    assert mod.leg_class([[CLE_SUDOKU, "lake-sudoku_lean-Linux-"]], []) == "miss"
    # Un miss l'emporte sur une restauration de la meme jambe.
    assert mod.leg_class([["lake-a-Linux-1"]], ["lake-b-Linux-2"]) == "miss"
    assert mod.leg_class([], ["lake-b-Linux-2"]) == "served"
    assert mod.leg_class([], []) == "sans_restauration"


def test_leg_entries_ignore_les_journaux_systeme():
    archive = _zip(
        {
            "0_lean-matrix _ Lean CI (knot_lean).txt": RESTAURATION_LAC,
            "lean-matrix _ Lean CI (knot_lean)/system.txt": RESTAURATION_SOURCE,
            "2_lean-matrix-changes.txt": "rien",
            "3_binaire.bin": "pas un journal",
        }
    )
    jambes = mod.leg_entries(archive)
    assert [nom for nom, _ in jambes] == [
        "lean-matrix _ Lean CI (knot_lean)",
        "lean-matrix-changes",
    ]
    assert jambes[0][1] == RESTAURATION_LAC


def test_system_log_count_compte_les_journaux_systeme_a_part():
    """Deux entrees par job : le journal et son `system.txt`. Le second ne
    doit ni etre compte comme une jambe ni disparaitre du rapport."""
    archive = _zip(
        {
            "0_job.txt": RESTAURATION_LAC,
            "job/system.txt": RESTAURATION_SOURCE,
            "1_autre.txt": "",
            "autre/system.txt": "",
        }
    )
    assert len(mod.leg_entries(archive)) == 2
    assert mod.system_log_count(archive) == 2
    assert mod.system_log_count(_jambe(RESTAURATION_LAC)) == 0


# --- detection des workflows et manifeste ---------------------------------


def test_detect_workflows_reconnait_les_trois_formes(tmp_path: Path):
    dossier = tmp_path / ".github" / "workflows"
    dossier.mkdir(parents=True)
    (dossier / "avec-cle.yml").write_text("steps:\n  - run: x\n    key: lake-a\n", "utf-8")
    (dossier / "action-composee.yml").write_text(
        "      uses: ./.github/actions/lean-build\n", "utf-8"
    )
    (dossier / "workflow-appelle.yml").write_text(
        "    uses: ./.github/workflows/lean-build.yml\n", "utf-8"
    )
    (dossier / "sans-rapport.yml").write_text("    uses: actions/checkout@v4\n", "utf-8")
    (dossier / "commentaire.yml").write_text(
        "# la famille `lake-*` a deja 8 entrees\n", "utf-8"
    )
    assert mod.detect_workflows(tmp_path) == [
        "action-composee.yml",
        "avec-cle.yml",
        "workflow-appelle.yml",
    ]


def test_detect_workflows_sur_l_arbre_reel():
    """Liste epinglee : un workflow neuf qui porte un cache `lake-*` doit
    faire echouer ce test, pour que son enregistrement soit verifie main-only
    avant que la mesure le prenne en compte."""
    assert mod.detect_workflows() == [
        "lean-axiom.yml",
        "lean-build.yml",
        "lean-ci-matrix.yml",
    ]


def test_lake_manifest_lit_les_chemins_du_manifeste_reel():
    manifeste = mod.lake_manifest()
    assert manifeste, "le manifeste `scripts/lean/ci_lakes.json` est illisible"
    assert manifeste["sudoku_lean"] == "MyIA.AI.Notebooks/Sudoku/sudoku_lean"
    assert all(isinstance(chemin, str) and chemin for chemin in manifeste.values())


def test_lake_manifest_absent_donne_une_correspondance_vide(tmp_path: Path):
    assert mod.lake_manifest(tmp_path) == {}


def test_lake_manifest_illisible_donne_une_correspondance_vide(tmp_path: Path):
    (tmp_path / "scripts" / "lean").mkdir(parents=True)
    (tmp_path / "scripts" / "lean" / "ci_lakes.json").write_text("{pas du json", "utf-8")
    assert mod.lake_manifest(tmp_path) == {}


# --- lakefile change dans la fenetre --------------------------------------


def _env_git(dossier: Path) -> dict[str, str]:
    """Environnement git isole de la configuration de la machine hote."""
    configuration = dossier / "gitconfig-vide"
    configuration.write_text("", "utf-8")
    return {
        **os.environ,
        "GIT_CONFIG_GLOBAL": str(configuration),
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_AUTHOR_NAME": "t",
        "GIT_AUTHOR_EMAIL": "t@example.invalid",
        "GIT_COMMITTER_NAME": "t",
        "GIT_COMMITTER_EMAIL": "t@example.invalid",
    }


def _git(racine: Path, dossier: Path, *args: str, dates: str | None = None) -> None:
    """Git isole de la configuration de la machine qui lance le test."""
    environnement = _env_git(dossier)
    if dates:
        environnement["GIT_AUTHOR_DATE"] = dates
        environnement["GIT_COMMITTER_DATE"] = dates
    subprocess.run(
        ["git", "-C", str(racine), "-c", "core.autocrlf=false", *args],
        check=True,
        capture_output=True,
        env=environnement,
    )


def _depot_avec_deux_commits(dossier: Path) -> Path:
    racine = dossier / "depot"
    racine.mkdir()
    _git(racine, dossier, "init", "-q", "-b", "main")
    projet = racine / "proj"
    projet.mkdir()
    (projet / "lakefile.lean").write_text("a\n", "utf-8")
    _git(racine, dossier, "add", ".", dates="2026-11-10T00:00:00Z")
    _git(racine, dossier, "commit", "-q", "-m", "un", dates="2026-11-10T00:00:00Z")
    (projet / "lean-toolchain").write_text("leanprover/lean4:v4.9.0\n", "utf-8")
    autre = racine / "autre"
    autre.mkdir()
    (autre / "lakefile.lean").write_text("b\n", "utf-8")
    _git(racine, dossier, "add", ".", dates="2026-11-15T00:00:00Z")
    _git(racine, dossier, "commit", "-q", "-m", "deux", dates="2026-11-15T00:00:00Z")
    return racine


def test_changed_files_ne_voit_que_la_fenetre(tmp_path: Path):
    racine = _depot_avec_deux_commits(tmp_path)
    fenetre = mod.changed_files(
        _moment("2026-11-13T00:00:00Z"), _moment("2026-11-20T00:00:00Z"), racine
    )
    assert fenetre is not None
    assert fenetre == {"proj/lean-toolchain", "autre/lakefile.lean"}


def test_changed_files_rend_none_hors_depot(tmp_path: Path):
    vide = tmp_path / "pas-un-depot"
    vide.mkdir()
    assert (
        mod.changed_files(
            _moment("2026-11-01T00:00:00Z"), _moment("2026-11-30T00:00:00Z"), vide
        )
        is None
    )


def test_changed_files_rend_none_sur_un_clone_superficiel(tmp_path: Path):
    """Un clone superficiel repond sans erreur mais ne voit qu'une fraction
    de l'historique : l'organe doit dire qu'il ne sait pas, pas repondre
    « rien n'a change »."""
    racine = _depot_avec_deux_commits(tmp_path)
    clone = tmp_path / "clone"
    subprocess.run(
        [
            "git", "clone", "-q", "--depth", "1",
            f"file:///{racine.as_posix()}", str(clone),
        ],
        check=True,
        capture_output=True,
        env=_env_git(tmp_path),
    )
    assert (
        mod.changed_files(
            _moment("2026-11-01T00:00:00Z"), _moment("2026-11-30T00:00:00Z"), clone
        )
        is None
    )


def test_lakefile_changed_a_trois_etats():
    manifeste = {"proj": "proj", "absent": "nul-part"}
    assert mod.lakefile_changed("proj", manifeste, None) is None
    assert mod.lakefile_changed("inconnu", manifeste, {"proj/lakefile.lean"}) is None
    assert mod.lakefile_changed("proj", manifeste, {"proj/lean-toolchain"}) is True
    assert mod.lakefile_changed("proj", manifeste, {"proj/src/A.lean"}) is False
    # Un homonyme dans un autre projet ne compte pas.
    assert mod.lakefile_changed("proj", manifeste, {"sous/proj/lakefile.lean"}) is False


# --- enumeration des courses ----------------------------------------------


def test_list_runs_borne_la_fenetre_cote_serveur_et_pagine(monkeypatch: pytest.MonkeyPatch):
    appels: list[str] = []

    def fausse_api(chemin: str) -> dict[str, Any]:
        appels.append(chemin)
        page = 2 if "page=2" in chemin else 1
        base = 100 * (page - 1)
        # L'API sert la page la plus recente d'abord.
        jour = "2026-11-12" if page == 1 else "2026-11-10"
        return {
            "workflow_runs": [
                _run(base + i, f"{jour}T00:00:{i % 60:02d}Z")
                for i in range(100 if page == 1 else 5)
            ]
        }

    monkeypatch.setattr(mod, "_gh_json", fausse_api)
    runs = mod.list_runs(
        "w.yml",
        "main",
        _moment("2026-11-09T00:00:00Z"),
        _moment("2026-11-11T00:00:00Z"),
    )
    # Page 1 (2026-11-12) : posterieure a la fenetre. Page 2 (2026-11-10) : dans la fenetre.
    assert [run["id"] for run in runs] == list(range(100, 105))
    assert len(appels) == 2
    assert "branch=main" in appels[0]
    assert (
        "created=2026-11-09T00%3A00%3A00Z..2026-11-11T00%3A00%3A00Z" in appels[0]
    )


def test_list_runs_sans_fin_demande_les_courses_depuis_le_debut(monkeypatch: pytest.MonkeyPatch):
    appels: list[str] = []

    def fausse_api(chemin: str) -> dict[str, Any]:
        appels.append(chemin)
        return {"workflow_runs": [_run(7, "2026-11-10T00:00:00Z")]}

    monkeypatch.setattr(mod, "_gh_json", fausse_api)
    runs = mod.list_runs("w.yml", "main", _moment("2026-11-09T00:00:00Z"), None)
    assert [run["id"] for run in runs] == [7]
    assert "created=%3E%3D2026-11-09T00%3A00%3A00Z" in appels[0]


def test_list_runs_ne_depend_pas_de_l_ordre_de_tri(monkeypatch: pytest.MonkeyPatch):
    """Une course anterieure a la fenetre servie en tete de page ne doit pas
    arreter la lecture des suivantes."""

    def fausse_api(chemin: str) -> dict[str, Any]:
        return {
            "workflow_runs": [
                _run(1, "2026-11-05T00:00:00Z"),
                _run(2, "2026-11-10T00:00:00Z"),
                _run(3, "2026-11-11T00:00:00Z"),
            ]
        }

    monkeypatch.setattr(mod, "_gh_json", fausse_api)
    runs = mod.list_runs("w.yml", "main", _moment("2026-11-09T00:00:00Z"), None)
    assert [run["id"] for run in runs] == [2, 3]


# --- mesure ----------------------------------------------------------------


def _jambe(texte: str) -> bytes:
    return _zip({"0_job.txt": texte})


def test_measure_partition_eviction_et_course_illisible(monkeypatch: pytest.MonkeyPatch):
    miss_meme_cle = (
        "2026-11-28T03:00:00.0000000Z Cache not found for input keys: "
        f"{CLE_DISCREPANCY}, lake-discrepancy_lean-Linux-"
    )
    _branche_les_lectures(
        monkeypatch,
        courses=[
            _run(1, "2026-11-28T01:30:00Z"),
            _run(2, "2026-11-28T02:00:00Z"),
            _run(3, "2026-11-28T02:30:00Z"),
            _run(4, "2026-11-28T03:30:00Z", conclusion="in_progress"),
        ],
        archives={
            1: _jambe("\n".join([RESTAURATION_LAC, "rien d'autre"])),
            2: _jambe(""),
            3: _jambe("\n".join([miss_meme_cle, RESTAURATION_SOURCE])),
            4: None,  # archive indisponible : course en cours
        },
    )

    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0)
    assert rapport["courses"] == {
        "liste": 4, "lues": 3, "illisibles": 1, "tronquees": False, "exclues": [],
    }
    assert rapport["jambes"] == {
        "lues": 3, "miss": 1, "served": 1, "sans_restauration": 1,
    }
    assert rapport["misses"] == {
        "lignes": 1, "per_lake": 1, "source_partagee": 0,
        "familles_touchees": 1, "eviction_prouvee": 1,
    }
    assert rapport["verdict"] == "ROUGE"
    assert rapport["legs_avec_miss"][0]["run"] == 3
    assert rapport["familles"]["discrepancy_lean"]["lakefile_change"] is None


def test_measure_detail_par_course(monkeypatch: pytest.MonkeyPatch):
    _branche_les_lectures(
        monkeypatch,
        courses=[
            _run(1, "2026-11-28T01:00:00Z"),
            _run(2, "2026-11-28T02:00:00Z", conclusion="cancelled"),
        ],
        archives={1: _jambe(RESTAURATION_LAC), 2: None},
    )
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0)
    assert rapport["par_course"] == [
        {
            "run": 1, "created_at": "2026-11-28T01:00:00Z", "event": "push",
            "conclusion": "success", "exclue": False, "jambes": 1, "miss": 0,
            "served": 1, "sans_restauration": 0, "illisibles": 0,
        },
        {
            "run": 2, "created_at": "2026-11-28T02:00:00Z", "event": "push",
            "conclusion": "cancelled", "exclue": False, "jambes": 0, "miss": 0,
            "served": 0, "sans_restauration": 0, "illisibles": 1,
        },
    ]


def test_measure_exclut_une_course_demandee(monkeypatch: pytest.MonkeyPatch):
    _branche_les_lectures(
        monkeypatch,
        courses=[_run(1, "2026-11-28T01:00:00Z"), _run(9, "2026-11-28T02:00:00Z")],
        archives={
            1: _jambe(RESTAURATION_LAC),
            9: _jambe(f"2026-11-28T02:00:01Z Cache not found for input keys: {CLE_SUDOKU}, lake-sudoku_lean-Linux-"),
        },
    )
    rapport = mod.measure(
        _moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0, {9}
    )
    assert rapport["courses"]["exclues"] == [9]
    assert rapport["courses"]["liste"] == 2
    assert rapport["jambes"]["miss"] == 0
    # Une course exclue n'est pas lue : la fenetre n'est pas entiere, le
    # verdict ne peut donc pas etre VERT (fail-closed).
    assert rapport["verdict"] == "INCOMPLET"
    assert rapport["par_course"][1]["exclue"] is True


def test_measure_compte_la_source_partagee_a_part(monkeypatch: pytest.MonkeyPatch):
    miss_source = (
        "2026-11-28T03:00:00Z Cache not found for input keys: "
        f"lake-mathlib-src-Linux-{REV_MATHLIB}"
    )
    _branche_les_lectures(
        monkeypatch,
        courses=[_run(7, "2026-11-28T02:00:00Z")],
        archives={7: _jambe(miss_source)},
    )
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0)
    assert rapport["misses"]["lignes"] == 1
    assert rapport["misses"]["source_partagee"] == 1
    assert rapport["misses"]["per_lake"] == 0
    assert rapport["misses"]["eviction_prouvee"] == 0
    assert rapport["legs_avec_miss"][0]["famille_partagee"] is True
    assert rapport["familles"]["mathlib-src"]["lakefile_change"] is None


def test_measure_verdict_incomplet_si_illisible_sans_miss(monkeypatch: pytest.MonkeyPatch):
    _branche_les_lectures(
        monkeypatch,
        courses=[_run(1, "2026-11-28T01:00:00Z"), _run(2, "2026-11-28T02:00:00Z")],
        archives={1: _jambe(RESTAURATION_LAC), 2: None},
    )
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0)
    assert rapport["jambes"]["miss"] == 0
    assert rapport["verdict"] == "INCOMPLET"


def test_measure_verdict_vert_sur_fenetre_complete_sans_miss(monkeypatch: pytest.MonkeyPatch):
    _branche_les_lectures(
        monkeypatch,
        courses=[_run(1, "2026-11-28T01:00:00Z")],
        archives={1: _jambe("\n".join([RESTAURATION_SOURCE, RESTAURATION_LAC]))},
    )
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0)
    assert rapport["verdict"] == "VERT"
    assert rapport["jambes"]["served"] == 1
    # L'archive fictive ne porte pas de `system.txt` : rien a reconcilier.
    assert rapport["journaux_systeme"] == 0


def test_measure_tronquee_est_dite(monkeypatch: pytest.MonkeyPatch):
    _branche_les_lectures(
        monkeypatch,
        courses=[_run(1, "2026-11-28T01:00:00Z"), _run(2, "2026-11-28T02:00:00Z")],
        archives={1: _jambe(RESTAURATION_LAC), 2: _jambe(RESTAURATION_LAC)},
    )
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 1)
    assert rapport["courses"]["tronquees"] is True
    assert rapport["courses"]["lues"] == 1
    assert rapport["verdict"] == "INCOMPLET"


def test_measure_deduplique_une_course_listee_par_deux_workflows(monkeypatch: pytest.MonkeyPatch):
    vus: list[int] = []

    def telecharge(identifiant: int) -> bytes | None:
        vus.append(identifiant)
        return _jambe(RESTAURATION_LAC)

    # Le meme identifiant liste par deux workflows : une seule course.
    _branche_les_lectures(
        monkeypatch,
        courses=[_run(1, "2026-11-28T01:00:00Z"), _run(1, "2026-11-28T01:00:00Z")],
        archives={},
    )
    monkeypatch.setattr(mod, "fetch_run_logs", telecharge)
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["a.yml", "b.yml"], 0)
    assert rapport["courses"]["liste"] == 1
    assert vus == [1]


def test_measure_lit_les_jambes_dans_l_ordre_chronologique(monkeypatch: pytest.MonkeyPatch):
    """La preuve d'eviction compare une cle servie a une cle manquee : elle
    n'a de sens que si les courses sont relues par date de creation."""
    miss_tardif = (
        "2026-11-28T04:00:00Z Cache not found for input keys: "
        f"{CLE_SUDOKU}, lake-sudoku_lean-Linux-"
    )
    _branche_les_lectures(
        monkeypatch,
        courses=[
            _run(5, "2026-11-28T04:00:00Z"),  # servie en dernier dans la liste
            _run(1, "2026-11-28T01:00:00Z"),  # ... mais la plus ancienne
        ],
        archives={1: _jambe(miss_tardif), 5: _jambe(f"Cache restored from key: {CLE_SUDOKU}")},
    )
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0)
    # Servie a 04:00 (course 5), manquee a 01:00 (course 1) : la cle n'a pas
    # disparu entre les deux, ce n'est pas une eviction prouvee.
    assert rapport["misses"]["eviction_prouvee"] == 0


def test_measure_colonne_lakefile_change_lue_au_manifeste(monkeypatch: pytest.MonkeyPatch):
    _branche_les_lectures(
        monkeypatch,
        courses=[_run(1, "2026-11-28T01:00:00Z")],
        archives={
            1: _jambe(
                "Cache not found for input keys: "
                f"{CLE_SUDOKU}, lake-sudoku_lean-Linux-\n"
                "Cache not found for input keys: lake-kelly_lean-Linux-1a2b3c4d, lake-kelly_lean-Linux-"
            )
        },
        manifeste={"sudoku_lean": "MyIA.AI.Notebooks/Sudoku/sudoku_lean"},
        changes={"MyIA.AI.Notebooks/Sudoku/sudoku_lean/lean-toolchain"},
    )
    rapport = mod.measure(_moment("2026-11-28T00:00:00Z"), None, "main", ["w.yml"], 0)
    assert rapport["familles"]["sudoku_lean"]["lakefile_change"] is True
    # Famille absente du manifeste : l'information n'est pas disponible.
    assert rapport["familles"]["kelly_lean"]["lakefile_change"] is None


# --- rendu et entree principale -------------------------------------------


def _rapport(vide: bool = True) -> dict[str, Any]:
    return {
        "fenetre": {"depuis": "2026-11-28T01:26:02Z", "jusqua": "2026-12-05T01:26:02Z", "branche": "main"},
        "releve_le": "2026-12-05T01:30:00Z",
        "workflows": ["w.yml"],
        "courses": {"liste": 2, "lues": 2, "illisibles": 0, "tronquees": False, "exclues": []},
        "jambes": {"lues": 5, "miss": 1, "served": 2, "sans_restauration": 2},
        "misses": {
            "lignes": 1, "per_lake": 1, "source_partagee": 0,
            "familles_touchees": 1, "eviction_prouvee": 0,
        },
        "familles": {
            "sudoku_lean": {"miss": 1, "restaures": 1, "lakefile_change": False},
            "kelly_lean": {"miss": 0, "restaures": 1, "lakefile_change": True},
        },
        "par_course": [
            {
                "run": 11, "created_at": "2026-11-28T02:00:00Z", "event": "push",
                "conclusion": "success", "exclue": False, "jambes": 3, "miss": 1,
                "served": 1, "sans_restauration": 1, "illisibles": 0,
            }
        ],
        "legs_avec_miss": [],
        "verdict": "ROUGE",
    }


def test_render_nomme_les_trois_categories_et_le_verdict():
    texte = mod.render(_rapport())
    assert "miss 1" in texte
    assert "served 2" in texte
    assert "sans restauration 2" in texte
    assert "sudoku_lean : 1 miss(s), 1 restauration(s) (lakefile inchange)" in texte
    assert "kelly_lean" not in texte  # servie sans miss : non listee
    assert "run 11 (2026-11-28T02:00:00Z, push, success) : 3 jambes, 1 en miss" in texte
    assert texte.endswith("Verdict : ROUGE")


def test_render_dit_les_courses_exclues_et_les_illisibles():
    rapport = _rapport()
    rapport["courses"]["exclues"] = [44760497694]
    rapport["par_course"] = [
        {
            "run": 11, "created_at": "2026-11-28T02:00:00Z", "event": "push",
            "conclusion": "success", "exclue": False, "jambes": 3, "miss": 1,
            "served": 1, "sans_restauration": 1, "illisibles": 0,
        },
        {
            "run": 12, "created_at": "2026-11-28T03:00:00Z", "event": "push",
            "conclusion": "in_progress", "exclue": True, "jambes": 0, "miss": 0,
            "served": 0, "sans_restauration": 0, "illisibles": 0,
        },
    ]
    texte = mod.render(rapport)
    assert "Courses exclues : 44760497694" in texte
    assert "run 11 (2026-11-28T02:00:00Z, push, success) : 3 jambes, 1 en miss" in texte
    # La course exclue n'est pas lue : elle n'apparait pas dans le detail.
    assert "run 12 (" not in texte


def test_main_ecrit_le_json_et_passe_la_fenetre(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
):
    recus: dict[str, Any] = {}

    def fausse_mesure(since: datetime, until: datetime | None, *args: Any) -> dict[str, Any]:
        recus["depuis"] = since
        recus["jusqua"] = until
        recus["autres"] = args
        return _rapport()

    monkeypatch.setattr(mod, "measure", fausse_mesure)
    sortie = tmp_path / "rapport.json"
    code = mod.main(
        [
            "--since", "2026-11-28T01:26:02Z",
            "--until", "2026-12-05T01:26:02Z",
            "--workflows", "w.yml",
            "--out", str(sortie),
        ]
    )
    assert code == 0
    assert recus["depuis"] == _moment("2026-11-28T01:26:02Z")
    assert recus["jusqua"] == _moment("2026-12-05T01:26:02Z")
    assert recus["autres"] == ("main", ["w.yml"], 0, set())
    ecrit = json.loads(sortie.read_text(encoding="utf-8"))
    assert ecrit["verdict"] == "ROUGE"
    assert ecrit["fenetre"]["jusqua"] == "2026-12-05T01:26:02Z"
    assert "Verdict : ROUGE" in capsys.readouterr().out


def test_main_transmet_les_courses_exclues(monkeypatch: pytest.MonkeyPatch, tmp_path: Path):
    recus: dict[str, Any] = {}

    def fausse_mesure(since: datetime, until: datetime | None, *args: Any) -> dict[str, Any]:
        recus["exclus"] = args[-1]
        return _rapport()

    monkeypatch.setattr(mod, "measure", fausse_mesure)
    mod.main(
        [
            "--since", "2026-11-28T01:26:02Z",
            "--workflows", "w.yml",
            "--exclude-run", "44760497694, 12",
            "--out", str(tmp_path / "r.json"),
        ]
    )
    assert recus["exclus"] == {44760497694, 12}


def test_main_refuse_un_arbre_sans_workflow_detecte(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
):
    monkeypatch.setattr(mod, "detect_workflows", lambda *a: [])
    assert mod.main([]) == 1
    assert "Aucun workflow" in capsys.readouterr().err


def test_main_sans_since_prend_days_jours(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
):
    recus: dict[str, Any] = {}

    def fausse_mesure(since: datetime, until: datetime | None, *args: Any) -> dict[str, Any]:
        recus["depuis"] = since
        recus["jusqua"] = until
        return _rapport()

    monkeypatch.setattr(mod, "measure", fausse_mesure)
    assert mod.main(
        ["--days", "3", "--workflows", "w.yml", "--out", str(tmp_path / "r.json")]
    ) == 0
    assert recus["jusqua"] is None
    assert (datetime.now(timezone.utc) - recus["depuis"]).total_seconds() == pytest.approx(
        3 * 86400, abs=60
    )


def test_main_sort_le_json_sur_stdout_sans_out(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
):
    monkeypatch.setattr(mod, "measure", lambda *a: _rapport())
    assert mod.main(["--since", "2026-11-28T01:26:02Z", "--workflows", "w.yml"]) == 0
    sortie = capsys.readouterr().out
    assert "Verdict : ROUGE" in sortie
    assert json.loads(sortie[sortie.index("{") :])["verdict"] == "ROUGE"
