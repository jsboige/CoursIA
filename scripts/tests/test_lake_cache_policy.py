"""Contrats de la politique de quota du cache Actions (#27727).

Le quota Actions (10 Go) est plus petit que l'ensemble de travail des lacs
de ``scripts/lean/ci_lakes.json`` : la purge de GitHub evictait des archives
encore utilisees, et chaque eviction se payait en ``Cache not found`` puis en
reconstruction a froid. La politique : seuls les lacs portes par la cle
``"lake-cache": "true"`` demandent leur archive ``.lake`` au cache Actions.

Un contrat par endroit ou la politique peut etre defaite en silence :

  1. le manifeste : la cle vaut exactement la chaine ``"true"``, et
     l'ensemble des lacs en cache est celui que la mesure a retenu ;
  2. le dispatcher : toute autre valeur est REFUSEE (sortie 2, avant toute
     matrice) -- un lac declare en cache puis jamais servi ne donne aucun
     rouge, le refus en tient lieu ;
  3. le composite ``lean-build`` : la restauration est sautee sauf sur la
     valeur exacte, et l'input garde le defaut ``'true'`` pour un appelant
     qui ne le pose pas (comportement historique) ;
  4. le job ``ci-matrix`` : la cle du manifeste arrive au composite telle
     quelle, la sauvegarde ``main only`` est gardee par la meme politique,
     et la source Mathlib partagee n'y est PAS soumise.

Charge les modules par importlib depuis le worktree (pattern maison des
tests de scripts) et lit les VRAIS fichiers du depot : c'est le contrat qui
protege le merge.
"""

from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

REPO = Path(__file__).resolve().parents[2]
MANIFEST = REPO / "scripts" / "lean" / "ci_lakes.json"
DISPATCH = REPO / "scripts" / "lean" / "lake_matrix_dispatch.py"
COMPOSITE = REPO / ".github" / "actions" / "lean-build" / "action.yml"
WORKFLOW = REPO / ".github" / "workflows" / "lean-build.yml"

# Lacs retenus par la mesure fondee sur l'issue #27727 : perte mesuree
# >= 5 min par run froid, ou jambe >= 30 min. Ajouter un lac ici est une
# decision de quota, pas un defaut : le test echoue tant que la decision
# n'est pas ecrite deux fois, dans le manifeste et ici.
# `nf-bb-185` (#27537, 22/12) : build a froid mesure 6 min 39 sous WSL, dont
# l'archive amont et les 268 sources epinglees sont materialisees sous
# `.lake/upstream/nf185/` par le pas `pre-build-script` ; l'archive `.lake`
# restauree les porte deja et evite leur re-telechargement.
CACHED_LAKES = {"knot", "conway", "busybeaver", "torchlean",
                "formal_logic", "galois", "nf-bb-185"}

RESTORE_IF = "inputs.lake-cache == 'true'"
SAVE_IF = ("github.ref == 'refs/heads/main' && matrix.lake-cache == 'true'"
           " && steps.build.outputs.lake-cache-hit != 'true'")


def _load(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def dispatch_mod():
    return _load(DISPATCH, "lake_cache_policy_dispatch_under_test")


@pytest.fixture(scope="module")
def manifest():
    return json.loads(MANIFEST.read_text(encoding="utf-8"))


def _manifest_with(manifest: dict, value) -> dict:
    """Le manifeste reel, la cle ``lake-cache`` du premier lac a ``value``."""
    lakes = [dict(e) for e in manifest["lakes"]]
    first = dict(lakes[0])
    first["lake-cache"] = value
    lakes[0] = first
    return {"lakes": lakes}


# --- 1. Manifeste --------------------------------------------------------


def test_manifest_cache_flags_are_exact_strings(dispatch_mod, manifest):
    assert dispatch_mod.invalid_cache_flags(manifest) == []
    for entry in manifest["lakes"]:
        if "lake-cache" in entry:
            assert entry["lake-cache"] == "true", entry["lake"]


def test_cached_lakes_are_the_measured_set(dispatch_mod, manifest):
    cached = {e["lake"] for e in manifest["lakes"]
              if dispatch_mod.lake_cached(e)}
    assert cached == CACHED_LAKES


def test_dispatch_passes_the_key_to_the_matrix(dispatch_mod, manifest):
    """L'entree du manifeste est rendue entiere : la cle atteint
    ``matrix.lake-cache`` pour un lac en cache, absente pour un autre."""
    self_cover = dispatch_mod.changed_lakes(
        list(dispatch_mod.GATE_SELF_COVER), manifest)
    flagged = {e["lake"] for e in self_cover if e.get("lake-cache")}
    assert flagged == CACHED_LAKES
    assert all(e["lake-cache"] == "true"
               for e in self_cover if "lake-cache" in e)
    # Un lac sans cache ne porte pas la cle : la matrice l'interpole en ''.
    uncached = [e for e in self_cover if e["lake"] not in CACHED_LAKES]
    assert uncached, "le manifeste n'a plus aucun lac sans cache"
    assert not any("lake-cache" in e for e in uncached)


# --- 2. Dispatcher : refus fail-CLOSED -----------------------------------


@pytest.mark.parametrize("value", ["True", True, "yes", "false", "", 1, None])
def test_dispatcher_refuses_any_value_but_true(dispatch_mod, manifest, value):
    bad = _manifest_with(manifest, value)
    lake = bad["lakes"][0]["lake"]
    assert dispatch_mod.invalid_cache_flags(bad) == [lake]
    with pytest.raises(ValueError) as excinfo:
        dispatch_mod.changed_lakes(
            ["MyIA.AI.Notebooks/Sudoku/sudoku_lean/src/Sudoku.lean"], bad)
    message = str(excinfo.value)
    assert "lake-cache" in message and lake in message


def test_dispatcher_accepts_an_absent_key(dispatch_mod, manifest):
    stripped = {"lakes": [
        {k: v for k, v in e.items() if k != "lake-cache"}
        for e in manifest["lakes"]]}
    assert dispatch_mod.invalid_cache_flags(stripped) == []
    assert not any(dispatch_mod.lake_cached(e) for e in stripped["lakes"])


def test_dispatcher_cli_exits_2_on_bad_flag(tmp_path, manifest):
    bad = tmp_path / "manifest.json"
    bad.write_text(
        json.dumps(_manifest_with(manifest, "True")), encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, str(DISPATCH), "--manifest", str(bad)],
        input="MyIA.AI.Notebooks/Sudoku/sudoku_lean/src/Sudoku.lean\n",
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert proc.returncode == 2
    assert "lake-matrix REFUSE" in proc.stderr
    assert "lake-cache" in proc.stderr
    # Aucune matrice n'est rendue : le refus precede toute selection.
    assert proc.stdout.strip() == ""


def test_dispatcher_cli_accepts_the_real_manifest():
    """Le manifeste reel passe le dispatcher : un self-cover rend les lacs
    non suspendus (regression du refus sur un fichier sain)."""
    proc = subprocess.run(
        [sys.executable, str(DISPATCH), "--manifest", str(MANIFEST)],
        input="scripts/lean/ci_lakes.json\n",
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert proc.returncode == 0, proc.stderr
    payload = json.loads(proc.stdout)
    assert payload["any"] is True
    assert payload["include"], "self-cover sans aucun lac"
    assert {e["lake"] for e in payload["include"]
            if e.get("lake-cache")} == CACHED_LAKES


# --- 3. Composite lean-build ---------------------------------------------


def test_composite_restores_only_on_the_exact_value():
    doc = yaml.safe_load(COMPOSITE.read_text(encoding="utf-8"))
    declared = doc["inputs"]["lake-cache"]
    # Defaut historique : un appelant qui ne pose pas l'input restaure.
    assert declared["default"] == "true"
    assert declared["required"] is False
    restore = [s for s in doc["runs"]["steps"] if s.get("id") == "lake-cache"]
    assert len(restore) == 1
    assert restore[0]["uses"] == "actions/cache/restore@v4"
    assert restore[0]["if"] == RESTORE_IF
    # Une seule restauration d'archive `.lake` : sans garde, elle retablirait
    # la ligne `Cache not found` pour un lac sans cache.
    lake_restores = [
        s for s in doc["runs"]["steps"]
        if s.get("uses") == "actions/cache/restore@v4"
        and str(s.get("with", {}).get("path", "")).endswith("/.lake")]
    assert lake_restores == restore


def test_shared_mathlib_source_is_not_subject_to_the_policy():
    """La source Mathlib partagee (une entree par rev, pour tous les lacs)
    garde sa propre condition : un lac sans cache continue de la lire."""
    doc = yaml.safe_load(COMPOSITE.read_text(encoding="utf-8"))
    shared = [s for s in doc["runs"]["steps"]
              if s.get("id") == "mathlib-src-cache"]
    assert len(shared) == 1
    assert shared[0]["if"] == "steps.mathlib-rev.outputs.rev != ''"


# --- 4. Job ci-matrix ----------------------------------------------------


def test_ci_matrix_passes_the_manifest_key_and_guards_the_save():
    doc = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    steps = doc["jobs"]["ci-matrix"]["steps"]
    build = [s for s in steps
             if s.get("uses", "").endswith("actions/lean-build")]
    assert len(build) == 1
    # `|| ''` : une cle absente s'interpole en chaine vide, jamais en "null".
    assert build[0]["with"]["lake-cache"] == (
        "${{ matrix.lake-cache || '' }}")
    saves = [s for s in steps if s.get("uses") == "actions/cache/save@v4"]
    lake_save = [s for s in saves
                 if s["with"]["path"] == "${{ matrix.project-path }}/.lake"]
    assert len(lake_save) == 1
    # La sauvegarde est gardee par la politique : sans la clause, un lac
    # sans cache (restauration sautee, `lake-cache-hit` vide) satisferait
    # `'' != 'true'` et ecrirait l'archive qu'on a decide de ne pas tenir.
    assert lake_save[0]["if"] == SAVE_IF
    shared_save = [
        s for s in saves
        if s["with"]["path"] == "${{ runner.temp }}/mathlib-src"]
    assert len(shared_save) == 1
    assert "lake-cache" not in shared_save[0]["if"]
