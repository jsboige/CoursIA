"""Tests de scripts/lean/lake_matrix_dispatch.py et
scripts/ci/check_lake_matrix_paths.py (#13751 pilote).

Charge les modules par importlib depuis le worktree (pattern maison des
tests de scripts), construit des manifestes/workflows de fixture MINIMAUX,
et verifie les trois contrats :

  1. selection par fnmatch (un chemin change -> un lake) ;
  2. self-cover GATE_SELF_COVER -> TOUS les lakes (lecon #8712), sauf une
     jambe suspendue au manifeste (#28095) : le diff n'a plus d'effet sur
     la suspension (decision du 08/12 sur #29362), et la jambe sautee est
     rendue avec son tracker dans `suspended-legs` ;
  3. garde fail-CLOSED : chemin de manifeste absent de l'union ->
     exit 1 ; dispatcher historique encore present -> exit 1.

La garde est aussi testee CONTRE LES VRAIS FICHIERS du depot (manifeste +
workflow reels) : c'est le contrat qui protege le merge.
"""

from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
DISPATCH = REPO_ROOT / "scripts" / "lean" / "lake_matrix_dispatch.py"
GUARD = REPO_ROOT / "scripts" / "ci" / "check_lake_matrix_paths.py"


def _load(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def dispatch_mod():
    return _load(DISPATCH, "lake_matrix_dispatch_under_test")


@pytest.fixture(scope="module")
def manifest():
    return json.loads(
        (REPO_ROOT / "scripts" / "lean" / "ci_lakes.json")
        .read_text(encoding="utf-8"))


# --- Selection -----------------------------------------------------------


def test_one_changed_file_selects_its_lake(dispatch_mod, manifest):
    lakes = dispatch_mod.changed_lakes(
        ["MyIA.AI.Notebooks/Sudoku/sudoku_lean/src/Sudoku.lean"], manifest)
    assert [l["lake"] for l in lakes] == ["sudoku"]


def test_nested_lean_file_matches_glob(dispatch_mod, manifest):
    lakes = dispatch_mod.changed_lakes(
        ["MyIA.AI.Notebooks/GameTheory/minimax_lean/Nim/Core.lean"], manifest)
    assert [l["lake"] for l in lakes] == ["minimax"]


def test_lakefile_toml_triggers(dispatch_mod, manifest):
    # Filtre ancre sur un lakefile.toml REEL (lean_game_defs) depuis que les
    # filtres morts (fichiers inexistants, ex discrepancy_lean) sont retires.
    lakes = dispatch_mod.changed_lakes(
        ["MyIA.AI.Notebooks/GameTheory/lean_game_defs/lakefile.toml"], manifest)
    assert [l["lake"] for l in lakes] == ["gamedefs"]


def test_two_lakes_selected_in_manifest_order(dispatch_mod, manifest):
    lakes = dispatch_mod.changed_lakes(
        ["MyIA.AI.Notebooks/Search/search_lean/lakefile.lean",
         "MyIA.AI.Notebooks/QuantConnect/kelly_lean/lean-toolchain"],
        manifest)
    # Ordre du manifeste (kelly avant search), pas l'ordre des fichiers.
    assert [l["lake"] for l in lakes] == ["kelly", "search"]


def test_unrelated_file_selects_nothing(dispatch_mod, manifest):
    assert dispatch_mod.changed_lakes(
        ["docs/reference/whatever.md"], manifest) == []


def _suspended_names(dispatch_mod, manifest) -> list[str]:
    """Noms des lakes dont la jambe CI est suspendue au manifeste."""
    return [e["lake"] for e in manifest["lakes"] if dispatch_mod.leg_suspended(e)]


def test_self_cover_file_selects_all_but_suspended_legs(dispatch_mod, manifest):
    """Le self-cover declenche TOUS les lakes, sauf une jambe suspendue au
    manifeste (#28095, tracker #29465) : la cle est lue dans le manifeste,
    le diff ne la porte pas. Les jambes sautees sortent au resume de la
    matrice, avec leur tracker (decision du 08/12).

    La relation "tous sauf la jambe suspendue" est exercee sur une entree
    SYNTHETIQUE : depuis la levee de #29465, le manifeste reel ne porte
    plus de suspension, et une relation verifiee sur un jeu vide ne
    prouve rien. Le manifeste reel reste verifie par la suite.
    """
    suspendu = {
        "lake": "exemple_suspendu",
        "project-path": "MyIA.AI.Notebooks/Exemples/exemple_suspendu_lean",
        "display-name": "exemple_suspendu_lean",
        "ci-leg": "suspended-until-cached",
        "ci-leg-tracker": "#29465",
        "paths": [
            "MyIA.AI.Notebooks/Exemples/exemple_suspendu_lean/**.lean",
            "MyIA.AI.Notebooks/Exemples/exemple_suspendu_lean/lakefile.lean",
        ],
    }
    manifeste = dict(manifest, lakes=[*manifest["lakes"], suspendu])
    suspended = _suspended_names(dispatch_mod, manifeste)
    lakes = dispatch_mod.changed_lakes(
        ["scripts/lean/ci_lakes.json"], manifeste)
    names = [l["lake"] for l in lakes]
    assert names == [l["lake"] for l in manifeste["lakes"]
                     if l["lake"] not in suspended]
    assert [s["lake"] for s in dispatch_mod.skipped_legs(
        ["scripts/lean/ci_lakes.json"], manifeste)] == suspended
    assert suspended, "la jambe synthetique doit rester suspendue"
    # Le contrat complet (les trois cas demandes et le resume) est dans
    # scripts/tests/test_lean_ci_leg_suspension.py.


def test_every_self_cover_entry_selects_all_but_suspended(dispatch_mod, manifest):
    suspended = _suspended_names(dispatch_mod, manifest)
    attendu = len(manifest["lakes"]) - len(suspended)
    for f in dispatch_mod.GATE_SELF_COVER:
        lakes = dispatch_mod.changed_lakes([f], manifest)
        assert len(lakes) == attendu, f(
            "self-cover {f} ne declenche pas tous les lakes non suspendus")


# --- Declarer un lac n'est pas changer le gate ---------------------------

WORKFLOW = ".github/workflows/lean-ci-matrix.yml"
MANIFEST = "scripts/lean/ci_lakes.json"
OLD_HOME = "MyIA.AI.Notebooks/SymbolicAI/Ancien/sudoku_lean"
NEW_HOME = "MyIA.AI.Notebooks/Sudoku/sudoku_lean"


@pytest.fixture()
def moved_lake(manifest):
    """Le lac sudoku vient d'etre deplace : (changed, tete, base)."""
    head = {p: (REPO_ROOT / p).read_text(encoding="utf-8")
            for p in (WORKFLOW, MANIFEST)}
    base = {p: t.replace(NEW_HOME, OLD_HOME) for p, t in head.items()}
    assert all(base[p] != head[p] for p in head)
    changed = [WORKFLOW, MANIFEST, f"{OLD_HOME}/lakefile.lean",
               f"{NEW_HOME}/lakefile.lean"]
    return changed, head, base


def _designated(mod, changed, manifest, head, base):
    declared = mod.declarative_gate_lakes(
        changed, manifest, head.get, base.get)
    return declared, [e["lake"] for e in
                      mod.changed_lakes(changed, manifest, declared)]


def test_moved_lake_selects_only_that_lake(dispatch_mod, manifest, moved_lake):
    declared, lakes = _designated(dispatch_mod, moved_lake[0], manifest,
                                  *moved_lake[1:])
    assert declared == {"sudoku"}
    assert lakes == ["sudoku"]


def test_union_comment_only_edit_selects_nothing(dispatch_mod, manifest,
                                                 moved_lake):
    _, head, _ = moved_lake
    base = {WORKFLOW: head[WORKFLOW] + "\n# ancien commentaire\n"}
    declared, lakes = _designated(dispatch_mod, [WORKFLOW], manifest, head, base)
    assert declared == set() and lakes == []


def test_unquoted_union_line_is_still_a_declaration(dispatch_mod, manifest,
                                                    moved_lake):
    """Retirer les quotes d'une ligne de l'union reste une declaration."""
    changed, head, base = moved_lake
    quoted = f"'{OLD_HOME}/lakefile.lean'"
    assert quoted in base[WORKFLOW]
    base = {**base, WORKFLOW: base[WORKFLOW].replace(quoted, quoted[1:-1])}
    declared, _ = _designated(dispatch_mod, changed, manifest, head, base)
    assert declared == {"sudoku"}


def test_removed_lake_keeps_full_self_cover(dispatch_mod, manifest,
                                            moved_lake):
    """Un lac retire du manifeste n'est porte par aucune entree restante :
    sans ce cas, la matrice entiere serait sautee."""
    _, head, _ = moved_lake
    old = json.loads(head[MANIFEST])
    old["lakes"].append({**old["lakes"][0], "lake": "lac_retire"})
    declared, lakes = _designated(dispatch_mod, [MANIFEST], manifest, head,
                                  {MANIFEST: json.dumps(old)})
    assert declared is None
    assert lakes == [e["lake"] for e in manifest["lakes"]
                     if not dispatch_mod.leg_suspended(e)]


@pytest.mark.parametrize("path, old, new", [
    # une etape, une condition ou un declencheur du gate lui-meme
    (WORKFLOW, "timeout-minutes: 10", "timeout-minutes: 11"),
    (WORKFLOW, "      - 'scripts/lean/lake_matrix_dispatch.py'\n", ""),
    # une cle de premier niveau du manifeste s'applique a tous les lacs
    (MANIFEST, '"lakes": [', '"defaut": "x",\n  "lakes": ['),
])
def test_real_gate_change_keeps_full_self_cover(dispatch_mod, manifest,
                                                moved_lake, path, old, new):
    changed, head, base = moved_lake
    assert old in base[path]
    base = {**base, path: base[path].replace(old, new)}
    declared, lakes = _designated(dispatch_mod, changed, manifest, head, base)
    assert declared is None
    assert lakes == [e["lake"] for e in manifest["lakes"]
                     if not dispatch_mod.leg_suspended(e)]


@pytest.mark.parametrize("line", [
    "- 'MyIA.AI.Notebooks/Sudoku/{}/lakefile.lean'",   # donnee d'un script
    "# seuil {}",                                      # ligne d'un heredoc
])
def test_script_body_edit_keeps_full_self_cover(dispatch_mod, manifest,
                                                moved_lake, line):
    """Une ligne de l'union lue hors de ``on.*.paths`` n'est pas une
    declaration : dans un bloc ``run: |``, la changer change le gate."""
    head = moved_lake[1][WORKFLOW]
    marker = "        run: |\n"
    assert marker in head
    pair = [head.replace(marker, f"{marker}          {line.format(v)}\n", 1)
            for v in ("apres", "avant")]
    declared, lakes = _designated(dispatch_mod, [WORKFLOW], manifest,
                                  {WORKFLOW: pair[0]}, {WORKFLOW: pair[1]})
    assert declared is None
    assert lakes == [e["lake"] for e in manifest["lakes"]
                     if not dispatch_mod.leg_suspended(e)]


def test_union_line_outside_paths_key_keeps_full_self_cover(
        dispatch_mod, manifest, moved_lake):
    """``paths-ignore`` exclut des lacs du declenchement : ce n'est pas une
    declaration de lac."""
    head = moved_lake[1][WORKFLOW]
    ignored = ("  push:\n    paths-ignore:\n"
               "      - 'MyIA.AI.Notebooks/Sudoku/sudoku_lean/**.lean'\n")
    base = head.replace("  push:\n", ignored, 1)
    moved = head.replace("  push:\n", ignored.replace("Sudoku", "Search"), 1)
    declared, _ = _designated(dispatch_mod, [WORKFLOW], manifest,
                              {WORKFLOW: moved}, {WORKFLOW: base})
    assert declared is None


@pytest.mark.parametrize("extra", [
    ".github/workflows/lean-build.yml",
    ".github/actions/lean-build/action.yml",
    "scripts/lean/lake_matrix_dispatch.py",
])
def test_other_gate_file_keeps_full_self_cover(dispatch_mod, manifest,
                                               moved_lake, extra):
    changed, head, base = moved_lake
    declared, _ = _designated(dispatch_mod, [*changed, extra], manifest,
                              head, base)
    assert declared is None


@pytest.mark.parametrize("broken", [
    lambda head, base: {},                                 # base illisible
    lambda head, base: head,                               # mauvais commit
    lambda head, base: {**base, MANIFEST: "{ pas du json"},
])
def test_unproven_comparison_keeps_full_self_cover(dispatch_mod, manifest,
                                                   moved_lake, broken):
    changed, head, base = moved_lake
    declared, _ = _designated(dispatch_mod, changed, manifest, head,
                              broken(head, base))
    assert declared is None


def test_cli_without_base_ref_keeps_full_self_cover(dispatch_mod, tmp_path,
                                                    manifest, capsys,
                                                    monkeypatch, moved_lake):
    """``workflow_dispatch`` passe une base vide : tout est lance."""
    changed, head, base = moved_lake
    monkeypatch.setattr(dispatch_mod, "_git_text", lambda ref, path: (
        head if ref == "HEAD" else base).get(path))
    listing = tmp_path / "changed.txt"
    listing.write_text("\n".join(changed), encoding="utf-8")
    runs = {}
    for ref in ("", "HEAD^1"):
        assert dispatch_mod.main(
            ["--changed-file", str(listing), "--base-ref", ref]) == 0
        runs[ref] = [e["lake"] for e in
                     json.loads(capsys.readouterr().out)["include"]]
    assert runs["HEAD^1"] == ["sudoku"]
    assert len(runs[""]) == sum(not dispatch_mod.leg_suspended(e)
                                for e in manifest["lakes"])


def test_workflow_passes_the_base_to_the_dispatcher():
    text = (REPO_ROOT / WORKFLOW).read_text(encoding="utf-8")
    assert '--base-ref "$BASE_REF"' in text
    assert "github.event_name == 'pull_request' && 'HEAD^1'" in text


def test_dedup_when_glob_and_literal_both_match(dispatch_mod, manifest):
    # Un commit qui touche lakefile.lean ET un .lean profond du meme lake :
    # le lake n'apparait qu'une fois.
    lakes = dispatch_mod.changed_lakes(
        ["MyIA.AI.Notebooks/Sudoku/sudoku_lean/lakefile.lean",
         "MyIA.AI.Notebooks/Sudoku/sudoku_lean/src/Deep.lean"],
        manifest)
    assert [l["lake"] for l in lakes] == ["sudoku"]


# --- CLI : format outputs-file --------------------------------------------


def test_outputs_file_format(tmp_path, manifest):
    changed = tmp_path / "changed.txt"
    changed.write_text(
        "MyIA.AI.Notebooks/GameTheory/assignment_lean/A.lean\n", encoding="utf-8")
    out = tmp_path / "gh_outputs.txt"
    rc = subprocess.call(
        [sys.executable, str(DISPATCH),
         "--changed-file", str(changed), "--outputs-file", str(out)])
    assert rc == 0
    text = out.read_text(encoding="utf-8")
    lines = dict(l.split("=", 1) for l in text.strip().splitlines())
    assert lines["any"] == "true"
    payload = json.loads(lines["lake-set"])
    assert [e["lake"] for e in payload["include"]] == ["assignment"]
    # Chaque entree porte les cles que la matrice consomme.
    entry = payload["include"][0]
    for k in ("lake", "project-path", "display-name",
              "sorry-baseline", "sorry-filter-mode"):
        assert k in entry, f"cle matrice manquante: {k}"


def test_dispatch_preserves_optional_blocking_profile_only_for_conway(
        dispatch_mod, manifest):
    """Le dispatcher transmet l'entree complete du manifeste : les cles
    dual-leg doivent survivre au rendu de matrice sans devenir un defaut
    pour les autres lakes."""
    changed = [
        "MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata/conway_lean/Conway/KochenSpecker.lean"
    ]
    entries = dispatch_mod.changed_lakes(changed, manifest)
    assert len(entries) == 1
    assert entries[0]["lake"] == "conway"
    assert entries[0]["axiom-blocking-target-modules"] == (
        "Conway.KochenSpecker,Conway.FreeWillTheorem")
    other = dispatch_mod.changed_lakes(
        ["MyIA.AI.Notebooks/Sudoku/sudoku_lean/src/Sudoku.lean"], manifest)
    assert len(other) == 1 and other[0]["lake"] == "sudoku"
    assert not any(key.startswith("axiom-blocking-") for key in other[0])


def test_outputs_file_empty_intersection_any_false(tmp_path):
    changed = tmp_path / "changed.txt"
    changed.write_text("README.md\n", encoding="utf-8")
    out = tmp_path / "gh_outputs.txt"
    subprocess.call([sys.executable, str(DISPATCH),
                     "--changed-file", str(changed),
                     "--outputs-file", str(out)])
    text = out.read_text(encoding="utf-8")
    lines = dict(l.split("=", 1) for l in text.strip().splitlines())
    assert lines["any"] == "false"
    assert json.loads(lines["lake-set"])["include"] == []
    assert json.loads(lines["suspended-legs"]) == []


# --- Garde : fail-CLOSED ---------------------------------------------------


def _write_workflow(path: Path, push_paths: list[str], pr_paths: list[str]):
    doc = {
        "on": {
            "push": {"branches": ["main"], "paths": push_paths},
            "pull_request": {"branches": ["main"],
                             "types": ["opened", "synchronize"],
                             "paths": pr_paths},
        },
        "jobs": {"changes": {"runs-on": "ubuntu-latest"}},
    }
    import yaml
    path.write_text(yaml.safe_dump(doc, sort_keys=False), encoding="utf-8")
    return path


def _materialize_gate_files(root: Path, paths: list[str]):
    """Le garde verifie l'existence sur disque des self-covers ``.github/`` et
    ``scripts/`` references par l'union. Depuis #17374 le manifeste lui-meme
    porte de tels chemins (gate certifie de gametheory) : une fixture dont
    l'union derive du manifeste doit les materialiser, sinon le rouge vient
    du mauvais contrat."""
    for p in paths:
        if p.startswith((".github/", "scripts/")):
            f = root / p
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text("", encoding="utf-8")


def test_guard_green_on_repo_files():
    rc = subprocess.call([sys.executable, str(GUARD)])
    assert rc == 0, "le garde doit etre vert sur l'etat livre du depot"


def test_guard_red_when_manifest_path_missing_from_push(tmp_path, manifest):
    wf = _write_workflow(
        tmp_path / "wf.yml",
        push_paths=[],  # push vide -> chaque chemin manque
        pr_paths=[p for l in manifest["lakes"] for p in l["paths"]],
    )
    rc = subprocess.call(
        [sys.executable, str(GUARD),
         "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
         "--workflow", str(wf), "--repo-root", str(REPO_ROOT)])
    assert rc == 1


def test_guard_red_when_only_pr_block_covers(tmp_path, manifest):
    """Le push couvre, le pull_request oublie un lake -> fail-CLOSED."""
    all_paths = [p for l in manifest["lakes"] for p in l["paths"]]
    pr_paths = [p for p in all_paths if not p.startswith(
        "MyIA.AI.Notebooks/Sudoku/")]
    wf = _write_workflow(tmp_path / "wf.yml", all_paths, pr_paths)
    rc = subprocess.call(
        [sys.executable, str(GUARD),
         "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
         "--workflow", str(wf), "--repo-root", str(REPO_ROOT)])
    assert rc == 1


def test_guard_red_when_legacy_dispatcher_still_present(tmp_path, manifest):
    all_paths = [p for l in manifest["lakes"] for p in l["paths"]]
    _materialize_gate_files(tmp_path, all_paths)
    wf = _write_workflow(tmp_path / "wf.yml", all_paths, all_paths)
    legacy = tmp_path / ".github" / "workflows" / "lean-sudoku.yml"
    legacy.parent.mkdir(parents=True)
    legacy.write_text("name: legacy\n", encoding="utf-8")
    rc = subprocess.call(
        [sys.executable, str(GUARD),
         "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
         "--workflow", str(wf), "--repo-root", str(tmp_path)])
    assert rc == 1


def test_guard_red_on_path_overlap_with_foreign_filename(tmp_path, manifest):
    """Lecon #17336 : le check par nom rate les wrappers dont le nom ne
    derive PAS du lake (lean-serre.yml couvrait serre100_lean). Le critere
    effectif = recroisement des on.paths, independant du nom de fichier."""
    all_paths = [p for l in manifest["lakes"] for p in l["paths"]]
    _materialize_gate_files(tmp_path, all_paths)
    wf = _write_workflow(tmp_path / "wf.yml", all_paths, all_paths)
    serre_path = next(p for l in manifest["lakes"]
                      if l["lake"] == "serre100" for p in l["paths"])
    # Nom de fichier volontairement ETANGER au lake : "lean-serre.yml" != serre100
    wrapper = tmp_path / ".github" / "workflows" / "lean-serre.yml"
    wrapper.parent.mkdir(parents=True, exist_ok=True)
    wrapper.write_text(
        "name: Lean CI (serre100_lean)\n"
        "on:\n"
        "  push:\n"
        f"    paths: ['{serre_path}']\n"
        "  pull_request:\n"
        f"    paths: ['{serre_path}']\n",
        encoding="utf-8")
    rc = subprocess.call(
        [sys.executable, str(GUARD),
         "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
         "--workflow", str(wf), "--repo-root", str(tmp_path)])
    assert rc == 1


def test_guard_red_on_tranched_pair_since_17374(tmp_path, manifest):
    """#17374 a tranche les deux paires historiques : l'allowlist est VIDE et
    le garde est strict -- le recroisement qui etait tolere (wrapper
    asymmetric x gamedefsext) rougit maintenant."""
    all_paths = [p for l in manifest["lakes"] for p in l["paths"]]
    _materialize_gate_files(tmp_path, all_paths)
    wf = _write_workflow(tmp_path / "wf.yml", all_paths, all_paths)
    gamedefsext = next(l for l in manifest["lakes"]
                       if l["lake"] == "gamedefsext")
    wrapper = tmp_path / ".github" / "workflows" / "lean-asymmetric-information.yml"
    wrapper.parent.mkdir(parents=True, exist_ok=True)
    wrapper.write_text(
        "name: Lean Asymmetric Information CI\n"
        "on:\n"
        "  push:\n"
        f"    paths: ['{gamedefsext['paths'][0]}']\n"
        "  pull_request:\n"
        f"    paths: ['{gamedefsext['paths'][0]}']\n",
        encoding="utf-8")
    rc = subprocess.call(
        [sys.executable, str(GUARD),
         "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
         "--workflow", str(wf), "--repo-root", str(tmp_path)])
    assert rc == 1


def test_guard_allowlist_mechanism_silences_a_declared_pair(
        tmp_path, manifest, monkeypatch):
    """L'allowlist est vide depuis #17374, mais le MECANISME demeure : une
    paire declaree (dette temporaire citee par son issue) ne rougit pas le
    garde. La constante est patchee in-process -- sur disque elle reste vide
    (pinned par test_axiom_matrix_wiring)."""
    all_paths = [p for l in manifest["lakes"] for p in l["paths"]]
    _materialize_gate_files(tmp_path, all_paths)
    wf = _write_workflow(tmp_path / "wf.yml", all_paths, all_paths)
    gamedefsext = next(l for l in manifest["lakes"]
                       if l["lake"] == "gamedefsext")
    wrapper = tmp_path / ".github" / "workflows" / "lean-asymmetric-information.yml"
    wrapper.parent.mkdir(parents=True, exist_ok=True)
    wrapper.write_text(
        "name: Lean Asymmetric Information CI\n"
        "on:\n"
        "  push:\n"
        f"    paths: ['{gamedefsext['paths'][0]}']\n"
        "  pull_request:\n"
        f"    paths: ['{gamedefsext['paths'][0]}']\n",
        encoding="utf-8")
    guard = _load(GUARD, "check_lake_matrix_paths_under_test")
    monkeypatch.setattr(
        guard, "KNOWN_DOUBLE_TRIGGERS",
        {("lean-asymmetric-information.yml", "gamedefsext")})
    rc = guard.main([
        "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
        "--workflow", str(wf), "--repo-root", str(tmp_path)])
    assert rc == 0


def test_guard_green_on_full_coverage_with_fake_repo(tmp_path, manifest):
    all_paths = [p for l in manifest["lakes"] for p in l["paths"]]
    _materialize_gate_files(tmp_path, all_paths)
    wf = _write_workflow(tmp_path / "wf.yml", all_paths, all_paths)
    # Pas de dispatcher legacy ; les self-covers .github/scripts references
    # par l'union (le manifeste en porte depuis #17374) sont materialises
    # par la fixture : vert.
    rc = subprocess.call(
        [sys.executable, str(GUARD),
         "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
         "--workflow", str(wf), "--repo-root", str(tmp_path)])
    assert rc == 0


def test_guard_red_on_dead_self_cover_path(tmp_path, manifest):
    all_paths = [p for l in manifest["lakes"] for p in l["paths"]]
    wf = _write_workflow(
        tmp_path / "wf.yml",
        all_paths + ["scripts/lean/does_not_exist.py"],
        all_paths + ["scripts/lean/does_not_exist.py"],
    )
    rc = subprocess.call(
        [sys.executable, str(GUARD),
         "--manifest", str(REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"),
         "--workflow", str(wf), "--repo-root", str(REPO_ROOT)])
    assert rc == 1


def test_elan_action_relance_toute_la_matrice(dispatch_mod, manifest):
    """L'action qui installe la toolchain est un fichier du gate (#29946)."""
    changed = [".github/actions/lean-elan/action.yml"]
    assert dispatch_mod.changed_lakes(changed, manifest) == [
        e for e in manifest["lakes"] if not dispatch_mod.leg_suspended(e)]


def test_elan_action_est_dans_les_deux_listes_de_chemins():
    """L'action figure dans la liste ``push`` ET dans la liste ``pull_request``."""
    import yaml
    texte = (REPO_ROOT / ".github/workflows/lean-ci-matrix.yml").read_text(encoding="utf-8")
    doc = yaml.safe_load(texte)
    # PyYAML lit la cle ``on`` comme le booleen True.
    declencheurs = doc.get("on") or doc[True]
    for evenement in ("push", "pull_request"):
        assert ".github/actions/lean-elan/action.yml" in declencheurs[evenement]["paths"], evenement
