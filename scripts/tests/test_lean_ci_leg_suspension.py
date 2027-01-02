"""Suspension d'une jambe CI Lean (#28095, tracker #29465).

La jambe ``differential_lean`` de la matrice Lean CI ne finit pas sa
dependance amont dans le plafond du runner (300 min) : sur la branche de
#28095, 9 departs, 0 verdict, au moins 2 212 minutes de runner consommees.
Le remede R1 (decide par le coordinateur le 29/11) n'est PAS de retirer le
lac : c'est une **suspension de jambe** declaree au manifeste. La cle
``"ci-leg": "suspended-until-cached"`` sur l'entree du lac dit que la
matrice ne lance plus ce lac.

La suspension NOMME SON TRACKER : la cle ``"ci-leg-tracker": "#29465"``
dit quelle issue porte la levee (acceptation 4 de #29362). La suspension
a change de lac et de tracker le 2026-11-30 (option D : le temoin
Poincare isole dans son propre lac -- la suspension passe de
``differential`` a ``differential_poincare``, tracker ``#29465``) --
c'est pourquoi ce module lit le lac ET le tracker dans l'entree du
manifeste plutot que de les coder en dur. Une
suspension sans tracker est une jambe que plus personne ne reveillera :
le dispatcher la REFUSE (exit 2) plutot que de sauter un lac en silence.

PERIMETRE (decision du coordinateur du 08/12 sur #29362, apres la mesure
du 07/12 -- le perimetre etroit du 29/11 est retire) :

  - une jambe suspendue n'est JAMAIS dispatchee : ni par le deploiement
    self-cover du gate (workflow, composite, dispatcher, manifeste), ni
    par une PR qui touche le lac, son lakefile ou ses ``.lean`` ;
  - le dispatcher la saute en l'ecrivant au resume de la matrice, avec
    son tracker : sortie ``skipped``, output ``suspended-legs``, annotation
    ``::warning::`` et resume d'etape ; une jambe que le diff ne designait
    pas n'est pas ecrite comme sautee ;
  - le lac reste DECLARE au manifeste : ``undeclared_lakes()`` continue de
    le voir, et une PR qui touche sa racine n'est jamais signalee comme
    "lake non declare" -- ce serait un rouge de fausse cause.

Ce que cela coute, ecrit : tant que le cache du rev epingle n'existe pas,
le lac suspendu n'est compile nulle part dans la matrice ; le trou porte
le nom et l'echeance de son tracker (acceptation 4 de #29362).

Ce fichier fixe les cas demandes (self-cover / PR qui touche le lac /
lakefile non declare), le resume des jambes sautees, et les trois
garde-fous (la suspension est lue DANS le manifeste, la suspension nomme
son tracker, et le lac reste declare).
"""

from __future__ import annotations

import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
DISPATCH = REPO_ROOT / "scripts" / "lean" / "lake_matrix_dispatch.py"
ATTESTATION = REPO_ROOT / "scripts" / "lean" / "lean_build_attestation.py"
MANIFEST_PATH = REPO_ROOT / "scripts" / "lean" / "ci_lakes.json"

# Fichiers du gate : un changement de l'un d'eux declenche le deploiement
# de TOUS les lakes du manifeste.
SELF_COVER_FILE = "scripts/lean/ci_lakes.json"

# Le lac suspendu et son tracker, lus du manifeste reel (pas en dur) :
# l'entree qui porte la cle de suspension designe elle-meme le lac et
# l'issue qui porte sa levee. Deplacer la suspension d'un lac a l'autre
# ne demande donc aucun retouchage ici -- c'est le contrat que la
# docstring du module annonce, et le faire respecter vaut mieux que
# suivre l'etat du jour a la main.
#
# La levee de #29465 a retire la derniere suspension du manifeste reel.
# Le mecanisme de suspension reste couvert par une entree SYNTHETIQUE :
# un organe dont le comportement disparait avec son dernier cas reel
# cesse d'etre verifie -- c'est le trou que ce fallback bouche.
_MANIFESTE_REEL = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
_SUSPENDUS_REELS = [e for e in _MANIFESTE_REEL["lakes"]
                    if e.get("ci-leg") == "suspended-until-cached"]
_LAC_EXEMPLE = {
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
_MANIFESTE_TEST = (_MANIFESTE_REEL if _SUSPENDUS_REELS
                   else {"lakes": [*_MANIFESTE_REEL["lakes"], _LAC_EXEMPLE]})
_SUSPENDUS_TEST = [e for e in _MANIFESTE_TEST["lakes"]
                   if e.get("ci-leg") == "suspended-until-cached"]
assert len(_SUSPENDUS_TEST) == 1, (
    "le manifeste de test doit porter exactement une suspension de jambe CI, "
    f"il en porte {len(_SUSPENDUS_TEST)}")
LAKE_SUSPENDU = _SUSPENDUS_TEST[0]["lake"]
TRACKER_SUSPENDU = _SUSPENDUS_TEST[0].get("ci-leg-tracker", "")


def _load(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def dispatch_mod():
    return _load(DISPATCH, "lake_matrix_dispatch_under_test")


@pytest.fixture(scope="module")
def attestation_mod():
    return _load(ATTESTATION, "lean_build_attestation_under_test")


@pytest.fixture(scope="module")
def manifest():
    """Le manifeste de test : le reel, plus une suspension synthetique
    quand le reel n'en porte aucune (le mecanisme reste couvert)."""
    return _MANIFESTE_TEST


@pytest.fixture(scope="module")
def lac_suspendu(manifest):
    """L'entree de manifeste du lac suspendu."""
    entries = [e for e in manifest["lakes"]
                if e.get("lake") == LAKE_SUSPENDU]
    assert len(entries) == 1, "le lac suspendu doit etre au manifeste"
    return entries[0]


# --- La levee de #29465 : le lac Poincare n'est plus suspendu ---------------


def test_la_jambe_poincare_n_est_plus_suspendue(dispatch_mod):
    """La levee de #29465 : la jambe `differential_poincare` est declaree au
    manifeste SANS cle de suspension, et son lac porte desormais le
    `pre-build-script` qui restaure les artefacts de l'amont epingle.

    C'est le temoin de la levee : sans cette entree, la suspension
    disparaitrait du manifeste sans que rien ne dise que la jambe
    repart -- et le restaurateur pourrait disparaitre du meme coup.
    """
    entrees = [e for e in _MANIFESTE_REEL["lakes"]
               if e["lake"] == "differential_poincare"]
    assert len(entrees) == 1, "le lac Poincare doit rester declare au manifeste"
    entree = entrees[0]
    assert dispatch_mod.leg_suspended(entree) is False
    assert entree.get("pre-build-script") == (
        "scripts/lean/restore_differential_poincare_artifact.py")
    assert "scripts/lean/restore_differential_poincare_artifact.py" in entree["paths"]


# --- La suspension est declaree au manifeste, pas codee en dur --------------


def test_le_manifeste_declare_la_suspension(lac_suspendu, dispatch_mod):
    """La cle est lue dans le manifeste : le dispatcher n'a aucune liste
    de lacs suspendus en dur."""
    assert lac_suspendu.get("ci-leg") == "suspended-until-cached"
    assert dispatch_mod.leg_suspended(lac_suspendu) is True


def test_aucun_autre_lac_n_est_suspendu(manifest, dispatch_mod):
    suspendus = [e["lake"] for e in manifest["lakes"]
                 if dispatch_mod.leg_suspended(e)]
    assert suspendus == [LAKE_SUSPENDU]


# --- La suspension nomme son tracker (fail-CLOSED) -------------------------


def test_la_suspension_nomme_son_tracker(lac_suspendu, dispatch_mod):
    """La suspension porte l'issue qui la releve : sans elle, la jambe
    skipee n'a plus de reveil. Le tracker attendu est celui que l'entree
    du manifeste declare (``#29465`` aujourd'hui, ``#29362`` a l'ouverture
    de la suspension), et sa forme est verifiee : une reference d'issue,
    pas une valeur libre."""
    tracker = dispatch_mod.leg_tracker(lac_suspendu)
    assert tracker == TRACKER_SUSPENDU
    assert re.fullmatch(r"#\d+", tracker), tracker
    assert dispatch_mod.untracked_suspensions(
        {"lakes": [lac_suspendu]}) == []


def test_une_suspension_sans_tracker_est_refusee(dispatch_mod, lac_suspendu):
    """Une suspension sans tracker est REFUSEE, jamais honoree en
    silence : le dispatcher leve avant de construire la moindre matrice
    (une jambe skipee sans reveil = un trou muet dans la CI)."""
    sans_tracker = {k: v for k, v in lac_suspendu.items()
                    if k != "ci-leg-tracker"}
    manifeste = {"lakes": [sans_tracker]}
    assert dispatch_mod.untracked_suspensions(manifeste) == [LAKE_SUSPENDU]
    with pytest.raises(ValueError, match="tracker"):
        dispatch_mod.changed_lakes([SELF_COVER_FILE], manifeste)


def test_un_tracker_de_forme_invalide_est_refuse(dispatch_mod, lac_suspendu):
    """Le tracker est une reference d'issue (``#29465`` aujourd'hui). Une
    valeur libre (``bientot``, ``TBD``, ``29362`` sans diese) n'est pas
    un reveil."""
    for invalide in ("bientot", "TBD", "29362", "#abc", ""):
        entry = dict(lac_suspendu, **{"ci-leg-tracker": invalide})
        assert dispatch_mod.untracked_suspensions({"lakes": [entry]}) == [
            LAKE_SUSPENDU], invalide


def test_la_cli_refuse_avant_toute_sortie(tmp_path, manifest, lac_suspendu):
    """Par la CLI : sortie 2 et AUCUN fichier outputs -- le job `changes`
    echoue avant la fan-out. Ni jambe relancee a 300 min, ni trou muet."""
    sans_tracker = {k: v for k, v in lac_suspendu.items()
                    if k != "ci-leg-tracker"}
    manifeste = dict(manifest, lakes=[
        sans_tracker if e.get("lake") == LAKE_SUSPENDU else e
        for e in manifest["lakes"]])
    mpath = tmp_path / "ci_lakes.json"
    mpath.write_text(json.dumps(manifeste), encoding="utf-8")
    changed = tmp_path / "changed.txt"
    changed.write_text(SELF_COVER_FILE + "\n", encoding="utf-8")
    out = tmp_path / "gh_outputs.txt"
    resume = tmp_path / "step_summary.md"
    proc = subprocess.run(
        [sys.executable, str(DISPATCH), "--manifest", str(mpath),
         "--changed-file", str(changed), "--outputs-file", str(out),
         "--summary-file", str(resume)],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert proc.returncode == 2
    assert not out.exists(), "un manifeste refuse ne doit rien emettre"
    assert not resume.exists(), "un manifeste refuse n'a rien a resumer"
    assert proc.stdout == "", "un refus n'emet aucune annotation"


# --- Cas 1 : le self-cover du gate saute la jambe suspendue ----------------


def test_le_self_cover_saute_la_jambe_suspendue(dispatch_mod, manifest,
                                                lac_suspendu):
    """Cas demande n°1 : un cas self-cover -> le lac suspendu est SAUTE."""
    lakes = dispatch_mod.changed_lakes([SELF_COVER_FILE], manifest)
    names = [e["lake"] for e in lakes]
    assert LAKE_SUSPENDU not in names
    # Tous les autres lakes sont bien declenches (le contrat de la lecon
    # #8712 tient pour eux).
    attendus = [e["lake"] for e in manifest["lakes"]
                 if e["lake"] != LAKE_SUSPENDU]
    assert names == attendus


def test_le_self_cover_saute_la_jambe_meme_par_le_workflow(dispatch_mod,
                                                           manifest):
    """Chaque fichier du gate a le meme effet : c'est la liste
    GATE_SELF_COVER qui definit le deploiement, pas un fichier particulier."""
    for f in dispatch_mod.GATE_SELF_COVER:
        names = [e["lake"] for e in
                 dispatch_mod.changed_lakes([f], manifest)]
        assert LAKE_SUSPENDU not in names, f"lac declenche par {f}"


# --- Cas 2 : une PR qui touche le lac -- la jambe est sautee, pas gardee --


def _lakefile(lac_suspendu):
    """Le pattern `lakefile.lean` declare au manifeste pour le lac suspendu."""
    return next(p for p in lac_suspendu["paths"]
                if p.endswith("lakefile.lean"))


def _fichier_lean(lac_suspendu):
    """Un `.lean` du lac suspendu, sous le glob `**.lean` declare."""
    lean = next(p for p in lac_suspendu["paths"] if p.endswith("**.lean"))
    return lean.replace("**.lean", "Module/Sample.lean")


def test_une_pr_qui_touche_le_lacfile_saute_la_jambe(dispatch_mod, manifest,
                                                      lac_suspendu):
    """Cas demande n°2 (perimetre du 08/12) : une PR qui touche le lakefile
    du lac suspendu ne declenche pas ce lac, meme quand elle touche aussi
    le gate -- et la jambe sautee est rendue avec son tracker."""
    diff = [SELF_COVER_FILE, _lakefile(lac_suspendu)]
    names = [e["lake"] for e in dispatch_mod.changed_lakes(diff, manifest)]
    assert LAKE_SUSPENDU not in names
    # Tous les autres lakes sont bien declenches (le self-cover tient).
    assert names == [e["lake"] for e in manifest["lakes"]
                     if e["lake"] != LAKE_SUSPENDU]
    sautees = dispatch_mod.skipped_legs(diff, manifest)
    assert [(s["lake"], s["ci-leg"], s["ci-leg-tracker"], s["touched"])
            for s in sautees] == [(
        LAKE_SUSPENDU, "suspended-until-cached", TRACKER_SUSPENDU, True)]


def test_une_pr_qui_touche_un_fichier_lean_du_lac_saute_la_jambe(
        dispatch_mod, manifest, lac_suspendu):
    """Meme contrat pour un `.lean` du lac, gate non touche : la PR ne
    declenche aucune jambe (`any` faux) -- le resume dit laquelle et
    pourquoi."""
    diff = [_fichier_lean(lac_suspendu)]
    assert dispatch_mod.changed_lakes(diff, manifest) == []
    sautees = dispatch_mod.skipped_legs(diff, manifest)
    assert [(s["lake"], s["ci-leg-tracker"], s["touched"]) for s in sautees] == [
        (LAKE_SUSPENDU, TRACKER_SUSPENDU, True)]


def test_hors_self_cover_le_lacfile_touche_n_est_pas_declenche(
        dispatch_mod, manifest, lac_suspendu):
    """Une PR qui touche le lac SANS toucher le gate : la jambe ne part
    pas (le 29/11 la gardait, le 08/12 la saute)."""
    assert dispatch_mod.changed_lakes([_lakefile(lac_suspendu)], manifest) == []


# --- Cas 3 : un lakefile non declare reste signale -------------------------


def test_un_lakefile_non_declare_reste_signale(attestation_mod):
    """Cas demande n°3 : un lakefile absent du manifeste reste signale
    par `undeclared_lakes()` -- la suspension n'affaiblit pas cette garde."""
    manifeste = {"lakes": [{
        "lake": "differential",
        "project-path": "MyIA.AI.Notebooks/SymbolicAI/Lean/differential_lean",
        "paths": ["MyIA.AI.Notebooks/SymbolicAI/Lean/differential_lean/**"],
    }]}
    non_declare = "MyIA.AI.Notebooks/SymbolicAI/Lean/inconnu_lean/lakefile.lean"
    assert attestation_mod.undeclared_lakes([non_declare], manifeste) == [
        "MyIA.AI.Notebooks/SymbolicAI/Lean/inconnu_lean"]


def test_le_lac_suspendu_reste_declare(attestation_mod, manifest,
                                       lac_suspendu):
    """Garde-fou : le lac suspendu reste DECLARE. Le manifeste n'a pas ete
    amputé -- une PR qui touche sa racine n'est jamais signalee comme
    "lake non declare", et `undeclared_lakes()` continue de le voir."""
    lakefile = next(p for p in lac_suspendu["paths"]
                    if p.endswith("lakefile.lean"))
    assert attestation_mod.undeclared_lakes([lakefile], manifest) == []
    # Le manifeste reel continue de declarer le lac (paths + project-path).
    assert attestation_mod.manifest_declares_lake(
        manifest,
        "MyIA.AI.Notebooks/SymbolicAI/Lean/differential_lean",
        lakefile) is True


def test_un_lake_reellement_non_declare_reste_signale_au_manifeste_reel(
        attestation_mod, manifest):
    """Le meme garde-fou, sur le manifeste reel : un lac absent du
    manifeste reste signale."""
    fantome = "MyIA.AI.Notebooks/SymbolicAI/Lean/fantome_lean/lakefile.lean"
    assert attestation_mod.undeclared_lakes([fantome], manifest) == [
        "MyIA.AI.Notebooks/SymbolicAI/Lean/fantome_lean"]


# --- Le resume de la matrice ecrit la jambe sautee, avec son tracker -------

# Un fichier d'un lac NON suspendu du manifeste reel : un diff qui ne
# designe pas le lac suspendu.
FICHIER_AUTRE_LAC = "MyIA.AI.Notebooks/Sudoku/sudoku_lean/src/Sudoku.lean"


def test_une_jambe_non_designee_n_est_pas_ecrite_comme_sautee(
        dispatch_mod, manifest):
    """Un diff qui ne designe pas le lac suspendu ne le signe pas comme
    saute : le resume dit ce que le dispatcher a saute, rien de plus."""
    assert [e["lake"] for e in dispatch_mod.changed_lakes(
        [FICHIER_AUTRE_LAC], manifest)] == ["sudoku"]
    assert dispatch_mod.skipped_legs([FICHIER_AUTRE_LAC], manifest) == []


def test_une_jambe_sautee_par_le_seul_self_cover_est_dite_non_touchee(
        dispatch_mod, manifest):
    """Self-cover seul : la jambe est sautee bien que le diff ne touche
    pas le lac -- le resume le dit (`touched` faux)."""
    sautees = dispatch_mod.skipped_legs([SELF_COVER_FILE], manifest)
    assert [(s["lake"], s["touched"]) for s in sautees] == [
        (LAKE_SUSPENDU, False)]


def test_le_json_stdout_porte_les_jambes_sautees(tmp_path, lac_suspendu):
    """Sans `--outputs-file` : la sortie JSON a une cle `skipped` qui rend
    la jambe sautee entiere, et reste du JSON (aucune annotation)."""
    changed = tmp_path / "changed.txt"
    changed.write_text(_lakefile(lac_suspendu) + "\n", encoding="utf-8")
    mpath = tmp_path / "manifest.json"
    mpath.write_text(json.dumps(_MANIFESTE_TEST), encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, str(DISPATCH), "--manifest", str(mpath),
         "--changed-file", str(changed)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=True)
    assert json.loads(proc.stdout) == {
        "any": False,
        "include": [],
        "skipped": [{
            "lake": LAKE_SUSPENDU,
            "project-path": lac_suspendu["project-path"],
            "display-name": lac_suspendu["display-name"],
            "ci-leg": "suspended-until-cached",
            "ci-leg-tracker": TRACKER_SUSPENDU,
            "touched": True,
        }],
    }


def _dispatch_ci(tmp_path, chemins):
    """La CLI en mode CI (outputs GitHub + resume d'etape)."""
    changed = tmp_path / "changed.txt"
    changed.write_text("\n".join(chemins) + "\n", encoding="utf-8")
    out = tmp_path / "gh_output.txt"
    resume = tmp_path / "step_summary.md"
    mpath = tmp_path / "manifest.json"
    mpath.write_text(json.dumps(_MANIFESTE_TEST), encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, str(DISPATCH),
         "--manifest", str(mpath),
         "--changed-file", str(changed),
         "--outputs-file", str(out),
         "--summary-file", str(resume)],
        capture_output=True, text=True, encoding="utf-8", errors="replace")
    assert proc.returncode == 0, proc.stderr
    lines = dict(l.split("=", 1)
                 for l in out.read_text(encoding="utf-8").strip().splitlines())
    return proc, lines, resume


def test_la_cli_ecrit_la_jambe_sautee_au_resume_de_la_matrice(
        tmp_path, lac_suspendu):
    """Mode CI, PR qui touche le lac : output `suspended-legs` (lac +
    tracker), annotation `::warning::` sur stdout, resume Markdown dans
    le fichier de resume."""
    proc, lines, resume = _dispatch_ci(tmp_path, [_lakefile(lac_suspendu)])
    assert lines["any"] == "false"
    assert json.loads(lines["lake-set"]) == {"include": []}
    sautees = json.loads(lines["suspended-legs"])
    assert [(s["lake"], s["ci-leg-tracker"]) for s in sautees] == [
        (LAKE_SUSPENDU, TRACKER_SUSPENDU)]
    annotations = [l for l in proc.stdout.splitlines()
                   if l.startswith("::")]
    assert len(annotations) == 1, proc.stdout
    assert annotations[0].startswith("::warning::")
    for attendu in (lac_suspendu["display-name"], "suspended-until-cached",
                    TRACKER_SUSPENDU):
        assert attendu in annotations[0], annotations[0]
    texte = resume.read_text(encoding="utf-8")
    for attendu in (lac_suspendu["display-name"], "suspended-until-cached",
                    TRACKER_SUSPENDU):
        assert attendu in texte, texte


def test_la_cli_n_ecrit_aucun_resume_sans_jambe_sautee(tmp_path):
    """Mode CI, diff sans jambe sautee : `suspended-legs` vide, pas
    d'annotation, pas de fichier de resume."""
    proc, lines, resume = _dispatch_ci(tmp_path, [FICHIER_AUTRE_LAC])
    assert json.loads(lines["suspended-legs"]) == []
    assert "::" not in proc.stdout
    assert not resume.exists()


def test_la_suspension_n_est_jamais_un_continue_on_error():
    """La jambe sautee n'est pas une jambe rendue verte par licence : le
    workflow de la matrice ne porte aucune DIRECTIVE `continue-on-error`.
    La cle n'est cherchée qu'en position de directive -- le commentaire
    d'en-tete qui dit « jamais de continue-on-error » n'est pas une
    directive."""
    wf = (REPO_ROOT / ".github/workflows/lean-ci-matrix.yml").read_text(
        encoding="utf-8")
    directives = [l for l in wf.splitlines()
                  if re.match(r"^\s*continue-on-error\s*:", l)]
    assert directives == [], directives


def test_le_workflow_demande_le_resume_des_jambes_sautees():
    """Le resume n'existe en CI que si l'etape de dispatch passe le fichier
    de resume au dispatcher."""
    wf = (REPO_ROOT / ".github/workflows/lean-ci-matrix.yml").read_text(
        encoding="utf-8")
    assert '--summary-file "$GITHUB_STEP_SUMMARY"' in wf
