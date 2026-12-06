"""Suspension d'une jambe CI Lean (#28095, tracker #29362).

La jambe ``differential_lean`` de la matrice Lean CI ne finit pas sa
dependance amont dans le plafond du runner (300 min) : sur la branche de
#28095, 9 departs, 0 verdict, au moins 2 212 minutes de runner consommees.
Le remede R1 (decide par le coordinateur le 29/11) n'est PAS de retirer le
lac : c'est une **suspension de jambe** declaree au manifeste. La cle
``"ci-leg": "suspended-until-cached"`` sur l'entree du lac dit que le
self-cover du gate ne lance plus ce lac.

La suspension NOMME SON TRACKER : la cle ``"ci-leg-tracker": "#29465"``
dit quelle issue porte la levee (acceptation 4 de #29362). La suspension
a change de lac et de tracker le 2026-11-30 (option D : le temoin
Poincare isole dans son propre lac -- la suspension passe de
``differential`` a ``differential_poincare``, tracker ``#29465``) --
c'est pourquoi ce module lit le lac ET le tracker dans l'entree du
manifeste plutot que de les coder en dur. Une
suspension sans tracker est une jambe que plus personne ne reveillera :
le dispatcher la REFUSE (exit 2) plutot que de sauter un lac en silence.

PERIMETRE ETROIT, fixe par le coordinateur :

  - la suspension ne joue QUE dans le deploiement self-cover -- celui que
    declenchent les fichiers du gate (workflow, composite, dispatcher,
    manifeste) ;
  - une PR qui touche ``differential_lean/**`` ou son lakefile garde sa
    jambe : le red que le lac produit alors reste un red honnete ;
  - le lac reste DECLARE au manifeste : ``undeclared_lakes()`` continue de
    le voir, et une PR qui touche sa racine n'est jamais signalee comme
    "lake non declare" -- ce serait un rouge de fausse cause.

Ce fichier fixe les trois cas demandes (self-cover / PR qui touche le lac
/ lakefile non declare) et les trois garde-fous (la suspension est lue
DANS le manifeste, la suspension nomme son tracker, et le lac reste
declare).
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
_MANIFESTE_REEL = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
_SUSPENDUS_REELS = [e for e in _MANIFESTE_REEL["lakes"]
                    if e.get("ci-leg") == "suspended-until-cached"]
assert len(_SUSPENDUS_REELS) == 1, (
    "le manifeste reel doit porter exactement une suspension de jambe CI, "
    f"il en porte {len(_SUSPENDUS_REELS)}")
LAKE_SUSPENDU = _SUSPENDUS_REELS[0]["lake"]
TRACKER_SUSPENDU = _SUSPENDUS_REELS[0].get("ci-leg-tracker", "")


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
    return json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))


@pytest.fixture(scope="module")
def lac_suspendu(manifest):
    """L'entree de manifeste du lac suspendu."""
    entries = [e for e in manifest["lakes"]
                if e.get("lake") == LAKE_SUSPENDU]
    assert len(entries) == 1, "le lac suspendu doit etre au manifeste"
    return entries[0]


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
    rc = subprocess.call(
        [sys.executable, str(DISPATCH), "--manifest", str(mpath),
         "--changed-file", str(changed), "--outputs-file", str(out)])
    assert rc == 2
    assert not out.exists(), "un manifeste refuse ne doit rien emettre"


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


# --- Cas 2 : une PR qui touche le lac garde sa jambe ------------------------


def test_une_pr_qui_touche_le_lacfile_garde_sa_jambe(dispatch_mod, manifest,
                                                     lac_suspendu):
    """Cas demande n°2 : une PR qui touche le lakefile du lac suspendu
    garde sa jambe, meme quand elle touche aussi le gate."""
    lakefile = next(p for p in lac_suspendu["paths"]
                    if p.endswith("lakefile.lean"))
    lakes = dispatch_mod.changed_lakes([SELF_COVER_FILE, lakefile], manifest)
    assert LAKE_SUSPENDU in [e["lake"] for e in lakes]


def test_une_pr_qui_touche_un_fichier_lean_du_lac_garde_sa_jambe(
        dispatch_mod, manifest, lac_suspendu):
    """Meme contrat pour un `.lean` du lac."""
    lean = next(p for p in lac_suspendu["paths"] if p.endswith("**.lean"))
    fichier = lean.replace("**.lean", "Module/Sample.lean")
    lakes = dispatch_mod.changed_lakes([SELF_COVER_FILE, fichier], manifest)
    assert LAKE_SUSPENDU in [e["lake"] for e in lakes]


def test_hors_self_cover_le_lac_touche_est_declenche(dispatch_mod, manifest,
                                                    lac_suspendu):
    """Une PR qui touche le lac SANS toucher le gate : la jambe part
    normalement -- la suspension ne retire jamais un lac que la PR touche."""
    lakefile = next(p for p in lac_suspendu["paths"]
                    if p.endswith("lakefile.lean"))
    lakes = dispatch_mod.changed_lakes([lakefile], manifest)
    assert [e["lake"] for e in lakes] == [LAKE_SUSPENDU]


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
