"""Tests de la racine des pivots de scripts/lean/attest_local_build.py (#32239).

Sur Windows, `lean.exe` (elan) n'est **pas** `longPathAware` : la mesure du
2026-12-15 sur ce siege donne un plafond d'**ecriture** a 249 caracteres
(249 s'ecrit, 250 echoue en `failed to write`, alors que `CreateFileW`
accepte la meme chaine). La racine des pivots -- ou le cache chaud est pose
-- est donc un levier reel, d'ou la surcharge exposee (`--pivots-root`,
variable `COURSIA_LEAN_PIVOT_ROOT`) et la mesure predictive du chemin
d'artefact le plus long que Lean devra ecrire (`--measure-paths`).

Couvre :
- `pivot_root()` : defaut sous le scratch du clone principal (#34120),
  surcharge par la variable ;
- `measure_pivot_depth` : chemin le plus long, fichier concerne, compte,
  exclusion de `.git` ;
- `measure_artifact_depth` : chemin d'artefact predit, marge, racine
  absente ;
- le cablage de la CLI : `--pivots-root` ecrit la variable, `--measure-paths`
  rend les mesures dans la sortie JSON et avertit au-dela du plafond.

Fixtures synthetiques sous ``tmp_path``. Aucun lake, aucun reseau.
"""

import json
import os
import shutil
import sys
import tempfile
import warnings
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import attest_local_build as organ  # noqa: E402


@pytest.fixture
def racine_courte():
    """Racine **physiquement courte** pour les sondes de plafond.

    Les tests qui creent des composantes de 249 caracteres doivent partir
    d'une racine assez courte pour que la creation aboutisse : le
    `basetemp` impose par le `conftest.py` de la racine
    (`%LOCALAPPDATA%/CoursIA/pytest/<projet>/run-<pid>/`, ~75 caracteres)
    rendait ces creations impossibles (WinError 206) avant meme que
    l'organe soit exerce. Sur Windows la racine est posee a la racine du
    lecteur courant (`C:\\pXXXXXX`, ~10 caracteres) ; ailleurs, le
    repertoire temporaire systeme suffit (aucun plafond de 260).
    Sur Windows, poser la racine a la racine du lecteur exige le droit
    d'ecriture sur cette racine : sans lui, la fixture est sautee
    (`pytest.skip`), jamais levee comme un echec des tests.
    """
    try:
        if os.name == "nt":
            base = tempfile.mkdtemp(prefix="p", dir=os.path.abspath(os.sep))
        else:
            base = tempfile.mkdtemp(prefix="piv")
    except OSError as exc:
        pytest.skip("racine courte indisponible : {}".format(exc))
    try:
        yield Path(base)
    finally:
        shutil.rmtree(base, ignore_errors=True)


def _arborescence(root: Path) -> Path:
    """Petit lac factice : un module court, un module au nom long, un `.git`."""
    deep = root / "differential" / "MyIA.AI.Notebooks" / "SymbolicAI" / "Lean" / "lake"
    deep.mkdir(parents=True)
    (deep / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    (deep / "Court.lean").write_text("x", encoding="utf-8")
    (deep / "UnModuleAuNomTresLong.lean").write_text("x", encoding="utf-8")
    git_dir = root / "differential" / ".git"
    git_dir.mkdir(parents=True)
    (git_dir / "index").write_text("x" * 500, encoding="utf-8")
    return deep


def test_le_defaut_de_la_racine_des_pivots_est_le_scratch_du_clone(monkeypatch, capsys):
    """Le defaut vit sous `<clone principal>/.tmp/pivots`, jamais a la racine
    d'un disque (#34120) : l'ancien defaut etait `REPO_ROOT.parent / ...`,
    c'est-a-dire la racine du disque quand le clone y est pose.

    Les emplacements ANCIENS sont neutralises : sur une machine qui en
    porte encore un (peuple), c'est lui qui sert par construction -- c'est
    l'objet du fichier de tests des racines.
    """
    monkeypatch.delenv(organ.PIVOT_ROOT_ENV, raising=False)
    monkeypatch.setattr(organ, "_anciennes_racines", lambda nom: [])
    racine = organ.pivot_root()
    assert racine == organ.scratch_root() / organ.PIVOT_DIRNAME
    assert organ.scratch_root() == organ.main_clone_root() / organ.SCRATCH_DIRNAME
    # Un defaut silencieux : sans ancien dossier, aucune ligne n'est emise.
    organ._RACINES_ANNONCEES.clear()
    capsys.readouterr()
    organ.pivot_root()
    assert capsys.readouterr().err == ""


def test_la_variable_d_environnement_surcharge_la_racine(monkeypatch, tmp_path):
    monkeypatch.setenv(organ.PIVOT_ROOT_ENV, str(tmp_path))
    assert organ.pivot_root() == tmp_path


def test_la_mesure_nomme_le_chemin_le_plus_long(tmp_path):
    _arborescence(tmp_path)
    mesure = organ.measure_pivot_depth(tmp_path)
    attendu = max(
        len(str(p))
        for p in tmp_path.rglob("*")
        if p.is_file() and ".git" not in p.parts
    )
    assert mesure["longest"] == attendu
    assert mesure["path"].endswith("UnModuleAuNomTresLong.lean")
    assert mesure["files"] == 3  # `.git` est exclu
    assert mesure["truncated"] is False


def test_la_mesure_sur_une_racine_absente_ne_leve_pas(tmp_path):
    mesure = organ.measure_pivot_depth(tmp_path / "absent")
    assert mesure["longest"] == 0
    assert mesure["files"] == 0


def test_la_mesure_predit_le_chemin_d_artefact_de_lean(tmp_path):
    """L'artefact predit est le `.olean` que Lean devra ecrire."""
    lac = _arborescence(tmp_path)
    mesure = organ.measure_artifact_depth(tmp_path)
    attendu = (
        lac / ".lake" / "build" / "lib" / "lean" / "UnModuleAuNomTresLong.olean"
    )
    assert mesure["longest"] == len(str(attendu))
    assert mesure["path"] == str(attendu)
    assert mesure["source"].endswith("UnModuleAuNomTresLong.lean")
    assert mesure["packages"] == 1
    assert mesure["limit"] == organ.LEAN_WRITE_MAX_PATH
    assert mesure["headroom"] == organ.LEAN_WRITE_MAX_PATH - mesure["longest"]


def test_la_marge_signale_le_depassement_du_plafond(racine_courte):
    """Une racine trop profonde rend une marge negative : le build echouera."""
    _arborescence(racine_courte)
    mesure = organ.measure_artifact_depth(racine_courte)
    assert mesure["headroom"] == organ.LEAN_WRITE_MAX_PATH - mesure["longest"]
    # 220 + la racine courte (~12 car.) + `.lake/build/lib/lean/M.olean`
    # depasse le plafond de 249 ; une composante de 249 caracteres ne
    # serait pas creable meme sous `C:\` (total > 260).
    trop_profond = racine_courte / ("x" * 220)
    trop_profond.mkdir()
    (trop_profond / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    (trop_profond / "M.lean").write_text("x", encoding="utf-8")
    mesure_profonde = organ.measure_artifact_depth(racine_courte)
    assert mesure_profonde["headroom"] < 0


def test_la_mesure_d_artefact_sur_une_racine_absente_ne_leve_pas(tmp_path):
    mesure = organ.measure_artifact_depth(tmp_path / "absent")
    assert mesure["longest"] == 0
    assert mesure["packages"] == 0
    assert mesure["headroom"] == organ.LEAN_WRITE_MAX_PATH


def test_la_mesure_porte_la_racine_physique(tmp_path):
    """La mesure rend la racine declaree ET la racine physique."""
    _arborescence(tmp_path)
    mesure = organ.measure_artifact_depth(tmp_path)
    assert mesure["root"] == str(tmp_path)
    assert mesure["physical_root"] == os.path.realpath(str(tmp_path))


def test_un_lecteur_court_ne_donne_pas_de_faux_vert(racine_courte):
    """Un lecteur court raccourcit le chemin TYPE, pas le chemin ECRIT.

    Lean et Lake resorbent la racine reelle avant d'ecrire l'artefact : le
    chemin passe a `lean.exe` est la forme **physique**. Une mesure faite
    sur la forme typee annonce une marge positive la ou le build echoue en
    `failed to write` -- c'est le faux vert mesure le 15/12 sur `L:` (212
    caracteres annonces, 280 ecrits).
    """
    racine = racine_courte / ("cible-" + "c" * 100)
    lac = _arborescence(racine)
    lien = racine_courte / "L"
    try:
        organ._make_junction(lien, racine)
    except Exception as exc:  # pragma: no cover - Windows sans junction
        pytest.skip("junction indisponible : {}".format(exc))
    erreurs_retrait = []
    try:
        _mesure_lecteur_court(lien, racine, lac)
    finally:
        # Retirer la jonction avant le rmtree de la fixture : sinon
        # `shutil.rmtree(..., ignore_errors=True)` masquerait un echec
        # et laisserait un orphelin `racine_courte/L` sur le lecteur.
        # Un retrait rate est SIGNALE (avertissement + liste), jamais
        # avale : l'assertion finale fait echouer le test si la jonction
        # subsiste, au lieu de laisser croire au nettoyage.
        _retire_lien(lien, erreurs_retrait)
    assert erreurs_retrait == [], "retrait de la jonction rate : {}".format(
        erreurs_retrait
    )


def _retire_lien(lien, erreurs):
    """Retire la jonction, en rendant un echec **visible**.

    `organ._remove_junction` leve `organ.OrganError` (sous-classe de
    `RuntimeError`, pas d'`OSError`) quand `rmdir` rend un code non nul.
    Le defaut masque serait de l'avaler en silence puis de laisser
    `shutil.rmtree(..., ignore_errors=True)` croire au nettoyage : ici
    l'echec est journalise dans `erreurs` et leve un `UserWarning`, et
    l'appelant doit l'asserter vide. La fonction ne leve jamais : un
    `finally` ne doit pas masquer l'erreur du corps du test.
    """
    try:
        organ._remove_junction(lien)
    except Exception as exc:  # OrganError : rmdir non nul
        erreurs.append(exc)
        warnings.warn(
            "retrait de la jonction {} rate : {}".format(lien, exc),
            UserWarning,
            stacklevel=2,
        )


def test_un_retrait_de_jonction_rate_est_signale(monkeypatch, tmp_path):
    """Chemin d'erreur : un `OrganError` injecte n'est ni avale ni leve.

    Pas de changement de permissions : l'echec est injecte en remplaçant
    `_remove_junction` par un faux qui leve, ce qui exerce exactement le
    branchement qui avalait silencieusement l'erreur.
    """

    def _remove_en_echec(lien):
        raise organ.OrganError("rmdir non nul (injection)")

    monkeypatch.setattr(organ, "_remove_junction", _remove_en_echec)
    erreurs = []
    with pytest.warns(UserWarning, match="retrait de la jonction"):
        _retire_lien(tmp_path / "L", erreurs)
    assert len(erreurs) == 1
    assert isinstance(erreurs[0], organ.OrganError)


def test_un_retrait_de_jonction_reussi_ne_signale_rien(monkeypatch, tmp_path):
    monkeypatch.setattr(organ, "_remove_junction", lambda lien: None)
    erreurs = []
    with warnings.catch_warnings(record=True) as attrapes:
        warnings.simplefilter("always")
        _retire_lien(tmp_path / "L", erreurs)
    assert erreurs == []
    assert attrapes == []


def _mesure_lecteur_court(lien, racine, lac):
    mesure = organ.measure_artifact_depth(lien)
    artefact_physique = (
        lac / ".lake" / "build" / "lib" / "lean" / "UnModuleAuNomTresLong.olean"
    )
    artefact_type = (
        lien
        / "differential"
        / "MyIA.AI.Notebooks"
        / "SymbolicAI"
        / "Lean"
        / "lake"
        / ".lake"
        / "build"
        / "lib"
        / "lean"
        / "UnModuleAuNomTresLong.olean"
    )
    # La mesure porte sur le chemin PHYSIQUE (celui que Lean ecrit)...
    assert mesure["longest"] == len(str(artefact_physique))
    assert mesure["headroom"] == organ.LEAN_WRITE_MAX_PATH - len(str(artefact_physique))
    # ... et le chemin type par le lecteur est bien plus court : c'est
    # exactement lui qui donnerait le faux vert.
    assert len(str(artefact_type)) < len(str(artefact_physique)) - 90
    assert mesure["physical_root"] == os.path.realpath(str(racine))


def test_la_cli_surcharge_la_racine_et_rend_la_mesure(monkeypatch, tmp_path, capsys):
    monkeypatch.setenv(organ.PIVOT_ROOT_ENV, "valeur-avant")
    _arborescence(tmp_path)

    def _attest_faux(pr, repo, timeout, dry_run, **kwargs):
        return {"pr": pr, "ok": True, "dry_run": True, "reason": "stub"}

    monkeypatch.setattr(organ, "attest", _attest_faux)
    code = organ.main(
        [
            "32167",
            "--dry-run",
            "--json",
            "--pivots-root",
            str(tmp_path),
            "--measure-paths",
        ]
    )
    assert code == 0
    # La variable porte la surcharge : `pivot_root()` la lit a chaque appel.
    assert organ.os.environ[organ.PIVOT_ROOT_ENV] == str(tmp_path)
    charge = json.loads(capsys.readouterr().out)
    assert charge["pivot_depth"]["files"] == 3
    assert charge["artifact_depth"]["packages"] == 1
    assert charge["artifact_depth"]["limit"] == organ.LEAN_WRITE_MAX_PATH


def test_la_cli_avertit_au_dela_du_plafond_d_ecriture(monkeypatch, racine_courte, capsys):
    """Le message nomme le chemin et le nombre de caracteres manquants."""
    # La CLI ecrit la variable de surcharge dans `os.environ` DIRECTEMENT :
    # sans ce `delenv`, monkeypatch ne la restaure pas et la surcharge
    # fuit sur tous les tests suivants du processus (mesure du 24/12).
    monkeypatch.delenv(organ.PIVOT_ROOT_ENV, raising=False)
    _arborescence(racine_courte)
    # Meme arithmetique que test_la_marge_signale_le_depassement_du_plafond :
    # 220 + racine courte + suffixe `.lake/build/lib/lean/M.olean` > 249.
    profond = racine_courte / ("y" * 220)
    profond.mkdir()
    (profond / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
    (profond / "M.lean").write_text("x", encoding="utf-8")

    def _attest_faux(pr, repo, timeout, dry_run, **kwargs):
        return {"pr": pr, "ok": True, "dry_run": True, "reason": "stub"}

    monkeypatch.setattr(organ, "attest", _attest_faux)
    code = organ.main(
        ["32167", "--dry-run", "--json", "--pivots-root", str(racine_courte), "--measure-paths"]
    )
    assert code == 0
    sortie = capsys.readouterr()
    assert "failed to write" in sortie.err
    assert "artefact le plus long" in sortie.err
    charge = json.loads(sortie.out)
    assert charge["artifact_depth"]["headroom"] < 0


if __name__ == "__main__":  # pragma: no cover
    raise SystemExit(pytest.main([__file__, "-v"]))
