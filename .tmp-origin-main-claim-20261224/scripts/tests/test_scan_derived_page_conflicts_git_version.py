#!/usr/bin/env python3
"""Porte de version de scan_derived_page_conflicts.py : quel git peut mesurer sans renommage.

``merge-tree`` n'honore ``-X no-renames`` qu'à partir de git 2.50.0. Avant, git
accepte l'option et suit les renommages quand même : le conflit d'un fichier
surveillé renommé par ``main`` part à son nouveau chemin, hors agrégats, et la
PR passerait pour propre. L'organe lit donc la version avant de mesurer -- en
dessous du seuil, ou devant une version illisible, le scan sans
``--detect-renames`` est non concluant (code 2) et nomme la cause.

Le binaire change d'une machine à l'autre (runner CI et WSL Ubuntu 24.04 :
2.43.0 ; Git pour Windows : 2.51). Les tests attendent, selon ce que fait
réellement le git de la machine, la mesure ou le refus -- jamais un résultat
supposé -- et le seuil déclaré est confronté à ce comportement.

Dépôt, scénario de renommage et faux runners sont ceux de
``test_scan_derived_page_conflicts`` ; son automatique y est importée avec eux.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from scripts.tests.test_scan_derived_page_conflicts import (
    GIT,
    OPTIONS,
    WATCHED,
    FakeGh,
    Scripted,
    _gabarit,  # noqa: F401 -- dependance de la fixture `depot`
    depot,  # noqa: F401 -- fixture de pytest
    git,
    measure,
    needs_git,
    run_main,
    scan,
    scenario_renommage,
    un_git_qui_honore_loption,  # noqa: F401 -- automatique de pytest
)

#: La vraie lecture de la version : l'automatique de chaque test la remplace.
VERSION_REELLE = scan.git_version


def git_honore_no_renames(cwd: Path, base: str, tete: str) -> bool:
    """Vrai ssi le git de la machine tient compte de ``-X no-renames`` dans ``merge-tree``.

    À appeler sur ``scenario_renommage`` : les deux mesures n'y nomment pas le même
    chemin si l'option a un effet. Joue directement sur les objets du dépôt, sans
    passer par l'organe -- c'est l'oracle de sa porte de version.
    """
    def chemins(*options: str) -> list[str]:
        proc = subprocess.run(
            [GIT, *OPTIONS, "-c", "core.quotePath=false", "-C", str(cwd), "merge-tree",
             "--write-tree", "--name-only", "--no-messages", *options, base, tete],
            capture_output=True, text=True, encoding="utf-8", errors="replace")
        assert proc.returncode in (0, 1), proc.stderr
        return [line for line in proc.stdout.splitlines()[1:] if line.strip()]

    return chemins("-X", "no-renames") != chemins()


def le_git_de_la_machine_honore_loption(depot: dict) -> bool:
    """L'oracle du renommage, une fois la tête de la PR 6 rapatriée dans le clone qui mesure."""
    return git_honore_no_renames(
        depot["work"], git(depot["work"], "rev-parse", "HEAD"), depot["rows"][0]["headRefOid"])


class GitVieux(FakeGh):
    """Tout s'exécute réellement, sauf ``git --version`` : il sert une version en conserve."""

    def __init__(self, rows: list[dict], code: int, sortie: str) -> None:
        super().__init__(rows)
        self.version_code, self.version_sortie = code, sortie

    def __call__(self, cmd, timeout=None) -> tuple[int, str, str]:
        argv = tuple(str(part) for part in cmd)
        if argv[-1] == "--version":
            self.commands.append(argv)
            return self.version_code, self.version_sortie, ""
        return super().__call__(cmd, timeout=timeout)


# --- le seuil dit vrai pour le binaire ------------------------------------------


@pytest.mark.parametrize(("sortie", "code", "attendu"), [
    ("git version 2.43.0\n", 0, (2, 43, 0)),
    ("git version 2.50.0\n", 0, (2, 50, 0)),
    ("git version 2.51.0.windows.1\n", 0, (2, 51, 0)),
    ("git version 2.39.5 (Apple Git-154)\n", 0, (2, 39, 5)),
    ("git version 2.52.0-rc1\n", 0, (2, 52, 0)),
    ("git version 2.43.0\n", 128, None),
    ("", 0, None),
    ("git version sans chiffres\n", 0, None),
])
def test_la_version_de_git_est_lue_ou_declaree_illisible(sortie, code, attendu):
    assert VERSION_REELLE(Scripted(code, sortie), Path("depot")) == attendu


@needs_git
def test_le_seuil_de_version_dit_vrai_pour_le_git_de_la_machine(depot):
    """La porte déclare une capacité ; ce que fait le binaire en est la mesure."""
    scenario_renommage(depot)
    measure(depot, detect_renames=True)  # rapatrie la tête de la PR 6 dans le clone qui mesure
    honore = le_git_de_la_machine_honore_loption(depot)
    version = VERSION_REELLE(scan.run_subprocess, depot["work"])
    assert version is not None
    assert (version >= scan.SEUIL_NO_RENAMES_HONORE) == honore, (
        f"git {'.'.join(str(c) for c in version)} {'honore' if honore else 'ignore'} "
        f"`-X no-renames`, le seuil {scan.SEUIL_NO_RENAMES_HONORE} de l'organe dit l'inverse")


# --- renommage : mesure sur un git qui honore l'option, refus sinon --------------


@needs_git
def test_le_suivi_des_renommages_change_la_mesure(depot, monkeypatch):
    scenario_renommage(depot)
    avec, _ = measure(depot, detect_renames=True)
    assert (avec.verdict, avec.results[0].conflicted) == ("CLEAN", ["deplace.md"])
    monkeypatch.setattr(scan, "git_version", VERSION_REELLE)
    if le_git_de_la_machine_honore_loption(depot):
        sans, _ = measure(depot)
        assert (sans.verdict, sans.results[0].conflicted) == ("CONFLICTS", [WATCHED])
    else:
        # git accepte l'option et suit les renommages quand même : le conflit partirait à
        # `deplace.md`, hors agrégats, et la PR passerait pour propre.
        with pytest.raises(scan.ScanError, match="ignore `-X no-renames`"):
            measure(depot)


@needs_git
def test_detect_renames_change_le_verdit_de_la_ligne_de_commande(depot, monkeypatch):
    """Sans l'option : rouge certain sur un git qui l'honore, mesure refusée sinon."""
    scenario_renommage(depot)
    assert run_main(monkeypatch, depot, "--detect-renames") == 0
    monkeypatch.setattr(scan, "git_version", VERSION_REELLE)
    honore = le_git_de_la_machine_honore_loption(depot)
    assert run_main(monkeypatch, depot) == (1 if honore else 2)


# --- un git dont l'option est en doute n'est pas un vert -------------------------


@pytest.mark.parametrize(("code", "sortie", "motif"), [
    (0, "git version 2.43.0\n", "git (2.43.0) ignore `-X no-renames`"),
    (0, "git version 2.49.9.windows.1\n", "git (2.49.9) ignore `-X no-renames`"),
    (128, "", "version de git illisible"),
    (0, "git version sans chiffres\n", "version de git illisible"),
])
@needs_git
def test_un_git_dont_loption_est_en_doute_arrete_le_scan_avant_toute_lecture(
        depot, monkeypatch, capsys, code, sortie, motif):
    """Acceptée mais sans effet, l'option laisserait git suivre les renommages : pas de mesure."""
    scenario_renommage(depot)
    monkeypatch.setattr(scan, "git_version", VERSION_REELLE)  # la porte se lit ici pour de vrai
    fake = GitVieux(depot["rows"], code, sortie)
    monkeypatch.setattr(scan, "run_subprocess", fake)
    commande = ["--checkout", str(depot["work"]), "--quiet"]
    rc = scan.main([*commande, "--json"])
    payload = json.loads(capsys.readouterr().out)
    assert (rc, payload["verdict"], payload["exit_code"]) == (2, "UNREADABLE", 2)
    assert motif in payload["error"]
    assert "2.50.0" in payload["error"] and "--detect-renames" in payload["error"]
    # la porte lit la version, pas les PR : ni gh, ni fetch
    assert len(fake.git_calls("--version")) == 1
    assert fake.gh_calls() == [] and fake.git_calls("fetch") == []
    # en texte, le verdict et sa cause se lisent aussi
    assert scan.main(commande) == 2
    texte = capsys.readouterr().out
    assert "VERDICT : UNREADABLE" in texte and motif in texte and "Exit 2." in texte
    # --detect-renames mesure ce que git fait réellement, sur ce git comme sur un autre :
    # il ne relit pas la version, et lit les PR
    assert scan.main([*commande, "--detect-renames"]) == 0
    assert len(fake.git_calls("--version")) == 2
    assert len(fake.gh_calls()) == 1


@needs_git
def test_la_premiere_version_qui_honore_loption_passe_la_porte(depot, monkeypatch):
    monkeypatch.setattr(scan, "git_version", lambda runner, repo: (2, 50, 0))
    report, fake = measure(depot, rows=[])
    assert fake.gh_calls()  # la porte franchie, le scan lit les PR
    assert report.verdict == "UNREADABLE"  # aucune PR lue n'est pas un vert
