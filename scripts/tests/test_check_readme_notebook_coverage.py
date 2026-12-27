# -*- coding: utf-8 -*-
"""Tests de check_readme_notebook_coverage.py (organe du critere 3 de #13504).

Ce qui est couvert ici : la classification (les cinq classes de verdict), le
contrat « le stock ne rougit personne », le delta, et la surface CLI
(``--json``, ``--strict``, code retour). La passe git de ``--diff-base`` est
testee par son echec d'entree ; son succes se mesure en CI sur le corpus reel.

Depuis la fille a de #32814, l'organe mesure aussi la **chaine** feuille ->
famille -> racine : une sous-serie de niveau 2 ajoutee ou deplacee par la PR
sans ligne dans ses README parents est un echec. Ces tests la couvrent, y
compris le cas du deplacement, sur un vrai petit depot git.
"""

from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest

MODULE_PATH = (Path(__file__).resolve().parents[1] / "ci"
               / "check_readme_notebook_coverage.py")
spec = importlib.util.spec_from_file_location(
    "check_readme_notebook_coverage", MODULE_PATH)
mod = importlib.util.module_from_spec(spec)
sys.modules["check_readme_notebook_coverage"] = mod
spec.loader.exec_module(mod)

ROOT_REL = "MyIA.AI.Notebooks"


def make_tree(tmp_path: Path, files: dict[str, str]) -> Path:
    """Ecrit un faux depot : ``{chemin relatif: contenu}``."""

    for rel, content in files.items():
        target = tmp_path / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
    return tmp_path


def nb(name: str) -> str:
    """Contenu minimal d'un carnet : le nom suffit a la detection."""

    return json.dumps({"cells": [], "metadata": {}, "nbformat": 4,
                       "nbformat_minor": 5})


def kinds(report) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for finding in report.findings:
        out.setdefault(finding.kind, []).append(finding.path)
    return out


class TestClassification:
    def test_carnet_liste_est_couvert(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
        })
        report = mod.scan(tmp_path)
        assert report.findings == []
        assert report.totals["covered"] == 1

    def test_carnet_absent_du_readme_est_manquant(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/b.ipynb": nb("b"),
        })
        report = mod.scan(tmp_path)
        assert kinds(report)[mod.MISSING] == [f"{ROOT_REL}/Serie/b.ipynb"]

    def test_jumeau_en_est_advisory(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/a_en.ipynb": nb("a_en"),
        })
        report = mod.scan(tmp_path)
        found = kinds(report)
        assert mod.MISSING not in found
        assert found[mod.EN_SIBLING] == [f"{ROOT_REL}/Serie/a_en.ipynb"]

    def test_dossier_sans_readme_est_advisory(self, tmp_path):
        make_tree(tmp_path, {f"{ROOT_REL}/Orphelin/a.ipynb": nb("a")})
        report = mod.scan(tmp_path)
        found = kinds(report)
        assert found[mod.NO_README] == [f"{ROOT_REL}/Orphelin/a.ipynb"]
        assert mod.MISSING not in found

    def test_readme_ne_listant_aucun_carnet_est_convention_off(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "# Serie\n\nVoir le cours.\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
        })
        report = mod.scan(tmp_path)
        found = kinds(report)
        assert found[mod.CONVENTION_OFF] == [f"{ROOT_REL}/Serie/a.ipynb"]
        assert mod.MISSING not in found

    def test_readme_multiple_concatene(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/README.en.md": "- [b](b.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/b.ipynb": nb("b"),
        })
        report = mod.scan(tmp_path)
        assert report.findings == []

    def test_archive_et_checkpoints_ecartes(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/_archive/3.9d.ipynb": nb("3.9d"),
            f"{ROOT_REL}/Serie/.ipynb_checkpoints/a-checkpoint.ipynb": nb("x"),
        })
        report = mod.scan(tmp_path)
        assert report.findings == []
        assert report.totals["notebooks"] == 1

    def test_racine_absente_rend_un_rapport_vide(self, tmp_path):
        report = mod.scan(tmp_path)
        assert report.totals == {"notebooks": 0}
        assert report.findings == []


class TestStockNeRougitPersonne:
    def test_scan_complet_ne_bloque_jamais(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/b.ipynb": nb("b"),
        })
        report = mod.scan(tmp_path)
        assert len(kinds(report)[mod.MISSING]) == 1
        assert report.blocking() == []

    def test_delta_ne_bloque_que_les_ajoutes(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/ancien.ipynb": nb("ancien"),
            f"{ROOT_REL}/Serie/nouveau.ipynb": nb("nouveau"),
        })
        report = mod.scan(tmp_path)
        report.delta = True
        report.added = [f"{ROOT_REL}/Serie/nouveau.ipynb"]
        blocking = [f.path for f in report.blocking()]
        assert blocking == [f"{ROOT_REL}/Serie/nouveau.ipynb"]

    def test_delta_vide_ne_bloque_pas_le_stock(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/ancien.ipynb": nb("ancien"),
        })
        report = mod.scan(tmp_path)
        report.delta = True
        report.added = []
        assert report.blocking() == []


class TestAddedNotebooks:
    def test_ref_inconnue_leve_un_incident(self, tmp_path):
        make_tree(tmp_path, {})
        with pytest.raises(RuntimeError):
            mod.added_notebooks(tmp_path, "ref-qui-nexiste-pas")


def git(repo: Path, *args: str) -> str:
    """Commande git dans le depot de test ; sortie capturee."""

    proc = subprocess.run(["git", "-C", str(repo), *args],
                          capture_output=True, text=True, encoding="utf-8")
    assert proc.returncode == 0, proc.stderr
    return proc.stdout.strip()


class TestChaineFamilleRacine:
    """Niveau famille et niveau racine (fille a de #32814)."""

    def _arbre(self, tmp_path: Path, *, racine: str, famille: str,
               famille_texte: str | None = None) -> Path:
        """Depot minimal : une famille, une sous-serie, un carnet."""

        if famille_texte is None:
            famille_texte = "# Fam\n\nLa sous-serie Sub est ici.\n"
        return make_tree(tmp_path, {
            "README.md": racine,
            f"{ROOT_REL}/{famille}/README.md": famille_texte,
            f"{ROOT_REL}/{famille}/Sub/a.ipynb": nb("a"),
        })

    def test_sous_serie_non_nommee_par_le_readme_de_famille(self, tmp_path):
        root = self._arbre(tmp_path, racine="- [Sub](MyIA.AI.Notebooks/Fam/Sub/README.md)\n",
                           famille="Fam", famille_texte="# Fam\n")
        report = mod.scan(root)
        found = kinds(report)
        assert found[mod.SUB_MISSING_FAMILY] == [f"{ROOT_REL}/Fam/Sub"]
        assert mod.SUB_MISSING_ROOT not in found

    def test_sous_serie_non_nommee_par_le_readme_racine(self, tmp_path):
        root = self._arbre(tmp_path, racine="# Racine\n", famille="Fam")
        report = mod.scan(root)
        found = kinds(report)
        assert found[mod.SUB_MISSING_ROOT] == [f"{ROOT_REL}/Fam/Sub"]
        assert mod.SUB_MISSING_FAMILY not in found

    def test_sous_serie_nommee_par_son_chemin_ou_par_son_nom(self, tmp_path):
        # Le README racine nomme la sous-serie par son chemin, le README de
        # famille par son nom seul (forme de la prose).
        root = self._arbre(tmp_path,
                           racine="- [Sub](MyIA.AI.Notebooks/Fam/Sub/README.md)\n",
                           famille="Fam")
        report = mod.scan(root)
        assert [f for f in report.findings if f.kind in mod.CHAIN_CLASSES] == []

    def test_un_nom_plus_long_ne_nomme_pas_la_sous_serie(self, tmp_path):
        # `Sub` dans `SubSeries` ou `PreSub` ne compte pas : la borne de
        # segment evite qu'un mot de prose masque une absence reelle.
        root = self._arbre(tmp_path, racine="# PreSub et SubSeries\n", famille="Fam")
        report = mod.scan(root)
        assert kinds(report)[mod.SUB_MISSING_ROOT] == [f"{ROOT_REL}/Fam/Sub"]

    def test_le_stock_de_chaine_ne_roougit_personne(self, tmp_path):
        root = self._arbre(tmp_path, racine="# Racine\n", famille="Fam")
        report = mod.scan(root)
        assert len(kinds(report)[mod.SUB_MISSING_ROOT]) == 1
        assert report.blocking() == []

    def test_delta_bloque_la_sous_serie_touchee(self, tmp_path):
        root = self._arbre(tmp_path, racine="# Racine\n", famille="Fam")
        report = mod.scan(root)
        report.delta = True
        report.touched = [f"{ROOT_REL}/Fam/Sub"]
        blocking = [f.path for f in report.blocking()]
        assert blocking == [f"{ROOT_REL}/Fam/Sub"]

    def test_delta_ignore_une_sous_serie_non_touchee(self, tmp_path):
        root = self._arbre(tmp_path, racine="# Racine\n", famille="Fam")
        report = mod.scan(root)
        report.delta = True
        report.touched = [f"{ROOT_REL}/Autre/Serie"]
        assert report.blocking() == []

    def test_sous_serie_enumeratee_compte_les_carnets(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Fam/Sub/a.ipynb": nb("a"),
            f"{ROOT_REL}/Fam/Sub/Nested/b.ipynb": nb("b"),
            f"{ROOT_REL}/Fam/mere.ipynb": nb("mere"),
        })
        subs = mod.enumerate_sub_series(tmp_path)
        assert [(s.key, s.notebooks) for s in subs] == [("Fam/Sub", 2)]

    def test_le_carnet_pose_dans_la_famille_n_est_pas_une_sous_serie(self, tmp_path):
        make_tree(tmp_path, {f"{ROOT_REL}/Fam/mere.ipynb": nb("mere")})
        assert mod.enumerate_sub_series(tmp_path) == []

    def test_un_basename_partage_ne_nomme_pas_les_autres_familles(self, tmp_path):
        # Le meme nom porte deux sous-series de familles differentes : un
        # lien vers l'une ne nomme pas l'autre. Sans cette borne, le lien
        # `Fam/Sub` masquait `Autre/Sub` (faux vert du compte).
        root = make_tree(tmp_path, {
            "README.md": "- [Fam/Sub](MyIA.AI.Notebooks/Fam/Sub/README.md)\n",
            f"{ROOT_REL}/Fam/README.md": "# Fam\n\nLa sous-serie Sub est ici.\n",
            f"{ROOT_REL}/Fam/Sub/a.ipynb": nb("a"),
            f"{ROOT_REL}/Autre/README.md": "# Autre\n\nLa sous-serie Sub est ici.\n",
            f"{ROOT_REL}/Autre/Sub/b.ipynb": nb("b"),
        })
        report = mod.scan(root)
        found = kinds(report)
        # le lien qualifie `Fam/Sub` : cette sous-serie est nommee a la racine
        assert f"{ROOT_REL}/Fam/Sub" not in found[mod.SUB_MISSING_ROOT]
        # mais il ne nomme PAS `Autre/Sub` : elle reste a nommer a la racine
        assert found[mod.SUB_MISSING_ROOT] == [f"{ROOT_REL}/Autre/Sub"]
        # et chaque famille nomme la sienne par son nom seul : le niveau
        # famille reste scope par la famille, il ne se durcit pas
        assert mod.SUB_MISSING_FAMILY not in found

    def test_a_la_racine_un_nom_ambigu_exige_le_chemin_qualifie(self, tmp_path):
        # A la racine, qui melange les familles, le nom seul ne distingue
        # pas deux sous-series qui le portent : le chemin qualifie est exige.
        root = make_tree(tmp_path, {
            "README.md": "# Racine\n\nLa sous-serie Sub est ici.\n",
            f"{ROOT_REL}/Fam/README.md": "# Fam\n\nLa sous-serie Sub est ici.\n",
            f"{ROOT_REL}/Fam/Sub/a.ipynb": nb("a"),
            f"{ROOT_REL}/Autre/README.md": "# Autre\n\nLa sous-serie Sub est ici.\n",
            f"{ROOT_REL}/Autre/Sub/b.ipynb": nb("b"),
        })
        report = mod.scan(root)
        found = kinds(report)
        assert found[mod.SUB_MISSING_ROOT] == [f"{ROOT_REL}/Autre/Sub",
                                              f"{ROOT_REL}/Fam/Sub"]
        assert mod.SUB_MISSING_FAMILY not in found


class TestSousSeriesTouchees:
    """Le delta de chaine : ajout ET deplacement (depot git reel)."""

    def _depot(self, tmp_path: Path) -> tuple[Path, str]:
        make_tree(tmp_path, {
            f"{ROOT_REL}/Fam/SubA/a.ipynb": nb("a"),
        })
        git(tmp_path, "init", "-q", "-b", "main")
        git(tmp_path, "add", "-A")
        git(tmp_path, "-c", "user.email=t@t", "-c", "user.name=t",
            "commit", "-q", "-m", "base")
        base = git(tmp_path, "rev-parse", "HEAD")

        make_tree(tmp_path, {
            f"{ROOT_REL}/Fam/SubB/b.ipynb": nb("b"),
            f"{ROOT_REL}/Fam/SubC/.keep": "",
        })
        (tmp_path / ROOT_REL / "Fam" / "SubC" / ".keep").unlink()
        git(tmp_path, "mv", f"{ROOT_REL}/Fam/SubA/a.ipynb",
            f"{ROOT_REL}/Fam/SubC/c.ipynb")
        git(tmp_path, "add", "-A")
        git(tmp_path, "-c", "user.email=t@t", "-c", "user.name=t",
            "commit", "-q", "-m", "deplacement")
        return tmp_path, base

    def test_ajout_et_deplacement_sont_detectes(self, tmp_path):
        repo, base = self._depot(tmp_path)
        touched = mod.touched_sub_series(repo, base)
        assert touched == [f"{ROOT_REL}/Fam/SubB", f"{ROOT_REL}/Fam/SubC"]

    def test_la_sous_serie_departiee_n_est_pas_touchee(self, tmp_path):
        repo, base = self._depot(tmp_path)
        touched = mod.touched_sub_series(repo, base)
        assert f"{ROOT_REL}/Fam/SubA" not in touched


class TestMain:
    def _tree(self, tmp_path: Path) -> Path:
        return make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
            f"{ROOT_REL}/Serie/b.ipynb": nb("b"),
        })

    def test_scan_complet_rc0(self, tmp_path, capsys):
        root = self._tree(tmp_path)
        rc = mod.main(["--repo-root", str(root)])
        out = capsys.readouterr().out
        assert rc == 0
        assert "1 carnet(s) sans ligne au README" in out

    def test_json_porte_le_verdict(self, tmp_path, capsys):
        root = self._tree(tmp_path)
        rc = mod.main(["--repo-root", str(root), "--json"])
        payload = json.loads(capsys.readouterr().out)
        assert rc == 0
        assert payload["verdict"] == "OK"
        assert payload["blocking"] == []
        assert payload["totals"][mod.MISSING] == 1
        assert [f["path"] for f in payload["findings"]] == [
            f"{ROOT_REL}/Serie/b.ipynb"]

    def test_strict_promeut_les_advisory(self, tmp_path, capsys):
        make_tree(tmp_path, {f"{ROOT_REL}/Orphelin/a.ipynb": nb("a")})
        rc = mod.main(["--repo-root", str(tmp_path), "--strict"])
        assert rc == 1

    def test_strict_sans_advisory_reste_vert(self, tmp_path):
        make_tree(tmp_path, {
            f"{ROOT_REL}/Serie/README.md": "- [a](a.ipynb)\n",
            f"{ROOT_REL}/Serie/a.ipynb": nb("a"),
        })
        assert mod.main(["--repo-root", str(tmp_path), "--strict"]) == 0

    def test_diff_base_en_echec_rend_rc2(self, tmp_path, capsys):
        root = self._tree(tmp_path)
        rc = mod.main(["--repo-root", str(root),
                       "--diff-base", "ref-absente"])
        assert rc == 2
        assert "incident d'entree" in capsys.readouterr().err
