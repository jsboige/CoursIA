"""Contrat CLI commun des organes de carnets (#31733) : les six frictions.

Perimetre strict : forme de l'appel et qualite des messages. Aucun test ne
juge un calcul ni un verdict d'organe ; chacun verifie qu'une forme d'appel
est acceptee, qu'un message nomme le remede attendu ou que le controle
porte sur les carnets demandes.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
TOOLS = ROOT / "scripts" / "notebook_tools"
CI = ROOT / "scripts" / "ci"
for _p in (str(TOOLS), str(CI)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import check_c2_compliance as c2  # noqa: E402
import check_latex_control_chars as lcc  # noqa: E402
import check_math_render as cmr  # noqa: E402
import check_exec_sequence as ces  # noqa: E402
import enrich_quality_ci as eqi  # noqa: E402
import notebook_ids  # noqa: E402
import check_new_notebook_ids as cnni  # noqa: E402


def _run(script: Path, *args, cwd=None, stdin=None):
    return subprocess.run(
        [sys.executable, str(script), *args], cwd=cwd, input=stdin,
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )


def _write_nb(path: Path, cells: list[dict]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {"cells": cells, "metadata": {"kernelspec": {"name": "python3"}},
          "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
    return path


def _clean_nb(path: Path) -> Path:
    """Carnet propre pour les trois organes a chemin (C.2, LaTeX, math)."""
    return _write_nb(path, [
        {"cell_type": "markdown", "id": "md1", "metadata": {},
         "source": ["Un paragraphe sans defaut.\n"]},
        {"cell_type": "code", "id": "c1", "metadata": {}, "execution_count": 1,
         "outputs": [{"output_type": "stream", "name": "stdout",
                      "text": ["2\n"]}],
         "source": ["print(1 + 1)\n"]},
    ])


# ---------------------------------------------------------------------------
# Friction 1 -- le chemin positionnel en plus de --path
# ---------------------------------------------------------------------------

class TestCheminPositionnel:
    @pytest.mark.parametrize("script,extra", [
        (TOOLS / "check_c2_compliance.py", ["--json"]),
        (TOOLS / "check_latex_control_chars.py", ["--json"]),
        (TOOLS / "check_math_render.py", ["--json", "--no-katex"]),
    ])
    def test_forme_positionnelle_et_path_equivalentes(self, tmp_path, script, extra):
        nb = _clean_nb(tmp_path / "propre.ipynb")
        par_path = _run(script, "--path", str(nb), *extra)
        positionnel = _run(script, str(nb), *extra)
        assert positionnel.returncode == par_path.returncode, positionnel.stderr
        assert json.loads(positionnel.stdout) == json.loads(par_path.stdout)

    def test_c2_positionnel_donne_le_meme_rapport(self, tmp_path):
        nb = _clean_nb(tmp_path / "propre.ipynb")
        res = _run(TOOLS / "check_c2_compliance.py", str(nb))
        assert res.returncode == 0, res.stdout + res.stderr
        assert "C.2 Compliance Check: 1/1 notebooks compliant" in res.stdout

    @pytest.mark.parametrize("script", [
        TOOLS / "check_c2_compliance.py",
        TOOLS / "check_latex_control_chars.py",
        TOOLS / "check_math_render.py",
    ])
    def test_les_deux_formes_avec_des_chemins_differents_refusees(self, tmp_path, script):
        a = _clean_nb(tmp_path / "a.ipynb")
        b = _clean_nb(tmp_path / "b.ipynb")
        res = _run(script, str(a), "--path", str(b), "--no-katex")             if "math" in script.name else _run(script, str(a), "--path", str(b))
        assert res.returncode == 2
        assert "carnet" in res.stderr

    def test_math_positionnel_refuse_avec_pr_diff(self, tmp_path):
        nb = _clean_nb(tmp_path / "a.ipynb")
        res = _run(TOOLS / "check_math_render.py", str(nb), "--pr-diff", "A", "B")
        assert res.returncode == 2
        assert "positionnel" in res.stderr

    def test_latex_positionnel_refuse_avec_pr_diff(self, tmp_path):
        nb = _clean_nb(tmp_path / "a.ipynb")
        res = _run(TOOLS / "check_latex_control_chars.py", str(nb), "--pr-diff", "A", "B")
        assert res.returncode == 2
        assert "positionnel" in res.stderr


# ---------------------------------------------------------------------------
# Friction 2 -- check_exec_sequence.py : portee du diff et chemin explicite
# ---------------------------------------------------------------------------

def _git(cwd: Path, *args):
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
                   cwd=cwd, check=True, capture_output=True)


def _dirty_dir_nb(path: Path, exec_counts: list[int]) -> Path:
    cells = [
        {"cell_type": "code", "execution_count": e, "outputs": [],
         "metadata": {}, "source": [f"# cell {i}"]}
        for i, e in enumerate(exec_counts, 1)
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"cells": cells, "metadata": {},
                                "nbformat": 4, "nbformat_minor": 5}),
                    encoding="utf-8")
    return path


@pytest.fixture
def depot_diff(tmp_path):
    """Un carnet sale ANTERIEUR au diff + un carnet sale INTRODUIT par le diff."""
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.name", "t")
    _git(tmp_path, "config", "user.email", "t@t")
    _dirty_dir_nb(tmp_path / "MyIA.AI.Notebooks" / "S" / "anterieur.ipynb", [1, 2, 2])
    _dirty_dir_nb(tmp_path / "MyIA.AI.Notebooks" / "S" / "propre.ipynb", [1, 2, 3])
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "base")
    _dirty_dir_nb(tmp_path / "MyIA.AI.Notebooks" / "S" / "introduit.ipynb", [1, 2, 2])
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "ajout")
    return tmp_path


class TestDiffBaseOptIn:
    def test_sans_option_la_sortie_ne_parle_pas_du_diff(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "MyIA.AI.Notebooks",
                   "--check", cwd=depot_diff)
        assert res.returncode == 1  # verdict inchange : le gate echoue
        assert "FAIL (--check)" in res.stdout
        assert "diff-base" not in res.stdout  # aucune mention du diff par defaut

    def test_option_diff_base_partitionne_anterieurs_et_introduits(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "MyIA.AI.Notebooks",
                   "--check", "--diff-base", "HEAD~1", cwd=depot_diff)
        # Le verdet n'est PAS adouci (#31733 : forme et message uniquement).
        assert res.returncode == 1
        assert "diff-base HEAD~1 : 1 anterieur(s), 1 introduit(s)" in res.stdout

    def test_diff_base_vide_ne_classe_rien_comme_introduit(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "MyIA.AI.Notebooks",
                   "--check", "--diff-base", "HEAD", cwd=depot_diff)
        assert res.returncode == 1
        assert "diff-base HEAD : 2 anterieur(s), 0 introduit(s)" in res.stdout

    def test_diff_base_ref_inconnue_le_dit_sans_faux_zero(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "MyIA.AI.Notebooks",
                   "--check", "--diff-base", "ref-inexistante", cwd=depot_diff)
        assert res.returncode == 1
        assert "partition anterieur/introduit non calculee" in res.stdout

    def test_json_ajoute_diff_base_sans_changer_le_reste(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "MyIA.AI.Notebooks",
                   "--json", "--diff-base", "HEAD~1", cwd=depot_diff)
        data = json.loads(res.stdout)
        assert data["diff_base"] == {"ref": "HEAD~1", "prior": 1, "introduced": 1}
        assert data["summary"]["scanned"] == 3
        assert data["summary"]["gate_offenders"] == 2

    def test_help_nomme_l_option(self):
        res = _run(TOOLS / "check_exec_sequence.py", "--help")
        assert "--diff-base" in res.stdout


class TestPorteeCheck:
    def test_diff_sale_et_json_depuis_sous_dossier(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--json",
                   "--diff-base", "HEAD~1", cwd=depot_diff / "MyIA.AI.Notebooks")
        assert res.returncode == 1, res.stderr
        data = json.loads(res.stdout)
        assert data["basis"]["scope"] == {"type": "diff", "ref": "HEAD~1"}
        assert data["records"][0]["family"] == "S"
        assert [Path(r["notebook"]).name for r in data["records"]] == ["introduit.ipynb"]

    def test_defaut_et_diff_propre_ignorent_dette(self, depot_diff):
        _git(depot_diff, "update-ref", "refs/remotes/origin/main", "HEAD")
        _dirty_dir_nb(depot_diff / "MyIA.AI.Notebooks/S/nouveau.ipynb", [1, 2])
        _git(depot_diff, "add", ".")
        _git(depot_diff, "commit", "-qm", "propre")
        res = _run(TOOLS / "check_exec_sequence.py", "--check", cwd=depot_diff)
        assert res.returncode == 0, res.stdout + res.stderr
        assert "portee : diff origin/main...HEAD" in res.stdout
        assert "scanned            : 1" in res.stdout

    def test_diff_vide_et_ref_inconnue(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--json",
                   "--diff-base", "HEAD", cwd=depot_diff)
        assert res.returncode == 0
        assert json.loads(res.stdout)["summary"]["scanned"] == 0
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--json",
                   "--diff-base", "absente", cwd=depot_diff)
        assert res.returncode == 2 and "git diff impossible" in res.stderr

    @pytest.mark.parametrize("ref", ["", "--stat"])
    def test_ref_invalide(self, depot_diff, ref):
        res = _run(TOOLS / "check_exec_sequence.py", "--check", f"--diff-base={ref}", cwd=depot_diff)
        assert res.returncode == 2 and "git diff impossible" in res.stderr

    def test_suppression_et_checkpoint_exclus(self, depot_diff):
        _git(depot_diff, "rm", "MyIA.AI.Notebooks/S/anterieur.ipynb")
        _dirty_dir_nb(depot_diff / "MyIA.AI.Notebooks/S/.ipynb_checkpoints/x.ipynb", [1, 1])
        _git(depot_diff, "add", "-f", ".")
        _git(depot_diff, "commit", "-qm", "suppression et checkpoint")
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--json", "--diff-base", "HEAD~1", cwd=depot_diff)
        assert res.returncode == 0, res.stderr
        assert json.loads(res.stdout)["records"] == []

    def test_all_balaie_la_dette(self, depot_diff):
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--all", cwd=depot_diff)
        assert res.returncode == 1
        assert "scanned            : 3" in res.stdout

        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--all", "--json",
                   "--diff-base", "HEAD~1", cwd=depot_diff)
        assert res.returncode == 1
        assert json.loads(res.stdout)["diff_base"] == {"ref": "HEAD~1", "prior": 1, "introduced": 1}

    def test_fichier_explicite_hors_depot(self, tmp_path):
        fichier = _dirty_dir_nb(tmp_path / "gt06-ci.ipynb", [1, 2, 3])
        res = _run(TOOLS / "check_exec_sequence.py", str(fichier), "--check", cwd=tmp_path)
        assert res.returncode == 0, res.stderr
        assert "OK (--check)" in res.stdout

    def test_exemption_et_renommage_accentue(self, depot_diff):
        root = depot_diff / "MyIA.AI.Notebooks"
        _dirty_dir_nb(root / "QuantConnect" / "ancien.ipynb", [None])
        _git(depot_diff, "add", ".")
        _git(depot_diff, "commit", "-qm", "exemption")
        _git(depot_diff, "mv", "MyIA.AI.Notebooks/QuantConnect/ancien.ipynb",
             "MyIA.AI.Notebooks/QuantConnect/renommé.ipynb")
        _git(depot_diff, "commit", "-qm", "renommage")
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--json",
                   "--diff-base", "HEAD~1", cwd=depot_diff)
        assert res.returncode == 0, res.stderr
        records = json.loads(res.stdout)["records"]
        assert len(records) == 1 and records[0]["exempt"]
        assert records[0]["notebook"].endswith("renommé.ipynb")

    def test_cible_manquante_et_invalide(self, depot_diff):
        nb = depot_diff / "MyIA.AI.Notebooks/S/introduit.ipynb"
        nb.unlink()
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--diff-base", "HEAD~1", cwd=depot_diff)
        assert res.returncode == 2 and "introuvable" in res.stderr
        nb.write_text("{}", encoding="utf-8")
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--json", "--diff-base", "HEAD~1", cwd=depot_diff)
        assert res.returncode == 1
        assert json.loads(res.stdout)["records"][0]["verdict"] == "EMPTY"
        nb.write_text("not json", encoding="utf-8")
        res = _run(TOOLS / "check_exec_sequence.py", "--check", "--json", "--diff-base", "HEAD~1", cwd=depot_diff)
        assert res.returncode == 1
        assert json.loads(res.stdout)["records"][0]["verdict"] == "PARSE_ERROR"


# ---------------------------------------------------------------------------
# Friction 3 -- enrich_quality_ci.py : --base NONE documente
# ---------------------------------------------------------------------------

class TestBaseNoneDocumente:
    def test_help_documente_la_valeur_none_carnet_neuf(self):
        res = _run(TOOLS / "enrich_quality_ci.py", "--help")
        assert res.returncode == 0
        assert "NONE" in res.stdout
        assert "CARNET NEUF" in res.stdout

    def test_none_reste_le_litteral_carnet_neuf(self, tmp_path):
        assert eqi.resolve_base("NONE", "x.ipynb", tmp_path) == "NONE"


# ---------------------------------------------------------------------------
# Friction 4 -- notebook_ids.py : mint --notebook (fichier unique)
# ---------------------------------------------------------------------------

def _mk_id_nb(base: Path, name: str) -> Path:
    p = base / name
    nb = {"cells": [{"cell_type": "code", "execution_count": None,
                     "metadata": {}, "outputs": [], "source": "print(1)\n"}],
          "metadata": {"kernelspec": {"name": "python3"}},
          "nbformat": 4, "nbformat_minor": 5}
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(nb, indent=2), encoding="utf-8")
    return p


class TestMintNotebook:
    def test_help_documente_notebook_et_series(self):
        res = _run(TOOLS / "notebook_ids.py", "mint", "--help")
        assert res.returncode == 0
        assert "--notebook" in res.stdout
        assert "--series" in res.stdout

    def test_mint_notebook_ne_touche_qu_un_fichier(self, tmp_path):
        base = tmp_path / "MyIA.AI.Notebooks" / "S"
        a = _mk_id_nb(base, "A.ipynb")
        b = _mk_id_nb(base, "B.ipynb")
        before = a.read_text(encoding="utf-8")
        count, plan = notebook_ids.mint(tmp_path, notebook="S/A.ipynb")
        assert count == 1
        assert any("S/A.ipynb" in line for line in plan)
        assert a.read_text(encoding="utf-8") == before  # dry-run
        assert notebook_ids.read_id(b) is None

        count, plan = notebook_ids.mint(tmp_path, notebook="MyIA.AI.Notebooks/S/A.ipynb",
                                        apply=True)
        assert count == 1
        assert notebook_ids.ID_RE.match(notebook_ids.read_id(a))
        assert notebook_ids.read_id(b) is None

    def test_mint_notebook_deja_identifie_ne_retouche_rien(self, tmp_path):
        base = tmp_path / "MyIA.AI.Notebooks" / "S"
        a = _mk_id_nb(base, "A.ipynb")
        nb = json.loads(a.read_text(encoding="utf-8"))
        nb["metadata"]["coursia"] = {"id": "nb-0123456789"}
        a.write_text(json.dumps(nb, indent=2), encoding="utf-8")
        before = a.read_text(encoding="utf-8")
        count, plan = notebook_ids.mint(tmp_path, notebook="S/A.ipynb", apply=True)
        assert count == 0
        assert any("deja identifie" in line for line in plan)
        assert a.read_text(encoding="utf-8") == before

    def test_mint_notebook_introuvable_leve(self, tmp_path):
        _mk_id_nb(tmp_path / "MyIA.AI.Notebooks" / "S", "A.ipynb")
        with pytest.raises(ValueError):
            notebook_ids.mint(tmp_path, notebook="S/absent.ipynb")

    def test_cli_refuse_notebook_et_series_ensemble(self):
        res = _run(TOOLS / "notebook_ids.py", "mint", "--notebook", "S/A.ipynb",
                   "--series", "S")
        assert res.returncode == 2
        assert "exclusifs" in res.stderr


# ---------------------------------------------------------------------------
# Friction 5 -- check_math_render.py : jambe KaTeX sautee, remede nomme
# ---------------------------------------------------------------------------

class TestKatexRemede:
    def test_le_message_de_saut_nomme_le_remede(self, tmp_path, monkeypatch, capsys):
        nb = _clean_nb(tmp_path / "propre.ipynb")
        monkeypatch.setattr(cmr, "katex_available", lambda: False)
        rc = cmr.main([str(nb)])
        out = capsys.readouterr().out
        assert rc == 0, out
        assert "SAUTEE" in out
        assert "remede" in out
        assert "npm i -g katex" in out
        assert "skipped (--no-katex)" not in out

    def test_le_json_dit_le_remede_quand_la_jambe_est_sautee(self, tmp_path, monkeypatch, capsys):
        nb = _clean_nb(tmp_path / "propre.ipynb")
        monkeypatch.setattr(cmr, "katex_available", lambda: False)
        cmr.main([str(nb), "--json"])
        out = capsys.readouterr().out
        # L'avertissement de degradation precede le rapport JSON sur stdout.
        data = json.loads(out[out.index("{"):])
        assert data["katex_leg"] == "skipped"
        assert "npm i -g katex" in data["katex_remede"]

    def test_remede_nomme_toujours_npm_i_g_katex(self):
        assert "npm i -g katex" in cmr.katex_remede()

    def test_no_katex_explicite_ne_plaide_pas_le_remede(self, tmp_path, capsys):
        nb = _clean_nb(tmp_path / "propre.ipynb")
        cmr.main([str(nb), "--no-katex"])
        out = capsys.readouterr().out
        assert "skipped (--no-katex)" in out
        assert "remede" not in out


# ---------------------------------------------------------------------------
# Friction 6 -- check_new_notebook_ids.py : invocation canonique documentee
# ---------------------------------------------------------------------------

class TestInvocationCanonique:
    def test_help_donne_l_invocation_canonique_d_une_branche_de_pr(self):
        res = _run(CI / "check_new_notebook_ids.py", "--help")
        assert res.returncode == 0
        assert "--base origin/main --head-ref HEAD" in res.stdout

    def test_base_reste_obligatoire(self):
        res = _run(CI / "check_new_notebook_ids.py", stdin="")
        assert res.returncode == 2
        assert "required" in res.stderr
