"""Tests pour scripts/notebook_tools/check_twin_parity_talk.py.

Le controle du « discours de parite » (le carnet ne parle ni de son propre
controle de conformite ni d'un numero de cellule de la source) est mesure par
le harnais nb_coder (`jsboige-mcp-servers`, PR #2425) sur les seuls carnets que
le tapis produit. Cet organe le porte sur l'arbre, dans les DEUX directions
(Rust et C#).

Les tests sont ecrits dans les deux sens :

- **temoins C#** : un carnet C# qui porte le motif doit produire un constat
  nomme et indexe ; ces temoins echouent si la branche C# de l'organe est
  retiree (le controle mord desormais sur C#) ;
- **controle de la direction** : le motif propre au registre C# (`twin_pairs`,
  `twin-parity-changed`) ne doit declencher que dans la direction C# — c'est le
  temoin qui prouve que la branche C# mord ;
- **controle de faux positif** : la ligne de navigation (lien vers un carnet)
  n'est pas de la prose ; une reference de cellule que la source porte deja
  n'est pas un defaut du port ;
- **controle d'instrument** : un carnet illisible rend une constation nommee,
  un carnet absent rend 2 — jamais un vert muet.
"""

import json
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "notebook_tools"))

from check_twin_parity_talk import (  # noqa: E402
    check_pair,
    check_port,
    main,
    parity_talk_csharp,
    parity_talk_rust,
    port_kind,
    python_twin,
    run,
    split_csharp,
    split_rust,
)

# Le motif propre a la direction C# : la parite C# vit dans `twin_pairs.d/`
# et la garde `twin-parity-changed`, jamais dans `rust_conformance.d/`.
TEMOIN_CSHARP = "// Ce carnet est atteste par twin_pairs : la conformite est verifiee."

# Le motif reel releve sur `origin/main` (Z3-08, Z3-09, Z3-16, Z3-16b) :
# un port qui compare sa sortie a celle du jumeau Python.
TEMOIN_JUMEAU = "// Couleurs par job (identiques au jumeau Python)"


def _code(source: str) -> dict:
    return {"cell_type": "code", "execution_count": 1, "metadata": {},
            "outputs": [], "source": [source]}


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "source": [source]}


def _dump(path: Path, cells: list[dict]) -> Path:
    notebook = {"cells": cells, "metadata": {"kernelspec": {"name": "dotnet-csharp"}},
                "nbformat": 4, "nbformat_minor": 5}
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(notebook, ensure_ascii=False, indent=1),
                    encoding="utf-8")
    return path


def _ecrire(port: Path, twin: Path | None, port_cells: list[dict],
            twin_cells: list[dict] | None = None) -> Path:
    """Ecrit un port et (eventuellement) son jumeau Python."""
    _dump(port, port_cells)
    if twin is not None:
        _dump(twin, twin_cells if twin_cells is not None else [_md("Source.")])
    return port


def _constats(findings: list[dict]) -> list[dict]:
    """Les constats de la regle (ni une panne, ni un carnet illisible)."""
    return [f for f in findings if f["code"] in ("PARITY_TALK", "SOURCE_CELL_REF")]


# ---------------------------------------------------------------------------
# Les suffixes et le jumelage
# ---------------------------------------------------------------------------

def test_le_suffixe_port_est_reconnu() -> None:
    assert port_kind(Path("x-Rust.ipynb")) == "rust"
    assert port_kind(Path("x-CSharp.ipynb")) == "csharp"
    assert port_kind(Path("x-Python.ipynb")) is None


def test_le_jumeau_python_est_le_meme_stem() -> None:
    twin = python_twin(Path("/a/b/Z3-08-Ordonnancement-CSharp.ipynb"))
    assert twin.name == "Z3-08-Ordonnancement-Python.ipynb"
    assert twin.parent == Path("/a/b")


# ---------------------------------------------------------------------------
# Temoins C# -- ils echouent si la branche C# de l'organe est retiree
# ---------------------------------------------------------------------------

def test_le_temoin_csharp_declenche_un_constat(tmp_path: Path) -> None:
    """Le motif du registre C# (`twin_pairs`) doit declencher un constat."""
    port = _ecrire(tmp_path / "Temoin-CSharp.ipynb",
                   tmp_path / "Temoin-Python.ipynb",
                   [_md("Presentation."), _code(TEMOIN_CSHARP)])
    findings = _constats(check_port(port, [_md("Source.")]))
    assert len(findings) == 1
    assert findings[0]["code"] == "PARITY_TALK"
    assert findings[0]["cell"] == 1


def test_le_temoin_csharp_jumeau_python_declenche_un_constat(tmp_path: Path) -> None:
    """Le motif releve sur `origin/main` (les ports Z3) doit declencher."""
    port = _ecrire(tmp_path / "Jumeau-CSharp.ipynb",
                   tmp_path / "Jumeau-Python.ipynb",
                   [_code(TEMOIN_JUMEAU)])
    findings = _constats(check_port(port, [_md("Source.")]))
    assert len(findings) == 1
    assert findings[0]["cell"] == 0
    assert "jumeau Python" in findings[0]["message"]


def test_la_direction_rust_ignore_le_motif_du_registre_csharp() -> None:
    """Controle de direction : `twin_pairs` n'appartient qu'a la direction C#.

    C'est ce test qui prouve que le constat du temoin vient de la branche C# :
    la direction Rust, appliquee au meme contenu, ne dit rien."""
    cells = [_code(TEMOIN_CSHARP)]
    assert parity_talk_rust(cells, []) == []
    assert len(parity_talk_csharp(cells, [])) == 1


def test_le_motif_du_registre_rust_declenche_dans_les_deux_directions() -> None:
    """`rust_conformance` declenche dans la direction Rust, et dans la direction
    C# aussi, par le motif generique `conformance`.

    Le harnais ne distingue donc les deux registres que par leur jeton propre
    (`twin_pairs` d'un cote, et de l'autre rien qui soit exclusif) : c'est la
    direction C# qui est la plus large, et l'asymetrie utile au controle est
    celle du test precedent — `twin_pairs` ne declenche QUE dans la direction
    C#."""
    cells = [_code("// Atteste par rust_conformance.")]
    assert len(parity_talk_rust(cells, [])) == 1
    assert len(parity_talk_csharp(cells, [])) == 1


def test_la_direction_rust_declenche_le_motif_rust_conformance(tmp_path: Path) -> None:
    port = _ecrire(tmp_path / "Temoin-Rust.ipynb",
                   tmp_path / "Temoin-Python.ipynb",
                   [_code("// Atteste par rust_conformance.")])
    findings = _constats(check_port(port, [_md("Source.")]))
    assert len(findings) == 1
    assert findings[0]["cell"] == 0


# ---------------------------------------------------------------------------
# La direction du constat
# ---------------------------------------------------------------------------

def test_le_constat_nomme_le_carnet_et_la_cellule(tmp_path: Path) -> None:
    port = _ecrire(tmp_path / "Nomme-CSharp.ipynb",
                   tmp_path / "Nomme-Python.ipynb",
                   [_md("Presentation."), _md("Encore."), _code(TEMOIN_CSHARP)])
    findings = _constats(check_port(port, [_md("Source.")]))
    assert findings[0]["notebook"].endswith("Nomme-CSharp.ipynb")
    assert findings[0]["cell"] == 2


def test_le_constat_donne_le_remede(tmp_path: Path) -> None:
    """Un constat nomme son remede : le message dit quoi faire."""
    port = _ecrire(tmp_path / "Remede-CSharp.ipynb",
                   tmp_path / "Remede-Python.ipynb",
                   [_code(TEMOIN_CSHARP)])
    findings = _constats(check_port(port, [_md("Source.")]))
    assert "fidelite au jumeau" in findings[0]["message"]


# ---------------------------------------------------------------------------
# La direction markdown, et les faux positifs
# ---------------------------------------------------------------------------

def test_le_discours_de_parite_en_markdown_est_signale(tmp_path: Path) -> None:
    port = _ecrire(tmp_path / "Md-CSharp.ipynb",
                   tmp_path / "Md-Python.ipynb",
                   [_md("Ce carnet est conforme au registre de conformite.")])
    findings = _constats(check_port(port, [_md("Source.")]))
    assert len(findings) == 1


def test_la_ligne_de_navigation_est_ignoree(tmp_path: Path) -> None:
    """Un lien vers le registre est une navigation, pas un discours de parite."""
    port = _ecrire(tmp_path / "Nav-CSharp.ipynb",
                   tmp_path / "Nav-Python.ipynb",
                   [_md("[Registre de conformite](README.md) | [Serie](README.md)")])
    assert _constats(check_port(port, [_md("Source.")])) == []


def test_le_motif_hors_commentaire_et_hors_chaine_ne_vaut_que_par_le_code(
        tmp_path: Path) -> None:
    """Un motif cite dans le CODE (pas dans un commentaire ni une chaine) n'est
    pas un discours : il ne se lit pas."""
    port = _ecrire(tmp_path / "Code-CSharp.ipynb",
                   tmp_path / "Code-Python.ipynb",
                   [_code("var twin_pairs = 1;")])
    assert _constats(check_port(port, [_md("Source.")])) == []


def test_une_chaine_verbatim_csharp_est_lue_comme_une_chaine(tmp_path: Path) -> None:
    """Une chaine verbatim C# double ses guillemets : le motif y est un discours."""
    source = 'Console.WriteLine(@"atteste par ""twin_pairs"" ici");'
    assert "twin_pairs" in split_csharp(source)[2]
    port = _ecrire(tmp_path / "Verbatim-CSharp.ipynb",
                   tmp_path / "Verbatim-Python.ipynb",
                   [_code(source)])
    findings = _constats(check_port(port, [_md("Source.")]))
    assert len(findings) == 1


# ---------------------------------------------------------------------------
# Les numeros de cellule
# ---------------------------------------------------------------------------

def test_un_numero_de_cellule_absent_de_la_source_est_signale(tmp_path: Path) -> None:
    port = _ecrire(tmp_path / "Ref-CSharp.ipynb",
                   tmp_path / "Ref-Python.ipynb",
                   [_md("Voir la cellule 12 pour la definition.")])
    findings = [f for f in check_port(port, [_md("Source.")])
                if f["code"] == "SOURCE_CELL_REF"]
    assert len(findings) == 1
    assert "cellule 12" in findings[0]["message"]


def test_un_numero_de_cellule_present_dans_la_source_n_est_pas_signale(
        tmp_path: Path) -> None:
    """La source porte deja la meme reference : le port n'a rien ajoute."""
    port = _ecrire(tmp_path / "Ref2-CSharp.ipynb",
                   tmp_path / "Ref2-Python.ipynb",
                   [_md("Voir la cellule 12 pour la definition.")])
    findings = _constats(check_port(port, [_md("Voir la cellule 12.")]))
    assert findings == []


def test_sans_source_le_numero_de_cellule_reste_hors_de_portee(tmp_path: Path) -> None:
    """Un port sans jumeau Python n'a pas de source : on ne peut pas mesurer
    une reference a la source, on ne le pretend pas."""
    port = _ecrire(tmp_path / "Seul-CSharp.ipynb", None,
                   [_md("Voir la cellule 12 pour la definition.")])
    findings = _constats(check_port(port, None))
    assert findings == []


# ---------------------------------------------------------------------------
# Le decoupage des sources
# ---------------------------------------------------------------------------

def test_le_decoupage_csharp_separe_commentaires_et_chaines() -> None:
    code, comm, strs = split_csharp('// un commentaire\nvar s = "une chaine";')
    assert "un commentaire" in comm
    assert "une chaine" in strs
    assert "une chaine" not in code


def test_le_decoupage_csharp_ferme_la_chaine_interpolee() -> None:
    code, comm, strs = split_csharp('Console.WriteLine($"total {a + b} ");')
    assert "total {a + b}" in strs
    assert "total" not in code


def test_limite_connue_un_trou_d_interpolation_n_est_pas_lu(tmp_path: Path) -> None:
    """Limite heritee du harnais (PR #2425) : les branches `@"`, `$"`, `$@"` et
    `@$"` de `split_csharp` ne sont jamais prises (leur condition lit un
    caractere trop loin), donc un trou `{...}` n'est pas lu comme un trou.

    Le port garde le comportement du harnais, pour que la mesure soit la meme
    des deux cotes ; le constat porte quand meme, parce que chaque segment de
    la chaine reste une chaine."""
    source = 'Console.WriteLine($"atteste {Fmt("x")} par twin_pairs");'
    assert "twin_pairs" in split_csharp(source)[2]
    port = _ecrire(tmp_path / "Trou-CSharp.ipynb",
                   tmp_path / "Trou-Python.ipynb",
                   [_code(source)])
    assert len(_constats(check_port(port, [_md("Source.")]))) == 1


def test_une_chaine_brute_csharp_est_lue_comme_une_chaine() -> None:
    """Une chaine brute (trois guillemets, C# 11) est une chaine entiere."""
    code, comm, strs = split_csharp('var s = """texte twin_pairs ici""";')
    assert "twin_pairs" in strs
    assert "twin_pairs" not in code


def test_le_decoupage_rust_separe_commentaires_et_chaines() -> None:
    code, comm, strs = split_rust('// un commentaire\nlet s = "une chaine";')
    assert "un commentaire" in comm
    assert "une chaine" in strs
    assert "une chaine" not in code


# ---------------------------------------------------------------------------
# Les sorties de l'instrument
# ---------------------------------------------------------------------------

def test_un_carnet_illisible_rend_un_constat_nomme(tmp_path: Path) -> None:
    path = tmp_path / "casse-CSharp.ipynb"
    path.write_text("{ pas du json", encoding="utf-8")
    findings = check_port(path, [])
    assert len(findings) == 1
    assert findings[0]["code"] == "NOTEBOOK_ILLISIBLE"


def test_un_jumeau_illisible_rend_un_constat_nomme(tmp_path: Path) -> None:
    port = _ecrire(tmp_path / "Paire-CSharp.ipynb",
                   tmp_path / "Paire-Python.ipynb",
                   [_code(TEMOIN_CSHARP)])
    (tmp_path / "Paire-Python.ipynb").write_text("{ pas du json", encoding="utf-8")
    findings = check_pair(port, tmp_path / "Paire-Python.ipynb")
    assert len(findings) == 1
    assert findings[0]["code"] == "NOTEBOOK_ILLISIBLE"


def test_un_port_absent_rend_2(tmp_path: Path) -> None:
    rc, report = run([(tmp_path / "absent-CSharp.ipynb",
                        tmp_path / "absent-Python.ipynb")])
    assert rc == 2
    assert report["errors"]


def test_le_code_de_sortie_refuse_un_finding(tmp_path: Path) -> None:
    port = _ecrire(tmp_path / "Rouge-CSharp.ipynb",
                   tmp_path / "Rouge-Python.ipynb",
                   [_code(TEMOIN_CSHARP)])
    assert main([str(port)]) == 1


def test_le_code_de_sortie_accepte_un_carnet_propre(tmp_path: Path) -> None:
    port = _ecrire(tmp_path / "Vert-CSharp.ipynb",
                   tmp_path / "Vert-Python.ipynb",
                   [_md("Presentation."), _code("var x = 1;")])
    assert main([str(port)]) == 0


def test_le_json_publie_le_constat(tmp_path: Path, capsys: pytest.CaptureFixture) -> None:
    port = _ecrire(tmp_path / "Json-CSharp.ipynb",
                   tmp_path / "Json-Python.ipynb",
                   [_code(TEMOIN_CSHARP)])
    assert main([str(port), "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report["rc"] == 1
    assert report["findings"][0]["code"] == "PARITY_TALK"
    assert report["findings"][0]["cell"] == 0


def test_un_diff_illisible_rend_2(tmp_path: Path, capsys: pytest.CaptureFixture) -> None:
    assert main(["--diff", "origin/main...HEAD", "--repo-root", str(tmp_path)]) == 2
    assert '"rc": 2' in capsys.readouterr().out


def test_un_chemin_absent_rend_2(tmp_path: Path, capsys: pytest.CaptureFixture) -> None:
    """Un chemin donne qui n'existe pas n'est pas un carnet conforme."""
    assert main([str(tmp_path / "absent-CSharp.ipynb")]) == 2
    assert '"rc": 2' in capsys.readouterr().out


# ---------------------------------------------------------------------------
# La portee : un port, une source, l'arbre, le diff
# ---------------------------------------------------------------------------

def test_une_source_donnee_mesure_ses_ports(tmp_path: Path) -> None:
    """Donner le jumeau Python, c'est demander le controle de ses ports."""
    _ecrire(tmp_path / "Src-CSharp.ipynb", tmp_path / "Src-Python.ipynb",
            [_code(TEMOIN_CSHARP)])
    assert main([str(tmp_path / "Src-Python.ipynb")]) == 1


def test_l_arbre_mesure_les_ports_rust_et_csharp(
        tmp_path: Path, capsys: pytest.CaptureFixture) -> None:
    """Sans depot Git, l'arbre se lit sur le disque : seuls les ports (Rust et
    C#) sont mesures, un carnet Python seul ne l'est pas."""
    serie = tmp_path / "serie"
    _ecrire(serie / "A-CSharp.ipynb", serie / "A-Python.ipynb", [_code(TEMOIN_CSHARP)])
    _ecrire(serie / "B-Rust.ipynb", serie / "B-Python.ipynb",
            [_code("// Atteste par rust_conformance.")])
    _ecrire(serie / "C-CSharp.ipynb", serie / "C-Python.ipynb", [_code("var x = 1;")])
    _ecrire(serie / "Seul.ipynb", None, [_code("print(1)")])
    assert main(["--tree", "--repo-root", str(tmp_path), "--json"]) == 1
    report = json.loads(capsys.readouterr().out)
    assert report["checked"] == 3
    assert sorted(Path(f["notebook"]).name for f in report["findings"]) == [
        "A-CSharp.ipynb", "B-Rust.ipynb"]


def _git(cwd: Path, *args: str) -> None:
    subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args],
                   cwd=cwd, check=True, capture_output=True)


@pytest.fixture
def serie_propre(tmp_path: Path) -> Path:
    """Un depot d'une serie d'un port C# propre, commite."""
    _git(tmp_path, "init", "-q", "-b", "main")
    serie = tmp_path / "serie"
    _ecrire(serie / "A-CSharp.ipynb", serie / "A-Python.ipynb", [_code("var x = 1;")])
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "base")
    return serie


def test_le_diff_mesure_un_port_modifie(serie_propre: Path, tmp_path: Path) -> None:
    _dump(serie_propre / "A-CSharp.ipynb", [_code(TEMOIN_CSHARP)])
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "port")
    assert main(["--diff", "HEAD~1...HEAD", "--repo-root", str(tmp_path)]) == 1


def test_le_diff_mesure_les_ports_d_une_source_modifiee(
        serie_propre: Path, tmp_path: Path) -> None:
    """Le verdict d'un port depend de sa source : une PR qui touche la source
    mesure ses ports, meme s'ils n'ont pas bouge."""
    _dump(serie_propre / "A-CSharp.ipynb", [_code(TEMOIN_CSHARP)])
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "dette heritee")
    _dump(serie_propre / "A-Python.ipynb", [_md("Source mise a jour.")])
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "source")
    assert main(["--diff", "HEAD~1...HEAD", "--repo-root", str(tmp_path)]) == 1


def test_un_diff_sans_carnet_concerne_est_vert(
        serie_propre: Path, tmp_path: Path, capsys: pytest.CaptureFixture) -> None:
    (tmp_path / "README.md").write_text("rien a voir", encoding="utf-8")
    _git(tmp_path, "add", ".")
    _git(tmp_path, "commit", "-qm", "doc")
    assert main(["--diff", "HEAD~1...HEAD", "--repo-root", str(tmp_path)]) == 0
    assert json.loads(capsys.readouterr().out)["checked"] == 0
