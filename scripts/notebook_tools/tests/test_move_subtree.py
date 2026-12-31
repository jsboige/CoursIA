"""Tests de `move_subtree.py` (#28764) : un sous-arbre deplace, chaque lien recalcule.

Chaque test monte un depot git jetable, y pose une petite serie et ses
referents, puis rejoue l'organe. Les controles positifs nomment ce qui DOIT
changer, les controles negatifs ce qui ne doit PAS bouger.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import move_subtree as ms

SRC = "MyIA.AI.Notebooks/Physique"
DST = "MyIA.AI.Notebooks/SciencesCalcul/Physique"


def _nb(markdown: str, code: str = "x = 1", output: str = "1") -> str:
    cells = [
        {"cell_type": "markdown", "metadata": {}, "source": [markdown]},
        {"cell_type": "code", "execution_count": 1, "metadata": {},
         "source": [code],
         "outputs": [{"output_type": "stream", "name": "stdout",
                      "text": [output]}]},
    ]
    return json.dumps({"cells": cells, "metadata": {}, "nbformat": 4,
                       "nbformat_minor": 5}, indent=1) + "\n"


def _repo(tmp_path: Path, files: dict[str, str]) -> Path:
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    for rel, text in files.items():
        p = tmp_path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8", newline="")
    subprocess.run(["git", "-C", str(tmp_path), "add", "-A"], check=True)
    return tmp_path


def _base_files() -> dict[str, str]:
    return {
        f"{SRC}/README.md": (
            "# Physique\n[Jauge](Jauge/README.md) "
            "[Probas](../Probas/README.md) [ext](https://example.org/a.md) "
            "[ancre](#plan)\n"),
        f"{SRC}/Jauge/README.md": "[retour](../README.md) [config](../../Config/x.md)\n",
        f"{SRC}/Jauge/Jauge-01.ipynb": _nb(
            "[suite](Jauge-02.ipynb) [probas](../../Probas/README.md#loi)",
            code='print("[pas un lien](../../Probas/README.md)")'),
        f"{SRC}/Jauge/Jauge-02.ipynb": _nb("[retour](Jauge-01.ipynb)"),
        "MyIA.AI.Notebooks/Probas/README.md": (
            "[jauge](../Physique/Jauge/README.md) [moi](./README.md)\n"),
        "MyIA.AI.Notebooks/Config/x.md": "x\n",
        "README.md": (
            "Voir `MyIA.AI.Notebooks/Physique/` et "
            "[physique](MyIA.AI.Notebooks/Physique/README.md).\n"
            "Pas touche : MyIA.AI.Notebooks/PhysiqueBis.\n"),
        "scripts/notebook_tools/twin_pairs.d/jauge.yaml": (
            "- name: jauge\n  family: Physique/Jauge\n"
            "  csharp: MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb\n"),
        "docs/rapport.md": (
            "<!-- Genere par scripts/x.py -- ne pas editer a la main. -->\n"
            "MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb\n"),
        "docs/rapport.json": '{"p": "MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb"}\n',
        "_quarto.yml": "render:\n  - MyIA.AI.Notebooks/Physique/README.md\n",
        # l'organe et son test nomment SRC dans leurs exemples : jamais reecrits
        "scripts/notebook_tools/move_subtree.py": (
            '"""python move_subtree.py MyIA.AI.Notebooks/Physique ..."""\n'),
        "scripts/notebook_tools/tests/test_move_subtree.py": (
            'SRC = "MyIA.AI.Notebooks/Physique"\n'),
        "docs/curriculum/manifeste-dependances.md": (
            "MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb\n"),
        "docs/curriculum/manifeste-dependances.json": (
            '{"path": "MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb"}\n'),
        "docker-configurations/notebook-runner/requirements-learning.txt": (
            "# MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb\n"),
        "docker-configurations/notebook-runner/requirements-learning.lock.txt": (
            "# MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb\n"),
    }


def test_new_target_cases():
    # dehors -> dedans : la cible suit le deplacement
    assert ms.new_target("../Physique/Jauge/README.md",
                         "MyIA.AI.Notebooks/Probas/README.md",
                         "MyIA.AI.Notebooks/Probas/README.md", SRC, DST) \
        == "../SciencesCalcul/Physique/Jauge/README.md"
    # dedans -> dehors : un `../` de plus, ancre conservee
    assert ms.new_target("../../Probas/README.md#loi",
                         f"{SRC}/Jauge/Jauge-01.ipynb",
                         f"{DST}/Jauge/Jauge-01.ipynb", SRC, DST) \
        == "../../../Probas/README.md#loi"
    # dedans -> dedans : inchange
    assert ms.new_target("Jauge-02.ipynb", f"{SRC}/Jauge/Jauge-01.ipynb",
                         f"{DST}/Jauge/Jauge-01.ipynb", SRC, DST) is None
    # dehors -> dehors : inchange, meme non normalise
    assert ms.new_target("./README.md", "MyIA.AI.Notebooks/Probas/README.md",
                         "MyIA.AI.Notebooks/Probas/README.md", SRC, DST) is None
    # non relatifs : jamais touches
    for t in ("https://example.org/a.md", "#plan", "/abs/x.md", "mailto:a@b"):
        assert ms.new_target(t, f"{SRC}/README.md", f"{DST}/README.md",
                             SRC, DST) is None


def test_plan_rewrites_and_exclusions(tmp_path):
    repo = _repo(tmp_path, _base_files())
    plan = ms.build_plan(repo, SRC, DST)
    assert len(plan.moves) == 4
    olds = {old for old, _o, _n in plan.rewrites.values()}
    # positifs
    assert "MyIA.AI.Notebooks/Probas/README.md" in olds
    assert "README.md" in olds
    assert f"{SRC}/Jauge/README.md" in olds
    assert f"{SRC}/Jauge/Jauge-01.ipynb" in olds
    assert "scripts/notebook_tools/twin_pairs.d/jauge.yaml" in olds
    # negatifs : genere (en-tete) et son jumeau, _quarto.yml, lien interne seul
    assert plan.generated == ["docs/rapport.json", "docs/rapport.md"]
    assert "_quarto.yml" not in olds
    assert "scripts/notebook_tools/move_subtree.py" not in olds
    assert "scripts/notebook_tools/tests/test_move_subtree.py" not in olds
    manifest_outputs = {
        "docs/curriculum/manifeste-dependances.md",
        "docs/curriculum/manifeste-dependances.json",
        "docker-configurations/notebook-runner/requirements-learning.txt",
        "docker-configurations/notebook-runner/requirements-learning.lock.txt",
    }
    assert manifest_outputs.isdisjoint(olds)
    assert all(ms.is_excluded(path) for path in manifest_outputs)
    assert f"{SRC}/Jauge/Jauge-02.ipynb" not in olds
    assert not plan.refused

    readme = plan.rewrites["README.md"][1]
    assert "`MyIA.AI.Notebooks/SciencesCalcul/Physique/`" in readme
    assert "(MyIA.AI.Notebooks/SciencesCalcul/Physique/README.md)" in readme
    assert "MyIA.AI.Notebooks/PhysiqueBis" in readme  # prefixe voisin intact

    yaml_out = plan.rewrites["scripts/notebook_tools/twin_pairs.d/jauge.yaml"][1]
    assert "family: SciencesCalcul/Physique/Jauge" in yaml_out
    assert f"csharp: {DST}/Jauge/Jauge-01.ipynb" in yaml_out

    sub = plan.rewrites[f"{DST}/README.md"][1]
    assert "[Jauge](Jauge/README.md)" in sub          # interne inchange
    assert "[Probas](../../Probas/README.md)" in sub  # sortant recalcule
    assert "(https://example.org/a.md)" in sub and "(#plan)" in sub


def test_code_cells_never_change(tmp_path):
    repo = _repo(tmp_path, _base_files())
    plan = ms.build_plan(repo, SRC, DST)
    old, out, _n = plan.rewrites[f"{DST}/Jauge/Jauge-01.ipynb"]
    before = json.loads((repo / old).read_text(encoding="utf-8"))
    after = json.loads(out)
    assert before["cells"][1] == after["cells"][1]   # cellule de code intacte
    assert "(../../../Probas/README.md#loi)" in after["cells"][0]["source"][0]


def test_notebook_refused_when_code_would_change(tmp_path):
    files = _base_files()
    files[f"{SRC}/Jauge/Jauge-03.ipynb"] = _nb(
        "texte", code='open("MyIA.AI.Notebooks/Physique/data.csv")')
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    assert plan.refused == [f"{SRC}/Jauge/Jauge-03.ipynb"]


def test_citation_figee_notebook_is_skipped_not_refused(tmp_path):
    """Une citation figee -- sortie enregistree d'un carnet jumeau, epinglee
    par empreinte -- garde l'ancien chemin : ce carnet n'est ni reecrit ni
    refuse (ANALYSE-10 C#, delestage #29533)."""
    p = ("MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/"
         "ANALYSE-10-Reflexion-Thurston-CSharp.ipynb")
    assert p in ms.CITATION_FIGEE_FILES
    files = _base_files()
    files[p] = _nb(
        "texte",
        code='var chemin = "MyIA.AI.Notebooks/Physique/Jauge/Jauge-01.ipynb";')
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    assert p not in plan.refused
    assert p not in {old for old, _o, _n in plan.rewrites.values()}
    assert (repo / p).read_text(encoding="utf-8") == files[p]


def _sorted_registry() -> dict:
    # Une cle du sous-arbre renommee sur place passerait devant `Probas/` :
    # `SciencesCalcul/...` se trie apres `Probas/...`, `Physique/...` avant.
    return {
        "_comment": "registre trie par chemin",
        "notebooks": {
            "MyIA.AI.Notebooks/Config/a.ipynb": 1.0,
            f"{SRC}/Jauge/Jauge-01.ipynb": 2.0,
            "MyIA.AI.Notebooks/Probas/b.ipynb": 3.0,
        },
    }


def test_sorted_json_registry_stays_sorted(tmp_path):
    files = _base_files()
    files["scripts/notebook_tools/registry.json"] = json.dumps(
        _sorted_registry(), indent=2, ensure_ascii=False) + "\n"
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    out = plan.rewrites["scripts/notebook_tools/registry.json"][1]
    keys = list(json.loads(out)["notebooks"])
    assert keys == sorted(keys)
    assert f"{DST}/Jauge/Jauge-01.ipynb" in keys
    # la forme du fichier est celle de son organe : indent=2, saut final
    assert out == json.dumps(json.loads(out), indent=2, ensure_ascii=False) + "\n"
    assert not plan.refused


def test_unsorted_json_keeps_its_order(tmp_path):
    files = _base_files()
    reg = {"notebooks": {"MyIA.AI.Notebooks/Probas/b.ipynb": 3.0,
                         f"{SRC}/Jauge/Jauge-01.ipynb": 2.0}}
    raw = json.dumps(reg, indent=2) + "\n"
    files["scripts/notebook_tools/registry.json"] = raw
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    out = plan.rewrites["scripts/notebook_tools/registry.json"][1]
    assert out == raw.replace(SRC, DST)  # reecriture au texte, ordre d'origine


def test_sorted_json_not_canonical_is_refused(tmp_path):
    files = _base_files()
    # tri casse par la reecriture, mais forme non canonique (indent=3) :
    # la reserialiser changerait tout le fichier, l'organe la refuse
    files["scripts/notebook_tools/registry.json"] = json.dumps(
        _sorted_registry(), indent=3) + "\n"
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    assert plan.refused == ["scripts/notebook_tools/registry.json"]


def _nb_with_papermill(markdown: str, path: str) -> str:
    nb = json.loads(_nb(markdown))
    nb["metadata"] = {"papermill": {"input_path": path, "output_path": path}}
    return json.dumps(nb, indent=1) + "\n"


def test_notebook_metadata_never_changes(tmp_path):
    """I2 couvre les metadonnees : le chemin papermill dit ou le carnet a ete
    execute. Le deplacement de Physique (#28764) l'avait reecrit dans deux
    carnets jumeaux, ce qui deplacait l'empreinte attestee de la paire."""
    files = _base_files()
    nb_old = f"{SRC}/Jauge/Jauge-04.ipynb"
    files[nb_old] = _nb_with_papermill("[probas](../../Probas/README.md)", nb_old)
    files[f"{SRC}/Jauge/Jauge-05.ipynb"] = _nb_with_papermill(
        "sans lien", f"{SRC}/Jauge/Jauge-05.ipynb")
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    assert not plan.refused
    # lien markdown reecrit, metadonnees intactes
    old, out, _n = plan.rewrites[f"{DST}/Jauge/Jauge-04.ipynb"]
    after = json.loads(out)
    assert after["metadata"]["papermill"]["input_path"] == nb_old
    assert after["metadata"]["papermill"]["output_path"] == nb_old
    assert "(../../../Probas/README.md)" in after["cells"][0]["source"][0]
    # rien a reecrire en markdown : le carnet est seulement deplace
    assert f"{DST}/Jauge/Jauge-05.ipynb" not in plan.rewrites


def test_non_canonical_notebook_without_link_moves_untouched(tmp_path):
    """Serialisation non canonique (indent=2) et chemin dans les seules
    metadonnees : rien a reecrire, donc ni refus ni reserialisation (cas de
    Chaines-15 lors du deplacement de Physique, #28764)."""
    files = _base_files()
    p = f"{SRC}/Jauge/Jauge-06.ipynb"
    nb = json.loads(_nb_with_papermill("sans lien", p))
    files[p] = json.dumps(nb, indent=2) + "\n"
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    assert p not in plan.refused
    assert f"{DST}/Jauge/Jauge-06.ipynb" not in plan.rewrites


def test_apply_two_commits_shape(tmp_path, monkeypatch):
    repo = _repo(tmp_path, _base_files())
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c",
                    "user.email=t@t", "commit", "-qm", "base"], check=True)
    monkeypatch.chdir(repo)
    assert ms.main([SRC, DST, "--apply"]) == 0
    staged = subprocess.run(["git", "-c", "core.quotePath=false", "diff",
                             "--cached", "--name-status", "-M"],
                            capture_output=True, text=True, encoding="utf-8",
                            errors="replace", check=True).stdout
    assert all(line.startswith("R100") for line in staged.splitlines()), staged
    unstaged = subprocess.run(["git", "-c", "core.quotePath=false", "diff",
                               "--name-only"], capture_output=True,
                              text=True, encoding="utf-8", errors="replace",
                              check=True).stdout.split()
    assert "README.md" in unstaged
    assert f"{DST}/Jauge/Jauge-01.ipynb" in unstaged
    assert not (repo / SRC).exists()


def test_refuses_occupied_destination(tmp_path, monkeypatch, capsys):
    files = _base_files()
    files[f"{DST}/README.md"] = "deja la\n"
    repo = _repo(tmp_path, files)
    monkeypatch.chdir(repo)
    assert ms.main([SRC, DST]) == 1
    # le refus nomme le fichier en cause : c'est lui qu'on reprend, pas le lot
    err = capsys.readouterr().err
    assert "nom deja pris a la destination (1)" in err
    assert f"   {DST}/README.md" in err
    assert (repo / f"{SRC}/README.md").exists()
    assert (repo / f"{DST}/README.md").read_text(encoding="utf-8") == "deja la\n"


def test_refuses_intermediate_component_taken_by_a_file(tmp_path, monkeypatch, capsys):
    """Un fichier a la place d'un dossier intermediaire de la destination : les
    noms finaux ne le montrent pas (`exists()` est faux sous un fichier) ;
    l'organe refuse avant le premier renommage, l'index reste intact (#35048)."""
    files = _base_files()
    files[f"{SRC}/Zeta/note.md"] = "note\n"
    files[f"{DST}/Serie-01.ipynb"] = _nb("texte")
    files[f"{DST}/Zeta"] = "un fichier, pas un dossier\n"
    repo = _repo(tmp_path, files)
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c",
                    "user.email=t@t", "commit", "-qm", "base"], check=True)
    monkeypatch.chdir(repo)
    assert ms.main([SRC, DST, "--apply"]) == 1
    err = capsys.readouterr().err
    assert "composant intermediaire de la destination deja pris par un fichier (1)" in err
    assert f"   {DST}/Zeta (necessaire a {DST}/Zeta/note.md)" in err
    assert (repo / f"{DST}/Zeta").read_text(encoding="utf-8") == "un fichier, pas un dossier\n"
    # le refus precede le premier renommage : l'index n'est pas partiellement modifie
    staged = subprocess.run(["git", "-c", "core.quotePath=false", "diff", "--cached",
                             "--name-status"], capture_output=True, text=True,
                            encoding="utf-8", errors="replace", check=True).stdout
    assert staged == ""
    assert (repo / f"{SRC}/Zeta/note.md").exists()
    assert (repo / f"{SRC}/Jauge/Jauge-01.ipynb").exists()


def test_apply_into_existing_destination_moves_files_flat(tmp_path, monkeypatch):
    """Un dossier de serie deja en place recoit une sous-serie (#34916) : les
    fichiers suivis sont renommes a plat -- jamais ranges sous un sous-dossier
    portant le nom de la source -- et l'hote ne bouge pas."""
    files = _base_files()
    host = f"{DST}/Serie-01.ipynb"
    files[host] = _nb("texte")
    repo = _repo(tmp_path, files)
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c",
                    "user.email=t@t", "commit", "-qm", "base"], check=True)
    monkeypatch.chdir(repo)
    assert ms.main([SRC, DST, "--apply"]) == 0
    assert not (repo / SRC).exists()
    assert not (repo / DST / "Physique").exists()
    assert (repo / f"{DST}/Jauge/Jauge-02.ipynb").exists()
    assert (repo / host).read_text(encoding="utf-8") == files[host]
    staged = subprocess.run(["git", "-c", "core.quotePath=false", "diff",
                             "--cached", "--name-status", "-M"],
                            capture_output=True, text=True, encoding="utf-8",
                            errors="replace", check=True).stdout.splitlines()
    assert len(staged) == 4 and all(line.startswith("R100") for line in staged), staged
    assert host not in staged
    # les referents sont reecrits comme pour une destination neuve (non indexes)
    assert "(MyIA.AI.Notebooks/SciencesCalcul/Physique/README.md)" in \
        (repo / "README.md").read_text(encoding="utf-8")


def test_apply_flat_leaves_untracked_files_and_says_so(tmp_path, monkeypatch, capsys):
    """Un renommage pur ne deplace que les fichiers suivis : un cache non suivi
    reste a la source (une jonction de lac ne se traverse pas) et l'organe le
    dit."""
    files = _base_files()
    files[f"{DST}/Serie-01.ipynb"] = _nb("texte")
    repo = _repo(tmp_path, files)
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c",
                    "user.email=t@t", "commit", "-qm", "base"], check=True)
    cache = repo / SRC / "Jauge" / ".lake" / "cache.olean"
    cache.parent.mkdir(parents=True)
    cache.write_bytes(b"\x00")
    monkeypatch.chdir(repo)
    assert ms.main([SRC, DST, "--apply"]) == 0
    assert cache.exists()
    assert not (repo / DST / "Jauge" / ".lake").exists()
    out = capsys.readouterr().out
    assert "renommage(s) a plat" in out
    assert f"non deplace(s), reste(nt) sous {SRC} : Jauge" in out


@pytest.mark.parametrize("src,dst", [
    (SRC, SRC),
    (SRC, f"{SRC}/X"),
    # ancetre de la source, plus haut que son parent direct (invariant I5)
    (f"{SRC}/Jauge/Fils", SRC),
])
def test_refuses_nested(tmp_path, monkeypatch, capsys, src, dst):
    repo = _repo(tmp_path, _base_files())
    monkeypatch.chdir(repo)
    assert ms.main([src, dst]) == 2
    assert "source et destination imbriquees" in capsys.readouterr().err


def test_apply_remonte_un_sous_dossier_vers_son_parent(tmp_path, monkeypatch, capsys):
    """Remontee vers le parent direct (invariant I5, lot 1 de #34916 : les carnets
    d'une serie ranges sous `notebooks/`) : renommages a plat chez les freres,
    liens recalcules des deux cotes, le dossier source disparait une fois vide."""
    host = "MyIA.AI.Notebooks/ML/Serie"
    src = f"{host}/notebooks"
    files = {
        f"{src}/Serie-01.ipynb": _nb(
            "[retour](../README.md) [donnees](../data/p.csv) [suite](Serie-02.ipynb)"),
        f"{src}/Serie-02.ipynb": _nb("[retour](../README.md)"),
        f"{host}/README.md": "[carnets](notebooks/Serie-01.ipynb)\n",
        f"{host}/data/p.csv": "a\n1\n",
        "MyIA.AI.Notebooks/ML/README.md": "[un](Serie/notebooks/Serie-01.ipynb)\n",
        "README.md": "Voir MyIA.AI.Notebooks/ML/Serie/notebooks/Serie-01.ipynb.\n",
    }
    repo = _repo(tmp_path, files)
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c",
                    "user.email=t@t", "commit", "-qm", "base"], check=True)
    monkeypatch.chdir(repo)
    assert ms.main([src, host, "--apply"]) == 0
    assert not (repo / src).exists()
    staged = subprocess.run(["git", "-c", "core.quotePath=false", "diff",
                             "--cached", "--name-status", "-M"],
                            capture_output=True, text=True, encoding="utf-8",
                            errors="replace", check=True).stdout.splitlines()
    assert len(staged) == 2 and all(line.startswith("R100") for line in staged), staged
    # le carnet monte d'un niveau : ses liens vers l'exterieur perdent un `../`,
    # le lien entre deux carnets deplaces ensemble ne bouge pas
    monte = (repo / f"{host}/Serie-01.ipynb").read_text(encoding="utf-8")
    assert "](README.md)" in monte and "](data/p.csv)" in monte
    assert "](Serie-02.ipynb)" in monte and "../" not in monte
    # les referents de l'hote et d'ailleurs suivent le nouvel emplacement
    hote = (repo / f"{host}/README.md").read_text(encoding="utf-8")
    assert "(Serie-01.ipynb)" in hote and "notebooks/" not in hote
    assert "(Serie/Serie-01.ipynb)" in \
        (repo / "MyIA.AI.Notebooks/ML/README.md").read_text(encoding="utf-8")
    racine = (repo / "README.md").read_text(encoding="utf-8")
    assert "ML/Serie/Serie-01.ipynb.\n" in racine and "notebooks/" not in racine
    assert "renommage(s) a plat" in capsys.readouterr().out


def test_refuses_remonte_sur_un_nom_deja_pris_chez_le_frere(
        tmp_path, monkeypatch, capsys):
    """Remontee vers le parent direct : un fichier du parent porte deja le nom
    d'un fichier de la source. Refus avant le premier renommage, fichier nomme."""
    repo = _repo(tmp_path, _base_files())
    subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c",
                    "user.email=t@t", "commit", "-qm", "base"], check=True)
    monkeypatch.chdir(repo)
    assert ms.main([f"{SRC}/Jauge", SRC, "--apply"]) == 1
    err = capsys.readouterr().err
    assert "nom deja pris a la destination (1)" in err
    assert f"   {SRC}/README.md" in err
    staged = subprocess.run(["git", "-c", "core.quotePath=false", "diff", "--cached",
                             "--name-status"], capture_output=True, text=True,
                            encoding="utf-8", errors="replace", check=True).stdout
    assert staged == ""
    assert (repo / f"{SRC}/Jauge/Jauge-01.ipynb").exists()
    assert not (repo / f"{SRC}/Jauge-02.ipynb").exists()


def test_code_paths_after_apply_and_cli(tmp_path):
    code = ('#load "../../outside/a.cs"\n'
            'Path("../../outside/b.py")\n'
            'File.ReadAllBytes("../../outside/c.txt")\n'
            '#load "../../outside/missing.cs"\n'
            '#load "./local/inside.cs"\n'
            '#load "outside/unanchored.cs"\n')
    book = "sub/Énergie.ipynb"
    old = f"{SRC}/{book}"
    files = {old: _nb('../../outside/a.cs', code),
             f"{SRC}/sub/local/inside.cs": "x",
             "MyIA.AI.Notebooks/outside/a.cs": "x",
             "MyIA.AI.Notebooks/outside/b.py": "x",
             "MyIA.AI.Notebooks/outside/c.txt": "x"}
    repo = _repo(tmp_path, files)
    subprocess.run(["git", "config", "core.quotePath", "true"], cwd=repo, check=True)
    subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                    "commit", "-qm", "fixture"], cwd=repo, check=True)
    script = Path(ms.__file__).resolve()
    dry = subprocess.run([sys.executable, str(script), SRC, DST], cwd=repo,
                         text=True, encoding="utf-8", errors="replace",
                         capture_output=True, check=True)
    assert 'chemins relatifs explicites du code' not in dry.stdout
    run = subprocess.run([sys.executable, str(script), SRC, DST, '--apply'],
                         cwd=repo, text=True, encoding="utf-8", errors="replace",
                         capture_output=True, check=True)
    assert 'devenus non resolus : 3' in run.stdout
    for name in ('a.cs', 'b.py', 'c.txt'):
        assert f'cellule 2 : ../../outside/{name}' in run.stdout
    assert 'missing.cs' not in run.stdout
    assert 'inside.cs' not in run.stdout
    assert 'unanchored.cs' not in run.stdout
    moved = json.loads((repo / DST / book).read_text(encoding='utf-8'))
    assert moved['cells'][1] == json.loads(files[old])['cells'][1]
    staged = subprocess.run(
        ['git', '-c', 'core.quotePath=false', 'diff', '--cached', '--name-status', '-M'],
        cwd=repo, encoding='utf-8', capture_output=True, check=True,
    ).stdout.splitlines()
    assert set(staged) == {
        f'R100\t{old}\t{DST}/{book}',
        f'R100\t{SRC}/sub/local/inside.cs\t{DST}/sub/local/inside.cs',
    }


def test_code_paths_malformed_is_not_silent(tmp_path, capsys):
    repo = _repo(tmp_path, {f'{SRC}/bad.ipynb': '{"cells": [42]}'})
    plan = ms.build_plan(repo, SRC, DST)
    found, errors = ms.code_paths_before(repo, plan)
    assert not found and errors
    assert not ms.report_code_paths(repo, found, errors)
    assert 'incomplet' in capsys.readouterr().err


def test_package_import():
    import importlib
    module = importlib.import_module('scripts.notebook_tools.move_subtree')
    assert module.cited.CITED_PATH_PATTERN.search('../a/b.py')


def test_fragmented_source_and_incomplete_apply(tmp_path):
    nb = json.loads(_nb("", ""))
    nb["cells"][1]["source"] = ['#load "../../out/', 'file.cs"']
    repo = _repo(tmp_path, {f"{SRC}/sub/book.ipynb": json.dumps(nb),
                            f"{SRC}/bad.ipynb": '{"cells": [42]}',
                            "MyIA.AI.Notebooks/out/file.cs": "x"})
    run = subprocess.run([sys.executable, str(Path(ms.__file__).resolve()),
                          SRC, DST, '--apply'], cwd=repo, text=True, encoding="utf-8",
                          errors="replace", capture_output=True)
    assert run.returncode == 0
    assert 'cellule 2 : ../../out/file.cs' in run.stdout
    assert 'controle incomplet' in run.stdout
    assert f'{SRC}/bad.ipynb' in run.stderr


def test_direct_paths_and_resolution_errors_in_both_phases(tmp_path):
    repo = _repo(tmp_path, {
        f'{SRC}/book.ipynb': _nb('', '#load "../direct.cs"'),
        f'{SRC}/sub/book.ipynb': _nb('', '\n'.join([
            '#load "../../direct.cs"', '#load "../../before.cs"',
            '#load "../../after.cs"', '#load "../../good.cs"'])),
        'MyIA.AI.Notebooks/direct.cs': 'x',
        'MyIA.AI.Notebooks/after.cs': 'x',
        'MyIA.AI.Notebooks/good.cs': 'x',
    })
    first = repo / 'MyIA.AI.Notebooks/before.cs'
    second = repo / 'MyIA.AI.Notebooks/SciencesCalcul/after.cs'
    second.parent.mkdir(parents=True)
    try:
        first.symlink_to('before.cs')
        second.symlink_to('after.cs')
    except (OSError, NotImplementedError):
        pytest.skip('symlinks indisponibles')
    errors = []
    for target, carrier in [('../../before.cs', f'{SRC}/sub/book.ipynb'),
                            ('../../after.cs', f'{DST}/sub/book.ipynb')]:
        try:
            ms.cited.resout(target, carrier, repo)
        except (OSError, RuntimeError, ValueError):
            errors.append(target)
    run = subprocess.run([sys.executable, str(Path(ms.__file__).resolve()), SRC, DST,
                          '--apply'], cwd=repo, text=True, encoding="utf-8",
                          errors="replace", capture_output=True)
    assert run.returncode == 0, run.stderr
    assert ('controle incomplet' in run.stdout) == bool(errors)
    assert 'cellule 2 : ../direct.cs' in run.stdout
    assert 'cellule 2 : ../../direct.cs' in run.stdout
    assert 'cellule 2 : ../../good.cs' in run.stdout
    for target in errors:
        assert target in run.stderr
    assert 'Traceback' not in run.stderr


def test_resolution_exceptions_keep_other_results(tmp_path, monkeypatch, capsys):
    repo = _repo(tmp_path, {f'{SRC}/book.ipynb': _nb('', '\n'.join([
        '#load "../before.cs"', '#load "../after.cs"', '#load "../good.cs"']))})
    def resolve(target, carrier, root):
        if target == '../before.cs':
            raise RuntimeError('avant')
        if carrier.startswith(DST):
            if target == '../after.cs':
                raise RuntimeError('apres')
            return False
        return True
    monkeypatch.setattr(ms.cited, 'resout', resolve)
    found, errors = ms.code_paths_before(repo, ms.build_plan(repo, SRC, DST))
    assert len(found) == 2 and len(errors) == 1
    assert not ms.report_code_paths(repo, found, errors)
    output = capsys.readouterr()
    assert '../good.cs' in output.out and 'controle incomplet' in output.out
    assert '../before.cs' in output.err and '../after.cs' in output.err


def test_moved_literal_components_in_code_and_scanner(tmp_path):
    code = ('var p = Path.GetFullPath(Path.Combine(\n'
            '  "..", "..", "outside", "corpus.txt"));\n'
            'var q = Path.Combine("..", "..", variable, "corpus.txt");\n')
    nb = _nb('', code)
    book = 'sub/book.ipynb'
    target = '../../outside/corpus.txt'
    repo = _repo(tmp_path, {f'{SRC}/{book}': nb,
                            'MyIA.AI.Notebooks/outside/corpus.txt': 'texte'})
    assert not ms.cited.scan(repo).non_resolus

    moved = subprocess.run([sys.executable, str(Path(ms.__file__).resolve()),
                            SRC, DST, '--apply'], cwd=repo, capture_output=True,
                           text=True, encoding="utf-8", errors="replace", check=True)
    assert moved.stdout.count(f'{DST}/{book} : cellule 2 : {target}') == 1
    assert (repo / DST / book).read_text(encoding='utf-8') == nb
    assert [(t.source, t.target) for t in ms.cited.scan(repo).non_resolus] == [
        (f'{DST}/{book}', target)]


def test_citations_in_tests_history_and_ledgers_stay_put(tmp_path):
    """#34585 : un chemin cite comme donnee, trace ou journal ne se reecrit
    pas. Le cas fondateur : l'assertion que le dossier
    `GameTheory-17-MultiAgent-RL` n'est plus canonique et la demande
    d'origine du renommage citee dans le detail de renumerotation."""
    files = _base_files()
    files["scripts/tests/test_census_series_progression.py"] = (
        'assert "MyIA.AI.Notebooks/Physique" not in canonical_dirs\n')
    files["scripts/notebook_tools/tests/test_autre.py"] = (
        'SRC = "MyIA.AI.Notebooks/Physique"\n')
    files["docs/reference/historique-detail.md"] = (
        "Demande d'origine : deplacer `MyIA.AI.Notebooks/Physique/` "
        "vers `MyIA.AI.Notebooks/SciencesCalcul/Physique/`.\n")
    files["docs/ledgers/2026-12-25-tranche.md"] = (
        "MyIA.AI.Notebooks/Physique -> MyIA.AI.Notebooks/SciencesCalcul/Physique\n")
    # controle positif : un document vivant de docs/reference/ suit le lien
    files["docs/reference/vivant.md"] = (
        "[physique](MyIA.AI.Notebooks/Physique/README.md)\n")
    repo = _repo(tmp_path, files)
    plan = ms.build_plan(repo, SRC, DST)
    olds = {old for old, _o, _n in plan.rewrites.values()}
    assert "scripts/tests/test_census_series_progression.py" not in olds
    assert "scripts/notebook_tools/tests/test_autre.py" not in olds
    assert "docs/reference/historique-detail.md" not in olds
    assert "docs/ledgers/2026-12-25-tranche.md" not in olds
    assert "docs/reference/vivant.md" in olds
    # laisses en place, mais nommes : un test peut aussi ouvrir le fichier
    assert sorted(plan.cited) == [
        "docs/ledgers/2026-12-25-tranche.md",
        "docs/reference/historique-detail.md",
        "scripts/notebook_tools/tests/test_autre.py",
        "scripts/tests/test_census_series_progression.py",
    ]
    out = plan.rewrites["docs/reference/vivant.md"][1]
    assert "(MyIA.AI.Notebooks/SciencesCalcul/Physique/README.md)" in out


def test_is_excluded_detail_suffix_only_under_docs_reference():
    assert ms.is_excluded("docs/reference/exemple-renumerotation-detail.md")
    assert ms.is_excluded("docs/reference/foo-detail.md")
    assert not ms.is_excluded("docs/reference/exemple-config.md")
    assert not ms.is_excluded("MyIA.AI.Notebooks/GameTheory/foo-detail.md")
    assert ms.is_excluded("scripts/tests/anything.py")
    assert ms.is_excluded("docs/ledgers/x.md")
