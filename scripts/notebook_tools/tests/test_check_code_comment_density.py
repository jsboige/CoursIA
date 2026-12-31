"""Tests for check_code_comment_density.py (#26782).

Les quatre controles exigés par la spec (point 5 de l'issue) :

  1. controle POSITIF : le Z3-20 C# de #26613 (fixture vendored, sources
     seules -- outputs retires, la densite ne lit que les sources ; le
     carnet reel de la tete de PR rend la meme mesure au dixieme pres) doit
     tomber sous le seuil et rougir comme AJOUTE ;
  2. controle NEGATIF : un carnet a ~20 % de densite (>= 40 lignes de code)
     est vert ;
  3. cas du ``#`` dans une chaine (Python ET C#) : pas un commentaire ;
  4. cas du carnet de moins de 40 lignes de code : NON JUGE.

Plus les pings de conception que l'incident fondateur impose : un carnet
MODIFIE qui passe sous le seuil rougit, la dette heritee (deja sous le seuil
a la base) reste ADVISORY, les magies/directives sont exclues, l'interieur
d'une chaine multi-lignes n'est ni code ni commentaire.

La logique sous test est la classification et les verdicts -- pas de git,
pas de kernel.
"""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from check_code_comment_density import (
    CODE,
    COMMENT,
    EXCLUDED,
    MIN_CODE_LINES,
    MIN_DENSITY,
    STRING_CONT,
    added_cells,
    added_stats,
    classify_csharp,
    classify_python,
    compare,
    diff_notebooks,
    notebook_stats,
    resolve_base,
    verdict,
)

FIXTURES = Path(__file__).resolve().parent / "fixtures"


def _nb(cells, kernel="python3"):
    return {
        "cells": [
            {"cell_type": "code", "execution_count": 1, "metadata": {},
             "outputs": [], "source": src.splitlines(True)}
            for src in cells
        ],
        "metadata": {"kernelspec": {"name": kernel,
                                    "display_name": kernel}},
        "nbformat": 4, "nbformat_minor": 5,
    }


def _cs_nb(cells):
    return _nb(cells, kernel=".net-csharp")


# ---------------------------------------------------------------------------
# Controle positif : Z3-20 C# de #26613 (fixture vendored, sources seules).
# ---------------------------------------------------------------------------

def test_positive_control_z3_20_csharp_26613():
    """Le carnet qui a motive le Concern user doit rougir comme ajoute.

    Mesure issue (regex premier passage) : 1,0 %. Mesure organe
    (tokenizer) : ~1,6 % -- meme ordre, meme verdict, et c'est le
    tokenizer qui fait foi (spec point 1).
    """
    nb = json.loads(
        (FIXTURES / "z3_20_csharp_26613_sources_only.nb.json")
        .read_text(encoding="utf-8"))
    stats = notebook_stats(nb)
    assert stats["code_lines"] >= MIN_CODE_LINES
    assert stats["density"] < MIN_DENSITY
    assert stats["per_language"], "langue non detectee"
    v = verdict(None, stats)
    assert v["verdict"] == "RED"


def test_negative_control_twenty_percent():
    """Un carnet a ~20 % de densite (>= 40 lignes) est OK."""
    lines = ["# Lecture du seuil : une ligne sur cinq environ"]
    for i in range(20):
        lines += [f"x{i} = {i}",
                  f"y{i} = x{i} + 1",
                  f"# etape {i} : somme cumulee sur la fenetre",
                  f"z{i} = y{i} * 2"]
    stats = notebook_stats(_nb(["\n".join(lines) + "\n"]))
    assert stats["code_lines"] >= MIN_CODE_LINES
    assert stats["density"] >= 0.15
    assert verdict(None, stats)["verdict"] == "OK"


# ---------------------------------------------------------------------------
# Cas du # dans une chaine (spec point 5, cas 3).
# ---------------------------------------------------------------------------

def test_hash_in_string_python():
    classes = classify_python('s = "cle # valeur"\nt = 1\n')
    assert classes[0] == CODE          # pas un commentaire
    assert classes[1] == CODE


def test_hash_in_string_csharp():
    classes = classify_csharp('var s = "# pas un commentaire";\nvar t = 1;\n')
    assert classes[0] == CODE
    assert classes[1] == CODE


def test_double_slash_in_string_csharp():
    classes = classify_csharp('var u = "https://exemple.fr";\n')
    assert classes[0] == CODE          # le // de l'URL n'est pas un commentaire


def test_trailing_comment_counts_both_sides():
    """Un commentaire de fin de ligne compte (spec #26782) : la ligne porte
    COMMENT meme si elle porte aussi du code."""
    classes = classify_python("x = 1  # invariant : x positif\n")
    assert classes[0] == COMMENT


# ---------------------------------------------------------------------------
# Cas du carnet de moins de 40 lignes (spec point 5, cas 4).
# ---------------------------------------------------------------------------

def test_small_notebook_not_judged():
    src = "\n".join(f"x{i} = {i}" for i in range(30)) + "\n"
    stats = notebook_stats(_nb([src]))
    assert stats["code_lines"] < MIN_CODE_LINES
    assert verdict(None, stats)["verdict"] == "NOT_JUDGED"


# ---------------------------------------------------------------------------
# Ratchet : ajouts, modifications, dette heritee (spec point 2).
# ---------------------------------------------------------------------------

def _stats(code, comm):
    return {"code_lines": code, "comment_lines": comm,
            "density": comm / code if code else None}


def test_added_below_threshold_red():
    assert verdict(None, _stats(100, 2))["verdict"] == "RED"


def test_added_above_threshold_ok():
    assert verdict(None, _stats(100, 8))["verdict"] == "OK"


def test_modified_drops_below_threshold_red():
    v = verdict(_stats(100, 10), _stats(100, 2))
    assert v["verdict"] == "RED"
    assert "sous le seuil" in v["reason"]


def test_modified_stays_above_ok():
    assert verdict(_stats(100, 10), _stats(100, 8))["verdict"] == "OK"


def test_inherited_debt_already_below_advisory():
    """Le stock de main n'est jamais juge : deja sous le seuil a la base,
    la modification qui y reste est ALREADY_BELOW (dette §I), pas RED."""
    v = verdict(_stats(100, 1), _stats(100, 2))
    assert v["verdict"] == "ALREADY_BELOW"


def test_modified_below_40_lines_not_judged():
    assert verdict(_stats(100, 10), _stats(30, 0))["verdict"] == "NOT_JUDGED"


# ---------------------------------------------------------------------------
# Classification : magies, directives, chaines multi-lignes.
# ---------------------------------------------------------------------------

def test_magics_and_directives_excluded_python():
    src = "%matplotlib inline\n!pip install x\n#!fsharp\n" \
          '#r "NuGet: X, 1.0"\nz = 1\n'
    classes = classify_python(src)
    assert classes[0] == EXCLUDED
    assert classes[1] == EXCLUDED
    assert classes[2] == EXCLUDED
    assert classes[3] == EXCLUDED
    assert classes[4] == CODE


def test_docstring_interior_neither_code_nor_comment():
    """La fermeture nue `\"\"\"` fait partie du token chaine : ni code ni
    commentaire (une fermeture suivie de code sur la meme ligne redevient
    CODE -- voir test_csharp_verbatim_interior)."""
    classes = classify_python('"""\ninterieur de docstring\n"""\n')
    assert classes[0] == CODE           # la ligne qui ouvre porte le token
    assert classes[1] == STRING_CONT
    assert classes[2] == STRING_CONT    # fermeture nue : interieur du token


def test_csharp_verbatim_interior():
    classes = classify_csharp('var q = @"verbatim\ninterieur\n";\n'
                              'var z = q.Length;\n')
    assert classes[0] == CODE
    assert classes[1] == STRING_CONT
    assert classes[2] == STRING_CONT      # queue de ponctuation seule
    assert classes[3] == CODE


def test_csharp_block_comment_interior_counts():
    classes = classify_csharp('/* bloc\nsuite */ var a = 1;\n')
    assert classes[0] == COMMENT
    assert classes[1] == COMMENT          # ferme le bloc puis du code


def test_csharp_preprocessor_directive_excluded():
    classes = classify_csharp("#region Calcul\n#endregion\n")
    assert classes[0] == EXCLUDED
    assert classes[1] == EXCLUDED


def test_fsharp_line_comment():
    classes = classify_csharp("let x = 1 // commentaire F#\n", fsharp=True)
    assert classes[0] == COMMENT


def test_interpolated_string_csharp():
    classes = classify_csharp('var m = $"total: {a + b} sur {n}";\n')
    assert classes[0] == CODE            # contenu entre {} n'est pas du code


# ---------------------------------------------------------------------------
# Axe lisibilite (advisory, spec point 3).
# ---------------------------------------------------------------------------

def test_long_line_counted():
    src = "x = 1  # " + "a" * 130 + "\n"
    stats = notebook_stats(_nb([src]))
    assert stats["readability"]["long_lines"] == 1


def test_long_block_counted():
    src = "\n".join(["v = 1"] + [f"w{i} = {i}" for i in range(80)])
    stats = notebook_stats(_nb([src]))
    assert stats["readability"]["long_blocks"] >= 1


def test_one_letter_outside_loop_counted():
    src = "q = f(w)\nfor i in range(3):\n    acc = i\n"
    from check_code_comment_density import _one_letter_count
    assert _one_letter_count(src, "python") >= 1   # q, w -- pas i


def test_loop_index_exempt():
    from check_code_comment_density import _one_letter_count
    assert _one_letter_count(
        "for i in range(3):\n    acc = i\n", "python") == 0


def test_readability_never_gates():
    """L'axe lisibilite est rapporte, jamais bloquant : un carnet charge en
    findings lisibilite mais au-dessus du seuil de densite reste OK."""
    src = "\n".join(["# entete"] +
                    [f"x{i} = {i}  # " + "b" * 130 for i in range(45)])
    stats = notebook_stats(_nb([src]))
    assert stats["readability"]["long_lines"] >= 45
    assert verdict(None, stats)["verdict"] == "OK"


# ---------------------------------------------------------------------------
# Language detection.
# ---------------------------------------------------------------------------

def test_kernel_language_python_vs_csharp():
    assert notebook_stats(_nb(["z = 1\n"]))["per_language"].get("python")
    assert notebook_stats(_cs_nb(["var z = 1;\n"]))["per_language"] \
        .get("csharp")


def test_polyglot_magic_first_line():
    nb = _nb(["#!csharp\nvar z = 1;\n"], kernel=".net-polyglot")
    assert notebook_stats(nb)["per_language"].get("csharp")


# ---------------------------------------------------------------------------
# Correctifs de review #26788 (tete 953d355). Chacun reproduit le defaut
# mesure par le coordinateur avant de le couvrir.
# ---------------------------------------------------------------------------

_GIT_ID = ["-c", "user.email=test@example.invalid", "-c", "user.name=test",
           "-c", "commit.gpgsign=false"]


def _git(cwd, *args):
    subprocess.run(["git", *_GIT_ID, *args], cwd=cwd, check=True,
                   capture_output=True, encoding="utf-8", errors="replace")


def _write_nb(path, src):
    path.write_text(json.dumps(_nb([src])), encoding="utf-8")


def test_rename_reads_base_at_origin_not_as_addition(tmp_path):
    """Un `git mv` pur n'ajoute rien : la base se lit a l'ORIGINE.

    Defaut mesure (review #26788) : `--name-only --diff-filter=ACMR` ne
    rend que le nouveau chemin, la base s'y lit absente -> « carnet
    ajoute » -> RED. Un renommage de carnet de dette (0 %, 45 lignes)
    rougissait : chaque PR de renumerotation ICT aurait ete bloquee.
    """
    src = "\n".join(["import math"] +
                    [f"v{i} = math.sqrt({i}) + {i} * 2"
                     for i in range(44)]) + "\n"
    _git(tmp_path, "init", "-q")
    _write_nb(tmp_path / "vieux.ipynb", src)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "base")
    _git(tmp_path, "mv", "vieux.ipynb", "neuf.ipynb")
    _git(tmp_path, "commit", "-qm", "renommage")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    assert pairs == [("neuf.ipynb", "vieux.ipynb")], pairs

    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows[0]["added"] is False, rows[0]
    assert rows[0]["verdict"] == "ALREADY_BELOW", rows[0]


def test_generated_artifact_hors_corpus_non_juge(tmp_path):
    """#31806 : un artefact genere n'est pas juge, meme ajoute a 0 %.

    Le renommage `Notebook-Generated` ->
    `SemanticKernel-99-Notebook-Generated-Python` a change le contenu au
    point que git ne le reconnait plus comme un renommage (mesure : encore
    `A` a `-M40`). L'artefact apparaissait donc « ajoute » et rougissait a
    0 %, alors qu'il vit hors corpus (ledger #18741) et que son contenu est
    la SORTIE d'un generateur. L'exemption vise son chemin exact ; un
    autre carnet genere et un carnet ordinaire restent juges.
    """
    src = "\n".join(["import math"] +
                    [f"v{i} = math.sqrt({i}) + {i} * 2"
                     for i in range(44)]) + "\n"
    _git(tmp_path, "init", "-q")
    (tmp_path / "README.md").write_text("base\n", encoding="utf-8")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "base")
    artifact = (tmp_path / "MyIA.AI.Notebooks" / "GenAI" / "SemanticKernel"
                / "SemanticKernel-99-Notebook-Generated-Python.ipynb")
    artifact.parent.mkdir(parents=True)
    _write_nb(artifact, src)
    _write_nb(tmp_path / "autre-output-Python.ipynb", src)
    _write_nb(tmp_path / "SemanticKernel-42-Ordinaire-Python.ipynb", src)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "ajout")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    assert pairs == [("SemanticKernel-42-Ordinaire-Python.ipynb",
                      "SemanticKernel-42-Ordinaire-Python.ipynb"),
                     ("autre-output-Python.ipynb", "autre-output-Python.ipynb")], pairs

    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows[0]["added"] is True, rows[0]
    assert rows[0]["verdict"] == "RED", rows[0]


def test_base_without_code_is_red_not_typeerror():
    """Base sans ligne de code + tete sous le seuil : RED, pas TypeError.

    Defaut mesure (review #26788) : `f"{base_dens:.1%}"` sur None levait
    un TypeError, exit 1 SANS JSON -- le garde tombait au lieu de conclure.
    """
    v = verdict(_stats(0, 0), _stats(100, 2))
    assert v["verdict"] == "RED"
    assert v["base_density"] is None
    assert "introduit" in v["reason"]


def test_naive_fallback_ignores_hash_in_string():
    """Repli (tokenize en echec) : un `#` dans une chaine reste du CODE."""
    src = 'verbeux = 1 if (else 0\ns = "cle # valeur"\n'
    classes = classify_python(src)
    assert classes[1] == CODE, classes


def test_naive_fallback_docstring_interior_is_string_cont():
    """Repli : l'interieur d'une docstring n'est ni code ni commentaire."""
    src = 'x = (1,\n"""\ndocstring\n"""\n'
    classes = classify_python(src)
    assert classes[1] == CODE, classes           # ouverture : token chaine
    assert classes[2] == STRING_CONT, classes
    assert classes[3] == STRING_CONT, classes     # fermeture nue


def test_py_degraded_reported_when_fallback_used():
    """Le repli S'ANNONCE : `py_degraded` est publie, plus seulement nomme."""
    assert notebook_stats(_nb(["y = (2,\nz = 1\n"]))["py_degraded"] == 1
    assert notebook_stats(_nb(["z = 1\n"]))["py_degraded"] == 0


def test_py_degraded_propagates_to_compare_rows(tmp_path):
    """`compare()` recopie `py_degraded` dans les rows (review #26788 pt 2).

    Defaut mesure : `notebook_stats` le calculait mais `compare()` ne le
    recopiait pas -- ni le JSON ni la sortie texte ne montraient la mesure
    approchee, le garde publiait une densite degradee sans le dire.
    """
    src = "y = (2,\nz = 1\n"          # parenthese ouverte -> repli
    _git(tmp_path, "init", "-q")
    _write_nb(tmp_path / "carnet.ipynb", "x = 1\n")
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "base")
    _write_nb(tmp_path / "carnet.ipynb", src)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "degrade")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows, "aucun carnet vu par le garde"
    assert rows[0]["py_degraded"] == 1, rows[0]


# ---------------------------------------------------------------------------
# Base sans noyau (kernelspec vide) : la PR qui dote le carnet ne doit pas
# lire sa dette heritee comme un apport (mesure du 04/12, PR #30478).
# ---------------------------------------------------------------------------

def _write_raw(path, nb):
    path.write_text(json.dumps(nb), encoding="utf-8")


def _kernelless(src):
    nb = _nb([src])
    nb["metadata"]["kernelspec"] = {"name": "", "display_name": ""}
    return nb


def _py_45_uncommented():
    return "\n".join(["import math"] +
                     [f"v{i} = math.sqrt({i}) + {i} * 2"
                      for i in range(44)]) + "\n"


def test_kernelless_base_measured_under_head_language(tmp_path):
    """Base sans noyau, tete identique sous noyau python3 : ALREADY_BELOW.

    Defaut mesure (04/12, PR #30478) : `kernel_language` rend None sur un
    kernelspec vide, toutes les cellules de la base tombent en
    `unknown_language_cells`, `code_lines == 0`, et la tete se lit « code
    introduit sous le seuil (base sans code) » -> RED. La PR ne touchait
    pourtant que le bloc `metadata` ; la dette, elle, etait deja la.
    """
    src = _py_45_uncommented()
    _git(tmp_path, "init", "-q")
    _write_raw(tmp_path / "carnet.ipynb", _kernelless(src))
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "base sans noyau")
    _write_nb(tmp_path / "carnet.ipynb", src)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "noyau pose")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows, "aucun carnet vu par le garde"
    row = rows[0]
    assert row["verdict"] == "ALREADY_BELOW", row
    assert row["base"]["code_lines"] >= 40, row
    assert row["base"]["density"] == 0, row
    assert row["base_measured_with"] == "python", row


def test_prose_base_without_code_stays_red(tmp_path):
    """Base de prose (aucune cellule code) : le hint ne s'applique pas.

    Le carnet introduit reellement du code ; il reste un ajout rouge, meme
    quand la tete porte un noyau. Controle negatif du correctif.
    """
    prose = {"cells": [{"cell_type": "markdown", "metadata": {},
                        "source": ["# Carnet de prose\n"]}],
             "metadata": {"kernelspec": {"name": "", "display_name": ""}},
             "nbformat": 4, "nbformat_minor": 5}
    _git(tmp_path, "init", "-q")
    _write_raw(tmp_path / "carnet.ipynb", prose)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "prose")
    _write_nb(tmp_path / "carnet.ipynb", _py_45_uncommented())
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "code ajoute")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows, "aucun carnet vu par le garde"
    assert rows[0]["verdict"] == "RED", rows[0]
    assert rows[0]["base_measured_with"] is None, rows[0]


def test_kernelless_head_is_not_judged(tmp_path):
    """Tete et base sans noyau : rien n'est mesurable, rien n'est juge.

    Le correctif ne devine pas la langue quand la tete elle-meme n'en donne
    aucune : NOT_JUDGED, jamais un rouge fonde sur une langue supposee.
    """
    src = _py_45_uncommented()
    _git(tmp_path, "init", "-q")
    _write_raw(tmp_path / "carnet.ipynb", _kernelless(src))
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "base sans noyau")
    _write_raw(tmp_path / "carnet.ipynb",
               _kernelless(src + "# un commentaire de plus\n"))
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "tete sans noyau")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows, "aucun carnet vu par le garde"
    assert rows[0]["verdict"] == "NOT_JUDGED", rows[0]
    assert rows[0]["base_measured_with"] is None, rows[0]


# ---------------------------------------------------------------------------
# #30625 (R1/R2 de la revue NanoClaw de #30503) : l'etat de la remesure se
# publie, y compris son absence.
# ---------------------------------------------------------------------------

def _polyglot_head():
    """Tete a DEUX langues : 22 lignes Python et 22 lignes C#, sans commentaire."""
    py = "\n".join(f"v{i} = {i} + 1" for i in range(22)) + "\n"
    cs = "\n".join(f"var v{i} = {i} + 1;" for i in range(22)) + "\n"
    return _nb(["#!python\n" + py, "#!csharp\n" + cs], kernel=".net-polyglot")


def test_polyglot_head_publishes_skipped_remeasure(tmp_path):
    """R1 (#30625) : base sans noyau + tete polyglotte.

    La remesure exige une tete mono-langue ; sur une tete polyglotte elle n'a
    pas lieu, et le JSON doit le DIRE (`base_remeasure.status == "skipped"`)
    au lieu de laisser lire « base sans code » -- motif faux quand la base
    porte du code. Le verdict reste RED (fail-closed), avec un motif de
    remesure impossible et jamais « code introduit ».
    """
    src = _py_45_uncommented()
    _git(tmp_path, "init", "-q")
    _write_raw(tmp_path / "carnet.ipynb", _kernelless(src))
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "base sans noyau")
    _write_raw(tmp_path / "carnet.ipynb", _polyglot_head())
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "tete polyglotte")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows, "aucun carnet vu par le garde"
    row = rows[0]
    assert row["verdict"] == "RED", row
    assert row["base_remeasure"]["status"] == "skipped", row
    assert row["base_remeasure"]["reason"] == "tete polyglotte", row
    assert row["base_remeasure"]["head_languages"] == ["csharp", "python"], row
    assert "remesure de la base impossible" in row["reason"], row
    assert "base sans code" not in row["reason"], row


def test_partially_resolved_base_publishes_partial(tmp_path):
    """R2 (#30625) : base a moitie resolue -> la mesure partielle se declare.

    Une base dont une seule cellule code porte `metadata.language` est mesuree
    sur ce sous-ensemble ; la densite de base affichee est donc PARTIELLE et
    le JSON le publie (`base_remeasure.status == "partial"`, nombre de
    cellules sans langue).
    """
    src = _py_45_uncommented()
    other = "\n".join(f"w{i} = {i} * 2" for i in range(5)) + "\n"
    base_nb = _nb([src, other])
    base_nb["metadata"]["kernelspec"] = {"name": "", "display_name": ""}
    base_nb["cells"][0]["metadata"] = {"language": "python"}
    # La seconde cellule reste sans langue : noyau vide, pas de metadata.
    head_nb = _nb([src, other])

    _git(tmp_path, "init", "-q")
    _write_raw(tmp_path / "carnet.ipynb", base_nb)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "base partiellement resolue")
    _write_raw(tmp_path / "carnet.ipynb", head_nb)
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-qm", "noyau pose")

    base = resolve_base("HEAD~1", cwd=tmp_path)
    pairs = diff_notebooks(base, "HEAD", cwd=tmp_path)
    rows = compare(base, None, pairs, cwd=tmp_path)
    assert rows, "aucun carnet vu par le garde"
    row = rows[0]
    assert row["base_remeasure"]["status"] == "partial", row
    assert row["base_remeasure"]["unknown_language_cells"] == 1, row
    assert row["base_remeasure"]["measured_languages"] == ["python"], row
    # La densite publiee ne porte que sur la cellule resolue (45 lignes),
    # alors que la tete en mesure 50 (45 + 5).
    assert row["base"]["code_lines"] == 45, row
    assert row["head"]["code_lines"] == 50, row


# ---------------------------------------------------------------------------
# L'apport de la PR : les cellules AJOUTEES sont jugees pour elles-memes.
# ---------------------------------------------------------------------------

def _nb_avec_ids(cells):
    """Carnet dont les cellules portent un id (nbformat 4.5)."""
    return {
        "cells": [
            {"cell_type": "code", "execution_count": 1, "metadata": {},
             "outputs": [], "id": cid, "source": src.splitlines(True)}
            for cid, src in cells
        ],
        "metadata": {"kernelspec": {"name": "python3",
                                    "display_name": "python3"}},
        "nbformat": 4, "nbformat_minor": 5,
    }


def _sans_commentaire(n=45):
    return "\n".join(f"w{i} = {i} * 3" for i in range(n)) + "\n"


def _avec_commentaire(n=45):
    lignes = []
    for i in range(n):
        lignes.append(f"# etape {i} : produit intermediaire")
        lignes.append(f"w{i} = {i} * 3")
    return "\n".join(lignes) + "\n"


def _propre(n=25):
    """Cellule bien commentee (~20 % de densite)."""
    lignes = []
    for i in range(n):
        lignes.append(f"# etape {i} : cumul")
        lignes.append(f"x{i} = {i}")
        lignes.append(f"y{i} = x{i} + 1")
        lignes.append(f"z{i} = y{i} * 2")
    return "\n".join(lignes) + "\n"


def test_une_cellule_ajoutee_sans_commentaire_rouge_dans_un_carnet_propre():
    """Le carnet entier reste au-dessus du seuil : seule l'APPORT peut
    rougir. Sans le jugement des cellules ajoutees, ce code passe."""
    base = _nb_avec_ids([("c0", _propre())])
    tete = _nb_avec_ids([("c0", _propre()), ("c1", _sans_commentaire())])
    apport = added_stats(base, tete)
    assert apport["code_lines"] == 45 and apport["density"] == 0
    v = verdict(notebook_stats(base), notebook_stats(tete), None, apport)
    assert v["verdict"] == "RED", v
    assert "cellules ajoutees" in v["reason"], v


def test_une_cellule_ajoutee_sans_commentaire_rouge_avec_dette_heritee():
    """La dette heritee n'etouffe plus l'apport : le verdict n'est plus
    ALREADY_BELOW (advisory) mais RED."""
    base = _nb_avec_ids([("c0", _sans_commentaire())])
    tete = _nb_avec_ids([("c0", _sans_commentaire()),
                         ("c1", _sans_commentaire())])
    v_sans = verdict(notebook_stats(base), notebook_stats(tete))
    assert v_sans["verdict"] == "ALREADY_BELOW", v_sans
    apport = added_stats(base, tete)
    v = verdict(notebook_stats(base), notebook_stats(tete), None, apport)
    assert v["verdict"] == "RED", v


def test_une_cellule_ajoutee_commentee_ne_rouge_pas():
    base = _nb_avec_ids([("c0", _sans_commentaire())])
    tete = _nb_avec_ids([("c0", _sans_commentaire()),
                         ("c1", _avec_commentaire())])
    apport = added_stats(base, tete)
    assert apport["density"] >= MIN_DENSITY
    v = verdict(notebook_stats(base), notebook_stats(tete), None, apport)
    assert v["verdict"] != "RED", v


def test_une_cellule_modifiee_n_est_pas_une_cellule_ajoutee():
    """Une cellule qui garde son id est une MODIFICATION : elle n'entre pas
    dans l'apport, et le verdict suit les regles du carnet entier."""
    base = _nb_avec_ids([("c0", _propre())])
    tete = _nb_avec_ids([("c0", _propre() + "\n# une note de plus\n")])
    assert added_cells(base, tete) == []
    assert added_stats(base, tete) is None


def test_une_cellule_ajoutee_de_moins_de_40_lignes_n_est_jugee_seule():
    """Le plancher de 40 lignes s'applique a l'APPORT : un ajout court ne
    rouge pas un carnet propre."""
    base = _nb_avec_ids([("c0", _propre())])
    tete = _nb_avec_ids([("c0", _propre()),
                         ("c1", _sans_commentaire(20))])
    apport = added_stats(base, tete)
    assert apport["code_lines"] == 20
    v = verdict(notebook_stats(base), notebook_stats(tete), None, apport)
    assert v["verdict"] != "RED", v


def test_sans_id_un_bloc_insere_est_une_cellule_ajoutee():
    """Sans id, l'alignement des sources distingue l'INSERTION d'une
    MODIFICATION : un bloc remplace n'est pas un apport."""
    base = _nb([_propre()])
    tete = _nb([_propre(), _sans_commentaire()])
    ajoutes = added_cells(base, tete)
    assert len(ajoutes) == 1
    assert "".join(ajoutes[0]["source"]).startswith("w0 = 0 * 3")
    modifie = _nb([_propre() + "\n# une note de plus\n"])
    assert added_cells(base, modifie) == []


def test_un_id_manquant_bascule_sur_l_alignement_des_sources():
    """L'id ne fait foi que s'il est UNIVERSEL.

    La base porte un id, la tete en porte un de moins : le cas existe sur
    le depot (carnets mixtes, cf #36111). Si l'id partial restait decisif,
    la cellule ajoutee sans id serait ecartee de l'apport -- et l'apport
    redevenirait invisible : le carnet rouge resterait lu comme propre.
    L'alignement des sources prend alors le relais, la cellule est rendue,
    et le verdict redevient RED.
    """
    base = _nb_avec_ids([("c0", _propre())])
    tete = {
        "cells": [
            {"cell_type": "code", "execution_count": 1, "metadata": {},
             "outputs": [], "id": "c0", "source": _propre().splitlines(True)},
            {"cell_type": "code", "execution_count": 2, "metadata": {},
             "outputs": [], "source": _sans_commentaire().splitlines(True)},
        ],
        "metadata": {"kernelspec": {"name": "python3",
                                    "display_name": "python3"}},
        "nbformat": 4, "nbformat_minor": 5,
    }
    ajoutes = added_cells(base, tete)
    assert len(ajoutes) == 1, ajoutes
    assert "".join(ajoutes[0]["source"]).startswith("w0 = 0 * 3")
    apport = added_stats(base, tete)
    assert apport["code_lines"] == 45 and apport["density"] == 0, apport
    v = verdict(notebook_stats(base), notebook_stats(tete), None, apport)
    assert v["verdict"] == "RED", v


def test_l_apport_ne_porte_que_les_cellules_ajoutees():
    """La mesure de l'apport ne doit pas compter le stock : c'est la
    difference qui rend le verdict lisible."""
    base = _nb_avec_ids([("c0", _propre())])
    tete = _nb_avec_ids([("c0", _propre()), ("c1", _avec_commentaire())])
    apport = added_stats(base, tete)
    assert apport["code_lines"] == 45
    assert notebook_stats(tete)["code_lines"] > apport["code_lines"]
