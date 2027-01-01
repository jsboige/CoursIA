"""Tests du moteur par grappes, sans réseau : un faux modèle, et une vraie exécution Python.

Chaque contrôle a son témoin négatif : une traduction abîmée d'une seule façon
doit être refusée, et le motif doit nommer la cellule.
"""
import contextlib
import copy
import io
import os
import re
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import translate_clusters as tc  # noqa: E402

NB = {"cells": [
    {"id": "t", "cell_type": "markdown", "source": "## Exemple guide 1 : les notes\n\nVoir [Atelier](a.ipynb).", "metadata": {}},
    {"id": "c", "cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [], "source":
        "# Exemple guide 1 : afficher\nnotes = {'Zoe': 9.5}\nprint(f\"{'Eleve':<8} {'Note':<6}\")\n"
        "for nom, n in notes.items():\n    print(f\"{nom:<8} {n} sur 10\")\n"},
    {"id": "l", "cell_type": "markdown", "source": "La colonne `Note` montre 9.5 pour `Zoe`.", "metadata": {}},
]}
GOOD = {
    "t": {"source": "## Guided example 1: the grades\n\nSee [Workshop](a.ipynb)."},
    "c": {"source": "# Guided example 1: display\nnotes = {'Zoe': 9.5}\nprint(f\"{'Student':<8} {'Grade':<6}\")\n"
                    "for nom, n in notes.items():\n    print(f\"{nom:<8} {n} out of 10\")\n",
          "expected_output": "Student  Grade \nZoe      9.5 out of 10\n"},
    "l": {"source": "The `Grade` column shows 9.5 for `Zoe`."},
}
GLOSSARY = {"Exemple guide": "Guided example"}


def run(nb: dict) -> dict:
    """Exécute les cellules à la suite, sorties comprises, comme un noyau."""
    nb, scope = copy.deepcopy(nb), {}
    for cell in nb["cells"]:
        if cell["cell_type"] == "code":
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                exec(tc.text_of(cell), scope)
            cell["outputs"] = [{"output_type": "stream", "name": "stdout", "text": out.getvalue()}]
    return nb


class Fake:
    """Modèle factice : rend ``answers`` dans l'ordre, et la relecture ``french``."""

    def __init__(self, *answers: dict, french: dict | None = None) -> None:
        self.answers, self.french, self.asked = list(answers), french or {}, []

    def seed(self, texts):
        return dict(GLOSSARY)

    def review(self, texts):
        return {t: to for t, to in self.french.items() if t in texts}

    def cluster(self, payload, previous, problems, solved):
        self.asked.append((problems, solved))
        answer = self.answers.pop(0) if len(self.answers) > 1 else self.answers[0]
        return {"cells": [{"id": i, **row} for i, row in answer.items()], "glossary": []}


def go(*answers: dict, retries: int = 0, **kw):
    model = Fake(*answers, **kw)
    return tc.translate(NB, model, run, retries, log=lambda *_: None), model


def broken(cell: str, old: str, new: str, field: str = "source") -> dict:
    """La bonne réponse, abîmée en un seul endroit."""
    answer = copy.deepcopy(GOOD)
    assert old in answer[cell][field]
    answer[cell][field] = answer[cell][field].replace(old, new, 1)
    return answer


def test_une_traduction_coherente_passe_et_ses_sorties_viennent_de_l_execution():
    (result, found, _), _ = go(GOOD)
    assert found == {}
    assert tc.output_of(result["cells"][1]).splitlines() == ["Student  Grade ", "Zoe      9.5 out of 10"]


@pytest.mark.parametrize("cell, old, new, motif", [
    ("c", "9.5", "9.0", "only comments and strings may differ"),
    ("c", "'Zoe'", "'Chloe'", "must stay unchanged"),
    ("c", "out of 10", "out of 20", "numbers changed in a string"),
    ("c", "'Grade'", "'Grade obtained'", "wider than its column"),
    ("c", "# Guided example 1: display\n", "", "comments: 1 expected, 0 received"),
    ("c", "Guided example", "Worked example", "the shared term for 'Exemple guide'"),
    ("t", "Guided example", "Worked example", "the shared term for 'Exemple guide'"),
    ("t", "a.ipynb", "b.ipynb", "link targets changed"),
    ("t", "## ", "", "headings: count changed"),
    ("l", "`Grade`", "`Mark`", "the reading quotes `Mark`"),
    ("l", "9.5", "9.0", "numbers changed"),
    ("l", "The `Grade` column shows", "«The» `Grade` column shows", "French quotation marks"),
    ("l", "The `Grade` column shows", "La `Grade` montre dans une colonne", "French left"),
])
def test_un_seul_ecart_fait_refuser_le_carnet(cell, old, new, motif):
    (result, found, _), _ = go(broken(cell, old, new))
    assert result is None
    assert any(motif in p for p in found[cell]), found


def test_une_cellule_absente_fait_refuser_sans_executer():
    answer = {k: v for k, v in GOOD.items() if k != "l"}
    (result, found, _), _ = go(answer)
    assert result is None and found["l"] == ["missing cell"]


def test_une_sortie_annoncee_differente_de_la_sortie_reelle_est_signalee():
    (result, found, _), _ = go(broken("c", "Grade", "Mark", "expected_output"))
    assert result is None
    assert any("expected output and real output differ" in p for p in found["c"])


def test_la_relecture_attrape_un_mot_isole_reste_en_francais():
    (result, found, _), _ = go(broken("c", "'Student'", "'Eleve'"), french={"Eleve": "Student"})
    assert result is None
    assert any("French left: 'Eleve'" in p for p in found["c"])


def test_une_correction_ne_touche_que_les_cellules_en_defaut():
    """La seconde réponse répare `l` et abîme `t` : `t`, déjà acquise, garde sa version."""
    fixed = broken("t", "the grades", "les notes")
    (result, found, answer), model = go(broken("l", "`Grade`", "`Mark`"), fixed, retries=1)
    assert found == {} and result is not None
    assert answer["t"] == GOOD["t"] and answer["l"] == GOOD["l"]
    assert any("`Mark`" in p for p in model.asked[1][0])


def test_un_texte_maintenu_deux_fois_est_garde_et_annonce():
    lines: list[str] = []
    model = Fake(GOOD, french={"Student": "Pupil"})
    result, found, _ = tc.translate(NB, model, run, 3, log=lines.append)
    assert result is not None and found == {}
    assert len(model.asked) == 1 + tc.REFUSALS
    assert any("Student" in x for x in lines if x.startswith("[à relire]"))


def test_une_valeur_lue_dans_les_donnees_ne_se_traduit_pas():
    known: dict = {}
    cells, answer = NB["cells"], GOOD
    review = lambda texts: {"Student": "Pupil"}  # noqa: E731
    assert tc.untranslated(cells, answer, known, review, data={"Student"}) == {}
    assert "c" in tc.untranslated(cells, answer, {}, review, data=set())


def test_le_glossaire_est_corrige_par_la_sortie_reelle():
    """`Comedie` vient d'un fichier : la lecture ne doit pas écrire `Comedy`."""
    def cell(i, kind, src, out=""):
        return {"id": i, "cell_type": kind, "source": src, "outputs": [{"output_type": "stream", "text": out}]}
    fr = [cell("c", "code", "print(df)", "Comedie 3"), cell("l", "markdown", "Le genre Comedie domine.")]
    to = [cell("c", "code", "print(df)", "Comedie 3"), cell("l", "markdown", "The Comedy genre leads.")]
    glossary = {"Comedie": "Comedy"}
    found = tc.glossary_problems(fr, to, glossary)
    assert list(found) == ["l"] and glossary == {"Comedie": "Comedie"}


def test_un_texte_imprime_par_le_code_n_est_pas_pris_pour_une_donnee():
    """Un libellé oublié en français ne doit pas ramener le glossaire au français."""
    cell = {"id": "c", "cell_type": "code", "source": "print('3 lignes')", "outputs": [{"output_type": "stream", "text": "3 lignes"}]}
    glossary = {"lignes": "lines"}
    assert tc.glossary_problems([cell], [cell], glossary) == {} and glossary == {"lignes": "lines"}


def test_un_code_et_sa_lecture_restent_dans_la_meme_grappe(monkeypatch):
    monkeypatch.setattr(tc, "CLUSTER_CHARS", 1)
    groups = tc.build_clusters(NB["cells"])
    assert sorted(i for g in groups for i in g) == [0, 1, 2]
    assert any({1, 2} <= set(g) for g in groups)


def test_un_carnet_a_commande_magique_est_hors_perimetre(tmp_path, monkeypatch, capsys):
    nb = {"cells": [{"id": "m", "cell_type": "code", "source": "%pip install x", "metadata": {}, "outputs": []}]}
    path = tmp_path / "x.ipynb"
    path.write_text(tc.json.dumps(nb), encoding="utf-8")
    monkeypatch.setattr(tc.ap, "anthropic_key", lambda: "factice")
    code = tc.main(["--notebook", str(path), "--out", str(tmp_path / "o.ipynb"), "--max-cost-usd", "0",
                    "--spend-file", str(tmp_path / "s.json")])
    assert code == 3 and "['m']" in capsys.readouterr().err
    assert not (tmp_path / "o.ipynb").exists()


def test_le_plafond_de_depense_arrete_avant_l_appel(tmp_path, monkeypatch):
    def appel(*_a, **_k):
        raise AssertionError("aucun appel ne doit partir")
    monkeypatch.setattr(tc.ap, "_request", appel)
    model = tc.Model("en", tc.ap.DEFAULT_MODEL, "factice", 0.0, str(tmp_path / "s.json"))
    with pytest.raises(SystemExit, match="plafond"):
        model.seed(["Notes"])


def test_aucune_sortie_du_carnet_francais_ne_survit_a_l_assemblage():
    nb = run(NB)
    assert re.search("sur 10", tc.output_of(nb["cells"][1]))
    assert all(not c.get("outputs") for c in tc.assemble(nb, GOOD)["cells"])
