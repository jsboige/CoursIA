"""Tests du moteur par grappes, sans réseau : un faux modèle, et une vraie exécution Python.

Chaque contrôle a son témoin négatif : une traduction abîmée d'une seule façon
doit être refusée, et le motif doit nommer la cellule.
"""
import contextlib
import copy
import io
import json
import os
import re
import sys
from collections import Counter

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import cluster_french as cf  # noqa: E402
import cluster_numbers as cn  # noqa: E402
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


def test_un_carnet_sans_identifiant_de_cellule_est_hors_perimetre(tmp_path, monkeypatch, capsys):
    nb = {"cells": [{"cell_type": "code", "source": "print(1)", "metadata": {}, "outputs": []}]}
    path = tmp_path / "x.ipynb"
    path.write_text(tc.json.dumps(nb), encoding="utf-8")
    monkeypatch.setattr(tc.ap, "anthropic_key", lambda: "factice")
    monkeypatch.setattr(tc, "execute", lambda *a: (_ for _ in ()).throw(AssertionError("aucune exécution attendue")))
    code = tc.main(["--notebook", str(path), "--out", str(tmp_path / "o.ipynb"), "--max-cost-usd", "0",
                    "--spend-file", str(tmp_path / "s.json")])
    assert code == 3 and "identifiant de cellule" in capsys.readouterr().err


@pytest.mark.parametrize("change, attendu", [
    (None, "A JOUR"),
    (("source", "# autre texte"), "nouvelle traduction"),
    (("outputs", [{"output_type": "stream", "name": "stdout", "text": "total : 99\n"}]), "nouvelle traduction"),
    (("outputs", [{"output_type": "stream", "name": "stdout", "text": "total : 12 en 9.1 ms\n"}]), "A JOUR"),
])
def test_une_traduction_se_refait_seulement_si_le_francais_a_change(tmp_path, monkeypatch, capsys, change, attendu):
    """L'empreinte suit le texte et les sorties, pas une durée."""
    cell = {"cell_type": "code", "id": "c", "metadata": {}, "execution_count": 1, "source": "print(t)",
            "outputs": [{"output_type": "stream", "name": "stdout", "text": "total : 12 en 3.4 ms\n"}]}
    nb = {"cells": [cell], "metadata": {"coursia": {"id": "nb-0123456789"}}, "nbformat": 4, "nbformat_minor": 5}
    path, out = tmp_path / "n.ipynb", tmp_path / "o.ipynb"
    monkeypatch.setattr(tc.ap, "anthropic_key", lambda: "factice")
    monkeypatch.setattr(tc, "execute", lambda nb, *a: nb)
    monkeypatch.setattr(tc, "translate", lambda nb, *a, **k: (copy.deepcopy(nb), {}, {}))
    args = ["--notebook", str(path), "--out", str(out), "--max-cost-usd", "0", "--spend-file", str(tmp_path / "s.json")]
    path.write_text(json.dumps(nb), encoding="utf-8")
    assert tc.main(args) == 0 and "ADMIS" in capsys.readouterr().out
    assert json.loads(out.read_text(encoding="utf-8"))["metadata"]["coursia"]["id"] == "nb-0123456789"
    if change:
        cell[change[0]] = change[1]
    path.write_text(json.dumps(nb), encoding="utf-8")
    assert tc.main(args) == 0
    assert ("A JOUR" in capsys.readouterr().out) == (attendu == "A JOUR")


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


def test_un_mot_affiche_par_une_condition_se_traduit_mais_pas_celui_d_un_test():
    """`print(f"{'OUI' if ok else 'NON'}")` s'adresse au lecteur ; `mode == 'OUI'` est une valeur de code."""
    shown = "print(f\"{x} | {'OUI' if x else 'NON'}\")\nprint('OUI' if x else 'NON')"
    assert tc.code_problems(shown, shown.replace("OUI", "YES").replace("NON", "NO"), {}) == []
    tested = "if mode == 'OUI':\n    print(f\"{f('NON') if x else 1}\")"
    found = tc.code_problems(tested, tested.replace("OUI", "YES").replace("NON", "NO"), {})
    assert [p[-5:] for p in found] == ["'OUI'", "'NON'"]


def test_une_citation_fausse_recoit_la_ligne_reellement_imprimee():
    """La lecture cite une ligne imprimée : le refus donne la ligne du carnet traduit, pas seulement l'écart."""
    def cell(i, kind, src, out=""):
        return {"id": i, "cell_type": kind, "source": src, "outputs": [{"output_type": "stream", "text": out}]}
    fr = [cell("c", "code", "f()", "99 au total\n"), cell("l", "markdown", "On lit `99 au total`.")]
    to = [cell("c", "code", "f()", "99 in total\n"), cell("l", "markdown", "It prints `99 overall`.")]
    found = tc.execution_problems(fr, to, {"c": {"expected_output": "99 in total"}})
    assert list(found) == ["l"] and "now reads `99 in total`" in found["l"][0]


def test_un_terme_partage_peut_recevoir_un_mot_de_plus():
    cells = [{"id": "t", "cell_type": "markdown", "source": "## Seuil exact de bruit"}]
    glossary = {"Seuil exact": "Exact threshold"}
    assert tc.static_problems(cells, {"t": {"source": "## Exact noise threshold"}}, glossary) == {}
    assert "t" in tc.static_problems(cells, {"t": {"source": "## Exact noise limit"}}, glossary)


def test_un_terme_partage_s_accorde_dans_la_phrase():
    """Terme « Tie » : « ties » et « tied » conviennent, un autre mot non ; deux casses ne comptent qu'une fois."""
    cells = [{"id": "t", "cell_type": "markdown", "source": "## Les gains ex æquo"}]
    glossary = {"Ex æquo": "Tie", "ex æquo": "tie"}
    for good in ("## Tied payoffs", "## The ties"):
        assert tc.static_problems(cells, {"t": {"source": good}}, glossary) == {}
    assert len(tc.static_problems(cells, {"t": {"source": "## Equal payoffs"}}, glossary)["t"]) == 1


def test_un_commentaire_peut_changer_de_nombre_de_lignes_mais_pas_disparaitre():
    fr = "# Une question\n# sur deux lignes\nx = 1  # en marge\n\n# Autre\ny = 2"
    assert tc.code_problems(fr, fr.replace("question\n# sur deux lignes", "question on one line"), {}) == []
    for gone in ("  # en marge", "# Autre\n"):
        assert "comments: 3 expected, 2 received" in tc.code_problems(fr, fr.replace(gone, ""), {})[0]


def test_une_sortie_non_annoncee_est_demandee_avec_ce_que_le_code_imprime():
    def cell(out):
        return {"id": "c", "cell_type": "code", "source": "f()", "outputs": [{"output_type": "stream", "text": out}]}
    found = tc.execution_problems([cell("3 notes\n")], [cell("3 grades\n")], {"c": {"source": "f()"}})
    assert "expected_output is missing" in found["c"][0] and "3 grades" in found["c"][0]


def test_la_virgule_decimale_des_formules_devient_un_point_hors_du_code():
    nb = {"cells": [{"cell_type": "markdown", "source": ["$x = 0{,}5$, $\\{1{,}2\\}$, $[2,100]$"]},
                    {"cell_type": "code", "source": ["print('0{,}5')"]}]}
    out = tc.point_decimals(nb)["cells"]
    assert tc.text_of(out[0]) == "$x = 0.5$, $\\{1.2\\}$, $[2,100]$"
    assert tc.text_of(out[1]) == "print('0{,}5')"


def test_un_mot_borde_d_espaces_se_traduit_mais_pas_une_cle():
    """`x + ' garde ' + y` compose une phrase affichée ; `d['garde']` est une clé."""
    src = "texte = x + ' garde ' + d['garde']"
    assert tc.code_problems(src, src.replace("' garde '", "' keeps '"), {}) == []
    assert "must stay unchanged" in tc.code_problems(src, src.replace("['garde']", "['keeps']"), {})[0]


def test_un_meme_mot_peut_etre_une_cle_et_un_libelle():
    src = "v = d['toujours']\nprint('toujours')"
    assert tc.code_problems(src, src.replace("print('toujours')", "print('always')"), {}) == []
    twice = "print('toujours')\nprint('toujours')"
    found = tc.code_problems(twice, "print('always')\nprint('ever')", {})
    assert "one text, several translations" in found[0]


def test_un_terme_partage_se_reconnait_dans_un_mot_compose():
    cells = [{"id": "t", "cell_type": "markdown", "source": "## Une loi a queue lourde"}]
    glossary = {"Queue lourde": "Heavy tail"}
    assert tc.static_problems(cells, {"t": {"source": "## A heavy-tailed distribution"}}, glossary) == {}
    assert "t" in tc.static_problems(cells, {"t": {"source": "## A fat-tailed distribution"}}, glossary)


def test_un_nombre_colle_a_un_mot_peut_s_en_detacher():
    assert tc.markdown_problems("Les lignes concernent l'agent1.", "Rows concern agent 1.") == []
    assert tc.markdown_problems("Les lignes concernent l'agent1.", "Rows concern agent 2.")


def test_une_phrase_anglaise_peut_citer_un_texte_francais():
    quote = "counted \"en jours d'ouverture de l'entreprise\", pour une ou des parties"
    assert tc.french_left("The period is " + quote + ", and this is the object of the search") == []
    assert tc.french_left("La periode est " + quote)


def test_une_citation_en_trop_est_nommee_sans_decaler_les_autres():
    def cell(i, kind, src, out=""):
        return {"id": i, "cell_type": kind, "source": src, "outputs": [{"output_type": "stream", "text": out}]}
    fr = [cell("c", "code", "f()", "Note 9\n"), cell("l", "markdown", "On lit `Note` puis `9`.")]
    to = [cell("c", "code", "f()", "Grade 9\n"), cell("l", "markdown", "In `f`, read `Grade` then `9`.")]
    assert tc.execution_problems(fr, to, {"c": {"expected_output": "Grade 9"}}) == {}
    assert "['Grade', 'f']" in tc.markdown_problems(tc.text_of(fr[1]), tc.text_of(to[1]))[0]


@pytest.mark.parametrize("got", [{"cells": ["t"], "glossary": "x"}, {"cells": "texte"}, {}])
def test_une_reponse_mal_formee_est_redemandee(got):
    model = Fake(GOOD)
    good, calls = model.cluster, []

    def cluster(*args):
        calls.append(args)
        return got if len(calls) == 1 else good(*args)
    model.cluster = cluster
    result, found, _ = tc.translate(NB, model, run, 1, log=lambda *_: None)
    assert result is not None and found == {} and len(calls) == 2


CORPUS = {"cells": [
    {"id": "c", "cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [], "source":
        "docs = ['le but est marque', 'les taux sont fixes']\nprint('mots distincts :', len({m for d in docs for m in d.split()}))"},
    {"id": "l", "cell_type": "markdown", "source": "Le corpus compte 8 mots.", "metadata": {}},
]}


def test_un_corpus_sur_lequel_le_code_calcule_reste_en_francais():
    """La traduction du corpus change le compte : le refus nomme ces textes, et eux seuls sont remis en français."""
    words_ = {"l": {"source": "The corpus has 8 words."}}
    label = CORPUS["cells"][0]["source"].replace("mots distincts :", "distinct words:")
    bad = {"c": {"source": label.replace("le but est marque", "the goal is scored").replace("les taux sont fixes", "the rates are set"),
                 "expected_output": "distinct words: 8"}, **words_}
    good = {"c": {"source": label, "expected_output": "distinct words: 8"}, **words_}
    model, lines = Fake(bad, good), []
    model.seed = lambda texts: {}
    result, found, _ = tc.translate(CORPUS, model, run, 1, log=lines.append)
    assert found == {} and tc.output_of(result["cells"][0]) == "distinct words: 8"
    asked = model.asked[1][0]
    assert sum("keep it in French" in p for p in asked) == 2 and not any("keep it in French" in p and "mots distincts" in p for p in asked)
    assert any("le but est marque" in x for x in lines if x.startswith("[à relire]"))


def test_un_code_abime_ne_fait_pas_geler_ses_textes():
    """Le nombre change parce que la logique change : aucun texte n'est à garder en français."""
    fr = run(CORPUS)["cells"]
    to = copy.deepcopy(CORPUS)
    to["cells"][0]["source"] = to["cells"][0]["source"].replace("le but est", "the goal is").replace("len(", "1 + len(")
    assert tc.computed_texts(fr, run(to)["cells"]) == set()


def test_un_nom_range_dans_une_liste_se_traduit_mais_pas_une_colonne():
    """`("Log-normale", gen)` nomme une loi ; `df[["Genre"]]` ou un nom comparé ailleurs restent."""
    src = "lois = [('Log-normale', 1)]"
    assert tc.code_problems(src, src.replace("Log-normale", "Log-normal"), {}) == []
    for src in ("df[['Genre']]", "noms = ['Genre']\nx = nom == 'Genre'", "modes = ['lineaire']"):
        word = "lineaire" if "lineaire" in src else "Genre"
        assert "must stay unchanged" in tc.code_problems(src, src.replace(word, "Kind"), {})[0]


@pytest.mark.parametrize("fr, to, gaps", [
    ("les vecteurs de Zn privés de 0", "the nonzero vectors of Zn", []),
    ("les deux champs", "the 2 fields", []),
    ("les vecteurs de Zn privés de 0", "the vectors of Zn", ["0"]),
    ("un écart de 0,06", "a gap of 0.07", ["0.06", "0.07"]),
    ("12 cas", "twelve cases", ["12"]),
])
def test_un_petit_nombre_peut_s_ecrire_en_lettres(fr, to, gaps):
    lost, added = cn.number_gaps(fr, to)
    assert lost + added == gaps


def test_une_citation_repetee_passe_mais_pas_une_citation_inventee():
    fr = "L'homme `m` préfère `w1`. Le motif remplacement reste."
    assert tc.markdown_problems(fr, "Man `m` prefers `w1`; `m` is the man. The reason `remplacement` stays.") == []
    assert "code spans" in tc.markdown_problems(fr, "Man `m` prefers `w1`, not `w2`. The reason stays.")[0]
    assert "code spans" in tc.markdown_problems(fr, "Man m prefers `w1`. The reason stays.")[0]


def test_une_reference_garde_le_titre_de_l_ouvrage():
    titre = "**Mariages stables dans les graphes, avec des exercices**"
    assert tc.french_left(f"- Knuth, D.E. (1976). {titre}. Montreal.") == []
    assert tc.french_left(f"- {titre}") != []
    assert tc.french_left(f"- Knuth, D.E. (1976). {titre}. Une étude avec des exemples pour les débutants") != []


def test_une_cellule_qui_n_imprime_rien_n_a_rien_a_annoncer():
    nb = {"cells": [{"id": "c", "cell_type": "code", "metadata": {}, "outputs": [],
                     "source": "def f():\n    print('Exercice 1 a completer')\n"}]}
    got = {"c": {"source": "def f():\n    print('Exercise 1 to complete')\n", "expected_output": "Exercise 1 to complete"}}
    assert tc.execution_problems(run(nb)["cells"], run(tc.assemble(nb, got))["cells"], got) == {}


def test_un_texte_laisse_en_francais_ne_fixe_pas_la_traduction_des_suivants():
    pairs: dict = {}
    assert tc.code_problems("print('Mauvaise reponse')", "print('Mauvaise reponse')", pairs) == []
    assert tc.code_problems("print('Mauvaise reponse')", "print('Wrong answer')", pairs) == []
    assert "several translations" in tc.code_problems("print('Mauvaise reponse')", "print('Mauvaise reponse')", pairs)[0]


def test_un_texte_que_le_code_calcule_n_est_plus_reclame_en_anglais():
    """La relecture a d'abord réclamé le corpus en anglais ; une fois ses textes reconnus, elle se tait."""
    label = CORPUS["cells"][0]["source"].replace("mots distincts :", "distinct words:")
    lus = {"le but est marque": "the goal is scored", "les taux sont fixes": "the rates are set"}
    anglais = label
    for fr, to in lus.items():
        anglais = anglais.replace(fr, to)
    reponses = [{"c": {"source": s, "expected_output": "distinct words: 8"}, "l": {"source": "The corpus has 8 words."}}
                for s in (label, anglais, label)]
    model = Fake(*reponses, french=lus)
    model.seed = lambda texts: {}
    assert tc.translate(CORPUS, model, run, 2, log=lambda *_: None)[1] == {}


def cell(i: str, kind: str, src: str, out: str = "") -> dict:
    return {"id": i, "cell_type": kind, "source": src, "outputs": [{"output_type": "stream", "text": out}]}


@pytest.mark.parametrize("fr, to, juste", [
    ("7 794 théorèmes, 88 555 587 pas", "7,794 theorems, 88,555,587 steps", True),
    ("7 794 théorèmes", "7,795 theorems", False),
    ("un écart de 0,125", "a gap of 0.125", True),
    ("un écart de 0,125", "a gap of 0125", False),
    ("moyenne classe1, 3 premières", "class 1 mean, first 3", True),
    ("moyenne classe1, 3 premières", "class 2 mean, first 3", False),
    (r"un écart de $1{,}4$", "a gap of $1.4$", True),
    (r"un écart de $1{,}4$", "a gap of $1.5$", False),
    ("un prix de 1071,51", "a price of 1,071.51", True),
    ("un prix de 1071,51", "a price of 1,071.52", False),
    ("4 683² paires", "4,683² pairs", True),
    (r"$12\,500$ pas", "$12,500$ steps", True),
    ("2,070 389 bits", "2.070389 bits", True),
    ("2,070 389 bits", "2.070 389 bits", True),
    ("2,07 bits", "2.070389 bits", False),
    ("valent0,1,1,2", "are 0, 1, 1, 2", True),
    ("valent 0,1,1,2", "are 0, 1, 1, 3", False),
    ("un IC95 par profil", "a 95% CI per profile", True),
    ("la v2 adapte", "version 2 adapts", True),
    ("PONT prof.2", "BRIDGE depth 2", True),
])
def test_milliers_decimales_et_chiffres_colles(fr, to, juste):
    assert (not any(cn.number_diff(fr, to))) is juste


@pytest.mark.parametrize("fr, to, gaps", [
    ("les années 90", "the 1990s", ([], [])),
    ("les années 1940-50", "the 1940s and 1950s", ([], [])),
    ("les années 80", "the 1990s", (["80"], ["1990"])),
    ("Bhaskara II, XIIe siècle", "Bhaskara II, 12th century", ([], [])),
    ("Bhaskara II, XIe siècle", "Bhaskara II, 12th century", ([], ["12"])),
    ("une enchère d'ordre 2", "a second-price auction", ([], [])),
    ("## Le quantile\n\nÀ 90 %, rien.", "## The 90% quantile\n\nAt 90%, nothing.", ([], [])),
    ("de 5 à 3, puis 5", "from 5 to 3, then 3", (["5"], ["3"])),
    ("un cas : 1 sur 12", "one case: 12 out of 12", ([], ["12"])),  # le 1 s'écrit ailleurs, le 12 n'est pas une répétition
])
def test_dates_ordres_et_repetitions(fr, to, gaps):
    assert cn.number_gaps(fr, to) == gaps


def test_un_ordre_s_ecrit_en_lettres_dans_une_ligne_imprimee():
    assert not cn.string_gaps("moments d'ordre 2 : ", "second-order moments: ")
    assert cn.string_gaps("moments d'ordre 2 : ", "moments: ")
    assert cn.string_gaps("ordre 2, puis 2 pas", "second order, then steps")  # un seul « second » pour deux 2
    assert cn.string_gaps("un pas", "1 step")  # « un » est partout : il ne justifie rien ici


def test_un_texte_passe_de_l_autre_cote_d_une_valeur():
    fr = "print(f'signal de {f0} Hz')\nprint(f'{nom} : {lot}')\nprint(f'{n} sur 10')"
    to = "print(f'{f0} Hz signal')\nprint(f'{nom}: {lot}')\nprint(f'out of 10: {n}')"
    assert tc.code_problems(fr, to, {}) == []
    assert "numbers changed" in tc.code_problems(fr, to.replace("of 10", "of 20"), {})[0]
    assert "structure changed" in tc.code_problems(fr, to.replace("{f0} Hz", "Hz"), {})[0]


def test_une_structure_modifiee_nomme_la_ligne_et_le_nom_change():
    found = tc.code_problems("ecart = 1\nprint('écart', ecart)", "gap = 1\nprint('gap', gap)", {})
    assert len(found) == 1 and "-ecart = 1" in found[0] and "+gap = 1" in found[0]


def test_la_largeur_d_un_format_sans_alignement_varie_mais_pas_celle_d_un_texte():
    fr = "print(f'{x:14.4g} {n:4d}')\ny = '14.4g'"
    assert tc.code_problems(fr, fr.replace("{x:14", "{x:18").replace(":4d", ":6d"), {}) == []
    assert "numbers changed" in tc.code_problems(fr, fr.replace("4g}", "3g}"), {})[0]
    assert "numbers changed" in tc.code_problems(fr, fr.replace("'14.4g'", "'18.4g'"), {})[0]


def cites(texte: str, lu: str, code: str = "print('Que dire ?')\ngamma = 0\n", to: str = "print('What to say?')\ngamma = 0\n"):
    """Écarts d'une lecture qui cite du code, après un code et sa traduction."""
    nb = {"cells": [cell("c", "code", code), cell("l", "markdown", texte)]}
    got = {"c": {"source": to, "expected_output": "What to say?"}, "l": {"source": lu}}
    return tc.execution_problems(run(nb)["cells"], run(tc.assemble(nb, got))["cells"], got).get("l", [])


def test_une_citation_se_cherche_en_mot_entier():
    assert cites("Ici `q` compte.", "Here `q` counts.") == []  # « q » n'est pas cité par « Que »
    assert "`Que`" in cites("`Que` ouvre la phrase.", "`Que` opens the sentence.")[0]


def test_une_citation_montre_le_commentaire_traduit():
    found = cites("Suivre `# Indice`.", "Follow `# Indice`.", "# Indice : partir de 0\nx = 0\n", "# Hint: start from 0\nx = 0\n")
    assert "now reads `Hint: start from 0`" in found[0]


def test_un_nom_du_code_cite_finit_par_etre_accepte():
    """`gamma=0` est un argument du code, même si la figure imprime « gamma = 0 » autrement."""
    found = cites("`gamma=0` coupe tout.", "`gamma=0` cuts everything.", "print('gamma=0')\ngamma = 0\n", "print('zero gamma')\ngamma = 0\n")
    assert found[0].startswith(tc.QUOTED)
    kept: Counter = Counter()
    assert [bool(tc.settle({"l": found}, kept)) for _ in range(tc.REFUSALS + 1)] == [True] * tc.REFUSALS + [False]


def test_une_relecture_a_l_envers_est_ignoree():
    """La relecture a rendu le français de textes déjà traduits : ce n'est pas un écart."""
    cells = [cell("t", "markdown", "## Objectifs\n\n## Regime reel\n\n## La moyenne")]
    answer = {"t": {"source": "## Learning goals\n\n## Real regime\n\n## La moyenne"}}
    lus = {"Learning goals": "Objectifs d'étude", "Real regime": "Regime reel", "La moyenne": "The mean"}
    found = tc.untranslated(cells, answer, {}, lambda textes: {t: lus[t] for t in textes})
    assert len(found["t"]) == 1 and "'La moyenne'" in found["t"][0]


def test_une_grappe_sans_reponse_est_coupee_en_deux():
    cells = [cell("t1", "markdown", "a"), cell("c1", "code", "x = 1"), cell("l1", "markdown", "b"),
             cell("c2", "code", "y = 2"), cell("l2", "markdown", "c")]
    assert tc.halves([0, 1, 2, 3, 4], cells, {}) == [[0, 1, 2], [3, 4]]
    assert tc.halves([0, 1, 2, 3, 4], cells, {"c1": {}}) == [[0, 1, 2, 3, 4]]
    assert tc.halves([3, 4], cells, {}) == [[3, 4]]


def test_une_sortie_dont_les_lignes_changent_d_ordre_est_refusee():
    """Traduire une clé peut changer un tri : les mêmes nombres, mais plus sur les mêmes lignes."""
    assert not tc.prints_other_numbers("note 3 sur 10\nb 5", "out of 10: 3\nb 5")
    assert tc.prints_other_numbers("note 3 sur 10\nb 5", "b 5\nout of 10: 3")


def test_un_texte_coupe_par_une_addition_se_traduit_d_un_bloc():
    fr = "print('à compléter par l' + 'étudiant')\nx = a + 'b c'"
    assert tc.code_problems(fr, "print('left to the student')\nx = a + 'b c'", {}) == []
    assert "structure changed" in tc.code_problems(fr, "print('left to the student')\nx = 'b c'", {})[0]


def test_une_colonne_s_elargit_avec_son_libelle_mais_garde_ses_decimales():
    fr = "print(f\"{'couloir':>7}\")\nprint(f'{x:>7.2f} {y:>7}')"
    assert tc.code_problems(fr, fr.replace("couloir", "corridor").replace(":>7}", ":>8}"), {}) == []
    assert "numbers changed" in tc.code_problems(fr, fr.replace(".2f", ".3f"), {})[0]


def test_une_colonne_de_milliers_ou_de_pourcentages_s_elargit_aussi():
    fr = "print(f'{x:>14,} {y:<12.2%}')"
    assert tc.code_problems(fr, "print(f'{x:>16,} {y:<14.2%}')", {}) == []
    assert "numbers changed" in tc.code_problems(fr, fr.replace(".2%", ".1%"), {})[0]


def test_un_filet_suit_la_largeur_du_tableau_mais_pas_un_texte_repete():
    fr = "print('-' * 58)\nprint('a' * 3)"
    assert tc.code_problems(fr, fr.replace("58", "64"), {}) == []
    assert tc.code_problems(fr, fr.replace("'a' * 3", "'a' * 4"), {})


def test_une_sortie_annoncee_nulle_vaut_une_sortie_manquante():
    def cell(out):
        return {"id": "c", "cell_type": "code", "source": "f()", "outputs": [{"output_type": "stream", "text": out}]}
    found = tc.execution_problems([cell("3 notes\n")], [cell("3 grades\n")],
                                  {"c": {"source": "f()", "expected_output": None}})
    assert "expected_output" in found["c"][0] and "3 grades" in found["c"][0]


def _printed(out, prose="", cid="c"):
    flows = [{"output_type": "stream", "name": "stdout", "text": t} for t in ([out] if isinstance(out, str) else out)]
    return [{"id": cid, "cell_type": "code", "source": "f()", "outputs": flows},
            {"id": "m", "cell_type": "markdown", "source": prose}]


@pytest.mark.parametrize("before, after", [
    ("numpy 2.4.6 | graine 7", "numpy 2.5.3 | graine 7"),
    ("NetworkX version: 3.6.1", "NetworkX version: 3.7"),
    ("Résolu: True en 2.15 ms", "Résolu: True en 2.81 ms"),
    ("Date du calcul : 2026-11-20", "Date du calcul : 2027-01-02"),
    ("{'elapsed_seconds': 3.99e-06, 'n': 6}", "{'elapsed_seconds': 2.29e-06, 'n': 6}"),
    ("écart max = 6.1e-16", "écart max = 4.4e-16"),
    (["écart = ", "0.0046\n"], "écart = 0.0046\n"),
    ("écrit : a/b.json", "écrit : a\\b.json"),
])
def test_une_duree_ou_une_version_qui_bouge_n_ecarte_pas_le_carnet(before, after):
    assert tc.drifted(_printed(before), _printed(after)) == {}


def test_un_resultat_qui_bouge_ecarte_le_carnet():
    assert "c" in tc.drifted(_printed("3 problèmes en 2 ms"), _printed("2 problèmes en 2 ms"))
    assert "c" in tc.drifted(_printed("gain 0.945"), _printed("gain 0.846"))
    assert "c" in tc.drifted(_printed("p = 1.2e-12"), _printed("p = 1.3e-12"))


def test_une_duree_citee_par_la_prose_ecarte_le_carnet():
    prose = "La recherche a pris 2.15 ms."
    assert "2.15 ms" in tc.drifted(_printed("en 2.15 ms", prose), _printed("en 2.81 ms", prose))["c"][0]
    assert tc.drifted(_printed("en 2.15 ms", prose), _printed("en 2.15 ms", prose)) == {}


def test_un_repli_imprime_se_traduit():
    src = "print(f\"{', '.join(noms) or 'AUCUN'}\")"
    assert tc.code_problems(src, src.replace("AUCUN", "NONE"), {}) == []


def test_un_nom_de_carnet_ne_se_traduit_pas():
    fr = "# Metajeux-03 — La dette\nVoir [Metajeux-04](../M/Metajeux-04-Suite-Python.ipynb) et la partie-2."
    good = "# Metajeux-03 — The debt\nSee [Metajeux-04](../M/Metajeux-04-Suite-Python.ipynb) and part 2."
    assert tc.notebook_names(fr) == {"Metajeux-03", "Metajeux-04"}
    assert tc.markdown_problems(fr, good) == []
    assert "['Metajeux-03']" in tc.markdown_problems(fr, good.replace("# Metajeux", "# Metagames"))[0]


def test_le_vocabulaire_partage_ne_retient_que_le_terme_le_plus_long():
    glossary = {"Production moyenne attendue": "Expected mean production", "Moyenne attendue": "Average hoped for",
                "Le carnet suivant reprend la production moyenne attendue": "x", "Production": "Output"}
    assert list(tc.terms("# production moyenne attendue", glossary)) == ["Production moyenne attendue"]
    assert tc.terms("# dette bornée", {"Dette bornée": "Dette bornée"}) == {}


def test_un_ecart_de_jugement_maintenu_passe_mais_pas_un_nombre():
    kept: Counter = Counter()
    found = {"c": [f"{tc.SHARED} 'a b' is 'c d'", "numbers changed: ['3']"]}
    for _ in range(tc.REFUSALS):
        assert tc.settle(found, kept) == found
    assert tc.settle(found, kept) == {"c": ["numbers changed: ['3']"]}


def test_un_texte_imprime_par_un_module_ne_bloque_pas_mais_celui_du_code_si():
    """La ligne vient d'un module importé : rien dans le carnet ne peut la traduire."""
    line = "perte ancrée dans les données pour une mesure\n"
    fr = [cell("c", "code", "f()", line)]
    answer = {"c": {"expected_output": line}}
    assert tc.execution_problems(fr, [cell("c", "code", "f()", line)], answer) == {}
    found = tc.execution_problems(fr, [cell("c", "code", f"print({line!r})", line)], answer)
    assert "French printed" in found["c"][0]


def test_un_bloc_de_code_cite_se_juge_a_part_de_la_prose():
    block = "```js\n// le bouton est dans la barre pour les outils\n```"
    cells = [cell("t", "markdown", "Le code :\n" + block)]
    assert tc.static_problems(cells, {"t": {"source": "The code:\n" + block}}, {})["t"][0].startswith(tc.IN_BLOCK)
    left = tc.static_problems(cells, {"t": {"source": "Le code est dans la barre pour les outils :\n```js\nx\n```"}}, {})
    assert not any(p.startswith(tc.JUDGED) for p in left["t"])


# ---------------------------------------------------------------- français resté
@pytest.mark.parametrize("text", [
    "ecart x/y = ", "|H| sans RBL", "14 x +0,4 % et 6 x -1,2 %", "OUI", "PROUVE sur main", "fenêtre", "Qualité du chemin",
    "GROTH-12 — Cohomologie des faisceaux"])
def test_un_mot_francais_dans_un_texte_court_est_vu(text):
    assert cf.french_words(text)


@pytest.mark.parametrize("text", [
    "threshold of Duer et al.", "the Matérn kernel", "de Rham, du Bois-Reymond, Le Cam", "ceiling $d_1 \\le 6$", "est. time",
    "<< Dynamics-06-Preuves-Bornees-Cout-du-Raisonnement-Python", "a naïve étale map", "the `écart` column", "stable"])
def test_un_texte_anglais_ne_porte_pas_de_mot_francais(text):
    assert cf.french_words(text) == set()


def test_le_francais_que_la_relecture_ne_voit_pas_est_signale_puis_laisse_au_traducteur():
    src = "print('ecart :', 1)\nseuils = 2\n# sweep over seuils"
    cells = [{"id": "c", "cell_type": "code", "source": src}]
    answer, known, refused = {"c": {"source": src}}, {}, Counter()
    for _ in range(tc.REFUSALS):
        found = tc.untranslated(cells, answer, known, lambda texts: {}, frozenset(), refused)
        assert [i for i in found["c"] if "these words are French: ['ecart']" in i] and "seuils" not in str(found)
    assert tc.untranslated(cells, answer, known, lambda texts: {}, frozenset(), refused) == {}
    clean = {"c": {"source": src.replace("ecart", "gap")}}
    assert tc.untranslated(cells, clean, {}, lambda texts: {}) == {}
    short = {"id": "c", "cell_type": "code", "source": "print('2 x +5 % et 2 x -4 %', 'a b')"}  # aucun mot de trois lettres
    assert tc.texts_of(short) == ["2 x +5 % et 2 x -4 %"]


FREE = "verdict = 'oui' if 3 > 2 else 'non'\nprint(verdict)"


def test_un_mot_isole_que_le_carnet_ne_fait_qu_afficher_se_traduit():
    cells = [{"id": "c", "cell_type": "code", "source": FREE}]
    free = tc.free_words(cells, "oui")
    assert free == {"oui"}  # « non » n'est pas imprimé : rien ne dit qu'il se lit
    after = FREE.replace("'oui'", "'yes'")
    assert tc.code_problems(FREE, after, {}, free=free) == []
    assert "must stay unchanged" in tc.code_problems(FREE, after, {})[0]
    assert tc.texts_of(cells[0], free) == ["oui"] and tc.texts_of(cells[0]) == []
    assert "oui" in tc.frozen_words(cells) and "oui" not in tc.frozen_words(cells, free)


@pytest.mark.parametrize("use", [
    "assert verdict == 'oui'", "n = {'oui': 1}", "n = table['oui']", "f(mode='oui')", "oui = 3",
    "f(mode='oui' if 1 else 'non')", "n = table['oui' if 1 else 'non']", "x.oui", "f(x in ('oui', 'non'))"])
def test_un_mot_qui_sert_ailleurs_de_cle_ou_de_valeur_comparee_reste(use):
    cells = [{"id": i, "cell_type": "code", "source": s} for i, s in (("c", FREE), ("d", use))]
    assert tc.free_words(cells, "oui") == set()


def test_un_mot_isole_sur_lequel_le_code_calcule_revient_au_francais():
    fr = [{"id": "c", "cell_type": "code", "source": "mots = {'a': 'chat'}\nprint(mots['a'], len(mots['a']))"}]
    en = copy.deepcopy(fr)
    en[0]["source"] = en[0]["source"].replace("chat", "kitten")
    out = [run({"cells": c})["cells"] for c in (fr, en)]
    assert tc.computed_texts(*out, {"chat"}) == {"chat"}
    assert tc.computed_texts(*out) == set()  # sans la liberté, le contrôle du code l'aurait déjà refusé


def test_un_texte_affiche_autour_d_une_adresse_se_traduit_sans_toucher_l_adresse():
    fr = "print('Voir : https://oeis.org/A014603 (nombres de Heegner)')"
    to = fr.replace("Voir :", "See:").replace("nombres de Heegner", "Heegner numbers")
    assert tc.code_problems(fr, to, {}) == []
    assert "address must stay unchanged" in tc.code_problems(fr, to.replace("oeis.org", "oeis.com"), {})[0]
    kept = "u = 'base de https://a.fr/x'"
    assert "address must stay unchanged" in tc.code_problems(kept, kept.replace("base de", "base of"), {})[0]
