"""Tests de la passe finale sur les mots isolés, avec une vraie exécution Python et un faux modèle."""
import contextlib
import copy
import io
import json
import os
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import cluster_words as cw  # noqa: E402
import translate_clusters as tc  # noqa: E402


class Kernel:
    """Exécute un carnet, et compte ses passages."""

    def __init__(self) -> None:
        self.runs = 0

    def __call__(self, nb: dict) -> dict:
        self.runs += 1
        nb, scope = copy.deepcopy(nb), {}
        for cell in nb["cells"]:
            if cell["cell_type"] == "code":
                out, cell["outputs"] = io.StringIO(), []
                try:
                    with contextlib.redirect_stdout(out):
                        exec(tc.text_of(cell), scope)
                except Exception as exc:  # une erreur reste dans les sorties, comme dans un noyau
                    cell["outputs"] = [{"output_type": "error", "ename": type(exc).__name__, "evalue": str(exc)}]
                cell["outputs"].insert(0, {"output_type": "stream", "name": "stdout", "text": out.getvalue()})
        return nb


def notebook(*cells: tuple[str, str]) -> dict:
    return Kernel()({"metadata": {}, "cells": [{"id": str(i), "cell_type": kind, "source": src} for i, (kind, src) in enumerate(cells)]})


def finish(french: list[tuple[str, str]], english: list[tuple[str, str]], pairs: dict[str, str]):
    """Le carnet repris, le nombre d'exécutions, et ce que le modèle a vu."""
    asked, run, before = {}, Kernel(), notebook(*english)
    done = cw.last_words(notebook(*french)["cells"], before, lambda seen: asked.update(seen) or pairs, run, log=lambda *a: None)
    return [tc.text_of(c) for c in done["cells"]], [tc.output_of(c) for c in done["cells"]], run.runs, asked


CODE = ("code", "statut = 'echec'\nif statut == 'echec':\n    print(f\"{'Etat':<6} {statut}\")")


def test_un_mot_que_le_code_compare_change_partout_a_la_fois():
    texts, outs, runs, asked = finish(
        [CODE, ("markdown", "Le statut `echec` arrive. Un echec coûte.")],
        [(CODE[0], CODE[1].replace("Etat", "State")), ("markdown", "The status `echec` happens. One echec is costly.")],
        {"echec": "failure"})
    assert "statut = 'failure'" in texts[0] and "== 'failure'" in texts[0] and "echec" not in "".join(texts)
    assert outs[0] == "State  failure" and texts[1] == "The status `failure` happens. One failure is costly." and runs == 1
    assert "echec" in asked and "statut" not in asked


def test_un_mot_sur_lequel_le_code_calcule_reste_et_la_lecture_avec_lui():
    code = ("code", "mot = 'echec'\nprint(mot, len(mot))\nprint('vrai')")
    texts, outs, runs, _ = finish([code, ("markdown", "Le mot echec a 5 lettres : vrai.")],
                                  [code, ("markdown", "The word echec is 5 letters long: vrai.")],
                                  {"echec": "failure", "vrai": "true"})
    assert texts[0] == code[1].replace("vrai", "true") and outs[0] == "echec 5\ntrue" and runs == 2
    assert texts[1] == "The word echec is 5 letters long: true."


def test_une_erreur_a_l_execution_remet_le_mot_francais():
    code = ("code", "import json\nd = json.loads(chr(123) + chr(34) + 'dur' + 'ee' + chr(34) + ': 1}')\nprint(d['duree'])")
    texts, _, runs, _ = finish([code], [code], {"duree": "duration"})
    assert texts == [code[1]] and runs == 1


def test_un_mot_venu_d_un_module_reste_et_la_prose_le_cite_tel_quel():
    code = ("code", "print(chr(111) + 'u' + 'i')")
    texts, _, runs, _ = finish([code, ("markdown", "Il imprime oui.")], [code, ("markdown", "It prints the oui.")], {"oui": "yes"})
    assert texts[1] == "It prints the oui." and runs == 0


def test_un_mot_que_le_code_et_un_module_impriment_reste_partout():
    code = ("code", "print('oui', chr(111) + 'u' + 'i')\nprint('non')")
    texts, outs, runs, _ = finish([code], [code], {"oui": "yes", "non": "no"})
    assert outs[0] == "oui oui\nno" and "print('oui'" in texts[0] and runs == 2


def test_un_mot_de_la_prose_seule_se_remplace_sans_execution():
    row = "| Oui | `Oui` | [Oui](Oui.md) | $\\rho$ | Oui-1 |"
    texts, _, runs, _ = finish([("markdown", "| Cas |\n" + row)], [("markdown", "| Case |\n" + row)], {"Oui": "Yes"})
    assert texts[0].splitlines()[1] == "| Yes | `Oui` | [Yes](Oui.md) | $\\rho$ | Oui-1 |" and runs == 0


def test_un_libelle_a_moitie_intraduisible_reste_entier():
    code = ("code", "nom = 'rayon'\nprint(nom, len(nom))\nprint('rayon terrestre')\nprint('terrestre')")
    texts, _, _, asked = finish([code], [code], {"rayon": "radius", "rayon terrestre": "Earth radius", "terrestre": "terrestrial"})
    assert "rayon terrestre" in asked and "print('Earth radius')" in texts[0] and "nom = 'rayon'" in texts[0]
    assert cw.swap("rayon terrestre", {"terrestre": "terrestrial"}, {"rayon": "radius"}) == "rayon terrestre"
    assert cw.swap("longueur de Planck", {"longueur": "length"}, {}) == "longueur de Planck"


@pytest.mark.parametrize("line", ["Les prix montent dans la ville", "Knuth, D. E. (1976). Mariages stables",
                                  "*Prix et mariages* (Legendre, 1798)", "Prix et mariages, *Annals*, 7(1), 1937, pp. 1-68"])
def test_une_phrase_ou_un_titre_francais_cite_ne_se_traduit_pas_mot_a_mot(line):
    assert cw.swap(line, {"prix": "prices", "stables": "stable"}, {}) == line


def test_une_barre_separe_deux_mots_dans_une_lecture_et_deux_dossiers_dans_un_code():
    line, pairs = "It wins on prix/stables, see `data/prix`.", {"prix": "prices", "stables": "stable"}
    assert cw.swap(line, pairs, {}, cw.masked) == "It wins on prices/stable, see `data/prix`."
    assert cw.swap("data/prix", pairs, {}) == "data/prix"


def test_deux_valeurs_distinctes_le_restent():
    code = ("code", "d = {'faute': 1, 'erreur': 2}\nprint(d)")
    texts, outs, _, _ = finish([code], [code], {"faute": "error", "erreur": "error"})
    assert outs[0].count("error") == 1 and "erreur" in texts[0]


def test_les_mots_anglais_les_identifiants_et_les_formules_ne_sont_pas_demandes():
    fr = [("code", "seuil = 1\nprint('\\nErreur', r'$\\rho$ stable', 'seuil')"), ("markdown", "Une source stable.")]
    en = [("code", fr[0][1]), ("markdown", "A source, stable: an image.")]
    assert set(cw.unchanged(notebook(*fr)["cells"], notebook(*en)["cells"])) == {"Erreur", "stable", "source"}
    assert cw.swap("'\\nErreur'", {"Erreur": "Error"}, {}) == "'\\nError'"


def test_une_proposition_a_l_envers_ou_balisee_est_ecartee():
    fr = ("markdown", "La physique selon *Physics* : un bilan, et un cas.")
    texts, _, _, _ = finish([fr], [("markdown", "The physical world in *Physics*: a bilan, one cas.")],
                            {"Physics": "Physique", "bilan": "<UNCHANGED>", "cas": "case"})
    assert texts == ["The physical world in *Physics*: a bilan, one case."]
    assert not cw.plausible("violation", "a single violation", "forbidden: a single violation is enough", set())
    assert not cw.plausible("bilan", "the sum of all that was said before", "a bilan", set())


def test_une_expression_se_demande_en_entier_et_ne_se_traduit_jamais_a_moitie():
    code = ("code", "valeurs, signe = [1], 2\nprint(f'valeurs propres={valeurs} sans signe={signe}')\nprint('propres', 'sans')")
    asked = cw.unchanged(notebook(code)["cells"], notebook(code)["cells"])
    assert {"valeurs propres", "sans signe", "propres", "sans"} == set(asked)
    texts, outs, runs, _ = finish([code], [code], {"valeurs propres": "eigenvalues", "propres": "clean", "sans": "without"})
    assert outs[0] == "eigenvalues=[1] sans signe=2\nclean without" and runs == 1 and texts[0].startswith("valeurs, signe =")
    other = notebook(("markdown", "| NOEUDS EXPLORES | CHOIX D'EUROPE |"), ("markdown", "It explores."))["cells"]
    assert set(cw.unchanged(notebook(("markdown", "| NOEUDS EXPLORES | CHOIX D'EUROPE |"), ("markdown", "Il va."))["cells"], other)) == {
        "NOEUDS EXPLORES", "CHOIX D'EUROPE"}


def test_une_citation_francaise_dans_une_phrase_anglaise_reste_entiere():
    line = 'The joke ("Ils ne perdent pas leurs fonctions.") and the word "fonctions" are in the | Oui | le cas |'
    assert cw.swap(line, {"fonctions": "functions", "Oui": "Yes", "cas": "case"}, {}) == (
        'The joke ("Ils ne perdent pas leurs fonctions.") and the word "functions" are in the | Yes | le cas |')
    assert cw.swap("'Le dossier est complet'", {"est complet": "is complete"}, {}) == "'Le dossier est complet'"


def test_une_expression_oubliee_est_demandee_une_seconde_fois():
    cells, asked = [("markdown", "| cerf | course |")], []
    answers = [{"cerf": "stag"}, {"course": "race"}]
    done = cw.last_words(notebook(*cells)["cells"], notebook(*cells), lambda seen: asked.append(list(seen)) or answers.pop(0), None,
                         log=lambda *a: None)
    assert tc.text_of(done["cells"][0]) == "| stag | race |" and asked == [["cerf", "course"], ["course"]]


def test_un_mot_anglais_ne_repasse_pas_en_francais(tmp_path, monkeypatch):
    assert not cw.plausible("labels", "étiquettes", "the labels of the rows", set())
    model = tc.Model("en", tc.ap.DEFAULT_MODEL, "factice", 1.0, str(tmp_path / "d.json"))
    rows = [{"fr": "records", "language": "other", "to": "enregistrements"}, {"fr": "PACE", "language": "name", "to": "PEACE"},
            {"fr": "cerf", "language": "French", "to": "stag"}]
    monkeypatch.setattr(model, "_ask", lambda rules, data, tool: {"pairs": rows})
    assert model.words({"records": "12B records", "PACE": "PACE - CITIZENS", "cerf": "the cerf"}) == {"cerf": "stag"}


def test_une_cle_lue_par_l_option_de_reprise(tmp_path, monkeypatch, capsys):
    source, out = tmp_path / "x.ipynb", tmp_path / "x.en.ipynb"
    nb = notebook(("markdown", "| Oui |"))
    source.write_text(json.dumps(nb), encoding="utf-8")
    args = ["--notebook", str(source), "--out", str(out), "--max-cost-usd", "0", "--spend-file", str(tmp_path / "d.json"), "--last-words"]
    monkeypatch.setattr(tc.ap, "anthropic_key", lambda: "factice")
    monkeypatch.setattr(tc.Model, "words", lambda self, seen: {"Oui": "Yes"})
    assert tc.main(args) == 4 and "SANS OBJET" in capsys.readouterr().err
    nb["metadata"]["coursia"] = {"translation": {"lang": "en", "source_hash": tc.source_hash(nb["cells"])}}
    out.write_text(json.dumps(nb), encoding="utf-8")
    assert tc.main(args) == 0 and "REPRIS" in capsys.readouterr().out
    done = json.loads(out.read_text(encoding="utf-8"))
    assert tc.text_of(done["cells"][0]) == "| Yes |" and tc.origin_of(str(out))["lang"] == "en"


@pytest.mark.parametrize("damage", [lambda c: c[1:], lambda c: c[::-1], lambda c: [*c, {**c[0], "id": "ajout"}]],
                         ids=["retiree", "permutee", "ajoutee"])
def test_une_cellule_retiree_ou_deplacee_du_traduit_arrete_la_reprise(tmp_path, monkeypatch, capsys, damage):
    source, out = tmp_path / "x.ipynb", tmp_path / "x.en.ipynb"
    nb = notebook(("markdown", "| Oui |"), ("markdown", "| Non |"))
    source.write_text(json.dumps(nb), encoding="utf-8")
    origin = {"lang": "en", "source_hash": tc.source_hash(nb["cells"])}
    done = {**nb, "metadata": {**nb["metadata"], "coursia": {"translation": origin}}}
    out.write_text(json.dumps(done), encoding="utf-8")
    assert tc.comes_from(str(out), nb["cells"], origin)
    before = json.dumps({**done, "cells": damage(done["cells"])})
    out.write_text(before, encoding="utf-8")
    monkeypatch.setattr(tc.ap, "anthropic_key", lambda: "factice")
    monkeypatch.setattr(tc, "Model", lambda *a: pytest.fail("aucun modèle ne doit être appelé"))
    args = ["--notebook", str(source), "--out", str(out), "--max-cost-usd", "0", "--spend-file", str(tmp_path / "d.json"), "--last-words"]
    assert tc.main(args) == 4 and "cellule pour cellule" in capsys.readouterr().err
    assert out.read_text(encoding="utf-8") == before and not tc.comes_from(str(out), nb["cells"], origin)


def test_un_texte_du_code_reste_en_francais_se_demande_d_un_bloc_et_un_corpus_reste_entier():
    code = ("code", "# borne large : au-dela, la prime ruine l'assure\nphrases = ['la mer, le soir, est calme']\n"
                    "print('Exercice 2 à compléter.')\nprint(len(phrases[0]))")
    whole, note, studied = "Exercice 2 à compléter", "borne large : au-dela, la prime ruine l'assure", "la mer, le soir, est calme"
    texts, outs, _, asked = finish([code], [code], {whole: "Exercise 2 to complete", "soir": "evening",
                                                    note: "loose bound: beyond it, the premium ruins the insured"})
    assert {whole, note, studied} <= set(asked)
    assert outs[0] == "Exercise 2 to complete.\n26" and f"['{studied}']" in texts[0] and "# loose bound" in texts[0]


def test_un_texte_entier_garde_ses_colonnes_et_ses_citations():
    code = ("code", "print('coût | `nb` nœuds (moyenne) | le plus court')\nprint('sur \"Wordle\", qui gagne ?')")
    texts, outs, _, _ = finish([code], [code], {"coût | `nb` nœuds (moyenne) | le plus court": "cost | `nb` nodes (mean) | the shortest",
                                                "coût": "price", 'sur "Wordle", qui gagne': 'on "Wordle", who wins'})
    assert outs[0] == 'cost | `nb` nodes (mean) | the shortest\non "Wordle", who wins ?'


def test_une_elision_part_avec_son_mot():
    code = ("code", "print(\"Je prefere qu'on reponde en francais.\")\nprint(\"C'etait bien la ligne 17\", \"l'univers\")")
    asked = cw.unchanged(notebook(code)["cells"], notebook(code)["cells"])
    assert {"Je prefere qu'on reponde en francais", "l'univers"} <= set(asked) and "univers" not in asked
    title = ("code", "print('Lignes :\\n\\'On the line\\'')\nprint(\"l'arbitre siffle la fin (minute 90)\")")
    asked = cw.unchanged(notebook(title)["cells"], notebook(title)["cells"])
    assert "l'arbitre siffle la fin (minute 90)" in asked and not any(text.startswith("n'") for text in asked)
    texts, outs, _, _ = finish([code], [code], {"Je prefere qu'on reponde en francais": "I prefer French answers", "l'univers": "the universe"})
    assert outs[0] == "I prefer French answers.\nC'etait bien la ligne 17 the universe"
    assert cw.swap("qu'on reponde en francais", {"on reponde en francais": "we answer in English"}, {}) == "qu'on reponde en francais"
    assert cw.swap("the list's mot, d'Hondt's cas", {"mot": "word", "cas": "case"}, {}) == "the list's word, d'Hondt's case"
