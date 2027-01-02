"""Tests de la mémoire de traduction : ce qui ne change pas ne coûte rien, ce qui change part comme un diff.

Le faux modèle compte ses appels. Chaque règle a son témoin négatif : un texte
trop différent, un nombre qui s'accorde, une traduction abîmée.
"""
import copy
import os
import sys

import pytest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.dirname(__file__))

import cluster_memory as cm  # noqa: E402
import translate_clusters as tc  # noqa: E402
from test_translate_clusters import GOOD, NB, Fake, run  # noqa: E402


class Counting(Fake):
    """Modèle factice qui note chaque question ; ``pieces`` répond aux morceaux, par leur texte français."""

    def __init__(self, *answers, pieces=None, **kw):
        super().__init__(*(answers or ({},)), **kw)
        self.pieces, self.calls, self.seen = pieces or {}, [], {}

    def seed(self, texts):
        self.calls.append("seed")
        return super().seed(texts)

    def review(self, texts):
        self.calls += ["review"] if texts else []
        return super().review(texts)

    def cluster(self, *args):
        self.calls.append("cluster")
        return super().cluster(*args)

    def revise(self, asked, glossary):
        self.calls.append("revise")
        self.seen = asked
        return {i: self.pieces[row["french"]] for i, row in asked.items() if row["french"] in self.pieces}


def english(nb=NB, answer=GOOD):
    """Le carnet anglais déjà admis, exécuté."""
    return run({**nb, "cells": [{**c, "source": answer[c["id"]]["source"]} for c in nb["cells"]]})


def memory(nb=NB, answer=GOOD):
    out = cm.Memory()
    out.add(nb["cells"], english(nb, answer)["cells"])
    return out


def go(nb, model, mem=None, retries=0):
    return tc.translate(nb, model, run, retries, log=lambda *_: None, memory=mem or memory())


def edited(cell, old, new):
    nb = copy.deepcopy(NB)
    row = next(c for c in nb["cells"] if c["id"] == cell)
    assert old in row["source"]
    row["source"] = row["source"].replace(old, new, 1)
    return nb


def source(result, cid):
    return next(tc.text_of(c) for c in result["cells"] if c["id"] == cid)


# ---------------------------------------------------------------- déplacements
def test_un_carnet_inchange_ne_coute_aucun_appel():
    model = Counting()
    result, found, _ = go(NB, model)
    assert found == {} and model.calls == []
    assert [tc.text_of(c) for c in result["cells"]] == [GOOD[c["id"]]["source"] for c in NB["cells"]]


def test_une_cellule_deplacee_et_renommee_ne_coute_aucun_appel():
    nb = copy.deepcopy(NB)
    nb["cells"] = [nb["cells"][1], nb["cells"][2], nb["cells"][0]]
    for k, cell in enumerate(nb["cells"]):
        cell["id"] = f"autre{k}"
    model = Counting()
    result, found, _ = go(nb, model)
    assert found == {} and model.calls == []
    assert source(result, "autre2") == GOOD["t"]["source"]


def test_une_cellule_venue_d_un_autre_carnet_ne_coute_aucun_appel():
    other = {"cells": [{"id": "z", "cell_type": "markdown", "metadata": {}, "source": "Un texte venu d'ailleurs."}]}
    mem = memory()
    mem.add(other["cells"], [{**other["cells"][0], "source": "A text from elsewhere."}])
    nb = {**NB, "cells": [*NB["cells"], {**other["cells"][0], "id": "ici"}]}
    model = Counting()
    result, found, _ = go(nb, model, mem)
    assert found == {} and model.calls == [] and source(result, "ici") == "A text from elsewhere."


def test_une_cellule_coupee_en_deux_ne_coute_aucun_appel():
    nb = copy.deepcopy(NB)
    head, tail = nb["cells"][0]["source"].split("\n\n")
    nb["cells"][:1] = [{"id": "a", "cell_type": "markdown", "metadata": {}, "source": head},
                       {"id": "b", "cell_type": "markdown", "metadata": {}, "source": tail}]
    model = Counting()
    result, found, _ = go(nb, model)
    assert found == {} and model.calls == []
    assert (source(result, "a"), source(result, "b")) == tuple(GOOD["t"]["source"].split("\n\n"))


def test_sans_memoire_le_meme_carnet_est_traduit_en_entier():
    """Témoin : les appels nuls viennent de la mémoire, pas du faux modèle."""
    model = Counting(GOOD)
    result, _, _ = tc.translate(NB, model, run, 0, log=lambda *_: None)
    assert result is not None and "seed" in model.calls and "cluster" in model.calls


# ---------------------------------------------------------------- changements qui se déduisent
def test_un_renommage_de_carnet_et_un_numero_de_titre_suivent_sans_appel():
    nb = edited("t", "## Exemple guide 1 : les notes\n\nVoir [Atelier](a.ipynb).",
                "## Exemple guide 2 : les notes\n\nVoir [Atelier](../b.ipynb).")
    model = Counting()
    result, found, _ = go(nb, model)
    assert found == {} and "revise" not in model.calls and "cluster" not in model.calls
    assert source(result, "t") == "## Guided example 2: the grades\n\nSee [Workshop](../b.ipynb)."


def test_la_logique_d_un_code_vient_du_nouveau_francais_sans_appel():
    nb = edited("c", "for nom, n in notes.items():", "for nom, n in sorted(notes.items()):")
    model = Counting()
    result, found, _ = go(nb, model)
    assert found == {} and model.calls == []
    assert source(result, "c") == GOOD["c"]["source"].replace("notes.items()", "sorted(notes.items())")


@pytest.mark.parametrize("before, was, now, want", [
    ("Exercice 3 : trier", "Exercise 3: sort", "Exercice 4 : trier", "Exercise 4: sort"),
    ("Voir Search-05.", "See Search-05.", "Voir Search-07.", "See Search-07."),
    ("La fonction `tri` rend 0.5.", "`tri` returns 0.5.", "La fonction `tri` rend 0,5.", "`tri` returns 0.5."),
    ("Voir `a` puis `a`.", "See `a`, then `a`.", "Voir `b` puis `b`.", "See `b`, then `b`."),
    # Témoins : ce qui s'accorde, ce qui bouge ici et pas là, ce que la traduction écrit autrement.
    ("Il faut 1 étape.", "It takes 1 step.", "Il faut 2 étape.", None),
    ("Voir `a` puis `a`.", "See `a`, then `a`.", "Voir `a` puis `b`.", None),
    ("Ordre 2.", "Second order.", "Ordre 3.", None),
    ("Exercice 3 : trier", "Exercise 3: sort", "Exercice 3 : ranger", None),
])
def test_un_changement_sans_mot_se_reporte_et_les_autres_non(before, was, now, want):
    assert cm.carried(before, was, now) == want


# ---------------------------------------------------------------- diffs
def test_ce_que_le_francais_a_retire_disparait_de_la_traduction_sans_appel():
    """Le défaut le plus courant d'une traduction retouchée : garder un contenu que le français n'a plus."""
    nb = edited("t", "\n\nVoir [Atelier](a.ipynb).", "")
    model = Counting()
    result, found, _ = go(nb, model)
    assert found == {} and model.calls == []
    assert source(result, "t") == "## Guided example 1: the grades"


def test_une_phrase_changee_part_seule_avec_son_avant():
    nb = edited("t", "Voir [Atelier](a.ipynb).", "Voir aussi [Atelier](a.ipynb).")
    model = Counting(pieces={"Voir aussi [Atelier](a.ipynb).": "See also [Workshop](a.ipynb)."})
    result, found, _ = go(nb, model)
    assert found == {} and "cluster" not in model.calls and "seed" not in model.calls
    (row,) = model.seen.values()
    assert row["before"] == {"french": "Voir [Atelier](a.ipynb).", "translation": "See [Workshop](a.ipynb)."}
    assert row["above"] == "## Guided example 1: the grades"
    assert source(result, "t") == "## Guided example 1: the grades\n\nSee also [Workshop](a.ipynb)."


def test_une_chaine_changee_part_seule_et_le_code_ne_bouge_pas():
    nb = edited("c", "# Exemple guide 1 : afficher", "# Exemple guide 1 : afficher le tableau")
    model = Counting(pieces={"# Exemple guide 1 : afficher le tableau": "# Guided example 1: display the table"})
    result, found, _ = go(nb, model)
    assert found == {} and [r["kind"] for r in model.seen.values()] == ["code"]
    assert source(result, "c") == GOOD["c"]["source"].replace("display", "display the table")


def test_un_diff_mal_traduit_est_refuse_comme_une_traduction():
    """Témoin : un morceau repris n'échappe pas aux contrôles."""
    nb = edited("t", "Voir [Atelier](a.ipynb).", "Voir aussi [Atelier](a.ipynb).")
    model = Counting(pieces={"Voir aussi [Atelier](a.ipynb).": "See also [Workshop](b.ipynb)."})
    result, found, _ = go(nb, model)
    assert result is None and any("link targets changed" in p for p in found["t"])


def test_un_morceau_sans_reponse_renvoie_la_cellule_entiere_au_moteur():
    nb = edited("t", "Voir [Atelier](a.ipynb).", "Voir aussi [Atelier](a.ipynb).")
    good = {**GOOD, "t": {"source": "## Guided example 1: the grades\n\nSee also [Workshop](a.ipynb)."}}
    model = Counting(good)
    result, found, _ = go(nb, model)
    assert found == {} and "cluster" in model.calls and result is not None


def test_une_cellule_neuve_est_traduite_avec_sa_grappe_et_les_autres_restent():
    nb = copy.deepcopy(NB)
    nb["cells"].append({"id": "n", "cell_type": "markdown", "metadata": {}, "source": "Une remarque sans rapport avec le reste."})
    worse = {k: {**v, "source": v["source"] + " CHANGED"} for k, v in GOOD.items()}
    model = Counting({**worse, "n": {"source": "An unrelated remark."}})
    result, found, _ = go(nb, model)
    assert found == {} and source(result, "n") == "An unrelated remark."
    assert all(source(result, c) == GOOD[c]["source"] for c in GOOD)


# ---------------------------------------------------------------- clés renommées, choix acquis
KEYED = {"cells": [
    {"id": "k", "cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
     "source": "etats = {'echec': 2}\nprint(etats)\n"},
    {"id": "m", "cell_type": "code", "metadata": {}, "execution_count": None, "outputs": [],
     "source": "print('Total :', etats['echec'])\n"}]}
RENAMED = {"k": {"source": "etats = {'failure': 2}\nprint(etats)\n"}, "m": {"source": "print('Total:', etats['failure'])\n"}}


def test_une_cle_que_la_traduction_a_renommee_le_reste_dans_une_cellule_modifiee():
    nb = copy.deepcopy(KEYED)
    nb["cells"][1]["source"] = "print('Total :', etats['echec'] + 1)\n"
    model = Counting()
    result, found, _ = go(nb, model, memory(KEYED, RENAMED))
    assert found == {} and model.calls == []
    assert source(result, "m") == "print('Total:', etats['failure'] + 1)\n"


def test_sans_memoire_une_cle_renommee_est_remise_en_francais():
    """Témoin : c'est la mémoire qui autorise la clé traduite."""
    model = Counting(RENAMED)
    result, _, answer = tc.translate(KEYED, model, run, 0, log=lambda *_: None)
    assert "'echec'" in answer["m"]["source"]


# ---------------------------------------------------------------- découpe
def test_un_code_se_recompose_a_l_identique():
    src = NB["cells"][1]["source"] + 'x = f"a {nom!r:>{8}} b"  # fin\n"""doc\nsuite"""\n'
    assert "".join(p for _, p in cm.code_pieces(src)) == src
    assert ("x = " not in [p for t, p in cm.code_pieces(src) if t])


@pytest.mark.parametrize("src", [
    "## Titre\nUn paragraphe\nsur deux lignes.\n\n- un\n  suite\n- deux\n\n| a | b |\n|---|---|\n| c | d |\n",
    "```python\n# code\n\nx = 1\n```\nfin", "", "\n\n", "a  \nb",
])
def test_un_texte_se_recompose_a_l_identique(src):
    assert "".join(p for _, p in cm.prose_pieces(src)) == src


def test_un_paragraphe_coupe_ailleurs_reste_un_seul_morceau():
    before, after = "Un paragraphe\nsur deux lignes.\n\n- puce", "A paragraph over two lines.\n\n- bullet"
    assert cm.aligned("markdown", before, after) == [("Un paragraphe\nsur deux lignes.", "A paragraph over two lines."),
                                                     ("- puce", "- bullet")]


def test_deux_textes_de_forme_differente_ne_s_alignent_pas():
    assert cm.aligned("markdown", "## Titre\n\ntexte", "Title\n\ntext") == []
    assert cm.aligned("code", "print('a')\nprint('b')\n", "print('a')\n") == []


def test_une_traduction_qui_ne_repond_pas_au_francais_est_refusee():
    with pytest.raises(ValueError):
        cm.Memory().add(NB["cells"], NB["cells"][:2])


def test_un_csv_du_depot_sert_de_memoire(tmp_path):
    path = tmp_path / "x.csv"
    path.write_text("notebook,cell_id,cell_type,text_fr,text_en\nA.ipynb,t,markdown,Bonjour,Hello\nA.ipynb,u,markdown,Adieu,\n",
                    encoding="utf-8")
    mem = cm.Memory()
    assert cm.load_csv(mem, str(path), "en") == 1
    assert mem.same({"id": "ailleurs", "cell_type": "markdown", "source": "Bonjour"}) == "Hello"
    assert mem.same({"id": "ailleurs", "cell_type": "markdown", "source": "Adieu"}) is None
