"""Frontières de mots et flexions des marqueurs de navigation."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import notebook_nav_chain_analyse as analyse  # noqa: E402


def test_un_marqueur_contenu_dans_un_autre_mot_n_est_pas_une_arete():
    cible = "InfoQuant-05-Intrication-Liee-Bases-Produit-Inextensibles-Python.ipynb"
    assert not analyse.looks_nav("InfoQuant-05", cible, "", False)
    assert not analyse.looks_nav(
        "InfoQuant-03", "InfoQuant-03-Codes-Python.ipynb",
        "une base produit inextensible, voir [InfoQuant-03](...)", False)
    assert not analyse.looks_nav(
        "m4", "QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb",
        "| M4 DLinear | ~22 | prevision (MSE) | 5/21 BEATS | [m4](...) |", False)
    assert not analyse.looks_nav(
        "DecInfer-07", "../DecInfer/DecInfer-07-Sequential-CSharp.ipynb",
        "the prevailing charge argument, see [DecInfer-07](...)", False)
    assert not analyse.looks_nav("Précision et rappel", "ML-03-Precision-Recall.ipynb",
                                 "", False)
    assert not analyse.looks_nav("Indexation", "RAG-02-Indexation.ipynb", "", False)


def test_les_flexions_d_un_marqueur_restent_des_aretes():
    assert analyse.looks_nav("Dynamiques-01", "Dynamiques-01.ipynb",
                             "**Carnets suivants** : [Dynamiques-01](...)", False)
    assert analyse.looks_nav("Echelles-02", "Echelles-02.ipynb",
                             "**La feuille précédente** — [Echelles-02](...)", False)
    assert analyse.looks_nav("A", "A.ipynb", "les jalons précédents : [A](...)", False)
    assert analyse.looks_nav("B", "B.ipynb", "la paire precedente : [B](...)", False)
    assert analyse.looks_nav("C", "C.ipynb", "the previous notebook: [C](...)", False)


def test_un_chiffre_un_tiret_ou_un_souligne_ne_soudent_pas_un_mot():
    assert analyse.looks_nav("Carnet 13", "13-Suivant.ipynb", "", False)
    assert analyse.looks_nav("Carnet 2", "prev_notebook.ipynb", "", False)
    assert analyse.looks_nav("Carnet 4", "04_next-step.ipynb", "", False)
    assert analyse.looks_nav("Préc.", "02-foo.ipynb", "", False)
    assert analyse.looks_nav("NEXT", "03-foo.ipynb", "", False)


def test_un_mot_qui_contient_un_mot_de_direction_n_en_porte_pas():
    assert analyse.explicit_direction("InfoQuant-05 — bases inextensibles") is None
    assert analyse.explicit_direction("prevision (MSE)") is None
    assert analyse.line_direction("| prevision (MSE) | [m4](m4.ipynb) |", 19) is None
    assert analyse.line_direction("[X](X.ipynb) — base inextensible", 0) is None


def test_les_flexions_d_un_mot_de_direction_en_portent_une():
    assert analyse.explicit_direction("Carnets suivants") == "next"
    assert analyse.explicit_direction("La feuille précédente") == "prev"
    assert analyse.explicit_direction("previous notebook") == "prev"
    assert analyse.explicit_direction("Préc. Sudoku-05") == "prev"
    assert analyse.explicit_direction("prec Sudoku-05") == "prev"
    assert analyse.line_direction("Carnets précédents : [X](X.ipynb)", 21) == "prev"
    assert analyse.line_direction("[X](X.ipynb) — carnets suivants", 0) == "next"
