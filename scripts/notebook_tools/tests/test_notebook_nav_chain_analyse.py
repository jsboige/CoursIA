"""Tests for scripts/notebook_tools/notebook_nav_chain_analyse.py — la couche PURE.

La chaine de navigation porte deux couches melangees dans un seul organe : la
LECTURE (le carnet, le README, la mesure) et le JUGEMENT (quels liens sont des
aretes, quelle direction ils portent, quelle serie est atteignable). Le module
`notebook_nav_chain_analyse.py` porte le JUGEMENT, et rien que lui : il ne lit aucun
fichier, ne parle a personne, ne rend aucun code de sortie. Ce fichier verifie
les DEUX proprietes : le module fait ce qu'il doit faire ET il ne fait pas ce
qu'il ne doit pas faire (la purete est verifiee sur son ARBRE SYNTAXTIQUE,
avec un TEMOIN NEGATIF : des modules impurs synthetiques que le meme controle
doit condamner).
"""
import ast
import json
import re
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import notebook_nav_chain_analyse as analyse  # noqa: E402
from check_notebook_navlinks import LINK_PATTERN, _resolve_target  # noqa: E402

MODULE_PATH = Path(analyse.__file__)

# Modules dont l'import suffit a signaler une sortie du module pur : reseau,
# horloge, effet de bord systeme.
MODULES_INTERDITS = {
    "time", "datetime", "subprocess", "socket", "urllib", "requests", "http",
    "logging", "tempfile", "shutil", "os", "sys", "argparse", "multiprocessing",
}
# Appels qui sortent du module pur : disque, journal, horloge, reseau, sortie.
APPELS_INTERDITS = {
    "open", "print", "exit", "sleep", "system", "popen", "run", "check_output",
    "read_text", "write_text", "read_bytes", "write_bytes", "getlogger",
    "urlopen", "request", "connect", "socket", "now", "today", "utcnow",
    "monotonic", "perf_counter", "time", "mkdir", "unlink", "rmdir", "rename",
    "touch", "remove", "rmtree",
}


def _violations(source: str) -> list:
    """Les manquements de purete d'une SOURCE : la liste des familles.

    La lecture se fait sur l'ARBRE et non sur le texte : la docstring du
    module parle de `open` et de `print` pour dire ce qu'il ne fait PAS.
    """
    manquements = []
    for noeud in ast.walk(ast.parse(source)):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    manquements.append(f"import:{alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            if (noeud.module or "").split(".")[0] in MODULES_INTERDITS:
                manquements.append(f"import:{noeud.module}")
            if (noeud.module or "") == "check_notebook_nav_chain":
                manquements.append("import:l'organe")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func).split(".")[-1].lower()
            if nom in APPELS_INTERDITS:
                manquements.append(f"appel:{nom}")
    return manquements


class Mesure:
    """Un depot synthetique et les MESURES que l'organe passerait au module.

    Les mesures sont les MEMES que l'organe passe en vrai : le motif des
    liens, la resolution d'une cible, le chemin repo-relatif, l'existence.
    """

    def __init__(self, root: Path):
        self.root = Path(root).resolve()
        self.carnets = {}
        self.contexte = analyse.Contexte(
            link_pattern=LINK_PATTERN,
            resolve=_resolve_target,
            rel=self.rel,
            is_file=Path.is_file,
            repo_root=self.root,
            tables_of=self.tables_of,
            chain_links_of=self.chain_links_of,
        )

    def rel(self, path: Path) -> str:
        """Chemin repo-relatif — leve ValueError hors du depot, comme l'organe."""
        return path.relative_to(self.root).as_posix()

    def tables_of(self, readme_path: Path) -> list:
        """Les tables d'un README (lecture faite ici, comme l'organe le fait)."""
        try:
            text = readme_path.read_text(encoding="utf-8")
        except OSError:
            return []
        return analyse.readme_tables(text)

    def chain_links_of(self, nb_path: Path,
                       prev_pattern=analyse.CHAIN_PREV_PATTERN) -> list:
        """Les liens directionnels d'un carnet (lecture faite ici)."""
        notebook = self.carnets.get(nb_path)
        if notebook is None:
            return []
        return analyse.chain_links(nb_path, notebook, self.contexte, prev_pattern)

    def ecrire(self, path: Path, texte: str) -> Path:
        notebook = {"cells": [{"cell_type": "markdown", "source": texte,
                               "metadata": {}}],
                    "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(notebook), encoding="utf-8")
        self.carnets[path] = notebook
        return path

    def carnet(self, nom: str, texte: str = "rien") -> Path:
        return self.ecrire(self.root / "Serie" / f"{nom}.ipynb", texte)

    def barre(self, nom: str, texte: str) -> Path:
        path = self.root / "Serie" / f"{nom}.ipynb"
        self.carnets[path] = {"cells": [{"cell_type": "markdown",
                                         "source": texte, "metadata": {}}],
                              "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
        return path

    def readme(self, texte: str) -> Path:
        path = self.root / "Serie" / "README.md"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(texte, encoding="utf-8")
        return path


@pytest.fixture
def mesure(tmp_path):
    """Une mesure sur un depot synthetique."""
    return Mesure(tmp_path)


def _nb(cells):
    """Notebook synthetique minimal (type, source) par cellule."""
    return {
        "cells": [{"cell_type": t, "source": s, "metadata": {}} for (t, s) in cells],
        "metadata": {}, "nbformat": 4, "nbformat_minor": 5,
    }


# --- 1. la PURETE du module, verifiee sur son arbre syntaxique ---------------


class TestPureteDuModule:
    """Le module ne parle a PERSONNE -- verifie sur son arbre syntaxique."""

    def test_le_module_vivant_ne_viole_pas_la_purete(self):
        assert _violations(MODULE_PATH.read_text(encoding="utf-8")) == []

    def test_le_module_n_importe_que_des_standards(self):
        importes = set()
        for noeud in ast.walk(ast.parse(MODULE_PATH.read_text(encoding="utf-8"))):
            if isinstance(noeud, ast.Import):
                importes.update(a.name for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                importes.add(noeud.module or "")
        assert importes <= {"__future__", "re", "collections", "dataclasses",
                            "pathlib", "typing"}, importes

    def test_le_module_ne_depend_pas_de_l_organe(self):
        """La fleche est a sens UNIQUE : le module ne s'IMPORTE pas l'organe.

        Le module peut NOMMER l'organe dans sa prose -- il explique ce qu'il
        decide et ce que l'organe garde.
        """
        for noeud in ast.walk(ast.parse(MODULE_PATH.read_text(encoding="utf-8"))):
            if isinstance(noeud, ast.Import):
                assert all(a.name.split(".")[0] != "check_notebook_nav_chain"
                           for a in noeud.names)
            elif isinstance(noeud, ast.ImportFrom):
                assert (noeud.module or "") != "check_notebook_nav_chain"

    def test_le_module_ne_rend_pas_de_code_de_sortie(self):
        """Un module de decision rend une DECISION, pas une sortie de commande."""
        source = MODULE_PATH.read_text(encoding="utf-8")
        assert "def main(" not in source
        assert "sys.exit" not in source
        assert "datetime" not in source

    def test_le_module_est_pur_a_l_import(self):
        """Le module s'importe seul, sans l'organe et sans ses effets."""
        for nom in ("looks_nav", "nav_edges", "broken_nav_links", "chain_links",
                    "check_series_chain", "run_series_chain", "analyse"):
            assert callable(getattr(analyse, nom))

    def test_le_contexte_est_immuable(self):
        """Le contexte est une VALEUR : on ne le retouche pas en cours de route."""
        mesure = Mesure(Path("/tmp/x"))
        with pytest.raises(Exception):
            mesure.contexte.rel = print  # type: ignore[misc]


class TestTemoinNegatifDePurete:
    """Le TEMOIN NEGATIF : le controle doit condamner un module impur.

    Un controle de purete qui ne condamne rien ne prouve rien : ces cas
    construisent des modules SYNTHETIQUES impurs que le meme doit signaler.
    """

    def test_un_module_qui_lit_le_disque_est_condamne(self):
        source = 'def lire(p):\n    with open(p) as f:\n        return f.read()\n'
        assert "appel:open" in _violations(source)

    def test_un_module_qui_parle_au_journal_est_condamne(self):
        assert "appel:print" in _violations('def dire(x):\n    print(x)\n')

    def test_un_module_qui_lit_l_horloge_est_condamne(self):
        manquements = _violations('import time\ndef maintenant():\n'
                                  '    return time.time()\n')
        assert "import:time" in manquements
        assert "appel:time" in manquements

    def test_un_module_qui_emploie_le_reseau_est_condamne(self):
        assert "import:subprocess" in _violations(
            'import subprocess\ndef lancer():\n    return subprocess.run(["ls"])\n')

    def test_un_module_qui_s_importe_l_organe_est_condamne(self):
        assert "import:l'organe" in _violations(
            'from check_notebook_nav_chain import analyse\n')

    def test_un_module_qui_rend_un_code_de_sortie_est_condamne(self):
        manquements = _violations('import sys\ndef finir():\n    sys.exit(1)\n')
        assert "import:sys" in manquements
        assert "appel:exit" in manquements

    def test_le_temoin_signale_toutes_les_familles(self):
        """Les trois familles de manquement sont signalees, pas une seule."""
        manquements = _violations('import time\ndef f(p):\n    print(p)\n'
                                  '    return open(p)\n')
        assert {"import:time", "appel:print", "appel:open"} <= set(manquements)


# --- 2. la reconnaissance d'un lien de navigation (looks_nav) ----------------


class TestLooksNav:
    """Les TROIS portees du marqueur (lien / ligne / cellule) et les NON-aretes."""

    def test_le_mot_cle_dans_le_texte_du_lien_est_une_arete(self):
        assert analyse.looks_nav("Suivant >>", "13-foo.ipynb", "x", False)
        assert analyse.looks_nav("Précédent", "12-foo.ipynb", "", False)
        assert analyse.looks_nav("Index", "README.md", "quelque part", False)

    def test_les_fleches_dans_le_texte_sont_des_aretes(self):
        # MGS-07c : `[← MGS-7b ...](...) · [MGS-8 ... →](...)`
        assert analyse.looks_nav("← MGS-7b LandscapeMultidim", "x.ipynb", "", False)
        assert analyse.looks_nav("MGS-8 LandscapeExplorer →", "y.ipynb", "", False)

    def test_le_marqueur_sur_la_ligne_hors_du_lien_est_une_arete(self):
        # MGS-10 : `**Série MGS** | Précédent : [MGS-9 ...](MGS-09-x.ipynb)`
        line = ("**Série MetaGeneticSharp** | Précédent : "
                "[MGS-9 - Relief Everest](MGS-09-x.ipynb) | [↑ Série MGS](README.md)")
        assert analyse.looks_nav("MGS-9 - Relief Everest", "MGS-09-x.ipynb", line, False)

    def test_le_marqueur_dans_la_cellule_est_une_arete(self):
        # Sudoku-06 : le bloc est une TABLE sous un titre.
        assert analyse.looks_nav("Sudoku-05-PSO", "Sudoku-05-PSO-CSharp.ipynb",
                                 "table row", True)
        # ... mais la portee « cellule » ne s'applique qu'aux liens RECONNUS.
        assert not analyse.looks_nav("Titre", "Autre.ipynb", "ligne", False)

    def test_la_prose_n_est_pas_une_arete(self):
        assert not analyse.looks_nav(
            "GameTheory-18c-Humour-Banc-Python.ipynb", "GameTheory-18c.ipynb",
            "voir `GameTheory-18c-Humour-Banc-Python.ipynb`", False)
        assert not analyse.looks_nav("details", "details.ipynb",
                                     "quelques details", False)

    def test_la_parite_de_jumeaux_n_est_pas_une_arete(self):
        # `| ↔ Python | [Search-03c — LDS (Python)](...)` : une reference.
        line = "| ↔ Python | [Search-03c — LDS (Python)](Search-03c-LDS.ipynb) |"
        assert not analyse.looks_nav("Search-03c — LDS (Python)",
                                     "Search-03c-LDS.ipynb", line, False)

    def test_le_mot_index_ne_suffit_pas_sur_la_ligne(self):
        # `index` est un mot de lien, mais PAS un marqueur de ligne : trop
        # frequent en prose pour y servir de repere.
        assert not analyse.looks_nav("Title", "Target.ipynb",
                                     "l'index de la liste des exercices", False)

    def test_un_marqueur_contenu_dans_un_autre_mot_n_est_pas_une_arete(self):
        # Le cas fondateur (#34770) : « inextensible » contient `next`. Le nom
        # du carnet le porte, et la phrase qui le presente aussi.
        cible = "InfoQuant-05-Intrication-Liee-Bases-Produit-Inextensibles-Python.ipynb"
        assert not analyse.looks_nav("InfoQuant-05", cible, "", False)
        assert not analyse.looks_nav(
            "InfoQuant-03", "InfoQuant-03-Codes-Python.ipynb",
            "une base produit inextensible, voir [InfoQuant-03](...)", False)
        # Mesures sur `main` : une colonne de table et un mot anglais, `prev`.
        assert not analyse.looks_nav(
            "m4", "QCPipeline-11-M4-DLinear-Vol-Research-Python.ipynb",
            "| M4 DLinear | ~22 | prevision (MSE) | 5/21 BEATS | [m4](...) |", False)
        assert not analyse.looks_nav(
            "DecInfer-07", "../DecInfer/DecInfer-07-Sequential.ipynb",
            "the prevailing charge argument, see [DecInfer-07](...)", False)
        # `prec` / `préc` : « precision » et « précis » n'annoncent rien.
        assert not analyse.looks_nav("Précision et rappel", "ML-03-Precision-Recall.ipynb",
                                     "", False)
        assert not analyse.looks_nav("Indexation", "RAG-02-Indexation.ipynb", "", False)

    def test_les_flexions_d_un_marqueur_restent_des_aretes(self):
        # Renvois de parcours ecrits a la main, releves sur `main`.
        assert analyse.looks_nav("Dynamiques-01", "Dynamiques-01.ipynb",
                                 "**Carnets suivants** : [Dynamiques-01](...)", False)
        assert analyse.looks_nav("Echelles-02", "Echelles-02.ipynb",
                                 "**La feuille précédente** — [Echelles-02](...)", False)
        assert analyse.looks_nav("A", "A.ipynb", "les jalons précédents : [A](...)", False)
        assert analyse.looks_nav("B", "B.ipynb", "la paire precedente : [B](...)", False)
        assert analyse.looks_nav("C", "C.ipynb", "the previous notebook: [C](...)", False)

    def test_un_chiffre_un_tiret_ou_un_souligne_ne_soudent_pas_un_mot(self):
        # La frontiere d'un marqueur est une LETTRE : un nom de fichier garde
        # ses marqueurs, et l'abreviation garde son point.
        assert analyse.looks_nav("Carnet 13", "13-Suivant.ipynb", "", False)
        assert analyse.looks_nav("Carnet 2", "prev_notebook.ipynb", "", False)
        assert analyse.looks_nav("Carnet 4", "04_next-step.ipynb", "", False)
        assert analyse.looks_nav("Préc.", "02-foo.ipynb", "", False)
        assert analyse.looks_nav("NEXT", "03-foo.ipynb", "", False)

    def test_les_entrees_vides(self):
        assert analyse.looks_nav("", "", "", True)
        assert not analyse.looks_nav("", "", "", False)
        assert analyse.explicit_direction("") is None


# --- 3. la DIRECTION d'un lien ----------------------------------------------


class TestDirection:
    """Le sens du parcours : par le texte du lien, puis par le repli de la ligne."""

    def test_les_chevrons_et_les_fleches_portent_une_direction(self):
        assert analyse.explicit_direction("<< GameTheory-01") == "prev"
        assert analyse.explicit_direction("GameTheory-02 >>") == "next"
        assert analyse.explicit_direction("← MGS-7b") == "prev"
        assert analyse.explicit_direction("MGS-8 →") == "next"

    def test_les_mots_de_direction_sont_reconnus(self):
        assert analyse.explicit_direction("Précédent : Sudoku-05") == "prev"
        assert analyse.explicit_direction("Suivant : Sudoku-07") == "next"

    def test_un_lien_sans_direction_n_en_a_pas(self):
        assert analyse.explicit_direction("Index de la serie") is None
        # `prec`/`préc` sont ecrits AVEC leur separateur : sans
        # lui, « precisement » serait lu comme un « precedent ».
        assert analyse.explicit_direction("precisement parle-t-on") is None

    def test_un_mot_qui_contient_un_mot_de_direction_n_en_porte_pas(self):
        # « inextensible » contient `next`, « prevision » contient `prev`.
        assert analyse.explicit_direction("InfoQuant-05 — bases inextensibles") is None
        assert analyse.explicit_direction("prevision (MSE)") is None
        assert analyse.line_direction("| prevision (MSE) | [m4](m4.ipynb) |", 19) is None
        assert analyse.line_direction("[X](X.ipynb) — base inextensible", 0) is None

    def test_les_flexions_d_un_mot_de_direction_en_portent_une(self):
        assert analyse.explicit_direction("Carnets suivants") == "next"
        assert analyse.explicit_direction("La feuille précédente") == "prev"
        assert analyse.explicit_direction("previous notebook") == "prev"
        assert analyse.explicit_direction("Préc. Sudoku-05") == "prev"
        assert analyse.explicit_direction("prec Sudoku-05") == "prev"
        assert analyse.line_direction("Carnets précédents : [X](X.ipynb)", 21) == "prev"
        assert analyse.line_direction("[X](X.ipynb) — carnets suivants", 0) == "next"

    def test_une_fleche_de_parite_n_est_pas_une_direction(self):
        # `↔` n'est ni un chevron ni une fleche de parcours.
        assert analyse.explicit_direction("↔ Python") is None
        assert analyse.explicit_direction("Suivant ↔ Python") == "next"

    def test_le_repli_de_ligne_agit_avant_ou_apres_le_lien(self):
        assert analyse.line_direction("Précédent : [X](X.ipynb)", 14) == "prev"
        assert analyse.line_direction("[X](X.ipynb) — Suivant", 0) == "next"
        assert analyse.line_direction("[X](X.ipynb) — Target", 0) is None

    def test_un_motif_injecte_change_la_reconnaissance(self):
        motif = re.compile(r"aval")
        assert analyse.explicit_direction("vers le debut", motif) is None
        assert analyse.explicit_direction("aval", motif) == "prev"


# --- 4. les aretes sortantes et les 404 de navigation -----------------------


class TestNavEdges:
    """Les aretes du graphe : ce qui est une arete, et ce qui ne l'est pas."""

    def test_une_arete_simple(self, mesure):
        nb = mesure.carnet("A", "[Suivant >>](B.ipynb)")
        mesure.carnet("B")
        aretes = analyse.nav_edges(nb, mesure.carnets[nb], mesure.contexte)
        assert aretes == [mesure.root / "Serie" / "B.ipynb"]

    def test_un_lien_qui_ne_porte_pas_de_navigation_est_ignore(self, mesure):
        nb = mesure.carnet("A", "[voir aussi](B.ipynb)")
        mesure.carnet("B")
        assert analyse.nav_edges(nb, mesure.carnets[nb], mesure.contexte) == []
        # une cellule de CODE n'est pas balayee non plus
        code = mesure.carnet("A-code")
        mesure.carnets[code] = _nb([("code", "# [Suivant >>](B.ipynb)")])
        assert analyse.nav_edges(code, mesure.carnets[code],
                                 mesure.contexte) == []

    def test_une_cible_absente_ou_non_notebook_est_ignoree(self, mesure):
        for cible in ("Absent.ipynb", "README.md"):
            nb = mesure.carnet(f"A-{cible}", f"[Suivant >>]({cible})")
            assert analyse.nav_edges(nb, mesure.carnets[nb],
                                     mesure.contexte) == []

    def test_le_dedup_preserve_l_ordre(self, mesure):
        nb = mesure.carnet("A", "[Suivant >>](B.ipynb)\n[Suivant >>](C.ipynb)\n"
                              "[Suivant >>](B.ipynb)")
        mesure.carnet("B")
        mesure.carnet("C")
        aretes = analyse.nav_edges(nb, mesure.carnets[nb], mesure.contexte)
        assert [p.name for p in aretes] == ["B.ipynb", "C.ipynb"]

    def test_un_carnet_illisible_donne_aucune_arete(self, mesure):
        assert analyse.nav_edges(mesure.root / "absent.ipynb", None,
                                  mesure.contexte) == []
        assert analyse.nav_edges(mesure.root / "Serie" / "vide.ipynb", _nb([]),
                                  mesure.contexte) == []

    def test_une_source_en_liste_et_une_source_en_chaine_donnent_la_meme_arete(
            self, mesure):
        mesure.carnet("B")
        nb_liste = mesure.carnet("A1")
        mesure.carnets[nb_liste] = _nb([("markdown", ["[Suivant >>](B.ipynb)\n"])])
        nb_chaine = mesure.carnet("A2", "[Suivant >>](B.ipynb)\n")
        assert analyse.nav_edges(nb_liste, mesure.carnets[nb_liste],
                                 mesure.contexte) == \
            analyse.nav_edges(nb_chaine, mesure.carnets[nb_chaine],
                              mesure.contexte)

    def test_une_cellule_de_navigation_rend_tous_ses_liens(self, mesure):
        # Le marqueur et les liens sont dans la MEME cellule : c'est la portee
        # « cellule » qui les reconnait.
        nb = mesure.carnet("A", "## Navigation\n| [B](B.ipynb) | [C](C.ipynb) |")
        mesure.carnet("B")
        mesure.carnet("C")
        aretes = analyse.nav_edges(nb, mesure.carnets[nb], mesure.contexte)
        assert [p.name for p in aretes] == ["B.ipynb", "C.ipynb"]


class TestBrokenNavLinks:
    """Les 404 de navigation : un lien casse qui est bien un lien de nav."""

    def test_un_404_de_nav_est_rapporte(self, mesure):
        nb = mesure.carnet("A", "[Suivant >>](Absent.ipynb)")
        liens = analyse.broken_nav_links(nb, mesure.carnets[nb], mesure.contexte)
        assert liens == [{"text": "Suivant >>", "target": "Absent.ipynb"}]

    def test_un_404_de_prose_n_est_pas_rapporte(self, mesure):
        nb = mesure.carnet("A", "[voir aussi](Absent.ipynb)")
        assert analyse.broken_nav_links(nb, mesure.carnets[nb],
                                         mesure.contexte) == []

    def test_une_cible_existante_n_est_pas_rapportee(self, mesure):
        nb = mesure.carnet("A", "[Suivant >>](B.ipynb)")
        mesure.carnet("B")
        assert analyse.broken_nav_links(nb, mesure.carnets[nb],
                                         mesure.contexte) == []

    def test_un_carnet_illisible_ne_rapporte_rien(self, mesure):
        assert analyse.broken_nav_links(mesure.root / "absent.ipynb", None,
                                         mesure.contexte) == []

    def test_deux_liens_casses_dans_le_meme_carnet(self, mesure):
        nb = mesure.carnet("A", "[Suivant >>](Absent1.ipynb)\n"
                              "[Précédent](Absent2.ipynb)")
        liens = analyse.broken_nav_links(nb, mesure.carnets[nb], mesure.contexte)
        assert [l["target"] for l in liens] == ["Absent1.ipynb", "Absent2.ipynb"]


# --- 5. les liens directionnels ---------------------------------------------


class TestChainLinks:
    """La portee du mode « chaine » : plus stricte que les aretes."""

    def test_une_direction_explicite(self, mesure):
        nb = mesure.carnet("A", "[<< Prev](Prev.ipynb) | [Next >>](Next.ipynb)")
        liens = analyse.chain_links(nb, mesure.carnets[nb], mesure.contexte)
        directions = {l["text"]: l["direction"] for l in liens}
        assert directions == {"<< Prev": "prev", "Next >>": "next"}

    def test_une_mention_de_prose_n_est_pas_une_arete(self, mesure):
        nb = mesure.carnet("A", "[le carnet d'avant](Prev.ipynb)")
        assert analyse.chain_links(nb, mesure.carnets[nb], mesure.contexte) == []

    def test_le_repli_positionnel_ne_s_apply_pas_a_une_barre_multi_liens(
            self, mesure):
        # Une barre multi-liens porte ses directions DANS les liens : le repli
        # positionnel attribuerait une direction arbitraire a un lien sans
        # marqueur (l'index deviendrait un « precedent »). Aucun n'est retenu.
        nb = mesure.carnet("A", "## Navigation\n[Index](README.md) | "
                                 "[Le carnet 04](Autre.ipynb)")
        liens = analyse.chain_links(nb, mesure.carnets[nb], mesure.contexte)
        assert liens == []

    def test_le_repli_positionnel_s_apply_a_un_lien_unique(self, mesure):
        # Le mot de direction est HORS du lien : c'est le repli positionnel
        # qui le trouve (cellule de navigation, une seule ligne).
        nb = mesure.carnet("A", "## Navigation\nPrécédent : "
                                 "[Le carnet 04](Prev.ipynb)")
        liens = analyse.chain_links(nb, mesure.carnets[nb], mesure.contexte)
        assert [l["direction"] for l in liens] == ["prev"]

    def test_une_cible_non_notebook_est_ignoree(self, mesure):
        nb = mesure.carnet("A", "[Suivant >>](README.md)")
        assert analyse.chain_links(nb, mesure.carnets[nb], mesure.contexte) == []

    def test_un_carnet_illisible_donne_aucun_lien(self, mesure):
        assert analyse.chain_links(mesure.root / "absent.ipynb", None,
                                   mesure.contexte) == []

    def test_un_motif_de_precedent_injecte_change_la_portee(self, mesure):
        nb = mesure.carnet("A", "[Prec](Prec.ipynb)")
        # le motif par defaut ne reconnait pas « Prec » seul... mais un motif
        # qui le reconnait, si.
        assert analyse.chain_links(nb, mesure.carnets[nb],
                                   mesure.contexte) == []
        liens = analyse.chain_links(nb, mesure.carnets[nb], mesure.contexte,
                                    re.compile(r"prec"))
        assert [l["direction"] for l in liens] == ["prev"]


# --- 6. les tables de README et les marches qu'elles declarent --------------


class TestReadme:
    """La lecture d'un README de serie : ses tables, et les marches declarees."""

    def test_une_table_avec_son_titre_et_ses_lignes(self):
        tables = analyse.readme_tables(
            "# Serie\n\n## Parcours\n\n| # | Notebook |\n|---|---|\n| 1 | A.ipynb |\n")
        assert len(tables) == 1
        assert tables[0]["caption"] == "Parcours"
        assert tables[0]["rows"] == ["| 1 | A.ipynb |"]

    def test_un_readme_vide_ou_sans_table_donne_aucune_table(self):
        assert analyse.readme_tables("") == []
        assert analyse.readme_tables("# Titre\n\ndu texte\n") == []

    def test_deux_tables_sont_separees(self):
        tables = analyse.readme_tables(
            "# Une\n\n| a |\n|---|\n| 1 |\n\n# Deux\n\n| b |\n|---|\n| 2 |\n")
        assert [t["caption"] for t in tables] == ["Une", "Deux"]

    def test_la_premiere_cible_est_la_marche_les_autres_sont_des_jumeaux(
            self, mesure):
        readme = mesure.root / "Serie" / "README.md"
        table = {"caption": "Parcours", "header": "| a |",
                 "rows": ["| [A](A.ipynb) | [A-CSharp](A-CSharp.ipynb) |"]}
        marche = analyse.readme_steps(readme, table, mesure.contexte)
        assert len(marche) == 1
        assert marche[0]["notebook"] == (mesure.root / "Serie" / "A.ipynb").resolve()
        assert len(marche[0]["twins"]) == 1

    def test_une_ligne_sans_notebook_ne_declaire_rien(self, mesure):
        readme = mesure.root / "Serie" / "README.md"
        table = {"caption": "Parcours", "header": "| a |",
                 "rows": ["| [Doc](Doc.md) |"]}
        assert analyse.readme_steps(readme, table, mesure.contexte) == []

    def test_une_marche_absente_est_passee(self, mesure):
        """L'absence est un FINDING, pas une raison de reordonner la chaine."""
        readme = mesure.root / "Serie" / "README.md"
        table = {"caption": "Parcours", "header": "| a |",
                 "rows": ["| [Absent](Absent.ipynb) |"]}
        marche = analyse.readme_steps(readme, table, mesure.contexte)
        assert len(marche) == 1
        assert not (mesure.root / "Serie" / "Absent.ipynb").exists()


# --- 7. le jugement de la direction d'une chaine declaree -------------------


def _chaine(mesure, barre=None):
    """Une serie de trois marches, avec la barre de navigation voulue.

    Le parametre `barre` vaut None ou une liste de couples (nom, texte).
    """
    for nom in ("A", "B", "C"):
        mesure.carnet(nom)
    for nom, texte in barre or []:
        mesure.barre(nom, texte)
    readme = mesure.readme(
        "# Serie\n\n## Parcours\n\n| # | Notebook |\n|---|---|\n"
        "| 1 | [A](A.ipynb) |\n| 2 | [B](B.ipynb) |\n| 3 | [C](C.ipynb) |\n")
    return readme, mesure.tables_of(readme)[0]


class TestCheckSeriesChain:
    """Le jugement de la DIRECTION declaree par le README."""

    def test_une_chaine_conforme_ne_donne_aucun_finding(self, mesure):
        readme, table = _chaine(mesure, [
            ("A", "[Suivant >>](B.ipynb)"),
            ("B", "[<< A](A.ipynb) | [Suivant >>](C.ipynb)"),
            ("C", "[<< B](B.ipynb)"),
        ])
        assert analyse.check_series_chain(readme, table, mesure.contexte) == []
        vide = {"caption": "", "header": "", "rows": []}
        assert analyse.check_series_chain(readme, vide, mesure.contexte) == []

    def test_une_marche_sans_arrete_signalee(self, mesure):
        readme, table = _chaine(mesure, [
            ("A", "[Suivant >>](B.ipynb)"),
            ("C", "[<< B](B.ipynb)"),
        ])
        kinds = {f["kind"] for f in analyse.check_series_chain(
            readme, table, mesure.contexte)}
        assert "chain_no_next" in kinds
        assert "chain_no_prev" in kinds

    def test_un_precedent_qui_saute_une_marche_est_signale(self, mesure):
        readme, table = _chaine(mesure, [
            ("A", "[Suivant >>](B.ipynb)"),
            ("B", "[Suivant >>](C.ipynb)"),
            ("C", "[<< A](A.ipynb)"),
        ])
        findings = analyse.check_series_chain(readme, table, mesure.contexte)
        assert "chain_prev_wrong" in {f["kind"] for f in findings}
        wrong = [f for f in findings if f["kind"] == "chain_prev_wrong"][0]
        assert wrong["series"] == "Serie"
        assert wrong["expected"].endswith("B.ipynb")

    def test_un_suivant_qui_vise_ailleurs_est_signale(self, mesure):
        readme, table = _chaine(mesure, [
            ("A", "[Suivant >>](C.ipynb)"),
            ("B", "[<< A](A.ipynb) | [Suivant >>](C.ipynb)"),
            ("C", "[<< B](B.ipynb)"),
        ])
        findings = analyse.check_series_chain(readme, table, mesure.contexte)
        assert any(f["kind"] == "chain_next_wrong" for f in findings)

    def test_une_marche_manquante_est_signalee(self, mesure):
        mesure.carnet("A")
        readme = mesure.readme(
            "# Serie\n\n## Parcours\n\n| # | Notebook |\n|---|---|\n"
            "| 1 | [A](A.ipynb) |\n| 2 | [Absent](Absent.ipynb) |\n")
        findings = analyse.check_series_chain(readme, mesure.tables_of(readme)[0],
                                              mesure.contexte)
        assert any(f["kind"] == "chain_step_missing" for f in findings)


# --- 8. le mode « chaine d'une serie » : la selection du tableau ------------

DEUX_TABLEAUX = (
    "# Serie\n\n## Parcours\n\n| # | Notebook |\n|---|---|\n"
    "| 1 | [A](A.ipynb) |\n| 2 | [B](B.ipynb) |\n"
    "\n## Catalogue\n\n| # | Notebook |\n|---|---|\n"
    "| 1 | [A](A.ipynb) |\n| 2 | [C](C.ipynb) |\n")


class TestRunSeriesChain:
    """Le choix du tableau qui declare l'ordre : on ne devine pas."""

    def test_un_readme_introuvable_donne_une_erreur(self, mesure):
        report, rc, errors = analyse.run_series_chain(
            ["Serie/absente.md"], None, mesure.contexte)
        assert rc == 2
        assert errors and "README introuvable" in errors[0]
        assert report["chains"] == []
        # plusieurs README : chacun est traite, dans l'ordre
        readme_a, _ = _chaine(mesure)
        report, rc, errors = analyse.run_series_chain(
            [str(readme_a), str(mesure.root / "absent.md")], None,
            mesure.contexte)
        assert rc == 2
        assert len(report["chains"]) == 1
        assert len(errors) == 1

    def test_un_readme_sans_tableau_donne_une_erreur(self, mesure):
        mesure.readme("# Titre\n")
        report, rc, errors = analyse.run_series_chain(
            [str(mesure.root / "Serie" / "README.md")], None, mesure.contexte)
        assert rc == 2
        assert errors and "aucun tableau de carnets" in errors[0]

    def test_un_tableau_ambigu_exige_un_selecteur(self, mesure):
        readme = mesure.readme(DEUX_TABLEAUX)
        report, rc, errors = analyse.run_series_chain([str(readme)], None,
                                                       mesure.contexte)
        assert rc == 2
        assert errors and "--chain-table est obligatoire" in errors[0]

    def test_un_selecteur_qui_ne_correspond_pas_donne_une_erreur(self, mesure):
        readme, _ = _chaine(mesure)
        report, rc, errors = analyse.run_series_chain(
            [str(readme)], "Introuvable", mesure.contexte)
        assert rc == 2
        assert errors and "aucun tableau ne correspond" in errors[0]
        assert "candidats" in errors[0]

    def test_un_selecteur_qui_choisit_plusieurs_tableaux_donne_une_erreur(
            self, mesure):
        readme = mesure.readme(DEUX_TABLEAUX.replace(
            "## Catalogue", "## Parcours avance"))
        report, rc, errors = analyse.run_series_chain(
            [str(readme)], "Parcours", mesure.contexte)
        assert rc == 2
        assert errors and "selectionne" in errors[0]

    def test_un_selecteur_qui_choisit_une_table_donne_le_bon_tableau(
            self, mesure):
        readme = mesure.readme(DEUX_TABLEAUX)
        report, rc, errors = analyse.run_series_chain(
            [str(readme)], "Parcours", mesure.contexte)
        assert report["chains"][0]["table"] == "Parcours"
        assert report["chains"][0]["steps"] == ["Serie/A.ipynb", "Serie/B.ipynb"]

    def test_une_chaine_conforme_donne_le_code_zero(self, mesure):
        readme, _ = _chaine(mesure, [
            ("A", "[Suivant >>](B.ipynb)"),
            ("B", "[<< A](A.ipynb) | [Suivant >>](C.ipynb)"),
            ("C", "[<< B](B.ipynb)"),
        ])
        report, rc, errors = analyse.run_series_chain([str(readme)], None,
                                                       mesure.contexte)
        assert rc == 0, errors
        assert report["findings"] == []
        assert len(report["chains"][0]["steps"]) == 3

    def test_une_chaine_non_conforme_donne_le_code_un(self, mesure):
        readme, _ = _chaine(mesure)
        report, rc, errors = analyse.run_series_chain([str(readme)], None,
                                                       mesure.contexte)
        assert rc == 1
        assert report["findings"]


# --- 9. le jugement d'atteignable, serie par serie --------------------------


class TestAnalyse:
    """Le jugement du graphe : les quatre verdicts et leurs annexes."""

    def test_une_serie_saine_ne_donne_aucun_finding(self, mesure):
        a, b = mesure.carnet("A"), mesure.carnet("B")
        report = analyse.analyse({a: set(), b: {a}}, {a: [b], b: []},
                                 {mesure.root / "Serie": [a, b]},
                                 mesure.contexte)
        assert report["findings"] == []
        assert report["series"][0]["entries"] == ["Serie/A.ipynb"]
        assert report["series"][0]["basis"] == ["Serie/A.ipynb"]
        assert report["series"][0]["wrapped"] is False

    def test_les_entrees_orphelines_sont_signalees(self, mesure):
        """Une serie a PLUS D'UNE entree : chaque entree est un orphelin."""
        a, b, c = (mesure.carnet(n) for n in ("A", "B", "C"))
        report = analyse.analyse({a: set(), b: {a}, c: set()},
                                 {a: [b], b: [], c: []},
                                 {mesure.root / "Serie": [a, b, c]},
                                 mesure.contexte)
        orphelines = [f["notebook"] for f in report["findings"]
                      if f["kind"] == "orphan_entry"]
        assert orphelines == ["Serie/A.ipynb", "Serie/C.ipynb"]
        # les findings sont tries par (kind, notebook) : le baseline est stable
        cles = [(f["kind"], f["notebook"]) for f in report["findings"]]
        assert cles == sorted(cles)

    def test_un_carnet_inaatteignable_est_signale(self, mesure):
        # DEUX cycles disjoints : la serie est bouclee, elle est jugee depuis
        # UN depart -- l'autre cycle reste inatteignable.
        a, b, c, d = (mesure.carnet(n) for n in ("01", "02", "03", "04"))
        report = analyse.analyse({a: {b}, b: {a}, c: {d}, d: {c}},
                                 {a: [b], b: [a], c: [d], d: [c]},
                                 {mesure.root / "Serie": [a, b, c, d]},
                                 mesure.contexte)
        inatteignables = [f["notebook"] for f in report["findings"]
                          if f["kind"] == "unreachable"]
        assert inatteignables == ["Serie/03.ipynb", "Serie/04.ipynb"]

    def test_une_chaine_bouclee_est_jugee_comme_telle(self, mesure):
        a, b = mesure.carnet("A"), mesure.carnet("B")
        report = analyse.analyse({a: {b}, b: {a}}, {a: [b], b: [a]},
                                 {mesure.root / "Serie": [a, b]},
                                 mesure.contexte)
        assert report["wrapped"] == [{"series": "Serie", "notebooks": 2}]
        assert report["findings"] == []

    def test_un_dossier_non_navigable_est_ecarte_et_publie(self, mesure):
        a, b = mesure.carnet("A"), mesure.carnet("B")
        report = analyse.analyse({a: set(), b: set()}, {a: [], b: []},
                                 {mesure.root / "Serie": [a, b]},
                                 mesure.contexte)
        assert report["not_judged"][0]["reason"] == "no_internal_nav_edge"
        assert report["not_judged"][0]["notebooks"] == 2

    def test_une_serie_d_un_seul_carnet_est_ecartee(self, mesure):
        a = mesure.carnet("A")
        report = analyse.analyse({a: set()}, {a: []},
                                 {mesure.root / "Serie": [a]}, mesure.contexte)
        assert report["not_judged"][0]["reason"] == "series_single_notebook"

    def test_un_graphe_vide_donne_un_rapport_vide(self, mesure):
        report = analyse.analyse({}, {}, {}, mesure.contexte)
        assert report == {"findings": [], "wrapped": [], "not_judged": [],
                          "series": []}

    def test_une_ancre_externe_est_publiee_sans_etre_un_finding(self, mesure):
        a, b = mesure.carnet("A"), mesure.carnet("B")
        autre = mesure.ecrire(mesure.root / "Autre" / "X.ipynb", "rien")
        report = analyse.analyse({a: {autre}, b: {a}}, {a: [b], b: []},
                                 {mesure.root / "Serie": [a, b]},
                                 mesure.contexte)
        ancres = report["series"][0]["externally_anchored"]
        assert ancres and ancres[0]["notebook"] == "Serie/A.ipynb"
        assert ancres[0]["sources"] == ["Autre/X.ipynb"]
        assert report["findings"] == []

    def test_un_depart_de_chaine_independant_est_signale(self, mesure):
        # A est une entree ; B et C ne pointent que l'un vers l'autre.
        a, b, c = (mesure.carnet(n) for n in ("A", "B", "C"))
        report = analyse.analyse({a: set(), b: {c}, c: {b}},
                                 {a: [], b: [c], c: [b]},
                                 {mesure.root / "Serie": [a, b, c]},
                                 mesure.contexte)
        independantes = [f for f in report["findings"]
                         if f["kind"] == "independent_chain"]
        assert independantes
        assert independantes[0]["series"] == "Serie"

    def test_le_predecesseur_declare_de_l_entree_unique_est_publie(self, mesure):
        # A est l'entree unique ; elle porte un lien « precedent » vers B.
        a, b = mesure.carnet("A"), mesure.carnet("B")
        mesure.barre("A", "[<< B](B.ipynb)")
        report = analyse.analyse({a: set(), b: {a}}, {a: [b], b: []},
                                 {mesure.root / "Serie": [a, b]},
                                 mesure.contexte)
        assert report["series"][0]["entry_predecessors"] == ["Serie/B.ipynb"]


# --- 10. le parcours en largeur ---------------------------------------------


class TestReachableFrom:
    """Le parcours en largeur qui etablit l'atteignable."""

    def test_le_parcours_suit_les_aretes_et_termine(self):
        a, b = object(), object()
        assert analyse.reachable_from([a], {a: [b]}) == {a, b}
        assert analyse.reachable_from([a], {a: [b], b: [a]}) == {a, b}

    def test_le_parcours_une_entree_vide_ou_une_arete_manquante(self):
        assert analyse.reachable_from([], {"a": ["b"]}) == set()
        a = object()
        assert analyse.reachable_from([a], {}) == {a}
