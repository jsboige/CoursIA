"""Tests du module pur `scripts/notebook_tools/prose_claims_findings.py`.

Tranche T7 de #26364 : la COUCHE DE CONSTAT des claims quantitatives a
quitte l'organe `check_prose_quantitative_claims.py` pour un module PUR. Ce
fichier verrouille le COMPORTEMENT du module : ce qui est constaté, ce qui
ne l'est pas, et le fait que le module ne parle a PERSONNE.

Les tests portent sur des FONCTIONS PURES : ils n'ont besoin ni du disque,
ni du reseau, ni d'un carnet reel -- les entrées sont des textes, des
diff, des lignes de JSON. C'est ce qui permet de rejouer la suite hors
ligne, en quelques secondes.

Trois familles :

* le CONSTAT ligne a ligne (`findings_in_text`, `is_domain_model_quantity`) :
  ce qui se signale, et ce qui ne se signale pas -- le modèle mathématique
  n'est pas un compteur d'artefacts, la ligne de pacing pedagogique n'est
  pas une duree machine, l'allowlist motivee ne protege que son propre
  span ;
* les CARTES (`non_prose_lines`, `added_lines`, `is_ipynb_prose_line`) :
  ce qui n'est pas de la prose, et la numérotation des lignes ajoutees ;
* la PURETE, vérifiée sur l'ARBRE SYNTAXIQUE du module -- avec un TEMOIN
  NEGATIF : une source sabotee doit être signalee, sinon le contrôle ne
  prouverait rien.
"""

from __future__ import annotations

import ast
import re
import sys
from pathlib import Path
from typing import NamedTuple

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import prose_claims_findings as pcf  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[3]
MODULE = REPO_ROOT / "scripts" / "notebook_tools" / "prose_claims_findings.py"

#: Une exemption factice, de la même forme que celle de l'organe : le module
#: ne connait pas la classe `ArtifactExemption`, il lit `.path` et `.motif`.
class Exemption(NamedTuple):
    path: str
    motif: re.Pattern[str]


TOUTES = {"artifact", "machine", "env", "stochastic", "structural"}


# --------------------------------------------------------------------------- #
#  1. La PURETE du module, vérifiée sur son arbre syntaxique
# --------------------------------------------------------------------------- #

#: Ce qu'un module pur ne fait JAMAIS : ni horloge, ni disque, ni reseau, ni
#: processus, ni journal, ni code de sortie.
MODULES_INTERDITS = {
    "time", "subprocess", "urllib", "requests", "socket", "datetime",
    "os", "sys", "shutil", "pathlib", "logging", "http", "ftplib",
}
APPELS_INTERDITS = {"print", "open", "sleep", "exit", "exec", "eval", "input"}


def _violations(source: str) -> list[str]:
    """Liste les entorses a la purete d'une source donnée.

    La lecture se fait sur l'ARBRE SYNTAXIQUE, pas sur le texte : la
    docstring du module parle de `git diff` pour dire ce que le module ne
    fait PAS, et un tri par motif la confondrait avec un appel reel.
    """
    trouvees: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                if alias.name.split(".")[0] in MODULES_INTERDITS:
                    trouvees.append(f"import {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                trouvees.append(f"from {noeud.module} import ...")
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                trouvees.append(f"appel {nom}()")
            if nom.endswith(".read_text") or nom.endswith(".write_text"):
                trouvees.append(f"appel {nom}()")
    return trouvees


def test_le_module_ne_manque_a_aucune_purete():
    """Le module de constat ne lit rien, n'ecrit rien, ne lance rien.

    C'est ce qui permet de le tester hors ligne, sur des textes enregistres.
    """
    assert _violations(MODULE.read_text(encoding="utf-8")) == []


def test_le_controle_de_purete_mord_sur_une_source_sabotee():
    """TEMOIN NEGATIF : le contrôle doit voir une source qui parle a PERSONNE.

    Sans ce témoin, un « aucune violation » ne prouverait rien : il
    prouverait que le contrôle est AVEUGLE. La source sabotee ci-dessous
    lit un fichier, importe un module interdit et imprime : les trois
    entorses doivent être vues.
    """
    sabotee = """
import subprocess
from pathlib import Path


def Lire(fichier):
    print("je parle")
    return Path(fichier).read_text()
"""
    violations = _violations(sabotee)
    assert "import subprocess" in violations
    assert "from pathlib import ..." in violations
    assert "appel print()" in violations
    assert any(".read_text()" in v for v in violations)


def test_le_module_ne_demande_que_de_l_etude_du_constat():
    """Les seuls imports du module sont `re` et `typing` : rien d'autre.

    Un module de constat qui importerait `os` ou `subprocess` ouvrirait
    la porte du disque et du processus -- c'est le même contrôle, vu par
    l'autre bout : la liste des imports, pas les entorses.
    """
    arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
    importes: set[str] = set()
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            importes.update(a.name.split(".")[0] for a in noeud.names)
        elif isinstance(noeud, ast.ImportFrom):
            importes.add((noeud.module or "").split(".")[0])
    assert importes == {"__future__", "re", "typing"}


def test_le_module_est_deterministe():
    """Memes entrées, memes sorties : le module ne tire rien du monde.

    Ni horloge, ni aleatoire, ni ordre dependant d'un etat exterieur.
    """
    texte = "Le carnet compte 140 lignes et dure 24 ms (NumPy 2.2.6)."
    premier = pcf.findings_in_text(texte, "doc.md", TOUTES)
    second = pcf.findings_in_text(texte, "doc.md", TOUTES)
    assert premier == second


# --------------------------------------------------------------------------- #
#  2. Le CONSTAT ligne a ligne
# --------------------------------------------------------------------------- #


@pytest.mark.parametrize(
    "texte,attendu",
    [
        ("Le carnet compte 140 lignes.", ["140 lignes"]),
        ("~525 lignes de prose", ["~525 lignes"]),
        ("**224** notebooks", ["**224** notebooks"]),
        ("87 cellules de code", ["87 cellules"]),
        ("Le fichier a 3 modules", ["3 modules"]),
    ],
)
def test_le_compteur_artifact_est_signale(texte, attendu):
    assert pcf.findings_in_text(texte, "doc.md", {"artifact"}) == [
        ("doc.md", "artifact", m) for m in attendu
    ]


@pytest.mark.parametrize(
    "texte",
    [
        "Quatre joueurs autour de la table.",
        "La suite de Fibonacci compte 21 termes.",
        "Il y a 0 sorry dans la preuve.",
        "Voir #5101 pour le contexte.",
    ],
)
def test_le_compteur_artifact_egargne_ce_qui_ne_compte_pas(texte):
    assert pcf.findings_in_text(texte, "doc.md", {"artifact"}) == []


def test_les_classes_sont_independantes():
    """Chaque classe ne voit que ce qui la concerne."""
    texte = "Le carnet compte 140 lignes et le run dure 24 ms."
    assert [c for _l, c, _s in pcf.findings_in_text(texte, "doc.md", {"artifact"})] == [
        "artifact"
    ]
    assert [c for _l, c, _s in pcf.findings_in_text(texte, "doc.md", {"machine"})] == [
        "machine"
    ]
    assert pcf.findings_in_text(texte, "doc.md", {"env"}) == []


def test_les_quatre_classes_rendent_leurs_constats():
    """Un texte qui porte les quatre classes rend quatre constats."""
    texte = "140 lignes, 24 ms, NumPy 2.2.6, fitness 41.71"
    constats = pcf.findings_in_text(texte, "doc.md", TOUTES - {"structural"})
    classes = sorted(c for _l, c, _s in constats)
    assert classes == ["artifact", "env", "machine", "stochastic"]


def test_la_classe_structural_est_inventoriee_sans_echec():
    """structural est LEGITIME : il est constate, mais le module ne decide rien.

    Le module rend un constat ; c'est l'organe qui sait qu'un speedup
    deterministe ne fait jamais echouer.
    """
    constats = pcf.findings_in_text("Le speedup est de 2.78e24x.", "doc.md", {"structural"})
    assert constats == [("doc.md", "structural", "2.78e24x")]


def test_le_stochastique_exige_le_mot_cle_sur_la_meme_ligne():
    """La ligne est l'unite de co-occurrence : le mot-cle et le nombre."""
    assert pcf.findings_in_text("fitness 41.71 final", "loc", {"stochastic"}) == [
        ("loc", "stochastic", "41.71")
    ]
    assert pcf.findings_in_text("41.71 final sans contexte", "loc", {"stochastic"}) == []


def test_la_ligne_de_pacing_pedagogique_est_exoneree_de_la_machine():
    """« Duree estimee : 50 minutes » est un effort demande, pas une mesure.

    La ligne entiere est exoneree de la classe machine -- et des AUTRES
    classes elle ne l'est pas.
    """
    texte = "### Duree estimee : 50 minutes pour ce notebook"
    assert pcf.findings_in_text(texte, "loc", {"machine"}) == []
    assert pcf.findings_in_text(texte, "loc", {"artifact", "env", "stochastic"}) == []


def test_les_blocs_generes_ne_portent_pas_de_constat():
    """Un bloc genere a le droit de porter des chiffres : c'est son role."""
    for marqueur in pcf.GENERATED_MARKERS:
        texte = f"{marqueur} : 140 lignes et 24 ms"
        assert pcf.findings_in_text(texte, "doc.md", {"artifact", "machine"}) == []


def test_une_entree_vide_ne_rend_rien():
    """Un texte vide, un texte sans saut de ligne : aucun constat."""
    assert pcf.findings_in_text("", "doc.md", TOUTES) == []
    assert pcf.findings_in_text("\n\n\n", "doc.md", TOUTES) == []


def test_la_localisation_dune_cellule_de_carnet_est_conservee():
    """La localisation revient telle quelle : elle porte l'index de cellule."""
    assert pcf.findings_in_text("140 lignes", "carnet.ipynb MD[3]", {"artifact"}) == [
        ("carnet.ipynb MD[3]", "artifact", "140 lignes")
    ]


def test_le_chemin_du_fichier_selectionne_les_exemptions():
    """L'exemption ne s'applique qu'au fichier qu'elle NOMME."""
    exemption = Exemption("docs/mesure.md", re.compile(r"24 470 cellules"))
    texte = "24 470 cellules au 2026-08-06"
    assert pcf.findings_in_text(
        texte, "autre.md", {"artifact"}, exemptions=[exemption]
    ) == [("autre.md", "artifact", "470 cellules")]
    assert pcf.findings_in_text(
        texte, "docs/mesure.md", {"artifact"}, exemptions=[exemption]
    ) == []


def test_une_exemption_ne_protecte_que_son_span():
    """Le span est ce qui rend l'exemption BORDEE : un compteur voisin reste flague."""
    exemption = Exemption("docs/mesure.md", re.compile(r"24 470 cellules"))
    texte = "24 470 cellules et 87 cellules"
    constats = pcf.findings_in_text(
        texte, "docs/mesure.md", {"artifact"}, exemptions=[exemption]
    )
    assert constats == [("docs/mesure.md", "artifact", "87 cellules")]


def test_sans_exemption_le_meme_texte_est_signale():
    """La table d'exemptions est une donnée recue : vide, elle n'exempte rien."""
    texte = "24 470 cellules au 2026-08-06"
    assert pcf.findings_in_text(texte, "docs/mesure.md", {"artifact"}) == [
        ("docs/mesure.md", "artifact", "470 cellules")
    ]


# --------------------------------------------------------------------------- #
#  3. Le MODÈLE mathématique n'est pas un compteur d'artefacts
# --------------------------------------------------------------------------- #


def _compte_artifact(line: str):
    """Le premier compteur d'artefact d'une ligne, s'il y en a un."""
    for m in pcf.COUNT_RE.finditer(line):
        return m
    return None


@pytest.mark.parametrize(
    "ligne",
    [
        "Le carnet presente 81 cellules de la grille de sudoku.",
        "Une grille de sudoku de 81 cellules.",
        "Le couverture max = 729 lignes x 9 colonnes.",
        "La matrice de donnees a 8 colonnes x 81 lignes maximum.",
        "La matrice compte 729 lignes, une par couple cellule-valeur.",
        "La grille comporte 8 lignes, 3 colonnes.",
    ],
)
def test_le_modele_mathematique_n_est_pas_signale(ligne):
    """Un nombre RELATIONNEL décrit un modèle, pas un etat du depot."""
    m = _compte_artifact(ligne)
    assert m is not None, "la ligne doit porter un compteur d'artefact"
    assert pcf.is_domain_model_quantity(ligne, m) is True
    assert pcf.findings_in_text(ligne, "doc.md", {"artifact"}) == []


@pytest.mark.parametrize(
    "ligne",
    [
        "Le carnet compte 140 lignes.",
        "Le CSV compte 51 561 lignes.",
        "Le notebook contient 87 cellules.",
    ],
)
def test_un_inventaire_attribue_a_un_artefact_reste_signale(ligne):
    """Un nombre attribue a un ARTEFACT reste signale, même dans une phrase
    qui parle aussi d'un modèle : l'exemption ne porte que sur son span."""
    m = _compte_artifact(ligne)
    assert m is not None
    assert pcf.is_domain_model_quantity(ligne, m) is False
    assert pcf.findings_in_text(ligne, "doc.md", {"artifact"}) != []


# --------------------------------------------------------------------------- #
#  4. La CARTE des lignes non-prose d'un carnet
# --------------------------------------------------------------------------- #

CARNET_NON_PROSE = """{
 "cells": [
  {
   "cell_type": "markdown",
   "source": [
    "Le carnet compte 140 lignes."
   ]
  },
  {
   "cell_type": "code",
   "source": [
    "def f():",
    "    \"\"\"forward 1 ligne.\"\"\""
   ],
   "outputs": [
    {
     "output_type": "stream",
     "text": [
      "Angel.lean 65 lignes"
     ]
    }
   ]
  }
 ],
 "metadata": {},
 "nbformat": 4
}"""


def test_le_bloc_outputs_est_hors_prose():
    """La charge utile d'une sortie ressemble a de la prose : le bloc la separe."""
    inside = pcf.non_prose_lines(CARNET_NON_PROSE)
    # le source de la cellule CODE est hors prose (lignes 12 et 13)...
    assert {12, 13} <= inside, sorted(inside)
    # ... et la charge utile de sortie aussi (lignes 16 a 21)
    assert {16, 17, 18, 19, 20, 21} <= inside, sorted(inside)


def test_le_source_markdown_reste_de_la_prose():
    """La prose visee est le source d'une cellule MARKDOWN, rien d'autre."""
    inside = pcf.non_prose_lines(CARNET_NON_PROSE)
    # la ligne 6 porte le source markdown : elle n'est PAS dans la carte
    assert 6 not in inside


def test_un_texte_sans_carnet_ne_donne_aucune_ligne():
    """Un texte qui n'est pas un carnet : aucune region non-prose."""
    assert pcf.non_prose_lines("") == set()
    assert pcf.non_prose_lines("une simple phrase") == set()


def test_un_bloc_outputs_vide_ne_consume_pas_le_reste():
    """Un `"outputs": []` se referme sur sa propre ligne.

    C'est le `\\s*$` final du motif qui est load-bearing : l'ouvrir
    avalerait tout le reste du fichier.
    """
    carnet = '{"outputs": [],\n "source": ["140 lignes"],\n "autre": 1}'
    inside = pcf.non_prose_lines(carnet)
    assert inside == set()


# --------------------------------------------------------------------------- #
#  5. Les LIGNES AJOUTEES d'un diff
# --------------------------------------------------------------------------- #

DIFF = """diff --git a/doc.md b/doc.md
--- a/doc.md
+++ b/doc.md
@@ -10,0 +11,2 @@
+Le carnet compte 140 lignes.
+Une autre ligne ajoutee.
diff --git a/carnet.ipynb b/carnet.ipynb
--- a/carnet.ipynb
+++ b/carnet.ipynb
@@ -3,0 +4,1 @@
+"source": ["140 lignes"]
diff --git a/script.py b/script.py
--- a/script.py
+++ b/script.py
@@ -1,0 +2 @@
+print("140 lignes")
"""


def test_le_diff_rend_les_lignes_ajoutees_des_deux_extensions():
    """Seuls les .md et les .ipynb sont concernes : le .py n'est pas de la prose."""
    lignes = pcf.added_lines(DIFF)
    assert [(rel, num) for rel, num, _t in lignes] == [
        ("doc.md", 11),
        ("doc.md", 12),
        ("carnet.ipynb", 4),
    ]
    assert lignes[0][2] == "Le carnet compte 140 lignes."


def test_le_diff_renumerote_a_partir_de_l_entete_de_hunk():
    """Le numéro de depart du hunk ancre la numérotation du fichier nouveau."""
    lignes = pcf.added_lines(DIFF)
    assert [num for _rel, num, _t in lignes] == [11, 12, 4]


def test_un_diff_sans_ajout_ne_rend_rien():
    """Un diff qui ne porte que des suppressions ne rend aucune ligne."""
    diff = "diff --git a/doc.md b/doc.md\n--- a/doc.md\n+++ b/doc.md\n@@ -1,2 +1,0 @@\n-une ligne retiree\n"
    assert pcf.added_lines(diff) == []


def test_un_diff_vide_ne_rend_rien():
    assert pcf.added_lines("") == []


def test_les_lignes_de_diff_sans_numerotation_ne_sont_pas_des_ajouts():
    """Les lignes de contexte et les entetes de fichier ne sont pas des ajouts."""
    diff = "diff --git a/doc.md b/doc.md\n--- a/doc.md\n+++ b/doc.md\n@@ -1,2 +1,3 @@\n contexte\n+ajout\n autre contexte\n"
    lignes = pcf.added_lines(diff)
    assert [t for _rel, _num, t in lignes] == ["ajout"]


# --------------------------------------------------------------------------- #
#  6. Ce qui est de la PROSE dans un .ipynb
# --------------------------------------------------------------------------- #


@pytest.mark.parametrize(
    "ligne,attendu",
    [
        ('  "source": ["Le carnet compte 140 lignes."]', True),
        ('  "source": "une seule chaine"', True),
        ('  "notes": "14/14 cells executed."', False),
        ('  "output_type": "stream",', False),
        ('  "execution_count": 3,', False),
        ('  "outputs": [', False),
        ("  \"metadata\": {", False),
        ("  une ligne qui n'est pas du JSON", False),
    ],
)
def test_la_prose_d_un_carnet_se_reconnait(ligne, attendu):
    """Dans un .ipynb, seule une valeur de \"source\" est de la prose."""
    assert pcf.is_ipynb_prose_line(ligne) is attendu


def test_une_ligne_vide_n_est_pas_de_la_prose():
    assert pcf.is_ipynb_prose_line("") is False


# --------------------------------------------------------------------------- #
#  7. Le REGROUPEMENT des constats
# --------------------------------------------------------------------------- #


def test_le_regroupement_par_classe_suit_l_ordre_des_constats():
    """L'ordre d'insertion suit l'ordre des constats : l'affichage est stable."""
    constats = [
        ("a.md", "artifact", "140 lignes"),
        ("b.ipynb MD[1]", "artifact", "87 cellules"),
        ("a.md", "machine", "24 ms"),
    ]
    par_classe = pcf.group_by_class(constats)
    assert list(par_classe) == ["artifact", "machine"]
    assert list(par_classe["artifact"]) == ["a.md", "b.ipynb"]
    assert par_classe["artifact"]["b.ipynb"] == ["87 cellules"]


def test_le_regroupement_par_fichier_ignore_la_cellule():
    """La partie fichier de la localisation est le chemin de regroupement."""
    par_fichier = pcf.group_by_file([("b.ipynb MD[1]", "artifact", "87 cellules")])
    assert par_fichier == {"b.ipynb": ["87 cellules"]}


def test_un_regroupement_sur_rien_ne_rend_rien():
    assert pcf.group_by_class([]) == {}
    assert pcf.group_by_file([]) == {}


# --------------------------------------------------------------------------- #
#  8. Les fichiers GÉNÉRÉS et les blocs du catalogue
# --------------------------------------------------------------------------- #


@pytest.mark.parametrize(
    "texte,attendu",
    [
        ("<!-- fichier genere -->\n\nLe carnet compte 140 lignes.", True),
        ("Ce fichier est automatically generated.\n140 lignes", True),
        ("Do not edit this file by hand\n140 lignes", True),
        ("# Un titre\n\nLe carnet compte 140 lignes.", False),
    ],
)
def test_un_fichier_generé_est_reconnu(texte, attendu):
    """Un fichier qui se declare genere a le droit de porter des chiffres."""
    assert pcf.declares_generated(texte) is attendu


def test_un_bloc_de_catalogue_est_neutralise():
    """Le contenu d'un bloc regénéré ne porte pas de constat."""
    texte = (
        "Avant\n<!-- CATALOG-STATUS:START -->\n140 lignes et 24 ms\n"
        "<!-- CATALOG-STATUS:END -->\nApres"
    )
    neutralise = pcf.neutralize_catalog_block(texte)
    assert "140 lignes" not in neutralise
    assert "CATALOG-STATUS" not in neutralise
    assert neutralise.startswith("Avant")
    assert neutralise.endswith("Apres")


def test_un_texte_sans_marqueur_est_rendu_tel_quel():
    texte = "Le carnet compte 140 lignes."
    assert pcf.neutralize_catalog_block(texte) == texte


# --------------------------------------------------------------------------- #
#  9. L'ORGANE continue d'exposer les noms extraits
# --------------------------------------------------------------------------- #


def test_l_organe_expose_toujours_les_noms_extraits():
    """Les consommateurs de l'organe lisent l'organe : les noms y restent.

    C'est la garantie de la tranche : l'organe ne perd pas sa surface
    publique, même si la decision vit dans le module.
    """
    sys.path.insert(0, str(MODULE.parent))
    import check_prose_quantitative_claims as cqc

    for nom in (
        "scan_all",
        "scan_diff",
        "_findings_in_text",
        "_emit_grouped",
        "_ipynb_non_prose_lines",
        "_is_domain_model_quantity",
    ):
        assert hasattr(cqc, nom), nom


def test_l_organe_delegue_le_constat_au_module():
    """L'organe et le module rendent le MEME constat sur le même texte."""
    sys.path.insert(0, str(MODULE.parent))
    import check_prose_quantitative_claims as cqc

    texte = "Le carnet compte 140 lignes et dure 24 ms."
    assert cqc._findings_in_text(texte, "doc.md", {"artifact", "machine"}) == (
        pcf.findings_in_text(texte, "doc.md", {"artifact", "machine"})
    )


def test_l_organe_delegue_la_carte_des_lignes_non_prose():
    """L'organe LIT le fichier, le module DÉCIDE de la carte."""
    sys.path.insert(0, str(MODULE.parent))
    import check_prose_quantitative_claims as cqc

    assert cqc._ipynb_non_prose_lines.__doc__
    assert "PROSE" in (cqc._ipynb_non_prose_lines.__doc__ or "")
