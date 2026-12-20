"""Tests unitaires du module PUR de preuve quantitative (#26364, tranche T7).

`scripts/ci/markdown_claims_quantitative.py` porte la COUCHE DE PREUVE du
garde `scripts/check_markdown_claims_output.py` : répondre à la question
"la valeur annoncée dans la prose est-elle réellement PRUVÉE par la sortie
du carnet ?".

Le module est PUR : il reçoit du texte ou des structures déjà lues, et rend
des structures -- aucune lecture de fichier, aucun appel réseau, aucune
écriture, aucun code de sortie. Ces tests pinnent ses cinq prédicats :

* la valeur présente EXACTEMENT dans la sortie ;
* la valeur APPROCHÉE (arrondi, préfixe de magnitude) ;
* la CELLULE ANCRÉE que le paragraphe nomme ;
* la valeur DÉRIVÉE DE LA PROSE (opération écrite, taux, écart) ;
* la valeur MONÉTAIRE (un prix est un fait externe documenté).

Et, surtout, la preuve ABSENTE : le cas où la preuve ne doit PAS être
accordée. Une preuve trop généreuse est un faux verdict ; une preuve trop
stricte est un faux positif. Les deux faces sont testées.

Run: python -m pytest scripts/tests/test_markdown_claims_quantitative.py
"""
from __future__ import annotations

import ast
import sys
from decimal import Decimal
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import markdown_claims_quantitative as mcq  # noqa: E402
import check_markdown_claims_output as cmco  # noqa: E402

MODULE = REPO_ROOT / "scripts" / "ci" / "markdown_claims_quantitative.py"

CINQ_CIBLES = (
    "_anchored_output_cells",
    "_fuzzy_present",
    "_prose_derived_value",
    "_is_monetary_value",
    "_derived_value_proven",
)


# --- fixtures ---------------------------------------------------------------


def _code_cell(source: str = "", sorties: list | None = None) -> dict:
    return {
        "cell_type": "code",
        "execution_count": 1,
        "metadata": {},
        "source": source,
        "outputs": sorties or [],
    }


def _md_cell(source: str = "") -> dict:
    return {"cell_type": "markdown", "metadata": {}, "source": source}


def _stream(texte: str) -> dict:
    return {"output_type": "stream", "name": "stdout", "text": texte}


def _cellules_de_test() -> list[dict]:
    """Carnet minimal : un code, un titre, un code, une cellule markdown."""
    return [
        _code_cell("x = 1", [_stream("valeur 42")]),
        _md_cell("## Section 2"),
        _code_cell("y = 2", [_stream("autre 7")]),
        _md_cell("voir cell[0]"),
    ]


# --- la valeur présente exactement -------------------------------------------


class TestValeurPresenteExactement:
    """La sortie porte la valeur annoncée : la preuve est acquise."""

    def test_valeur_exacte_presente(self):
        assert mcq._fuzzy_present("0.2385", "trainable%: 0.2385")

    def test_valeur_absente_de_la_sortie(self):
        assert not mcq._fuzzy_present("0.09", "trainable%: 0.2385")

    def test_prefixe_de_magnitude_sur_unite(self):
        assert mcq._fuzzy_present("1.3", "taille: 1.3B")

    def test_prefixe_suivi_d_un_chiffre_refuse(self):
        """'1.3' contre '1.39 Go' : le préfixe suivi d'un chiffre est une
        AUTRE mesure, pas la même, arrondie ou non."""
        assert not mcq._fuzzy_present("1.3", "taille: 1.39 Go")

    def test_norme_de_moins_de_trois_caracteres_ignoree(self):
        """Le plancher de longueur : '7' ne prouve rien."""
        assert not mcq._fuzzy_present("7", "trainable%: 0.2385")


# --- la valeur approchée -----------------------------------------------------


class TestValeurApprochee:
    """La sortie porte la même valeur, à une autre précision."""

    def test_arrondi_a_la_precision_du_claim(self):
        assert mcq._fuzzy_present("0.24", "trainable%: 0.2385")

    def test_arrondi_n_importe_ou(self):
        assert mcq._fuzzy_present("1.75", "SA | 1.7465 | 12.8907 | 17.2632")

    def test_troncature_refusee(self):
        """'1.75' contre '1.7565' : la sortie arrondit à 1.76 -- la prose
        affirme une précision que la sortie contredit (#22910)."""
        assert not mcq._fuzzy_present("1.75", "SA | 1.7565 | 12.8907")

    def test_sortie_plus_coarse_que_le_claim(self):
        """'1.7' ne soutient pas '1.75' : la sortie n'a pas cette précision."""
        assert not mcq._fuzzy_present("1.75", "valeur: 1.7")

    def test_magnitude_avec_separateur_de_milliers(self):
        """'3.1' contre '3,145,728' : la magnitude est le préfixe des
        chiffres significatifs de la partie entière."""
        assert mcq._fuzzy_present("3.1", "trainable params: 3,145,728")

    def test_magnitude_contre_une_decimale(self):
        """'3.1' contre '1,7565' : une décimale n'est pas une magnitude."""
        assert not mcq._fuzzy_present("3.1", "SA 1,7565 12,8907")


# --- la cellule ancrée -------------------------------------------------------


class TestCelluleAncree:
    """Le paragraphe nomme la cellule de code qui porte la preuve."""

    def test_ancre_de_cellule_directe(self):
        cellules = _cellules_de_test()
        assert mcq._anchored_output_cells("voir cell[0]", cellules, 3) == [
            (0, "valeur 42"),
        ]

    def test_ancre_de_cellule_au_dela_de_la_fenetre(self):
        cellules = _cellules_de_test()
        assert mcq._anchored_output_cells("voir cell[9]", cellules, 3) == []

    def test_cellule_ancree_sans_sortie(self):
        """La cellule 1 est un titre : une ancre ne manufacture pas de
        preuve sur une cellule qui n'a pas de sortie."""
        cellules = _cellules_de_test()
        assert mcq._anchored_output_cells("voir cell[1]", cellules, 3) == []

    def test_portee_de_cellule_bornee(self):
        """'cell[0-9999999999]' ne doit pas allouer une plage non bornée :
        la fenêtre s'arrête à la cellule markdown qui porte la prose."""
        cellules = _cellules_de_test()
        assert mcq._anchored_output_cells("cell[0-9999999999]", cellules, 3) == [
            (0, "valeur 42"),
            (2, "autre 7"),
        ]

    def test_ancre_de_section_par_titre(self):
        """'## Section 2' ancre les cellules de code qui suivent, jusqu'au
        titre suivant de même niveau."""
        cellules = _cellules_de_test()
        assert mcq._anchored_output_cells("voir section 2", cellules, 3) == [
            (2, "autre 7"),
        ]

    def test_prose_sans_ancre(self):
        cellules = _cellules_de_test()
        assert mcq._anchored_output_cells("une valeur quelconque", cellules, 3) == []


# --- la valeur dérivée de la prose -------------------------------------------


class TestValeurDeriveeDeLaProse:
    """La valeur annoncée est le RÉSULTAT d'une opération que le lecteur
    recalcule à l'œil : elle n'est pas fabriquée."""

    def test_operation_ecrite_en_clair(self):
        """Voie E : '328/60 = 5,47' se contrôle lui-même."""
        prose = "La division 328/60 = 5,47 donne la valeur demandée."
        pos = prose.index("5,47")
        assert mcq._prose_derived_value("5.47", "5,47", prose, pos, pos + 4, set())

    def test_operation_ecrite_qui_ne_colle_pas(self):
        """La tolérance est la MOITIÉ d'une unité du dernier chiffre :
        5,48 est hors de la tolérance de 5,4667."""
        prose = "La division 328/60 = 5,48 donne la valeur demandée."
        pos = prose.index("5,48")
        assert not mcq._prose_derived_value("5.48", "5,48", prose, pos, pos + 4, set())

    def test_relation_nommee_et_operandes_declares(self):
        """Voie N : la relation est nommée ('le rapport') et les opérandes
        sont déclarés par le carnet."""
        prose = "Le rapport 328 sur 360 vaut 0,91 dans ce tableau."
        pos = prose.index("0,91")
        declares = {Decimal("328"), Decimal("360")}
        assert mcq._prose_derived_value("0.91", "0,91", prose, pos, pos + 4, declares)

    def test_relation_nommee_mais_operandes_non_declares(self):
        """Sans la déclaration des opérandes, la voie N ne prouve rien :
        un nombre fabriqué trouverait toujours un couple plausible."""
        prose = "Le rapport 328 sur 360 vaut 0,91 dans ce tableau."
        pos = prose.index("0,91")
        assert not mcq._prose_derived_value(
            "0.91", "0,91", prose, pos, pos + 4, {Decimal("328")}
        )

    def test_paragraphe_sans_relation_nommee(self):
        """Sans relation nommée et sans opération écrite, la voie N est
        fermée : les nombres du paragraphe ne sont pas des opérandes."""
        prose = "Les valeurs 328 et 360 sont affichées dans le tableau."
        pos = prose.index("328")
        assert not mcq._prose_derived_value("0.91", "0,91", prose, pos, pos + 3, set())


# --- la valeur monétaire -----------------------------------------------------


class TestValeurMonetaire:
    """Un prix est un fait externe documenté, jamais la mesure d'une sortie."""

    def test_devise_avant_ajuchee(self):
        prose = "DALL-E: $0.04/image"
        pos = prose.index("0.04")
        assert mcq._is_monetary_value(prose, pos, pos + 4)

    def test_devise_avant_espacsee(self):
        prose = "environ $ 15 par mois"
        pos = prose.index("15")
        assert mcq._is_monetary_value(prose, pos, pos + 2)

    def test_devise_apres_le_nombre(self):
        prose = "le prix de l'appel est 0,04 $"
        pos = prose.index("0,04")
        assert mcq._is_monetary_value(prose, pos, pos + 4)

    def test_span_de_mathematique_pas_monetaire(self):
        """'$0.5$' est un span de mathématique, pas un prix."""
        prose = "la valeur $0.5$ du modèle"
        pos = prose.index("0.5")
        assert not mcq._is_monetary_value(prose, pos, pos + 3)

    def test_formule_mathematique_pas_monetaire(self):
        prose = r"60 minutes $\times 60 = 52.7$ secondes"
        pos = prose.index("52.7")
        assert not mcq._is_monetary_value(prose, pos, pos + 4)

    def test_metrique_par_unite_sans_contexte_tarifaire(self):
        """'0,7 conflits/min' est une MÉTRIQUE dérivée, pas un prix."""
        for texte, nombre in [
            ("0,7 conflits/min", "0,7"),
            ("15 tokens/min", "15"),
            ("22 mots/heure", "22"),
        ]:
            pos = texte.index(nombre)
            assert not mcq._is_monetary_value(texte, pos, pos + len(nombre)), texte

    def test_unite_tarifaire_avec_contexte(self):
        """L'unité tarifaire ne vaut preuve que si le contexte établit le
        prix ('Tarif : 15/1M chars')."""
        for texte, nombre in [
            ("Tarif : 15/1M chars", "15"),
            ("Tarif : 0,02 / mois", "0,02"),
        ]:
            pos = texte.index(nombre)
            assert mcq._is_monetary_value(texte, pos, pos + len(nombre)), texte


# --- la preuve absente --------------------------------------------------------


class TestPreuveAbsente:
    """Le cas le plus important : la preuve ne doit PAS être accordée."""

    def test_taux_prouve_par_une_ligne_de_sortie(self):
        prose = "Le taux de réussite obtenu est de 48 sur 120, soit 40 %."
        pos = prose.index("40 %")
        assert mcq._derived_value_proven(
            "40", prose, pos, pos + 2, "succes 48 total 120"
        )

    def test_taux_non_prouve_operande_absent(self):
        """L'opérande 120 n'est pas dans la sortie : le taux n'est pas
        prouvé."""
        prose = "Le taux de réussite obtenu est de 48 sur 120, soit 40 %."
        pos = prose.index("40 %")
        assert not mcq._derived_value_proven(
            "40", prose, pos, pos + 2, "succes 48 total 121"
        )

    def test_taux_non_prouve_sans_contexte_derive(self):
        """Sans le mot qui nomme la dérivation, le taux n'est qu'un nombre
        affiché."""
        prose = "il y a 48 sur 120, soit 40 %."
        pos = prose.index("40 %")
        assert not mcq._derived_value_proven(
            "40", prose, pos, pos + 2, "succes 48 total 120"
        )

    def test_ecart_prouve(self):
        prose = "L écart entre 120 et 48 vaut 72 unités."
        pos = prose.index("72")
        assert mcq._derived_value_proven("72", prose, pos, pos + 2, "a 120 b 48")

    def test_ecart_non_prouve_operande_absent(self):
        prose = "L écart entre 120 et 48 vaut 72 unités."
        pos = prose.index("72")
        assert not mcq._derived_value_proven("72", prose, pos, pos + 2, "a 120 b 49")

    def test_valeur_derivee_fausse(self):
        """La relation existe et les opérandes aussi, mais la valeur
        annoncée ne correspond pas : aucune preuve."""
        prose = "Le taux de réussite obtenu est de 48 sur 120, soit 41 %."
        pos = prose.index("41 %")
        assert not mcq._derived_value_proven(
            "41", prose, pos, pos + 2, "succes 48 total 120"
        )

    def test_preuve_absente_sur_une_sortie_vide(self):
        prose = "Le taux de réussite obtenu est de 48 sur 120, soit 40 %."
        pos = prose.index("40 %")
        assert not mcq._derived_value_proven("40", prose, pos, pos + 2, "")


# --- les entrées vides ou None -----------------------------------------------


class TestEntreesVidesOuNone:
    """Une entrée vide ne prouve rien ; un None n'est pas masqué."""

    def test_sortie_vide(self):
        assert not mcq._fuzzy_present("1.75", "")

    def test_norme_vide(self):
        assert not mcq._fuzzy_present("", "valeur 1.75")

    def test_liste_de_cellules_vide(self):
        assert mcq._anchored_output_cells("", [], 0) == []

    def test_sorties_absentes_donnent_un_texte_vide(self):
        assert mcq._output_text(None) == ""
        assert mcq._output_text([]) == ""

    def test_none_nest_pas_masque(self):
        """Le module ne rattrape pas l'erreur de l'appelant : un None la
        laisse remonter plutôt que de rendre un faux 'non prouvé'."""
        with pytest.raises(AttributeError):
            mcq._fuzzy_present("1.75", None)
        with pytest.raises(TypeError):
            mcq._is_monetary_value(None, 0, 1)


# --- la pureté et le contrat du module ---------------------------------------


class TestPureteEtContratDuModule:
    """Le module ne parle à PERSONNE, et l'organe le relit sans le copier."""

    def test_le_module_ne_parle_a_personne(self):
        """Ni réseau, ni disque, ni horloge, ni journal -- sur l'ARBRE
        SYNTAXTIQUE."""
        modules_interdits = {
            "time", "subprocess", "urllib", "requests", "socket", "datetime",
            "os", "sys", "shutil", "pathlib", "logging", "io", "tempfile",
        }
        appels_interdits = {
            "print", "sleep", "exit", "open", "read_text", "write_text",
            "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
        }
        arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert alias.name.split(".")[0] not in modules_interdits, (
                        f"le module importe {alias.name}"
                    )
            elif isinstance(noeud, ast.ImportFrom):
                racine = (noeud.module or "").split(".")[0]
                assert racine not in modules_interdits, (
                    f"le module importe {noeud.module}"
                )
            elif isinstance(noeud, ast.Call):
                nom = ast.unparse(noeud.func)
                assert nom not in appels_interdits, f"le module appelle {nom}()"

    def test_le_module_ne_depend_pas_de_l_organe(self):
        """La flèche est à sens unique : le module ne se relit pas lui-même."""
        arbre = ast.parse(MODULE.read_text(encoding="utf-8"))
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                for alias in noeud.names:
                    assert "check_markdown_claims_output" not in alias.name
            elif isinstance(noeud, ast.ImportFrom):
                assert "check_markdown_claims_output" not in (noeud.module or "")

    def test_l_organe_expose_les_cinq_noms(self):
        """L'organe continue d'exposer les cinq noms dans son espace de
        noms : le comportement observable ne change pas."""
        for nom in CINQ_CIBLES:
            assert hasattr(cmco, nom), nom

    def test_une_seule_definition(self):
        """L'organe et le module partagent le MÊME objet : jamais deux
        copies qui divergeraient."""
        for nom in CINQ_CIBLES:
            assert getattr(cmco, nom) is getattr(mcq, nom), nom
