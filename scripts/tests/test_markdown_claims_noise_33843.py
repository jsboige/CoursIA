"""Tests unitaires des quatre familles de bruit de l'organe markdown (#33843).

L'organe ``scripts/check_markdown_claims_output.py`` signalait, sur le
corpus mesure (187 signalements markdown, dont 176 faux positifs), quatre
familles de bruit recurrentes. Chaque famille a ici son test unitaire :
le cas qui doit devenir CLEAN, et le cas temoin qui doit rester signale
(une tolerance ne doit jamais avaler une mesure reellement absente).

1. equivalence de format et d'arrondi (``0.375`` = ``37,5 %``,
   ``20.0`` = ``20``, ``4,06`` = ``4.0581``) ;
2. nombres coupes par une espace (``32 104,37`` = ``32104.37``) ;
3. sortie d'une cellule situee plus bas (la valeur est imprimee APRES
   la cellule de prose) ;
4. versions d'outils et numeros de section (``g++ 16.2``,
   ``leanprover/lean4:v4.33.0``, ``section 3.2``).

S'y ajoute une cinquieme famille (#35359) : les renvois a des objets du
document que le vocabulaire des renvois structurels ne reconnaissait pas
(« les définitions 2.2, 3.1 et 4.1 », « prémices ouvertes 18.5, 18.6 ») et
le nombre qui est l'etiquette entiere d'un lien vers un carnet du dépôt
(``[2.9](../02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb)``).

Ce fichier est distinct de ``test_check_markdown_claims_output.py`` :
ce dernier est touche par des PRs ouvertes d'autres lanes (#32015,
#32085) qui renvoient des carnets au canon ; les tests de #33843
n'y touchent rien.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

# Make the script importable
ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from check_markdown_claims_output import check_notebook  # noqa: E402


def _mk_nb(cells: list[dict]) -> dict:
    """Wrap a list of cells into a minimal valid notebook structure."""
    return {
        "cells": cells,
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _code_cell(source: str, outputs: list) -> dict:
    return {
        "cell_type": "code",
        "execution_count": 1,
        "metadata": {},
        "source": source.splitlines(keepends=True),
        "outputs": outputs,
    }


def _md_cell(source: str) -> dict:
    return {
        "cell_type": "markdown",
        "metadata": {},
        "source": source.splitlines(keepends=True),
    }


def _stream_output(text: str) -> dict:
    return {"output_type": "stream", "name": "stdout", "text": text}


class TestNoiseFamilies33843:
    """#33843 -- quatre familles de bruit de l'organe markdown-claims."""

    def _scan_tmp(self, tmp_path, cells):
        nb = _mk_nb(cells)
        p = tmp_path / "fixture33843.ipynb"
        p.write_text(json.dumps(nb, ensure_ascii=False), encoding="utf-8")
        return check_notebook(p)

    # --- famille 1 : equivalence de format et d'arrondi ---------------

    def test_pourcentage_equivalent_a_un_ratio(self, tmp_path):
        """« 37,5 % » et la sortie « 0.375 » disent la meme chose."""
        cells = [
            _code_cell("print(taux)\n", [_stream_output("Nord 0.375\n")]),
            _md_cell("Le taux d'erreur du Nord s'etablit a **37,5 %**.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_identite_de_format_non_signalee(self, tmp_path):
        """« 20.0 » et la sortie « 20 » sont la meme valeur."""
        cells = [
            _code_cell("print(plafond)\n", [_stream_output("plafond : 20\n")]),
            _md_cell("Le plafond de 20.0 n'est pas franchi.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_arrondi_admis(self, tmp_path):
        """« 4,06 » est l'arrondi de la sortie « 4.0581 »."""
        cells = [
            _code_cell("print(m)\n", [_stream_output("mesure 4.0581\n")]),
            _md_cell("La mesure retenue est 4,06 (arrondi superieur).\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_tolerance_de_format_n_avale_pas_une_mesure_absente(self, tmp_path):
        """Temoin : « 37,5 % » contre une sortie « 0.5 » reste signale."""
        cells = [
            _code_cell("print(taux)\n", [_stream_output("taux 0.5\n")]),
            _md_cell("Le taux d'erreur du Nord s'etablit a 37,5 %.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result

    # --- famille 2 : nombre coupe par une espace ----------------------

    def test_nombre_coupe_par_une_espace(self, tmp_path):
        """« 32 104,37 » est la sortie « 32104.37 »."""
        cells = [
            _code_cell("print(total)\n", [_stream_output("total 32104.37\n")]),
            _md_cell("Le total general atteint 32 104,37 a la cloture.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_nombre_coupe_avec_une_sortie_absente_reste_signale(self, tmp_path):
        """Temoin : « 32 104,37 » contre une sortie « 999 » reste signale."""
        cells = [
            _code_cell("print(total)\n", [_stream_output("total 999\n")]),
            _md_cell("Le total general atteint 32 104,37 a la cloture.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result

    # --- famille 3 : sortie d'une cellule situee plus bas -------------

    def test_valeur_imprimee_plus_bas_est_acceptee(self, tmp_path):
        """La valeur annoncee en prose est imprimee par la cellule
        suivante : le renvoi n'est pas une fabrication."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("chargement\n")]),
            _md_cell("Le taux de reussite mesure vaut 0,417 et reste stable.\n"),
            _code_cell("print(taux)\n", [_stream_output("exactitude 0.417\n")]),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_renvoi_de_section_vers_le_bas_ne_prouve_rien(self, tmp_path):
        """Temoin : un renvoi « en section 2 » qui designe une valeur
        impressionnee plus bas reste signale (l'ancre gouverne)."""
        cells = [
            _code_cell("a = 1\n", [_stream_output("rien\n")]),
            _md_cell("## 2. Mise en place\n"),
            _md_cell("Le gain annonce en section 2 (417,49) reste a controler.\n"),
            _code_cell("b = 2\n", [_stream_output("objectif : 417.49\n")]),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result

    # --- famille 4 : versions d'outils et numeros de section -----------

    def test_version_de_compilateur_non_signalee(self, tmp_path):
        """« g++ 16.2 » est une version d'outil, pas une mesure."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("Compilation par la chaine MinGW-w64 (g++ 16.2, C++20).\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_version_de_service_non_signalee(self, tmp_path):
        """« vLLM 0.6+ » et « Ollama 0.3+ » sont des versions d'outils."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("Serveurs exposes : vLLM 0.6+ et Ollama 0.3+.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_etiquette_d_image_non_signalee(self, tmp_path):
        """« leanprover/lean4:v4.33.0 » est une etiquette d'image."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("Image de compilation : `leanprover/lean4:v4.33.0`.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_numero_de_section_non_signale(self, tmp_path):
        """« 3.2 » renvoie a un titre de section du carnet, pas a une
        mesure."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("### 3.2 Controle du sens de propagation\n"),
            _md_cell("L'instrument est utilise en 3.2 des que le deplacement "
                     "excede un demi-tour.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_renvoi_a_un_resultat_ouvert_non_signale(self, tmp_path):
        """« les resultats ouverts 18.5, 18.6, 28.3 et 28.4 » sont des
        renvois bibliographiques, pas des mesures."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("Les resultats ouverts 18.5, 18.6, 28.3 et 28.4 sont "
                     "cites ; chacun a son propre statut.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_mesure_reelle_en_chiffres_reste_signalee(self, tmp_path):
        """Temoin : « 16.2 ms » et « 2.34 Go/s » sont des mesures, pas des
        versions : elles restent signalees."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("La latence mesuree vaut 16.2 ms et le debit 2.34 Go/s.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "16.2" for f in result["findings"]), result

    # --- famille 5 (#35359) : renvois en liste et etiquettes de lien ----

    def test_liste_de_definitions_non_signalee(self, tmp_path):
        """« les definitions 2.2, 3.1 et 4.1 » sont des renvois a des objets
        du document, pas des mesures (jumeaux de Complexity-03j)."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("Cités : les définitions 2.2, 3.1 et 4.1, le lemme 2.3, "
                     "les lemmes 3.5 à 3.8.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_forme_feminine_d_un_resultat_ouvert_non_signalee(self, tmp_path):
        """« prémices ouvertes 18.5, 18.6, 28.3 et 28.4 » : le feminin du mot
        de renvoi a le meme statut structurel que le masculin."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("Prémices ouvertes 18.5, 18.6, 28.3 et 28.4 en amont ; "
                     "étoile refusée à la borne.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_mesure_precedee_de_definitions_restre_signalee(self, tmp_path):
        """Temoin : un pourcentage reellement mesure reste signale, meme
        precede du mot « définitions » -- la liste de renvois exige que le
        mot de renvoi soit suivi de deux mots au plus, puis des numeros."""
        cells = [
            _code_cell("print(part)\n", [_stream_output("part 0.12\n")]),
            _md_cell("Les douze définitions de ce carnet couvrent 3.1 % du cours.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "3.1" for f in result["findings"]), result

    def test_definition_entre_parentheses_non_signalee(self, tmp_path):
        """« la définition (3.43) » : la forme parenthésée du renvoi est elle
        aussi une liste d'un seul numéro (LINEAR-02b, cellule 30)."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("Le lac énonce cette formule en général, puis le théorème "
                     "qui justifie toute la définition (3.43) : la matrice d'une "
                     "composée est le produit des matrices.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_mesure_entre_parentheses_apres_definition_restre_signalee(self, tmp_path):
        """Temoin : une mesure entre parenthèses après le mot « définition »
        n'est pas un renvoi (« la définition (3.1 %) du taux »)."""
        cells = [
            _code_cell("print(part)\n", [_stream_output("part 0.12\n")]),
            _md_cell("Le cours retient la définition (3.1 %) du taux.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "3.1" for f in result["findings"]), result

    def test_decimal_de_partie_entiere_nulle_apres_un_mot_de_renvoi_reste_signale(self, tmp_path):
        """Temoin : « la probabilité de la branche ouverte 0.72 » est une
        mesure, pas un renvoi -- la numerotation des objets d'un document
        commence a 1, meme frontiere que `_is_section_reference`."""
        cells = [
            _code_cell("print(part)\n", [_stream_output("part 0.61\n")]),
            _md_cell("La probabilité de la branche ouverte 0.72 est "
                     "significative.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.72" for f in result["findings"]), result

    def test_etiquette_de_lien_vers_un_carnet_non_signalee(self, tmp_path):
        """« [2.9](../02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb) » :
        le nombre est l'etiquette du lien, il designe le carnet vise."""
        cells = [
            _code_cell("x = 1\n", [_stream_output("rien\n")]),
            _md_cell("La théorie de [**2.8**](../02-ML-Cours/MLC-08-Theorie-PAC-Python.ipynb) "
                     "explique cette branche ; le montage est celui de "
                     "[2.9](../02-ML-Cours/MLC-09-Grokking-Generalisation-Python.ipynb#protocole).\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "CLEAN", result

    def test_lien_dont_l_etiquette_depasse_le_nombre_restre_signale(self, tmp_path):
        """Temoin : une etiquette plus longue que le nombre n'est pas un
        renvoi (« [précision de 0.85](carnet.ipynb) »)."""
        cells = [
            _code_cell("print(p)\n", [_stream_output("precision 0.62\n")]),
            _md_cell("Voir [précision de 0.85](carnet.ipynb) pour le détail.\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert any(f["normalized"] == "0.85" for f in result["findings"]), result

    def test_lien_vers_une_image_ou_une_url_restre_signale(self, tmp_path):
        """Temoin : une cible qui n'est pas un carnet du dépôt ne qualifie
        pas le nombre (lien image, URL)."""
        cells = [
            _code_cell("print(p)\n", [_stream_output("precision 0.62\n")]),
            _md_cell("La précision monte à [0.85](courbe.png) d'après "
                     "[0.85](https://exemple.org/etude).\n"),
        ]
        result = self._scan_tmp(tmp_path, cells)
        assert result["verdict"] == "FABRICATION_DETECTED", result
        assert sum(1 for f in result["findings"] if f["normalized"] == "0.85") == 2, result
