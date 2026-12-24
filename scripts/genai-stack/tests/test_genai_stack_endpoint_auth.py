"""Tests du contrôle d'authentification clé/endpoint vLLM (#28498).

Le contrôle est pur : la sonde HTTP est injectée, aucun test ne touche le réseau.

Le produit n'est pas le vérificateur : chaque témoin est écrit pour TOMBER quand la règle
qu'il porte tombe (une cible `VLLM_MORT` prise pour une cible à sonder, un 401 classé
compatible, une clé absente classée verte, une clé imprimée dans le rapport).
"""

import json
from pathlib import Path

import pytest

# conftest.py ajoute la racine genai-stack au sys.path
from core import endpoint_auth  # noqa: E402


def _ecrire_carnet(chemin: Path, sources: list) -> None:
    """Ecrit un carnet minimal : une cellule de code, sans sortie."""
    chemin.parent.mkdir(parents=True, exist_ok=True)
    carnet = {
        "cells": [
            {"cell_type": "code", "source": sources, "metadata": {}, "outputs": []}
        ],
        "metadata": {},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    chemin.write_text(json.dumps(carnet), encoding="utf-8")


@pytest.fixture()
def arbre(tmp_path):
    """Un arbre de carnets qui couvre les formes rencontrees dans le depot."""
    racine = tmp_path / "GenAI"
    _ecrire_carnet(
        racine / "Texte" / "A.ipynb",
        ["vllm_base = os.environ.get('VLLM_BASE_URL') or \"http://192.168.0.47:5002/v1\"\n"],
    )
    _ecrire_carnet(
        racine / "Texte" / "B.ipynb",
        ['VLLM_BASE_URL = os.getenv("VLLM_BASE_URL", "http://192.168.0.47:5002/v1")\n'],
    )
    # Un port volontairement ferme : ce n'est PAS une cible a sonder.
    _ecrire_carnet(
        racine / "Texte" / "C.ipynb",
        ['VLLM_MORT = "http://192.168.0.47:5003/v1"   # port ferme voisin du 5002\n'],
    )
    # Une ligne qui ne designe aucun endpoint.
    _ecrire_carnet(racine / "Texte" / "D.ipynb", ["print('rien a sonder')\n"])
    # Une URL posee sur une ligne de continuation : elle est portee par l'affectation.
    _ecrire_carnet(
        racine / "Texte" / "E.ipynb",
        [
            "vllm_base = os.environ.get('VLLM_BASE_URL') or (\n",
            '    "http://192.168.0.47:5002/v1"\n',
            ")\n",
        ],
    )
    # Une base portee par une cle de dictionnaire.
    _ecrire_carnet(
        racine / "Texte" / "F.ipynb",
        ['config = {"vllm_base": "http://dict.example:5002/v1"}\n'],
    )
    # Une cellule illisible ne doit pas faire tomber la decouverte.
    _ecrire_carnet(racine / "Texte" / "G.ipynb", ["def f(:\n", "    pass\n"])
    # Une base d'un autre fournisseur : sa cle n'est pas VLLM_API_KEY, ce n'est pas une cible.
    _ecrire_carnet(
        racine / "Texte" / "H.ipynb",
        ['base_url = os.getenv("OPENAI_BASE_URL", "https://api.openai.com/v1")\n'],
    )
    # La forme reelle de `Texte-10b-Inference_Mechanics-Python` : une cle generique dont la valeur
    # mentionne la base vLLM et porte son repli.
    _ecrire_carnet(
        racine / "Texte" / "I.ipynb",
        [
            "def config() -> dict:\n",
            "    return {\n",
            '        "base_url": explicit["VLLM_BASE_URL"] or "http://repli.example:5002/v1",\n',
            "    }\n",
        ],
    )
    return racine


def _sonde_fausse(statuts: dict, defaut=200):
    """Une sonde injectee : table base -> statut HTTP (None = injoignable).

    Les bases absentes de la table repondent `defaut` : le controle raisonne sur un
    ensemble de cibles, pas sur une seule.
    """

    def probe(base, cle, timeout):
        statut = statuts.get(base, defaut)
        if statut is None:
            return {"statut": None, "modeles": None, "erreur": "URLError"}
        return {"statut": statut, "modeles": 2 if statut == 200 else None, "erreur": None}

    return probe


class TestDecouverte:
    def test_les_endpoints_designes_par_les_carnets_sont_decouverts(self, arbre):
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert "http://192.168.0.47:5002/v1" in trouves
        assert len(trouves["http://192.168.0.47:5002/v1"]) == 3

    def test_un_port_volontairement_ferme_n_est_pas_une_cible(self, arbre):
        # Témoin : si la règle se relâche et prend VLLM_MORT pour une cible,
        # ce témoin tombe (c'est le contre-exemple du dépôt réel).
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert "http://192.168.0.47:5003/v1" not in trouves

    def test_une_url_de_continuation_est_rattachee_a_son_affectation(self, arbre):
        # Témoin : la forme `or (\n  "http://..."\n)` du dépôt réel.
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert "http://192.168.0.47:5002/v1" in trouves

    def test_une_base_portee_par_une_cle_de_dictionnaire_est_decouverte(self, arbre):
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert "http://dict.example:5002/v1" in trouves

    def test_une_cellule_illisible_ne_tombe_pas_la_decouverte(self, arbre):
        # Témoin : une cellule illisible est ignoree, elle ne doit pas casser le controle.
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert len(trouves) == 3

    def test_une_base_d_un_autre_fournisseur_n_est_pas_une_cible(self, arbre):
        # Témoin : la clé du contrôle est VLLM_API_KEY ; une base OpenAI n'est pas sa cible.
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert "https://api.openai.com/v1" not in trouves

    def test_un_repli_mentionne_par_son_expression_vllm_est_decouvert(self, arbre):
        # Témoin : la forme reelle de Texte-10b-Inference_Mechanics-Python.
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert "http://repli.example:5002/v1" in trouves

    def test_une_cellule_sans_url_ne_designe_rien(self, arbre):
        trouves = endpoint_auth.declarer_endpoints(arbre)
        assert all("5003" not in url for url in trouves)
        assert all("autre" not in url for url in trouves)


class TestVerdicts:
    def _rapport(self, arbre, tmp_path, statuts, cle="cle-de-test", defaut=200):
        env = tmp_path / ".env"
        env.write_text(f"VLLM_API_KEY={cle}\n", encoding="utf-8")
        return endpoint_auth.verifier(
            arbre, env, probe=_sonde_fausse(statuts, defaut=defaut)
        )

    def test_une_cible_200_est_compatible_et_le_code_est_zero(self, arbre, tmp_path):
        rapport = self._rapport(arbre, tmp_path, {})
        assert all(
            cible["verdict"] == endpoint_auth.VERDICT_COMPATIBLE
            for cible in rapport["cibles"]
        )
        assert endpoint_auth.code_sortie(rapport) == endpoint_auth.EXIT_OK

    def test_un_401_est_un_refus_et_le_code_est_un(self, arbre, tmp_path):
        # Témoin : c'est le 401 silencieux de #28498 ; il doit etre ROUGE.
        rapport = self._rapport(
            arbre, tmp_path, {"http://192.168.0.47:5002/v1": 401}
        )
        refusees = [c for c in rapport["cibles"] if c["verdict"] == endpoint_auth.VERDICT_REFUSEE]
        assert len(refusees) == 1
        assert endpoint_auth.code_sortie(rapport) == endpoint_auth.EXIT_REFUSEE

    def test_une_cible_injoignable_ne_vaut_pas_verdict(self, arbre, tmp_path):
        # Témoin : un reseau tombe ne forge jamais un rouge (ni un vert).
        rapport = self._rapport(
            arbre, tmp_path, {"http://192.168.0.47:5002/v1": None}, defaut=None
        )
        assert rapport["cibles"][0]["verdict"] == endpoint_auth.VERDICT_INJOIGNABLE
        assert endpoint_auth.code_sortie(rapport) == endpoint_auth.EXIT_INJOIGNABLE

    def test_une_cle_absente_rend_la_mesure_impossible(self, arbre, tmp_path):
        env = tmp_path / ".env"
        env.write_text("AUTRE_CLE=x\n", encoding="utf-8")
        rapport = endpoint_auth.verifier(arbre, env, probe=_sonde_fausse({}))
        assert rapport["cle_presente"] is False
        assert endpoint_auth.code_sortie(rapport) == endpoint_auth.EXIT_CLE_ABSENTE

    def test_une_cle_absente_ne_se_dit_pas_injoignable(self, arbre, tmp_path):
        # Témoin : une cible sans statut n'est pas « injoignable » — la sonde
        # n'a pas été exécutée faute de clé. Nommer la vraie cause, sinon le
        # rapport accuse le réseau d'un incident qui n'a pas eu lieu.
        env = tmp_path / ".env"
        env.write_text("AUTRE_CLE=x\n", encoding="utf-8")
        rapport = endpoint_auth.verifier(arbre, env, probe=_sonde_fausse({}))
        rendu = endpoint_auth.rendre_rapport(rapport)
        assert "clé absente" in rendu
        assert "injoignable" not in rendu
        assert all(
            cible["cause"] for cible in rapport["cibles"] if cible["statut"] is None
        )


class TestConfidentialite:
    def test_le_rapport_ne_contient_jamais_la_cle(self, arbre, tmp_path):
        secret = "jeton-de-test-sans-valeur"
        env = tmp_path / ".env"
        env.write_text(f"VLLM_API_KEY={secret}\n", encoding="utf-8")
        rapport = endpoint_auth.verifier(
            arbre, env, probe=_sonde_fausse({"http://192.168.0.47:5002/v1": 200})
        )
        rendu = endpoint_auth.rendre_rapport(rapport)
        assert secret not in rendu
        assert secret not in json.dumps(rapport)
        # ... et la cle n'apparait pas non plus dans le JSON du rapport.
        assert "jeton-de-test" not in json.dumps(rapport)
