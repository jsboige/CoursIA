"""Tests de :func:`ict.trace_contract.position_window` -- fenetre de lecture.

Une trace historique commence a la position zero ; une lentille ajustee en
sautant les premieres positions de chaque texte n'y est pas validee. L'organe
produit la lecture d'une meme trace sur une fenetre ulterieure, sans la
modifier. Ce fichier couvre :

* le decoupage et l'independance des copies ;
* le respect de l'origine deja declaree (jamais de decalage double) ;
* les refus (borne invalide, origine incompatible, texte trop court, champs
  desalignes) ;
* la delegation de :func:`ict.triade._position_window` vers l'organe commun ;
* les premisses de la lecture sur la fenetre ajustee, mesurees sur les
  traces commitees : origine zero, premier segment complet, parite des
  segments et alignement des tokens entre SAE et J-Lens.

Numpy uniquement ; aucun GPU, aucun ``torch``.
"""

from __future__ import annotations

from pathlib import Path

import numpy as np
import pytest

from ict import trace_contract as TC
from ict import triade as TR

TRACES_DIR = Path(TC.__file__).resolve().parent.parent / "traces"
SEG_LEN = 16
PONTS = {
    "sae-9B": "ict21_sae_layer16_trained.npz",
    "sae-2B": "ict21_sae_qwen35-2b-base_layer12of24_trained.npz",
    "sae-1.7B": "ict21_sae_qwen3-17b-base_layer14of28_trained.npz",
    "jlens-9B": "ict24_jlens_layer16_trained.npz",
    "jlens-2B": "ict24_jlens_layer12_trained.npz",
    "jlens-1.7B": "ict24_jlens_layer14_trained.npz",
}


def _trace(lengths=(40, 33, 20), origin=0, seed=0):
    """Trace synthetique au schema commun (ids, vals, tokens) + un champ libre."""
    rng = np.random.default_rng(seed)
    prompts = {}
    for index, length in enumerate(lengths):
        ids = rng.integers(0, 50, size=(length, 4)).astype(np.int32)
        vals = rng.normal(size=(length, 4)).astype(np.float16)
        tokens = np.array([f"t{n}" for n in range(length)])
        prompts[("jeu", index)] = {"ids": ids, "vals": vals, "tokens": tokens, "note": index}
    meta = {"instrument": "jlens", "k": 4}
    if origin:
        meta["first_position"] = origin
    return {"meta": meta, "prompts": prompts}


def _segments(tokens, seg_len=SEG_LEN):
    """Segments de ``seg_len`` tokens contigus, le dernier pouvant etre incomplet."""
    return [tokens[start:start + seg_len].tolist() for start in range(0, len(tokens), seg_len)]


def _meme_lecture(gauche, droite):
    assert gauche["meta"] == droite["meta"]
    assert gauche["prompts"].keys() == droite["prompts"].keys()
    for key, entry in gauche["prompts"].items():
        for field in ("ids", "vals", "tokens"):
            np.testing.assert_array_equal(entry[field], droite["prompts"][key][field])


# --------------------------------------------------------------------------- #
#  Decoupage
# --------------------------------------------------------------------------- #
class TestDecoupage:
    def test_retire_les_premieres_positions_sans_toucher_la_source(self):
        trace = _trace()
        avant = {key: entry["tokens"].copy() for key, entry in trace["prompts"].items()}
        fenetre = TC.position_window(trace, SEG_LEN)
        assert fenetre is not trace
        assert fenetre["prompts"] is not trace["prompts"]
        for key, entry in trace["prompts"].items():
            for field in ("ids", "vals", "tokens"):
                np.testing.assert_array_equal(fenetre["prompts"][key][field], entry[field][SEG_LEN:])
                assert fenetre["prompts"][key][field] is not entry[field]
            np.testing.assert_array_equal(entry["tokens"], avant[key])
        assert fenetre["meta"]["first_position"] == SEG_LEN
        assert "first_position" not in trace["meta"]

    def test_les_copies_sont_independantes_de_la_source(self):
        trace = _trace()
        reference = trace["prompts"][("jeu", 0)]["vals"].copy()
        jetons = trace["prompts"][("jeu", 0)]["tokens"].copy()
        fenetre = TC.position_window(trace, SEG_LEN)
        fenetre["prompts"][("jeu", 0)]["vals"][:] = 0
        fenetre["prompts"][("jeu", 0)]["tokens"][:] = "x"
        np.testing.assert_array_equal(trace["prompts"][("jeu", 0)]["vals"], reference)
        np.testing.assert_array_equal(trace["prompts"][("jeu", 0)]["tokens"], jetons)

    def test_les_autres_champs_sont_transmis(self):
        trace = _trace()
        fenetre = TC.position_window(trace, SEG_LEN)
        assert fenetre["meta"]["instrument"] == "jlens"
        assert fenetre["meta"]["k"] == 4
        for key, entry in trace["prompts"].items():
            assert fenetre["prompts"][key]["note"] == entry["note"]

    def test_fenetre_nulle_rend_une_copie_conforme(self):
        trace = _trace()
        fenetre = TC.position_window(trace, 0)
        _meme_lecture({**trace, "meta": {**trace["meta"], "first_position": 0}}, fenetre)


# --------------------------------------------------------------------------- #
#  Origine deja declaree
# --------------------------------------------------------------------------- #
class TestOrigineDeclaree:
    def test_redemander_une_fenetre_ouverte_ne_decale_pas_deux_fois(self):
        trace = _trace()
        fenetre = TC.position_window(trace, SEG_LEN)
        _meme_lecture(fenetre, TC.position_window(fenetre, SEG_LEN))

    def test_une_fenetre_ulterieure_part_de_l_origine_declaree(self):
        trace = _trace()
        par_etapes = TC.position_window(TC.position_window(trace, 8), SEG_LEN)
        _meme_lecture(TC.position_window(trace, SEG_LEN), par_etapes)

    def test_on_ne_remonte_jamais_avant_l_origine(self):
        trace = _trace(origin=SEG_LEN)
        with pytest.raises(ValueError, match="origine"):
            TC.position_window(trace, 0)

    @pytest.mark.parametrize("borne", [-1, 1.5, "16", None])
    def test_borne_invalide_refusee(self, borne):
        with pytest.raises(TC.TraceContractError, match="first_position"):
            TC.position_window(_trace(), borne)


# --------------------------------------------------------------------------- #
#  Refus
# --------------------------------------------------------------------------- #
class TestRefus:
    def test_texte_trop_court_pour_la_fenetre(self):
        with pytest.raises(TC.TraceContractError, match="trop court"):
            TC.position_window(_trace(lengths=(40, 10)), SEG_LEN)

    def test_texte_de_la_longueur_exacte_de_la_fenetre(self):
        # Un texte réduit à la zone retirée ne laisserait aucune position lue.
        with pytest.raises(TC.TraceContractError, match="trop court"):
            TC.position_window(_trace(lengths=(40, SEG_LEN)), SEG_LEN)

    @pytest.mark.parametrize("champ", ["ids", "vals"])
    def test_champ_desaligne(self, champ):
        trace = _trace()
        entry = dict(trace["prompts"][("jeu", 0)])
        entry[champ] = entry[champ][:-1]
        trace["prompts"][("jeu", 0)] = entry
        with pytest.raises(TC.TraceContractError, match="désalignée"):
            TC.position_window(trace, SEG_LEN)


# --------------------------------------------------------------------------- #
#  Delegation de triade._position_window
# --------------------------------------------------------------------------- #
class TestTriadeDelegue:
    def test_meme_lecture_que_l_organe_commun(self):
        trace = _trace()
        _meme_lecture(TR._position_window(trace, SEG_LEN), TC.position_window(trace, SEG_LEN))

    def test_meme_refus_que_l_organe_commun(self):
        with pytest.raises(ValueError, match="origine"):
            TR._position_window(_trace(origin=SEG_LEN), 0)


# --------------------------------------------------------------------------- #
#  Premisses mesurees sur les traces commitees
# --------------------------------------------------------------------------- #
@pytest.mark.parametrize("nom", sorted(PONTS))
def test_premisses_de_la_lecture_sur_fenetre_ajustee(nom):
    """Origine zero, premier segment complet, parite des segments."""
    fichier = TRACES_DIR / PONTS[nom]
    assert fichier.exists(), f"trace commitée absente : {fichier}"
    if nom.startswith("sae"):
        from ict import sae_traces as chargeur
    else:
        from ict import jlens_traces as chargeur
    trace = chargeur.load_traces(fichier)
    assert "first_position" not in trace["meta"], (
        "la trace commitée ne commence plus à zéro : la lecture historique "
        "n'est plus celle que le carnet décrit")
    fenetre = TC.position_window(trace, SEG_LEN)
    assert fenetre["meta"]["first_position"] == SEG_LEN
    for key, entry in trace["prompts"].items():
        assert len(entry["tokens"]) > 2 * SEG_LEN, (
            f"texte trop court pour garder un segment entier après la fenêtre : {key}")
        historique = _segments(entry["tokens"])
        ajuste = _segments(fenetre["prompts"][key]["tokens"])
        assert ajuste == historique[1:], (
            f"les segments de la fenêtre ne sont pas les segments historiques "
            f"sans le premier : {key}")
        assert len(historique[0]) == SEG_LEN


@pytest.mark.parametrize("taille", ["9B", "2B", "1.7B"])
def test_tokens_toujours_alignes_entre_sae_et_jlens_sur_la_fenetre(taille):
    """La lecture appariée exige les mêmes tokens aux mêmes positions, hors fenêtre aussi."""
    from ict import jlens_traces
    from ict import sae_traces

    sae = sae_traces.load_traces(TRACES_DIR / PONTS[f"sae-{taille}"])
    jlens = jlens_traces.load_traces(TRACES_DIR / PONTS[f"jlens-{taille}"])
    assert sae["prompts"].keys() == jlens["prompts"].keys()
    fenetre_sae = TC.position_window(sae, SEG_LEN)
    fenetre_jlens = TC.position_window(jlens, SEG_LEN)
    for key in sae["prompts"]:
        np.testing.assert_array_equal(sae["prompts"][key]["tokens"], jlens["prompts"][key]["tokens"])
        np.testing.assert_array_equal(fenetre_sae["prompts"][key]["tokens"],
                                      fenetre_jlens["prompts"][key]["tokens"])
