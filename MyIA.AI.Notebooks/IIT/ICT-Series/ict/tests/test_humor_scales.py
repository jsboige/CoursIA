"""Tests du comparateur inter-tailles de la chaine humour (#20299).

Aucun test ne charge de modele : :mod:`ict.humor_scales` est pur, et c'est
precisement pour cela qu'il existe separement du runner et du serveur.

Les defauts couverts sont ceux que la comparaison peut commettre sans bruit :
confondre deux experiences de protocoles differents, apparier deux
populations differentes, confondre un palier absent avec un palier a zero,
et -- le plus grave -- agreger les paliers entre eux, ce qui effacerait
exactement l'effet mesure par #20299.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from ict.humor_scales import (
    PopulationMismatch,
    ProtocolMismatch,
    ProvenanceMismatch,
    StabilityMismatch,
    comparer,
    couverture,
    main,
    markdown,
    markdown_variabilite,
    palier,
    variabilite,
    _p_exact_diagonale,
    _spearman,
)

#: Sentinelle : ``served=None`` signifie « la fixture sert le modele demande »,
#: ``served=[]`` signifie « la trace ne nomme aucun modele servi ».
_DEFAUT = object()

CATEGORIES = [
    "humour_reussi",
    "rire_sans_recadrage",
    "recadrage_sans_rire",
    "offensif_compris_non_partage",
    "rien",
]


def _artefact(
    *,
    model="qwen3.5-4b",
    seed=20261116,
    prompt_version="humor-chain-v2",
    temperature=0.0,
    top_p=1.0,
    max_tokens=2000,
    items=("a", "b", "c", "d"),
    kappa=0.4,
    predicted=None,
    reference=None,
    self_banc=1.0,
    above_chance=True,
    n_items=None,
    n_records=None,
    sources=None,
    served=_DEFAUT,
    confusion=None,
    serving=None,
):
    predicted = predicted or {
        "humour_reussi": 2,
        "rien": 1,
        "recadrage_sans_rire": 1,
    }
    reference = reference or {
        "humour_reussi": 2,
        "rien": 2,
    }
    servis = [model] if served is _DEFAUT else list(served)
    trace = {
        "model_asked": model,
        "served_models": servis,
        "base_url": "http://127.0.0.1:5003/v1",
        "seed": seed,
        "prompt_version": prompt_version,
        "temperature": temperature,
        "top_p": top_p,
        "max_tokens": max_tokens,
    }
    if serving is not None:
        trace["serving"] = dict(serving)
    return {
        "trace": trace,
        "measures": {
            "n_items": len(items) if n_items is None else n_items,
            "n_records": 2 * len(items) if n_records is None else n_records,
            "predicted_distribution": predicted,
            "reference_distribution": reference,
            "vs_reference_banc": {
                f"vllm:{model}:p1 vs reference": {
                    "categories": CATEGORIES,
                    "kappa": kappa,
                    "n": len(items),
                    "interpretation": "accord fort",
                    "items": list(items),
                }
            },
            "self_agreement_banc": {
                "corpus": "humour_banc",
                "kappa": self_banc,
                "n": len(items),
                "above_chance_p95": above_chance,
                "chance_band": {"p95": 0.375, "mean": 0.0, "n_draws": 200, "seed": 42},
            },
            "self_agreement_cc0": {
                "corpus": "cc0",
                "kappa": self_banc,
                "n": len(items),
                "above_chance_p95": above_chance,
                "chance_band": {"p95": 0.375, "mean": 0.0, "n_draws": 200, "seed": 42},
            },
            "token_cost": {"mean_total_tokens_per_item": 1000.0, "total_tokens": 4000},
            "vs_reference_by_source": {
                "par_source_de_corpus": sources or {},
            },
        },
    }


# --- protocole -------------------------------------------------------------


def test_protocole_different_leve_au_lieu_de_comparer():
    tete = _artefact(model="qwen3.6-35b-a3b", seed=1)
    autre = _artefact(model="qwen3.5-0.8b", seed=2)
    with pytest.raises(ProtocolMismatch):
        comparer([("petit", autre), ("tete", tete)])


def test_prompt_version_different_leve_egalement():
    tete = _artefact(model="qwen3.6-35b-a3b", prompt_version="humor-chain-v2")
    autre = _artefact(model="qwen3.5-0.8b", prompt_version="humor-chain-v3")
    with pytest.raises(ProtocolMismatch):
        comparer([("petit", autre), ("tete", tete)])


# --- population ------------------------------------------------------------


def test_populations_differentes_levent_au_lieu_d_apparier():
    tete = _artefact(model="qwen3.6-35b-a3b", items=("a", "b", "c", "d"))
    autre = _artefact(model="qwen3.5-0.8b", items=("a", "b", "e", "f"))
    with pytest.raises(PopulationMismatch):
        comparer([("petit", autre), ("tete", tete)])


def test_meme_population_dans_un_autre_ordre_ne_leve_pas():
    tete = _artefact(model="qwen3.6-35b-a3b", items=("a", "b", "c", "d"))
    autre = _artefact(model="qwen3.5-0.8b", items=("d", "c", "b", "a"))
    rapport = comparer([("petit", autre), ("tete", tete)])
    assert [p["etiquette"] for p in rapport["paliers"]] == ["petit", "tete"]


def test_bras_de_population_differents_levent():
    # meme ensemble d'items, mais des bras CC0 / paraphrase dimensionnes
    # differemment : la mesure de reference porte sur les memes items, mais
    # l'auto-accord et le cout portent sur des bras differents. Melanger les
    # deux dans une meme comparaison produirait une lecture qui ne correspond
    # a aucun protocole.
    tete = _artefact(model="qwen3.6-35b-a3b", n_items=105, n_records=145)
    autre = _artefact(model="qwen3.5-0.8b", n_items=95, n_records=125)
    with pytest.raises(PopulationMismatch):
        comparer([("petit", autre), ("tete", tete)])


# --- nature vs amplitude ---------------------------------------------------


def test_palier_qui_echoue_a_discriminer_est_nature():
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    autre = _artefact(
        model="qwen3.5-0.8b",
        kappa=0.0,
        predicted={"humour_reussi": 4},
    )
    rapport = comparer([("petit", autre), ("tete", tete)])
    petit = rapport["paliers"][0]
    assert petit["lecture"] == "NATURE"
    assert "ne discrimine plus" in petit["motif"]


def test_profil_inverse_est_nature():
    # le modele range l'humour a l'inverse de la reference : le phenomene a
    # change de nature, il n'a pas change d'amplitude
    tete = _artefact(
        model="qwen3.6-35b-a3b",
        predicted={"humour_reussi": 3, "rien": 1},
        reference={"humour_reussi": 1, "rien": 3},
    )
    autre = _artefact(
        model="qwen3.5-0.8b",
        kappa=0.3,
        predicted={"humour_reussi": 1, "rien": 3},
        reference={"humour_reussi": 3, "rien": 1},
    )
    rapport = comparer([("petit", autre), ("tete", tete)])
    palier_petit = rapport["paliers"][0]
    assert palier_petit["rho_profil"] is not None
    assert palier_petit["rho_profil"] < 0
    assert palier_petit["lecture"] == "NATURE"


def test_profil_conserve_et_kappa_bouge_est_amplitude():
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    autre = _artefact(model="qwen3.5-0.8b", kappa=0.30)
    rapport = comparer([("petit", autre), ("tete", tete)])
    petit = rapport["paliers"][0]
    assert petit["lecture"] == "AMPLITUDE"
    assert petit["delta_kappa_vs_tete"] == pytest.approx(-0.35)


# --- pas d'agregation entre tailles ----------------------------------------


def test_le_rapport_n_agregre_pas_les_paliers():
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    autre = _artefact(model="qwen3.5-0.8b", kappa=0.30)
    rapport = comparer([("petit", autre), ("tete", tete)])
    blob = json.dumps(rapport, ensure_ascii=False)
    for interdit in ("moyenne", "mean_kappa", "moyenne_kappa", "global_kappa"):
        assert interdit not in blob
    # chaque palier garde son propre kappa, non fusionne
    assert rapport["paliers"][0]["kappa_vs_reference"] == pytest.approx(0.30)
    assert rapport["paliers"][1]["kappa_vs_reference"] == pytest.approx(0.65)


# --- palier absent ---------------------------------------------------------


def test_palier_absent_n_est_pas_un_zero(tmp_path):
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    absent = tmp_path / "rung_absent.json"
    assert not absent.exists()
    # le CLI signale le palier non atteint et ne le compte pas
    from ict.humor_scales import main

    rc = main([str(absent), str(tmp_path / "absent2.json")])
    assert rc == 1


def test_spearman_ne_depend_de_l_ordre_des_categories():
    a = [1.0, 2.0, 3.0, 4.0]
    b = [1.0, 2.0, 3.0, 4.0]
    assert _spearman(a, b) == pytest.approx(1.0)
    assert _spearman(a, list(reversed(b))) == pytest.approx(-1.0)


def test_spearman_renvoie_none_sur_suite_constante():
    assert _spearman([1.0, 1.0, 1.0], [1.0, 2.0, 3.0]) is None


def test_markdown_porte_le_palier_de_tete_et_ses_numeros():
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    autre = _artefact(model="qwen3.5-0.8b", kappa=0.30)
    rapport = comparer([("petit", autre), ("tete", tete)])
    texte = markdown(rapport)
    assert "qwen3.6-35b-a3b" in texte
    assert "0.300" in texte
    assert "0.650" in texte
    assert "AMPLITUDE" in texte


# --- couverture de l'echelle ------------------------------------------------


def test_couverture_lit_la_taille_au_modele_servi_pas_au_nom_de_fichier():
    """Une etiquette qui nomme un rung absent ne couvre pas ce rung.

    Constat du 05/12 : l'artefact ``humor_llm_chain_20299_27b.json`` sert
    ``qwen3.6-35b-a3b``. Le rung 27B n'a donc jamais ete mesure, et la
    couverture doit le dire.
    """
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    petit = _artefact(model="qwen3.5-0.8b", kappa=0.30)
    rapport = comparer(
        [("humor_llm_chain_20299_0p8b", petit), ("humor_llm_chain_20299_27b", tete)]
    )
    etats = {ligne["taille_b"]: ligne["etat"] for ligne in rapport["couverture"]}
    assert etats[35.0] == "mesure"
    assert etats[27.0] == "non atteint"
    assert etats[2.0] == "non atteint"
    assert etats[9.0] == "non atteint"


def test_markdown_declare_les_rungs_non_atteints():
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    petit = _artefact(model="qwen3.5-0.8b", kappa=0.30)
    texte = markdown(comparer([("petit", petit), ("tete", tete)]))
    assert "Couverture de l'echelle" in texte
    assert "| 27B | — | — | **non atteint** |" in texte
    assert "| 35B | qwen3.6-35b-a3b (`tete`) | servie | **mesure** |" in texte


# --- provenance servie contre provenance demandee (#31142) ------------------


def test_mutant_served_models_falsifie_est_refuse(tmp_path):
    """Le mutant de #31142, garde comme temoin negatif.

    ``served_models`` remplace par une autre taille, ``model_asked`` inchange :
    avant le correctif le comparateur rendait 0, publiait la liste servie et
    attribuait pourtant la mesure au modele demande. La liste servie fait foi,
    donc les deux versions doivent diverger -- et le CLI doit le dire.
    """
    mutant = _artefact(model="qwen3.5-2b", served=["qwen3.5-0.8b"])
    tete = _artefact(model="qwen3.6-35b-a3b")
    with pytest.raises(ProvenanceMismatch):
        comparer([("mutant", mutant), ("tete", tete)])
    chemin_mutant = tmp_path / "mutant.json"
    chemin_mutant.write_text(json.dumps(mutant), encoding="utf-8")
    chemin_tete = tmp_path / "tete.json"
    chemin_tete.write_text(json.dumps(tete), encoding="utf-8")
    assert main([str(chemin_mutant), str(chemin_tete)]) == 2


def test_served_models_absent_rend_la_provenance_non_etablie():
    tete = _artefact(model="qwen3.6-35b-a3b")
    sans = _artefact(model="qwen3.5-0.8b", served=[])
    rapport = comparer([("sans", sans), ("tete", tete)])
    ligne = rapport["paliers"][0]
    assert ligne["provenance"] == "non etablie"
    assert ligne["served_model"] is None
    assert rapport["provenances"]["sans"]["provenance"] == "non etablie"
    couverture_par_taille = {l["taille_b"]: l for l in couverture(rapport)}
    assert couverture_par_taille[0.8]["etat"] == "mesure"
    assert couverture_par_taille[0.8]["provenance"] == "non etablie"
    # le rapport doit le dire, pas l'appeler « servi »
    assert "non etablie" in markdown(rapport)


def test_non_atteints_est_emis_avec_sa_raison():
    """Constat 2 de #31142 : la regle promettait une cle que rien n'emettait."""
    rapport = comparer([("tete", _artefact(model="qwen3.6-35b-a3b"))])
    tailles = {ligne["taille_b"] for ligne in rapport["non_atteints"]}
    assert 27.0 in tailles
    assert 9.0 in tailles
    for ligne in rapport["non_atteints"]:
        assert ligne["raison"]


def test_couverture_declare_la_provenance_de_chaque_rung():
    rapport = comparer([("tete", _artefact(model="qwen3.6-35b-a3b"))])
    par_taille = {ligne["taille_b"]: ligne for ligne in rapport["couverture"]}
    assert par_taille[35.0]["provenance"] == "servie"
    assert par_taille[27.0]["provenance"] is None
    assert "non atteint" == par_taille[27.0]["etat"]


# --- queue exacte du kappa (constat 3 de #31142) ----------------------------

_CONFUSION_EXACTE = {
    "a": {"a": 2, "b": 0, "c": 0},
    "b": {"a": 1, "b": 1, "c": 0},
    "c": {"a": 0, "b": 0, "c": 2},
}


def test_p_exact_concorde_avec_l_enumeration_exhaustive():
    """La programmation dynamique se valide contre une enumeration, pas contre elle-meme."""
    import itertools

    cats = list(_CONFUSION_EXACTE)
    exact = _p_exact_diagonale(_CONFUSION_EXACTE, cats)
    n = exact["n"]
    assert n == 6
    assert exact["diagonale_observee"] == 5
    # enumeration de toutes les affectations du bras B, marges fixees
    attendues = tuple(
        sum(int(_CONFUSION_EXACTE[a].get(b, 0)) for a in cats) for b in cats
    )
    a_place = [a for a in cats for _ in range(sum(_CONFUSION_EXACTE[a].values()))]
    total = queue = 0
    for combo in itertools.product(cats, repeat=n):
        if tuple(sum(1 for x in combo if x == b) for b in cats) != attendues:
            continue
        total += 1
        if sum(1 for x, y in zip(a_place, combo) if x == y) >= exact["diagonale_observee"]:
            queue += 1
    assert exact["p_exact"] == pytest.approx(queue / total)


def test_palier_publie_la_queue_exacte_du_banc():
    art = _artefact()
    banc = art["measures"]["self_agreement_banc"]
    banc["categories"] = list(_CONFUSION_EXACTE)
    banc["confusion"] = _CONFUSION_EXACTE
    exact = palier(art)["banc_exact"]
    assert exact["p_exact"] is not None
    assert exact["queue"] <= exact["n_affectations"]
    assert "enumeration exacte" in exact["methode"]


def test_palier_sans_matrice_ne_publie_pas_de_queue_exacte():
    assert palier(_artefact())["banc_exact"] is None


def test_markdown_porte_la_queue_exacte_et_la_provenance():
    art = _artefact(model="qwen3.6-35b-a3b")
    banc = art["measures"]["self_agreement_banc"]
    banc["categories"] = list(_CONFUSION_EXACTE)
    banc["confusion"] = _CONFUSION_EXACTE
    texte = markdown(comparer([("tete", art)]))
    assert "queue exacte du kappa" in texte
    assert "modele servi" in texte


def test_taille_hors_echelle_est_signalee():
    autre = _artefact(model="qwen3.5-30b-a3b", kappa=0.4)
    tete = _artefact(model="qwen3.6-35b-a3b", kappa=0.65)
    rapport = comparer([("a", autre), ("b", tete)])
    etats = {ligne["taille_b"]: ligne["etat"] for ligne in rapport["couverture"]}
    assert etats[30.0] == "hors echelle"


# --- stabilite entre deux runs ----------------------------------------------


def _source(kappa, items):
    """Une source de corpus telle que la chaine la publie."""
    return {"kappa": kappa, "n": len(items), "items": list(items)}


def test_stabilite_refuse_un_modele_different():
    a = _artefact(model="qwen3.5-0.8b")
    b = _artefact(model="qwen3.5-4b")
    with pytest.raises(StabilityMismatch):
        variabilite(a, b)


def test_stabilite_refuse_un_protocole_different():
    a = _artefact(model="qwen3.5-0.8b", prompt_version="humor-chain-v2")
    b = _artefact(model="qwen3.5-0.8b", prompt_version="humor-chain-v3")
    with pytest.raises(StabilityMismatch):
        variabilite(a, b)


def test_stabilite_decompose_un_echantillon_different():
    # La graine de la chaine pilote aussi le tirage de la population
    # heuristique : deux runs de meme protocole peuvent avoir tire des items
    # differents. Un ecart sur une telle source ne dit rien de la
    # reproductibilite -- il melange l'echantillon et le run.
    a = _artefact(
        model="qwen3.5-0.8b",
        seed=20261116,
        kappa=0.4,
        items=("m1", "m2", "a1", "a2"),
        sources={
            "arg": _source(0.08333333333333331, ["a1", "a2"]),
            "manuel": _source(0.14102954614681695, ["m1", "m2"]),
        },
    )
    b = _artefact(
        model="qwen3.5-0.8b",
        seed=2,
        kappa=0.2,
        items=("m1", "m2", "a3", "a4"),
        sources={
            "arg": _source(-0.08333333333333334, ["a3", "a4"]),
            "manuel": _source(0.14102954614681695, ["m1", "m2"]),
        },
    )
    rapport = variabilite(a, b)
    assert rapport["population"]["identique"] is False
    assert rapport["population"]["items_communs"] == 2
    par_source = rapport["par_source_de_corpus"]
    assert par_source["arg"]["controle"] is False
    assert par_source["manuel"]["controle"] is True
    assert rapport["reproductibilite"]["sources_non_controlees"] == ["arg"]
    assert rapport["reproductibilite"]["sources_controlees"] == ["manuel"]
    assert (
        rapport["reproductibilite"]["kappa_identique_sur_les_sources_controlees"]
        is True
    )


def test_stabilite_signale_un_ecart_sur_une_population_identique():
    # Meme items de part et d'autre, et pourtant un kappa different : l'ecart
    # porte sur le run lui-meme, pas sur l'echantillon.
    a = _artefact(
        model="qwen3.5-0.8b",
        kappa=0.4,
        sources={"manuel": _source(0.4, ["m1", "m2"])},
    )
    b = _artefact(
        model="qwen3.5-0.8b",
        seed=2,
        kappa=0.3,
        sources={"manuel": _source(0.3, ["m1", "m2"])},
    )
    rapport = variabilite(a, b)
    assert rapport["population"]["identique"] is True
    assert (
        rapport["reproductibilite"]["kappa_identique_sur_les_sources_controlees"]
        is False
    )
    assert rapport["reproductibilite"]["ecart_max_sur_les_sources_controlees"] == (
        pytest.approx(0.1)
    )


def test_regime_nomme_le_tirage_nul_a_temperature_0():
    a = _artefact(model="qwen3.5-0.8b", temperature=0.0)
    b = _artefact(model="qwen3.5-0.8b", temperature=0.0, seed=2)
    rapport = variabilite(a, b)
    assert "tirage nul" in rapport["regime"]
    assert "graine" in rapport["regime"]


def test_regime_nomme_le_tirage_a_temperature_positive():
    a = _artefact(model="qwen3.5-0.8b", temperature=0.7)
    b = _artefact(model="qwen3.5-0.8b", temperature=0.7, seed=2)
    rapport = variabilite(a, b)
    assert rapport["regime"].startswith("tirage (temperature > 0)")


def test_stabilite_ne_agrege_pas_les_runs():
    a = _artefact(model="qwen3.5-0.8b", kappa=0.4)
    b = _artefact(model="qwen3.5-0.8b", seed=2, kappa=0.3)
    rapport = variabilite(a, b)
    blob = json.dumps(rapport, ensure_ascii=False)
    for interdit in ("moyenne", "mean_kappa", "moyenne_kappa"):
        assert interdit not in blob


def test_cli_stabilite_refuse_avec_le_code_2(tmp_path):
    a = tmp_path / "run_a.json"
    b = tmp_path / "run_b.json"
    a.write_text(json.dumps(_artefact(model="qwen3.5-0.8b")), encoding="utf-8")
    b.write_text(json.dumps(_artefact(model="qwen3.5-4b")), encoding="utf-8")
    assert main(["--stabilite", str(a), str(b)]) == 2


def test_markdown_variabilite_distingue_les_sources_controlees():
    a = _artefact(
        model="qwen3.5-0.8b",
        items=("m1", "a1"),
        sources={
            "arg": _source(0.08, ["a1"]),
            "manuel": _source(0.14, ["m1"]),
        },
    )
    b = _artefact(
        model="qwen3.5-0.8b",
        seed=2,
        items=("m1", "a2"),
        sources={
            "arg": _source(-0.08, ["a2"]),
            "manuel": _source(0.14, ["m1"]),
        },
    )
    texte = markdown_variabilite(variabilite(a, b))
    assert "Reproductibilite" in texte
    assert "| arg | 1 | **non** | **non** |" in texte
    assert "| manuel | 1 | oui | oui |" in texte


# --------------------------------------------------------------------------
# Regime de chargement (28/12/2026, lane myia-ai-01:CoursIA-2)
#
# Le protocole compare (graine, prompt, temperature, top_p, budget) ; il ne
# compare pas ce que le service a fait du modele (moteur, dtype,
# quantification, device). Deux paliers peuvent donc differer sur ce point
# sans que la comparaison le signale : l'organe l'affiche plutot que de le
# laisser croire a une egalite.
# --------------------------------------------------------------------------


def test_palier_lit_le_regime_de_chargement_de_la_trace():
    artefact = _artefact(
        model="qwen3.5-2b",
        serving={
            "engine": "transformers-local",
            "organ": "scripts/serve_local_chat.py",
            "dtype": "bfloat16",
            "quantization": "none",
            "device": "cuda:0",
        },
    )
    ligne = palier(artefact)
    assert ligne["serving"]["engine"] == "transformers-local"
    assert ligne["serving"]["dtype"] == "bfloat16"
    assert ligne["serving_connu"] is True


def test_artefact_anterieur_ne_pretend_pas_de_regime_de_chargement():
    ligne = palier(_artefact(model="qwen3.5-0.8b"))
    assert ligne["serving_connu"] is False
    assert set(ligne["serving"].values()) == {None}


def test_markdown_affiche_le_regime_de_chargement_par_palier():
    rapport = comparer(
        [
            ("p_0p8b", _artefact(model="qwen3.5-0.8b")),
            (
                "p_2b",
                _artefact(
                    model="qwen3.5-2b",
                    serving={
                        "engine": "transformers-local",
                        "dtype": "bfloat16",
                        "quantization": "none",
                    },
                ),
            ),
        ]
    )
    texte = markdown(rapport)
    assert "## Regime de chargement" in texte
    # Le palier sans regime le dit ; celui qui en porte un l'affiche.
    assert "non enregistre" in texte
    assert "engine=transformers-local / dtype=bfloat16 / quantization=none" in texte
    assert "regime de chargement : hors protocole controle" in texte


def test_deux_paliers_de_regimes_differents_ne_sont_pas_refuses():
    """Le regime n'est pas un champ de protocole : la comparaison ne refuse pas."""
    rapport = comparer(
        [
            (
                "p_2b",
                _artefact(
                    model="qwen3.5-2b",
                    serving={"engine": "transformers-local", "dtype": "bfloat16"},
                ),
            ),
            (
                "p_4b",
                _artefact(
                    model="qwen3.5-4b",
                    serving={"engine": "vllm", "dtype": "float16"},
                ),
            ),
        ]
    )
    regimes = rapport["regimes"]
    assert regimes["p_2b"] != regimes["p_4b"]
    assert "regime_de_chargement" in rapport["regles"]


# --- garde de non-ecrasement (#35334) ---------------------------------------


def _artefact_ecrit(tmp_path, nom="palier.json", **kwargs):
    """Ecrit un artefact lisible par le CLI et renvoie son chemin."""
    chemin = tmp_path / nom
    chemin.write_text(json.dumps(_artefact(**kwargs)), encoding="utf-8")
    return chemin


def _rapport_commite():
    """Le rapport des paliers tel qu'il est commite dans la serie."""
    return (
        Path(__file__).resolve().parents[1]
        / "results"
        / "humor_llm_chain_scales_20299.md"
    )


def test_le_compte_des_lignes_disparues_est_une_soustraction_de_diff():
    """Le compte annonce par le refus se mesure : c'est un diff, pas un chiffre pose."""
    from ict.humor_scales import lignes_disparues

    assert lignes_disparues("a\nb\nc\n", "a\nc\n") == 1
    assert lignes_disparues("a\nb\n", "a\nb\n") == 0
    # une ligne deplacee est comptee comme retiree : le compte est celui d'un
    # diff de lignes, c'est-a-dire ce que la regeneration retirerait du texte.
    assert lignes_disparues("a\nb\n", "b\na\n") == 1


def test_un_rapport_tenu_a_la_main_n_est_pas_ecrase(tmp_path, capsys):
    """Le garde refuse d'ecraser et ne touche pas au fichier (#35334)."""
    from ict.humor_scales import (
        CODE_REFUS_ECRASEMENT,
        SENTINELLE_TENU_A_LA_MAIN,
    )

    artefact = _artefact_ecrit(tmp_path, model="qwen3.5-0.8b")
    rapport = tmp_path / "rapport.md"
    avant = (
        "# rapport\n\n"
        f"{SENTINELLE_TENU_A_LA_MAIN}\n\n"
        "## Variante de graine\n\n"
        "une lecture redigee que l'organe ne sait pas produire\n"
    )
    rapport.write_text(avant, encoding="utf-8")

    rc = main(
        [str(artefact), "--markdown", "--markdown-fichier", str(rapport)]
    )
    err = capsys.readouterr().err

    assert rc == CODE_REFUS_ECRASEMENT
    assert rapport.read_text(encoding="utf-8") == avant  # rien n'a ete ecrit
    assert str(rapport) in err
    assert "auraient disparu" in err
    assert "Rien n'a ete ecrit" in err


def test_un_rapport_non_marque_est_regenere(tmp_path):
    """Sans sentinelle, le rapport se regenere comme aujourd'hui."""
    from ict.humor_scales import CODE_REFUS_ECRASEMENT  # noqa: F401 (constante lue)

    artefact = _artefact_ecrit(tmp_path, model="qwen3.5-0.8b")
    rapport = tmp_path / "rapport.md"
    rapport.write_text("contenu obsolete\n", encoding="utf-8")

    rc = main(
        [str(artefact), "--markdown", "--markdown-fichier", str(rapport)]
    )

    assert rc == 0
    ecrit = rapport.read_text(encoding="utf-8")
    assert ecrit != "contenu obsolete\n"
    # le contenu ecrit est exactement le markdown que le CLI produit sur stdout
    attendu = markdown(comparer([(artefact.stem, _artefact(model="qwen3.5-0.8b"))]))
    assert ecrit == attendu


def test_le_rapport_commite_des_paliers_est_declare_tenu_a_la_main():
    """Le rapport commite porte la sentinelle : c'est la declaration elle-meme."""
    from ict.humor_scales import SENTINELLE_TENU_A_LA_MAIN

    chemin = _rapport_commite()
    assert chemin.is_file()
    contenu = chemin.read_text(encoding="utf-8")
    assert SENTINELLE_TENU_A_LA_MAIN in contenu
    # la sentinelle est en tete, avant le corps du rapport
    assert contenu.index(SENTINELLE_TENU_A_LA_MAIN) < contenu.index("| palier |")


def test_le_rapport_commite_refuse_la_regeneration_et_nombre_la_prose_perdue(
    tmp_path, capsys
):
    """End-to-end sur les artefacts reels : le garde parle, et son compte se reverifie.

    Le compte est recalcule ici **par un diff independant** (le module `difflib`
    directement), jamais par la fonction de production -- un temoin qui ne
    verrait que le code qu'il teste ne prouverait rien.
    """
    import difflib

    from ict.humor_scales import CODE_REFUS_ECRASEMENT, _load

    dossier = _rapport_commite().parent
    noms = [
        "humor_llm_chain_20299_0p8b.json",
        "humor_llm_chain_20299_2b.json",
        "humor_llm_chain_20299_4b.json",
        "humor_llm_chain_20299_35b_a3b.json",
    ]
    artefacts = [(Path(nom).stem, _load(dossier / nom)) for nom in noms]

    # cible : une copie du rapport commite (le garde ne doit rien y ecrire)
    copie = tmp_path / "rapport_commite.md"
    copie.write_text(_rapport_commite().read_text(encoding="utf-8"), encoding="utf-8")
    avant = copie.read_text(encoding="utf-8")

    rc = main(
        [str(dossier / nom) for nom in noms]
        + ["--markdown", "--markdown-fichier", str(copie)]
    )
    err = capsys.readouterr().err

    assert rc == CODE_REFUS_ECRASEMENT
    assert copie.read_text(encoding="utf-8") == avant  # rien n'a ete ecrit
    assert str(copie) in err

    # recomptage independant : le nombre de lignes retirees par le diff
    regenere = markdown(comparer(artefacts))
    attendu = sum(
        1
        for ligne in difflib.unified_diff(
            avant.splitlines(), regenere.splitlines(), lineterm=""
        )
        if ligne.startswith("-") and not ligne.startswith("---")
    )
    assert attendu > 0
    assert f"{attendu} ligne(s)" in err

