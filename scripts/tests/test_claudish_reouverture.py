#!/usr/bin/env python3
"""Tests du gate de reouverture de la fournee A de #14926.

Trois objets sont verifies ici.

1. **La PURETE du module de verdicts** : ni reseau, ni horloge, ni processus,
   ni lecture de l'environnement ; le module ne DECIDE que, sur des
   observations fournies. Un temoin negatif verifie que le controle mord.
2. **LA MESURE DES CARNETS** : les deux carnets de la fournee A sont
   inventories par le parse JSON de leurs cellules de code, et le module doit
   dire quelles semantiques de la liste close ils passent reellement. C'est
   la question que la liste close du 2026-10-07 ne pose pas.
3. **LES VERDICTS** : sur des observations figees (aucun reseau, aucune cle),
   chaque condition est verifiee dans les deux sens — y compris le faux vert
   que la mesure a rencontre : une cle `logprobs` presente et **nulle** ne
   prouve pas que la semantique est relayee.

Le test de l'organe lui-meme verifie son contrat de ligne de commande
(`--help` rend 0 avec une description) et son refus de rendre une cle.
"""
from __future__ import annotations

import ast
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
GENAI = HERE.parent / "genai"
MODULE_PATH = GENAI / "claudish_reouverture_verdicts.py"
ORGAN_PATH = GENAI / "check_claudish_reouverture.py"
RACINE = HERE.parent.parent

if str(GENAI) not in sys.path:
    sys.path.insert(0, str(GENAI))

import claudish_reouverture_verdicts as module  # noqa: E402

SOURCE = MODULE_PATH.read_text(encoding="utf-8")
ARBRE = ast.parse(SOURCE)

#: Les seules bibliotheques que le module de verdicts a le droit d'importer.
BIBLIOTHEQUES_PURES = {"__future__", "json", "re", "pathlib", "typing"}

#: Les modules qui donnent acces au monde : leur presence est un defaut.
BIBLIOTHEQUES_IMPURES = {
    "urllib", "requests", "httpx", "socket", "subprocess", "os", "time",
    "random", "secrets", "logging", "shutil", "tempfile", "io", "asyncio",
    "threading", "multiprocessing", "pickle", "sqlite3", "platform",
}

CARNET_10B = RACINE / "MyIA.AI.Notebooks/GenAI/Texte/Texte-10b-Inference_Mechanics-Python.ipynb"
CARNET_10C = RACINE / "MyIA.AI.Notebooks/GenAI/Texte/Texte-10c-Long_Context_Strategies-Python.ipynb"


def _imports_du_module() -> set[str]:
    racines: set[str] = set()
    for noeud in ast.walk(ARBRE):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racines.add(alias.name.split(".")[0])
        elif isinstance(noeud, ast.ImportFrom):
            if noeud.module:
                racines.add(noeud.module.split(".")[0])
    return racines


def _observations(
    *,
    chat_avec: str | None = "Le ciel est bleu parce",
    chat_sans: str | None = None,
    seed_a: str | None = "texte A",
    seed_b: str | None = "texte A",
    seed_temoin: str | None = "texte B",
    logprobs: object = "RELAYE",
    echo_cible: str | None = "swift-1.5-27b",
    statut_cible: int = 200,
    statut_inconnu: int = 403,
    rc_distribution: int = 0,
    statut_cle_distribuee_facade: int = 200,
    statut_cle_invalide_facade: int = 401,
    statut_cle_distribuee_direct: int | None = 200,
    statut_cle_locale_direct: int | None = 200,
    direct: dict | None = None,
    carnets: list | None = None,
) -> dict:
    """Construit un jeu d'observations figees."""
    if logprobs == "ABSENT":
        choix = {"status": 200}
    elif logprobs == "RELAYE":
        choix = {"status": 200, "logprobs": {"content": [{"token": "a", "logprob": -0.1}]}}
    elif logprobs is None:
        choix = {"status": 200, "logprobs": None}
    elif isinstance(logprobs, dict):
        choix = {"status": 200, "logprobs": logprobs}
    else:
        choix = {"status": 200, "logprobs": logprobs}

    facade = {
        "modele_cible": {"status": statut_cible, "model_echo": echo_cible, "modele_demande": "swift-1.5-27b"},
        "modele_inconnu": {"status": statut_inconnu, "modele_demande": "modele-inexistant"},
        "chat_template_kwargs": {
            "avec": {"status": 200, "content": chat_avec},
            "sans": {"status": 200, "content": chat_sans},
        },
        "seed": {
            "a": {"status": 200, "content": seed_a},
            "b": {"status": 200, "content": seed_b},
            "temoin": {"status": 200, "content": seed_temoin},
        },
        "logprobs": {"choix": choix},
    }
    return {
        "facade": facade,
        "direct": direct,
        "distribution": {
            "render_envs_check_rc": rc_distribution,
            "derive": ["GenAI: VLLM_API_KEY"] if rc_distribution else [],
            "cle_distribuee_facade_status": statut_cle_distribuee_facade,
            "cle_invalide_facade_status": statut_cle_invalide_facade,
            "cle_distribuee_direct_status": statut_cle_distribuee_direct,
            "cle_locale_direct_status": statut_cle_locale_direct,
        },
        "notebooks": carnets if carnets is not None else [],
    }


# ---------------------------------------------------------------- 1. purete


def test_le_module_de_verdicts_n_importe_que_des_bibliotheques_pures():
    importes = _imports_du_module()
    impurs = importes & BIBLIOTHEQUES_IMPURES
    assert not impurs, f"le module de verdicts ne doit pas importer {impurs}"
    hors_liste = importes - BIBLIOTHEQUES_PURES
    assert not hors_liste, f"bibliotheques non prevues : {hors_liste}"


def test_le_module_de_verdicts_ne_lit_pas_l_environnement():
    source = SOURCE
    assert "os.environ" not in source
    assert "getenv" not in source


def test_le_module_de_verdicts_ne_tient_aucun_chemin_de_secret():
    for motif in ("CLAUDISH_PROXY_KEY", "VLLM_API_KEY", "api_key"):
        assert motif not in SOURCE, f"le module de verdicts ne doit pas nommer {motif}"


# ------------------------------------------------- 2. mesure des carnets


def test_une_cle_de_dictionnaire_se_distingue_d_un_parametre_de_fonction():
    cles = module.cles_api(
        'payload = {"chat_template_kwargs": {"enable_thinking": False}}\n'
        "torch.manual_seed(SEED)\n"
        "rng = random.Random(seed)\n"
        "for seed in (11, 12, 13):\n"
        "    pass\n"
    )
    assert "chat_template_kwargs" in cles
    assert "seed" not in cles, "un seed local n'est pas un parametre d'API"


def test_les_deux_carnets_de_la_fournee_a_n_utilisent_que_chat_template_kwargs():
    for carnet in (CARNET_10B, CARNET_10C):
        rapport = module.parse_semantiques_notebook(carnet)
        assert rapport["present"], f"{carnet} absent"
        assert rapport["cellules_code"] > 0
        assert rapport["semantiques_utilisees"] == ["chat_template_kwargs"], (
            f"{carnet.name} : semantiques de la liste close utilisees = "
            f"{rapport['semantiques_utilisees']}"
        )


def test_un_carnet_absent_rend_un_rapport_sans_echec():
    rapport = module.parse_semantiques_notebook(RACINE / "carnet-inexistant.ipynb")
    assert rapport["present"] is False
    assert rapport["erreurs"]


# ----------------------------------------------------------- 3. verdicts


def test_toutes_les_conditions_reunies_rendent_le_gate_rendu():
    verdict = module.verifier_conditions(_observations())
    assert verdict["gate"] == "RENDU"
    assert verdict["conditions_non_tenues"] == []


def test_un_modele_vise_silencieusement_substitue_ne_tient_pas_la_condition_1():
    observations = _observations(echo_cible="deepseek-flash")
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["modeles_vises_hors_repli"]["tenue"] is False
    assert verdict["gate"] == "NON_RENDU"


def test_un_modele_inconnu_accepte_ne_tient_pas_la_condition_1():
    observations = _observations(statut_inconnu=200)
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["modeles_vises_hors_repli"]["tenue"] is False


def test_un_logprobs_present_mais_nul_ne_prouve_nothing():
    """Le faux vert mesure le 2026-12-16 : la cle est la, la valeur non."""
    observations = _observations(logprobs=None)
    verdict = module.verifier_conditions(observations)
    condition = verdict["conditions"]["semantiques_relayees"]
    assert condition["semantiques"]["logprobs"]["relayee"] is False
    assert "presence sans valeur" in condition["semantiques"]["logprobs"]["detail"]


def test_un_logprobs_avec_des_jetons_est_bien_relaye():
    observations = _observations(logprobs={"content": [{"token": "a"}]})
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["semantiques_relayees"]["semantiques"]["logprobs"]["relayee"] is True


def test_une_cle_logprobs_absente_et_une_cle_nulle_sont_deux_echecs_differents():
    absente = module.verifier_conditions(_observations(logprobs="ABSENT"))
    nulle = module.verifier_conditions(_observations(logprobs=None))
    detail_absente = absente["conditions"]["semantiques_relayees"]["semantiques"]["logprobs"]["detail"]
    detail_nulle = nulle["conditions"]["semantiques_relayees"]["semantiques"]["logprobs"]["detail"]
    assert "aucune cle logprobs" in detail_absente
    assert "presence sans valeur" in detail_nulle
    assert detail_absente != detail_nulle


def test_une_graine_non_relayee_est_demontree_par_deux_textes_differents():
    observations = _observations(seed_a="un texte", seed_b="un autre texte")
    verdict = module.verifier_conditions(observations)
    condition = verdict["conditions"]["semantiques_relayees"]
    assert condition["semantiques"]["seed"]["relayee"] is False
    assert condition["tenue"] is False


def test_un_test_de_graine_sans_temoin_est_sans_valeur():
    observations = _observations(seed_a="un texte", seed_b="un texte", seed_temoin="un texte")
    verdict = module.verifier_conditions(observations)
    detail = verdict["conditions"]["semantiques_relayees"]["semantiques"]["seed"]["detail"]
    assert "sans valeur" in detail
    assert verdict["conditions"]["semantiques_relayees"]["semantiques"]["seed"]["relayee"] is False


def test_un_test_de_graine_sans_temoin_repondant_est_sans_valeur():
    """Temoin absent ou muet : deux textes identiques ne prouvent que le determinisme.

    Faux vert mesure le 2026-12-16 (P2 de la revue NanoClaw) : le temoin
    manquant passait la ligne finale du verdict.
    """
    for temoin in ({}, {"content": None}, {"status": 500}):
        verdict = module._verdict_seed({"a": {"content": "X"}, "b": {"content": "X"}, "temoin": temoin})
        assert verdict["relayee"] is False, f"temoin {temoin} ne vaut pas relayage"
        assert "n'a pas de valeur" in verdict["detail"]


def test_chat_template_kwargs_relaye_demande_une_signature_discriminante():
    observations = _observations(chat_avec="texte", chat_sans="texte")
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["semantiques_relayees"]["semantiques"]["chat_template_kwargs"]["relayee"] is False


def test_un_temoin_muet_ne_demontre_pas_une_signature_discriminante():
    """Un appel qui n'a pas repondu ne rend aucun `content`.

    L'absence de contenu vient alors de l'ECHEC de l'appel, pas du
    parametre : le temoin muet ne demontre aucune signature. Reserve du
    secretaire (2026-12-17 23:48Z) : un temoin sans reponse (status nul,
    erreur reseau) passait pour une signature discriminante.
    """
    for sans in (
        {"status": None},
        {"status": None, "erreur": "TimeoutError: timeout"},
        {"status": 500},
        {},
    ):
        verdict = module._verdict_chat_template_kwargs(
            {"avec": {"status": 200, "content": "Le ciel est bleu"}, "sans": sans}
        )
        assert verdict["relayee"] is False, f"temoin {sans} ne vaut pas relayage"
        assert "n'a pas repondu" in verdict["detail"]


def test_une_signature_discriminante_exige_deux_appels_repondus():
    """Les deux appels repondus en 200 : la signature reste демontrable.

    Le temoin de l'artefact du 2026-12-16 (`sans` : status 200, content
    null ; `avec` : status 200, content non vide) doit continuer a valoir.
    """
    verdict = module._verdict_chat_template_kwargs(
        {
            "avec": {"status": 200, "content": "OK"},
            "sans": {"status": 200, "content": None},
        }
    )
    assert verdict["relayee"] is True


def test_une_derive_de_distribution_ne_tient_pas_la_condition_3():
    observations = _observations(rc_distribution=1)
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["distribution_en_phase"]["tenue"] is False
    assert verdict["gate"] == "NON_RENDU"


def test_une_cle_distribuee_rejetee_par_la_facade_ne_tient_pas_la_condition_4():
    observations = _observations(statut_cle_distribuee_facade=401)
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["valeur_serveur_alignee"]["tenue"] is False


def test_une_facade_qui_accepte_une_cle_invalide_ne_tient_pas_la_condition_4():
    """Le temoin negatif : un 200 sur une cle invalide prouve l'absence de table.

    Sans lui, la condition 4 ne mesure que la compatibilite de la facade, pas
    l'alignement de la valeur distribuee (P3 de la revue NanoClaw).
    """
    observations = _observations(statut_cle_invalide_facade=200)
    verdict = module.verifier_conditions(observations)
    condition = verdict["conditions"]["valeur_serveur_alignee"]
    assert condition["tenue"] is False
    assert "non rejete" in condition["detail"]


def test_un_temoin_negatif_non_measure_ne_tient_pas_la_condition_4():
    observations = _observations(statut_cle_invalide_facade=None)
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["valeur_serveur_alignee"]["tenue"] is False


def test_le_temoin_negatif_rejete_tenient_la_condition_4():
    observations = _observations(statut_cle_invalide_facade=401)
    verdict = module.verifier_conditions(observations)
    assert verdict["conditions"]["valeur_serveur_alignee"]["tenue"] is True


def test_le_signal_d_identite_detecte_deux_servings_differents():
    direct = {
        "comparaison": {
            "facade_model_echo": "swift-1.5-27b",
            "direct_model_echo": "qwen4-35b-a3b",
            "textes_identiques": False,
        }
    }
    observations = _observations(direct=direct)
    verdict = module.verifier_conditions(observations)
    signal = verdict["signaux"]["identite_serving"]
    assert signal["verdict"] == "SERVING DIFFERENT"
    assert verdict["gate"] == "RENDU", "un signal hors gate ne fait pas basculer le verdict"


def test_un_signal_d_identite_non_mesure_ne_vaut_pas_serving_different():
    """Une voie muette ne prouve pas une difference de serving (P2 de la revue).

    Faux vert mesure le 2026-12-16 : un `content` absent devenait
    `textes_identiques = False`, donc « SERVING DIFFERENT ».
    """
    direct = {
        "comparaison": {
            "facade_model_echo": "swift-1.5-27b",
            "direct_model_echo": None,
            "textes_identiques": None,
        }
    }
    verdict = module.verifier_conditions(_observations(direct=direct))
    signal = verdict["signaux"]["identite_serving"]
    assert signal["verdict"] == "NON MESURE"


def test_le_signal_de_derive_consommateur_detecte_la_cle_hors_phase():
    observations = _observations(statut_cle_distribuee_direct=401, statut_cle_locale_direct=200)
    verdict = module.verifier_conditions(observations)
    assert verdict["signaux"]["derive_consommateur"]["verdict"] == "CLE LOCALE HORS PHASE"


def test_la_reformulation_restreint_la_condition_2_aux_semantiques_utilisees():
    carnets = [
        {"chemin": "10b", "cles_api": ["chat_template_kwargs", "max_tokens", "stream"]},
        {"chemin": "10c", "cles_api": ["chat_template_kwargs", "max_completion_tokens", "stream"]},
    ]
    observations = _observations(seed_a="un", seed_b="autre", carnets=carnets)
    observations["facade"]["max_completion_tokens"] = {"budget": 12, "usage": {"completion_tokens": 12}}
    observations["facade"]["max_tokens"] = {"budget": 12, "usage": {"completion_tokens": 12}}
    observations["facade"]["stream"] = {"marqueur_fin": True, "deltas_contenu": 7}
    verdict = module.verifier_conditions(observations)
    assert verdict["gate"] == "NON_RENDU", "le gate ecrit dans le document reste le gate"
    reformulation = verdict["reformulation"]
    assert reformulation["applicable"] is True
    assert reformulation["semantiques_utilisees"] == [
        "chat_template_kwargs",
        "max_completion_tokens",
        "max_tokens",
        "stream",
    ]
    assert reformulation["tenue"] is True
    assert reformulation["gate"] == "RENDU"


def test_un_max_tokens_inferieur_au_budget_ne_prouve_pas_le_relayage():
    """Une reponse arretee avant le budget ne prouve pas que le budget a ete pris.

    P3 de la revue NanoClaw : le predicat `<= budget` confondait
    « compatible » et « prouve ».
    """
    verdict = module._verdict_max_tokens({"budget": 12, "usage": {"completion_tokens": 9}})
    assert verdict["relayee"] is False
    assert "pour un budget de 12" in verdict["detail"]


def test_un_budget_de_completion_ignore_ne_vingule_pas_la_reformulation():
    carnets = [{"chemin": "10c", "cles_api": ["chat_template_kwargs", "max_completion_tokens"]}]
    observations = _observations(carnets=carnets)
    observations["facade"]["max_completion_tokens"] = {"budget": 12, "usage": {"completion_tokens": 47}}
    verdict = module.verifier_conditions(observations)
    assert verdict["signaux"]["parametres_hors_liste"]["max_completion_tokens"]["relayee"] is False
    assert verdict["reformulation"]["tenue"] is False


def test_un_flux_sans_marqueur_de_fin_n_est_pas_relaye():
    observations = _observations()
    observations["facade"]["stream"] = {"marqueur_fin": False, "deltas_contenu": 3}
    verdict = module.verifier_conditions(observations)
    assert verdict["signaux"]["parametres_hors_liste"]["stream"]["relayee"] is False


# -------------------------------------------- 4. contrat de l'organe CLI


def test_l_aide_de_l_organe_rend_un_code_nul_avec_description():
    termine = subprocess.run(
        [sys.executable, str(ORGAN_PATH), "--help"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
    )
    assert termine.returncode == 0, termine.stderr[-500:]
    assert "usage:" in (termine.stdout or "").lower()
    assert "reouverture" in (termine.stdout or "").lower()


def test_l_organe_refuse_de_mesurer_sans_cle_et_ne_la_demande_pas():
    env = {k: v for k, v in __import__("os").environ.items() if k != "CLAUDISH_PROXY_KEY"}
    termine = subprocess.run(
        [sys.executable, str(ORGAN_PATH)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
        env=env,
    )
    assert termine.returncode == 2
    assert "agent_keyring" in (termine.stderr or "")
    assert "CLAUDISH_PROXY_KEY=" in (termine.stderr or "")


def test_le_code_source_de_l_organe_ne_demande_jamais_de_valeur_de_cle():
    source = ORGAN_PATH.read_text(encoding="utf-8")
    assert "print(cle" not in source
    assert "print(f\"{cle}" not in source
    # la cle ne doit etre rendue ni dans le JSON ni dans les messages
    assert "Authorization" in source, "l'ecriture de l'en-tete est attendue"
    for motif in ("print(key", "f\"{cle}\"", "'{cle}'"):
        assert motif not in source
