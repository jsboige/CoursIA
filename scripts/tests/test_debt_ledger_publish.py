#!/usr/bin/env python3
"""Le coeur pur de la PUBLICATION du registre (`debt_ledger_publish`).

Ce fichier porte deux temoins :

* les TESTS DES FONCTIONS PURES -- chaque decision de la publication est
  appelee sur des donnees enregistrees : ni disque, ni reseau, ni horloge,
  ni journal. Les entrees sont REALES (des enveloppes de gpio construites
  par l'organe lui-meme), pas des chaines de remplissage ;
* le TEMOIN DE PURETE -- un test lit l'ARBRE SYNTAXTIQUE du module et
  verifie qu'il n'appelle personne : ni `subprocess`, ni `os`, ni
  `open`.

Le contrat de la COMMANDE n'est pas verifie ici : il l'est par les tests de
`scripts/tests/test_debt_ledger.py` (publication de bout en bout dans un
bac a sable git LOCAL) et par le harnais d'equivalence de la tranche, qui
compare l'organe d'AVANT et l'organe d'APRES sur des scenarios reels.
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination" / "ledger"))

import debt_ledger as dl  # noqa: E402
import debt_ledger_publish as publish  # noqa: E402

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "coordination" / "ledger" / "debt_ledger_publish.py"
ORGAN_PATH = HERE.parent / "coordination" / "ledger" / "debt_ledger.py"

#: La branche dediee du registre GPU.
BRANCHE = dl.GIT_LEDGER_BRANCH
#: Le fichier de la machine sur cette branche.
REL = "gpu-reservation/myia-ai-01.jsonl"


# --- les entrees REELLES -----------------------------------------------------


def _observation_gpu(*, machine: str = "myia-ai-01", gpu_index: int = 2) -> dict:
    """Une observation GPU valide, construite par l'organe lui-meme."""
    return dl.parse_observation(
        {
            "schema": dl.OBSERVATION_SCHEMA,
            "ledger": dl.GPU_RESERVATION,
            "actor": "myia-ai-01:CoursIA-2",
            "observed_at": "2026-09-17T19:00:00Z",
            "confidence": "high",
            "evidence": "nvidia-smi",
            "entity": {"machine": machine, "gpu_index": gpu_index},
            "fields": {
                "state": "held",
                "holder": "myia-ai-01:CoursIA-2",
                "workload": "run de test",
                "started_at": "2026-09-17T18:00:00Z",
                "expected_end": "2026-09-17T21:00:00Z",
            },
        },
        dl.GPU_RESERVATION,
    )


def _lignes(*observations: dict) -> list[str]:
    """Les enveloppes de ces observations, comme l'organe les rend."""
    return [dl.envelope_line(observation) for observation in observations]


# --- le texte publie : l'ajout seul -----------------------------------------


def test_le_texte_publie_ajoute_sans_reecrire():
    """Les lignes deja publiees sont RECOPIEES telles quelles."""
    base = "[OBS] \"observation_id\": \"obs-un\"\n"
    texte = publish.published_text(base, ["[OBS] \"observation_id\": \"obs-deux\""])
    assert texte == (
        "[OBS] \"observation_id\": \"obs-un\"\n"
        "[OBS] \"observation_id\": \"obs-deux\"\n"
    )


def test_le_texte_publie_repare_le_retour_a_la_ligne_manquant():
    """Sans retour a la ligne, la ligne nouvelle serait CONCATENEE.

    Le fichier porterait alors une ligne que le lecteur ne peut pas lire :
    l'ajout seul se mesurerait sur un fichier invalide.
    """
    texte = publish.published_text("[OBS] \"observation_id\": \"obs-un\"", ["nouvelle"])
    assert texte == "[OBS] \"observation_id\": \"obs-un\"\nnouvelle\n"
    assert texte.count("\n") == 2


def test_le_texte_publie_ne_touche_a_rien_quand_il_n_y_a_rien_a_publier():
    """Une publication sans rien a publier laisse le fichier intact."""
    assert publish.published_text("[OBS] \n", []) == "[OBS] \n"
    assert publish.published_text("", []) == ""


def test_le_texte_publie_conserve_l_ordre_des_lignes():
    """L'ordre du spool est l'ordre de publication."""
    lignes = ["un", "deux", "trois"]
    texte = publish.published_text("", lignes)
    assert texte == "un\ndeux\ntrois\n"
    assert texte.splitlines() == lignes


def test_le_texte_publie_porte_les_enveloppes_reelles():
    """Le texte publie porte les ENVELOPPES de l'organe, pas des chaines."""
    observation = _observation_gpu()
    ligne = dl.envelope_line(observation)
    texte = publish.published_text("", [ligne])
    assert texte == ligne + "\n"
    assert dl.parse_envelope(texte.strip()) == observation


# --- le worktree : l'index de la branche, ou un index vide ------------------


def test_la_branche_nee_donne_un_index_vide():
    """Sans tete epinglee, l'index est VIDE : la branche nee ne porte que
    les fichiers du ledger."""
    assert publish.index_arguments(None) == ["read-tree", "--empty"]
    assert publish.worktree_base(None) == "HEAD"


def test_la_branche_existante_donne_l_index_de_la_tete_epinglee():
    """Avec une tete epinglee, l'index est l'arbre de CETTE tete."""
    sha = "a" * 40
    assert publish.index_arguments(sha) == ["read-tree", sha]
    assert publish.worktree_base(sha) == sha


# --- le commit : ce qu'il porte et de quoi il descend ------------------------


def test_le_message_du_commit_nome_le_registre_la_machine_et_le_compte():
    assert publish.commit_message(
        dl.GPU_RESERVATION, "myia-ai-01", 3
    ) == "gpu-reservation: publish 3 observation(s) from myia-ai-01"


def test_le_commit_prend_le_parent_explicite():
    """Le parent est la tete EPINGLEE : l'ordre des arguments est fixe."""
    arguments = publish.commit_arguments("tree", dl.GPU_RESERVATION, "myia-ai-01", 2, "b" * 40)
    assert arguments == [
        "commit-tree",
        "tree",
        "-m",
        "gpu-reservation: publish 2 observation(s) from myia-ai-01",
        "-p",
        "b" * 40,
    ]


def test_le_commit_sans_parent_est_une_racine():
    """La branche nee : le commit n'a pas de parent, et son arbre ne porte
    que le fichier de la machine."""
    arguments = publish.commit_arguments("tree", dl.GPU_RESERVATION, "myia-ai-01", 1, None)
    assert arguments == [
        "commit-tree",
        "tree",
        "-m",
        "gpu-reservation: publish 1 observation(s) from myia-ai-01",
    ]
    assert "-p" not in arguments


# --- l'invariant de perimetre ------------------------------------------------


def test_les_chemins_touches_sont_nettoyes():
    """Les chemins de `diff-tree` sont lus ligne a ligne, vides ignores."""
    sortie = "gpu-reservation/myia-ai-01.jsonl\n\n  README.md  \n"
    assert publish.touched_paths(sortie) == [
        "gpu-reservation/myia-ai-01.jsonl",
        "README.md",
    ]
    assert publish.touched_paths("") == []


def test_le_perimetre_respecte_ne_rend_rien():
    """Le commit qui ne touche QUE le fichier de la machine passe."""
    assert publish.scope_violation([REL], REL, "c" * 40) is None


def test_le_perimetre_refuse_nomme_le_sha_et_les_chemins():
    """Le refus nomme le sha (l'operateur peut inspecter le commit) et les
    chemins qui n'auraient pas du etre touches."""
    motif = publish.scope_violation(["README.md"], REL, "c" * 40)
    assert motif is not None
    assert motif == (
        f"commit {'c' * 40} publie sur ['README.md'] au lieu de {REL} seule ; "
        "rien n'a ete pousse, le worktree temporaire a ete supprime"
    )


def test_le_perimetre_refuse_aussi_un_chemin_en_trop():
    """Un commit qui touche le bon fichier ET un autre est refuse."""
    motif = publish.scope_violation([REL, "README.md"], REL, "d" * 40)
    assert motif is not None
    assert "['" + REL + "', 'README.md']" in motif


# --- l'invariant d'ajout seul ------------------------------------------------


def test_les_identifiants_attendus_sont_ceux_des_observations():
    observations = [_observation_gpu(), _observation_gpu(gpu_index=3)]
    attendus = publish.wanted_ids(observations)
    assert attendus == {
        str(observations[0]["observation_id"]),
        str(observations[1]["observation_id"]),
    }


def test_l_ajout_seul_respecte_ne_rend_rien():
    """Rien n'a disparu, rien n'est absent : l'invariant tient."""
    assert publish.loss_report(["obs-un"], ["obs-un", "obs-deux"], ["obs-deux"], "e" * 40, REL) is None


def test_une_ligne_perdue_du_parent_est_nommee():
    """Une ligne du PARENT disparue du nouveau fichier est un refus."""
    motif = publish.loss_report(
        ["obs-un", "obs-perdu"], ["obs-un"], [], "e" * 40, REL
    )
    assert motif is not None
    assert motif == (
        f"commit {'e' * 40} sur {REL} : identifiants du parent perdus "
        "['obs-perdu'], observations a publier absentes (aucune) ; "
        "rien n'a ete pousse, le spool est intact"
    )


def test_une_observation_absente_du_commit_est_nommee():
    """Une observation a publier qui ne figure pas dans le commit est un
    refus -- elle resterait dans le spool, pour toujours."""
    motif = publish.loss_report([], [], ["obs-attendu"], "f" * 40, REL)
    assert motif is not None
    assert "identifiants du parent perdus (aucun)" in motif
    assert "observations a publier absentes ['obs-attendu']" in motif


def test_la_perte_et_l_absence_sont_nommees_ensemble():
    """Les deux motifs sont rendus ensemble, et tries."""
    motif = publish.loss_report(
        ["obs-z", "obs-a"], ["obs-z"], ["obs-b", "obs-a"], "a" * 40, REL
    )
    assert motif is not None
    assert "identifiants du parent perdus ['obs-a']" in motif
    assert "observations a publier absentes ['obs-a', 'obs-b']" in motif


# --- le refus de poussee ----------------------------------------------------


def test_le_refus_de_contenu_se_rejoue():
    """Le refus de CONTENU (la tete distante a bouge) se rejoue une fois."""
    refus = publish.push_refusal(1, "gpu-ledger", BRANCHE, "rejected")
    assert refus.retryable is True
    assert refus.reason == ""


def test_le_refus_fatal_ne_se_rejoue_pas():
    """Le refus FATAL du transport ou des identifiants ne se rejoue pas."""
    refus = publish.push_refusal(128, "gpu-ledger", BRANCHE, "Repository not found.")
    assert refus.retryable is False
    assert refus.reason == (
        f"push gpu-ledger/{BRANCHE} echoue (rc=128) : Repository not found. ; "
        "ce refus n'est PAS une concurrence -- un rejeu ne le reparera pas. "
        "Verifier l'identite git du depot PRIVE (jeton exporte dans "
        "l'environnement du processus) ; rien n'a ete pousse, le spool est intact"
    )


def test_le_refus_fatal_ne_ment_pas_sur_la_concurrence():
    """Un refus fatal n'est PAS une concurrence : ni le mot, ni le remede
    qui ne peut pas aboutir."""
    refus = publish.push_refusal(128, "gpu-ledger", BRANCHE, "Repository not found.")
    assert "(concurrence)" not in refus.reason
    assert "relancer publish" not in refus.reason
    assert "PAS une concurrence" in refus.reason


def test_le_refus_de_contenu_ne_nomme_pas_de_raison():
    """Le refus rejouable ne produit pas de message : il n'a rien a
    reprocher a personne, il a a etre rejoue."""
    assert publish.push_refusal(1, "gpu-ledger", BRANCHE, "rejected").reason == ""


# --- la verification apres poussee ------------------------------------------


def test_le_sha_distant_est_lu_dans_la_ls_remote():
    sortie = "1a2b3c\trefs/heads/" + BRANCHE + "\n"
    assert publish.remote_sha(sortie) == "1a2b3c"


def test_une_ls_remote_vide_ne_porte_aucun_sha():
    """Une liste vide ne vaut pas un sha : le refus doit nommer le vide."""
    assert publish.remote_sha("") == ""
    assert publish.remote_sha("\n") == ""


def test_une_verification_qui_porte_le_bon_sha_est_acceptee():
    assert publish.verification_failure("a" * 40, "a" * 40) is None


def test_une_verification_qui_porte_un_autre_sha_est_refusee():
    """Un push « reussi » qui publierait autre chose est un echec
    silencieux : il est refuse, et les deux sha sont nommes."""
    motif = publish.verification_failure("b" * 40, "a" * 40)
    assert motif is not None
    assert motif == (
        f"le ref distant porte {'b' * 40!r} et non {'a' * 40!r} "
        "(la poussee a publie autre chose que l'observation) ; "
        "relancer publish --git --emit"
    )


def test_l_echec_de_la_ls_remote_nomme_le_sha_pousse():
    """La verification a pu echouer alors que la poussee a ATTERRIR : le
    motif le dit, pour que le rejeu soit tente."""
    motif = publish.ls_remote_failure("gpu-ledger", "unable to access remote", "a" * 40)
    assert motif == (
        f"ls-remote gpu-ledger : unable to access remote (poussee vers {'a' * 40}) ; "
        "la poussee a pu ATTERRIR : relancer publish --git --emit "
        "-- si l'observation est deja sur la branche, ce second essai "
        "la DRAINE (published=false n'est pas une perte)"
    )


# --- la cible de poussee -----------------------------------------------------


def test_la_poussee_vise_le_sha_fabrique():
    assert publish.push_reference("a" * 40, BRANCHE) == f"{'a' * 40}:refs/heads/{BRANCHE}"


def test_la_poussee_ne_vise_jamais_head():
    """Le commit fabrique en plumbing ne deplace pas la HEAD du worktree :
    pousser `HEAD` publierait la tete du depot principal."""
    reference = publish.push_reference("a" * 40, BRANCHE)
    assert "HEAD" not in reference
    assert reference.startswith("a" * 40 + ":")


# --- les temoins -------------------------------------------------------------


def _imports_de_premier_niveau(src: str) -> list[str]:
    """Les imports du module, lus par AST : la frontiere se voit sur le code."""
    trouve: list[str] = []
    for node in ast.parse(src).body:
        if isinstance(node, ast.Import):
            trouve.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            trouve.append(node.module or "")
    return trouve


def test_le_module_ne_parle_a_personne():
    """Le module ne fait AUCUN appel exterieur : ni reseau, ni disque, ni
    horloge.

    Le garde est sur la SOURCE (le module ne doit importer ni subprocess, ni
    os, ni une bibliotheque de reseau) ; le temoin negatif verifie que le
    detecteur voit un second hote s'il y en a un.
    """
    src = MODULE_PATH.read_text(encoding="utf-8")
    imports = _imports_de_premier_niveau(src)
    for interdit in ("subprocess", "os", "socket", "requests", "urllib.request", "datetime"):
        assert interdit not in imports, interdit
    assert "open(" not in src
    # Temoin negatif : le detecteur doit VOIR un hote de trop.
    temoin = "import subprocess\nimport socket\n"
    assert _imports_de_premier_niveau(temoin) == ["subprocess", "socket"]


def test_l_organe_delegue_les_decisions_au_module():
    """L'organe ne peut pas redevenir le decideur : il appelle le module.

    Une decision reprise en dur dans l'organe quitte le module pur : le test
    echouerait sur la source, avant que la suite ne le dise.
    """
    src = ORGAN_PATH.read_text(encoding="utf-8")
    assert "import debt_ledger_publish as publish_decision" in src
    for appel in (
        "publish_decision.published_text(",
        "publish_decision.commit_arguments(",
        "publish_decision.scope_violation(",
        "publish_decision.loss_report(",
        "publish_decision.push_refusal(",
        "publish_decision.verification_failure(",
        "publish_decision.remote_sha(",
    ):
        assert appel in src, appel
