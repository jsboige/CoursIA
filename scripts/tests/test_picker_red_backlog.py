#!/usr/bin/env python3
"""La couche de DECISION du backlog rouge, testee sur fixtures enregistrees.

#26364 (T7) : la fonction `red_backlog` de `scripts/pick_idle_grain.py`
melangeait deux choses -- ce qui parle au reseau, a l'horloge, au disque et
au journal (le listing des PRs ouvertes, les etats GraphQL, les points de
review, les annotations de check-run, le fil des PRs, l'heure) et ce qui se
DECIDE (les causes d'une PR rouge, le classement par QUI PEUT AGIR, les
declencheurs de refus, le rendu de la file).

La deuxieme moitie est desormais dans `scripts/ci/picker_red_backlog.py` :
des fonctions PURES, dont voici les witnesses.

Ce que ces tests prouvent :
  * les CAUSES d'une PR rouge sont dans l'ordre ou la lane les lit -- la
    reserve non levee EN TETE, le detail des voix juste apres, la file
    saturee APRES les causes de fond ;
  * les DECLENCHEURS sont les memes, dans le meme ordre, et les DEUX
    orthographes de la cause de file (`file_saturation` / `file-saturation`)
    ne se confondent pas ;
  * le RENDU porte les memes cles, dans le meme ordre, avec les memes
    valeurs -- y compris sa forme « indisponible » ;
  * le module ne parle a PERSONNE : ni reseau, ni horloge, ni disque, ni
    journal (verifie sur son ARBRE SYNTAXTIQUE), et il n'importe JAMAIS
    l'organe.

Run: python -m pytest scripts/tests/test_picker_red_backlog.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import picker_red_backlog as prb  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "picker_red_backlog.py"
ORGANE_PATH = REPO_ROOT / "scripts" / "pick_idle_grain.py"

LANE = "myia-po-2026:CoursIA"


# --- fixtures enregistrees --------------------------------------------------
#
# Les entrees sont celles que l'organe mesure : une PR rouge porte son
# numero, son titre, son age ARRONDI (c'est l'age qui arme `aged`) et ses
# causes. Les causes sont les chaines REELLES que produit l'organe -- le
# vocabulaire des causes vit dans l'organe, ces tests n'en inventent pas.

CAUSE_SUBSTANCE = "check requis en echec : PR gate"
CAUSE_FILE_SATURATION = ("file_saturation : 2 check(s) tous pending depuis > "
                          "24h (faux-rouge non-reparable par la lane -- commenter "
                          "la PR + --ignore-red ou rerun/updater-branch si gel CI)")
CAUSE_PR_FILE_SATUREE = ("file-saturation : 1 check(s) requis en PENDING depuis "
                          "48h (cause infra -- commenter la PR puis --ignore-red)")
CAUSE_NITS = ("3 point(s) de review non leve(s) -> repondre, corriger en citant "
              "le commit, ou ouvrir une issue de suivi nommee")


def _rouge(number, age_hours, causes=None, title=None):
    """Une PR rouge de la lane, telle que l'organe la rend."""
    return {"number": number, "title": title or f"pr {number}",
            "age_hours": age_hours,
            "causes": list(causes) if causes else [CAUSE_SUBSTANCE],
            "is_adjacency": False}


def _classe(number, classe="lane", reason="mesure"):
    """Le verdict de classement d'une PR, tel que l'organe le rend."""
    return {"class": classe, "reason": reason, "number": number,
            "title": f"pr {number}", "age_hours": 30}


def _decision(red_entries=None, red_classes=None, nits_by_pr=None,
              **kw):
    """La decision rendue, avec les observations par defaut du module."""
    entrees = red_entries if red_entries is not None else []
    classes = red_classes if red_classes is not None else {
        entry["number"]: _classe(entry["number"]) for entry in entrees}
    params = dict(
        lane=LANE, threshold_hours=24, count_threshold=3,
        saturation_hours=24, wip_cap=5, red_entries=entrees,
        red_classes=classes, nits_by_pr=nits_by_pr or {},
        nits_unavailable=None, dwell_waiting=[], lane_by={},
        inherited={}, infra_rerun={}, base_undecided={},
        unresolved_aggregates=[], unattributed=[], wip_prs=[])
    params.update(kw)
    return prb.decide_red_backlog(**params)


# --- 1. les causes ----------------------------------------------------------


def test_une_reserve_non_levee_passe_en_tete_des_causes():
    """La reserve non levee est la seule cause qu'un `gh pr update-branch`
    ne levera jamais : elle passe EN TETE (mandat du 2026-08-24)."""
    causes = prb.red_causes([CAUSE_SUBSTANCE], {"count": 3}, None)
    assert causes[0] == CAUSE_NITS
    assert causes[1] == CAUSE_SUBSTANCE


def test_le_detail_des_voix_vient_apres_la_cause_de_reserve():
    """QUI tient la reserve, et sous quelle voix : sur sa propre ligne,
    juste apres la cause de reserve."""
    causes = prb.red_causes(
        [CAUSE_SUBSTANCE],
        {"count": 3, "authors": ["myia-ai-01"], "verdict": "CONCERNS",
         "verdict_surface": "review de corps"},
        None)
    assert causes[0] == CAUSE_NITS
    assert causes[1] == ("reserve(s) de : myia-ai-01 -- dernier verdict : "
                         "CONCERNS (review de corps)")
    assert causes[2] == CAUSE_SUBSTANCE


def test_une_surface_inconnue_est_dite_comme_telle():
    """Pas de surface lisible : la cause le dit, elle ne l'invente pas."""
    causes = prb.red_causes([], {"count": 1, "verdict": "CONCERNS"}, None)
    assert causes[1] == "dernier verdict : CONCERNS (surface inconnue)"


def test_une_ardoise_propre_ne_ajoute_aucune_cause():
    """Un compte de reserve a ZERO n'ajoute rien : une ardoise propre ne
    doit pas faire crier une cause de reserve."""
    assert prb.red_causes([CAUSE_SUBSTANCE], {"count": 0}, None) == [
        CAUSE_SUBSTANCE]


def test_la_file_saturee_se_ferme_apres_les_causes_de_fond():
    """Un rouge substance prime sur la file (la lane reparera la substance,
    la file draine naturellement)."""
    causes = prb.red_causes([CAUSE_SUBSTANCE], None, CAUSE_PR_FILE_SATUREE)
    assert causes == [CAUSE_SUBSTANCE, CAUSE_PR_FILE_SATUREE]


def test_les_causes_du_module_ne_touchent_pas_leur_entree():
    """Le module ne mute pas la liste qu'il recoit : la decision est
    lisible, et l'organe garde la main sur ses observations."""
    base = [CAUSE_SUBSTANCE]
    causes = prb.red_causes(base, {"count": 1}, CAUSE_PR_FILE_SATUREE)
    assert base == [CAUSE_SUBSTANCE]
    assert len(causes) == 3


def test_une_reserve_sans_compte_ne_declenche_rien():
    """Un detail sans compte n'est pas une reserve : `count` absent vaut
    zero, la cause n'apparait pas."""
    assert prb.red_causes([CAUSE_SUBSTANCE], {"authors": ["x"]}, None) == [
        CAUSE_SUBSTANCE]


# --- 2. les declencheurs ----------------------------------------------------


def test_une_reserve_non_levee_refuse_seule():
    """Une PR fraiche, sous tous les seuils, refuse par `nits`."""
    triggers = prb.triggers_for([_rouge(1, 2)], {1: {"count": 2}}, 24, 3)
    assert triggers == [prb.TRIGGER_NITS]


def test_une_ardoise_propre_ne_declenche_pas_nits():
    """`{"count": 0}` est un dict TOUJOURS truthy : sans le
    `.get("count")`, le trigger nits partirait sur une ardoise propre."""
    triggers = prb.triggers_for([_rouge(1, 2)], {1: {"count": 0}}, 24, 3)
    assert triggers == []


def test_une_rouge_vieille_arme_aged():
    """La queue longue : au-dela du seuil d'age."""
    triggers = prb.triggers_for([_rouge(1, 30)], {}, 24, 99)
    assert triggers == [prb.TRIGGER_AGED]


def test_le_tas_arme_count_meme_sans_age():
    """Le declencheur que l'age seul ne voyait pas (51/58 invisibles)."""
    triggers = prb.triggers_for([_rouge(1, 2), _rouge(2, 2), _rouge(3, 2)],
                                {}, 24, 3)
    assert triggers == [prb.TRIGGER_COUNT]


def test_le_declencheur_de_file_ne_se_confond_pas_avec_la_saturation():
    """Les DEUX orthographes coexistent et ne designent pas la meme chose :
    `file_saturation` (le rollup tout en attente) arme le declencheur
    `file_saturation`, `file-saturation` (la PR file-saturee, datee par ses
    checks) arme le declencheur `saturation`."""
    pseudo = [_rouge(1, 30, [CAUSE_FILE_SATURATION])]
    assert prb.triggers_for(pseudo, {}, 24, 99) == [
        prb.TRIGGER_FILE_SATURATION, prb.TRIGGER_AGED]

    saturee = [_rouge(2, 30, [CAUSE_PR_FILE_SATUREE])]
    assert prb.triggers_for(saturee, {}, 24, 99) == [
        prb.TRIGGER_AGED, prb.TRIGGER_SATURATION]


def test_une_file_saturee_jeune_ne_arme_pas_le_declencheur_de_file():
    """Le declencheur de file exige l'age : une PR file-saturee mais jeune
    n'est pas encore une queue qui pourrit."""
    pseudo = [_rouge(1, 2, [CAUSE_FILE_SATURATION])]
    assert prb.triggers_for(pseudo, {}, 24, 99) == []


def test_les_declencheurs_viennent_dans_l_ordre_du_mandat():
    """L'ordre est celui du mandat du 2026-08-24 : les reserves d'abord,
    puis la file, puis l'age, puis le tas."""
    entrees = [_rouge(1, 30, [CAUSE_FILE_SATURATION]),
               _rouge(2, 30), _rouge(3, 30), _rouge(4, 2)]
    triggers = prb.triggers_for(entrees, {4: {"count": 1}}, 24, 3)
    assert triggers == [prb.TRIGGER_NITS, prb.TRIGGER_FILE_SATURATION,
                        prb.TRIGGER_AGED, prb.TRIGGER_COUNT]


def test_une_rouge_d_une_autre_classe_ne_declenche_rien():
    """Seule la classe `lane` arme la file : les autres sont rendues."""
    entrees = [_rouge(1, 30)]
    decision = _decision(red_entries=entrees,
                         red_classes={1: _classe(1, "gel", "gel pose par ai-01")})
    assert decision["triggers"] == []
    assert decision["red"] == []


# --- 3. le rendu ------------------------------------------------------------


def test_le_rendu_porte_les_cles_du_contrat_dans_le_meme_ordre():
    """L'ordre des cles se voit dans le JSON : le lecteur de la sortie JSON
    les relit dans cet ordre."""
    attendu = ["red", "aged", "triggers", "red_classes", "waiting_others",
               "red_count", "red_all_count", "red_hours", "red_count_threshold",
               "saturation_hours", "unattributed_blocked", "base_inherited",
               "infra_rerun", "base_undecided", "base_unresolved",
               "dwell_waiting", "nits_unavailable", "wip_prs", "wip_count",
               "wip_cap", "wip_triggered"]
    assert list(_decision().keys()) == attendu


def test_le_rendu_indisponible_porte_le_meme_contrat():
    """Mesure indisponible : une liste vide, jamais une cle absente
    (#25522). Le garde qui ne peut pas mesurer ne bloque pas -- il le dit."""
    payload = prb.unavailable_backlog("TimeoutError",
                                      saturation_hours=24, wip_cap=5)
    assert payload["unavailable"] == "TimeoutError"
    assert payload["red"] == []
    assert payload["triggers"] == []
    assert payload["red_classes"] == {}
    assert payload["red_count"] == 0
    assert payload["red_all_count"] == 0
    assert payload["nits_unavailable"] is None
    assert payload["wip_prs"] == []
    assert payload["wip_count"] is None
    assert payload["wip_cap"] == 5
    assert payload["wip_triggered"] is False
    assert list(payload.keys())[:3] == ["unavailable", "red", "triggers"]


def test_les_rouges_sont_triees_les_plus_vieilles_d_abord():
    """Le tri est une decision : elle se voit dans l'ordre du JSON."""
    entrees = [_rouge(1, 2), _rouge(2, 30), _rouge(3, 10)]
    decision = _decision(red_entries=entrees)
    assert [r["number"] for r in decision["red"]] == [2, 3, 1]
    assert [r["number"] for r in decision["aged"]] == [2]


def test_les_autres_classes_sont_rendues_sans_bloquer():
    """#25522 : la classe qui n'attend pas la lane est DITE, pas opposee."""
    entrees = [_rouge(1, 30), _rouge(2, 40)]
    classes = {1: _classe(1, "lane", "vrai rouge"),
               2: _classe(2, "infra", "jambe annulee")}
    decision = _decision(red_entries=entrees, red_classes=classes)
    assert [r["number"] for r in decision["red"]] == [1]
    assert decision["red_all_count"] == 2
    assert decision["waiting_others"] == [
        {"number": 2, "title": "pr 2", "age_hours": 40, "class": "infra",
         "reason": "jambe annulee", "causes": [CAUSE_SUBSTANCE]}]


def test_le_classement_est_indexe_par_numero_de_pr():
    """L'index JSON est indexe par numero de PR (en chaine), dans l'ordre
    de la file."""
    entrees = [_rouge(7, 30)]
    decision = _decision(red_entries=entrees)
    assert list(decision["red_classes"].keys()) == ["7"]
    assert decision["red_classes"]["7"]["class"] == "lane"


def test_un_agregateur_tranche_par_dwell_ne_reste_pas_non_resolu():
    """#15910 : un agregateur tranche par DWELL n'est PAS « non resolu » --
    sinon la sortie annonce « organe non lisible » sur un rouge dont on sait
    qu'il n'y a rien a reparer."""
    decision = _decision(
        dwell_waiting=[{"number": 5, "check": "PR gate", "state": "dwell",
                        "lift_at": None, "remaining_min": 30}],
        unresolved_aggregates=[("PR gate", 5)])
    assert decision["base_unresolved"] == []


def test_un_agregateur_non_resolu_est_decoupe_par_lane():
    """#14567 : le rouge non resolu est dit, et decoupe entre la lane et les
    PRs etrangeres -- une lane ne doit pas partir chercher un defaut qui
    n'est pas le sien."""
    decision = _decision(
        lane_by={5: LANE, 9: "myia-po-2023:CoursIA", 11: None},
        unresolved_aggregates=[("PR gate", 5), ("PR gate", 9),
                               ("PR gate", 11)])
    assert decision["base_unresolved"] == [
        {"check": "PR gate", "prs": [5, 9, 11], "prs_lane": [5],
         "prs_foreign": [9, 11]}]


def test_les_etats_de_base_sont_rendus_dans_le_meme_ordre():
    """L'imputation a la base, le rejeu et l'absence de mesure sont trois
    etats distincts (#17154) : ils ne se confondent pas."""
    decision = _decision(
        inherited={"Scripts Tests (CPU)": [1, 2]},
        infra_rerun={"PR gate": [3]},
        base_undecided={"Docs build": [4]})
    assert decision["base_inherited"] == [
        {"check": "Scripts Tests (CPU)", "corroborated_by": [1, 2]}]
    assert decision["infra_rerun"] == [
        {"check": "PR gate", "corroborated_by": [3]}]
    assert decision["base_undecided"] == [
        {"check": "Docs build", "corroborated_by": [4]}]


def test_les_causes_sont_reportees_sur_la_file_wip():
    """Q41 : la file WIP dit POURQUOI chaque PR attend, quand la cause est
    connue -- sans payer un second etat GraphQL."""
    wip = [{"number": 1, "title": "pr 1", "age_hours": 30, "is_draft": False},
           {"number": 2, "title": "pr 2", "age_hours": 10, "is_draft": True}]
    decision = _decision(red_entries=[_rouge(1, 30)], wip_prs=wip)
    assert decision["wip_prs"][0]["causes"] == [CAUSE_SUBSTANCE]
    assert decision["wip_prs"][1]["causes"] == []
    assert decision["wip_count"] == 2
    assert decision["wip_triggered"] is False


def test_le_plafond_wip_declenche_a_la_limite():
    """Q41 : compte >= plafond ; plafond 0 = desactive."""
    wip = [{"number": 1, "title": "pr 1", "age_hours": 30, "is_draft": False}]
    assert _decision(wip_prs=wip, wip_cap=1)["wip_triggered"] is True
    assert _decision(wip_prs=wip, wip_cap=2)["wip_triggered"] is False
    assert _decision(wip_prs=wip, wip_cap=0)["wip_triggered"] is False


def test_le_seuil_de_saturation_tombe_sur_le_seuil_d_age():
    """Pas de parametre a retenir de plus : le seuil de saturation vaut celui
    de l'age par defaut (#12830)."""
    assert prb.resolve_saturation_hours(None, 24) == 24
    assert prb.resolve_saturation_hours(48, 24) == 48
    assert prb.resolve_saturation_hours(0, 24) == 0


def test_une_pr_sans_cause_ne_devient_pas_rouge():
    """Une PR dont l'etat est illisible n'a pas de cause : elle n'entre pas
    dans la file."""
    decision = _decision(red_entries=[])
    assert decision["red"] == []
    assert decision["red_all_count"] == 0
    assert decision["triggers"] == []


# --- 4. la purete du module -------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal, ni sortie -- sur
    l'ARBRE SYNTAXTIQUE.

    La lecture se fait sur l'arbre et non sur le texte : la docstring du
    module parle de reseau et d'horloge pour dire ce que le module ne fait
    PAS, et un tri par motif la confondrait avec un appel reel.
    """
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent", "argparse", "datetime", "random", "http", "ftplib",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}")
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}")


def test_le_module_n_appelle_ni_le_journal_ni_le_disque():
    """Aucun `print`, aucune `open`, aucun `sleep` : le module se teste
    hors ligne, sur des fixtures enregistrees."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
        "input", "eval", "exec", "compile", "__import__",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()")


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il ne fait que decider sur des
    donnees recues."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, f"le module de decision ne lit pas l'horloge ({nom}())"


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme.

    Un module de decision qui importerait l'organe formerait un cycle :
    l'organe importerait le module, qui importerait l'organe.
    """
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            noms = [alias.name for alias in noeud.names]
        elif isinstance(noeud, ast.ImportFrom):
            noms = [noeud.module or ""]
        else:
            continue
        for nom in noms:
            assert nom not in ("pick_idle_grain", "scripts"), (
                f"le module de decision ne doit pas importer l'organe ({nom})")


def test_le_module_ne_decide_pas_de_verdict_tout_seul():
    """Un module de decision ne rend AUCUN code de sortie a la ligne de
    commande : il rend des decisions, l'organe les applique."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "def main(" not in source
    assert "sys.exit" not in source
    assert "__main__" not in source


def test_le_vocabulaire_vit_dans_le_module_et_l_organe_le_re_expose():
    """Une seule definition, jamais deux : l'organe re-expose les memes
    noms, et les tests epingles du depot les relisent toujours."""
    import pick_idle_grain as pig

    assert pig.RED_CLASS_LANE == prb.RED_CLASS_LANE == "lane"
    assert pig.RED_CLASS_COORDINATEUR == prb.RED_CLASS_COORDINATEUR
    assert pig.RED_CLASS_GEL == prb.RED_CLASS_GEL
    assert pig.RED_CLASS_INFRA == prb.RED_CLASS_INFRA
    assert pig.RED_CLASSES_OTHERS == prb.RED_CLASSES_OTHERS


def test_l_organe_appelle_le_module_pour_la_decision():
    """La decision ne se decide pas a deux endroits : l'organe appelle le
    module, et le module ne connait que des observations."""
    source = ORGANE_PATH.read_text(encoding="utf-8")
    assert "picker_red_backlog.decide_red_backlog(" in source
    assert "picker_red_backlog.red_causes(" in source
    assert "picker_red_backlog.sort_red_entries(" in source
    assert "triggers.append" not in source


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
