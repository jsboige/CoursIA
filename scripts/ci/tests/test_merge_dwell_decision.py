"""Tests du module pur de décision du plancher de fusion (#26364, tranche T7).

`scripts/ci/merge_dwell_decision.py` est la COUCHE DE DÉCISION de l'organe
`scripts/ci/merge_dwell.py` : il reçoit des faits DÉJÀ mesurés (les runs d'un
workflow, les check-runs d'une tête, les racines shallow d'un dépôt) et rend
la FORME de la décision -- le verdict du plancher, le motif d'un rouge, la
mort d'une racine. Ce module ne parle à PERSONNE -- ni disque, ni git, ni
réseau, ni horloge, ni code de sortie ; un test le vérifie sur son ARBRE
SYNTAXTIQUE, avec son témoin négatif.

Les tests ci-dessous pinnent le contrat du module : le verdict du plancher,
la forme du message et son inverse, le motif d'un rouge de `main`, les
organes rouges qu'une PR répare, la mort d'une racine shallow, le parcours
d'ascendance -- et la PURETÉ du module, qui est la promesse de cette tranche.
"""

from __future__ import annotations

import ast
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1]
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import merge_dwell  # noqa: E402
import merge_dwell_decision as md  # noqa: E402

MODULE_PATH = CI_DIR / "merge_dwell_decision.py"

NOW = datetime(2026, 9, 7, 12, 0, 0, tzinfo=timezone.utc)

#: Le nom GitHub du workflow qui peut porter un rouge de `main`.
WORKFLOW = "Scripts & Notebook-Tools Tests"


# --------------------------------------------------------------------------
# Le VERDICT du plancher
# --------------------------------------------------------------------------
def test_plancher_desactive_leve_immediatement():
    ok, remaining, message = md.evaluate(NOW - timedelta(minutes=1), NOW, 0.0)
    assert ok is True
    assert remaining == 0.0
    assert "desactive" in message


def test_plancher_negatif_desactive_autant():
    ok, _remaining, _message = md.evaluate(NOW, NOW, -5.0)
    assert ok is True


def test_tete_jeune_refusee():
    ok, remaining, message = md.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    assert ok is False
    assert abs(remaining - 115.0) < 1e-6
    assert "reste 115 min" in message


def test_tete_agee_acceptee():
    ok, remaining, message = md.evaluate(NOW - timedelta(minutes=121), NOW, 120.0)
    assert ok is True
    assert remaining == 0.0
    assert "dwell ecoule" in message


def test_bord_exact_accepte():
    """À 120 min pile le plancher est écoulé -- un plancher, pas un plafond."""
    ok, _remaining, _message = md.evaluate(
        NOW - timedelta(minutes=120), NOW, 120.0
    )
    assert ok is True


def test_tete_dans_le_futur_refusee():
    """Une horloge qui recule ne rend pas la tête « très vieille »."""
    ok, remaining, _message = md.evaluate(NOW + timedelta(minutes=30), NOW, 120.0)
    assert ok is False
    assert remaining > 120.0


def test_derogation_leve_le_plancher():
    ok, remaining, message = md.evaluate(
        NOW - timedelta(minutes=1), NOW, 120.0, waived=True
    )
    assert ok is True
    assert remaining == 0.0
    assert md.WAIVER_LABEL in message


def test_derogation_rend_le_motif_releve():
    """Une dérogation sans motif publié serait une ligne de label que rien
    ne justifie au moment de la relire."""
    _ok, _remaining, message = md.evaluate(
        NOW - timedelta(minutes=1), NOW, 120.0, waived=True,
        waiver_motif="main rouge: workflow `X` en echec sur main (run 1)",
    )
    assert "main rouge" in message
    assert "run 1" in message


def test_derogation_sans_motif_ne_rend_pas_de_suffixe():
    _ok, _remaining, message = md.evaluate(
        NOW - timedelta(minutes=1), NOW, 120.0, waived=True
    )
    assert " -- " not in message


def test_message_annonce_le_premier_sweep_strictement_posterieur():
    """#16092 : l'heure du plancher brut tait que le sweep `:07` est
    antérieur d'une fraction d'heure sur la majorité des PRs."""
    _ok, _remaining, message = md.evaluate(NOW, NOW, 120.0)
    assert "2026-09-07T14:07:00Z" in message


def test_message_annonce_le_sweep_du_suivant_si_le_cours_est_passe():
    """Un plancher qui tombe après le `:07` attend le sweep de l'heure
    suivante, jamais celui qui vient de passer."""
    _ok, _remaining, message = md.evaluate(
        NOW.replace(hour=11, minute=48), NOW, 20.0
    )
    assert "2026-09-07T13:07:00Z" in message


def test_le_verdict_est_deterministe():
    premier = md.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    second = md.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    assert premier == second


# --------------------------------------------------------------------------
# La FORME du message et son inverse
# --------------------------------------------------------------------------
def test_parse_pending_message_lit_un_minuteur():
    _ok, _remaining, message = md.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    parsed = md.parse_pending_message(message)
    assert parsed == {
        "head_at": "2026-09-07T11:55:00Z",
        "dwell_min": 120,
        "remaining_min": 115,
        "lift_at": "2026-09-07T14:07:00Z",
    }


def test_parse_pending_message_ignore_un_plancher_ecoule():
    _ok, _remaining, message = md.evaluate(
        NOW - timedelta(minutes=121), NOW, 120.0
    )
    assert md.parse_pending_message(message) is None


def test_parse_pending_message_ignore_une_derogation():
    _ok, _remaining, message = md.evaluate(
        NOW - timedelta(minutes=1), NOW, 120.0, waived=True
    )
    assert md.parse_pending_message(message) is None


def test_parse_pending_message_ignore_un_texte_etranger():
    assert md.parse_pending_message("texte etranger") is None
    assert md.parse_pending_message("") is None
    assert md.parse_pending_message(None) is None


def test_parse_pending_message_accepte_le_suffixe_de_derogation_non_remplie():
    """Le message du minuteur reste lisible quand la dérogation s'ajoute."""
    _ok, _remaining, message = md.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    parsed = md.parse_pending_message(message + " -- label `x` present")
    assert parsed is not None
    assert parsed["remaining_min"] == 115


# --------------------------------------------------------------------------
# Le MOTIF d'un rouge sur la branche par défaut
# --------------------------------------------------------------------------
def _run(conclusion, identifiant, created, name=WORKFLOW):
    return {
        "id": identifiant,
        "name": name,
        "conclusion": conclusion,
        "created_at": created,
        "html_url": "https://github.com/o/r/actions/runs/{}".format(identifiant),
    }


#: Fenêtre réelle de #19069 : deux `cancelled` devant un `failure`.
_CANCELLED_THEN_RED = [
    _run("cancelled", 37225475490, "2026-10-04T18:42:36Z"),
    _run("cancelled", 37225454684, "2026-10-04T18:42:18Z"),
    _run("failure", 37225392464, "2026-10-04T18:41:19Z"),
]


def test_main_red_motif_ouvre_sur_un_rouge_meme_derriere_des_cancelled():
    motif = md.main_red_motif(
        "main", [(WORKFLOW, _CANCELLED_THEN_RED)]
    )
    assert motif == (
        "main rouge: workflow `Scripts & Notebook-Tools Tests` en echec "
        "sur main (run 37225392464)"
    )


def test_main_red_motif_ferme_si_le_run_reelement_conclu_est_vert():
    runs = _CANCELLED_THEN_RED[:2] + [
        _run("success", 37225392464, "2026-10-04T18:41:19Z")
    ]
    assert md.main_red_motif("main", [(WORKFLOW, runs)]) is None


def test_main_red_motif_ferme_si_aucun_run_ne_porte_pas_de_verdict():
    """Fail-closed : une couleur illisible ne vaut pas rouge."""
    assert md.main_red_motif(
        "main", [(WORKFLOW, _CANCELLED_THEN_RED[:2])]
    ) is None


def test_main_red_motif_ferme_sans_measured_run():
    assert md.main_red_motif("main", []) is None
    assert md.main_red_motif("main", [(WORKFLOW, [])]) is None


def test_main_red_motif_ignore_un_run_au_nom_derive():
    """Un nom GitHub dérivé ne fait PAS évoluer silencieusement le verdict."""
    runs = [_run("failure", 1, "2026-10-04T18:41:19Z", name="Autre Workflow")]
    assert md.main_red_motif("main", [(WORKFLOW, runs)]) is None


def test_main_red_motif_le_plus_frais_des_workflows_gagne():
    """Pli latest-wins : un seul verdict de rouge suffit, le plus frais
    gagne."""
    vieux = [(WORKFLOW, [_run("failure", 1, "2026-10-04T18:00:00Z")])]
    frais = [("Autre Workflow", [
        _run("failure", 2, "2026-10-05T19:00:00Z", name="Autre Workflow")])]
    motif = md.main_red_motif("main", vieux + frais)
    assert "run 2" in motif
    assert "Autre Workflow" in motif


def test_main_red_motif_nomme_la_conclusion_quand_elle_nest_pas_failure():
    """#19180 : `timed_out` et `startup_failure` sont des rouges réels."""
    for conclusion in ("timed_out", "startup_failure"):
        runs = [_run(conclusion, 2002, "2026-10-05T00:40:00Z")]
        motif = md.main_red_motif("main", [(WORKFLOW, runs)])
        assert motif is not None
        assert conclusion in motif
        assert "run 2002" in motif


def test_main_red_motif_ignore_une_entree_pas_dict():
    runs = ["pas un run", _run("failure", 5, "2026-10-05T00:40:00Z")]
    motif = md.main_red_motif("main", [(WORKFLOW, runs)])
    assert motif is not None
    assert "run 5" in motif


# --------------------------------------------------------------------------
# Les ORGANES ROUGES qu'une PR répare
# --------------------------------------------------------------------------
def _check_run(conclusion, identifiant, started, name="Live-read freshness"):
    return {
        "id": identifiant,
        "name": name,
        "conclusion": conclusion,
        "started_at": started,
    }


def test_red_organs_collecte_le_rouge_de_la_tete_de_la_branche():
    reds = md.red_organs(
        "main", {"Live-read freshness": _check_run("failure", 1, "2026-01-01T00:00:00Z")}, {}
    )
    assert list(reds) == ["Live-read freshness"]
    assert reds["Live-read freshness"][1] == "tete de main"


def test_red_organs_ajoute_le_rouge_des_commits_anterieurs():
    reds = md.red_organs(
        "main",
        {},
        {"Live-read freshness": _check_run("failure", 2, "2026-01-01T00:00:00Z")},
    )
    assert reds["Live-read freshness"][1] == "commit anterieur de la PR"


def test_red_organs_la_tete_prime_sur_le_commit_anterieur():
    reds = md.red_organs(
        "main",
        {"Live-read freshness": _check_run("failure", 1, "2026-01-02T00:00:00Z")},
        {"Live-read freshness": _check_run("failure", 2, "2026-01-01T00:00:00Z")},
    )
    assert reds["Live-read freshness"][0]["id"] == 1
    assert reds["Live-read freshness"][1] == "tete de main"


def test_red_organs_ignore_un_organe_vert():
    reds = md.red_organs(
        "main", {"Live-read freshness": _check_run("success", 1, "2026-01-01T00:00:00Z")}, {}
    )
    assert reds == {}


def test_red_organs_sans_rien_rend_un_dictionnaire_vide():
    assert md.red_organs("main", {}, {}) == {}


def test_repair_motif_ouvre_quand_la_pr_repare_le_rouge():
    reds = md.red_organs(
        "main", {"Live-read freshness": _check_run("failure", 1, "2026-01-01T00:00:00Z")}, {}
    )
    head = {"Live-read freshness": _check_run("success", 2, "2026-01-02T00:00:00Z")}
    motif = md.repair_motif(reds, head)
    assert motif == (
        "organe `Live-read freshness` en echec (tete de main, check-run 1) "
        "-- repare a la tete de la PR (check-run 2 poste apres le rouge)"
    )


def test_repair_motif_refuse_un_vert_anterieur_au_rouge():
    """Un vert antérieur au rouge ne prouve aucune réparation."""
    reds = md.red_organs(
        "main", {"Live-read freshness": _check_run("failure", 1, "2026-01-05T00:00:00Z")}, {}
    )
    head = {"Live-read freshness": _check_run("success", 2, "2026-01-01T00:00:00Z")}
    assert md.repair_motif(reds, head) is None


def test_repair_motif_refuse_un_vert_de_la_meme_heure():
    reds = md.red_organs(
        "main", {"Live-read freshness": _check_run("failure", 1, "2026-01-01T00:00:00Z")}, {}
    )
    head = {"Live-read freshness": _check_run("success", 2, "2026-01-01T00:00:00Z")}
    assert md.repair_motif(reds, head) is None


def test_repair_motif_refuse_un_organe_encore_rouge_a_la_tete():
    reds = md.red_organs(
        "main", {"Live-read freshness": _check_run("failure", 1, "2026-01-01T00:00:00Z")}, {}
    )
    head = {"Live-read freshness": _check_run("failure", 2, "2026-01-02T00:00:00Z")}
    assert md.repair_motif(reds, head) is None


def test_repair_motif_sans_rouge_rend_none():
    assert md.repair_motif({}, {"Live-read freshness": _check_run("success", 2, "2026-01-02T00:00:00Z")}) is None


def test_repair_motif_ouvre_sur_le_premier_organe_du_tri():
    reds = md.red_organs(
        "main",
        {
            "B": _check_run("failure", 1, "2026-01-01T00:00:00Z", name="B"),
            "A": _check_run("failure", 2, "2026-01-01T00:00:00Z", name="A"),
        },
        {},
    )
    head = {
        "A": _check_run("success", 3, "2026-01-02T00:00:00Z", name="A"),
        "B": _check_run("success", 4, "2026-01-02T00:00:00Z", name="B"),
    }
    motif = md.repair_motif(reds, head)
    assert motif is not None
    assert "`A`" in motif


# --------------------------------------------------------------------------
# La MORT d'une racine shallow
# --------------------------------------------------------------------------
def test_prune_next_measure_donne_les_mesures_dans_l_ordre():
    faits: dict = {}
    for attendu in md.PRUNE_MESURES:
        assert md.prune_next_measure(faits) == attendu
        faits[attendu] = None
    assert md.prune_next_measure(faits) == ""


def test_prune_verdict_demande_les_refs_d_abord():
    assert md.prune_verdict({}) is None


def test_prune_verdict_garde_une_racine_contenue_par_une_ref():
    assert md.prune_verdict({"refs": True}) is False


def test_prune_verdict_garde_une_racine_de_refs_illisible():
    """Une lecture impossible ne vaut jamais un retrait."""
    assert md.prune_verdict({"refs": None}) is False


def test_prune_verdict_demande_l_atteignabilite():
    assert md.prune_verdict({"refs": False}) is None


def test_prune_verdict_garde_une_racine_atteignable():
    assert md.prune_verdict({"refs": False, "reachable": True}) is False


def test_prune_verdict_demande_les_parents():
    assert md.prune_verdict({"refs": False, "reachable": False}) is None


def test_prune_verdict_garde_une_racine_sans_parent():
    """Une racine d'histoire (ou un objet illisible) : rien à retirer."""
    assert md.prune_verdict(
        {"refs": False, "reachable": False, "parents": []}
    ) is False
    assert md.prune_verdict(
        {"refs": False, "reachable": False, "parents": None}
    ) is False


def test_prune_verdict_demande_la_presence_du_parent():
    assert md.prune_verdict(
        {"refs": False, "reachable": False, "parents": ["p"]}
    ) is None


def test_prune_verdict_retire_une_racine_dont_le_parent_est_absent():
    """Un parent absent ne masque rien : la racine est morte."""
    assert md.prune_verdict(
        {
            "refs": False,
            "reachable": False,
            "parents": ["p"],
            "parent_present": False,
        }
    ) is True


def test_prune_verdict_demande_l_ascendance_quand_le_parent_est_present():
    assert md.prune_verdict(
        {
            "refs": False,
            "reachable": False,
            "parents": ["p"],
            "parent_present": True,
        }
    ) is None


def test_prune_verdict_retire_une_frontiere_mortelle():
    """Parent présent ET ascendance lisible : le graft ne masque rien."""
    assert md.prune_verdict(
        {
            "refs": False,
            "reachable": False,
            "parents": ["p"],
            "parent_present": True,
            "ancestry_readable": True,
        }
    ) is True


def test_prune_verdict_garde_une_frontiere_qui_masque_encore():
    """Parent présent mais ascendance illisible : la frontière est gardée."""
    assert md.prune_verdict(
        {
            "refs": False,
            "reachable": False,
            "parents": ["p"],
            "parent_present": True,
            "ancestry_readable": False,
        }
    ) is False


def test_prune_verdict_garde_une_presence_de_parent_illisible():
    assert md.prune_verdict(
        {
            "refs": False,
            "reachable": False,
            "parents": ["p"],
            "parent_present": None,
        }
    ) is False


# --------------------------------------------------------------------------
# Le PARCOURS d'ascendance
# --------------------------------------------------------------------------
def test_ancestry_state_demarre_sur_le_commit_demande():
    assert md.ancestry_state("sha") == {
        "pending": ["sha"],
        "seen": [],
        "hops": 0,
        "current": None,
        "roots": [],
    }


def test_ancestry_step_demande_les_racines_du_commit():
    verdict, mesure, etat = md.ancestry_step(md.ancestry_state("sha"))
    assert verdict is None
    assert mesure == ("roots", "sha")
    assert etat["hops"] == 1


def test_ancestry_step_conclut_une_pile_vide():
    etat = md.ancestry_state("sha")
    etat["pending"] = []
    verdict, mesure, _etat = md.ancestry_step(etat)
    assert verdict is True
    assert mesure is None


def test_ancestry_step_refuse_de_conclure_au_budget():
    etat = md.ancestry_state("sha")
    etat["hops"] = md.ANCESTRY_GRAFT_HOPS_MAX
    verdict, _mesure, _etat = md.ancestry_step(etat)
    assert verdict is False


def test_ancestry_step_saute_un_commit_deja_etendu():
    etat = md.ancestry_state("sha")
    etat["pending"] = ["sha", "sha"]
    verdict, mesure, etat = md.ancestry_step(etat)
    assert verdict is None
    assert mesure == ("roots", "sha")
    assert etat["hops"] == 1


def test_ancestry_roots_refuse_une_lecture_refusee():
    etat = md.ancestry_state("sha")
    verdict, _etat = md.ancestry_roots(etat, False, [])
    assert verdict is False


def test_ancestry_roots_refuse_un_commit_sans_racine():
    etat = md.ancestry_state("sha")
    verdict, _etat = md.ancestry_roots(etat, True, [])
    assert verdict is False


def test_ancestry_roots_enregistre_les_racines_a_parcourir():
    etat = md.ancestry_state("sha")
    verdict, etat = md.ancestry_roots(etat, True, ["r1", "r2"])
    assert verdict is None
    assert etat["roots"] == ["r1", "r2"]


def test_ancestry_step_demande_les_parents_des_racines():
    etat = md.ancestry_state("sha")
    _verdict, etat = md.ancestry_roots(etat, True, ["r1", "r2"])
    verdict, mesure, etat = md.ancestry_step(etat)
    assert verdict is None
    assert mesure == ("parents", "r1")
    assert etat["roots"] == ["r2"]


def test_ancestry_parents_refuse_une_lecture_illisible():
    etat = md.ancestry_state("sha")
    verdict, _etat = md.ancestry_parents(etat, None)
    assert verdict is False


def test_ancestry_parents_empile_l_ascendance_masquee():
    """Les parents d'une racine qui en porte sont l'ascendance masquée par
    le graft : ils doivent être parcourus."""
    etat = md.ancestry_state("sha")
    _verdict, _mesure, etat = md.ancestry_step(etat)
    _verdict, etat = md.ancestry_roots(etat, True, ["r1"])
    _verdict, _mesure, etat = md.ancestry_step(etat)
    verdict, etat = md.ancestry_parents(etat, ["p1", "p2"])
    assert verdict is None
    assert etat["pending"] == ["p1", "p2"]


def test_ancestry_parents_ne_remplace_pas_la_pile():
    etat = md.ancestry_state("sha")
    etat["pending"] = ["q1"]
    _verdict, etat = md.ancestry_roots(etat, True, ["r1"])
    _verdict, _mesure, etat = md.ancestry_step(etat)
    _verdict, etat = md.ancestry_parents(etat, ["p1"])
    assert etat["pending"] == ["q1", "p1"]


def test_ancestry_step_redemande_la_mesure_des_racines_en_cours():
    """Le contrat : mesurer, puis rapporter. Tant que le module n'a pas la
    mesure, il redemande la même."""
    etat = md.ancestry_state("sha")
    _verdict, mesure, etat = md.ancestry_step(etat)
    verdict, mesure2, _etat = md.ancestry_step(etat)
    assert verdict is None
    assert mesure2 == mesure


def test_ancestry_parcours_complet_jusque_la_vraie_racine():
    """Le parcours complet : une racine sans parent brut ne laisse rien à
    parcourir."""
    etat = md.ancestry_state("sha")
    _verdict, mesure, etat = md.ancestry_step(etat)
    _verdict, etat = md.ancestry_roots(etat, True, ["r1"])
    _verdict, mesure, etat = md.ancestry_step(etat)
    assert mesure == ("parents", "r1")
    verdict, etat = md.ancestry_parents(etat, [])
    assert verdict is None
    verdict, _mesure, _etat = md.ancestry_step(etat)
    assert verdict is True


# --------------------------------------------------------------------------
# Le CONTRAT avec l'organe
# --------------------------------------------------------------------------
def test_l_organe_expose_le_verdict_du_module():
    assert merge_dwell.evaluate is md.evaluate


def test_l_organe_expose_le_parseur_de_la_forme():
    assert merge_dwell.parse_pending_message is md.parse_pending_message


def test_l_organe_expose_les_constantes_du_module():
    assert merge_dwell.WAIVER_LABEL == md.WAIVER_LABEL
    assert merge_dwell.SWEEP_MINUTE == md.SWEEP_MINUTE
    assert merge_dwell.MAIN_RED_WORKFLOWS == md.MAIN_RED_WORKFLOWS
    assert merge_dwell.MAIN_RED_CONCLUSIONS == md.MAIN_RED_CONCLUSIONS
    assert merge_dwell.MAIN_VERDICT_CONCLUSIONS == md.MAIN_VERDICT_CONCLUSIONS


def test_l_organe_garde_les_quatre_fonctions_a_effet():
    for nom in ("_main_red_motif", "_repair_motif",
                "prune_dead_shallow_roots", "_ancestry_readable"):
        assert callable(getattr(merge_dwell, nom)), nom


def test_le_module_ne_decide_pas_seul_le_rouge_de_main():
    """L'organe garde les effets : le module ne sait pas lire l'API."""
    assert not hasattr(md, "_gh_json")
    assert not hasattr(md, "fetch")


# --------------------------------------------------------------------------
# La PURETÉ du module (vérifiée sur son ARBRE SYNTAXTIQUE)
# --------------------------------------------------------------------------
MODULES_INTERDITS = {
    "os", "sys", "subprocess", "time", "socket", "urllib", "requests",
    "pathlib", "shutil", "logging", "io", "tempfile", "threading",
    "concurrent", "importlib", "pickle", "http", "ftplib", "ctypes",
    "sqlite3", "smtplib",
}

APPELS_INTERDITS = {
    "print", "open", "input", "exit", "quit", "eval", "exec", "compile",
    "breakpoint", "__import__", "system", "run", "Popen", "sleep",
    "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "iterdir", "rglob", "glob", "stat", "remove", "rmtree",
    "getLogger", "urlopen", "request", "getenv", "chmod",
}

#: Les DERNIERS segments interdits : `datetime.now(...)` parle a l'horloge
#: comme `os.open(...)` parle au disque -- le dernier segment suffit pour
#: les_attr` d'un module. `re.compile(...)` est innocent : c'est le nom
#: COMPLET qui fait foi pour lui (`compile` reste interdit en nom nu).
DERNIERS_SEGMENTS_INTERDITS = {
    "now", "today", "utcnow", "monotonic", "perf_counter", "time",
    "run", "read_text", "write_text", "read_bytes", "write_bytes",
    "resolve", "exists", "is_file", "is_dir", "mkdir", "unlink", "rmdir",
    "rename", "iterdir", "rglob", "glob", "stat", "remove", "rmtree",
    "getLogger", "urlopen", "request",
}


def _violations(source: str) -> list[str]:
    """Les fautes de pureté d'un code source, lues sur son AST."""
    fautes: list[str] = []
    arbre = ast.parse(source)
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                racine = alias.name.split(".")[0]
                if racine in MODULES_INTERDITS:
                    fautes.append("import {}".format(alias.name))
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            if racine in MODULES_INTERDITS:
                fautes.append("import {}".format(noeud.module))
        elif isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            if nom in APPELS_INTERDITS:
                fautes.append("appel {}()".format(nom))
            elif ("." in nom
                    and nom.rsplit(".", 1)[-1] in DERNIERS_SEGMENTS_INTERDITS):
                # `datetime.now(...)` parle a l'horloge comme `os.open(...)`
                # parle au disque : le dernier segment du nom suffit.
                fautes.append("appel {}()".format(nom))
        elif isinstance(noeud, ast.Attribute):
            # un accès porté par un module interdit est un accès interdit :
            # `subprocess.run([])` parle a git, `open(...)` parle au disque
            if (isinstance(noeud.value, ast.Name)
                    and noeud.value.id in MODULES_INTERDITS):
                fautes.append("acces {}.{}".format(noeud.value.id, noeud.attr))
    # Aucun effet de bord AU NIVEAU MODULE : le corps du module ne peut
    # porter que des définitions, des imports et des affectations.
    for noeud in arbre.body:
        if isinstance(noeud, ast.Expr):
            if not (
                isinstance(noeud.value, ast.Constant)
                and isinstance(noeud.value.value, str)
            ):
                fautes.append("effet au niveau module (ligne {})".format(
                    noeud.lineno))
        elif not isinstance(
            noeud,
            (ast.Import, ast.ImportFrom, ast.Assign, ast.AnnAssign,
             ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            fautes.append("noeud inattendu au niveau module (ligne {})".format(
                noeud.lineno))
    return fautes


def test_le_module_ne_parle_a_personne():
    """Ni réseau, ni horloge, ni disque, ni journal -- sur l'ARBRE
    SYNTAXTIQUE."""
    fautes = _violations(MODULE_PATH.read_text(encoding="utf-8"))
    assert not fautes, "le module n'est plus pur : %s" % ", ".join(fautes)


def test_le_module_n_importe_jamais_l_organe():
    """L'organe ne peut pas être une dépendance du module : ce serait une
    boucle (l'organe importe le module, le module importe l'organe)."""
    arbre = ast.parse(MODULE_PATH.read_text(encoding="utf-8"))
    for noeud in ast.walk(arbre):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert "merge_dwell" not in alias.name or (
                    alias.name == "merge_dwell_decision"
                ), "le module importe {}".format(alias.name)
        if isinstance(noeud, ast.ImportFrom):
            assert "merge_dwell" not in (noeud.module or ""), (
                "le module importe {}".format(noeud.module))


def test_le_module_ne_rend_aucun_code_de_sortie():
    """Un module propose, il ne fait pas autorité : il rend des constats,
    l'organe rend les codes de sortie."""
    for nom in dir(md):
        if nom.startswith("_"):
            continue
        objet = getattr(md, nom)
        if callable(objet) and not isinstance(objet, type):
            assert not getattr(objet, "__module__", "").startswith("sys"), nom


def test_le_detecteur_de_purete_mord():
    """TEMOIN NÉGATIF : le détecteur doit voir une faute quand il y en a une.

    Sans ce témoin, le test précédent ne distingue pas « une seule
    occurrence » d'un « détecteur aveugle ».
    """
    source = (
        "import subprocess\n"
        "from pathlib import Path\n"
        "def a():\n"
        "    with open('x') as f:\n"
        "        return f.read()\n"
        "def b():\n"
        "    subprocess.run([])\n"
        "    return Path('y')\n"
        "def c():\n"
        "    import datetime\n"
        "    return datetime.now()\n"
        "print('au niveau module')\n"
    )
    fautes = _violations(source)
    assert "import subprocess" in fautes
    assert "import pathlib" in fautes
    assert "appel open()" in fautes
    assert "acces subprocess.run" in fautes
    assert "appel datetime.now()" in fautes
    assert any(faute.startswith("effet au niveau module") for faute in fautes)


def test_le_module_est_deterministe():
    """Mêmes entrées, mêmes sorties : le module ne tire rien de son
    environnement."""
    premier = md.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    second = md.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    assert premier == second


def test_le_module_ne_tient_aucun_etat():
    """Un module pur ne garde pas d'état entre deux appels."""
    etat = md.ancestry_state("sha")
    md.ancestry_step(etat)
    assert md.ancestry_state("sha") == {
        "pending": ["sha"],
        "seen": [],
        "hops": 0,
        "current": None,
        "roots": [],
    }
