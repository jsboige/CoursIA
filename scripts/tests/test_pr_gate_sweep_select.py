"""Recette du selecteur du stale-sweep (#11862) : le bloc python HEREDOC livré
dans ``pr-gate-stale-sweep.yml`` est exec-é VERBATIM (aucune copie), via le
seam ``SWEEP_RUNS_FILE`` que le workflow lui-meme porte.

Pourquoi exec-er le bloc livré plutot qu'extraire le selecteur dans un module :
le sweep tourne toutes les 20 minutes sur un depot dont le probleme mesure EST
la penurie de runners, et son en-tete documente l'absence DELIBEREE de checkout
(~40 s economises par passage). Extraire le selecteur en script imposerait un
checkout a chaque passage pour la seule testabilite. La contrepartie d'un
selecteur inline est le drift copie/test -- ce fichier le ferme en testant
l'original, pas une transcription.

Incident fondateur du genre (#11656) : un organe accepte au merge sans avoir
jamais cree un seul job. Le heredoc n'est pas exec-able par CI seul ; ce test
est la seule execution hors-run du selecteur livré.

Acceptance #11862 (3 cas) + #11808 (repli par (run_id, name), pas par nom --
trois workflows emettent un job homonyme "Ratchet (base vs PR)") + regressions
du comportement historique :
  1. gate ``cancelled`` seul -> relance (comportement NOUVEAU ; ce test echoue
     sur le RED sans ``cancelled``, c'est le test de falsification) ;
  2. gate ``cancelled`` + autre check rouge -> abstention ;
  3. autre check ``cancelled`` supersede par un vert -> relance (le pliage
     tient, ``cancelled`` n'est PAS passe dans GREEN) ;
  + gate failure/autres verts -> relance (comportement d'origine preserve) ;
  + gate rouge + autre check inacheve -> abstention ;
  + deux legs de gate (failure ancien + success recent) -> relance
    (AND-not-latest-wins, la regression du 2026-08-17) ;
  + autre check dont le PLUS RECENT est ``cancelled`` -> abstention ( jamais
    maquiller en vert).
"""

import ast
import json
import os
import re
import subprocess
import time
from datetime import datetime, timedelta, timezone

import pytest
import yaml

REPO_ROOT = os.path.abspath(
    os.path.join(os.path.dirname(__file__), os.pardir, os.pardir)
)
WORKFLOW = os.path.join(
    REPO_ROOT, ".github", "workflows", "pr-gate-stale-sweep.yml"
)
PR_GATE = os.path.join(REPO_ROOT, "scripts", "pr_gate.py")


def _extract_selector() -> str:
    """Sortir le bloc python du heredoc, depuis l'arbre YAML (pas le texte brut :
    ce qui est teste est ce que GitHub rend, convention test_workflow_expression_escapes)."""
    with open(WORKFLOW, encoding="utf-8") as f:
        doc = yaml.safe_load(f)
    # Le heredoc est localise par contenu, pas par index : une etape
    # d'amorcage (bootstrap gh, #14267) precede desormais le selecteur sans
    # que ce contrat doive bouger.
    for step in doc["jobs"]["sweep"]["steps"]:
        m = re.search(
            r"python3 - <<'PY'[^\n]*\n(.*?)\nPY\n",
            str(step.get("run", "")),
            re.S,
        )
        if m:
            return m.group(1)
    raise AssertionError(
        "heredoc python3 introuvable dans pr-gate-stale-sweep.yml"
    )


SELECTOR = _extract_selector()


def _extract_queued_verdict() -> str:
    """Sortir le bloc python du heredoc PYV (verdict en-file/fige, #22117).

    Le heredoc d'action porte le terminateur ``PYV`` (pas ``PY``) : le
    regex ``\\nPY\\n`` du selecteur ne le capture PAS (``\\nPYV\\n`` !=
    ``\\nPY\\n``), les deux blocs coexistent donc sans collision. Ce que
    GitHub rend est teste, pas le texte brut (idem _extract_selector).
    """
    with open(WORKFLOW, encoding="utf-8") as f:
        doc = yaml.safe_load(f)
    for step in doc["jobs"]["sweep"]["steps"]:
        m = re.search(
            r"python3 - <<'PYV'[^\n]*\n(.*?)\nPYV\n",
            str(step.get("run", "")),
            re.S,
        )
        if m:
            return m.group(1)
    raise AssertionError(
        "heredoc python3 PYV introuvable dans pr-gate-stale-sweep.yml"
    )


QUEUED_VERDICT = _extract_queued_verdict()


def _run_queued_verdict(created_at, now, queue_depth):
    """Exec le verdict en-file/fige sur un run de fixture, capture stdout.

    ``queue_depth`` est la profondeur de la file globale lue une fois en
    amont ; une valeur None/vide simule l'echec de l'appel ``gh api``
    (le verdict retombe alors sur l'age seul).
    """
    env = dict(
        os.environ,
        SWEEP_RUN_JSON=json.dumps({"created_at": created_at}),
        SWEEP_NOW=now,
        SWEEP_QUEUE_DEPTH="" if queue_depth is None else str(queue_depth),
    )
    out = subprocess.run(
        ["python", "-c", QUEUED_VERDICT],
        capture_output=True, text=True, encoding="utf-8", env=env,
    )
    assert out.returncode == 0, out.stderr
    return out.stdout.strip()


def _run_selector(tmp_path, rows, wfnames=None, prgate_wf=None):
    """Exec le selecteur livré sur des lignes de fixtures, capture stdout."""
    return _run_selector_both(
        tmp_path, rows, wfnames=wfnames, prgate_wf=prgate_wf).stdout


def _run_selector_both(tmp_path, rows, wfnames=None, prgate_wf=None):
    """Comme _run_selector mais rend le process complet (stdout + stderr) --
    les diagnostics d'exclusion (#11808) vont sur stderr.

    ``wfnames`` alimente la carte id -> NOM de workflow (2e signal de
    ``is_advisory``). Le seam est TOUJOURS pose : sans cela le selecteur
    lirait le ``/tmp/wfnames.json`` de la machine -- present sur un runner,
    absent ailleurs -- et le meme test rendrait deux verdicts.

    ``prgate_wf`` alimente l'IDENTITE du workflow `PR gate` (#30533) --
    l'endpoint `actions/workflows/pr-gate.yml`. Le seam est pose comme les
    autres : absent -> identite vide -> la classe « patte etrangere » n'est
    pas detectee (fail-OPEN, comportement anterieur conserve).
    """
    fixture = tmp_path / "runs.jsonl"
    fixture.write_text(
        "".join(json.dumps(r) + "\n" for r in rows), encoding="utf-8"
    )
    env = dict(
        os.environ,
        SWEEP_RUNS_FILE=str(fixture),
        SWEEP_MUTE_FILE=str(tmp_path / "mute.txt"),
    )
    if wfnames is None:
        # Chemin inexistant : le selecteur retombe sur une carte vide, comme
        # quand l'appel ``actions/workflows`` echoue.
        env["SWEEP_WFNAMES_FILE"] = str(tmp_path / "wfnames-absent.json")
    else:
        wf = tmp_path / "wfnames.json"
        wf.write_text(json.dumps(wfnames), encoding="utf-8")
        env["SWEEP_WFNAMES_FILE"] = str(wf)
    if prgate_wf is None:
        env["SWEEP_PRGATE_WF_FILE"] = str(tmp_path / "prgate-absent.json")
    else:
        wf = tmp_path / "prgate.json"
        wf.write_text(json.dumps(prgate_wf), encoding="utf-8")
        env["SWEEP_PRGATE_WF_FILE"] = str(wf)
    out = subprocess.run(
        ["python", "-c", SELECTOR],
        capture_output=True, text=True, encoding="utf-8", env=env, cwd=tmp_path,
    )
    assert out.returncode == 0, out.stderr
    return out


def _pr(number, checks, sha="deadbeef", fork=False, workflows=None,
        run_conclusions=None, merge_state=None):
    """checks = tuples (name, status, conclusion, started_at[, run_id]).

    Sans 5e element, la fixture ne porte pas de details_url : le selecteur
    replie alors sous la cle sentinel ``unattributed`` (comportement des
    donnees collectees avant #11808). Avec un run_id, la fixture porte le
    details_url REST (.../actions/runs/{run_id}/job/...).

    Le 6e element est le ``output.title`` collecte (#15825) : absent, la
    fixture decrit la forme PRE-collection du champ et la leg n'est jamais
    classee muette ; les fixtures muettes le portent a "" explicitement --
    la forme exacte que le collecteur emet pour un check-run conclu sans
    output.

    ``run_conclusions`` (#21300) : carte run_id -> conclusion du run de
    workflow sous-jacent. En production, ces conclusions arrivent
    imbriquees dans `workflows` (mode 2 champs `{wf, c}`) ; la carte
    separee permet aux tests d'exprimer la classe startup_failure sans
    toucher a la clef de pliage `_fold_key`.
    """
    rows = []
    for ch in checks:
        n, s, c, t = ch[:4]
        row = {"name": n, "status": s, "conclusion": c, "started_at": t}
        if len(ch) > 4 and ch[4]:
            row["details_url"] = (
                "https://github.com/jsboige/CoursIA/actions/runs/"
                f"{ch[4]}/job/96158568958"
            )
        if len(ch) > 5:
            row["title"] = ch[5]
        if len(ch) > 6 and ch[6]:
            # #30533 : forme POSTEE -- le details_url ne nomme aucun run
            # (`.../runs/<id>`) : la jambe n'a donc rien a relancer.
            row["details_url"] = ch[6]
        rows.append(row)
    row_out = {"number": number, "sha": sha, "fork": fork, "checks": rows}
    # #21463 : l'etat de fusion, tel que le collecteur l'emette dans la ligne
    # jsonl (`"merge_state":"..."`). Absent par defaut pour ne pas changer le
    # sens des fixtures historiques (une fixture sans merge_state est lue
    # comme "" par le selecteur, jamais comme BLOCKED).
    if merge_state is not None:
        row_out["merge_state"] = merge_state
    if workflows:
        row_out["workflows"] = {str(k): v for k, v in workflows.items()}
    if run_conclusions:
        row_out["run_conclusions"] = {
            str(k): v for k, v in run_conclusions.items()
        }
    return row_out


GATE_OK = ("PR gate", "completed", "success", "2026-01-01T10:00:00Z")
GATE_CANCELLED = ("PR gate", "completed", "cancelled", "2026-01-01T10:00:00Z")
GATE_FAIL = ("PR gate", "completed", "failure", "2026-01-01T10:00:00Z")
OTHER_GREEN = ("Hermes review", "completed", "success", "2026-01-01T10:05:00Z")
OTHER_RED = ("Hermes review", "completed", "failure", "2026-01-01T10:05:00Z")
OTHER_QUEUED = ("Hermes review", "queued", None, "2026-01-01T10:05:00Z")
# (#15825) legs portant le titre collecte : muet (rouge, titre vide) vs
# eloquent (rouge, titre porte) -- la mesure 2026-09-12 : 9 muets sur 43.
GATE_MUTE = ("PR gate", "completed", "failure", "2026-01-01T10:00:00Z", 111, "")
GATE_FAIL_TITLED = ("PR gate", "completed", "failure", "2026-01-01T10:00:00Z",
                    111, "FAIL -- failing checks: Proof integrity (knot_lean)")


def test_gate_cancelled_alone_is_candidate(tmp_path):
    """Acceptance 1 : un gate cancelled, tous les autres verts -> relance.

    Falsification : echoue sur le RED d'avant (sans 'cancelled'), la PR reste
    alors bloquee sans rien de rouge -- le defaut #11862 mot pour mot.
    """
    out = _run_selector(tmp_path, [_pr(101, [GATE_CANCELLED, OTHER_GREEN])])
    assert out.strip() == "101 deadbeef false 0"


def test_gate_cancelled_with_other_red_abstains(tmp_path):
    """Acceptance 2 : autre check rouge -> le gate n'est pas (seul) fautif."""
    out = _run_selector(tmp_path, [_pr(102, [GATE_CANCELLED, OTHER_RED])])
    assert out.strip() == ""


def test_other_cancelled_superseded_by_green_still_candidate(tmp_path):
    """Acceptance 3 : cancelled supersede par un vert sur un AUTRE check ->
    le pliage tient, la relance a lieu (cancelled n'a pas fui dans GREEN)."""
    cancelled_old = ("Hermes review", "completed", "cancelled", "2026-01-01T09:00:00Z")
    green_new = ("Hermes review", "completed", "success", "2026-01-01T11:00:00Z")
    out = _run_selector(tmp_path, [_pr(103, [GATE_FAIL, cancelled_old, green_new])])
    assert out.strip() == "103 deadbeef false 0"


def test_gate_failure_others_green_candidate(tmp_path):
    """Regression : le comportement d'origine (failure/timeout/action_required)
    reste candidat."""
    out = _run_selector(tmp_path, [_pr(104, [GATE_FAIL, OTHER_GREEN])])
    assert out.strip() == "104 deadbeef false 0"


# --- #15825 : legs muettes (rouge, output.title vide) -> reparation, pas re-run
#
# Mesure 2026-09-12 : 9 echecs `PR gate` sur 43 rendent output.title = null.
# Classe stale-snapshot : le rerun rejoue l'event payload fige, dont le
# checkout PREDATE la machinerie de publication (#15725) -- le script
# re-execute est l'ancien, sans publication. Preuve : run 34608518559 sur
# #15440, 8 tentatives x ~23 s, identiques, pendant que le log portait le
# verdict depuis la premiere. Ces tests epinglent le routage : jamais un
# candidat re-run (inert et brule un slot waiter), toujours le flux de
# reparation (job_id + run_id pour le PATCH du titre depuis le log).


def _run_selector_with_mute(tmp_path, rows):
    """Exec le selecteur livree et rend (stdout, lignes du flux muet)."""
    out = _run_selector_both(tmp_path, rows)
    mute_file = tmp_path / "mute.txt"
    lines = (mute_file.read_text(encoding="utf-8").splitlines()
             if mute_file.exists() else [])
    return out.stdout, lines


def test_mute_gate_leg_routed_to_repair_not_rerun(tmp_path):
    """#15825 critere 2 : un gate rouge SANS output.title va au flux de
    reparation -- stdout VIDE (aucun candidat re-run)."""
    stdout, mute_lines = _run_selector_with_mute(
        tmp_path, [_pr(101, [GATE_MUTE, OTHER_GREEN])])
    assert stdout.strip() == ""
    assert mute_lines == ["101 deadbeef 96158568958 111"]


def test_titled_red_gate_still_rerun_candidate(tmp_path):
    """Contre-falsification : le meme rouge AVEC titre reste un candidat
    re-run -- le predicat muet ne doit pas absorber les gates eloquents."""
    out = _run_selector(tmp_path, [_pr(105, [GATE_FAIL_TITLED, OTHER_GREEN])])
    assert out.strip() == "105 deadbeef false 0"


def test_mute_gate_leg_with_other_red_still_routed_to_repair(tmp_path):
    """La reparation muette est inconditionnelle : nommer la cause vaut meme
    si un autre check est rouge (c'est un diagnostic, pas un deblocage)."""
    stdout, mute_lines = _run_selector_with_mute(
        tmp_path, [_pr(106, [GATE_MUTE, OTHER_RED])])
    assert stdout.strip() == ""
    assert mute_lines == ["106 deadbeef 96158568958 111"]


def test_mute_leg_without_details_url_diagnosed_not_crashed(tmp_path):
    """Leg muette sans details_url (verdict POSTe, aucun run derriere) :
    diag nomme, ni candidat ni reparation -- le selecteur ne crashe pas."""
    leg = ("PR gate", "completed", "failure", "2026-01-01T10:00:00Z", None, "")
    stdout, mute_lines = _run_selector_with_mute(
        tmp_path, [_pr(107, [leg, OTHER_GREEN])])
    assert stdout.strip() == ""
    assert mute_lines == []


def test_titleless_success_leg_is_never_mute(tmp_path):
    """Un SUCCESS sans titre n'est jamais muet (rien a diagnostiquer) ni
    candidat (pas rouge) : PR saine, le sweep la traverse."""
    leg = ("PR gate", "completed", "success", "2026-01-01T10:00:00Z", 111, "")
    stdout, mute_lines = _run_selector_with_mute(
        tmp_path, [_pr(108, [leg, OTHER_GREEN])])
    assert stdout.strip() == ""
    assert mute_lines == []


def test_no_gate_leg_skipped(tmp_path):
    out = _run_selector(tmp_path, [_pr(105, [OTHER_GREEN])])
    assert out.strip() == ""


def test_blocked_no_gate_leg_is_rerun_candidate(tmp_path):
    """#21463 critere 1 : une PR BLOCKED SANS aucun check-run `PR gate` (le run
    pr-gate.yml annule AVANT d'avoir poste son verdict) EST une candidate
    re-run -- le defaut d'avant la traversait en silence (la PR meurt BLOCKED
    sans jamais rougir)."""
    out = _run_selector(tmp_path, [_pr(501, [OTHER_GREEN], merge_state="BLOCKED")])
    assert out.strip() == "501 deadbeef false 1"


def test_non_blocked_no_gate_leg_still_skipped(tmp_path):
    """Controle negatif #21463 : une PR NON BLOCKED sans jambe `PR gate` reste
    ignoree -- l'elargissement vise la population BLOCKED, pas tout le pool.
    Une fixture sans merge_state (donnees d'avant l'elargissement) : idem."""
    out = _run_selector(tmp_path, [_pr(502, [OTHER_GREEN], merge_state="CLEAN")])
    assert out.strip() == ""
    out = _run_selector(tmp_path, [_pr(503, [OTHER_GREEN])])
    assert out.strip() == ""


def test_gate_red_with_incomplete_other_skipped(tmp_path):
    """Un autre check inacheve : le gate attend peut-etre legitiment."""
    out = _run_selector(tmp_path, [_pr(106, [GATE_FAIL, OTHER_QUEUED])])
    assert out.strip() == ""


def test_two_gate_legs_and_not_latest_wins(tmp_path):
    """Regression 2026-08-17 (#11532) : deux legs de gate, failure ancienne +
    success recente -> candidat quand meme (AND sur les required, pas
    latest-wins)."""
    gate_success_new = ("PR gate", "completed", "success", "2026-01-01T12:00:00Z")
    out = _run_selector(tmp_path, [_pr(107, [GATE_FAIL, gate_success_new, OTHER_GREEN])])
    assert out.strip() == "107 deadbeef false 0"


def test_other_latest_cancelled_is_candidate(tmp_path):
    """#13978 -- INVERSION d'acceptance, datee 2026-09-01.

    L'acceptance 5 d'origine (#11862) abstenait sur un `cancelled` frais porte
    par un AUTRE check, au motif qu'une "interruption reelle ne se maquille
    pas". Sa premisse -- un cancelled frais est une interruption RARE -- est
    tombee : sous `cancel-in-progress: true` sur les workflows advisory, c'est
    l'etat STATIONNAIRE de toute PR ayant recu deux pushes.

    Mesure du sweep 33459621864 (2026-09-01T01:40, 71 PRs ouvertes) : sur 42
    exclusions nommees, 16 -- 38 % -- tenaient a des `cancelled` SEULS, dont 13
    au seul advisory `List open-PR path collisions`. Ce meme advisory annule
    coexiste avec un `PR gate: SUCCESS` sur des PRs MERGEES (#13916, #13860) :
    le filtre etait strictement plus strict que le gate dont il existe pour
    re-rendre le verdict.

    L'intention d'origine tient toujours, et c'est pourquoi l'inversion est
    sure : le sweep ne merge rien -- il RELANCE le gate, qui re-lit l'etat live
    et conclura FAIL si un constituant est reellement rouge. Le verdict reste
    rendu par le gate.
    """
    cancelled_new = ("Hermes review", "completed", "cancelled", "2026-01-01T11:00:00Z")
    out = _run_selector(tmp_path, [_pr(108, [GATE_FAIL, cancelled_new])])
    assert out.strip() == "108 deadbeef false 0"


def test_other_cancelled_plus_failure_still_abstains(tmp_path):
    """CONTROLE POSITIF de l'inversion ci-dessus (#13978).

    Sans lui, le correctif serait indiscernable d'un filtre debranche : il faut
    montrer qu'un `failure` frais exclut TOUJOURS, y compris quand un
    `cancelled` l'accompagne. Si ce test passe au vert en meme temps que
    l'inversion, c'est que `red_others` ne filtre plus rien du tout.
    """
    cancelled_new = ("Hermes review", "completed", "cancelled", "2026-01-01T11:00:00Z")
    failure_new = ("Papermill ratchet", "completed", "failure", "2026-01-01T11:00:00Z")
    out = _run_selector(tmp_path, [_pr(109, [GATE_FAIL, cancelled_new, failure_new])])
    assert out.strip() == ""


def test_other_startup_failure_still_abstains(tmp_path):
    """#13978 -- l'exemption porte sur UNE conclusion, pas sur le principe.

    `startup_failure` (et toute conclusion future inconnue) doit continuer
    d'exclure : le correctif ajoute `cancelled` a un ensemble non-bloquant, il
    ne remplace pas le filtre par une liste blanche de bloquants.
    """
    startup = ("Hermes review", "completed", "startup_failure", "2026-01-01T11:00:00Z")
    out = _run_selector(tmp_path, [_pr(110, [GATE_FAIL, startup])])
    assert out.strip() == ""


def test_selector_has_cancelled_in_red_not_green(tmp_path):
    """Garde structurl : le correctif est bien asymetrique -- 'cancelled' dans
    RED, absent de GREEN. Ce test echoue si quelqu'un symetrise par inadvertance."""
    assert "cancelled" in SELECTOR
    m = re.search(r'RED = \{[^}]*\}', SELECTOR)
    assert m and "cancelled" in m.group(0)
    m = re.search(r'GREEN = \{[^}]*\}', SELECTOR)
    assert m and "cancelled" not in m.group(0)
    # #13978 : le cote "autres checks" doit exempter `cancelled` EXPLICITEMENT.
    # Un retour au complement nu de GREEN (`not in GREEN`) re-excluerait 38 %
    # du pool bloque sans qu'aucun test d'acceptance ne rougisse.
    assert 'OTHERS_NOT_BLOCKING = GREEN | {"cancelled"}' in SELECTOR
    assert "not in OTHERS_NOT_BLOCKING" in SELECTOR


# --- #11808 : le repli des check-runs par NOM fusionne des workflows homonymes ---

# L'incident mesure sur #11804 (2026-08-19) : trois workflows emettent un job
# affichant "Ratchet (base vs PR)". Replie par nom, le SUCCESS 16:21 (Exec
# Sequence) efface le FAILURE 16:19 (Papermill) -- la sweep a relance le gate
# d'une PR qui portait un rouge vivant.
RATCHET_OK_1616 = ("Ratchet (base vs PR)", "completed", "success",
                   "2026-08-19T16:16:01Z", 32274924047)
RATCHET_FAIL_1619 = ("Ratchet (base vs PR)", "completed", "failure",
                     "2026-08-19T16:19:45Z", 32274924272)
RATCHET_OK_1621 = ("Ratchet (base vs PR)", "completed", "success",
                   "2026-08-19T16:21:06Z", 32274924088)


def test_same_name_three_workflows_red_not_erased(tmp_path):
    """Acceptance 1 (#11808) -- le test de falsification : trois check-runs
    homonymes de run_ids DIFFERENTS, [SUCCESS, FAILURE, SUCCESS]. Le repli par
    nom garde le plus recent (vert) et declare la PR saine ; la PR doit au
    contraire rester HORS candidats tant qu'un des trois est rouge. Ce test
    echoue sur le RED d'avant le fix (la PR y etait candidate)."""
    out = _run_selector(
        tmp_path,
        [_pr(109, [GATE_FAIL, RATCHET_OK_1616, RATCHET_FAIL_1619, RATCHET_OK_1621])],
    )
    assert out.strip() == ""


def test_same_run_rerun_latest_wins(tmp_path):
    """Acceptance 2 : non-regression du latest-wins INTRA-workflow -- memes
    run_id et nom, FAILURE 16:19 puis SUCCESS 16:21 : la relance efface son
    propre verdict perime, la PR reste candidate."""
    fail_then_green = [
        ("Hermes review", "completed", "failure", "2026-01-01T16:19:00Z", 111),
        ("Hermes review", "completed", "success", "2026-01-01T16:21:00Z", 111),
    ]
    out = _run_selector(tmp_path, [_pr(110, [GATE_FAIL] + fail_then_green)])
    assert out.strip() == "110 deadbeef false 0"


def test_cross_workflow_green_and_red_keeps_pr_out(tmp_path):
    """Meme nom, deux run_ids, un vert + un rouge (sans troisieme leg) : le
    rouge d'un AUTRE workflow suffit a ecarter -- variante minimale du cas
    #11804."""
    out = _run_selector(
        tmp_path, [_pr(111, [GATE_FAIL, RATCHET_FAIL_1619, RATCHET_OK_1621])]
    )
    assert out.strip() == ""


def test_excluded_pr_names_its_blocking_check(tmp_path):
    """Acceptance 5 : la sortie NOMME, pour chaque PR ecartee, quel check
    l'ecarte (et son run) -- sur stderr, pour ne pas polluer candidates.txt.
    Un compte seul serait indiscernable d'un filtre debranche (#11804)."""
    proc = _run_selector_both(
        tmp_path,
        [_pr(109, [GATE_FAIL, RATCHET_FAIL_1619, RATCHET_OK_1621])],
    )
    assert proc.stdout.strip() == ""
    assert "#109" in proc.stderr
    assert "Ratchet (base vs PR)" in proc.stderr
    assert "failure" in proc.stderr
    assert "32274924272" in proc.stderr


def test_excluded_incomplete_pr_names_its_blocking_check(tmp_path):
    """Meme acceptance 5, cas d'un check inacheve (le gate attend peut-etre
    legitiment) -- nomme aussi, verdict 'unfinished'."""
    queued = ("Ratchet (base vs PR)", "queued", None,
              "2026-08-19T16:21:06Z", 32274924088)
    proc = _run_selector_both(tmp_path, [_pr(112, [GATE_FAIL, queued])])
    assert proc.stdout.strip() == ""
    assert "#112" in proc.stderr
    assert "unfinished" in proc.stderr


def test_same_workflow_twin_runs_green_supersedes_red(tmp_path):
    """Defaut mesure le 2026-09-01 : un MEME workflow produit DEUX runs sur un
    MEME SHA parce qu'il tire sur deux evenements (`pull_request` et
    `pull_request_review`) -- deux run_id, pas un rerun. Le repli par
    (run_id, name) les garde separes, la failure superseded survit, et le
    sweep exclut la PR a chaque passage (`red gate, kept out`).

    Cas reel : #13869, SHA d207b5e15 -- run 33432764140 (`pull_request`)
    failure 20:05:20Z, run 33435266510 (`pull_request_review`) success
    20:20:51Z. `pr_gate.py` replie par NOM (latest-wins) et voit du vert ;
    le sweep voyait du rouge. 23 des 77 PRs ouvertes (30 %) etaient gelees.

    Falsification : ce test echoue sur le repli par (run_id, name).
    """
    guard_old = ("Always-on guards", "completed", "failure",
                 "2026-01-01T09:00:00Z", 33432764140)
    guard_new = ("Always-on guards", "completed", "success",
                 "2026-01-01T09:15:00Z", 33435266510)
    out = _run_selector(tmp_path, [_pr(
        113, [GATE_FAIL, guard_old, guard_new],
        workflows={33432764140: 555, 33435266510: 555},
    )])
    assert out.strip() == "113 deadbeef false 0"


def test_distinct_workflows_same_name_still_separate(tmp_path):
    """Controle positif de non-regression #11808 : deux workflows DIFFERENTS
    (workflow_id 555 et 777) portant le meme nom de job ne fusionnent pas --
    le vert du second n'efface pas le rouge du premier, la PR reste dehors.

    C'est ce que la clef (workflow_id, name) preserve et qu'un repli par nom
    seul perdrait.
    """
    ratchet_red = ("Ratchet (base vs PR)", "completed", "failure",
                   "2026-01-01T09:00:00Z", 900)
    ratchet_green = ("Ratchet (base vs PR)", "completed", "success",
                     "2026-01-01T09:15:00Z", 901)
    out = _run_selector(tmp_path, [_pr(
        114, [GATE_FAIL, ratchet_red, ratchet_green],
        workflows={900: 555, 901: 777},
    )])
    assert out.strip() == ""


# --- #15375 : le tier de maturite (4e champ), mature-first a la purge --------


def _ts(minutes_ago):
    """Horodatage ISO Z dynamique -- le tier se mesure contre le `now` du
    selecteur, donc les fixtures de ce bloc doivent etre RELATIVES (les dates
    fixes 2026-01-01 du bloc historique sont toutes matures par construction,
    ce qui est aussi pourquoi leurs assertions portent un rang 0).

    L'horloge reelle (time.time_ns, non gelee par freezeclock) car le
    selecteur est exerce en sous-processus, qui lit l'horloge reelle
    (#36374)."""
    return (datetime.fromtimestamp(time.time_ns() / 1e9, timezone.utc)
            - timedelta(minutes=minutes_ago)).strftime("%Y-%m-%dT%H:%M:%SZ")


def test_verdict_older_than_floor_is_mature(tmp_path):
    """Le coeur de #15375 forme 3 : un verdict de 180 min sur un plancher de
    120 min est MATURE -- sa relance est immediatement conclusive (le gate
    re-mesurera un head commit forcement plus vieux encore, voir la preuve
    d'etancheite dans le selecteur). Rang 0, servi en priorite."""
    gate_old = ("PR gate", "completed", "failure", _ts(180))
    out = _run_selector(tmp_path, [_pr(120, [gate_old, OTHER_GREEN])])
    assert out.strip() == "120 deadbeef false 0"


def test_young_verdict_is_immature(tmp_path):
    """Falsification : un verdict de 5 min n'a PAS franchise le plancher -- la
    relance ne pourrait que re-rendre le meme FAIL de dwell. Rang 1, servi en
    second, sous un cap retreint."""
    gate_young = ("PR gate", "completed", "failure", _ts(5))
    out = _run_selector(tmp_path, [_pr(121, [gate_young, OTHER_GREEN])])
    assert out.strip() == "121 deadbeef false 1"


def test_newest_red_leg_decides_the_tier(tmp_path):
    """Deux legs de gate rouges : c'est la PLUS RECENTE qui gouverne le tier.
    Une leg ancienne (3 h) ne peut pas faire passer la PR pour mature si une
    leg rouge plus jeune (10 min) existe -- le bornage du dernier evenement
    est la leg la plus recente, pas la plus ancienne."""
    red_old = ("PR gate", "completed", "failure", _ts(200))
    red_new = ("PR gate", "completed", "failure", _ts(10))
    out = _run_selector(tmp_path, [_pr(122, [red_old, red_new, OTHER_GREEN])])
    assert out.strip() == "122 deadbeef false 1"


def test_unreadable_verdict_timestamp_is_immature_never_mature(tmp_path):
    """Un `started_at` vide ou non ISO ne peut pas être lu comme age : tier 1
    (conservateur). Jamais 0 -- mais la file immature le sert quand meme (cap
    de repli), donc pas de famine, seulement une depriorisation."""
    gate_nots = ("PR gate", "completed", "failure", "")
    out = _run_selector(tmp_path, [_pr(123, [gate_nots, OTHER_GREEN])])
    assert out.strip() == "123 deadbeef false 1"
    gate_garbage = ("PR gate", "completed", "failure", "hier-matin")
    out = _run_selector(tmp_path, [_pr(124, [gate_garbage, OTHER_GREEN])])
    assert out.strip() == "124 deadbeef false 1"


def test_workflow_pins_tier_sort_and_per_tier_caps():
    """Garde structurelle : le workflow trie par le 4e champ (tier) avant le
    numero de PR, et porte les deux caps par tier. Sans ce pin, un revert du
    sort binaire ou des caps ramenerait le cap plat de 8 sans qu'aucun test
    d'acceptance du selecteur ne rougisse (le selecteur emet le rang, mais
    rien ne l'oblige a le CONSOMMER)."""
    with open(WORKFLOW, encoding="utf-8") as f:
        doc = yaml.safe_load(f)
    run = str(next(
        step.get("run", "") for step in doc["jobs"]["sweep"]["steps"]
        if "MAX_MATURE" in str(step.get("run", ""))
    ))
    assert "MAX_MATURE=12" in run
    assert "MAX_IMMATURE=4" in run
    assert "MAX_POSTS=8" not in run
    assert "sort -s -k4,4n -k1,1n" in run
    # Le cap d'un tier ne doit pas arreter la boucle : les immatures ranges
    # derriere doivent rester servis (continue, pas break).
    assert "break" not in re.sub(r"#.*", "", run.split("MAX_MATURE=12")[1].split("done <")[0])


# --- #15976 : exemption advisory -------------------------------------------
# Le selecteur doit porter la MEME exemption que `pr_gate.py` (rule 6). Un
# selecteur de REPARATION plus strict que la gate qu'il repare retire du champ
# exactement les PRs qu'il existe pour reprendre : mesure fondatrice sur
# #15757, exclue par `scan_md_hierarchy drift (advisory)` = failure alors que
# la gate la jugeait reparable.

ADVISORY_RED = (
    "scan_md_hierarchy drift (advisory)", "completed", "failure",
    "2026-01-01T10:05:00Z",
)


def _func_ast(source, fname):
    """AST d'une fonction module-level, DOCSTRING RETIREE -- le texte doc n'est
    pas un contrat, la logique l'est."""
    tree = ast.parse(source)
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == fname:
            first = node.body[0] if node.body else None
            if (isinstance(first, ast.Expr)
                    and isinstance(first.value, ast.Constant)
                    and isinstance(first.value.value, str)):
                node.body = node.body[1:]
            return ast.dump(node)
    raise AssertionError(f"fonction {fname} introuvable")


def _const_ast(source, name):
    tree = ast.parse(source)
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id == name:
                    return ast.dump(node.value)
    raise AssertionError(f"constante {name} introuvable")


def test_inline_is_advisory_matches_pr_gate_source():
    """#15976 -- VERROU ANTI-DRIFT : les deux `is_advisory` sont UNE logique.

    Le selecteur ne peut pas IMPORTER `pr_gate.py` : ce sweep tourne sans
    checkout (design mesure : ~40 s de runner par passage, toutes les 20 min,
    sur un depot dont le probleme EST la penurie de runners), et un import du
    module du check REQUIS ferait mourir la selection -- donc l'organe advisory
    s'eteindrait en silence -- sur toute panne d'import de la gate.

    L'exemption est donc une COPIE. Une copie non verrouillee est exactement la
    "seconde liste de noms a maintenir en parallele" que #15976 refuse : deux
    predicats qui decident "ce rouge compte-t-il ?" finissent par diverger.

    Ce test ferme la divergence : il compare l'AST de la fonction LIVREE dans
    le heredoc a celui de `pr_gate.is_advisory`, docstring retiree. Retoucher
    l'une sans l'autre rougit ici.
    """
    with open(PR_GATE, encoding="utf-8") as f:
        gate_src = f.read()
    assert _func_ast(SELECTOR, "is_advisory") == _func_ast(gate_src, "is_advisory")
    assert (_const_ast(SELECTOR, "ADVISORY_MARKER")
            == _const_ast(gate_src, "ADVISORY_MARKER"))


def test_advisory_red_is_not_a_blocker(tmp_path):
    """#15976, CONTROLE POSITIF -- calque sur la mesure fondatrice.

    #15757 portait un `PR gate` rouge ET un `scan_md_hierarchy drift
    (advisory)` = failure : le sweep ecartait la PR pour l'advisory, alors que
    `pr_gate.py` ne compte pas ce check comme un rouge (rule 6) et la jugeait
    reparable. Une PR dont l'unique autre rouge est advisory reste candidate.

    Falsification : ROUGE sur le selecteur d'avant le correctif (stdout vide,
    la PR etait exclue).
    """
    out = _run_selector(tmp_path, [_pr(201, [GATE_FAIL, ADVISORY_RED])])
    assert out.strip() == "201 deadbeef false 0"


def test_blocking_red_still_excludes_beside_advisory(tmp_path):
    """#15976, CONTROLE NEGATIF -- exige par l'acceptance.

    Le correctif ne doit pas ouvrir le sweep a ce qu'il doit ecarter : un rouge
    BLOQUANT exclut toujours, meme accompagne d'un advisory tolere. Sans ce
    test, le correctif serait indistinguable d'un filtre debranche.
    """
    blocking = ("Papermill ratchet", "completed", "failure",
                "2026-01-01T10:06:00Z")
    out = _run_selector(tmp_path, [_pr(202, [GATE_FAIL, ADVISORY_RED, blocking])])
    assert out.strip() == ""


def test_advisory_tolerance_and_exclusion_are_both_named(tmp_path):
    """Acceptance 4 + anti-blanchiment silencieux (#11808).

    Ce qui est TOLERE est nomme (sinon le blanchiment serait indistinguable
    d'un filtre debranche), et l'exclusion continue de nommer le check
    BLOQUANT qui l'a causee.
    """
    out = _run_selector_both(tmp_path, [_pr(203, [GATE_FAIL, ADVISORY_RED, OTHER_RED])])
    assert out.stdout.strip() == ""
    assert "advisory red tolerated" in out.stderr
    assert "scan_md_hierarchy drift (advisory)" in out.stderr
    assert "Hermes review" in out.stderr
    assert "203" in out.stderr


# --- #15976, 2e signal : le workflow PARENT --------------------------------
# `is_advisory` porte deux signaux ; le verrou AST garde leur FIDELITE, pas la
# COMPLETUDE de leur branchement. Les trois tests ci-dessous gardent le
# branchement : le 2e argument doit etre reellement alimente (sinon la copie
# verbatim est un remede documente qui ne tient pas sa promesse -- la maxime
# que ce fichier porte lui-meme), la carte presente ne doit pas tolerer a
# tort, et une resolution en echec ne doit jamais elargir.

# Nom de check SANS le marqueur : seul son workflow parent se declare advisory.
# Convention minoritaire (la courante porte le marqueur dans le nom du job),
# mais la gate la juge non-bloquante -- mesure faite le 2026-09-13 sur
# `pr_gate.py:653` (`is_advisory(name, workflow_label)`), ou l'appelant passe
# bien le 2e argument. Le selecteur, lui, ne le passait pas : strictement plus
# strict que la gate qu'il repare, soit le defaut de #15976 deplace d'un axe.
ADVISORY_BY_WORKFLOW_ONLY = (
    "scan_md_hierarchy drift", "completed", "failure",
    "2026-01-01T10:05:00Z", 555,
)
ADVISORY_WORKFLOW_ID = 999
ADVISORY_WORKFLOW_NAME = "Scan MD Hierarchy (advisory)"


def test_advisory_by_workflow_name_is_not_a_blocker(tmp_path):
    """#15976 -- le 2e signal est BRANCHE, pas seulement declare.

    Falsification : ROUGE avant le branchement (le check n'ayant pas le
    marqueur dans son nom, la PR etait exclue du balayage).
    """
    out = _run_selector(
        tmp_path,
        [_pr(301, [GATE_FAIL, ADVISORY_BY_WORKFLOW_ONLY],
             workflows={555: ADVISORY_WORKFLOW_ID})],
        wfnames={str(ADVISORY_WORKFLOW_ID): ADVISORY_WORKFLOW_NAME},
    )
    assert out.strip() == "301 deadbeef false 0"


def test_non_advisory_workflow_name_still_blocks(tmp_path):
    """Controle negatif du branchement : la carte PRESENTE ne suffit pas.

    Sans ce test, "la carte est la" pourrait tolerer n'importe quoi. Le
    marqueur est cherche DANS le nom resolu : un workflow parent qui ne se
    declare pas advisory laisse son rouge bloquant.
    """
    out = _run_selector(
        tmp_path,
        [_pr(302, [GATE_FAIL, ADVISORY_BY_WORKFLOW_ONLY],
             workflows={555: ADVISORY_WORKFLOW_ID})],
        wfnames={str(ADVISORY_WORKFLOW_ID): "Scan MD Hierarchy"},
    )
    assert out.strip() == ""


def test_workflow_name_resolution_failure_never_widens(tmp_path):
    """Resolution en echec -> comportement d'AVANT, jamais plus permissif.

    L'appel `actions/workflows` peut echouer : la carte est vide, le 2e
    argument retombe sur "", la PR est exclue -- plus etroit, jamais tolera a
    tort. C'est la seule direction sure : un correctif qui elargirait sur une
    panne de resolution serait un blanchiment par indisponibilite.
    """
    out = _run_selector(
        tmp_path,
        [_pr(303, [GATE_FAIL, ADVISORY_BY_WORKFLOW_ONLY],
             workflows={555: ADVISORY_WORKFLOW_ID})],
        wfnames={},
    )
    assert out.strip() == ""

# --- (main side kept below, both families coexist) ---

# --- #15775 : la classe `cancelled`-constituant -- le sweep relaie la CAUSE ---

# Mesure du 2026-09-12 : le sweep exemptait `cancelled` cote constituants mais
# relaissait ensuite le GATE, qui relisait un constituant inchangé et re-renderait
# le même FAIL -- la reparation re-selectionnait ce qu'elle ne pouvait pas
# reparer (#15452, #15748 : six re-lancements de gate sans effet). Le selecteur
# emet désormais les run ids des constituants annules en 5e champ CONDITIONNEL :
# absent, la ligne reste au format historique 4 champs et l'action relaie le
# gate (comportement d'origine, y compris pour test 108 dont la jambe annulee
# n'a pas de details_url resolvable).

CPU_CANCELLED_555 = ("Scripts Tests (CPU)", "completed", "cancelled",
                     "2026-01-01T10:05:00Z", 555123)
GUARD_CANCELLED_666 = ("Always-on guards", "completed", "cancelled",
                       "2026-01-01T10:06:00Z", 556987)


def test_cancelled_constituent_emits_rerun_target(tmp_path):
    """Acceptance 1 (#15775) -- le test de falsification : constituant
    `cancelled` (resolvable) + gate rouge + reste vert -> la ligne candidate
    porte le run id du CONSTITUANT en 5e champ. Echoue sur le RED d'avant (la
    ligne n'avait que 4 champs) : c'est ce qui distinguait la nouvelle action
    de l'ancienne relance de gate."""
    out = _run_selector(tmp_path, [_pr(125, [GATE_FAIL, OTHER_GREEN, CPU_CANCELLED_555])])
    assert out.strip() == "125 deadbeef false 0 555123"


def test_two_cancelled_constituants_emit_both_ids(tmp_path):
    """Plusieurs constituants annules -> tous leurs run ids, dans l'ordre de
    premiere apparition (celui du pliage), separes par des virgules."""
    out = _run_selector(
        tmp_path,
        [_pr(126, [GATE_FAIL, CPU_CANCELLED_555, GUARD_CANCELLED_666])],
    )
    assert out.strip() == "126 deadbeef false 0 555123,556987"


def test_cancelled_constituant_unresolvable_keeps_gate_rerun(tmp_path):
    """Une jambe annulee SANS details_url resolvable n'emet rien : repli
    conservateur sur le format 4 champs (relance de gate, l'etat d'avant).
    Jamais plus permissif -- meme philosophie que le repli wfmap."""
    cancelled_norun = ("Hermes review", "completed", "cancelled", "2026-01-01T11:00:00Z")
    out = _run_selector(tmp_path, [_pr(127, [GATE_FAIL, cancelled_norun])])
    assert out.strip() == "127 deadbeef false 0"


def test_superseded_cancelled_emits_no_target(tmp_path):
    """Un `cancelled` SUPSEDE par un vert plus recent de la meme cle de pliage
    n'est pas une cause vivante : aucun 5e champ. Relancer un run annule
    ecrase par un verdict plus recent serait une reparation fantome."""
    cancelled_old = ("Hermes review", "completed", "cancelled",
                     "2026-01-01T09:00:00Z", 777)
    green_new = ("Hermes review", "completed", "success",
                 "2026-01-01T11:00:00Z", 888)
    # workflows map les DEUX run ids vers le meme workflow : c'est le cas
    # reel de supersession (deux runs d'un meme workflow). Sans elle, le
    # repli par run id les garde en cles DISTINCTES et la jambe annulee
    # reste vivante -- la relancer serait alors correct.
    out = _run_selector(tmp_path, [_pr(
        128, [GATE_FAIL, cancelled_old, green_new], workflows={777: 12, 888: 12})])
    assert out.strip() == "128 deadbeef false 0"


# --- #25510 : mode lot -- la suite lourde annulee revient au lot, pas au sweep

HEAVY_CANCELLED = ("Scripts Tests (CPU) (2)", "completed", "cancelled",
                   "2026-01-01T10:05:00Z", 555)
LIGHT_CANCELLED = ("Gitleaks", "completed", "cancelled",
                   "2026-01-01T10:05:00Z", 777)


def test_lot_mode_does_not_replay_the_heavy_suite(tmp_path, monkeypatch):
    """Gate rouge pour la seule jambe lourde annulee : ni rejeu de la suite, ni
    relance d'une gate qui relirait la meme annulation. L'exclusion est nommee."""
    monkeypatch.setenv("CI_HEAVY_IN_LOT", "true")
    out = _run_selector_both(tmp_path, [_pr(120, [GATE_FAIL, HEAVY_CANCELLED])])
    assert out.stdout.strip() == ""
    assert "LOT" in out.stderr and "Scripts Tests (CPU) (2)" in out.stderr


@pytest.mark.parametrize("valeur", ["", "false"])
def test_without_lot_mode_the_heavy_suite_is_replayed(
        tmp_path, monkeypatch, valeur):
    """Temoin : interrupteur eteint, le comportement de #15775 est inchange."""
    monkeypatch.setenv("CI_HEAVY_IN_LOT", valeur)
    out = _run_selector(tmp_path, [_pr(121, [GATE_FAIL, HEAVY_CANCELLED])])
    assert out.strip() == "121 deadbeef false 0 555"


def test_lot_mode_still_replays_a_light_cancelled_leg(tmp_path, monkeypatch):
    """Seule la suite lourde est laissee au lot ; une jambe legere annulee est
    relancee comme avant, sans entrainer la lourde."""
    monkeypatch.setenv("CI_HEAVY_IN_LOT", "true")
    out = _run_selector(
        tmp_path, [_pr(122, [GATE_FAIL, HEAVY_CANCELLED, LIGHT_CANCELLED])])
    assert out.strip() == "122 deadbeef false 0 777"


def test_lot_mode_keeps_a_gate_that_never_concluded(tmp_path, monkeypatch):
    """Une gate annulee n'a rendu aucun verdict : elle reste candidate, sans
    quoi une PR dont le lot est vert resterait bloquee."""
    monkeypatch.setenv("CI_HEAVY_IN_LOT", "true")
    out = _run_selector(tmp_path, [_pr(123, [GATE_CANCELLED, HEAVY_CANCELLED])])
    assert out.strip() == "123 deadbeef false 0"


def test_lot_mode_switch_reaches_the_selector_step():
    """L'interrupteur du depot est transmis a l'etape, et le nom du job est
    celui que `lot_reel.py` compose."""
    with open(WORKFLOW, encoding="utf-8") as f:
        steps = yaml.safe_load(f)["jobs"]["sweep"]["steps"]
    step = next(s for s in steps if "<<'PY'" in str(s.get("run", "")))
    assert step["env"]["CI_HEAVY_IN_LOT"] == "${{ vars.CI_HEAVY_IN_LOT }}"
    with open(os.path.join(REPO_ROOT, "scripts", "ci", "lot_reel.py"),
              encoding="utf-8") as f:
        job = re.search(r'^JOB_LOURD = "(.+)"$', f.read(), re.M).group(1)
    assert f'HEAVY_JOB = "{job}"' in SELECTOR


def test_workflow_pins_constituent_rerun_branch():
    """Garde structurelle : le workflow CONSOMME le 5e champ. Sans ce pin, le
    selecteur pourrait emettre des cibles que l'action ignorerait -- la boucle
    relancerait le gate sur une ligne a 5 champs en la tronquant, revenant au
    defaut #15775 sans qu'aucun test du selecteur ne rougisse."""
    with open(WORKFLOW, encoding="utf-8") as f:
        doc = yaml.safe_load(f)
    run = str(next(
        step.get("run", "") for step in doc["jobs"]["sweep"]["steps"]
        if "MAX_MATURE" in str(step.get("run", ""))
    ))
    assert "while read -r NUM SHA FORK RANK TARGET; do" in run
    assert 'TARGET="${TARGET:--}"' in run
    # La branche constituant relaie les ids du 5e champ et ne touche pas au
    # gate (pas de lookup "PR gate" dans cette branche).
    branch = run.split('TARGET="${TARGET:--}"', 1)[1].split("fi", 1)[0]
    assert "gh run rerun" in branch
    assert "PR gate" not in branch


def _collector_run() -> str:
    """Le `run` de l'etape de collecte + selection (celle qui porte MAX_MATURE)."""
    with open(WORKFLOW, encoding="utf-8") as f:
        doc = yaml.safe_load(f)
    return str(next(
        step.get("run", "") for step in doc["jobs"]["sweep"]["steps"]
        if "MAX_MATURE" in str(step.get("run", ""))
    ))


def _collector_source() -> str:
    """Le collecteur des jambes : depuis #26739, c'est LUI qui lit les
    jambes, la carte des runs et les conclusions de run (le `run` du
    workflow lui delegue la production du fichier JSONL)."""
    path = os.path.join(REPO_ROOT, "scripts", "ci", "fetch_pr_checkruns.py")
    with open(path, encoding="utf-8") as f:
        return f.read()


def test_workflows_map_is_inert_without_a_gate_leg(tmp_path):
    """La carte `workflows` ne change RIEN pour une PR sans jambe `PR gate`.

    Contrat de l'economie #15770 : le collecteur ne paie l'appel
    `actions/runs?head_sha=` QUE si le payload porte un check nomme `PR gate`
    (un appel REST en moins par PR non candidate -- la majorite du pool ouvert,
    mesure 2026-09-21 : 307 PRs ouvertes). Ce test est ce qui rend l'economie
    SURE plutot que supposee : si un jour le selecteur se mettait a lire la
    carte dans la branche `gate_legs` vide, le collecteur cesserait de
    l'alimenter en silence et le defaut serait invisible (un selecteur plus
    etroit que la gate, la classe que ce fichier combat).
    """
    # Meme PR, meme rouge non-gate : seule la presence de la carte differe.
    assert _run_selector(tmp_path, [_pr(202, [OTHER_RED])]).strip() == ""
    assert _run_selector(
        tmp_path, [_pr(202, [OTHER_RED], workflows={555: 999})]
    ).strip() == ""

    # Controle positif -- la MEME forme de ligne EST candidate des qu'une jambe
    # `PR gate` rouge existe : sans lui, un `assert ""` sur une fixture cassee
    # passerait aussi, et ne prouverait rien.
    out = _run_selector(
        tmp_path, [_pr(203, [GATE_FAIL, OTHER_GREEN], workflows={555: 999})]
    )
    assert out.strip() == "203 deadbeef false 0"


def test_workflow_delegates_the_legs_to_the_collector():
    """#26739 : le `run` du sweep ne fait PLUS de lecture `check-runs` par
    PR dans son corps -- il delegue au collecteur du depot.

    Le pin verifie la DELEGATION (le workflow ne paie plus l'appel par PR
    lui-meme) et que le collecteur reste un fichier du depot : un
    collecteur reecrit dans le `run` (inline) serait revenu au cout
    d'avant, et la suite du collecteur ne le couvrirait plus.
    """
    run = _collector_run()
    assert "check-runs?per_page=100" not in run, \
        "le workflow lit encore les check-runs par PR (#26739)"
    assert "fetch_pr_checkruns.py" in run, \
        "le workflow ne delega pas au collecteur (#26739)"


def test_workflow_fetches_wfmap_only_for_gate_bearing_prs():
    """Garde structurelle de l'economie #15770 : le cout PAR PR ne doit
    porter que sur la population qui le consomme.

    Depuis #26739, la lecture est DELIVREE par le collecteur : la carte
    `workflow_id` est lue en GraphQL, EN BLOC (une page de PRs, pas une
    lecture par PR), et la seule lecture REST par PR qui subsiste -- la
    conclusion du run, consommee par la seule detection `startup_failure`
    (#21300) -- est demandee UNIQUEMENT pour les PRs qui portent une jambe
    `PR gate` ROUGE. L'economie est donc STRICTE : elle ne peut pas
    disparaitre en silence, et ce pin garde les deux derives symetriques
    (appel inconditionnel, garde debranche du motif reel). Le comportement
    est verrouille par la suite du collecteur
    (`scripts/ci/tests/test_fetch_pr_checkruns.py`).
    """
    source = _collector_source()
    guard = source.find("def red_gate_legs")
    fetch = source.find("read_run_conclusions(repo, sha")
    assert guard != -1, "garde de collecte de la carte absent (#15770)"
    assert fetch != -1
    assert guard < fetch, "la carte est demandee hors du garde (#15770)"
    assert "if not red_gate_legs(pr_legs):" in source, \
        "la lecture par PR n'est plus gardee par la jambe rouge (#15770)"


def test_workflow_fetches_wfmap_for_blocked_gate_absent_prs():
    """#21463 : la population BLOCKED sans check-run `PR gate` doit
    pouvoir trouver le run `PR gate` de sa tete.

    Depuis #26739, la carte `workflow_id` est lue en BLOC pour TOUTES les
    PRs du pool (une page GraphQL, pas une lecture par PR) : cette
    population est couverte PAR CONSTRUCTION, et plus par un garde
    conditionnel qu'un revert silencieux pourrait refermer. Le pin garde
    les deux pieces qui restent : la carte n'est PAS conditionnee a la
    presence d'une jambe `PR gate` (comportement verrouille par la suite
    du collecteur), et l'etat `merge_state` est toujours porte par la
    ligne JSONL -- sans lui, le selecteur ne peut pas distinguer une PR
    BLOCKED gate-absent de n'importe laquelle.
    """
    source = _collector_source()
    assert '"merge_state": pr["merge_state"]' in source, \
        "merge_state absent de la ligne jsonl (#21463)"
    assert "read_run_maps(repo, transport=graphql)" in source, \
        "la carte des runs n'est plus lue en bloc (#21463)"


# --- #21300 : STARTUP_FAILURE -- `gh run rerun` INERT sur run jamais demarre --

# Mesure du 2026-10-19 (run 39034901868 sur #20874) : la jambe de gate est
# rouge, mais le run de workflow sous-jacent est en `startup_failure` (le
# runner n'a jamais execute le script -- 9 tentatives, `steps = []`,
# `runner_name = null`, `started_at == completed_at`). Le sweep relancait ce
# run en boucle, `gh run rerun` recopiant la sortie vide de la tentative
# precedente : 8-9 tentatives perdues par passage, PR gelee indefiniment.
# Le correctif detecte la conclusion du run via `actions/runs?head_sha=`
# (un seul appel REST, cout inchange) et NAMME le geste qui marche -- une
# nouvelle tete (`gh pr update-branch`) -- sans emettre la PR comme
# candidate re-run.

GATE_STARTUP_FAILURE = (
    "PR gate", "completed", "failure", "2026-01-01T10:00:00Z", 39034901868,
)
GATE_COMPLETED_FAILURE = (
    "PR gate", "completed", "failure", "2026-01-01T10:00:00Z", 37144908600,
)


def test_startup_failure_gate_leg_skipped(tmp_path):
    """#21300 critere 1 : un gate rouge dont le run sous-jacent est
    `startup_failure` n'est PAS candidat re-run -- stdout vide, le geste
    est nomme sur stderr."""
    proc = _run_selector_both(
        tmp_path,
        [_pr(401, [GATE_STARTUP_FAILURE, OTHER_GREEN],
             run_conclusions={39034901868: "startup_failure"})],
    )
    assert proc.stdout.strip() == ""
    assert "#401" in proc.stderr
    assert "STARTUP_FAILURE" in proc.stderr
    assert "gh run rerun" in proc.stderr
    assert "INERT" in proc.stderr
    # Le geste qui marche est explicite.
    assert "gh pr update-branch" in proc.stderr
    # Le run_id est cite pour permettre la traversabilite.
    assert "39034901868" in proc.stderr


def test_completed_failure_still_candidate_regression(tmp_path):
    """Controle positif de non-regression #21300 : un gate rouge dont le
    run sous-jacent est en `failure` (le cas historique, 99 % du pool)
    RESTE un candidat re-run. Sans ce test, un faux positif sur
    `startup_failure` absorberait toute la population."""
    proc = _run_selector_both(
        tmp_path,
        [_pr(402, [GATE_COMPLETED_FAILURE, OTHER_GREEN],
             run_conclusions={37144908600: "failure"})],
    )
    assert proc.stdout.strip() == "402 deadbeef false 0"
    assert proc.stderr.strip() == ""


def test_startup_failure_without_run_conclusion_map_still_candidate(tmp_path):
    """Une carte `run_conclusions` absente ne peut pas conclure a
    `startup_failure` (donnee manquante, pas un verdict) -- le selecteur
    RETOMBE sur le comportement historique : la gate rouge est candidate.
    Fail-CLOSED cote detection, jamais cote absence."""
    proc = _run_selector_both(
        tmp_path,
        [_pr(403, [GATE_STARTUP_FAILURE, OTHER_GREEN])],
    )
    assert proc.stdout.strip() == "403 deadbeef false 0"


def test_startup_failure_with_old_completed_red_still_candidate(tmp_path):
    """Deux jambes de gate rouges : une ancienne en `failure` completed,
    une recente en `startup_failure`. Le SEUL candidat au re-run est
    l'ancienne (le re-run du startup_failure est inerte) -- la nouvelle
    classification exclut la PR tant que la jambe completed n'est pas
    traitee, et la jambe completed n'est pas re-runcable si elle est
    superedee. Selection : on exclut sur la jambe la plus recente qui
    est en startup_failure, le candidat n'emerge pas. Mesure : on ne
    MANGE pas une PR reparable a cause d'une jambe morte."""
    completed_old = (
        "PR gate", "completed", "failure", "2026-01-01T08:00:00Z", 100,
    )
    proc = _run_selector_both(
        tmp_path,
        [_pr(404, [completed_old, GATE_STARTUP_FAILURE, OTHER_GREEN],
             run_conclusions={39034901868: "startup_failure"})],
    )
    # La jambe startup_failure est la plus recente -> PR exclue.
    assert proc.stdout.strip() == ""
    assert "STARTUP_FAILURE" in proc.stderr


def test_startup_failure_silenced_when_no_red_gate_leg(tmp_path):
    """#21300 garde-fou : le diagnostic ne tire QUE si la jambe de gate
    est rouge ET son run est startup_failure. Une jambe startup_failure
    isolee sans rouge coexistant ne declenche PAS la branche (le `if not
    any(RED)` la coupe avant)."""
    gate_success = ("PR gate", "completed", "success", "2026-01-01T10:00:00Z",
                    500)
    proc = _run_selector_both(
        tmp_path,
        [_pr(405, [gate_success, OTHER_GREEN],
             run_conclusions={500: "startup_failure"})],
    )
    # Pas de rouge : PR saine, traverse le sweep.
    assert proc.stdout.strip() == ""
    # Et aucun diagnostic STARTUP_FAILURE (la branche n'est pas atteinte).
    assert "STARTUP_FAILURE" not in proc.stderr


def test_workflow_pin_collects_run_conclusion():
    """#21300 garde structurelle : la conclusion du run doit etre
    COLLECTEE, sinon la detection `startup_failure` ne peut jamais
    s'alimenter (les tests passent par `run_conclusions`, mais la
    production ne peut pas inventer la donnee).

    Depuis #26739, la collecte vit dans le collecteur : c'est lui qui lit
    `conclusion` dans la reponse `workflow_runs`. Aucun champ GraphQL ne
    l'expose (mesure 2026-11-15 : `WorkflowRun` n'a ni `conclusion` ni
    `workflowId`), donc la lecture REST reste necessaire -- et elle est
    restreinte a la population qui la consomme (#21300).
    """
    source = _collector_source()
    assert '"c": run.get("conclusion") or ""' in source, \
        "la conclusion du run n'est plus collectee (#21300)"
    assert "actions/runs?head_sha=" in source, \
        "la lecture des runs de workflow a disparu (#21300)"


# --- #22117 : un run PR gate `queued` n'est pas un run fige -----------
# Le sweep confondait `queued` (en file) et `queued` fige, et recommendait
# `update-branch` (nouvelle tete) en pleine famine de runners. Le verdict
# PYV distingue les deux : un run recemment entre en file, ou une file
# globale saturee, ne consomme ni geste ni place MAX_IMMATURE ; un run
# queue au-dela du seuil MESURE (FROZEN_AFTER_S) hors saturation reste
# fige et garde sa recommandation.


def test_recent_queued_run_is_enfile_not_frozen():
    """Run `queued` recemment cree (10 min) : EN FILE, jamais fige,
    donc aucune recommandation de nouvelle tete."""
    out = _run_queued_verdict(
        created_at="2026-10-23T11:50:00Z",
        now="2026-10-23T12:00:00Z",
        queue_depth=100,
    )
    assert out == "ENFILE"


def test_old_queued_run_off_saturation_is_frozen():
    """Run `queued` depuis 9 h (au-dela du seuil 8 h) hors saturation :
    FIGE -- la recommandation de nouvelle tete est conservee."""
    out = _run_queued_verdict(
        created_at="2026-10-23T03:00:00Z",
        now="2026-10-23T12:00:00Z",
        queue_depth=100,
    )
    assert out == "FIGE"


def test_old_queued_run_under_saturation_is_enfile():
    """Run `queued` ancien (9 h) MAIS file globale saturee (>= seuil) :
    EN FILE -- la saturation globale justifie l'attente, pas une nouvelle
    tete (l'anti-famine de #22117)."""
    out = _run_queued_verdict(
        created_at="2026-10-23T03:00:00Z",
        now="2026-10-23T12:00:00Z",
        queue_depth=900,
    )
    assert out == "ENFILE"


def test_queued_depth_api_failure_falls_back_to_age_only():
    """Echec de la lecture de la profondeur de file (None) : le verdict
    retombe sur l'age seul -- jamais plus permissif que l'age. Un run
    ancien hors info de saturation reste FIGE."""
    out = _run_queued_verdict(
        created_at="2026-10-23T03:00:00Z",
        now="2026-10-23T12:00:00Z",
        queue_depth=None,
    )
    assert out == "FIGE"


# --- #30533 : patte `PR gate` rouge hors du job de pr-gate.yml -------------
#
# Mesure (PR #30275, 05/12) : deux check-runs `PR gate` coexistent sur la
# tete `29d403297ec9` -- celui du job de pr-gate.yml (vert, suite
# 127763115239) et une patte ROUGE dans la suite 127763114558, celle d'un
# run d'un AUTRE workflow. GitHub combine en ET les check-runs requis
# homonymes : la patte rouge bloque la PR, et le run que ce sweep relance
# (celui de pr-gate.yml) est deja vert -> re-run INERT.
#
# Ces temoins prouvent que la classe est NOMMEE et que la PR n'est PAS
# comptee comme reparée. Falsification : sur le selecteur d'avant, la PR
# sortait en CANDIDATE -- le sweep la relancait pour rien.

#: Identite du workflow `PR gate` (mesure : GET /actions/workflows/pr-gate.yml).
PR_GATE_WF_ID = "329078509"
#: Un workflow etranger (mesure : le run 47241954754 de la PR #30275).
WF_ETRANGER_ID = "361955974"

#: Jambe rouge `PR gate` titree, dans le run 222 d'un workflow etranger.
GATE_ROUGE_ETRANGER = ("PR gate", "completed", "failure",
                       "2026-01-01T10:00:00Z", 222,
                       "PR gate: STARVED -- timed out waiting for: ...")
#: Jambe rouge `PR gate` POSTEE : le details_url ne nomme aucun run.
GATE_ROUGE_POSTEE = ("PR gate", "completed", "failure",
                     "2026-01-01T10:00:00Z", 222,
                     "PR gate: STARVED -- timed out waiting for: ...",
                     "https://github.com/jsboige/CoursIA/runs/999888777")


def _pr_30533(legs, number=301):
    """Une PR dont le gate a un run SUR LA TETE (pr-gate.yml) en plus du run
    etranger : c'est la condition pour que le sweep ait un quoi relancer --
    sans elle, la classe « gate absent » est nommee ailleurs."""
    return _pr(
        number,
        legs + [OTHER_GREEN],
        workflows={
            222: {"wf": int(WF_ETRANGER_ID), "c": "failure"},
            223: {"wf": int(PR_GATE_WF_ID), "c": "success"},
        },
        run_conclusions={222: "failure", 223: "success"},
    )


def test_patte_gate_rouge_etrangere_est_nommee_et_non_reparee(tmp_path):
    """Le temoin du constat : la patte rouge hors du job de pr-gate.yml est
    NOMMEE, et la PR ne sort PAS en candidate (le re-run du gate y serait
    inerte : il ne touche pas une jambe rangee dans une autre suite)."""
    out = _run_selector_both(
        tmp_path, [_pr_30533([GATE_ROUGE_ETRANGER])],
        prgate_wf={"id": PR_GATE_WF_ID},
    )
    assert out.stdout.strip() == "", out.stdout
    assert "PATTE_ETRANGERE" in out.stderr, out.stderr
    assert "INERT" in out.stderr, out.stderr


def test_patte_gate_rouge_postee_garde_sa_classe_suite_unrerunnable(tmp_path):
    """Non-regression : la forme POSTEE (details_url sans run) garde la classe
    qui la nomme deja -- SUITE_UNRERUNNABLE. La classe #30533 ne s'y ajoute
    pas : elle porte le cas du run ETRANGER, pas celui d'une jambe sans run."""
    out = _run_selector_both(
        tmp_path, [_pr_30533([GATE_ROUGE_POSTEE])],
        prgate_wf={"id": PR_GATE_WF_ID},
    )
    assert out.stdout.strip() == "", out.stdout
    assert "SUITE_UNRERUNNABLE" in out.stderr, out.stderr
    assert "PATTE_ETRANGERE" not in out.stderr, out.stderr


def test_jambe_rouge_du_job_du_gate_reste_une_candidate(tmp_path):
    """Regression : la jambe rouge qui EST celle de pr-gate.yml reste une
    candidate de re-run -- la detection ne doit rien retirer d'aussi."""
    row = _pr(
        302,
        [("PR gate", "completed", "failure", "2026-01-01T10:00:00Z", 223,
          "PR gate: FAIL -- failing checks: Proof integrity"),
         OTHER_GREEN],
        workflows={223: {"wf": int(PR_GATE_WF_ID), "c": "failure"}},
        run_conclusions={223: "failure"},
    )
    out = _run_selector_both(tmp_path, [row], prgate_wf={"id": PR_GATE_WF_ID})
    assert out.stdout.strip() == "302 deadbeef false 0", out.stdout
    assert "PATTE_ETRANGERE" not in out.stderr, out.stderr


def test_identite_du_gate_illisible_laisse_le_comportement_anterieur(tmp_path):
    """Fail-OPEN : sans l'identite du workflow `PR gate` (appel
    `actions/workflows/pr-gate.yml` rate), la classe n'est pas detectee et la
    PR reste une candidate -- jamais plus strict que la gate qu'on repare."""
    out = _run_selector_both(tmp_path, [_pr_30533([GATE_ROUGE_ETRANGER])])
    assert out.stdout.strip() == "301 deadbeef false 0", out.stdout
    assert "PATTE_ETRANGERE" not in out.stderr, out.stderr


def test_workflow_du_run_inconnu_laisse_le_comportement_anterieur(tmp_path):
    """Le workflow du run de la jambe est inconnu (carte incomplete) : on ne
    tranche pas, la PR reste une candidate."""
    row = _pr(
        303,
        [GATE_ROUGE_ETRANGER, OTHER_GREEN],
        workflows={223: {"wf": int(PR_GATE_WF_ID), "c": "success"}},
        run_conclusions={223: "success"},
    )
    out = _run_selector_both(tmp_path, [row], prgate_wf={"id": PR_GATE_WF_ID})
    assert out.stdout.strip() == "303 deadbeef false 0", out.stdout
    assert "PATTE_ETRANGERE" not in out.stderr, out.stderr


def test_sans_run_du_gate_sur_la_tete_le_comportement_anterieur_tient(tmp_path):
    """La classe « gate absent » (aucun run de pr-gate.yml sur la tete) reste
    nommee ailleurs : on ne la reclasse pas ici."""
    row = _pr(
        304,
        [GATE_ROUGE_ETRANGER, OTHER_GREEN],
        workflows={222: {"wf": int(WF_ETRANGER_ID), "c": "failure"}},
        run_conclusions={222: "failure"},
    )
    out = _run_selector_both(tmp_path, [row], prgate_wf={"id": PR_GATE_WF_ID})
    assert out.stdout.strip() == "304 deadbeef false 0", out.stdout
    assert "PATTE_ETRANGERE" not in out.stderr, out.stderr

