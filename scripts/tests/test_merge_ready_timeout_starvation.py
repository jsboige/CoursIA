"""Witnesses de la famine de timeout de `merge_ready` (constat #30525).

Ce que ces temoins prouvent, c'est une FUSION -- pas un compte.

Le constat (04/12) : en mode degrade, l'echeance d'evaluation etait
plancherisee a 20 s, alors que le COUT MESURE d'une evaluation qui aboutit
vaut 273 s (p75 du journal `merge_ready` : 2 137 fusions depuis le 10/11,
p10 = 117 s, mediane = 186 s, p90 = 374 s ; seules 16 fusions sur 2 137
ont dure moins de 20 s). Sous 20 s, aucune evaluation ne finit : 38 PRs
approuvees ont expire a la file, et la passe a fait 3 fusions en 1 h 40.

Les regles retenues ici :

1. l'echeance degradee vaut le COUT MESURE d'une evaluation qui aboutit ;
2. une evaluation de duree ORDINAIRE (186 s, la mediane mesuree) FUSIONNE
   en mode degrade -- elle ne peut pas expirer ;
3. la passe degradee evalue MOINS de PRs (le budget de passe se partage)
   et ce qu'elle evalue aboutit ;
4. une PR qui vient de rendre un timeout repasse en FIN d'ordre (voie b de
   #28973) ;
5. la passe continue apres un timeout, et le bilan reste vert.

FALSIFICATION : sur le code d'avant le correctif (plancher de 20 s), le
temoin (2) ECHOUE -- la PR 202 expire au lieu de fusionner.

Le harnais d'avant (un runner minimal qui ne servait que la vue) est
remplace par le runner scripte de `test_merge_ready.py` : il sait faire
FUSIONNER une PR, et c'est la fusion qu'il faut prouver. Le critere
« au moins 20 PRs evaluees » est abroge : le constat demande explicitement
Moins d'evaluations par passe, et un compte de PRs evaluees ne prouve
qu'aucune evaluation aboutit.
"""

import json

import pytest

import scripts.tests.test_merge_ready as organ
from scripts.tests.test_merge_ready import (
    GRAIN_DEEP,
    ScriptedRunner,
    default_view,
    run_organ,
)

mr = organ.mr

#: Cout MEDIAN mesure d'une evaluation qui aboutit (s) -- journal du 05/12.
COUT_MEDIAN_S = 186.0
#: Cout P75 mesure (s) -- la borne retenue pour l'echeance degradee.
COUT_P75_S = 273.0
#: Cout d'une evaluation qui ne finit jamais (s) : elle expire a l'echeance
#: normale de 1 200 s.
COUT_INFINI_S = 5_000.0


class Horloge:
    """Horloge factice : le temps avance du COUT simule de chaque PR."""

    def __init__(self):
        self.now = 1_000.0

    def __call__(self):
        return self.now

    def advance(self, secondes):
        self.now += secondes


class RunnerDuree(ScriptedRunner):
    """Le runner scripte, plus un COUT simule par PR.

    Le cout est compare a l'echeance accordee par la boucle de passe
    (`set_pr_budget`) : au-dela, la lecture est TUEE (rc 124), comme le
    `timeout(1)` du runner reel. Le temps ecoule vaut alors l'echeance
    (l'enfant est tue), pas le cout simule.
    """

    def __init__(self, *, couts=None, horloge=None, **kwargs):
        super().__init__(**kwargs)
        self.couts = dict(couts or {})
        self.horloge = horloge
        self.echeance: float | None = None
        self.budgets: list[float | None] = []
        self.vues: list[int] = []

    def set_pr_budget(self, budget_s):
        self.echeance = budget_s
        self.budgets.append(budget_s)

    def run(self, cmd, env=None):
        c = list(cmd)
        if c[:3] == ["gh", "pr", "view"] and len(c) > 3:
            pr = int(c[3])
            self.vues.append(pr)
            cout = self.couts.get(pr, 0.0)
            if self.echeance is not None and cout > self.echeance:
                if self.horloge is not None:
                    self.horloge.advance(self.echeance)
                return mr.RunResult(mr.TIMEOUT_RC, "", "delai depasse")
            if self.horloge is not None:
                self.horloge.advance(cout)
        return super().run(cmd, env)


@pytest.fixture(autouse=True)
def _porte_stack_mesuree(monkeypatch):
    """Porte STACK injectee (index vide) : aucun appel git reel."""
    monkeypatch.setattr(mr.gate, "default_stack_index", lambda: {})


def _vues(prs):
    """Une vue mergeable par PR (approbation du coordinateur a la tete).

    La tete est celle du runner scripte (`HEAD`) : l'etat de mergeabilite
    rendu par le fake porte cette meme tete -- une tete differente ferait
    un `head-moved` (la PR a bouge entre la vue et l'etat), qui n'est pas
    ce que ces temoins mesurent.
    """
    return {pr: default_view(pr=pr, body=GRAIN_DEEP) for pr in prs}


def _runner(couts, prs, horloge):
    return RunnerDuree(
        couts=couts, horloge=horloge, prs=tuple(prs), views=_vues(prs)
    )


# --- 1. l'echeance degradee est MESUREE, pas plancherisee -------------------


def test_l_echeance_degradee_vaut_le_cout_mesure_d_une_evaluation():
    """Le plancher de 20 s a disparu : l'echeance degradee est MESUREE.

    Falsification : sur le code d'avant, `PR_EVALUATION_FLOOR_S` (20 s)
    existait et ecrasait l'echeance degradee -- ce temoin echoue sur
    l'existence meme du plancher.
    """
    assert mr.PR_EVALUATION_COST_P75_S == COUT_P75_S
    assert mr.PR_DEADLINE_DEGRADED_S == COUT_P75_S
    assert mr.PR_DEADLINE_DEGRADED_S >= 120.0, (
        "sous 120 s, l'echeance refuse l'evaluation qui aboutit dans 90 % "
        "des cas mesures (p10 = 117 s)"
    )
    assert not hasattr(mr, "PR_EVALUATION_FLOOR_S"), (
        "le plancher de 20 s est le defaut corrige : il ne doit plus exister"
    )


# --- 2. LE TEMOIN DU CONSTAT : une evaluation ordinaire FUSIONNE ----------


def test_une_evaluation_de_duree_ordinaire_fusionne_en_mode_degrade(
    tmp_path, monkeypatch,
):
    """Une evaluation de duree ORDINAIRE FUSIONNE en mode degrade.

    201 expire (cout 5 000 s > echeance normale de 1 200 s) : la passe
    bascule en mode degrade. 202 coute 186 s -- la MEDIANE mesuree d'une
    evaluation qui aboutit : elle doit ABOUTIR, pas expirer.

    Falsification : avec le plancher de 20 s, 202 recevait une echeance de
    20 s, expirait, et la passe finissait avec 0 fusion.
    """
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    runner = _runner({201: COUT_INFINI_S, 202: COUT_MEDIAN_S}, (201, 202), horloge)

    rc, lines, _ = run_organ(tmp_path, runner, extra=("--apply",))

    assert rc == 0, "un timeout ne doit pas rougir le bilan de la passe"
    assert [row["pr"] for row in lines] == [201, 202], lines
    assert lines[0]["verdict"] == "skipped", lines[0]
    assert lines[0]["reason"].startswith("timeout:"), lines[0]
    assert lines[1]["verdict"] == "merged", lines[1]
    assert lines[1]["merged"] is True, lines[1]
    # L'echeance accordee en mode degrade est bien le cout mesure.
    assert COUT_P75_S in runner.budgets, runner.budgets


# --- 3. moins d'evaluations par passe, mais elles ABOUTISSENT ----------------


def test_la_passe_degradee_evalue_moins_de_prs_et_ce_qu_elle_evalue_aboutit(
    tmp_path, monkeypatch,
):
    """Le compromis assumee : moins d'evaluations par passe, mais elles
    ABOUTISSENT.

    24 PRs : la premiere expire (bascule en mode degrade), les 23 autres
    coutent 273 s -- le cout mesure d'une evaluation qui aboutit. Le
    budget de passe (2 700 s) se partage : la passe s'arrete avant la fin
    de la file, et TOUT ce qu'elle a evalue apres la bascule a fusionne.
    """
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    prs = tuple(range(201, 225))
    couts = {201: COUT_INFINI_S}
    for pr in prs[1:]:
        couts[pr] = COUT_P75_S
    runner = _runner(couts, prs, horloge)

    rc, lines, _ = run_organ(tmp_path, runner, extra=("--apply",))

    assert rc == 0
    evaluees = [row for row in lines if row["verdict"] != "unevaluated"]
    assert len(evaluees) < 20, f"la passe a evalue {len(evaluees)} PRs"
    assert len(evaluees) >= 5, f"la passe a evalue {len(evaluees)} PRs"
    apres = [row for row in evaluees if row["pr"] != 201]
    assert apres, "aucune PR evaluee apres la bascule en mode degrade"
    assert all(row["verdict"] == "merged" for row in apres), apres


# --- 4. la memoire courte remet en fin d'ordre la PR en timeout ------------


def test_une_pr_qui_a_rendu_un_timeout_passe_en_fin_ordre(tmp_path, monkeypatch):
    """Voie b de #28973 : la memoire courte des timeouts remet en queue la
    PR qui vient d'expirer.

    Le journal porte le timeout recent de la PR 201 : la passe suivante
    evalue 202 AVANT elle. Sans cette memoire, 201 resterait en tete de
    file et affamerait les PRs qui aboutissent.
    """
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        json.dumps(
            {
                "ts": "2026-12-05T00:00:00Z",
                "pr": 201,
                "head": "0" * 40,
                "verdict": "skipped",
                "reason": "timeout:gh pr view 201 : delai depasse",
                "merged": False,
                "review": None,
                "stack": None,
            },
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )
    prs = (201, 202)
    runner = _runner({pr: 0.0 for pr in prs}, prs, horloge)

    rc, lines, _ = run_organ(tmp_path, runner, extra=("--apply",))

    assert rc == 0
    assert runner.vues[:2] == [202, 201], runner.vues


def test_la_memoire_courte_ne_porte_pas_les_prs_sans_timeout(tmp_path, monkeypatch):
    """La memoire ne confond pas un timeout avec un autre refus : une PR
    refusee pour un AUTRE motif reste a sa place."""
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        json.dumps(
            {
                "ts": "2026-12-05T00:00:00Z",
                "pr": 201,
                "head": "0" * 40,
                "verdict": "skipped",
                "reason": "no-coordinator-approval",
                "merged": False,
                "review": None,
                "stack": None,
            },
            ensure_ascii=False,
        )
        + "\n",
        encoding="utf-8",
    )
    prs = (201, 202)
    runner = _runner({pr: 0.0 for pr in prs}, prs, horloge)

    rc, _lines, _ = run_organ(tmp_path, runner, extra=("--apply",))

    assert rc == 0
    assert runner.vues[:2] == [201, 202], runner.vues


def test_une_pr_qui_a_fusionne_apres_un_timeout_sort_de_la_memoire(
    tmp_path, monkeypatch,
):
    """Le DERNIER verdict l'emporte : une PR qui a rendu un timeout puis a
    fusionne n'est plus une PR qui expire, et la memoire ne doit pas la
    remettre en queue."""
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    journal = tmp_path / "journal.jsonl"
    journal.write_text(
        "\n".join(
            json.dumps(
                ligne,
                ensure_ascii=False,
            )
            for ligne in (
                {
                    "ts": "2026-12-05T00:00:00Z",
                    "pr": 201,
                    "head": "0" * 40,
                    "verdict": "skipped",
                    "reason": "timeout:gh pr view 201 : delai depasse",
                    "merged": False,
                    "review": None,
                    "stack": None,
                },
                {
                    "ts": "2026-12-05T00:10:00Z",
                    "pr": 201,
                    "head": "0" * 40,
                    "verdict": "merged",
                    "reason": None,
                    "merged": True,
                    "review": "approved-exact-head",
                    "stack": "measured",
                },
            )
        )
        + "\n",
        encoding="utf-8",
    )
    prs = (201, 202)
    runner = _runner({pr: 0.0 for pr in prs}, prs, horloge)

    rc, _lines, _ = run_organ(tmp_path, runner, extra=("--apply",))

    assert rc == 0
    assert runner.vues[:2] == [201, 202], runner.vues


# --- 5. le bouton d'echeance reste libre ------------------------------------


def test_une_echeance_degradee_explicite_est_honoree(tmp_path, monkeypatch):
    """`--pr-deadline-degradee-s` n'est plus ecrase par un plancher.

    L'appelant demande 42 s ; la PR 202 coute 30 s : elle ABOUTIT. Sur le
    code d'avant, la boucle accordait `min(120, 20) = 20 s` -- la valeur
    demandee n'apparaissait jamais dans les budgets poses et la PR
    expirait. Ce temoin echoue donc sur les deux points.
    """
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    runner = _runner({201: COUT_INFINI_S, 202: 30.0}, (201, 202), horloge)

    rc, lines, _ = run_organ(
        tmp_path, runner, extra=("--apply", "--pr-deadline-degraded-s", "42")
    )

    assert rc == 0
    assert 42.0 in runner.budgets, runner.budgets
    assert lines[1]["verdict"] == "merged", lines[1]


def test_un_plafond_de_timeout_hors_d_atteinte_empêche_la_bascule(
    tmp_path, monkeypatch,
):
    """Falsification du mode degrade : avec un plafond de timeout hors
    d'atteinte, l'echeance reste celle d'une evaluation ordinaire."""
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    runner = _runner({201: COUT_INFINI_S, 202: COUT_MEDIAN_S}, (201, 202), horloge)

    rc, lines, _ = run_organ(
        tmp_path, runner, extra=("--apply", "--timeout-budget-s", "1000000")
    )

    assert rc == 0
    assert mr.PR_DEADLINE_S in runner.budgets, runner.budgets
    assert COUT_P75_S not in runner.budgets, runner.budgets
    assert lines[1]["verdict"] == "merged", lines[1]


# --- 6. la surface machine nomme le cout mesure ----------------------------


def test_le_bilan_json_expose_le_cout_mesure(tmp_path, monkeypatch, capsys):
    """Le payload JSON nomme la MESURE : le lecteur machine n'a pas a
    deviner d'ou vient l'echeance degradee."""
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    runner = _runner({201: COUT_INFINI_S, 202: COUT_MEDIAN_S}, (201, 202), horloge)

    rc, _lines, _ = run_organ(tmp_path, runner, extra=("--apply", "--json"))

    assert rc == 0
    brut = capsys.readouterr().out.strip().splitlines()[-1]
    payload = json.loads(brut)
    assert payload["timeouts"]["echeance_degradee_s"] == COUT_P75_S
    assert payload["timeouts"]["cout_evaluation_mesure_s"] == COUT_P75_S
    assert payload["timeouts"]["evaluations_max_par_passe"] == int(
        mr.PASS_BUDGET_S // COUT_P75_S
    )


# --- 7. la passe continue, et le bilan humain nomme le mode -----------------


def test_le_bilan_humain_nomme_le_mode_degrade(tmp_path, monkeypatch, capsys):
    horloge = Horloge()
    monkeypatch.setattr(mr, "_clock", horloge)
    runner = _runner({201: COUT_INFINI_S, 202: COUT_MEDIAN_S}, (201, 202), horloge)

    rc, _lines, _ = run_organ(tmp_path, runner, extra=("--apply",))

    assert rc == 0
    output = capsys.readouterr().out
    assert "timeouts :" in output
    assert "MODE DEGRADE" in output
