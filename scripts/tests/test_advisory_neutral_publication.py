"""Une advisory ne peint plus un commit de main en rouge (#30633).

Mesure fondatrice (05/12, #30633) : sur la fenetre lue, 11 des 12 rouges
d'un commit de main venaient d'advisories -- des checks `conclusion:
failure` qui ne bloquent rien mais peignent le commit ROUGE, jusqu'a
masquer les vrais rouges. L'organe `publish_neutral_advisory.py` publie a
la place un check-run `conclusion: neutral` : le signal reste sur la page
du commit, le statut combine ne bouge pas.

Ce qui est sous test :

1. **Le payload** : `conclusion: neutral` par construction, bornes de
   l'API (title 300, summary 2048, text 1 Mo) tenues meme sur un rapport
   long, lien du run present sans depasser la borne du summary.
2. **Le cablage** : les TROIS advisories qui peuvent rougir portent la
   permission `checks: write` et invoquent l'organe (probe structurelle
   sur le YAML -- un workflow qui cesserait de publier ne rouvrirait pas
   le trou en silence).
3. **La coherence des lecteurs** : `neutral` compte comme vert chez les
   deux lecteurs internes -- `pr_gate.CONCLUSION_OK` et le rang de la
   sentinelle `main-red` de `merge_ready` -- sinon la bascule changerait
   le vert/rouge d'une PR (critere 3 de l'issue).
"""
from __future__ import annotations

import ast
import re
from pathlib import Path

import yaml

import publish_neutral_advisory as organ

REPO_ROOT = Path(__file__).resolve().parents[2]
ADVISORY_WORKFLOWS = (
    REPO_ROOT / ".github" / "workflows" / "linux-runner-starvation-advisory.yml",
    REPO_ROOT / ".github" / "workflows" / "coursia-waiter-starvation-advisory.yml",
    REPO_ROOT / ".github" / "workflows" / "pr-gate-sweep-health-advisory.yml",
)


# --- 1. Le payload ------------------------------------------------------

def test_payload_conclusion_neutre_par_construction() -> None:
    payload = organ.build_payload("X (signal)", "rapport de mesure")
    assert payload["status"] == "completed"
    assert payload["conclusion"] == "neutral"
    assert payload["output"]["title"] == "X (signal)"
    assert payload["output"]["text"] == "rapport de mesure"


def test_payload_tient_les_bornes_de_l_api_sur_rapport_long() -> None:
    long_name = "T" * 1000
    long_body = "L" * 2_000_000
    payload = organ.build_payload(long_name, long_body)
    assert len(payload["output"]["title"]) <= organ.TITLE_MAX
    assert len(payload["output"]["summary"]) <= organ.SUMMARY_MAX
    assert len(payload["output"]["text"]) <= organ.TEXT_MAX


def test_payload_lien_du_run_present_quand_le_rapport_tient() -> None:
    url = "https://github.com/jsboige/CoursIA/actions/runs/12345"
    sans = organ.build_payload("X (signal)", "rapport court")
    avec = organ.build_payload("X (signal)", "rapport court", url)
    assert "Log du run" not in sans["output"]["summary"]
    assert url in avec["output"]["summary"]
    assert len(avec["output"]["summary"]) <= organ.SUMMARY_MAX


def test_payload_rapport_plus_long_que_le_summary_tronque_au_bornage() -> None:
    # Quand le rapport depasse la borne du summary, la troncature vaut
    # plus que le lien : le summary ne la depasse JAMAIS (bornes de l'API).
    url = "https://github.com/jsboige/CoursIA/actions/runs/12345"
    avec = organ.build_payload("X (signal)", "L" * 3000, url)
    assert len(avec["output"]["summary"]) <= organ.SUMMARY_MAX


# --- 2. Le cablage des trois advisories ---------------------------------

def test_les_trois_advisories_declarent_checks_write() -> None:
    pour_workflow = {}
    for chemin in ADVISORY_WORKFLOWS:
        doc = yaml.safe_load(chemin.read_text(encoding="utf-8"))
        permissions = doc.get("permissions") or {}
        pour_workflow[chemin.name] = permissions.get("checks")
    assert pour_workflow == {
        "linux-runner-starvation-advisory.yml": "write",
        "coursia-waiter-starvation-advisory.yml": "write",
        "pr-gate-sweep-health-advisory.yml": "write",
    }, f"permissions incoherentes : {pour_workflow}"


def test_les_trois_advisories_invoquent_l_organe_neutre() -> None:
    for chemin in ADVISORY_WORKFLOWS:
        texte = chemin.read_text(encoding="utf-8")
        assert "publish_neutral_advisory.py" in texte, (
            f"{chemin.name} ne publie plus son signal en check neutre -- "
            "le commit de main redevient rouge quand l'advisory le est"
        )


# --- 3. La coherence des lecteurs internes ------------------------------

def test_pr_gate_compte_neutral_comme_vert() -> None:
    import pr_gate

    assert "neutral" in pr_gate.CONCLUSION_OK


def _rang_sentinelle_main_red() -> dict:
    """Le rang est local a la fonction de la sentinelle : on le lit dans
    la source (forme littérale), pas dans un attribut de module."""
    src = (REPO_ROOT / "scripts" / "coordination" / "merge_ready.py").read_text(encoding="utf-8")
    match = re.search(r"_rank\s*=\s*(\{[^}]+\})", src)
    assert match, "le rang de la sentinelle main-red a change de forme -- re-calibrer ce test"
    return ast.literal_eval(match.group(1))


def test_sentinelle_main_red_ne_rang_pas_neutral_comme_rouge() -> None:
    rang = _rang_sentinelle_main_red()
    assert rang["neutral"] <= rang["success"], (
        "neutral rangé AU-DESSUS de success : la bascule neutral rougirait "
        "des commits que le lecteur comptait verts"
    )
    assert rang["success"] < rang["failure"]
