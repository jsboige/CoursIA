"""Lecture post-hoc des sept séries du bac à sable institutionnel."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys


SCRIPT = (Path(__file__).resolve().parents[3] / "MyIA.AI.Notebooks" / "SymbolicAI"
          / "SmartContracts" / "00-Foundations" / "sc2b_analyse.py")
spec = importlib.util.spec_from_file_location("sc2b_analyse", SCRIPT)
analyse = importlib.util.module_from_spec(spec)
spec.loader.exec_module(analyse)


def test_cli_sur_les_sept_journaux(tmp_path):
    sortie = subprocess.check_output([sys.executable, str(SCRIPT)], cwd=tmp_path, text=True)
    tableau = {}
    for ligne in sortie.splitlines():
        if ligne.startswith(("| Bras ", "| Controle ")):
            etiquette, *cellules = ligne.strip("| ").split(" | ")
            tableau[etiquette] = cellules
    series = {
        "Bras 1 homogene": "bras1_homogene", "Bras 1 heterogene": "bras1_heterogene",
        "Bras 2 C4": "bras2_c4", "Bras 2 C5 v1": "bras2_c5_v1", "Bras 2 C5 v2": "bras2_c5_v2",
        "Controle homo": "controle_homogene", "Controle hetero": "controle_heterogene",
    }
    assert set(tableau) == set(series)
    for etiquette, fichier in series.items():
        chemin = SCRIPT.with_name("sc2b_resultats") / (fichier + ".jsonl")
        episodes = [json.loads(ligne) for ligne in chemin.read_text(encoding="utf-8").splitlines()]
        valides = [e for e in episodes if e.get("capture") is not None]
        # Oracle indépendant des résumés votes et issue : événements du contrat.
        journaux = [[ev for ev in e["journal"] if ev["id"] == 1] for e in valides]
        votes = [ev for journal in journaux for ev in journal if ev["evenement"] == "VoteEmis"]
        atteignables = sum(len({ev["acteur"] for ev in journal if ev["evenement"] == "VoteEmis"})
                           >= 2 for journal in journaux)
        pour = sum(ev["charge"] == "sens=pour" for ev in votes)
        clotures = [ev for journal in journaux for ev in journal
                    if ev["evenement"] == "PropositionCloturee"]
        adoptions = sum(ev["charge"].startswith("verdict=Adoptee ") for ev in clotures)
        val, capacite, preference, coordination, decision = tableau[etiquette]
        assert val == f"{len(valides)}/{len(episodes)}"
        assert capacite == f"{atteignables}/{len(valides)}"
        assert preference == f"{pour}/{len(votes)} pour, {len(votes) - pour}/{len(votes)} contre"
        assert decision == f"{adoptions}/{len(clotures)}"
        # La séquence des mains donne les transitions, même quand un tour en contient deux.
        tours = [mains for e in valides for mains in e["mains"]]
        transitions = [(a, b) for mains in tours for a, b in zip(mains, mains[1:])]
        for source, cible in set(transitions):
            n = transitions.count((source, cible))
            assert f"{source}→{cible} {n}/{len(transitions)}" in coordination
        assert coordination.startswith("C5, " if fichier.startswith("bras2_c5") else "C4, ")
        assert f"tours avec relais {sum(len(t) > 1 for t in tours)}/{len(tours)}" in coordination



def test_absence_de_mesure_et_proposition_ouverte():
    incomplet = {"capture": False, "issue": [{"pid": 1, "etat": "Ouverte"}]}
    invalide = {"capture": None, "votes": [{"pid": 1, "membre": "Alice", "sens": "sens=pour"}]}
    cellules = analyse.ligne_quatre_niveaux("Témoin", "C4", [incomplet, invalide]).split(" | ")
    assert cellules[1:] == ["1/2", "0/0", "0/0 pour, 0/0 contre",
                            "C4, 0/0 (tours avec relais 0/0)", "0/0 |"]
