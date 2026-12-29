"""Temoins de la famille reelle du pli 1 de l'Origami (#32606, #35502).

La comparaison est **pure** : les temoins fabriquent un verdict synthetique
sur les 62 numeros de l'echantillon fige, sans reseau. Un controle supplementaire
relit le fichier consigne `origami_aveugle_32606.json` livre par la PR.
"""

from __future__ import annotations

import copy
import json
import os
import subprocess
import sys
from pathlib import Path

_COORD_DIR = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "coordination"
)
if _COORD_DIR not in sys.path:
    sys.path.insert(0, _COORD_DIR)

import origami_famille  # noqa: E402
import origami_pli1  # noqa: E402


def _verdict_synthetique(famille_fn=None, titre_fn=None) -> dict:
    """Un verdict complet sur les 62 numeros de l'echantillon, en memoire."""
    strates = origami_famille.strates()
    ordre = sorted(strates, key=origami_famille.cle_de_tirage)
    corpus: dict[str, dict] = {}
    lectures: list[dict] = []
    for numero in ordre:
        titre = titre_fn(numero) if titre_fn else f"Titre du dossier {numero}"
        corps = (f"Besoin initial du dossier {numero} : "
                 "le destinataire demande un resultat observable. " + "x" * 60)
        corpus[str(numero)] = {"titre": titre, "corps": corps}
        famille = famille_fn(numero, strates[numero]) if famille_fn \
            else strates[numero]
        lectures.append({"numero": numero, "famille": famille,
                         "citation": corps[:45], "justification": "ligne"})
    verdict = {
        "meta": {"lecteur": "temoin"},
        "corpus": corpus,
        "ordre": [[f"A{i:02d}", numero] for i, numero in enumerate(ordre, 1)],
        "lectures": lectures,
        "seconde_lecture": {"pilotes": [], "desaccords": []},
        "arbitrages": [],
    }
    verdict["meta"]["aveugle_empreinte"] = origami_famille.empreinte_aveugle(verdict)
    return verdict


def _constat(verdict: dict, motif: str) -> list[dict]:
    return [f for f in origami_famille.verifier(verdict)["findings"]
            if motif in f.get("motif", "")]


def test_la_cle_de_tirage_est_le_sha256_de_la_cle_et_du_numero():
    import hashlib

    attendu = hashlib.sha256(b"coursia-sante-v1:30378").hexdigest()
    assert origami_famille.cle_de_tirage(30378) == attendu


def test_un_verdict_complet_et_cite_passe_la_verification():
    controle = origami_famille.verifier(_verdict_synthetique())

    assert controle["ok"] is True
    assert controle["findings"] == []
    assert controle["citations_verifiees"] == 62


def test_une_citation_absente_du_corps_est_un_finding():
    verdict = _verdict_synthetique()
    verdict["lectures"][0]["citation"] = "phrase qui n'est pas dans le corps capture"

    constats = _constat(verdict, "citation absente")

    assert len(constats) == 1
    assert constats[0]["numero"] == verdict["lectures"][0]["numero"]
    # l'assertion porte sur le corps capture (tronque), pas sur l'issue entiere
    assert "tronque a 4000 caracteres" in constats[0]["motif"]
    assert origami_famille.verifier(verdict)["ok"] is False


def test_une_citation_trop_courte_est_un_finding():
    verdict = _verdict_synthetique()
    verdict["lectures"][0]["citation"] = "trop court"

    assert _constat(verdict, "citation trop courte")


def test_une_famille_inconnue_est_un_finding():
    verdict = _verdict_synthetique()
    verdict["lectures"][0]["famille"] = "Histoire"

    assert _constat(verdict, "famille inconnue")


def test_un_dossier_non_lu_est_un_finding():
    verdict = _verdict_synthetique()
    numero = verdict["lectures"].pop()["numero"]

    constats = _constat(verdict, "dossier non lu")

    assert [c["numero"] for c in constats] == [numero]
    assert origami_famille.verifier(verdict)["ok"] is False


def test_un_ordre_qui_ne_suit_pas_la_cle_est_un_finding():
    verdict = _verdict_synthetique()
    verdict["ordre"] = list(reversed(verdict["ordre"]))

    assert _constat(verdict, "l'ordre de lecture ne suit pas")


def test_comparer_publie_la_matrice_et_les_erreurs_sans_corriger():
    """La strate `Recherche` d'un dossier lu `Gouvernance` est un ecart publie."""
    cible = origami_pli1.ECHANTILLON["Recherche"][0][0]
    verdict = _verdict_synthetique(
        famille_fn=lambda numero, strate: "Gouvernance" if numero == cible
        else strate)

    comparaison = origami_famille.comparer(verdict)

    assert comparaison["total"] == 62
    assert comparaison["matrice_strate"]["Recherche"]["Gouvernance"] == 1
    assert comparaison["matrice_strate"]["Recherche"]["Recherche"] == 11
    assert comparaison["accords"]["strate"] == 61
    assert [l["numero"] for l in comparaison["erreurs_de_classement"]] == [cible]
    # le verdict n'est pas reecrit par la comparaison
    lue = [l for l in verdict["lectures"] if l["numero"] == cible][0]
    assert lue["famille"] == "Gouvernance"


def test_le_motif_du_titre_est_compare_a_la_famille_lue():
    """Un titre qui porte le motif `lean` est `Recherche` pour le motif."""
    mots = {"Portages": "portage rust", "Gouvernance": "garde de coordination",
            "Consolidation": "renommage", "Recherche": "preuve lean",
            "Creation": "nouvel ajout"}
    strates = origami_famille.strates()
    cible = origami_pli1.ECHANTILLON["Portages"][0][0]
    verdict = _verdict_synthetique(
        famille_fn=lambda numero, strate: "Gouvernance" if numero == cible
        else strate,
        titre_fn=lambda numero: "Preuve lean du dossier" if numero == cible
        else f"{mots[strates[numero]]} {numero}")

    comparaison = origami_famille.comparer(verdict)

    ligne = [l for l in comparaison["lignes"] if l["numero"] == cible][0]
    assert ligne["motif_titre"] == "Recherche"
    assert comparaison["matrice_titre"]["Recherche"]["Gouvernance"] == 1
    assert cible in [l["numero"] for l in comparaison["erreurs_du_motif"]]
    assert comparaison["accords"]["motif_du_titre"] == 61


def test_un_titre_sans_motif_est_hors_motif():
    verdict = _verdict_synthetique(
        famille_fn=lambda numero, strate: "Hors motif",
        titre_fn=lambda numero: "Un intitule sans marqueur du parent")

    comparaison = origami_famille.comparer(verdict)

    assert comparaison["matrice_titre"]["Hors motif"]["Hors motif"] == 62
    assert comparaison["accords"]["motif_du_titre"] == 62
    assert comparaison["accords"]["strate"] == 0
    assert comparaison["effectifs_famille"] == {"Hors motif": 62}


def test_la_seconde_lecture_compare_les_pilotes_et_les_desaccords():
    verdict = _verdict_synthetique()
    a, b = verdict["lectures"][0], verdict["lectures"][1]
    verdict["seconde_lecture"] = {
        "pilotes": [{"numero": a["numero"], "famille": a["famille"],
                     "citation": a["citation"], "justification": "ligne"},
                    {"numero": b["numero"], "famille": "Portages"
                     if b["famille"] != "Portages" else "Gouvernance",
                     "citation": b["citation"], "justification": "ligne"}],
        "desaccords": [],
    }

    seconde = origami_famille.comparer(verdict)["seconde_lecture"]

    assert seconde["pilotes"]["total"] == 2
    assert seconde["pilotes"]["accords"] == 1
    assert [d["numero"] for d in seconde["pilotes"]["divergences"]] == [b["numero"]]
    assert seconde["desaccords"]["total"] == 0


def test_les_findings_couvrent_la_seconde_lecture_et_les_arbitrages():
    verdict = _verdict_synthetique()
    numero = verdict["lectures"][0]["numero"]
    verdict["seconde_lecture"] = {
        "pilotes": [{"numero": numero, "famille": "Recherche",
                     "citation": "phrase assez longue, absente du corps capture",
                     "justification": "ligne"}],
        "desaccords": [{"numero": numero, "famille": "Inconnue",
                        "citation": verdict["lectures"][0]["citation"],
                        "justification": "ligne"}],
    }
    verdict["arbitrages"] = [{"numero": numero, "famille": "Gouvernance",
                              "citation": "autre phrase assez longue, absente elle aussi",
                              "motif": "x"}]

    motifs = [f["motif"] for f in origami_famille.verifier(verdict)["findings"]]

    assert any("seconde lecture (pilotes) : citation absente" in m for m in motifs)
    assert any("seconde lecture (desaccords) : famille inconnue" in m for m in motifs)
    assert any("arbitrage : citation absente" in m for m in motifs)


def test_une_seconde_lecture_au_contrat_plus_faible_est_un_finding():
    """Le contrat de citation est le meme a la seconde lecture : une citation
    presente de dix caracteres et une justification vide ne passent pas."""
    verdict = _verdict_synthetique()
    numero = verdict["lectures"][0]["numero"]
    corps = verdict["corpus"][str(numero)]["corps"]
    verdict["seconde_lecture"] = {
        "pilotes": [{"numero": numero, "famille": "Recherche",
                     "citation": corps[:10], "justification": ""}],
        "desaccords": [{"numero": numero, "famille": "Inconnue",
                        "citation": verdict["lectures"][0]["citation"],
                        "justification": ""}],
    }

    motifs = [f["motif"] for f in origami_famille.verifier(verdict)["findings"]]

    assert "seconde lecture (pilotes) : citation trop courte (10 caracteres)" in motifs
    assert "seconde lecture (pilotes) : justification vide" in motifs
    assert "seconde lecture (desaccords) : justification vide" in motifs
    assert origami_famille.verifier(verdict)["ok"] is False


def test_un_arbitrage_au_contrat_plus_faible_est_un_finding():
    """Un arbitrage porte le meme contrat : citation assez longue, motif dit."""
    verdict = _verdict_synthetique()
    lecture = verdict["lectures"][0]
    numero = lecture["numero"]
    # une divergence premiere / seconde lecture, pour que l'arbitrage soit recevable
    verdict["seconde_lecture"] = {
        "pilotes": [],
        "desaccords": [{"numero": numero,
                        "famille": "Portages" if lecture["famille"] != "Portages"
                        else "Gouvernance",
                        "citation": lecture["citation"], "justification": "ligne"}],
    }
    verdict["arbitrages"] = [{"numero": numero, "famille": "Gouvernance",
                              "citation": lecture["citation"][:12], "motif": "  "}]

    motifs = [f["motif"] for f in origami_famille.verifier(verdict)["findings"]]

    assert "arbitrage : citation trop courte (12 caracteres)" in motifs
    assert "arbitrage : justification vide" in motifs
    assert not [m for m in motifs if "hors divergence" in m]


def test_les_secondes_lectures_et_arbitrages_du_fichier_consigne_passent_le_contrat():
    """Le verdict commite satisfait la borne pour ses 35 lectures secondaires
    et ses 6 arbitrages : la borne ajoutee ne trouve rien a publier."""
    verdict = origami_famille.charger_verdict()

    motifs = [f["motif"] for f in origami_famille.verifier(verdict)["findings"]
              if "seconde lecture" in f.get("motif", "") or "arbitrage" in f.get("motif", "")]

    assert motifs == []


def test_les_limites_disent_ce_que_la_verification_n_etablit_pas():
    verdict = _verdict_synthetique()
    texte = "\n".join(origami_famille.limites(verdict, origami_famille.comparer(verdict)))

    assert "4000 caracteres" in texte
    assert "oracle" in texte
    assert "sha256" in texte
    assert "figee" in texte
    assert "pas des taux" in texte
    assert "Aucune seconde lecture des pilotes" in texte


def test_les_limites_signalent_les_arbitrages_poses():
    verdict = _verdict_synthetique()
    verdict["arbitrages"] = [{"numero": verdict["lectures"][0]["numero"],
                              "famille": "Portages", "citation": "x", "motif": "y"}]
    texte = "\n".join(origami_famille.limites(verdict, origami_famille.comparer(verdict)))

    assert "1 arbitrage(s) sont poses par la lane" in texte


def test_un_arbitrage_hors_divergence_est_un_finding():
    """Un arbitrage ne porte que sur un dossier ou les deux lectures divergent."""
    verdict = _verdict_synthetique()
    numero = verdict["lectures"][0]["numero"]
    verdict["arbitrages"] = [{"numero": numero, "famille": "Portages",
                              "citation": verdict["lectures"][0]["citation"],
                              "motif": "y"}]

    assert _constat(verdict, "arbitrage hors divergence")


def test_les_arbitrages_comparent_la_decision_a_la_strate_et_a_la_lecture():
    strates = origami_famille.strates()
    numero = origami_pli1.ECHANTILLON["Recherche"][0][0]
    verdict = _verdict_synthetique(
        famille_fn=lambda n, strate: "Gouvernance" if n == numero else strate)
    citation = [l for l in verdict["lectures"] if l["numero"] == numero][0]["citation"]
    verdict["arbitrages"] = [{"numero": numero, "famille": "Gouvernance",
                              "citation": citation, "motif": "y"}]

    arbitrages = origami_famille.comparer(verdict)["arbitrages"]

    assert arbitrages["total"] == 1
    assert arbitrages["accord_strate"] == 0
    assert arbitrages["accord_premiere_lecture"] == 1
    assert arbitrages["lignes"][0]["strate"] == strates[numero]


def test_un_corps_modifie_ne_rend_plus_la_meme_empreinte():
    """Le corpus commite est exactement ce que le lecteur a lu."""
    verdict = _verdict_synthetique()
    numero = verdict["lectures"][0]["numero"]
    entree = verdict["corpus"][str(numero)]
    entree["corps"] = entree["corps"] + " ajout posterieur"

    assert _constat(verdict, "empreinte du corps capture")


def test_le_fichier_consigne_est_valide():
    """Le verdict commite couvre les 62 dossiers, citations verbatim verifiees."""
    verdict = origami_famille.charger_verdict()

    controle = origami_famille.verifier(verdict)

    assert controle["ok"] is True, controle["findings"]
    assert controle["citations_verifiees"] == 62
    assert len(verdict["lectures"]) == 62
    assert verdict["meta"]["aveugle_empreinte"] == origami_famille.EMPREINTE_AVEUGLE


def test_le_rapport_du_fichier_consigne_porte_la_comparaison_complete():
    texte = json.dumps(origami_famille.rapport(origami_famille.charger_verdict()))
    rapport = json.loads(texte)

    assert rapport["comparaison"]["total"] == 62
    assert rapport["verification"]["ok"] is True
    assert rapport["limites"]


def test_le_module_se_lance_comme_script():
    racine = Path(__file__).resolve().parents[2]
    proces = subprocess.run(
        [sys.executable, "scripts/coordination/origami_famille.py", "--help"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=racine, timeout=120)
    assert proces.returncode == 0, proces.stderr
    assert "--verdict" in proces.stdout


def _lancer_cli(verdict: dict, tmp_path: Path) -> tuple[int, dict]:
    """Le module lance sur un verdict synthetique : (code de sortie, rapport)."""
    racine = Path(__file__).resolve().parents[2]
    chemin = tmp_path / "verdict.json"
    chemin.write_text(json.dumps(verdict, ensure_ascii=False), encoding="utf-8")
    sortie = tmp_path / "rapport.json"
    proces = subprocess.run(
        [sys.executable, "scripts/coordination/origami_famille.py",
         "--verdict", str(chemin), "--sortie", str(sortie)],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=racine, timeout=120, check=False)
    return proces.returncode, json.loads(sortie.read_text(encoding="utf-8"))


def test_le_cli_rend_zero_quand_les_controles_passent(tmp_path):
    code, rapport = _lancer_cli(_verdict_synthetique(), tmp_path)

    assert code == 0
    assert rapport["verification"]["ok"] is True


def test_le_cli_rend_un_code_non_nul_quand_un_controle_echoue(tmp_path):
    """Un consommateur shell qui ne lit pas le JSON voit l'echec au code de
    sortie : le rapport reste rendu."""
    verdict = _verdict_synthetique()
    verdict["lectures"][0]["famille"] = "Histoire"

    code, rapport = _lancer_cli(verdict, tmp_path)

    assert code == 1
    assert rapport["verification"]["ok"] is False
    assert rapport["verification"]["findings"]


def test_la_verification_ne_mute_pas_le_verdict():
    verdict = _verdict_synthetique()
    avant = copy.deepcopy(verdict)

    origami_famille.rapport(verdict)

    assert verdict == avant
