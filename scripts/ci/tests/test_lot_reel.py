"""Le lot reel (#25510) : ce qu'il teste, ce qu'il conclut, ce qu'il retient."""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import time
import types
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "coordination"))
import install_merge_ready_task as tache  # noqa: E402
import lot_reel  # noqa: E402
import lot_reel_selection  # noqa: E402
import lot_statut  # noqa: E402
import matrix_legs  # noqa: E402

WORKFLOW = Path(__file__).resolve().parents[3] / ".github" / "workflows" / "scripts-tests.yml"
LOURD = lot_reel.JOB_LOURD


def _jambe(nom: str, conclusion: str | None) -> dict:
    return {"name": nom, "conclusion": conclusion}


SAUTEE = [_jambe("PR gate", "success"), _jambe(LOURD, "skipped")]
JOUEE = [_jambe(f"{LOURD} ({i})", "success") for i in (1, 2, 3)]
ANNULEE = [_jambe("PR gate", "failure"), *JOUEE[:2], _jambe(f"{LOURD} (3)", "cancelled")]


# --- la suite lourde a la tete --------------------------------------------------------


@pytest.mark.parametrize("jambes, attendu", [
    (SAUTEE, "sautee"),
    (JOUEE, "verte"),
    ([_jambe("PR gate", "success")], "absente"),
    ([*JOUEE[:2], _jambe(f"{LOURD} (3)", "failure")], "autre"),
    ([*JOUEE[:2], _jambe(f"{LOURD} (3)", None)], "autre"),
    # Titre modifie apres coup : un saut s'ajoute, la suite a bien tourne.
    ([*JOUEE, _jambe(LOURD, "skipped")], "verte"),
    (ANNULEE, "interrompue"),
    ([*ANNULEE, _jambe(LOURD, "skipped")], "interrompue"),
    ([*JOUEE, _jambe("qc-mcp-lite suite (113)", "cancelled")], "interrompue"),
    # Morte par delai : non conclue pour le lot comme pour la porte (#33864).
    ([_jambe("PR gate", "failure"), _jambe(f"{LOURD} (1)", "timed_out")], "interrompue"),
    ([_jambe("PR gate", "failure"), _jambe(f"{LOURD} (1)", "stale")], "interrompue"),
    ([_jambe("PR gate", "failure"), _jambe(f"{LOURD} (1)", "startup_failure")], "interrompue"),
    # Une jambe rouge a mesure quelque chose, une jambe en file va conclure.
    ([*ANNULEE, _jambe(f"{LOURD} (1)", "failure"), _jambe(f"{LOURD} (4)", "failure")], "autre"),
    ([*ANNULEE, _jambe(f"{LOURD} (4)", None)], "autre"),
])
def test_etat_de_la_suite_lourde(jambes: list[dict], attendu: str) -> None:
    assert lot_reel.suite_lourde(jambes) == attendu


def _statut(etat: str, auteur: str | None = lot_reel.COORDINATEUR,
            contexte: str = lot_reel.CONTEXTE, description: str = "") -> str:
    """Une ligne de la liste des statuts, au format demande a `gh api`."""
    return json.dumps({"context": contexte, "state": etat, "description": description,
                       "auteur": auteur}) + "\n"


def _lecteur(jambes: list[dict], statut: str = "", code: int = 0, code_statut: int = 0):
    appels: list[str] = []

    def lire(cmd: list[str]) -> tuple[int, str]:
        appels.append(cmd[2])
        if "check-runs" in cmd[2]:
            return code, "\n".join(json.dumps(j) for j in jambes)
        return code_statut, statut
    return lire, appels


@pytest.mark.parametrize("statut, attendu", [
    ("", "lot:en-attente"), (_statut("pending"), "lot:en-attente"),
    (_statut("failure"), "lot:rouge"), (_statut("error"), "lot:rouge"),
    (_statut("success"), None),
    # Le plus recent d'abord : c'est lui qui fait foi.
    (_statut("failure") + _statut("success"), "lot:rouge"),
    (_statut("success") + _statut("failure"), None),
    # Seul le coordinateur juge un lot ; un autre compte ne l'efface pas non plus.
    (_statut("success", "quelquun"), "lot:en-attente"),
    (_statut("success", None), "lot:en-attente"),
    (_statut("failure", "quelquun") + _statut("success"), None),
    (_statut("success", contexte="autre controle"), "lot:en-attente"),
    ("pas du json", "lot:illisible"),
], ids=["aucun", "en-cours", "rouge", "erreur", "vert", "rouge-apres-vert", "vert-apres-rouge",
        "vert-d-un-autre", "vert-anonyme", "rouge-d-un-autre", "autre-contexte", "illisible"])
def test_une_suite_sautee_attend_son_lot(statut, attendu) -> None:
    lire, appels = _lecteur(SAUTEE, statut)
    assert lot_reel.porte_de_merge(lire, "abc") == attendu
    # Sans `per_page`, GitHub rend 30 statuts : celui du lot peut manquer.
    assert appels[1] == f"repos/{lot_reel.DEPOT}/commits/abc/statuses?per_page=100"


@pytest.mark.parametrize("jambes", [JOUEE, ANNULEE, [_jambe("PR gate", "success")]])
def test_une_suite_qui_a_tourne_ne_depend_pas_du_statut_du_lot(jambes) -> None:
    """Le statut n'est pas lu : illisible, il ne peut pas refuser cette PR."""
    lire, appels = _lecteur(jambes, code_statut=1)
    assert lot_reel.porte_de_merge(lire, "abc") is None and len(appels) == 1


@pytest.mark.parametrize("codes", [{"code": 1}, {"code_statut": 1}])
def test_une_lecture_impossible_ne_laisse_rien_passer(codes) -> None:
    lire, _ = _lecteur(SAUTEE, **codes)
    assert lot_reel.porte_de_merge(lire, "abc") == "lot:illisible"


@pytest.mark.parametrize("code, sortie, attendu", [
    (0, "true\n", True), (0, "", False), (0, "false\n", False), (1, "", None),
])
def test_l_interrupteur_distingue_absent_et_illisible(code, sortie, attendu) -> None:
    vues: list[list[str]] = []

    def lire(cmd: list[str]) -> tuple[int, str]:
        vues.append(cmd)
        return code, sortie
    assert lot_reel.interrupteur(lire) is attendu
    # Une liste coupee a sa premiere page rendrait la variable absente.
    assert "--paginate" in vues[0] and "vars." + lot_reel.INTERRUPTEUR in WORKFLOW.read_text("utf-8")


def test_les_noms_lus_sont_ceux_du_workflow() -> None:
    texte = WORKFLOW.read_text(encoding="utf-8")
    assert f"name: {LOURD}\n" in texte
    assert f"name: {lot_reel.ARTEFACT}\n" in texte
    assert texte.count("vars.CI_HEAVY_IN_LOT != 'true'") == 3


def test_les_jobs_du_lot_sont_ceux_que_la_variable_saute() -> None:
    jobs = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))["jobs"].values()
    sautes = {matrix_legs.base_leg_name(j["name"]) for j in jobs
              if "vars.CI_HEAVY_IN_LOT != 'true'" in str(j.get("if"))}
    assert sautes == matrix_legs.JOBS_DU_LOT


# --- choix des PRs --------------------------------------------------------------------


def _pr(numero: int, **ecarts) -> dict:
    pr = {
        "number": numero, "isDraft": False, "baseRefName": "main",
        "headRefOid": f"t{numero}", "mergeable": "MERGEABLE",
        "headRepository": {"nameWithOwner": lot_reel.DEPOT},
        "reviews": {"nodes": []},
        "commits": {"nodes": [{"commit": {"status": None}}]},
    }
    return {**pr, **ecarts}


def test_les_approuvees_passent_devant() -> None:
    voix = {"nodes": [{"commit": {"oid": "t3"}}]}
    perimee = {"nodes": [{"commit": {"oid": "vieux"}}]}
    prs = [_pr(1), _pr(2, reviews=perimee), _pr(3, reviews=voix)]
    assert [p["pr"] for p in lot_reel.eligibles(prs)] == [3, 1, 2]


def test_un_statut_d_un_autre_compte_ne_prive_pas_une_pr_de_lot() -> None:
    """`merge_ready` ne le croit pas : sans lot, cette PR n'aurait jamais de verdict."""
    ailleurs = {"nodes": [{"commit": {"status": {"context": {
        "state": "SUCCESS", "creator": {"login": "quelquun"}}}}}]}
    assert [p["pr"] for p in lot_reel.eligibles([_pr(1, commits=ailleurs)])] == [1]


@pytest.mark.parametrize("ecart", [
    {"isDraft": True},
    {"baseRefName": "feature/x"},
    {"mergeable": "CONFLICTING"},
    {"headRepository": {"nameWithOwner": "quelquun/CoursIA"}},
    {"headRepository": None},
    {"commits": {"nodes": [{"commit": {"status": {"context": {
        "state": "SUCCESS", "creator": {"login": lot_reel.COORDINATEUR}}}}}]}},
])
def test_les_prs_qui_n_entrent_pas_dans_un_lot(ecart: dict) -> None:
    """Le fork compte : sa branche partirait dans le depot, sur les machines locales."""
    assert lot_reel.eligibles([_pr(1, **ecart)]) == []


# --- la derniere revue decide (#34919) ------------------------------------------------


def _revue(oid: str, state: str, submitted_at: str) -> dict:
    """Une revue, avec son etat et son heure (les deux portent le verdict)."""
    return {"commit": {"oid": oid}, "state": state, "submittedAt": submitted_at}


def test_une_pr_refusee_sur_la_tete_courante_n_entrent_pas_dans_un_lot() -> None:
    """L'approbation posee AVANT le refus ne vaut plus rien (#34919)."""
    approuvee = {"nodes": [{"commit": {"oid": "t1"}}]}
    refus = {"nodes": [_revue("t1", "CHANGES_REQUESTED", "2026-12-31T02:00:00Z")]}
    assert lot_reel.eligibles([_pr(1, reviews=approuvee, refus=refus)]) == []


def test_un_refus_porte_sur_une_ancienne_tete_n_ecarte_pas_la_pr() -> None:
    """Une revue parle de la tete qu'elle a vue, pas de la tete courante."""
    refus = {"nodes": [_revue("vieux", "CHANGES_REQUESTED", "2026-12-31T02:00:00Z")]}
    prs = [_pr(1, refus=refus)]
    assert [p["pr"] for p in lot_reel.eligibles(prs)] == [1]


def test_une_approbation_postee_apres_un_refus_laisse_passer_la_pr() -> None:
    """La DERNIERE voix decide : une approbation plus recente redonne la PR."""
    voix = {"nodes": [_revue("t1", "CHANGES_REQUESTED", "2026-12-31T02:00:00Z"),
                      _revue("t1", "APPROVED", "2026-12-31T03:00:00Z")]}
    prs = [_pr(1, toutes=voix)]
    assert [p["pr"] for p in lot_reel.eligibles(prs)] == [1]


def test_une_revue_sans_etat_n_est_pas_un_refus() -> None:
    """Une revue qui ne dit rien du droit de fusionner n'en dit rien du lot."""
    voix = {"nodes": [{"commit": {"oid": "t1"}}]}
    prs = [_pr(1, toutes=voix)]
    assert [p["pr"] for p in lot_reel.eligibles(prs)] == [1]


def test_un_commentaire_apres_un_refus_ne_leve_pas_le_refus() -> None:
    """Seuls `APPROVED` et `CHANGES_REQUESTED` sont des verdicts (revue du 31/12).

    Un commentaire n'est pas un verdict : il ne parle pas du droit de
    fusionner, donc il n'efface pas le refus qui le precede.
    """
    voix = {"nodes": [_revue("t1", "CHANGES_REQUESTED", "2026-12-31T02:00:00Z"),
                      _revue("t1", "COMMENTED", "2026-12-31T04:00:00Z")]}
    prs = [_pr(1, toutes=voix)]
    assert lot_reel.eligibles(prs) == []


class Forge:
    """GitHub simule : note ce que l'organe y ecrit."""

    def __init__(self, prs=(), jambes=SAUTEE, run=None, rapport=None):
        self._prs, self._jambes, self._run, self._rapport = list(prs), jambes, run, rapport
        self.statuts: dict[str, bool] = {}
        self.descriptions: dict[str, str] = {}
        self.refus: str | None = None
        self.service: bool | None = True
        self.main_en_file = False
        self.panne_de_main: str | None = None
        self.commentaires: list[str] = []
        self.gestes: list[str] = []
        #: Le verdict jumelle rendu par PR (None = conforme).
        self.attestations: dict[int, str | None] = {}
        #: Les PRs dont l'attestation a ete demandee.
        self.attestations_consultes: list[int] = []
        #: Le verdict MT19937 rendu par PR (None = la PR ne rompt pas l'inventaire).
        self.mesures: dict[int, str | None] = {}
        #: Les PRs dont la mesure MT19937 a ete demandee.
        self.mesures_consultees: list[int] = []

    def attestation_twin(self, pr: dict) -> str | None:
        self.attestations_consultes.append(pr["pr"])
        return self.attestations.get(pr["pr"])

    def mesure_mt19937(self, pr: dict) -> str | None:
        self.mesures_consultees.append(pr["pr"])
        return self.mesures.get(pr["pr"])

    def en_service(self): return self.service
    def main_attend(self):
        if self.panne_de_main:
            raise RuntimeError(self.panne_de_main)
        return self.main_en_file
    def prs_ouvertes(self): return self._prs
    def jambes(self, tete): return self._jambes[tete] if isinstance(self._jambes, dict) else self._jambes
    def run_du_lot(self, branche): return self._run
    def attribution(self, run_id): return self._rapport

    def lancer(self, branche):
        self.gestes.append(f"lancer {branche}")
        if self.refus:
            raise RuntimeError(self.refus)

    def rejouer_porte(self, tete):
        self.gestes.append(f"porte {tete}")
        if tete == "t9":
            raise RuntimeError("refus")
        return True

    def gh(self, *args): self.gestes.append(" ".join(args[:2]))

    def statut(self, tete, vert, description, url):
        self.statuts[tete], self.descriptions[tete] = vert, description

    def api(self, chemin, *args, entree=None):
        self.gestes.append(chemin)
        if entree:
            self.commentaires.append(entree["body"])


def _etat(**ecarts) -> dict:
    return {"en_cours": None, "a_scinder": [], "dernier_depart": 0, **ecarts}


def test_le_lot_prend_les_seules_prs_sautees_et_se_borne(monkeypatch) -> None:
    monkeypatch.setattr(lot_reel, "TAILLE_MAX", 2)
    forge = Forge([_pr(n) for n in (1, 2, 3, 4)],
                  {"t1": JOUEE, "t2": SAUTEE, "t3": SAUTEE, "t4": SAUTEE})
    choisis, approuvees_hors_lot = lot_reel.choisir(forge, _etat(), [])
    assert [p["pr"] for p in choisis] == [2, 3]
    assert approuvees_hors_lot == 0


def test_le_lot_reprend_une_pr_aux_jambes_annulees() -> None:
    forge = Forge([_pr(1), _pr(2), _pr(3)], {"t1": JOUEE, "t2": ANNULEE, "t3": SAUTEE})
    choisis, approuvees_hors_lot = lot_reel.choisir(forge, _etat(), [])
    assert [p["pr"] for p in choisis] == [2, 3]
    assert approuvees_hors_lot == 0


# --- les PRs ecartees du lot (#34919) --------------------------------------------------


def test_un_lot_de_plus_de_vingt_cinq_prs_tient_dans_un_seul_lot() -> None:
    """Le plafond est a 80 : un lot de 96 PR a passe dans la limite du job."""
    assert lot_reel.TAILLE_MAX == 80
    forge = Forge([_pr(n) for n in range(1, 97)],
                  {f"t{n}": SAUTEE for n in range(1, 97)})
    choisis, _ = lot_reel.choisir(forge, _etat(), [])
    assert len(choisis) == 80


@pytest.mark.parametrize("chemin", [
    # Les sujets que la CI d'une PR seule ne joue pas : ils ne sont plus une
    # liste d'exclusion. Une PR qui les touche entre dans le lot -- c'est
    # l'arbre de fusion qui est mesure, et l'attribution nomme la coupable.
    "MyIA.AI.Notebooks/NLP/NLP-99-Nouveau-Python.ipynb",
    "MyIA.AI.Notebooks/IIT/IIT-99-Nouveau-Python.ipynb",
    "MyIA.AI.Notebooks/GameTheory/GT-99-CSharp.ipynb",
    "scripts/notebook_tools/mt19937_inventaire.py",
    "scripts/coordination/tapis_rapide.py",
])
def test_une_pr_qui_touche_un_sujet_jadis_exclu_entere_dans_le_lot(chemin: str) -> None:
    """Une PR ecartee n'a aucune sortie : 21 PRs n'auraient jamais ete mergees."""
    pr = _pr(1, files={"nodes": [{"path": chemin}]})
    forge = Forge([pr], {"t1": SAUTEE})
    etat = _etat()

    choisis, _ = lot_reel.choisir(forge, etat, [])

    assert [p["pr"] for p in choisis] == [1]
    assert etat["ecartees"] == {}


def test_une_pr_qui_ajoute_une_copie_non_declaree_est_ecartee() -> None:
    """La comparaison est une MESURE : le motif nomme le fichier fautif."""
    pr = _pr(1, files={"nodes": [{"path": "scripts/ci/Fantome.cs"}]})
    forge = Forge([pr], {"t1": SAUTEE})
    forge.mesures[1] = ("test-jamais-seul:scripts/notebook_tools/tests/"
                        "test_mt19937_confrontation.py : copie non declaree : "
                        "scripts/ci/Fantome.cs")
    etat = _etat()

    choisis, _ = lot_reel.choisir(forge, etat, [])

    assert choisis == []
    assert "copie non declaree" in etat["ecartees"]["1"]
    assert "Fantome.cs" in etat["ecartees"]["1"]
    assert forge.mesures_consultees == [1]


def test_une_pr_qui_porte_des_copies_conformes_entere_dans_le_lot() -> None:
    """La mesure passe : la PR entre, meme si elle touche un carnet CSharp."""
    pr = _pr(1, files={"nodes": [{"path": "MyIA.AI.Notebooks/Fantome-CSharp.ipynb"}]})
    forge = Forge([pr], {"t1": SAUTEE})
    forge.mesures[1] = None
    etat = _etat()

    choisis, _ = lot_reel.choisir(forge, etat, [])

    assert [p["pr"] for p in choisis] == [1]
    assert etat["ecartees"] == {}


def test_une_pr_qui_ne_touche_aucun_sujet_entere_dans_le_lot() -> None:
    pr = _pr(1, files={"nodes": [{"path": "scripts/ci/lot_reel.py"}]})
    forge = Forge([pr], {"t1": SAUTEE})
    etat = _etat()

    choisis, _ = lot_reel.choisir(forge, etat, [])

    assert [p["pr"] for p in choisis] == [1]
    assert etat["ecartees"] == {}


# --- la mesure MT19937, PR par PR (#34919) --------------------------------------------

CARNET_CSHARP = "MyIA.AI.Notebooks/Fantome-CSharp.ipynb"
COPIE_DECLAREE = "MyIA.AI.Notebooks/Declaree-CSharp.ipynb"


def _carnet(marqueur: bool, noyau: str = ".net-csharp") -> str:
    """Un carnet dont une cellule de code porte -- ou non -- la constante."""
    source = "var a = 1812433253u;" if marqueur else "var a = 1u;"
    return json.dumps({"metadata": {"kernelspec": {"name": noyau}},
                       "cells": [{"cell_type": "code", "source": [source]}]})


def test_une_copie_non_declaree_ajoutee_est_le_fichier_fautif() -> None:
    entrees = [{"chemin": CARNET_CSHARP, "statut": "added", "texte": _carnet(True)}]
    fautif = lot_reel_selection.fautif_mt19937(entrees, frozenset({COPIE_DECLAREE}))
    assert fautif == (CARNET_CSHARP, "copie non declaree")


def test_une_copie_declaree_retiree_est_le_fichier_fautif() -> None:
    entrees = [{"chemin": COPIE_DECLAREE, "statut": "removed", "texte": ""}]
    fautif = lot_reel_selection.fautif_mt19937(entrees, frozenset({COPIE_DECLAREE}))
    assert fautif == (COPIE_DECLAREE, "copie declaree retiree")


def test_une_copie_declaree_sans_son_marqueur_est_le_fichier_fautif() -> None:
    entrees = [{"chemin": COPIE_DECLAREE, "statut": "modified", "texte": _carnet(False)}]
    fautif = lot_reel_selection.fautif_mt19937(entrees, frozenset({COPIE_DECLAREE}))
    assert fautif == (COPIE_DECLAREE, "copie declaree sans son marqueur")


def test_une_copie_declaree_intacte_n_est_pas_fautive() -> None:
    entrees = [{"chemin": COPIE_DECLAREE, "statut": "modified", "texte": _carnet(True)}]
    assert lot_reel_selection.fautif_mt19937(entrees, frozenset({COPIE_DECLAREE})) is None


def test_un_carnet_qui_n_est_pas_csharp_ne_porte_pas_de_copie() -> None:
    """L'inventaire ne compte que les carnets `.net-csharp`."""
    entrees = [{"chemin": CARNET_CSHARP, "statut": "added",
                "texte": _carnet(True, noyau="python3")}]
    assert lot_reel_selection.fautif_mt19937(entrees, frozenset()) is None


def test_un_fichier_sans_la_constante_ne_porte_pas_de_copie() -> None:
    entrees = [{"chemin": "scripts/ci/Fantome.cs", "statut": "added", "texte": "var a = 1u;"}]
    assert lot_reel_selection.fautif_mt19937(entrees, frozenset()) is None


def test_la_constante_dans_un_markdown_ne_porte_pas_de_copie() -> None:
    """Seules les cellules de code comptent."""
    texte = json.dumps({"metadata": {"kernelspec": {"name": ".net-csharp"}},
                        "cells": [{"cell_type": "markdown", "source": ["1812433253"]}]})
    entrees = [{"chemin": CARNET_CSHARP, "statut": "added", "texte": texte}]
    assert lot_reel_selection.fautif_mt19937(entrees, frozenset()) is None


#: Le cas #36022 : une PR qui ajoute une copie ET la declare dans la meme PR.
COPIE_AJOUTEE = "MyIA.AI.Notebooks/IIT/ICT-12b-ModeleLePlusSimple-MDL-CSharp.ipynb"


def _inventaire_avec(noms: list[str]) -> str:
    """Le source de l'inventaire tel qu'une PR l'ecrit : les noms y figurent."""
    lignes = [f'    Copie("ICT{nombre}", "MyIA.AI.Notebooks/IIT/{nom}", '
              f'(), "cpython", "GenrandUint32"),'
              for nombre, nom in enumerate(noms)]
    return "COPIES = (\n" + "\n".join(lignes) + "\n)\n"


class ForgeInventaire(lot_reel.Forge):
    """Le Forge reel, sans GitHub : seules les lectures de fichiers sont simulees.

    L'inventaire des copies, lui, est le vrai : la mesure se joue sur les
    copies que le depot declare reellement.
    """

    def __init__(self, fichiers, contenus):
        self.fichiers = fichiers
        self.contenus = contenus

    def fichiers_de(self, numero):
        return self.fichiers

    def contenu_a(self, chemin, tete):
        return (chemin in self.contenus, self.contenus.get(chemin, ""))


def _pr_qui_ajoute_une_copie(copie: str, inventaire: str) -> tuple[dict, ForgeInventaire]:
    """Une PR qui ajoute une copie et touche l'inventaire."""
    fichiers = [{"chemin": copie, "statut": "added", "precedent": ""},
                {"chemin": lot_reel_selection.INVENTAIRE_MT19937,
                 "statut": "modified", "precedent": ""}]
    contenus = {copie: _carnet(True),
                lot_reel_selection.INVENTAIRE_MT19937: inventaire}
    pr = {"pr": 36022, "tete": "tete",
          "fichiers": [f["chemin"] for f in fichiers]}
    return pr, ForgeInventaire(fichiers, contenus)


def test_une_copie_ajoutee_et_declaree_dans_la_meme_pr_est_retenue() -> None:
    """L'inventaire du robot est lu sur `main` : sans la lecture de
    l'inventaire a la tete de la PR, la copie serait mesuree « non declaree »
    et la PR n'entrerait jamais dans un lot automatique."""
    pr, forge = _pr_qui_ajoute_une_copie(
        COPIE_AJOUTEE, _inventaire_avec([Path(COPIE_AJOUTEE).name]))
    assert forge.mesure_mt19937(pr) is None


def test_une_copie_ajoutee_sans_declaration_dans_la_meme_pr_est_le_fichier_fautif() -> None:
    """Le contraire : la meme PR, dont l'inventaire ne declare pas la copie."""
    pr, forge = _pr_qui_ajoute_une_copie(
        COPIE_AJOUTEE,
        _inventaire_avec(["ICT-03-SelfSortingMorphogenesis-CSharp.ipynb"]))
    mesure = forge.mesure_mt19937(pr)
    assert mesure is not None
    assert "copie non declaree" in mesure
    assert COPIE_AJOUTEE in mesure


def test_une_copie_retiree_avec_sa_declaration_dans_la_meme_pr_n_est_pas_fautive() -> None:
    """Le retrait d'une copie et de sa declaration est coherent : l'arbre de
    fusion porte les deux, la copie n'y est plus declaree."""
    copie = lot_reel.Forge._inventaire_mt19937().COPIES[0].carnet
    fichiers = [{"chemin": copie, "statut": "removed", "precedent": ""},
                {"chemin": lot_reel_selection.INVENTAIRE_MT19937,
                 "statut": "modified", "precedent": ""}]
    contenus = {lot_reel_selection.INVENTAIRE_MT19937:
                _inventaire_avec(["ICT-03-SelfSortingMorphogenesis-CSharp.ipynb"])}
    pr = {"pr": 36023, "tete": "tete",
          "fichiers": [f["chemin"] for f in fichiers]}
    forge = ForgeInventaire(fichiers, contenus)
    assert forge.mesure_mt19937(pr) is None


def test_une_attestation_jumelle_perimee_ecarte_la_pr_du_lot() -> None:
    """Le verdict n'est publie sur GitHub par personne : il se calcule ici."""
    pr = _pr(1, files={"nodes": [
        {"path": "scripts/notebook_tools/twin_pairs.d/ict-35-pilot.yaml"}]})
    forge = Forge([pr], {"t1": SAUTEE})
    forge.attestations[1] = "twin-attestation-mismatch:le blob atteste n'est pas dans l'arbre"
    etat = _etat()

    choisis, _ = lot_reel.choisir(forge, etat, [])

    assert choisis == []
    assert etat["ecartees"]["1"].startswith("twin-attestation-mismatch")
    assert forge.attestations_consultes == [1]


def test_une_attestation_conforme_laisse_la_pr_dans_le_lot() -> None:
    pr = _pr(1, files={"nodes": [
        {"path": "scripts/notebook_tools/twin_pairs.d/ict-35-pilot.yaml"}]})
    forge = Forge([pr], {"t1": SAUTEE})
    forge.attestations[1] = None
    etat = _etat()

    choisis, _ = lot_reel.choisir(forge, etat, [])

    assert [p["pr"] for p in choisis] == [1]
    assert etat["ecartees"] == {}


def test_le_verdict_jumelle_ne_se_demande_pour_une_pr_hors_registre() -> None:
    """Hors du registre, la mesure ne couterait qu'un fetch pour rien."""
    pr = _pr(1, files={"nodes": [{"path": "scripts/ci/lot_reel.py"}]})
    forge = Forge([pr], {"t1": SAUTEE})

    lot_reel.choisir(forge, _etat(), [])

    assert forge.attestations_consultes == []


def test_un_lot_demande_pr_par_pr_ignore_les_ecartements() -> None:
    """`--pr` est une decision de l'operateur : elle passe devant les regles."""
    pr = _pr(1, files={"nodes": [{"path": "MyIA.AI.Notebooks/NLP/NLP-99-Python.ipynb"}]})
    forge = Forge([pr], {"t1": SAUTEE})
    etat = _etat()

    choisis, _ = lot_reel.choisir(forge, etat, [1])

    assert [p["pr"] for p in choisis] == [1]
    assert etat["ecartees"] == {}


def test_une_moitie_en_attente_part_avant_le_reste() -> None:
    etat = _etat(a_scinder=[[9], [2, 3]])
    forge = Forge([_pr(1), _pr(2), _pr(3)])
    choisis, approuvees_hors_lot = lot_reel.choisir(forge, etat, [])
    assert [p["pr"] for p in choisis] == [2, 3]
    assert approuvees_hors_lot == 0
    assert etat["a_scinder"] == []


def test_une_moitie_est_completee_avec_les_approuvees_a_juger() -> None:
    # Assez de PRs pour depasser le plafond (80) : la moitie se complete
    # jusqu'a lui, et le reste reste hors lot.
    approuvees = [
        _pr(n, reviews={"nodes": [{"commit": {"oid": f"t{n}"}}]})
        for n in range(2, 92)
    ]
    prs = [_pr(1), *approuvees]
    forge = Forge(prs, {f"t{n}": SAUTEE for n in range(1, 92)})
    choisis, approuvees_hors_lot = lot_reel.choisir(
        forge, _etat(a_scinder=[{"prs": [1], "origine": "sans_execution"}]), []
    )

    assert len(choisis) == lot_reel.TAILLE_MAX
    assert 1 in [pr["pr"] for pr in choisis]
    assert sum(pr["approuvee"] for pr in choisis) == lot_reel.TAILLE_MAX - 1
    assert approuvees_hors_lot == 11


def test_une_moitie_de_dichotomie_ne_puise_pas_dans_le_reste() -> None:
    forge = Forge([_pr(n) for n in range(1, 5)],
                  {f"t{n}": SAUTEE for n in range(1, 5)})
    etat = _etat(a_scinder=[{"prs": [1, 2], "origine": "dichotomie"}])

    choisis, _ = lot_reel.choisir(forge, etat, [])

    assert [pr["pr"] for pr in choisis] == [1, 2]


def test_moitie_de_dichotomie_singleton_reste_isolee() -> None:
    approuvees = [
        _pr(n, reviews={"nodes": [{"commit": {"oid": f"t{n}"}}]})
        for n in range(2, 5)
    ]
    forge = Forge(
        [_pr(1), *approuvees],
        {f"t{n}": SAUTEE for n in range(1, 5)},
    )
    etat = _etat(a_scinder=[{"prs": [1, 99], "origine": "dichotomie"}])

    choisis, approuvees_hors_lot = lot_reel.choisir(forge, etat, [])

    assert [pr["pr"] for pr in choisis] == [1]
    assert approuvees_hors_lot == 3


def test_une_panne_non_attribuee_finit_par_isoler_la_pr_fautive() -> None:
    for nombre_prs in (8, 25, 40):
        forge = Forge(
            [_pr(n) for n in range(1, nombre_prs + 1)],
            {f"t{n}": SAUTEE for n in range(1, nombre_prs + 1)},
        )
        etat = _etat()
        lot_initial = list(range(1, min(nombre_prs, lot_reel.TAILLE_MAX) + 1))
        dernier_lot = lot_initial

        for _ in range(nombre_prs * 2):
            choisis, _ = lot_reel.choisir(forge, etat, [])
            numeros = [pr["pr"] for pr in choisis]
            assert numeros, f"la recherche s'est arretee avant d'isoler PR 3 ({nombre_prs})"
            dernier_lot = numeros
            run = _run("failure", 2) if 3 in numeros else _run("success")
            suite = lot_reel.decider(_lot(*numeros), run, None)
            if suite["scinder"]:
                etat["a_scinder"] = suite["scinder"] + etat["a_scinder"]
            if suite["verts"]:
                for numero in suite["verts"]:
                    forge._jambes[f"t{numero}"] = JOUEE
            if suite["sans_verdict"]:
                assert numeros == [3]
                break
        else:
            pytest.fail(f"PR 3 pas isolee apres dichotomie pour {nombre_prs} PRs")

        assert dernier_lot == [3]


def test_suite_absente_ne_retient_pas_une_moitie() -> None:
    forge = Forge([_pr(1), _pr(2)], {"t1": [_jambe("PR gate", "success")], "t2": SAUTEE})
    choisis, approuvees_hors_lot = lot_reel.choisir(
        forge, _etat(a_scinder=[[1]]), []
    )

    assert [pr["pr"] for pr in choisis] == [2]
    assert approuvees_hors_lot == 0


# --- le verdict -------------------------------------------------------------------------


def _lot(*numeros: int) -> dict:
    return {"branche": "lot/x", "depart": time.time(),
            "prs": [{"pr": n, "tete": f"t{n}", "commit": f"c{n}"} for n in numeros]}


def _run(conclusion: str, essai: int = 1) -> dict:
    return {"id": 7, "status": "completed", "conclusion": conclusion,
            "run_attempt": essai, "html_url": "https://exemple/run/7"}


def test_un_lot_rouge_sans_coupable_est_relance_puis_coupe() -> None:
    muet = {"verdict": "non-attribue", "inexpliques": ["t"], "coupables": {}}
    assert lot_reel.decider(_lot(1, 2, 3), _run("failure"), muet)["relancer"]
    suite = lot_reel.decider(_lot(1, 2, 3), _run("failure", 2), muet)
    assert suite["scinder"] == [
        {"prs": [1], "origine": "dichotomie"},
        {"prs": [2, 3], "origine": "dichotomie"},
    ]
    assert suite["verts"] == [] and suite["rouges"] == {}


def test_une_pr_seule_et_rouge_deux_fois_est_la_coupable() -> None:
    nomme = {"verdict": "non-attribue", "inexpliques": ["t"], "coupables": {}}
    suite = lot_reel.decider(_lot(5), _run("failure", 2), nomme)
    assert suite["rouges"] == {5: ["t"]} and suite["sans_verdict"] == {}


def test_le_cas_reel_25_prs_avec_trois_coupables_et_une_interaction() -> None:
    """#35946, run 52711850774 : trois coupables nommes, un echec d'interaction
    restant inexplique. Le verdict `non-attribue` ne doit plus faire taire les
    coupables : rouges des le premier essai, le reste coupe en deux."""
    numeros = [35651, 35653, 35661, 35662, 35664, 35665, 35666, 35668, 35669, 35670,
               35671, 35672, 35673, 35679, 35680, 35684, 35687, 35689, 35692, 35696,
               35713, 35715, 35716, 35719, 35723]
    rapport = {
        "verdict": "non-attribue",
        "coupables": {
            "35670": ["test_a", "test_b", "test_c"],
            "35719": ["test_d"],
            "35723": ["test_e", "test_f"],
        },
        "inexpliques": ["test_audit_shas_exist_in_file_history"],
        "dependantes": [],
    }
    suite = lot_reel.decider(_lot(*numeros), _run("failure"), rapport)
    assert suite["rouges"] == {
        35670: ["test_a", "test_b", "test_c"],
        35719: ["test_d"],
        35723: ["test_e", "test_f"],
    }
    assert suite["relancer"] is False and suite["verts"] == []
    assert sorted(n for moitie in suite["scinder"] for n in moitie["prs"]) == sorted(
        n for n in numeros if n not in (35670, 35719, 35723))
    assert len(suite["scinder"]) == 2


def test_une_attribution_partielle_garde_les_dependantes_dans_les_moitie() -> None:
    """Les PRs non constructibles ne sont ni accusees ni verdies : elles
    rejoignent les moities a rejouer, pas le silence."""
    rapport = {"verdict": "non-attribue", "inexpliques": ["t"],
               "coupables": {"2": ["x"]}, "dependantes": [4]}
    suite = lot_reel.decider(_lot(1, 2, 3, 4, 5), _run("failure", 2), rapport)
    assert suite["rouges"] == {2: ["x"]} and suite["relancer"] is False
    assert sorted(n for moitie in suite["scinder"] for n in moitie["prs"]) == [1, 3, 4, 5]


def test_une_paire_d_interaction_connue_est_separee_dans_les_moitie() -> None:
    """Deux PRs vertes seules et rouges ensemble : la coupe doit les mettre
    dans des moities differentes, sans quoi l'interaction n'est jamais isolee."""
    rapport = {
        "verdict": "non-attribue",
        "inexpliques": ["test_audit_shas_exist_in_file_history"],
        "coupables": {"35670": ["test_a"], "35723": ["test_b"]},
        "mesures": [
            {"prs": [], "rouges": []},
            {"prs": [35673], "rouges": []},
            {"prs": [35679], "rouges": []},
            {"prs": [35673, 35679], "rouges": ["test_audit_shas_exist_in_file_history"]},
        ],
    }
    suite = lot_reel.decider(_lot(35670, 35673, 35679, 35723), _run("failure"), rapport)
    assert suite["rouges"] == {35670: ["test_a"], 35723: ["test_b"]}
    assert [m["prs"] for m in suite["scinder"]] == [[35673], [35679]]


def test_sans_paire_connue_le_reste_est_coupe_en_deux() -> None:
    """Interaction pas encore mesuree : dichotomie ordinaire sur le reste,
    coupables exclus, aucune relance."""
    rapport = {"verdict": "non-attribue", "inexpliques": ["t"], "coupables": {"1": ["x"]}}
    suite = lot_reel.decider(_lot(1, 2, 3, 4), _run("failure"), rapport)
    assert suite["rouges"] == {1: ["x"]} and suite["relancer"] is False
    assert sorted(n for moitie in suite["scinder"] for n in moitie["prs"]) == [2, 3, 4]
    assert len(suite["scinder"]) == 2


def test_une_attribution_partielle_ne_verdit_pas_les_prs_restantes() -> None:
    """Tant que l'attribution n'est pas complete, les PRs non nominees ne sont
    ni vertes ni rouges : elles sont rejouees en moitie."""
    rapport = {"verdict": "non-attribue", "inexpliques": ["t"], "coupables": {"1": ["x"]}}
    suite = lot_reel.decider(_lot(1, 2, 3), _run("failure", 2), rapport)
    assert suite["verts"] == [] and suite["rouges"] == {1: ["x"]}
    assert sorted(n for moitie in suite["scinder"] for n in moitie["prs"]) == [2, 3]


def test_une_coupable_hors_lot_ou_sans_test_ne_rougit_pas() -> None:
    """Une cle du rapport hors du lot, ou une liste de tests vide, ne pose
    aucun verdict : le lot repasse par relance puis dichotomie."""
    rapport = {"verdict": "non-attribue", "inexpliques": ["t"],
               "coupables": {"99": ["x"], "1": []}}
    assert lot_reel.decider(_lot(1, 2), _run("failure"), rapport)["relancer"] is True
    suite = lot_reel.decider(_lot(1, 2), _run("failure", 2), rapport)
    assert suite["rouges"] == {}
    assert sorted(n for moitie in suite["scinder"] for n in moitie["prs"]) == [1, 2]


@pytest.mark.parametrize("rapport, motif", [
    ({"verdict": "non-attribue", "motif": "2 jambe(s) sur 3", "coupables": {}}, "2 jambe(s) sur 3"),
    (None, "voir le run"),  # le job de recherche n'a rien publie
])
def test_une_panne_sans_test_nomme_n_accuse_pas_la_pr(poste, rapport, motif) -> None:
    forge = Forge(run=_run("failure", 2), rapport=rapport)
    poste(forge, _etat(en_cours=_lot(5), dernier_depart=time.time()))
    dit = lot_reel.tour()
    # Aucun statut : ni verte, personne ne l'a testee, ni rouge, `PR gate` l'accuserait.
    assert forge.statuts == {} and "rouges aucune, sans verdict [5]" in dit
    (texte,) = forge.commentaires
    assert motif in texte and "Aucun test en echec n'est nomme" in texte
    assert "fait echouer" not in texte and "passent sur `main`" not in texte


def test_une_tete_sans_verdict_ne_repart_pas_toute_seule(poste) -> None:
    poste(Forge(run=_run("failure", 2)), _etat(en_cours=_lot(5), dernier_depart=time.time()))
    lot_reel.tour()
    etat = lot_reel.lire_etat()
    ouvertes = Forge([_pr(5), _pr(6)])
    choisis, _ = lot_reel.choisir(ouvertes, etat, [])
    assert [p["pr"] for p in choisis] == [6]
    choisis, _ = lot_reel.choisir(ouvertes, etat, [5])
    assert [p["pr"] for p in choisis] == [5]
    # Un push la remet en jeu, et sa marque s'efface.
    poussee = Forge([_pr(5, headRefOid="neuve")])
    choisis, _ = lot_reel.choisir(poussee, etat, [])
    assert [p["pr"] for p in choisis] == [5]
    assert etat["sans_verdict"] == {}


def test_un_nom_de_test_ne_casse_pas_la_mise_en_forme() -> None:
    assert "- `test_a[x'y]`\n" in lot_reel.commentaire("t1", ["test_a[x`y]"], "url")


def test_un_rouge_de_main_se_lit_sur_les_prs_vertes(poste) -> None:
    rapport = {"verdict": "attribue", "coupables": {}, "rouges_sur_main": ["a", "b"]}
    forge = Forge(run=_run("failure"), rapport=rapport)
    poste(forge, _etat(en_cours=_lot(1, 2), dernier_depart=time.time()))
    lot_reel.tour()
    assert forge.statuts == {"t1": True, "t2": True} and forge.commentaires == []
    assert forge.descriptions["t1"].endswith("run rouge : 2 echec(s) deja sur main")
    assert lot_statut.description_verte(2, None) == "verte dans un lot de 2 PRs"


@pytest.fixture()
def poste(tmp_path, monkeypatch):
    """L'organe sans git ni disque partage."""
    monkeypatch.setattr(lot_reel, "ETAT", tmp_path / "etat.json")
    branches: list[str] = []
    monkeypatch.setattr(lot_reel, "supprimer_branche", branches.append)

    def brancher(forge: Forge, etat: dict) -> list[str]:
        monkeypatch.setattr(lot_reel, "Forge", lambda: forge)
        lot_reel.ecrire_etat(etat)
        return branches
    return brancher


def test_le_journal_nomme_les_approuvees_hors_lot(poste, monkeypatch) -> None:
    forge = Forge()
    poste(forge, _etat())
    monkeypatch.setattr(lot_reel, "choisir", lambda *args: ([_pr(1)], 3))
    monkeypatch.setattr(lot_reel, "partir", lambda *args: "lot/x parti avec 1 PR")

    dit = lot_reel.tour(maintenant=True)

    assert "3 PR approuvee(s) restent hors du lot" in dit


def test_un_lot_vert_verdit_toutes_ses_tetes(poste) -> None:
    forge = Forge(run=_run("success"))
    branches = poste(forge, _etat(en_cours=_lot(1, 2), dernier_depart=time.time()))
    lot_reel.tour()
    assert forge.statuts == {"t1": True, "t2": True} and forge.commentaires == []
    assert branches == ["lot/x"] and lot_reel.lire_etat()["en_cours"] is None


def test_la_porte_des_seules_prs_interrompues_et_vertes_est_rejouee(poste, capsys) -> None:
    rapport = {"verdict": "attribue", "coupables": {"2": ["t"]}}
    forge = Forge(run=_run("failure"), rapport=rapport,
                  jambes={"t1": ANNULEE, "t2": ANNULEE, "t3": SAUTEE, "t9": ANNULEE})
    poste(forge, _etat(en_cours=_lot(1, 2, 3, 9), dernier_depart=time.time()))
    dit = lot_reel.tour()
    assert [g for g in forge.gestes if g.startswith("porte")] == ["porte t1", "porte t9"]
    # Un refus de relance ne defait pas les verdicts.
    assert forge.statuts == {"t1": True, "t2": False, "t3": True, "t9": True}
    assert "1 porte(s) relancee(s)" in dit and "refus" in capsys.readouterr().out


@pytest.mark.parametrize("runs, relance", [
    ([], None),
    ([("success", "completed")], None),
    ([(None, "in_progress")], None),
    ([("failure", "completed")], 0),
    # Le plus recent decide : une porte annulee apres une verte se rejoue.
    ([("success", "completed"), ("cancelled", "completed")], 1),
])
def test_quelle_porte_se_rejoue(runs, relance) -> None:
    appels: list[str] = []

    def api(chemin, *args, entree=None):
        appels.append(chemin)
        return {"workflow_runs": [
            {"id": i, "conclusion": c, "status": s, "created_at": f"2026-12-22T0{i}:00:00Z"}
            for i, (c, s) in enumerate(runs)]}
    forge = lot_reel.Forge.__new__(lot_reel.Forge)
    forge.api = api
    assert forge.rejouer_porte("abc") is (relance is not None)
    assert appels[1:] == ([] if relance is None else [f"actions/runs/{relance}/rerun"])


def test_un_lot_rouge_nomme_la_coupable_et_verdit_les_autres(poste) -> None:
    rapport = {"verdict": "attribue", "coupables": {"2": ["scripts/tests/test_a.py::test_b"]}}
    forge = Forge(run=_run("failure"), rapport=rapport)
    poste(forge, _etat(en_cours=_lot(1, 2, 3), dernier_depart=time.time()))
    lot_reel.tour()
    assert forge.statuts == {"t1": True, "t2": False, "t3": True}
    assert len(forge.commentaires) == 1 and "issues/2/comments" in forge.gestes
    assert forge.commentaires[0].startswith("[ACTION]")
    assert "scripts/tests/test_a.py::test_b" in forge.commentaires[0]


def test_une_relance_garde_le_lot_en_cours(poste) -> None:
    forge = Forge(run=_run("failure"), rapport={"verdict": "non-attribue", "coupables": {}})
    branches = poste(forge, _etat(en_cours=_lot(1, 2), dernier_depart=time.time()))
    lot_reel.tour()
    assert forge.gestes == ["run rerun"] and forge.statuts == {} and branches == []
    assert lot_reel.lire_etat()["en_cours"]["branche"] == "lot/x"


@pytest.mark.parametrize("conclusion", ["cancelled", "timed_out", "skipped", None])
def test_un_lot_annule_ne_verdit_aucune_pr(poste, conclusion) -> None:
    """#33864 : seul un run `success` verdit. Un lot annule se relance, puis se coupe."""
    forge = Forge(run=_run(conclusion), rapport={"verdict": "non-attribue", "coupables": {}})
    branches = poste(forge, _etat(en_cours=_lot(1, 2), dernier_depart=time.time()))
    assert "rouge sans coupable nomme, relance" in lot_reel.tour()
    assert forge.statuts == {} and forge.commentaires == [] and branches == []
    forge._run = _run(conclusion, 2)
    assert "2 moitie(s) a rejouer" in lot_reel.tour()
    assert forge.statuts == {} and forge.commentaires == [] and branches == ["lot/x"]
    assert lot_reel.lire_etat()["a_scinder"] == [
        {"prs": [1], "origine": "dichotomie"},
        {"prs": [2], "origine": "dichotomie"},
    ]


def test_une_relance_repart_avec_un_delai_entier(poste) -> None:
    """Sans quoi un lot relance tard est abandonne avant d'avoir eu une place."""
    vieux = {**_lot(1), "depart": time.time() - lot_reel.ABANDON_S + 60}
    forge = Forge(run=_run("failure"), rapport={"verdict": "non-attribue", "coupables": {}})
    poste(forge, _etat(en_cours=vieux, dernier_depart=time.time()))
    lot_reel.tour()
    assert time.time() - lot_reel.lire_etat()["en_cours"]["depart"] < 60


def test_les_poussees_du_lot_sautent_le_balayage_lfs(tmp_path, monkeypatch) -> None:
    """Un vrai `git push` : le crochet du depot voit la variable, au depart comme au retrait."""
    distant, depot = tmp_path / "distant.git", tmp_path / "depot"
    lot_reel.lot_arbre.git(tmp_path, "init", "-q", "--bare", str(distant))
    lot_reel.lot_arbre.git(tmp_path, "init", "-q", "-b", "main", str(depot))
    lot_reel.lot_arbre.git(depot, "commit", "-q", "--allow-empty", "-m", "depart")
    lot_reel.lot_arbre.git(depot, "remote", "add", "origin", str(distant))
    crochet = depot / ".git" / "hooks" / "pre-push"
    crochet.write_text('#!/bin/sh\n[ "$GIT_LFS_SKIP_PUSH" = "1" ]\n', encoding="utf-8", newline="\n")
    crochet.chmod(0o755)
    monkeypatch.delenv("GIT_LFS_SKIP_PUSH", raising=False)
    monkeypatch.setattr(lot_reel, "RACINE", depot)

    def branches() -> str:
        return lot_reel.lot_arbre.git(distant, "branch", "--list", "lot/*")[1].strip()

    lot_reel.pousser("HEAD:refs/heads/lot/x")
    assert branches() == "lot/x"
    lot_reel.supprimer_branche("lot/x")
    assert branches() == ""
    with pytest.raises(RuntimeError):  # temoin : sans la variable, ce crochet refuse
        lot_reel.lot_arbre.git(depot, "push", "--quiet", "origin", "HEAD:refs/heads/lot/y")


def test_un_lot_muet_est_abandonne_au_bout_du_delai(poste) -> None:
    vieux = {**_lot(1), "depart": time.time() - lot_reel.ABANDON_S - 1}
    forge = Forge(run={**_run(""), "status": "in_progress"})
    branches = poste(forge, _etat(en_cours=vieux, dernier_depart=time.time()))
    lot_reel.tour()
    assert "actions/runs/7/cancel" in forge.gestes and branches == ["lot/x"]
    assert lot_reel.lire_etat()["en_cours"] is None and forge.statuts == {}


@pytest.fixture()
def depart(monkeypatch):
    """Un lot se construit et se pousse sans git ; rend les branches poussees."""
    poussees: list[str] = []
    monkeypatch.setattr(lot_reel.lot_arbre, "git", lambda *a, **k: (0, "base"))
    monkeypatch.setattr(lot_reel.lot_arbre, "construire_lot", lambda _r, base, prs: {
        "base": base, "bout": "bout", "conflits": [],
        "prs": [{"pr": n, "tete": t, "commit": f"c{n}"} for n, t in prs]})
    monkeypatch.setattr(lot_reel, "pousser", lambda ref, **k: poussees.append(ref.split("heads/")[1]))
    return poussees


def test_un_lancement_refuse_libere_la_place(poste, depart) -> None:
    """#33729 : l'etat gardait un lot sans execution, et `merge_ready` attendait 6 h."""
    forge = Forge([_pr(1), _pr(2), _pr(3)])
    branches = poste(forge, _etat(a_scinder=[[2, 3]]))
    forge.refus = "HTTP 502"
    with pytest.raises(RuntimeError, match="lancement refuse, place liberee : HTTP 502"):
        lot_reel.tour()
    assert lot_reel.lire_etat()["en_cours"] is None and branches == depart
    # Les memes PRs repartent au tour suivant, sans attendre l'intervalle.
    forge.refus = None
    assert "[2, 3, 1]" in lot_reel.tour() and len(depart) == 2
    assert [p["pr"] for p in lot_reel.lire_etat()["en_cours"]["prs"]] == [2, 3, 1]


@pytest.mark.parametrize("age, run, libere", [
    (lot_reel.SANS_RUN_S + 1, None, True),
    (lot_reel.SANS_RUN_S - 60, None, False),
    # Une execution en file n'est pas un lot perdu : elle garde ses 6 h.
    (lot_reel.SANS_RUN_S + 1, {**_run(""), "status": "queued"}, False),
])
def test_un_lot_sans_execution_est_abandonne_au_bout_de_dix_minutes(poste, depart, age, run, libere) -> None:
    perdu = {**_lot(1), "depart": time.time() - age}
    forge = Forge([_pr(1)], run=run)
    branches = poste(forge, _etat(en_cours=perdu, dernier_depart=time.time() - age))
    dit = lot_reel.tour()
    assert branches == (["lot/x"] if libere else [])
    assert ("sans execution apres 10 min" in dit) is libere and len(depart) == libere
    en_cours = lot_reel.lire_etat()["en_cours"]["branche"]
    assert (en_cours == depart[0]) if libere else (en_cours == "lot/x")


def test_une_branche_impossible_a_retirer_ne_garde_pas_la_place(poste, depart, monkeypatch) -> None:
    forge = Forge([_pr(1)])
    poste(forge, _etat())
    forge.refus = "HTTP 502"

    def retrait(_branche: str) -> None:
        raise RuntimeError("git push rc=128")
    monkeypatch.setattr(lot_reel, "supprimer_branche", retrait)
    with pytest.raises(RuntimeError):
        lot_reel.tour()
    assert lot_reel.lire_etat()["en_cours"] is None


# --- l'interrupteur -----------------------------------------------------------------------


@pytest.fixture()
def boucle(tmp_path, monkeypatch):
    """Le pas de lot de la tache planifiee, tel qu'elle le lance ; rend son journal."""
    def lancer(cmd: list[str], **kw):
        sortie = io.StringIO()
        with contextlib.redirect_stdout(sortie):
            code = lot_reel.main(cmd[cmd.index("tour"):])
        if kw.get("stdout"):
            kw["stdout"].write(sortie.getvalue())
        return subprocess.CompletedProcess(cmd, code, sortie.getvalue(), "")

    monkeypatch.setattr(tache, "subprocess", types.SimpleNamespace(
        run=lancer, STDOUT=subprocess.STDOUT, TimeoutExpired=subprocess.TimeoutExpired))

    def passe() -> str:
        journal = io.StringIO()
        tache.tour_de_lot(tmp_path, journal)
        return journal.getvalue()
    return passe


@pytest.mark.parametrize("service, motif", [
    (False, "CI_HEAVY_IN_LOT ne vaut pas true"), (None, "CI_HEAVY_IN_LOT illisible"),
])
def test_eteint_la_boucle_ne_lance_rien(poste, depart, boucle, service, motif) -> None:
    """Des PRs a tester, une moitie en attente, l'intervalle passe : tout est la pour partir."""
    forge = Forge([_pr(1), _pr(2)])
    forge.service = service
    poste(forge, _etat(a_scinder=[[2]]))
    dit = boucle()
    assert forge.gestes == [] and depart == [] and forge.statuts == {}
    assert dit == f"[lot] eteint, aucun lot ne part : {motif}\n"
    assert lot_reel.lire_etat() == _etat(a_scinder=[[2]])


def test_eteint_la_boucle_conclut_le_lot_parti_a_la_main(poste, depart, boucle) -> None:
    forge = Forge([_pr(1), _pr(2), _pr(3)], run=_run("success"))
    forge.service = False
    branches = poste(forge, _etat(en_cours=_lot(1, 2)))
    dit = boucle()
    assert forge.statuts == {"t1": True, "t2": True} and branches == ["lot/x"]
    assert depart == [] and "2 verte(s)" in dit and "aucun lot ne part" in dit
    assert lot_reel.lire_etat()["en_cours"] is None


def test_eteint_la_boucle_libere_un_lot_sans_execution_sans_en_lancer(poste, depart, boucle) -> None:
    forge = Forge([_pr(1)])
    forge.service = False
    branches = poste(forge, _etat(en_cours={**_lot(1), "depart": time.time() - lot_reel.SANS_RUN_S - 1}))
    boucle()
    assert branches == ["lot/x"] and depart == [] and forge.gestes == []
    assert lot_reel.lire_etat()["en_cours"] is None


def test_eteint_la_boucle_ne_rejoue_pas_un_lot_rouge(poste, boucle) -> None:
    """Le rejeu rend du travail aux machines : il attend la main."""
    forge = Forge(run=_run("failure"), rapport={"verdict": "non-attribue", "coupables": {}})
    forge.service = False
    poste(forge, _etat(en_cours=_lot(1, 2)))
    assert "a rejouer a la main" in boucle() and forge.gestes == [] and forge.statuts == {}
    assert lot_reel.lire_etat()["en_cours"]["branche"] == "lot/x"
    lot_reel.tour()
    assert forge.gestes == ["run rerun"]


def test_allume_la_boucle_lance(poste, depart, boucle) -> None:
    forge = Forge([_pr(1)])
    poste(forge, _etat())
    assert "parti avec 1 PR(s) [1]" in boucle() and len(depart) == 1


def test_eteint_le_geste_a_la_main_lance(poste, depart) -> None:
    forge = Forge([_pr(1)])
    forge.service = False
    poste(forge, _etat())
    assert "parti avec 1 PR(s) [1]" in lot_reel.tour() and len(depart) == 1


# --- `main` passe avant ------------------------------------------------------------------


@pytest.mark.parametrize("runs, attend", [
    ([{"status": "queued"}], True), ([{"status": "in_progress"}], True),
    # Annule ou rouge, le run est fini : il ne tient plus de runner.
    ([{"status": "completed", "conclusion": "cancelled"}], False), ([], False),
])
def test_main_attend_se_lit_sur_son_dernier_push(runs, attend) -> None:
    lus: list[str] = []
    forge = lot_reel.Forge.__new__(lot_reel.Forge)
    forge.api = lambda chemin: lus.append(chemin) or {"workflow_runs": runs}
    assert forge.main_attend() is attend
    assert lus == ["actions/workflows/scripts-tests.yml/runs?branch=main&event=push&per_page=1"]


def test_aucun_lot_ne_part_tant_que_main_attend(poste, depart, boucle) -> None:
    forge = Forge([_pr(1), _pr(2)])
    forge.main_en_file = True
    poste(forge, _etat(a_scinder=[[2]]))
    dit = boucle()
    assert depart == [] and forge.gestes == [] and "`main` attend son verdict" in dit
    # Le tour retenu est compte dans l'etat : c'est ce compte qui borne la retenue.
    assert lot_reel.lire_etat() == _etat(a_scinder=[[2]], tours_retenu_par_main=1)
    forge.main_en_file = False
    assert "parti avec 1 PR(s) [2]" in boucle() and len(depart) == 1


def test_un_lot_rouge_n_est_pas_relance_tant_que_main_attend(poste, boucle) -> None:
    """Le 23/12 : la relance d'un lot a tenu les deux runners reserves devant `main`."""
    forge = Forge(run=_run("failure"), rapport={"verdict": "non-attribue", "coupables": {}})
    forge.main_en_file = True
    poste(forge, _etat(en_cours=_lot(1, 2)))
    assert "`main` attend son verdict" in boucle() and forge.gestes == []
    assert lot_reel.lire_etat()["en_cours"]["branche"] == "lot/x"
    forge.main_en_file = False
    assert "relance" in boucle() and forge.gestes == ["run rerun"]


def test_un_lot_fini_se_conclut_meme_quand_main_attend(poste, depart, boucle) -> None:
    forge = Forge([_pr(3)], run=_run("success"))
    forge.main_en_file = True
    poste(forge, _etat(en_cours=_lot(1, 2)))
    boucle()
    assert forge.statuts == {"t1": True, "t2": True} and depart == []
    assert lot_reel.lire_etat()["en_cours"] is None


def test_le_geste_a_la_main_n_attend_pas_main(poste, depart) -> None:
    forge = Forge([_pr(1)])
    forge.main_en_file = True
    poste(forge, _etat())
    assert "parti avec 1 PR(s) [1]" in lot_reel.tour() and len(depart) == 1


def test_un_seul_tour_a_la_fois(poste, depart, capsys) -> None:
    """Sans quoi la boucle efface de `etat.json` le lot qu'une main vient de lancer."""
    forge = Forge([_pr(1)])
    poste(forge, _etat())
    with lot_reel.un_seul_tour():
        assert lot_reel.main(["tour"]) == 1
        assert depart == [] and "un autre tour est en cours" in capsys.readouterr().out
        # Un tour tue ne rend pas son verrou : trop vieux, il ne compte plus.
        verrou = lot_reel.ETAT.with_name("tour.verrou")
        vieux = time.time() - lot_reel.VERROU_S - 1
        lot_reel.os.utime(verrou, (vieux, vieux))
        assert lot_reel.main(["tour"]) == 0 and len(depart) == 1


def test_un_gh_muet_est_une_panne_pas_une_attente(monkeypatch) -> None:
    def muet(cmd, **kw):
        raise subprocess.TimeoutExpired(cmd, kw["timeout"])
    monkeypatch.setattr(lot_reel.subprocess, "run", muet)
    forge = lot_reel.Forge.__new__(lot_reel.Forge)
    forge.env = {}
    with pytest.raises(RuntimeError, match="muet depuis"):
        forge.gh("api", "x")
    assert forge.en_service() is None


def test_pas_de_nouveau_lot_avant_l_intervalle(poste) -> None:
    forge = Forge([_pr(1)])
    poste(forge, _etat(dernier_depart=time.time()))
    assert "prochain lot dans" in lot_reel.tour() and forge.gestes == []


def test_a_blanc_n_ecrit_rien(poste) -> None:
    forge = Forge(run=_run("success"))
    poste(forge, _etat(en_cours=_lot(1)))
    assert lot_reel.tour(a_blanc=True).startswith("a blanc")
    assert forge.statuts == {} and lot_reel.lire_etat()["en_cours"] is not None
