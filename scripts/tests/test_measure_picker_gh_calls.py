"""Tests de l'organe de mesure des appels `gh` du tapis (#24823).

L'organe doit repondre a trois questions, chacune verifiee ici SANS
reseau :

1. quels appels sont des appels `gh` (et seuls eux) ;
2. comment un appel est classe dans une phase, a partir de sa PILE
   d'appels -- la boucle de tirage etant deduite du cadre qui y figure,
   pas d'une etiquette posee a la main ;
3. que le compteur n'ecrase pas le comportement du `subprocess.run` qu'il
   enveloppe (la valeur de retour passe inchangee) ;
4. qu'un appel emis par un THREAD pendant que la boucle tourne n'est pas
   classe `amont` par defaut (fail-OPEN de la revue du 11/12) mais
   `indetermine` (fail-CLOSED) ;
5. que le critere 1 (aucun appel `gh` attribuable a la boucle) n'est
   declare TENU que si la boucle de tirage a ete ATTEINTE -- le nombre
   de grains servis est un AUTRE axe : il distingue `tenu` (des grains
   servis) de `tenu_sans_grain` (boucle atteinte, aucun grain servi),
   les deux portant `criterion_1_held = true` ; une boucle jamais atteinte
   (arret fail-CLOSED en amont) ne certifie rien (defaut mesure le
   20/12 : `criterion_1_held = true` sans qu'aucun tirage n'ait eu
   lieu) ;
6. que le CABLAGE de `main()` (le passage des compteurs reels a
   `summarise`) porte cette garantie : un arret en amont rend
   `non_measure`, une boucle atteinte sans grain rend `tenu_sans_grain`.
"""

from __future__ import annotations

import importlib.util
import json
import pathlib
import subprocess
import sys
import threading
from datetime import datetime, timedelta, timezone

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "measure_picker_gh_calls.py"


def _load_module():
    spec = importlib.util.spec_from_file_location(
        "measure_picker_gh_calls", MODULE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["measure_picker_gh_calls"] = module
    spec.loader.exec_module(module)
    return module


organ = _load_module()


def test_is_gh_call_reconnait_le_demarrage():
    assert organ._is_gh_call(["gh", "pr", "list"])
    assert organ._is_gh_call(["gh.exe", "api"])
    assert organ._is_gh_call("gh pr list --state open")
    assert not organ._is_gh_call(["git", "status"])
    assert not organ._is_gh_call(["python", "-c", "gh"])
    assert not organ._is_gh_call([])
    assert not organ._is_gh_call(None)


def test_classify_place_la_boucle_avant_tout():
    pile_boucle = [
        "merged_pr_signal",
        "counted_merged_pr_probe",
        "delivered_signal_reason",
        "belt_pick_with_replacements",
        "main",
    ]
    assert organ.classify(pile_boucle) == "boucle_tirage"


def test_classify_place_l_amont_hors_boucle():
    assert organ.classify(["fetch_pool", "main"]) == "amont"
    assert organ.classify(["_gh_api", "latest_claim_stamp", "main"]) == "amont"


def test_subphase_nomme_la_phase_amont():
    assert organ.subphase(["latest_claim_stamp", "main"]) == "lecture_claims"
    assert organ.subphase(["fetch_pool", "main"]) == "chargement_pool"
    assert organ.subphase(
        ["_precharge_reopen_events", "main"]) == "reseau_reouverture"
    assert organ.subphase(["inconnu", "main"]) == "autre_amont"


def test_issue_number_extrait_le_numero():
    assert organ._issue_number(
        ["gh", "api", "repos/jsboige/CoursIA/issues/14623/comments"]) == 14623
    assert organ._issue_number(
        ["gh", "api", "repos/jsboige/CoursIA/issues/31416/timeline"]) == 31416
    assert organ._issue_number(["gh", "pr", "list"]) is None


def test_compteur_ne_compte_que_les_appels_gh(monkeypatch):
    appels = []

    def faux_run(cmd, *args, **kwargs):
        appels.append(cmd)
        return "RETOUR-FAUX"

    monkeypatch.setattr(subprocess, "run", faux_run)
    enregistrements: list[dict] = []
    organ.install_counter(enregistrements)

    assert subprocess.run(["git", "status"]) == "RETOUR-FAUX"
    assert subprocess.run(["gh", "pr", "list"]) == "RETOUR-FAUX"
    assert subprocess.run(["gh", "api", "repos/jsboige/CoursIA/issues/7/comments"]) \
        == "RETOUR-FAUX"

    assert len(appels) == 3
    assert len(enregistrements) == 2
    assert enregistrements[0]["shape"] == "gh pr list"
    assert enregistrements[1]["issue"] == 7


def test_le_compteur_restaure_le_comportement_de_subprocess_run(monkeypatch):
    """L'enveloppe ne doit rien changer au retour de l'appel enveloppe."""
    def faux_run(cmd, *args, **kwargs):
        return {"stdout": "", "stderr": "", "returncode": 0}

    monkeypatch.setattr(subprocess, "run", faux_run)
    organ.install_counter([])
    resultat = subprocess.run(["gh", "pr", "list"])
    assert resultat == {"stdout": "", "stderr": "", "returncode": 0}


def test_synthese_compte_les_phases():
    enregistrements = [
        {"phase": "amont", "subphase": "lecture_claims", "probe": None,
         "issue": 7, "shape": "gh api", "stack": ["latest_claim_stamp"]},
        {"phase": "boucle_tirage", "subphase": "autre_amont",
         "probe": "merged_pr_signal", "issue": 9, "shape": "gh pr list",
         "stack": ["merged_pr_signal", "belt_pick_with_replacements"]},
    ]
    resume = organ.summarise(enregistrements)
    assert resume["total_gh_calls"] == 2
    assert resume["by_phase"] == {"amont": 1, "boucle_tirage": 1}
    assert resume["by_probe"] == {"-": 1, "merged_pr_signal": 1}
    assert resume["by_issue"] == {"7": 1, "9": 1}
    assert len(resume["loop_calls"]) == 1


def test_voie_legacy_neutralise_les_trois_precharges():
    picker = organ.load_picker()
    neutralisees = organ.apply_legacy(picker)
    assert sorted(neutralisees) == [
        "_complete_open_prs",
        "_precharge_reopen_events",
        "merged_prs_index",
    ]
    assert picker.merged_prs_index() is None
    assert picker._precharge_reopen_events([1, 2]) == []
    with pytest.raises(RuntimeError):
        picker._complete_open_prs()


def test_index_file_injecte_le_corpus_tel_quel(tmp_path):
    # Date relative a l'horloge du processus : une date absolue
    # (2026-12-01) sort de la fenetre de 90 jours sous freezeclock,
    # dont l'horloge est 366 jours dans le futur (#36374).
    merged_at = (datetime.now(timezone.utc)
                 - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    corpus = [{"number": 1, "title": "t", "body": "cite #1",
               "mergedAt": merged_at, "state": "MERGED"}]
    fichier = tmp_path / "corpus.json"
    fichier.write_text(json.dumps(corpus), encoding="utf-8")
    picker = organ.load_picker()
    rapport = organ.apply_index_file(picker, str(fichier))
    assert rapport["corpus_size"] == 1
    assert picker.merged_prs_index() == corpus
    # La sonde lit l'index injecte : reponse locale, sans appel reseau.
    assert picker.merged_pr_signal(
        1, index=picker.merged_prs_index()) == merged_at


# --- R2 : le classement par pile seul est fail-OPEN en multi-thread ------
#
# Un appel `gh` emis par un THREAD du pool pendant que la boucle tourne a
# pour pile la tache de ce thread : le cadre de la boucle (`belt_pick_
# with_replacements`) n'y figure pas. Classe `amont` par la seule pile,
# l'appel est sous-compte et le critere 1 est declare tenu a tort. Les
# trois tests ci-dessous ferment cette porte.


def test_le_marqueur_de_boucle_est_pose_a_l_entree_et_repose_a_la_sortie():
    class _FauxPicker:
        def __init__(self):
            self.vue = None

        def belt_pick_with_replacements(self, *args, **kwargs):
            self.vue = (getattr(organ._PHASE, "loop_thread", None),
                        organ.loop_state())
            return "ok"

    picker = _FauxPicker()
    organ.install_loop_marker(picker)
    assert picker.belt_pick_with_replacements() == "ok"

    thread_id, state = picker.vue
    assert thread_id == threading.get_ident()
    assert state["active"] is True
    assert state["thread_id"] == threading.get_ident()

    # A la sortie de la boucle, le marqueur est REPOSE.
    assert getattr(organ._PHASE, "loop_thread", None) is None
    assert organ.loop_state()["active"] is False


def test_appel_emis_par_un_thread_pendant_la_boucle_est_indetermine(monkeypatch):
    """R2 : un appel emis par un thread du pool PENDANT la boucle ne peut
    pas etre attribue : il doit etre `indetermine`, pas `amont`."""
    monkeypatch.setattr(subprocess, "run",
                        lambda cmd, *args, **kwargs: "RETOUR-FAUX")
    enregistrements: list[dict] = []
    organ.install_counter(enregistrements)

    organ._LOOP["active"] = True
    organ._LOOP["thread_id"] = threading.get_ident()
    try:
        def _appel_du_pool():
            subprocess.run(["gh", "pr", "list"])

        fil = threading.Thread(target=_appel_du_pool)
        fil.start()
        fil.join()
    finally:
        organ._LOOP["active"] = False
        organ._LOOP["thread_id"] = None

    assert len(enregistrements) == 1
    assert enregistrements[0]["phase"] == "indetermine"
    assert enregistrements[0]["loop_active"] is True

    # Fail-CLOSED : un appel indetermine empeche de conclure sur le critere 1.
    resume = organ.summarise(enregistrements)
    assert resume["criterion_1_held"] is False
    assert len(resume["indeterminate_calls"]) == 1


def test_appel_du_thread_de_la_boucle_hors_pile_de_boucle_reste_amont(
        monkeypatch):
    """Le correctif ne SUR-compte pas : un appel de l'amont emis par le
    thread meme de la boucle reste `amont`."""
    monkeypatch.setattr(subprocess, "run",
                        lambda cmd, *args, **kwargs: "RETOUR-FAUX")
    enregistrements: list[dict] = []
    organ.install_counter(enregistrements)

    organ._LOOP["active"] = True
    organ._LOOP["thread_id"] = threading.get_ident()
    try:
        subprocess.run(["gh", "pr", "list"])
    finally:
        organ._LOOP["active"] = False
        organ._LOOP["thread_id"] = None

    assert len(enregistrements) == 1
    assert enregistrements[0]["phase"] == "amont"
    # La boucle n'a pas ete ATTEINTE ici (le marqueur a ete pose a la
    # main) : le critere 1 n'est pas mesure, il ne peut pas etre declare
    # tenu (fail-CLOSED).
    resume = organ.summarise(enregistrements)
    assert resume["criterion_1_state"] == "non_measure"
    assert resume["criterion_1_held"] is False
    # La MEME mesure, une fois la boucle atteinte : le critere tient.
    resume = organ.summarise(enregistrements, loop_entries=1)
    assert resume["criterion_1_state"] == "tenu"
    assert resume["criterion_1_held"] is True


# --- Le critere 1 ne peut pas etre certifie sans avoir ete mesure ------
#
# Defaut mesure le 20/12 : le picker s'etait arrete en amont (fail-CLOSED,
# plafond de phase depasse) et l'instrument declarait quand meme
# `criterion_1_held = true` -- la boucle n'avait jamais tourne. Le
# compteur d'entrees (`_LOOP["entries"]`) est l'instrument de cette
# distinction : il compte les ENTREES reelles dans la boucle de tirage.


def test_le_compteur_dentrees_compte_les_entrees_de_boucle():
    class _FauxPicker:
        def belt_pick_with_replacements(self, *args, **kwargs):
            return "ok"

    picker = _FauxPicker()
    organ.install_loop_marker(picker)
    avant = organ.loop_state()["entries"]
    picker.belt_pick_with_replacements()
    picker.belt_pick_with_replacements()
    assert organ.loop_state()["entries"] == avant + 2


def test_le_critere_1_tombe_si_la_boucle_n_a_pas_ete_atteinte():
    """Le cas reel du 20/12 : aucun tirage, donc rien a certifier."""
    resume = organ.summarise([], loop_entries=0)
    assert resume["criterion_1_state"] == "non_measure"
    assert resume["criterion_1_held"] is False
    assert resume["loop_entries"] == 0


def test_le_critere_1_tient_si_la_boucle_a_tourne_sans_appel_gh():
    resume = organ.summarise([], loop_entries=1, grains_servis=3)
    assert resume["criterion_1_state"] == "tenu"
    assert resume["criterion_1_held"] is True
    assert resume["grains_servis"] == 3


def test_le_critere_1_distingue_la_boucle_qui_na_pas_emis_de_grain():
    resume = organ.summarise([], loop_entries=1, grains_servis=0)
    assert resume["criterion_1_state"] == "tenu_sans_grain"
    assert resume["criterion_1_held"] is True


def test_un_appel_de_boucle_refuse_le_critere_meme_si_la_boucle_a_tourne():
    enregistrements = [
        {"phase": "boucle_tirage", "subphase": "autre_amont",
         "probe": "merged_pr_signal", "issue": 9, "shape": "gh pr list",
         "stack": ["merged_pr_signal", "belt_pick_with_replacements"]},
    ]
    resume = organ.summarise(enregistrements, loop_entries=1, grains_servis=2)
    assert resume["criterion_1_state"] == "non_tenu"
    assert resume["criterion_1_held"] is False


def test_la_sortie_picker_en_erreur_est_lue():
    sortie = {"mode": "belt", "picks": [],
              "error": {"phase": "claims faits: 150 verdicts",
                         "message": "plafond de la phase d'amont depasse"}}
    fichier = pathlib.Path(str(REPO_ROOT / ".tmp" / "test_pick_err.json"))
    fichier.parent.mkdir(parents=True, exist_ok=True)
    try:
        fichier.write_text(json.dumps(sortie), encoding="utf-8")
        lu = organ.read_picker_output(str(fichier))
        assert lu["lisible"] is True
        assert lu["picks"] == 0
        assert "plafond" in lu["erreur"]
    finally:
        if fichier.exists():
            fichier.unlink()


def test_une_sortie_picker_absente_nest_pas_un_zero():
    lu = organ.read_picker_output(str(REPO_ROOT / ".tmp" / "absent.json"))
    assert lu["lisible"] is False
    assert lu["picks"] is None


# ---------------------------------------------------------------------------
# Cablage de `main()` (P3 de la revue structurelle du 21/12)
#
# Les tests precedents prouvent `summarise()` et ses arguments. Aucun
# n'appelle `main()` : le passage des compteurs REELS (entrees de boucle,
# grains servis) a `summarise` n'etait donc couvert par aucun temoin.
# Deux mutants de cette unique ligne y echappent :
#   W1 -- argument `loop_entries` retire : la boucle atteinte rendrait
#         `non_measure` et l'organe ne certifierait plus jamais ;
#   W2 -- `loop_entries` force a 1 : un arret en amont rendrait
#         `tenu_sans_grain` et `criterion_1_held = true`, c'est-a-dire le
#         defaut mesure le 20/12.
# Les deux tests ci-dessous Ferment ces deux mutants.
# ---------------------------------------------------------------------------


class _PickerFaux:
    """Faux picker : `main()` ecrit un document JSON sur la sortie standard.

    `entrer=False` reproduit un arret fail-CLOSED en amont (la boucle de
    tirage n'est jamais atteinte) ; `entrer=True` reproduit une boucle
    atteinte qui ne sert aucun grain.
    """

    def __init__(self, document: dict, entrer: bool = False):
        self.document = document
        self.entrer = entrer

    def belt_pick_with_replacements(self, *args, **kwargs):
        return []

    def main(self, argv):
        if self.entrer:
            # L'appel passe par l'enveloppe posee par `install_loop_marker` :
            # c'est elle qui compte l'entree dans la boucle.
            self.belt_pick_with_replacements()
        print(json.dumps(self.document))
        return 2


def _rejouer_main(monkeypatch, tmp_path, document: dict, entrer: bool) -> dict:
    """Rejoue `main()` avec un faux picker et rend le rapport JSON."""
    organ._LOOP["entries"] = 0
    picker = _PickerFaux(document, entrer=entrer)
    monkeypatch.setattr(organ, "load_picker", lambda: picker)
    # `install_counter` remplace `subprocess.run` : on enregistre la valeur
    # courante pour que le retour a l'etat initial soit automatique.
    monkeypatch.setattr(subprocess, "run", subprocess.run)
    rapport = tmp_path / "rapport.json"
    sortie = tmp_path / "picker.json"
    rc = organ.main(["--lane", "test:local", "--out", str(rapport),
                     "--picker-stdout", str(sortie)])
    assert rc == 0
    return json.loads(rapport.read_text(encoding="utf-8"))


def test_le_cablage_de_main_ne_certifie_pas_un_arret_en_amont(monkeypatch,
                                                               tmp_path):
    """Un arret fail-CLOSED en amont ne certifie PAS le critere 1 (W2)."""
    document = {"mode": "belt", "picks": [],
                "error": {"phase": "claims faits: 150 verdicts",
                          "message": "plafond de la phase d'amont depasse"}}
    rapport = _rejouer_main(monkeypatch, tmp_path, document, entrer=False)
    assert rapport["criterion_1_state"] == "non_measure"
    assert rapport["criterion_1_held"] is False
    assert rapport["loop_entries"] == 0
    assert rapport["grains_servis"] == 0
    assert rapport["picker_rc"] == 2


def test_le_cablage_de_main_certifie_la_boucle_atteinte_sans_grain(monkeypatch,
                                                                   tmp_path):
    """La boucle atteinte SANS grain reste certifiee : c'est l'autre axe (W1)."""
    document = {"mode": "belt", "picks": [], "error": None}
    rapport = _rejouer_main(monkeypatch, tmp_path, document, entrer=True)
    assert rapport["criterion_1_state"] == "tenu_sans_grain"
    assert rapport["criterion_1_held"] is True
    assert rapport["loop_entries"] == 1
    assert rapport["grains_servis"] == 0
