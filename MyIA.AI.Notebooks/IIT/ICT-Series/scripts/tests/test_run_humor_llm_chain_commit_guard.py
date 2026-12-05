"""Garde memoire du runner de la chaine humour : l'arret tombe entre deux passes.

Ce que ce test prouve
---------------------
  1. **Une seule mesure** : la garde du runner est celle d'ICT-25
     (``ict25_commit_guard``) -- meme fonction de mesure, meme exception, meme
     plancher de demarrage par defaut. Rien n'est reimplemente ici.
  2. **Au-dessus des planchers, la passe passe** ; a egalite exacte aussi (un
     plancher est un « strictement inferieur »).
  3. **Sous un plancher, arret** : exception portant la grandeur mesuree, le
     plancher et le nom de la passe qui n'aura pas lieu.
  4. **Non mesurable n'est pas un refus** : sans mesure (ni Windows ni Linux),
     rien ne s'arrete, et l'avertissement n'est imprime qu'une fois. La RAM
     physique seule peut manquer (Linux en mode strict) : la jambe commit
     continue d'agir.
  5. **Un arret laisse un temoin, jamais un artefact** : le fichier temoin
     porte chaque marge mesuree, et son nom ne se confond avec aucun
     livrable de campagne.
  6. **Refus au demarrage, par la ligne de commande** : plancher absurde, ni
     cle ni reseau ni modele -- sortie 4, un temoin, aucune annotation, aucun
     rapport. La cle manque et la campagne ne s'en plaint pas : la garde
     parle avant.
  7. **L'arret tombe entre deux passes** : bras A tourne, bras B ne commence
     pas ; aucune passe n'est interrompue, et aucune mesure n'est prise
     pendant une passe.
  8. **La garde se desarme** seulement quand il n'y a rien a garder : les
     deux planchers nuls, ou re-analyse hors ligne (``--reuse-annotations``).
     Une jambe seule desarmee laisse l'autre agir.
  9. **Cablage** : chaque passe reseau de la campagne commence juste apres une
     mesure, et ``main`` rattache l'arret aux deux endroits ou il peut tomber
     (demarrage, cours de campagne).
 10. **La famine du 05/12 est arretee** (po-2023, #20299) : au quarter d'heure
     critique, le siege gardait 14,7 Go de marge de commit pour 0,5 Go de RAM
     disponible. Un plancher de commit a 4 Go laissait passer ; les deux
     planchers l'arretent, chacun par sa jambe.

Les passes reseau sont remplacees par des passes fictives : aucun modele,
aucun endpoint, aucune cle ne sont requis. La mesure est injectee, donc
aucune famine reelle n'est provoquee.
"""
from __future__ import annotations

import ast
import json
import re
import sys
from pathlib import Path

import pytest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

import ict25_commit_guard as organe  # noqa: E402
import run_humor_llm_chain as runner  # noqa: E402

# La vraie classe, capturee avant tout patch : les fabriques ci-dessous
# construisent une garde reelle alimentee par une mesure fictive.
GARDE_REELLE = runner.GardeCommit
GO = organe.GO

PASSES_ATTENDUES = [
    "bras A (banc humour)",
    "bras B (controle)",
    "bras C (paraphrases)",
    "bras D (corpus CC0)",
    "bras D (controle CC0)",
]
APPELS_RESEAU = ("annotate_items", "augment_items", "fetch_cc0")

# Etat du siege po-2023 le 05/12 a 07:50Z (Mesure Maintenance, #416) : commit a
# 90,8 % d'un plafond de 159,7 Go, RAM physique disponible 0,5 Go.
PLAFOND_SIEGE_05_12 = 159.7
MARGE_COMMIT_05_12 = round(PLAFOND_SIEGE_05_12 * (1.0 - 0.908), 1)   # 14.7
RAM_DISPONIBLE_05_12 = 0.5


def _mesure(marges_go, plafond_go: float = 80.0, ram_go=None):
    """Rend une fonction de mesure ; la derniere valeur persiste (famine qui dure).

    ``ram_go`` est une liste parallelle a ``marges_go`` (``None`` = grandeur
    non exposee par le systeme) ; absent, la RAM disponible vaut 32 Go.

    Chaque appel est trace avec l'etat « en passe » du moment : une mesure prise
    pendant une passe serait une mesure prise au mauvais endroit.
    """
    marges = list(marges_go)
    ram = [32.0] * len(marges) if ram_go is None else list(ram_go)
    journal: list[bool] = []
    etat = {"en_passe": False}

    def status_fn():
        journal.append(bool(etat["en_passe"]))
        valeur = marges.pop(0) if len(marges) > 1 else marges[0]
        physique = ram.pop(0) if len(ram) > 1 else ram[0]
        return organe.CommitStatus(
            int(valeur * GO),
            int(plafond_go * GO),
            None if physique is None else int(physique * GO),
        )

    status_fn.journal = journal  # type: ignore[attr-defined]
    status_fn.etat = etat  # type: ignore[attr-defined]
    return status_fn


def _garde_fictive(marges_go, ram_go=None):
    """Fabrique de garde : ce que ``main`` construit, alimentee par ``_mesure``."""
    mesure = _mesure(marges_go, ram_go=ram_go)

    def fabrique(plancher_go: float, plancher_phys_go: float) -> GARDE_REELLE:
        # Les planchers recus sont ceux des defauts de la ligne de commande.
        assert plancher_go == organe.DEFAULT_MIN_START_HEADROOM_GO
        assert plancher_phys_go == runner.DEFAULT_MIN_PHYS_AVAIL_GO
        return GARDE_REELLE(plancher_go, plancher_phys_go, status_fn=mesure)

    fabrique.mesure = mesure  # type: ignore[attr-defined]
    return fabrique


class _AnnotateurFictif:
    """Aucune requete : le constructeur enregistre seulement ses arguments."""

    def __init__(self, **kwargs):
        self.kwargs = kwargs


def _campagne_hors_reseau(monkeypatch, marges_go, ram_go=None):
    """Branche la campagne reelle sur des passes fictives et une garde alimentee.

    Rend l'etat des passes fictives : ``appels`` compte une entree par passe
    reseau qui a commence.
    """
    appels: list[str] = []
    fabrique = _garde_fictive(marges_go, ram_go=ram_go)

    def passe_fictive(items, annotator, **kwargs):
        appels.append(kwargs.get("annotator_name"))
        fabrique.mesure.etat["en_passe"] = True
        try:
            return [
                {"id": str(item["id"]), "label": str(item["label"])} for item in items
            ]
        finally:
            fabrique.mesure.etat["en_passe"] = False

    monkeypatch.setattr(runner.chain, "read_env_value", lambda *a, **k: "cle-fictive")
    monkeypatch.setattr(runner.chain, "LocalLLMAnnotator", _AnnotateurFictif)
    monkeypatch.setattr(runner.chain, "annotate_items", passe_fictive)
    monkeypatch.setattr(runner.chain, "augment_items", passe_fictive)
    monkeypatch.setattr(runner, "fetch_cc0", lambda *a, **k: ([], {}))
    monkeypatch.setattr(runner, "GardeCommit", fabrique)
    return appels, fabrique.mesure


def _argv(tmp_path: Path, *supplement: str) -> list[str]:
    """Ligne de commande minimale : ni cle (fichier absent), ni chemin du depot."""
    return [
        "run_humor_llm_chain.py",
        "--out-dir", str(tmp_path / "sortie"),
        "--results", str(tmp_path / "rapport.json"),
        "--env-file", str(tmp_path / "absent.env"),
        *supplement,
    ]


def _temoins(tmp_path: Path) -> list[Path]:
    return sorted((tmp_path / "sortie").glob(runner.PREFIXE_TEMOIN_ARRET + "*.json"))


def _rien_de_livree(tmp_path: Path) -> None:
    """Ni annotations, ni rapport : un arret ne laisse rien qui se lise comme une campagne."""
    assert not (tmp_path / "sortie" / "annotations.jsonl").exists()
    assert not (tmp_path / "rapport.json").exists()


def _jamais_appelée(verbatim: str):
    def jamais(*args, **kwargs):
        pytest.fail(f"ne devrait jamais etre appele : {verbatim}")

    return jamais


def _source() -> str:
    return (SCRIPTS / "run_humor_llm_chain.py").read_text(encoding="utf-8")


# --- 1. Une seule mesure : l'organe d'ICT-25 -----------------------------------


def test_la_garde_est_celle_d_ict25():
    """Meme fonction de mesure, meme exception, meme plancher : rien de refait."""
    assert runner.commit_status is organe.commit_status
    assert runner.CommitGuardAbort is organe.CommitGuardAbort
    assert runner.CommitStatus is organe.CommitStatus
    garde = GARDE_REELLE()
    # Chaque passe est un burst qui va demarrer : c'est le seuil de DEMARRAGE
    # d'ICT-25 qui s'applique, pas son plancher de run (un bras deja alloue).
    assert garde.plancher_go == organe.DEFAULT_MIN_START_HEADROOM_GO
    assert garde.plancher_go == 20.0
    assert garde.plancher_phys_go == runner.DEFAULT_MIN_PHYS_AVAIL_GO == 4.0
    # Le code de sortie est celui du plancher machine du lanceur de flotte
    # (``scripts/ci/run_guarded.py``).
    assert runner.EXIT_COMMIT_FLOOR == 4
    # La mesure n'est pas refaite ici : ni appel systeme, ni lecture de /proc.
    source = _source()
    assert "/proc/meminfo" not in source
    importes = [
        alias.name
        for noeud in ast.walk(ast.parse(source))
        if isinstance(noeud, ast.Import)
        for alias in noeud.names
    ]
    assert "ctypes" not in importes


def test_les_defauts_sont_sur_la_ligne_de_commande():
    """Les deux planchers sont des options, branchees sur les deux constantes."""
    options = {
        appel.args[0].value: appel.keywords
        for appel in ast.walk(_fonction(_source(), "parse_args"))
        if isinstance(appel, ast.Call)
        and isinstance(appel.func, ast.Attribute)
        and appel.func.attr == "add_argument"
        and appel.args
        and isinstance(appel.args[0], ast.Constant)
    }
    for nom, defaut in (
        ("--min-commit-headroom-go", "DEFAULT_MIN_START_HEADROOM_GO"),
        ("--min-phys-avail-go", "DEFAULT_MIN_PHYS_AVAIL_GO"),
    ):
        mots_cles = {mot.arg: mot.value for mot in options[nom]}
        assert isinstance(mots_cles["default"], ast.Name), nom
        assert mots_cles["default"].id == defaut, nom


# --- 2 et 3. Planchers : passe, arret, egalite ---------------------------------


def test_au_dessus_des_planchers_la_passe_passe(capsys):
    garde = GARDE_REELLE(20.0, 4.0, status_fn=_mesure([40.0]))
    statut = garde.verifier("bras A (banc humour)")
    assert statut is not None and statut.avail_gb == 40.0
    assert garde.passes == ["bras A (banc humour)"]
    assert garde.marges_go == [40.0]
    assert garde.marges_phys_go == [32.0]
    message = capsys.readouterr().err
    assert "garde memoire avant bras A (banc humour) : 40.0 Go" in message
    assert "RAM disponible 32.0 Go" in message


def test_sous_le_plancher_de_commit_arret_avant_la_passe():
    garde = GARDE_REELLE(20.0, 4.0, status_fn=_mesure([40.0, 14.7]))
    garde.verifier("bras A (banc humour)")
    with pytest.raises(organe.CommitGuardAbort) as arret:
        garde.verifier("bras B (controle)")
    raison = str(arret.value)
    assert "marge de commit 14.7 Go" in raison
    assert "plancher 20.0 Go" in raison
    assert "bras B (controle)" in raison
    # La mesure qui a arrete est tenue : elle survit dans la telemetrie.
    assert garde.passes == ["bras A (banc humour)", "bras B (controle)"]
    assert garde.telemetrie()["marge_minimale_go"] == 14.7


def test_a_egalite_exacte_aux_planchers_pas_d_arret():
    garde = GARDE_REELLE(20.0, 4.0, status_fn=_mesure([20.0], ram_go=[4.0]))
    statut = garde.verifier("demarrage")
    assert statut is not None and statut.avail_gb == garde.plancher_go
    assert statut.phys_avail_gb == garde.plancher_phys_go


# --- 4. Non mesurable n'est pas un refus ----------------------------------------


def test_non_mesurable_n_arrete_rien_et_previent_une_fois(capsys):
    garde = GARDE_REELLE(20.0, 4.0, status_fn=lambda: None)
    assert garde.verifier("demarrage") is None
    assert garde.verifier("bras A (banc humour)") is None
    sortie = capsys.readouterr()
    assert sortie.err.count("non mesurable") == 1
    telemetrie = garde.telemetrie()
    assert telemetrie["non_mesurable"] is True
    assert telemetrie["passes"] == []
    assert telemetrie["marge_minimale_go"] is None
    assert telemetrie["marge_phys_minimale_go"] is None


def test_ram_non_mesurable_n_arrete_rien_mais_previent_une_fois(capsys):
    """Linux en mode strict : l'organe lit le commit, pas la RAM."""
    garde = GARDE_REELLE(20.0, 4.0, status_fn=_mesure([40.0], ram_go=[None]))
    for passe in ("demarrage", "bras A (banc humour)"):
        assert garde.verifier(passe) is not None
    sortie = capsys.readouterr().err
    assert "RAM physique disponible non mesurable" in sortie
    assert sortie.count("non mesurable") == 1
    telemetrie = garde.telemetrie()
    assert telemetrie["phys_non_mesurable"] is True
    assert telemetrie["non_mesurable"] is False
    assert telemetrie["marge_phys_minimale_go"] is None
    assert "RAM disponible" not in sortie


def test_ram_non_mesurable_la_jambe_commit_continue_d_agir():
    garde = GARDE_REELLE(20.0, 4.0, status_fn=_mesure([40.0, 14.7], ram_go=[None]))
    garde.verifier("demarrage")
    with pytest.raises(organe.CommitGuardAbort, match="marge de commit 14.7 Go"):
        garde.verifier("bras A (banc humour)")


# --- 3 bis. La jambe RAM physique -----------------------------------------------


def test_la_jambe_ram_arrete_a_son_tour():
    """Le commit est confortable, la RAM ne l'est pas : arret par la jambe RAM."""
    garde = GARDE_REELLE(20.0, 4.0, status_fn=_mesure([40.0, 40.0], ram_go=[15.1, 0.5]))
    garde.verifier("demarrage")
    with pytest.raises(organe.CommitGuardAbort) as arret:
        garde.verifier("bras B (controle)")
    raison = str(arret.value)
    assert "RAM physique disponible 0.5 Go" in raison
    assert "plancher 4.0 Go" in raison
    assert "bras B (controle)" in raison
    assert "40.0 Go" in raison                      # le commit est dit aussi
    telemetrie = garde.telemetrie()
    assert telemetrie["marge_minimale_go"] == 40.0
    assert telemetrie["marge_phys_minimale_go"] == 0.5
    assert telemetrie["plancher_phys_go"] == 4.0


def test_le_plancher_ram_nul_ne_stoppe_rien():
    garde = GARDE_REELLE(20.0, 0.0, status_fn=_mesure([40.0], ram_go=[0.0]))
    assert garde.verifier("demarrage") is not None
    # Le plancher de commit, desarme a son tour, ne stoppe rien non plus.
    garde = GARDE_REELLE(0.0, 4.0, status_fn=_mesure([0.0], ram_go=[15.0]))
    assert garde.verifier("demarrage") is not None


def test_ram_non_mesurable_jambe_desarmee_ne_previent_pas(capsys):
    garde = GARDE_REELLE(20.0, 0.0, status_fn=_mesure([40.0], ram_go=[None]))
    assert garde.verifier("demarrage") is not None
    assert "non mesurable" not in capsys.readouterr().err
    assert garde.telemetrie()["phys_non_mesurable"] is True


# --- 10. La famine du 05/12 est arretee ------------------------------------------


def test_etat_critique_du_05_12_refuse_les_passes_suivantes():
    """Rejeu du 07:50Z : 14,7 Go de marge de commit, 0,5 Go de RAM disponible."""
    assert MARGE_COMMIT_05_12 == 14.7
    etat = organe.CommitStatus(
        int(MARGE_COMMIT_05_12 * GO), int(PLAFOND_SIEGE_05_12 * GO), int(RAM_DISPONIBLE_05_12 * GO)
    )
    # Temoin negatif : le plancher de la premiere version (4 Go de commit)
    # laissait passer -- la garde ainsi calee n'aurait pas arrete la campagne.
    ancienne = GARDE_REELLE(4.0, 0.0, status_fn=lambda: etat)
    assert ancienne.verifier("bras B (controle)") is not None
    # Les deux planchers l'arretent, chacun par sa jambe.
    with pytest.raises(organe.CommitGuardAbort, match="marge de commit 14.7 Go"):
        GARDE_REELLE(20.0, 0.0, status_fn=lambda: etat).verifier("bras B (controle)")
    with pytest.raises(organe.CommitGuardAbort, match="RAM physique disponible 0.5 Go"):
        GARDE_REELLE(0.0, 4.0, status_fn=lambda: etat).verifier("bras B (controle)")


def test_famine_de_ram_sans_famine_de_commit_arrete_la_campagne(tmp_path, monkeypatch):
    """Fin de campagne : la RAM tombe sous 4 Go, le commit reste haut -- sortie 4."""
    appels, mesure = _campagne_hors_reseau(
        monkeypatch, [40.0, 40.0, 40.0], ram_go=[15.1, 15.1, 0.5]
    )
    monkeypatch.setattr(sys, "argv", _argv(tmp_path))
    assert runner.main() == runner.EXIT_COMMIT_FLOOR
    assert len(appels) == 1                     # bras A a commence ; bras B non
    _rien_de_livree(tmp_path)
    charge = json.loads(_temoins(tmp_path)[0].read_text(encoding="utf-8"))
    assert charge["commit_guard"]["passes"] == [
        "demarrage", "bras A (banc humour)", "bras B (controle)",
    ]
    assert "RAM physique disponible 0.5 Go" in charge["reason"]
    assert charge["commit_guard"]["marge_phys_minimale_go"] == 0.5
    assert charge["commit_guard"]["marge_minimale_go"] == 40.0
    assert not any(mesure.journal)


# --- 5. Temoin d'arret, jamais un artefact --------------------------------------


def test_temoin_d_arret_porte_chaque_mesure(tmp_path):
    garde = GARDE_REELLE(20.0, 4.0, status_fn=_mesure([40.0, 25.0, 0.5]))
    with pytest.raises(organe.CommitGuardAbort) as arret:
        for passe in ("demarrage", "bras A (banc humour)", "bras B (controle)"):
            garde.verifier(passe)
    temoin = runner.ecrire_temoign_arret(tmp_path, garde, arret.value)
    assert re.fullmatch(r"humor_chain_commit_abort_\d{8}T\d{6}Z\.json", temoin.name)
    charge = json.loads(temoin.read_text(encoding="utf-8"))
    assert charge["event"] == "commit_guard_abort"
    assert charge["reason"] == str(arret.value)
    assert charge["commit_guard"]["passes"] == [
        "demarrage", "bras A (banc humour)", "bras B (controle)",
    ]
    assert charge["commit_guard"]["marge_minimale_go"] == 0.5
    assert charge["commit_guard"]["plancher_go"] == 20.0
    assert charge["commit_guard"]["plancher_phys_go"] == 4.0
    assert charge["generated_at"].endswith("+00:00")
    assert "pas un artefact" in charge["note"]


# --- 6. Refus au demarrage par la ligne de commande -----------------------------


def test_refus_au_demarrage_par_la_ligne_de_commande(tmp_path, monkeypatch, capsys):
    """Plancher absurde : sortie 4, un temoin, aucune annotation ni rapport.

    La cle n'existe pas (fichier absent) : sans la garde, la campagne se
    plaindrait de la cle et sortirait sur ``SystemExit``. La garde parle avant.
    """
    if runner.commit_status() is None:
        pytest.skip("memoire non mesurable sur ce systeme")
    monkeypatch.setattr(runner.chain, "annotate_items", _jamais_appelée("annoter"))
    monkeypatch.setattr(
        sys, "argv", _argv(tmp_path, "--min-commit-headroom-go", "1000000")
    )
    assert runner.main() == runner.EXIT_COMMIT_FLOOR
    _rien_de_livree(tmp_path)
    temoins = _temoins(tmp_path)
    assert len(temoins) == 1
    charge = json.loads(temoins[0].read_text(encoding="utf-8"))
    assert charge["commit_guard"]["passes"] == ["demarrage"]
    assert charge["commit_guard"]["plancher_go"] == 1000000.0
    sortie = capsys.readouterr().err
    assert "ARRET DE LA GARDE" in sortie
    assert "mesuree avant demarrage" in sortie


def test_refus_au_demarrage_par_la_ram_sur_la_ligne_de_commande(
    tmp_path, monkeypatch, capsys
):
    """Plancher de RAM absurde, plancher de commit desarme."""
    if runner.commit_status() is None or runner.commit_status().phys_avail_gb is None:
        pytest.skip("RAM disponible non mesurable sur ce systeme")
    monkeypatch.setattr(runner.chain, "annotate_items", _jamais_appelée("annoter"))
    monkeypatch.setattr(
        sys,
        "argv",
        _argv(
            tmp_path,
            "--min-commit-headroom-go", "0",
            "--min-phys-avail-go", "1000000",
        ),
    )
    assert runner.main() == runner.EXIT_COMMIT_FLOOR
    _rien_de_livree(tmp_path)
    charge = json.loads(_temoins(tmp_path)[0].read_text(encoding="utf-8"))
    assert charge["commit_guard"]["plancher_go"] == 0.0
    assert charge["commit_guard"]["plancher_phys_go"] == 1000000.0
    assert "RAM physique disponible" in charge["reason"]
    assert "ARRET DE LA GARDE" in capsys.readouterr().err


# --- 7. L'arret tombe entre deux passes ------------------------------------------


def test_arret_entre_deux_passes(tmp_path, monkeypatch):
    """Bras A tourne, bras B ne commence pas : sortie 4, temoin, rien de livree."""
    appels, mesure = _campagne_hors_reseau(monkeypatch, [40.0, 40.0, 14.7])
    monkeypatch.setattr(sys, "argv", _argv(tmp_path))
    assert runner.main() == runner.EXIT_COMMIT_FLOOR
    assert len(appels) == 1                     # bras A a commence ; bras B non
    _rien_de_livree(tmp_path)
    temoins = _temoins(tmp_path)
    assert len(temoins) == 1
    charge = json.loads(temoins[0].read_text(encoding="utf-8"))
    assert charge["commit_guard"]["passes"] == [
        "demarrage", "bras A (banc humour)", "bras B (controle)",
    ]
    assert "bras B (controle)" in charge["reason"]
    # Aucune mesure pendant une passe : la passe en cours n'est jamais interrompue.
    assert not any(mesure.journal)


def test_arret_avant_la_premiere_passe(tmp_path, monkeypatch):
    """Famine declenchee entre le demarrage et le bras A : aucune passe ne commence."""
    appels, mesure = _campagne_hors_reseau(monkeypatch, [40.0, 14.7])
    monkeypatch.setattr(sys, "argv", _argv(tmp_path))
    assert runner.main() == runner.EXIT_COMMIT_FLOOR
    assert appels == []
    _rien_de_livree(tmp_path)
    charge = json.loads(_temoins(tmp_path)[0].read_text(encoding="utf-8"))
    assert charge["commit_guard"]["passes"] == ["demarrage", "bras A (banc humour)"]
    assert not any(mesure.journal)


# --- 8. La garde se desarme quand il n'y a rien a garder --------------------------


def test_garde_desarmee_planchers_nuls_ou_reanalyse(tmp_path, monkeypatch):
    vus: list = []
    monkeypatch.setattr(
        runner, "_campagne", lambda args, out_dir, garde: vus.append(garde) or 0
    )
    monkeypatch.setattr(runner, "GardeCommit", _jamais_appelée("construire la garde"))
    monkeypatch.setattr(
        sys,
        "argv",
        _argv(tmp_path, "--min-commit-headroom-go", "0", "--min-phys-avail-go", "0"),
    )
    assert runner.main() == 0
    monkeypatch.setattr(
        sys, "argv", _argv(tmp_path, "--reuse-annotations", str(tmp_path / "a.jsonl"))
    )
    assert runner.main() == 0
    assert vus == [None, None]
    _rien_de_livree(tmp_path)


def test_une_jambe_desarmee_laisse_la_garde_construite(tmp_path, monkeypatch):
    """Un seul plancher nul : la garde existe encore, l'autre jambe agit."""
    vus: list = []
    monkeypatch.setattr(
        runner, "_campagne", lambda args, out_dir, garde: vus.append(garde) or 0
    )

    def fabrique(plancher_go: float, plancher_phys_go: float) -> GARDE_REELLE:
        return GARDE_REELLE(plancher_go, plancher_phys_go, status_fn=_mesure([40.0]))

    monkeypatch.setattr(runner, "GardeCommit", fabrique)
    for option, attendu in (
        ("--min-commit-headroom-go", (0.0, 4.0)),
        ("--min-phys-avail-go", (20.0, 0.0)),
    ):
        monkeypatch.setattr(sys, "argv", _argv(tmp_path, option, "0"))
        assert runner.main() == 0
        garde = vus[-1]
        assert isinstance(garde, GARDE_REELLE), option
        assert (garde.plancher_go, garde.plancher_phys_go) == attendu


# --- 9. Cablage -------------------------------------------------------------------


def _fonction(source: str, nom: str) -> ast.FunctionDef:
    return next(
        noeud for noeud in ast.parse(source).body
        if isinstance(noeud, ast.FunctionDef) and noeud.name == nom
    )


def _blocs(fonction: ast.Call):
    """Toutes les listes d'instructions du corps de ``fonction`` (imbrication comprise)."""
    for noeud in ast.walk(fonction):
        for attr in ("body", "orelse", "finalbody"):
            bloc = getattr(noeud, attr, None)
            if isinstance(bloc, list) and bloc and isinstance(bloc[0], ast.stmt):
                yield bloc


def _nom_de_l_appel(instr: ast.stmt) -> str | None:
    """Nom de la fonction appelee par une instruction qui n'est qu'un appel."""
    appel = getattr(instr, "value", None)
    if not isinstance(appel, ast.Call):
        return None
    fonction = appel.func
    if isinstance(fonction, ast.Attribute):
        return fonction.attr
    if isinstance(fonction, ast.Name):
        return fonction.id
    return None


def _passe_mesuree(bloc: list[ast.stmt], rang: int) -> str | None:
    """Nom de la passe mesuree par l'instruction ``bloc[rang]``, si c'est une mesure."""
    instr = bloc[rang]
    if not isinstance(instr, ast.Expr) or _nom_de_l_appel(instr) != "_avant_passe":
        return None
    arguments = instr.value.args
    if (
        len(arguments) != 2
        or not isinstance(arguments[0], ast.Name)
        or arguments[0].id != "garde"
        or not isinstance(arguments[1], ast.Constant)
    ):
        return None
    return arguments[1].value


def test_chaque_passe_reseau_commence_juste_apres_une_mesure():
    """Une passe = un ou plusieurs appels reseau consecutifs ; elle s'ouvre sur une mesure."""
    mesures: list[tuple[int, str]] = []
    appels = 0
    for bloc in _blocs(_fonction(_source(), "_campagne")):
        rang = 0
        while rang < len(bloc):
            if _nom_de_l_appel(bloc[rang]) not in APPELS_RESEAU:
                rang += 1
                continue
            debut = rang
            while rang < len(bloc) and _nom_de_l_appel(bloc[rang]) in APPELS_RESEAU:
                rang += 1
            appels += rang - debut
            assert debut > 0, f"appel reseau sans mesure avant : ligne {bloc[debut].lineno}"
            mesure = _passe_mesuree(bloc, debut - 1)
            assert mesure is not None, (
                f"appel reseau sans mesure juste avant : ligne {bloc[debut].lineno}"
            )
            mesures.append((bloc[debut].lineno, mesure))
    assert appels == 6        # cinq passes ; celle du corpus CC0 telecharge puis annote
    assert [nom for _, nom in sorted(mesures)] == PASSES_ATTENDUES


def test_main_rattache_l_arret_au_demarrage_et_en_cours_de_campagne():
    principale = _fonction(_source(), "main")
    essais = [n for n in ast.walk(principale) if isinstance(n, ast.Try)]
    assert len(essais) == 2
    for essai in essais:
        assert len(essai.handlers) == 1
        gestionnaire = essai.handlers[0]
        assert getattr(gestionnaire.type, "id", None) == "CommitGuardAbort"
        corps = gestionnaire.body
        assert len(corps) == 1 and isinstance(corps[0], ast.Return)
        assert _nom_de_l_appel(corps[0]) == "_arret_de_la_garde"


def test_le_rapport_de_campagne_porte_la_telemetrie_de_la_garde():
    assert '"commit_guard": (None if garde is None else garde.telemetrie()),' in _source()
