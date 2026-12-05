"""Garde de commit du runner de la chaine humour : l'arret tombe entre deux passes.

Ce que ce test prouve
---------------------
  1. **Une seule mesure** : la garde du runner est celle d'ICT-25
     (``ict25_commit_guard``) -- meme fonction de mesure, meme exception, meme
     plancher par defaut. Rien n'est reimplemente ici.
  2. **Au-dessus du plancher, la passe passe** ; a egalite exacte aussi (le
     plancher est un « strictement inferieur » : 4,0 Go de marge est une
     machine qui a encore le plancher).
  3. **Sous le plancher, arret** : exception portant la marge mesuree, le
     plancher et le nom de la passe qui n'aura pas lieu.
  4. **Non mesurable n'est pas un refus** : sans mesure (ni Windows ni Linux),
     rien ne s'arrete, et l'avertissement n'est imprime qu'une fois.
  5. **Un arret laisse un temoin, jamais un artefact** : le fichier temoin
     porte la marge de chaque mesure, et son nom ne se confond avec aucun
     livrable de campagne.
  6. **Refus au demarrage, par la ligne de commande** : plancher absurde, ni
     cle ni reseau ni modele -- sortie 4, un temoin, aucune annotation, aucun
     rapport. La cle manque et la campagne ne s'en plaint pas : la garde
     parle avant.
  7. **L'arret tombe entre deux passes** : bras A tourne, bras B ne commence
     pas ; aucune passe n'est interrompue, et aucune mesure n'est prise
     pendant une passe.
  8. **La garde se desarme** seulement quand il n'y a rien a garder : plancher
     nul, ou re-analyse hors ligne (``--reuse-annotations``).
  9. **Cablage** : chaque passe reseau de la campagne commence juste apres une
     mesure, et ``main`` rattache l'arret aux deux endroits ou il peut tomber
     (demarrage, cours de campagne).

Les passes reseau sont remplacees par des passes fictives : aucun modele,
aucun endpoint, aucune cle ne sont requis. La mesure de la marge est injectee,
donc aucune famine reelle n'est provoquee.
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


def _mesure(disponibles_go, plafond_go: float = 80.0):
    """Rend une fonction de mesure ; la derniere marge persiste (famine qui dure).

    Chaque appel est trace avec l'etat « en passe » du moment : une mesure prise
    pendant une passe serait une mesure prise au mauvais endroit.
    """
    marges = list(disponibles_go)
    journal: list[bool] = []
    etat = {"en_passe": False}

    def status_fn():
        journal.append(bool(etat["en_passe"]))
        valeur = marges.pop(0) if len(marges) > 1 else marges[0]
        return organe.CommitStatus(int(valeur * GO), int(plafond_go * GO))

    status_fn.journal = journal  # type: ignore[attr-defined]
    status_fn.etat = etat  # type: ignore[attr-defined]
    return status_fn


def _garde_fictive(disponibles_go):
    """Fabrique de garde : ce que ``main`` construit, alimentee par ``_mesure``."""
    mesure = _mesure(disponibles_go)

    def fabrique(plancher_go: float) -> GARDE_REELLE:
        # Le plancher recu est celui du defaut de la ligne de commande.
        assert plancher_go == organe.DEFAULT_MIN_RUN_HEADROOM_GO
        return GARDE_REELLE(plancher_go, status_fn=mesure)

    fabrique.mesure = mesure  # type: ignore[attr-defined]
    return fabrique


class _AnnotateurFictif:
    """Aucune requete : le constructeur enregistre seulement ses arguments."""

    def __init__(self, **kwargs):
        self.kwargs = kwargs


def _campagne_hors_reseau(monkeypatch, disponibles_go):
    """Branche la campagne reelle sur des passes fictives et une garde alimentee.

    Rend l'etat des passes fictives : ``appels`` compte une entree par passe
    reseau qui a commence.
    """
    appels: list[str] = []
    fabrique = _garde_fictive(disponibles_go)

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
    assert GARDE_REELLE().plancher_go == organe.DEFAULT_MIN_RUN_HEADROOM_GO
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


# --- 2 et 3. Plancher : passe, arret, egalite ----------------------------------


def test_au_dessus_du_plancher_la_passe_passe(capsys):
    garde = GARDE_REELLE(4.0, status_fn=_mesure([20.0]))
    statut = garde.verifier("bras A (banc humour)")
    assert statut is not None and statut.avail_gb == 20.0
    assert garde.passes == ["bras A (banc humour)"]
    assert garde.marges_go == [20.0]
    message = capsys.readouterr().err
    assert "garde de commit avant bras A (banc humour) : 20.0 Go" in message


def test_sous_le_plancher_arret_avant_la_passe():
    garde = GARDE_REELLE(4.0, status_fn=_mesure([20.0, 0.5]))
    garde.verifier("bras A (banc humour)")
    with pytest.raises(organe.CommitGuardAbort) as arret:
        garde.verifier("bras B (controle)")
    raison = str(arret.value)
    assert "0.5 Go" in raison
    assert "plancher 4.0 Go" in raison
    assert "bras B (controle)" in raison
    # La mesure qui a arrete est tenue : elle survit dans la telemetrie.
    assert garde.passes == ["bras A (banc humour)", "bras B (controle)"]
    assert garde.telemetrie()["marge_minimale_go"] == 0.5


def test_a_egalite_exacte_au_plancher_pas_d_arret():
    garde = GARDE_REELLE(4.0, status_fn=_mesure([4.0]))
    statut = garde.verifier("demarrage")
    assert statut is not None and statut.avail_gb == garde.plancher_go


# --- 4. Non mesurable n'est pas un refus ----------------------------------------


def test_non_mesurable_n_arrete_rien_et_previent_une_fois(capsys):
    garde = GARDE_REELLE(4.0, status_fn=lambda: None)
    assert garde.verifier("demarrage") is None
    assert garde.verifier("bras A (banc humour)") is None
    sortie = capsys.readouterr()
    assert sortie.err.count("non mesurable") == 1
    telemetrie = garde.telemetrie()
    assert telemetrie["non_mesurable"] is True
    assert telemetrie["passes"] == []
    assert telemetrie["marge_minimale_go"] is None


# --- 5. Temoin d'arret, jamais un artefact --------------------------------------


def test_temoin_d_arret_porte_chaque_mesure(tmp_path):
    garde = GARDE_REELLE(4.0, status_fn=_mesure([20.0, 12.0, 0.5]))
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
    assert charge["commit_guard"]["plancher_go"] == 4.0
    assert charge["generated_at"].endswith("+00:00")
    assert "pas un artefact" in charge["note"]


# --- 6. Refus au demarrage par la ligne de commande -----------------------------


def test_refus_au_demarrage_par_la_ligne_de_commande(tmp_path, monkeypatch, capsys):
    """Plancher absurde : sortie 4, un temoin, aucune annotation ni rapport.

    La cle n'existe pas (fichier absent) : sans la garde, la campagne se
    plaindrait de la cle et sortirait sur ``SystemExit``. La garde parle avant.
    """
    if runner.commit_status() is None:
        pytest.skip("marge de commit non mesurable sur ce systeme")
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


# --- 7. L'arret tombe entre deux passes ------------------------------------------


def test_arret_entre_deux_passes(tmp_path, monkeypatch):
    """Bras A tourne, bras B ne commence pas : sortie 4, temoin, rien de livree."""
    appels, mesure = _campagne_hors_reseau(monkeypatch, [20.0, 20.0, 0.5])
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
    appels, mesure = _campagne_hors_reseau(monkeypatch, [20.0, 0.5])
    monkeypatch.setattr(sys, "argv", _argv(tmp_path))
    assert runner.main() == runner.EXIT_COMMIT_FLOOR
    assert appels == []
    _rien_de_livree(tmp_path)
    charge = json.loads(_temoins(tmp_path)[0].read_text(encoding="utf-8"))
    assert charge["commit_guard"]["passes"] == ["demarrage", "bras A (banc humour)"]
    assert not any(mesure.journal)


# --- 8. La garde se desarme quand il n'y a rien a garder --------------------------


def test_garde_desarmee_plancher_nul_ou_reanalyse(tmp_path, monkeypatch):
    vus: list = []
    monkeypatch.setattr(
        runner, "_campagne", lambda args, out_dir, garde: vus.append(garde) or 0
    )
    monkeypatch.setattr(runner, "GardeCommit", _jamais_appelée("construire la garde"))
    monkeypatch.setattr(sys, "argv", _argv(tmp_path, "--min-commit-headroom-go", "0"))
    assert runner.main() == 0
    monkeypatch.setattr(
        sys, "argv", _argv(tmp_path, "--reuse-annotations", str(tmp_path / "a.jsonl"))
    )
    assert runner.main() == 0
    assert vus == [None, None]
    _rien_de_livree(tmp_path)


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
