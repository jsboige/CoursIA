"""Temoins de l'agregat de montee des runners (`runner_warmup_agregat`).

L'agregat doit etre **falsifiable** : a partir du meme JSON d'analyse, il
rend la meme table. Et il doit **refuser** de rendre une table vide la ou
l'analyse est incomplete -- une table vide se lit comme « aucune montee »,
ce qui est une affirmation fausse.

Chaque temoin a un **controle negatif** : la condition qu'il epingle est
rompue dans une copie de l'entree, et l'agregat doit alors le dire.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import pytest

MODULE_PATH = Path(__file__).resolve().parents[1] / "ci" / "runner_warmup_agregat.py"
SPEC = importlib.util.spec_from_file_location("runner_warmup_agregat", MODULE_PATH)
mod = importlib.util.module_from_spec(SPEC)
assert SPEC.loader
SPEC.loader.exec_module(mod)


def _runner(nom, jobs, mesures, p50, p90, maximum, occupation=None):
    return {
        "runner_name": nom,
        "jobs": jobs,
        "timed_jobs": mesures,
        "incomplete_or_untimed_jobs": jobs - mesures,
        "timestamp_skew_jobs": 0,
        "skipped_jobs": 0,
        "cancelled_without_runner": 0,
        "timing_coverage": round(mesures / jobs, 6) if jobs else None,
        "queue_wait_minutes": {"p50": p50, "p90": p90, "max": maximum},
        "runtime_minutes": occupation or {"p50": 1.0, "p90": 2.0, "max": 3.0},
    }


def _analyse(runners):
    return {
        "window": {"since": "2026-12-31T04:45:00Z", "until": "2026-12-31T05:45:00Z",
                   "hours": 1.0},
        "denominators": {"runs": 12, "jobs": 40, "timed_jobs": 38,
                         "timing_coverage": 0.95},
        "by_runner": runners,
    }


def test_l_agregat_reporte_la_fenetre_et_les_denominateurs():
    """La fenetre et les denominateurs voyagent avec la table : une mesure
    sans fenetre n'est pas relisible."""
    agregat = mod.extraire(_analyse([_runner("a", 4, 4, 0.5, 1.0, 2.0)]))
    assert agregat["fenetre"]["hours"] == 1.0
    assert agregat["denominators"]["jobs"] == 40
    assert agregat["schema"] == mod.SCHEMA


def test_la_ligne_porte_le_denominateur_a_cote_du_percentile():
    """`jobs_mesures` accompagne chaque percentile : un p50 sans effectif
    n'est pas une mesure."""
    agregat = mod.extraire(_analyse([_runner("a", 10, 7, 0.5, 1.0, 2.0)]))
    ligne = agregat["runners"][0]
    assert ligne["jobs"] == 10
    assert ligne["jobs_mesures"] == 7
    assert ligne["couverture"] == 0.7
    assert ligne["montee_minutes"] == {"p50": 0.5, "p90": 1.0, "max": 2.0}


def test_le_motif_selectionne_le_jeu_reserve():
    """Le filtre porte sur le nom du runner : le jeu reserve se selectionne
    par `linux-main` (les slots du slot reserve sappellent
    `myia-ai-01-linux-main-1` et `-2`)."""
    analyse = _analyse([
        _runner("myia-ai-01-linux-main-1", 6, 6, 0.1, 0.2, 0.3),
        _runner("myia-po-2025-linux-ephemeral-2", 9, 9, 4.0, 5.0, 6.0),
    ])
    agregat = mod.extraire(analyse, "linux-main")
    assert [ligne["runner"] for ligne in agregat["runners"]] == ["myia-ai-01-linux-main-1"]
    assert agregat["motif"] == "linux-main"


def test_sans_motif_tous_les_runners_sont_rendus_par_effectif_decroissant():
    """L'ordre est deterministe : les runners les plus mesures d'abord."""
    analyse = _analyse([
        _runner("b", 3, 1, 0.1, 0.2, 0.3),
        _runner("a", 9, 9, 0.1, 0.2, 0.3),
        _runner("c", 5, 5, 0.1, 0.2, 0.3),
    ])
    agregat = mod.extraire(analyse)
    assert [ligne["runner"] for ligne in agregat["runners"]] == ["a", "c", "b"]


def test_un_percentile_absent_reste_absent_il_ne_vaut_pas_zero():
    """Une montee non mesuree reste `None` : la completer par zero
    transformerait « non mesure » en « instantane »."""
    analyse = _analyse([_runner("a", 2, 2, 0.5, 0.9, None)])
    ligne = mod.extraire(analyse)["runners"][0]
    assert ligne["montee_minutes"]["max"] is None
    assert ligne["montee_minutes"]["p50"] == 0.5


def test_une_analyse_incomplete_est_refusee_et_ne_rend_pas_de_table_vide():
    """CONTROLE NEGATIF : une analyse sans `by_runner` leve, elle ne rend
    pas une table vide -- une table vide se lit comme « aucune montee »."""
    with pytest.raises(mod.AgregatIncomplet):
        mod.extraire({"window": {}})
    with pytest.raises(mod.AgregatIncomplet):
        mod.extraire("pas un objet")


def test_le_document_de_l_organe_est_develope_sur_son_analyse():
    """`measure_runner_demand.py --output` ecrit un document a deux parties
    (`analysis` et `snapshot`) : l'agregat prend l'analyse, et un document
    qui ne porte que l'analyse passe tel quel."""
    analyse = _analyse([_runner("a", 2, 2, 0.5, 0.9, 1.0)])
    document = {"analysis": analyse, "snapshot": {"runs": []}}
    assert mod.sous_analyse(document) is analyse
    assert mod.sous_analyse(analyse) is analyse
    assert mod.sous_analyse({"pas": "une analyse"}) == {"pas": "une analyse"}


def test_le_motif_qui_ne_selectionne_rien_rend_une_table_vide_nommee():
    """Un filtre qui ne selectionne aucun runner rend une table vide, mais
    la fenetre et les denominateurs restent la -- le lecteur voit que la
    fenetre a bien ete mesuree."""
    analyse = _analyse([_runner("a", 2, 2, 0.5, 0.9, 1.0)])
    agregat = mod.extraire(analyse, "jamais-present")
    assert agregat["runners"] == []
    assert agregat["denominators"]["jobs"] == 40


def test_l_ecriture_est_rejouable_en_utf8_sans_bom(tmp_path):
    """L'artefact se relit tel qu'il a ete ecrit (le valeurs `None` JSON
    restent des `null`)."""
    agregat = mod.extraire(_analyse([_runner("a", 2, 2, 0.5, 0.9, None)]))
    chemin = tmp_path / "agregat.json"
    mod.ecrire(agregat, chemin)
    brut = chemin.read_bytes()
    assert not brut.startswith(b"\xef\xbb\xbf")
    relu = json.loads(brut.decode("utf-8"))
    assert relu == agregat


def test_la_cli_sort_en_2_sur_une_analyse_illisible(tmp_path):
    """CONTROLE NEGATIF : une entree illisible ou incomplete sort en 2, avec
    une raison sur stderr -- jamais un code 0 silencieux."""
    chemin = tmp_path / "analyse.json"
    chemin.write_text("{ pas du json", encoding="utf-8")
    code = mod.main(["--analyse", str(chemin)])
    assert code == 2
    chemin.write_text(json.dumps({"window": {}}), encoding="utf-8")
    assert mod.main(["--analyse", str(chemin)]) == 2
