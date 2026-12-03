"""Tests de la couche pure de la mesure du checkout (#29743).

Ces tests etaient dans `test_measure_checkout_p90.py`, qui atteignait 935
lignes -- au-dessus du plafond des 800 lignes que le cliquet des scripts
neufs (#26364) oppose. La couche pure a ete extraite dans
`scripts/ci/checkout_mesure.py` ; ses tests la suivent ici.

Aucun test ne touche le reseau : ce sont des fonctions pures.
"""
from __future__ import annotations

import sys
from pathlib import Path

CI_DIR = Path(__file__).resolve().parents[1] / "ci"
sys.path.insert(0, str(CI_DIR))

import checkout_mesure as cm  # noqa: E402


def _step(name: str, start: str, end: str) -> dict:
    return {"name": name, "started_at": start, "completed_at": end}


def test_percentile_interpole_sur_une_liste_triee() -> None:
    # La regle de l'instrument est `index = int(fraction * (n - 1))`, donc
    # un p90 sur quatre valeurs est la **troisieme** (index 2), et un median
    # la deuxieme (index 1). Elle n'est pas changee ici : la changer
    # rendrait les mesures anterieures non comparables.
    assert cm.percentile([1.0, 2.0, 3.0, 4.0], 0.9) == 3.0
    assert cm.percentile([1.0, 2.0, 3.0, 4.0], 0.5) == 2.0


def test_percentile_ordonne_avant_de_prendre() -> None:
    # Sans tri, l'index 1 de [1, 4, 2, 3] rendrait 4.0 ; avec le tri, il
    # rend 2.0. C'est le tri qui rend la mesure juste.
    assert cm.percentile([1.0, 4.0, 2.0, 3.0], 0.5) == 2.0


def test_percentile_d_une_liste_vide_vaut_zero() -> None:
    assert cm.percentile([], 0.9) == 0.0


def test_minutes_calcule_la_duree_entre_deux_horodatages() -> None:
    assert cm.minutes("2026-11-09T20:00:00Z", "2026-11-09T20:01:30Z") == 1.5


def test_minutes_rend_none_si_la_fin_precede_le_debut() -> None:
    assert cm.minutes("2026-11-09T20:05:00Z", "2026-11-09T20:00:00Z") is None


def test_minutes_rend_none_sans_horodatage() -> None:
    assert cm.minutes(None, "2026-11-09T20:00:00Z") is None
    assert cm.minutes("2026-11-09T20:00:00Z", None) is None


def test_l_etape_de_checkout_est_reconnue() -> None:
    steps = [_step("Checkout repository", "2026-11-09T20:00:00Z", "2026-11-09T20:01:00Z")]
    assert cm.step_minutes(steps, cm.CHECKOUT_NAMES) == 1.0


def test_l_etape_de_heal_est_reconnue() -> None:
    steps = [
        _step(
            "Purger un work dir reutilise au graphe incomplet (#15387)",
            "2026-11-09T20:00:00Z",
            "2026-11-09T20:02:00Z",
        )
    ]
    assert cm.step_minutes(steps, cm.HEAL_NAMES) == 2.0


def test_le_nom_de_heal_sans_son_numero_d_issue_est_reconnu() -> None:
    # le marqueur est le debut du nom : la queue peut changer sans que la
    # mesure perde son objet.
    steps = [
        _step(
            "Purger un work dir reutilise",
            "2026-11-09T20:00:00Z",
            "2026-11-09T20:02:00Z",
        )
    ]
    assert cm.step_minutes(steps, cm.HEAL_NAMES) == 2.0


def test_une_etape_inconnue_rend_none() -> None:
    steps = [_step("Set up Python", "2026-11-09T20:00:00Z", "2026-11-09T20:00:30Z")]
    assert cm.step_minutes(steps, cm.CHECKOUT_NAMES) is None
    assert cm.step_minutes(steps, cm.HEAL_NAMES) is None


def test_une_liste_d_etapes_vide_rend_none() -> None:
    assert cm.step_minutes([], cm.CHECKOUT_NAMES) is None
    assert cm.step_minutes(None, cm.HEAL_NAMES) is None


def _run(run_id: int, second: int, name: str = "A") -> dict:
    """Un run comme l'API les rend, a une seconde donnee."""
    from datetime import datetime, timedelta, timezone

    instant = datetime(2026, 11, 1, tzinfo=timezone.utc) + timedelta(seconds=second)
    return {"id": run_id, "name": name, "created_at": instant.strftime(cm.FMT)}


def test_le_tirage_est_sans_remise_et_reproductible() -> None:
    runs = [_run(i, i) for i in range(100)]
    premier = cm.draw_sample(runs, 10, 1)
    assert [r["id"] for r in premier] == [r["id"] for r in cm.draw_sample(runs, 10, 1)]
    assert [r["id"] for r in premier] != [r["id"] for r in cm.draw_sample(runs, 10, 2)]
    assert len({r["id"] for r in premier}) == 10
    # Un tirage plus grand que la population rend toute la population.
    assert len(cm.draw_sample(runs, 100, 1)) == 100
    assert len(cm.draw_sample(runs, 500, 1)) == 100
    assert cm.draw_sample([], 5, 1) == []


def test_l_intervalle_bootstrap_est_reproductible_et_encadre_la_mediane() -> None:
    import statistics

    per_run = [[0.1, 0.2], [0.3], [0.5, 0.4], [0.2]]
    mediane = statistics.median([value for group in per_run for value in group])
    premier = cm.bootstrap_median_ci(per_run, 11)
    assert premier == cm.bootstrap_median_ci(per_run, 11)
    assert premier[0] <= mediane <= premier[1]
    assert cm.bootstrap_median_ci([[0.5]], 11) is None
    assert cm.bootstrap_median_ci([[], []], 11) is None


def test_le_pool_de_job_se_lit_dans_les_labels_et_non_dans_le_nom_du_runner():
    # Le `runner_name` porte le nom AFFICHE du runner ; il disparait ou
    # change de forme. Le `labels` porte la REQUETE de runner : c'est ce qui
    # dit si le job a demande le parc local ou l'offre hebergee.
    assert cm.pool_de_job({"labels": ["self-hosted", "coursia-ephemeral"]}) == "self-hosted"
    assert cm.pool_de_job({"labels": ["ubuntu-latest"]}) == "hebergement"
    assert cm.pool_de_job({"labels": []}) == "inconnu"
    assert cm.pool_de_job({}) == "inconnu"
    assert cm.pool_de_job({"labels": None}) == "inconnu"
    # Un runner affiche "GitHub Actions" mais qui demande le parc local :
    # c'est la requete qui fait foi.
    assert (
        cm.pool_de_job({"labels": ["self-hosted"], "runner_name": "GitHub Actions 123"})
        == "self-hosted"
    )
    # La casse ne change pas le verdict.
    assert cm.pool_de_job({"labels": ["Self-Hosted"]}) == "self-hosted"


def test_le_verdict_du_critere_distingue_un_seuil_franchi_d_un_seuil_franchissable():
    # Mediane sous le seuil -> atteint, et un IC95 qui l'exclut rend le
    # verdict solide.
    assert cm.verdict_critere(0.05, 0.10, [0.02, 0.08])["verdict"] == "ATTEINT"
    assert "tient" in cm.verdict_critere(0.05, 0.10, [0.02, 0.08])["robustesse"]
    # Mediane au-dessus du seuil -> non atteint.
    assert cm.verdict_critere(0.32, 0.10, [0.19, 0.63])["verdict"] == "NON ATTEINT"
    # L'IC95 EXCLUT le seuil par le haut (sa borne basse est au-dessus du
    # seuil) : le verdict "non atteint" est alors solide, meme si la mediane
    # est proche. C'est le cas mesure le 30/11 sur les jobs qui ont une
    # etape de checkout : mediane 32,1 %, IC95 [19,4 % ; 63,5 %], seuil
    # 10 % -- la borne basse vaut presque le double du seuil.
    solide = cm.verdict_critere(0.32, 0.10, [0.194, 0.635])
    assert solide["verdict"] == "NON ATTEINT"
    assert "par le haut" in solide["robustesse"]
    assert "tient" in solide["robustesse"]
    # L'IC95 CONTIENT le seuil : le verdict ne tient dans aucun sens. C'est
    # le cas de la population "tous les jobs" le 30/11 : mediane 10,8 %,
    # IC95 [0 % ; 19 %] contre un seuil de 10 %.
    flou = cm.verdict_critere(0.108, 0.10, [0.0, 0.19])
    assert flou["verdict"] == "NON ATTEINT"
    assert "ne tient pas" in flou["robustesse"]
    # Aucune part mesuree -> indetermponible, jamais un vert par defaut.
    assert cm.verdict_critere(None, 0.10)["verdict"] == "INDETERMINABLE"
    assert cm.verdict_critere(None, 0.10)["statut_conclusion"] == "INDETERMINABLE"
    # Sans IC95 et sans contexte, la mediane se lit mais la conclusion n'est
    # pas etablie : la robustesse le dit au lieu de disparaitre.
    sans_ic95 = cm.verdict_critere(0.05, 0.10, None)
    assert sans_ic95["verdict"] == "ATTEINT"
    assert sans_ic95["statut_conclusion"] == "NON ETABLI"
    assert "aucun IC95" in sans_ic95["robustesse"]
    assert sans_ic95["lecture_mediane_seule"] == "ATTEINT"


def test_le_critere_distingue_une_population_exhaustive_d_une_population_trop_petite():
    """Les deux lectures OPPOSEES de l'absence d'intervalle (#29743).

    Sans intervalle, le verdict seul ne disait pas si le critere etait
    decidable (population exhaustive) ou s'il ne l'etait pas (population trop
    petite). La fonction rend maintenant la distinction, et la robustesse
    l'ecrit.
    """
    # Population EXHAUSTIVE : la mediane est celle de toute la population,
    # le critere est decidable, aucun IC95 n'est requis.
    exhaustif = cm.verdict_critere(
        0.05, 0.10, None, population_exhaustive=True, taille_population=1
    )
    assert exhaustif["verdict"] == "ATTEINT"
    assert exhaustif["statut_conclusion"] == "ETABLI"
    assert "exhaustive" in exhaustif["robustesse"]

    # Population TROP PETITE : une seule part ne conclut rien, et la sortie
    # le dit. Le verdict ne peut pas laisser croire a une mesure etablie.
    petit = cm.verdict_critere(0.05, 0.10, None, taille_population=1)
    assert petit["verdict"] == "INDETERMINABLE"
    assert petit["statut_conclusion"] == "NON ETABLI"
    assert "trop petite" in petit["robustesse"]
    # La lecture mediane reste lisible, sans se faire passer pour une
    # conclusion.
    assert petit["lecture_mediane_seule"] == "ATTEINT"

    # Deux parts suffisent a la lecture, meme sans IC95 : le verdict porte
    # alors sur la mediane, et c'est le statut qui dit qu'il n'est pas etabli.
    deux = cm.verdict_critere(0.32, 0.10, None, taille_population=2)
    assert deux["verdict"] == "NON ATTEINT"
    assert deux["statut_conclusion"] == "NON ETABLI"
