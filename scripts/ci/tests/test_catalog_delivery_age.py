"""Tests de `scripts/ci/catalog_delivery_age.py`.

Hors reseau : la mesure se fait sur un depot git **temporaire** construit
par le test lui-meme. Aucun appel a l'API GitHub, aucun checkout du depot
reel.

Le controle cle est le **fail-CLOSED** : un instrument qui ne sait pas
mesurer (ref illisible) doit rendre un code **2**, jamais un « promesse
tenue ». Un exit 0 par defaut transformerait une panne de mesure en
certitude de publication.
"""

from __future__ import annotations

import json
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import SimpleNamespace

import pytest

CI_DIR = Path(__file__).resolve().parents[1]
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import catalog_delivery_age as organ  # noqa: E402

NOW = datetime(2026, 12, 16, 15, 50, 0, tzinfo=timezone.utc)


def _git(repo: Path, *args: str, when: datetime | None = None) -> str:
    env = None
    if when is not None:
        env = {
            "GIT_AUTHOR_DATE": when.isoformat(),
            "GIT_COMMITTER_DATE": when.isoformat(),
            "PATH": "/usr/bin:/bin:/usr/local/bin",
            "HOME": str(repo),
        }
    done = subprocess.run(
        ["git", *args],
        cwd=repo,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
        check=False,
    )
    if done.returncode != 0:
        raise AssertionError(f"git {' '.join(args)} : {done.stderr}")
    return done.stdout


@pytest.fixture()
def repo(tmp_path: Path) -> Path:
    """Depot git minimal avec un atterrissage de la livraison, date fixe."""
    _git(tmp_path, "init", "-q", "-b", "main")
    _git(tmp_path, "config", "user.email", "test@example.invalid")
    _git(tmp_path, "config", "user.name", "test")
    _git(tmp_path, "commit", "-q", "--allow-empty", "-m", "premier commit")
    _git(
        tmp_path,
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        "chore(catalog): scheduled auto-regenerate (#31479)",
        when=NOW - timedelta(days=5),
    )
    return tmp_path


def test_le_dernier_atterrissage_est_relu_dans_le_depot(repo: Path) -> None:
    landing = organ.last_landing_date(str(repo), "main")
    assert landing is not None
    assert landing.date() == (NOW - timedelta(days=5)).date()


def test_un_sujet_qui_ne_correspond_pas_ne_produit_pas_atterrissage(repo: Path) -> None:
    assert organ.last_landing_date(str(repo), "main", pattern="chore(autre)") is None


def test_le_titre_long_du_vehicule_est_un_sujet_d_atterrissage(repo: Path) -> None:
    # Suffixe verifie du vehicule #31479 : le titre long reste un atterrissage.
    _git(
        repo,
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        "chore(catalog): scheduled auto-regenerate (long-lived PR)",
        when=NOW - timedelta(hours=1),
    )
    landing = organ.last_landing_date(str(repo), "main")
    assert landing is not None
    assert landing.date() == (NOW - timedelta(hours=1)).date()


def test_un_corps_qui_cite_le_titre_n_est_pas_un_atterrissage(repo: Path) -> None:
    # Contre-exemple 1 : le commit ne fait que CITER le titre du vehicule dans
    # son corps. `--grep` de git filtrerait sur le message complet et lirait
    # ce commit comme un atterrissage recent ; la date VIEILLE doit rester
    # celle qui est retenue.
    _git(
        repo,
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        "docs(catalog): note sur la publication quotidienne",
        "-m",
        "Ce commit cite chore(catalog): scheduled auto-regenerate dans son corps.",
        when=NOW - timedelta(hours=1),
    )
    landing = organ.last_landing_date(str(repo), "main")
    assert landing is not None
    assert landing.date() == (NOW - timedelta(days=5)).date()


def test_un_revert_qui_cite_le_titre_n_est_pas_un_atterrissage(repo: Path) -> None:
    # Contre-exemple 2 : un `Revert` qui reporterait le titre du vehicule
    # n'est pas un atterrissage de la livraison.
    _git(
        repo,
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        'Revert "chore(catalog): scheduled auto-regenerate (#31479)"',
        when=NOW - timedelta(hours=1),
    )
    landing = organ.last_landing_date(str(repo), "main")
    assert landing is not None
    assert landing.date() == (NOW - timedelta(days=5)).date()


def test_le_verdict_ne_pas_promettre_une_mention(repo: Path) -> None:
    # Le verdict, lui, doit rester « promesse rompue » : c'est la consequence
    # observable du defaut mesure (le corps qui cite le titre faisait passer
    # une livraison vieille de cinq jours en « PROMISE KEPT »).
    _git(
        repo,
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        "docs(catalog): note sur la publication quotidienne",
        "-m",
        "Ce commit cite chore(catalog): scheduled auto-regenerate dans son corps.",
        when=NOW - timedelta(hours=1),
    )
    code = organ.main(
        [
            "--repo",
            str(repo),
            "--ref",
            "main",
            "--max-age-days",
            "2",
            "--now",
            NOW.isoformat(),
            "--json",
        ]
    )
    assert code == organ.EXIT_BROKEN


def test_git_absent_rend_le_code_2_promis(
    repo: Path,
    monkeypatch,
    capsys,
) -> None:
    # Un git absent leve une OSError ; sans conversion, le code 2 promis
    # (fail-CLOSED) ne serait pas rendu.
    def _boom(*args, **kwargs):
        raise FileNotFoundError("git introuvable")

    monkeypatch.setattr(organ, "subprocess", SimpleNamespace(run=_boom))
    code = organ.main(
        [
            "--repo",
            str(repo),
            "--ref",
            "main",
            "--now",
            NOW.isoformat(),
        ]
    )
    assert code == organ.EXIT_INSTRUMENT
    assert "mesure impossible" in capsys.readouterr().out


def test_promesse_tenue_quand_le_dernier_atterrissage_est_recent() -> None:
    report = organ.evaluate(NOW - timedelta(hours=6), NOW, max_age_days=2)
    assert report["verdict"] == "PROMISE KEPT"
    assert report["exit_code"] == organ.EXIT_KEPT


def test_promesse_rompue_quand_le_dernier_atterrissage_est_vieux() -> None:
    report = organ.evaluate(NOW - timedelta(days=5, hours=16), NOW, max_age_days=2)
    assert report["verdict"] == "PROMISE BROKEN"
    assert report["exit_code"] == organ.EXIT_BROKEN
    assert report["age_days"] == pytest.approx(5.667, abs=0.01)


def test_aucun_atterrissage_est_une_promesse_rompue() -> None:
    report = organ.evaluate(None, NOW, max_age_days=2)
    assert report["verdict"] == "NO LANDING EVER"
    assert report["exit_code"] == organ.EXIT_BROKEN
    assert report["age_days"] is None


def test_le_seuil_est_la_frontiere_exacte() -> None:
    report = organ.evaluate(NOW - timedelta(days=2), NOW, max_age_days=2)
    assert report["verdict"] == "PROMISE KEPT"


def test_le_cli_rend_le_verdict_en_json(repo: Path) -> None:
    code = organ.main(
        [
            "--repo",
            str(repo),
            "--ref",
            "main",
            "--max-age-days",
            "2",
            "--now",
            NOW.isoformat(),
            "--json",
        ]
    )
    assert code == organ.EXIT_BROKEN


def test_le_cli_rend_une_promesse_tenue_si_le_dernier_atterrissage_est_recent(
    repo: Path,
) -> None:
    _git(
        repo,
        "commit",
        "-q",
        "--allow-empty",
        "-m",
        "chore(catalog): scheduled auto-regenerate (#31999)",
        when=NOW - timedelta(hours=1),
    )
    code = organ.main(
        [
            "--repo",
            str(repo),
            "--ref",
            "main",
            "--max-age-days",
            "2",
            "--now",
            NOW.isoformat(),
            "--json",
        ]
    )
    assert code == organ.EXIT_KEPT


def test_un_ref_illisible_rend_l_instrument_incomplet_pas_une_promesse_tenue(
    repo: Path,
) -> None:
    # Fail-CLOSED : une mesure impossible ne vaut pas « promesse tenue ».
    code = organ.main(
        [
            "--repo",
            str(repo),
            "--ref",
            "ref/qui/nexiste/pas",
            "--now",
            NOW.isoformat(),
        ]
    )
    assert code == organ.EXIT_INSTRUMENT


def test_la_sortie_json_est_lisible_par_la_machine(repo: Path, capsys) -> None:
    organ.main(
        [
            "--repo",
            str(repo),
            "--ref",
            "main",
            "--now",
            NOW.isoformat(),
            "--json",
        ]
    )
    payload = json.loads(capsys.readouterr().out.strip())
    assert payload["verdict"] == "PROMISE BROKEN"
    assert payload["max_age_days"] == 2.0


def test_le_workflow_distingue_le_code_127_de_la_promesse_rompue() -> None:
    """127 = outil absent : instrument incomplet, PAS promesse rompue.

    Le pas du cron lit le code de retour de l'organe. Si 127 (commande
    introuvable) tombait dans la branche « promesse rompue », un defaut
    d'outillage serait diagnostique comme une defaillance de publication --
    le faux le plus couteux de cet instrument.
    """
    racine = Path(__file__).resolve().parents[3]
    workflow = (racine / ".github/workflows/catalog-cron.yml").read_text(
        encoding="utf-8"
    )
    assert "The daily promise -- did the last delivery land?" in workflow
    bloc = workflow.split("The daily promise -- did the last delivery land?", 1)[1]
    bloc = bloc.split("\n      - name:", 1)[0]

    paires: list[tuple[str, str]] = []
    condition = ""
    for ligne in bloc.splitlines():
        epure = ligne.strip()
        if epure.startswith("if ") and epure.endswith("then"):
            condition = epure
        elif "::error title=Catalog promise::" in epure:
            paires.append((condition, epure))

    assert len(paires) == 2, "le pas doit distinguer deux diagnostics"
    (condition_incomplet, message_incomplet), (condition_rompu, message_rompu) = paires
    assert "instrument incomplet" in message_incomplet
    assert "ne tient pas sa promesse" in message_rompu
    assert "127" in condition_incomplet, "le code 127 doit etre lu comme un instrument incomplet"
    assert "127" not in condition_rompu, "le code 127 ne doit pas etre lu comme une promesse rompue"
