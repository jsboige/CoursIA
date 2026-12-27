"""Le mode LECTURE de `gh_identity` : le jeton App de la lane (#17437 P1).

Ce que ces tests verrouillent :

1. le slug de l'App est **derive de la machine**, et l'App du coordinateur
   n'est jamais celle de la lane worker ;
2. le jeton n'est **jamais affiche** et ne transite **jamais par le disque** ;
3. le jeton d'**ecriture** n'est pas touche : `GH_TOKEN` est rendu a
   l'identique a la sortie du bloc de lecture ;
4. l'absence d'App est **memorisee** : un appel GH ne rouvre pas le coffre a
   chaque fois ;
5. la couche de lecture partagee (`coordination.gh_bulk`) passe bien l'env de
   lecture a ses sous-processus.

Aucun test ne touche le reseau : le jeton est fabrique par un fake.
"""
from __future__ import annotations

import os
import subprocess
import sys
import time
import types
from pathlib import Path

import pytest

RACINE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(RACINE / "scripts"))

import gh_identity  # noqa: E402


@pytest.fixture(autouse=True)
def _cache_vide(monkeypatch):
    """Chaque test repart d'un cache de jeton vide et d'un repli non annonce.

    `_LECTURE_ANNONCE` est un etat de module : un autre fichier de la suite
    qui appelle `lecture()` ou `read_env()` sans App le laisse a True, et le
    test d'annonce unique ne voit alors plus rien (rouge de main, #29640).

    `_APP_ID_MEMO` (memoire des lectures du coffre, #28114 I6) et le marqueur
    d'environnement `COURSIA_GH_APP_ABSENT` sont des etats de module et
    d'environnement : ils sont remis a zero, sinon un test qui laisse un
    coffre muet contaminerait les suivants.
    """
    gh_identity._LECTURE_JETON.clear()
    gh_identity._APP_ID_MEMO.clear()
    monkeypatch.delenv(gh_identity.APP_ABSENT_ENV, raising=False)
    monkeypatch.setattr(gh_identity, "_LECTURE_ANNONCE", False)
    yield
    gh_identity._LECTURE_JETON.clear()
    gh_identity._APP_ID_MEMO.clear()


@pytest.mark.parametrize("erreur", [OSError("indisponible"),
                                    subprocess.TimeoutExpired("forge", 120)])
def test_pem_en_echec_retombe_sur_le_coffre(monkeypatch, tmp_path, erreur):
    dossier = tmp_path / ".secrets" / "github-apps"
    dossier.mkdir(parents=True)
    (dossier / "lane.pem").write_text("test", encoding="utf-8")
    (dossier / "lane.json").write_text('{"id": "1"}', encoding="utf-8")
    def echec(*args, **kwargs):
        raise erreur
    monkeypatch.setattr(gh_identity.subprocess, "run", echec)
    monkeypatch.setattr(gh_identity, "_forge_depuis_le_coffre", lambda *args: "coffre")
    assert gh_identity.lecture_token("lane", key_dir=tmp_path) == "coffre"


def test_coffre_muet_est_borne_et_retombe_sur_l_identite_de_base(monkeypatch, capsys):
    """#30469 : un coffre qui ne repond pas ne tient plus l'appelant.

    `open_vault()` n'a pas d'echeance et lit le blob du Drive : mesure du
    2026-12-04, 182,3 s avant l'echec. La lecture bornee rend `None` (App ID
    absent), donc le repli sur l'identite de base s'applique.
    """
    module = types.ModuleType("agent_keyring")

    def open_vault(**kwargs):
        time.sleep(3)
        return object()

    module.open_vault = open_vault
    module.find_entry = lambda *args, **kwargs: None
    module.DEFAULT_GROUP = "Agents"
    monkeypatch.setitem(sys.modules, "agent_keyring", module)

    debut = time.monotonic()
    assert gh_identity._app_id_coffre("lane", timeout=0.2) is None
    ecoule = time.monotonic() - debut

    assert ecoule < 2.0, f"la lecture du coffre n'est pas bornee ({ecoule:.1f} s)"
    assert "coffre muet" in capsys.readouterr().err


def test_cache_distinct_par_depot(monkeypatch, tmp_path):
    monkeypatch.setattr(gh_identity, "_app_id_coffre", lambda slug: "1")
    monkeypatch.setattr(gh_identity, "_forge_depuis_le_coffre", lambda slug, app_id, repo: repo)
    assert gh_identity.lecture_token("lane", "a/un", tmp_path) == "a/un"
    assert gh_identity.lecture_token("lane", "a/deux", tmp_path) == "a/deux"


def test_read_env_annonce_le_repli_une_seule_fois(monkeypatch, capsys):
    monkeypatch.setattr(gh_identity, "_LECTURE_ANNONCE", False)
    monkeypatch.setattr(gh_identity, "lecture_token", lambda: None)
    gh_identity.read_env({})
    assert capsys.readouterr().err.count("pas de jeton App exploitable") == 1
    with gh_identity.lecture():
        pass
    assert capsys.readouterr().err == ""


# --- 1. le slug de l'App ----------------------------------------------------

@pytest.mark.parametrize(("machine", "attendu"), [
    ("myia-ai-01", "coursia-lane-ai-01"),
    ("myia-po-2025", "coursia-lane-po-2025"),
    ("myia-po-2028", "coursia-lane-po-2028"),
    ("myia-web1", "coursia-lane-web1"),
])
def test_le_slug_de_ta_app_vient_de_la_machine(machine, attendu):
    assert gh_identity.app_slug(machine) == attendu


def test_le_slug_ignore_le_nom_de_domaine():
    assert gh_identity.app_slug("myia-po-2024.corp.local") == "coursia-lane-po-2024"


def test_l_app_du_coordinateur_n_est_pas_celle_de_la_lane_worker():
    """L'App du coordinateur porte sa voix ; elle ne se lit pas (#17437 Q187)."""
    assert gh_identity.COORDINATOR_LANE_APP_LOGIN != "coursia-lane-ai-01[bot]"
    assert gh_identity.app_slug("myia-ai-01") != gh_identity.COORDINATOR_APP_SLUG \
        if hasattr(gh_identity, "COORDINATOR_APP_SLUG") else True


# --- 2. le jeton ne sort jamais ---------------------------------------------

def test_le_jeton_ne_sort_jamais_de_l_organe(monkeypatch, capsys):
    """Le jeton forge n'est ni affiche ni ecrit : il vit en memoire."""
    monkeypatch.setattr(gh_identity, "_forge_depuis_le_coffre",
                        lambda slug, app_id, repo: "ghs_jeton_secret")
    monkeypatch.setattr(gh_identity, "_app_id_coffre", lambda slug: "5036190")
    jeton = gh_identity.lecture_token("coursia-lane-ai-01")
    assert jeton == "ghs_jeton_secret"
    capture = capsys.readouterr()
    assert "ghs_jeton_secret" not in capture.out
    assert "ghs_jeton_secret" not in capture.err


def test_le_jeton_est_memorise_et_ne_se_reforge_pas(monkeypatch):
    appels: list[str] = []

    def _forge(slug, app_id, repo):
        appels.append(slug)
        return "ghs_jeton"

    monkeypatch.setattr(gh_identity, "_forge_depuis_le_coffre", _forge)
    monkeypatch.setattr(gh_identity, "_app_id_coffre", lambda slug: "1")
    premier = gh_identity.lecture_token("coursia-lane-ai-01")
    second = gh_identity.lecture_token("coursia-lane-ai-01")
    assert premier == second == "ghs_jeton"
    assert len(appels) == 1


# --- 3. l'ecriture n'est pas touchee ---------------------------------------

def test_le_bloc_de_lecture_rend_l_environnement(monkeypatch):
    monkeypatch.setattr(gh_identity, "lecture_token", lambda *a, **k: "ghs_app")
    os.environ["GH_TOKEN"] = "ghs_partage"
    try:
        with gh_identity.lecture():
            assert os.environ["GH_TOKEN"] == "ghs_app"
        assert os.environ["GH_TOKEN"] == "ghs_partage"
    finally:
        os.environ.pop("GH_TOKEN", None)


def test_le_bloc_de_lecture_restaure_l_absence_de_jeton(monkeypatch):
    monkeypatch.setattr(gh_identity, "lecture_token", lambda *a, **k: "ghs_app")
    os.environ.pop("GH_TOKEN", None)
    with gh_identity.lecture():
        assert os.environ["GH_TOKEN"] == "ghs_app"
    assert "GH_TOKEN" not in os.environ


def test_le_jeton_d_ecriture_ne_depend_pas_du_jeton_app(monkeypatch):
    """`resolve_write_token` resout `jsboige` en ECARTANT `GH_TOKEN` : le
    jeton App ne peut donc pas se substituer a l'ecriture par accident."""
    from coordination import post_dossier

    monkeypatch.setenv("GH_TOKEN", "ghs_app")
    vu: dict[str, str] = {}

    def _fake_run(cmd, **kwargs):
        vu["env"] = kwargs.get("env") or {}
        class _P:
            returncode = 0
            stdout = "ghs_jsboige\n"
            stderr = ""
        return _P()

    monkeypatch.setattr(post_dossier.subprocess, "run", _fake_run)
    assert post_dossier.resolve_write_token() == "ghs_jsboige"
    assert "GH_TOKEN" not in vu["env"]


# --- 4. l'absence d'App est memorisee et dite --------------------------------

def test_absence_d_app_memorisee(monkeypatch):
    """Sans App, l'organe ne rouvre pas le coffre a chaque appel."""
    ouvertures: list[str] = []

    def _coffre(slug):
        ouvertures.append(slug)
        return None

    monkeypatch.setattr(gh_identity, "_app_id_coffre", _coffre)
    assert gh_identity.lecture_token("coursia-lane-ai-01") is None
    assert gh_identity.lecture_token("coursia-lane-ai-01") is None
    assert len(ouvertures) == 1


def test_absence_d_app_annoncee_une_seule_fois(monkeypatch, capsys):
    monkeypatch.setattr(gh_identity, "lecture_token", lambda *a, **k: None)
    with gh_identity.lecture():
        pass
    with gh_identity.lecture():
        pass
    capture = capsys.readouterr()
    assert capture.err.count("pas de jeton App exploitable") == 1


def test_read_env_sans_app_ne_touche_rien(monkeypatch):
    monkeypatch.setattr(gh_identity, "lecture_token", lambda *a, **k: None)
    base = {"GH_TOKEN": "ghs_partage", "PATH": "/bin"}
    env = gh_identity.read_env(base)
    assert env["GH_TOKEN"] == "ghs_partage"
    assert base == {"GH_TOKEN": "ghs_partage", "PATH": "/bin"}


def test_read_env_avec_app_pose_le_jeton_app(monkeypatch):
    monkeypatch.setattr(gh_identity, "lecture_token", lambda *a, **k: "ghs_app")
    env = gh_identity.read_env({"PATH": "/bin"})
    assert env["GH_TOKEN"] == "ghs_app"


# --- 5. la couche de lecture partagee passe l'env ---------------------------

def test_gh_bulk_passe_l_env_de_lecture(monkeypatch):
    """`coordination.gh_bulk` est le point de sortie reseau du tapis : c'est
    la que le jeton App doit etre pose."""
    from coordination import gh_bulk

    vu: dict[str, object] = {}

    def _fake_run(argv, **kwargs):
        vu["env"] = kwargs.get("env")
        vu["argv"] = argv

        class _P:
            stdout = "{}"
        return _P()

    monkeypatch.setattr(gh_identity, "read_env", lambda base=None: {"GH_TOKEN": "ghs_app"})
    monkeypatch.setattr(gh_bulk.subprocess, "run", _fake_run)
    gh_bulk.run_defaut(["gh", "api", "rate_limit"], 15)
    assert vu["env"] == {"GH_TOKEN": "ghs_app"}


# --- 6. les organes purement lecteurs passent par l'env de lecture -----------

def test_belt_queues_passe_l_env_de_lecture(monkeypatch):
    """Le tirage central ne fait que lire : ses appels `gh` sortent sous
    le jeton App de la lane."""
    from coordination import belt_queues

    vu: dict[str, object] = {}

    def _fake_run(argv, **kwargs):
        vu["env"] = kwargs.get("env")

        class _P:
            stdout = "[]"
        return _P()

    monkeypatch.setattr(gh_identity, "read_env", lambda base=None: {"GH_TOKEN": "ghs_app"})
    monkeypatch.setattr(belt_queues.subprocess, "run", _fake_run)
    belt_queues.gh_open_prs()
    assert vu["env"] == {"GH_TOKEN": "ghs_app"}


def test_approved_without_dossier_passe_l_env_de_lecture(monkeypatch):
    """L'organe ne CONSTATE qu'une approbation sans dossier : lecture pure."""
    from coordination import approved_without_dossier as awd

    vu: dict[str, object] = {}

    def _fake_run(argv, **kwargs):
        vu["env"] = kwargs.get("env")

        class _P:
            returncode = 0
            stdout = "{}"
            stderr = ""
        return _P()

    monkeypatch.setattr(gh_identity, "read_env", lambda base=None: {"GH_TOKEN": "ghs_app"})
    monkeypatch.setattr(awd.subprocess, "run", _fake_run)
    awd._gh_json("repos/jsboige/CoursIA/pulls/1")
    assert vu["env"] == {"GH_TOKEN": "ghs_app"}


# --- 6. l'absence de coffre ne tue pas l'organe ----------------------------

def test_le_coffre_absent_retombe_sur_le_jeton_normal(monkeypatch):
    """`open_vault` leve `SystemExit` quand `pykeepass` est absent.

    `SystemExit` herite de `BaseException`, pas d'`Exception` : un
    `except Exception` seul ne le rattrape pas, et l'organe meurt au lieu de
    retomber sur le jeton normal. Mesure sur le runner (PR #28462) : deux
    tests de `test_belt_queues.py` en echec, `SystemExit: 2`, la lecture de
    masse qui appelle `gh_open_prs` ne rend plus jamais son tableau.
    """
    import types

    faux = types.ModuleType("agent_keyring")

    def _open_vault(quiet: bool = False):
        raise SystemExit(2)

    faux.open_vault = _open_vault
    faux.DEFAULT_GROUP = "MyIA"
    monkeypatch.setitem(sys.modules, "agent_keyring", faux)

    assert gh_identity._app_id_coffre("coursia-lane-ai-01") is None


def test_le_jeton_de_lecture_tombe_sur_l_env_de_base(monkeypatch):
    """Sans App lisible, `read_env` rend l'environnement de base intact."""
    import types

    faux = types.ModuleType("agent_keyring")

    def _open_vault(quiet: bool = False):
        raise SystemExit(2)

    faux.open_vault = _open_vault
    faux.DEFAULT_GROUP = "MyIA"
    monkeypatch.setitem(sys.modules, "agent_keyring", faux)
    monkeypatch.setattr(gh_identity, "app_slug", lambda hostname=None: "coursia-lane-ai-01")
    monkeypatch.setattr(gh_identity, "app_key_dir",
                        lambda base=None: Path("X") / "absent")

    env = gh_identity.read_env({"GH_TOKEN": "ghp_normal"})
    assert env["GH_TOKEN"] == "ghp_normal"


# ---------------------------------------------------------------------------
# #28114 I6 -- le coffre muet est paye UNE fois par arbre de commande
# ---------------------------------------------------------------------------
#
# Mesure du 24/12 sur ai-01 : le tirage de lane (`pick_idle_grain.py --lane`)
# rendait en **120 s** au lieu de la borne de 55 s. La cause etait mesuree :
# six lectures du coffre partage a 10 s chacune (le coffre ne repond pas sur
# ce siege), une par PROCESSUS de l'arbre de commande -- le verdict negatif
# ("pas d'App exploitable") n'etait pas partage.
#
# Ces trois tests verrouillent le partage : la memoire par slug, le verdict
# negatif transmis par l'environnement, et l'absence de relecture du coffre.


def test_coffre_muet_est_memorise_par_slug(monkeypatch, capsys):
    """Une lecture muete ne se repaye pas : la seconde rend l'instantanement."""
    module = types.ModuleType("agent_keyring")

    def open_vault(**kwargs):
        time.sleep(3)
        return object()

    module.open_vault = open_vault
    module.find_entry = lambda *args, **kwargs: None
    module.DEFAULT_GROUP = "Agents"
    monkeypatch.setitem(sys.modules, "agent_keyring", module)

    debut = time.monotonic()
    assert gh_identity._app_id_coffre("lane", timeout=0.2) is None
    premier = time.monotonic() - debut
    assert gh_identity._app_id_coffre("lane", timeout=0.2) is None
    second = time.monotonic() - debut - premier

    assert second < 0.2, f"la lecture muete est repayee ({second:.2f} s)"
    assert capsys.readouterr().err.count("coffre muet") == 1


def test_verdict_negatif_herite_ne_rouvre_pas_le_coffre(monkeypatch):
    """Le marqueur d'environnement court-circuite la lecture du coffre."""
    appele = []

    def _interdit(*args, **kwargs):
        appele.append(args)
        return None

    monkeypatch.setattr(gh_identity, "_app_id_coffre", _interdit)
    monkeypatch.setenv(gh_identity.APP_ABSENT_ENV, "1")

    assert gh_identity.lecture_token("coursia-lane-ai-01") is None
    assert appele == [], "le coffre a ete rouvert malgre le verdict negatif"


def test_read_env_propage_le_verdict_negatif(monkeypatch):
    """`read_env` rend l'env du sous-processus : le verdict y figure."""
    monkeypatch.setattr(gh_identity, "lecture_token", lambda: None)
    monkeypatch.setenv(gh_identity.APP_ABSENT_ENV, "1")

    env = gh_identity.read_env({"GH_TOKEN": "ghp_normal"})
    assert env["GH_TOKEN"] == "ghp_normal"
    assert env[gh_identity.APP_ABSENT_ENV] == "1"


def test_coffre_muet_pose_le_verdict_dans_l_environnement(monkeypatch):
    """Un coffre muet dans ce processus marque l'environnement : les enfants
    heritent du verdict et ne rouvrent pas le coffre."""
    def _muet(slug, timeout=0.0):
        # Le coffre a depasse son delai : le verdict "muet" est memorise.
        gh_identity._APP_ID_MEMO[slug] = (None, time.time() + 300, True)
        return None

    monkeypatch.setattr(gh_identity, "_app_id_coffre", _muet)
    monkeypatch.setattr(gh_identity, "_forge_depuis_le_coffre",
                        lambda *args, **kwargs: None)
    monkeypatch.setattr(gh_identity, "app_slug",
                        lambda hostname=None: "coursia-lane-ai-01")
    monkeypatch.setattr(gh_identity, "app_key_dir",
                        lambda base=None: Path("X") / "absent")

    assert gh_identity.lecture_token() is None
    assert os.environ.get(gh_identity.APP_ABSENT_ENV) == "1"
