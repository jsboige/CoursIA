"""Tests de la porte d'ecriture par identite (#17437).

`scripts/ci/check_gh_write_identity.py` refuse une ecriture dont l'identite
active n'a pas de PROFIL PUBLIC (404 sur `GET /users/<login>` en lecture
anonyme) : une ecriture sous une identite masquee n'existe que pour son
auteur.

Les tests ci-dessous pinnent le contrat : le verdict, l'App nommee au refus,
la lecture unique par identite et par session (cache), et le fait qu'une
SONDE INDISPONIBLE ne bloque pas l'ecriture (l'instrument degrade ne doit pas
arreter la production).

Aucun test ne touche le reseau : la sonde est injectee.
"""

from __future__ import annotations

import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
CI_DIR = REPO_ROOT / "scripts" / "ci"
sys.path.insert(0, str(CI_DIR))

import check_gh_write_identity as porte  # noqa: E402


def _sonde(code: int | None, detail: str = ""):
    """Une sonde qui rend toujours le meme code HTTP."""

    def sonde(login: str) -> tuple[int | None, str]:
        return code, detail

    return sonde


def _sonde_qui_compte(appels: list[str], code: int | None):
    def sonde(login: str) -> tuple[int | None, str]:
        appels.append(login)
        return code, ""

    return sonde


# --------------------------------------------------------------------------
# Le verdict
# --------------------------------------------------------------------------
def test_un_profil_public_autorise_l_ecriture():
    resultat = porte.verdict("jsboige", sonde=_sonde(200))
    assert resultat["verdict"] == porte.AUTORISE
    assert resultat["code"] == 200
    assert resultat["source"] == "sonde"


def test_un_profil_absent_refuse_l_ecriture():
    resultat = porte.verdict("myia-po-2026", sonde=_sonde(404))
    assert resultat["verdict"] == porte.REFUSE
    assert resultat["code"] == 404


def test_le_refus_nomme_l_app_a_employer():
    resultat = porte.verdict("myia-po-2026", sonde=_sonde(404))
    assert resultat["app"] == "coursia-lane-po-2026"
    message = porte._message(resultat)
    assert "coursia-lane-po-2026" in message
    assert "404" in message


def test_le_refus_nomme_l_app_du_siege_de_l_identite_masquee():
    resultat = porte.verdict("myia-po-2027", sonde=_sonde(404))
    assert resultat["app"] == "coursia-lane-po-2027"


def test_une_sonde_indisponible_ne_bloque_pas_l_ecriture():
    resultat = porte.verdict("jsboige", sonde=_sonde(None, "TimeoutError"))
    assert resultat["verdict"] == porte.PROBE_INDISPONIBLE
    assert resultat["code"] is None


def test_le_code_de_sortie_refuse_le_refus_seulement(capsys):
    assert porte.main(["--login", "jsboige", "--no-cache"], sonde=_sonde(200)) == 0
    assert porte.main(["--login", "myia-po-2026", "--no-cache"], sonde=_sonde(404)) == 1
    assert porte.main(["--login", "jsboige", "--no-cache"], sonde=_sonde(None)) == 0


def test_la_sortie_json_porte_le_verdict(capsys):
    porte.main(["--login", "myia-po-2026", "--no-cache", "--json"], sonde=_sonde(404))
    sortie = capsys.readouterr().out
    assert '"verdict": "REFUSE"' in sortie
    assert "coursia-lane-po-2026" in sortie


# --------------------------------------------------------------------------
# Une lecture par identite et par session
# --------------------------------------------------------------------------
def test_le_verdict_mesure_est_reutilise_pendant_la_session():
    appels: list[str] = []
    cache: dict = {}
    porte.verdict("jsboige", sonde=_sonde_qui_compte(appels, 200), cache=cache)
    porte.verdict("jsboige", sonde=_sonde_qui_compte(appels, 200), cache=cache)
    assert len(appels) == 1
    assert cache["jsboige"]["verdict"] == porte.AUTORISE


def test_le_cache_expire_apres_la_duree_de_validite():
    appels: list[str] = []
    cache: dict = {}
    porte.verdict(
        "jsboige", sonde=_sonde_qui_compte(appels, 200), cache=cache, ttl_s=3600, now=1000.0
    )
    porte.verdict(
        "jsboige",
        sonde=_sonde_qui_compte(appels, 200),
        cache=cache,
        ttl_s=3600,
        now=1000.0 + 3601,
    )
    assert len(appels) == 2


def test_une_sonde_indisponible_ne_pollue_pas_le_cache():
    cache: dict = {}
    porte.verdict("jsboige", sonde=_sonde(None, "TimeoutError"), cache=cache)
    assert cache == {}


def test_le_cache_est_ecrit_sur_le_disque(tmp_path):
    chemin = tmp_path / "cache.json"
    cache: dict = {}
    porte.verdict(
        "jsboige",
        sonde=_sonde(404),
        cache=cache,
        chemin_cache=chemin,
    )
    assert chemin.exists()
    relu = porte._cache_lire(chemin)
    assert relu["jsboige"]["verdict"] == porte.REFUSE


def test_un_cache_illisible_ne_casse_pas_la_porte(tmp_path):
    chemin = tmp_path / "cache.json"
    chemin.write_text("{ pas du json", encoding="utf-8")
    assert porte._cache_lire(chemin) == {}


# --------------------------------------------------------------------------
# L'identite active et l'App a employer
# --------------------------------------------------------------------------
def test_l_identite_explicite_prime():
    assert porte.resoudre_identite("myia-po-2026") == "myia-po-2026"


def test_sans_identite_explicite_la_porte_porte_le_compte_du_siege(monkeypatch):
    """Le poste est FIGE dans le test.

    Le test ne depend pas du nom de la machine qui l'execute : un runner CI
    (`runnervm1234`) n'est dans aucune table, et l'ancien test echouait
    hors de nos postes. Le siege est donc simule explicitement.
    """
    monkeypatch.setattr(porte, "machine_account", lambda: "myia-po-2026")
    identite = porte.resoudre_identite(None, lecteur=lambda: None)
    assert identite == "myia-po-2026"


def test_le_compte_actif_prime_sur_le_compte_nominal_du_siege(monkeypatch):
    """Le compte qui ecrit n'est pas le compte du siege.

    Mesure du 22/12 : sur `myia-po-2024`, le compte nominal du siege est
    `myia-po-2024` (masque, 404), alors que les PRs du poste sont ouvertes
    sous `jsboige`. La porte doit suivre le compte actif.
    """
    monkeypatch.setattr(porte, "machine_account", lambda: "myia-po-2024")
    identite = porte.resoudre_identite(None, lecteur=lambda: "jsboige")
    assert identite == "jsboige"


def test_une_identite_inconnue_a_un_verdict_propre_et_ne_bloque_pas(monkeypatch, capsys):
    """Un siege hors table n'est pas un profil masque.

    Ni le compte actif ni le compte nominal ne repondent : le verdict est
    distinct et l'ecriture n'est pas bloquee (un instrument de degrade
    n'a pas le droit d'arreter la production).
    """

    def _compte_inconnu(hostname=None):
        raise porte.GhIdentityError("pas de compte machine connu")

    monkeypatch.setattr(porte, "compte_actif", lambda *a, **k: None)
    monkeypatch.setattr(porte, "machine_account", _compte_inconnu)
    code = porte.main(["--no-cache"], sonde=_sonde(404))
    sortie = capsys.readouterr().out
    assert code == 0
    assert porte.IDENTITE_INCONNUE in sortie


def test_le_compte_actif_est_lu_sans_reseau():
    """`gh config get -h github.com user` : lecture locale, pas d'API."""
    def _runner(argv):
        assert argv == ["gh", "config", "get", "-h", "github.com", "user"]
        return 0, "jsboige\n", ""

    assert porte.compte_actif(runner=_runner) == "jsboige"


def test_un_compte_actif_muet_ne_donne_pas_d_identite():
    assert porte.compte_actif(runner=lambda argv: (1, "", "unknown config")) is None


def test_le_nom_de_l_app_suit_la_convention_du_siege():
    assert porte.app_pour_identite("myia-po-2024") == "coursia-lane-po-2024"
    assert porte.app_pour_identite("myia-ai-01") == "coursia-lane-ai-01"


def test_une_app_de_siege_ne_propose_pas_l_app_d_une_autre_siege():
    """Une identite d'App n'est pas un compte de siege : elle ne porte pas
    de refus, et le nom propose reste celui du siege courant."""
    assert porte.app_pour_identite("coursia-lane-po-2026[bot]").startswith(
        "coursia-lane-"
    )


def test_une_identite_d_app_est_exemptee_du_controle_de_profil():
    """Une App n'a pas de page de profil : la controler serait un refus
    sur le chemin que #17437 veut ouvrir."""
    resultat = porte.verdict("coursia-lane-po-2026[bot]", sonde=_sonde(404))
    assert resultat["verdict"] == porte.AUTORISE
    assert resultat["source"] == "exemption-app"


def test_une_app_de_fleet_sans_suffixe_bot_est_exemptee():
    """GraphQL rend les Apps de la flotte SANS le suffixe `[bot]`.

    Le point de passage unique `gh_identity.is_fleet_app_login` reconnait les
    trois formes (`app/<slug>`, `<slug>[bot]`, `<slug>`) ; avant cette
    revision, la forme sans suffixe etait refusee.
    """
    resultat = porte.verdict("coursia-lane-po-2028", sonde=_sonde(404))
    assert resultat["verdict"] == porte.AUTORISE
    assert resultat["source"] == "exemption-app"


def test_une_app_n_est_jamais_refusee_meme_si_la_sonde_renvoie_404():
    assert porte.main(
        ["--login", "coursia-lane-po-2026[bot]", "--no-cache"], sonde=_sonde(404)
    ) == 0
