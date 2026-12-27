"""Test croise des rosters de la flotte (#21687).

Le roster de reference vit dans ``scripts/secrets/agent_keyring.py``
(``FLEET_ROSTER``, le meme que ROO_FLEET_ROSTER propage le 2026-10-20).
``scripts/ci/gh_identity.py`` (``HOST_ACCOUNTS``) et ``agent_keyring``
(``FLEET_MACHINES``) le partagent : une liste elargie sans l'autre derougit
ici, au lieu de se decouvrir a la premiere observation refusee
(``GhIdentityError`` sur un hostname absent, ou absence d'empreinte de
reference pour `doctor`).

Le test s'execute en CI comme n'importe quel test : les deux modules sont
charges depuis l'arbre du repo, jamais depuis le stockage partage.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path

_SCRIPTS = Path(__file__).resolve().parents[1]


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(mod)
    return mod


gh_identity = _load(
    "gh_identity_roster_under_test", _SCRIPTS / "ci" / "gh_identity.py"
)
agent_keyring = _load(
    "agent_keyring_roster_under_test", _SCRIPTS / "secrets" / "agent_keyring.py"
)

ROSTER = set(agent_keyring.FLEET_ROSTER)


def test_fleet_machines_covers_reference_roster():
    """FLEET_MACHINES porte exactement le roster de reference."""
    assert set(agent_keyring.FLEET_MACHINES) == ROSTER


def test_host_accounts_covers_only_roster_machines():
    """HOST_ACCOUNTS ne mappe que des machines du roster, dans les deux sens
    ou c'est possible : une cle hors roster est un hostname invente, une
    valeur hors roster est un login mappe sur une machine inconnue."""
    hosts = set(gh_identity.HOST_ACCOUNTS)
    assert hosts <= ROSTER, f"hostnames hors roster : {sorted(hosts - ROSTER)}"
    mapped_hosts = {h for h in ROSTER if h in hosts}
    assert mapped_hosts == hosts  # forme explicite : rien de perdu en route


def test_host_accounts_covers_every_roster_machine_with_account():
    """Chaque machine du roster a un compte, ou est declaree en attente.

    Une machine sans entree dans HOST_ACCOUNTS est soit nouvelle (compte
    GitHub pas encore cree), soit un siege dont le login **n'existe pas** et
    qui tourne donc a App. Le test n'exige pas que le compte existe :
    il exige que l'ecart soit FINI, nomme et borne -- il rougit des qu'un
    troisieme hostname manque, et des qu'un compte cree n'est pas mappe
    (l'ensemble d'attente se reduit alors, et ce test passe a condition de
    le retirer).

    L'ensemble d'attente contient aujourd'hui ``myia-po-2028`` et
    ``myia-web2`` (comptes jamais crees) et ``myia-po-2024`` a
    ``myia-po-2027`` (logins mesures **404** le 19/12, en anonyme comme en
    authentifie -- la table ``HOST_ACCOUNTS`` n'accepte que des comptes
    reels, sinon le siege se croit en mode « compte » et ecrit sous une
    identite fantome).
    """
    hosts = set(gh_identity.HOST_ACCOUNTS)
    missing = ROSTER - hosts
    assert missing <= {
        "myia-po-2024",
        "myia-po-2025",
        "myia-po-2026",
        "myia-po-2027",
        "myia-po-2028",
        "myia-web2",
    }, (
        f"machines du roster sans compte mappe : {sorted(missing)} -- "
        "ajouter le login a HOST_ACCOUNTS des sa creation"
    )


def test_expected_gh_only_maps_roster_machines():
    """EXPECTED_GH (verifications `gh login` du coffre) ne cite que des
    machines du roster : il ne peut pas attendre un jeton d'une machine
    inconnue."""
    expected_hosts = set(agent_keyring.EXPECTED_GH)
    normalised = {h.lower() for h in expected_hosts}
    assert normalised <= ROSTER, (
        f"EXPECTED_GH hors roster : {sorted(normalised - ROSTER)}"
    )


def test_nominal_seat_accounts_englobe_comptes_reels_et_sieges_absents():
    """Les deux tables font deux questions distinctes, et se repondent.

    `HOST_ACCOUNTS` resout un JETON : elle n'accepte que des comptes REELS.
    `NOMINAL_SEAT_ACCOUNTS` designe l'IDENTITE d'un siege : elle porte ces
    comptes reels ET les sieges dont le login a ete mesure ABSENT (404 le
    19/12), parce que la garde d'identite d'ouverture des PR doit
    reconnaitre le compte d'un siege comme identite de la lane, que ce
    compte existe aujourd'hui ou non (plan #17437 Phase C).

    Sans cette separation, un siege sans compte reel perdait son identite :
    la garde classait IDENTITE-INCONNUE une PR ouverte sous le compte de son
    siege (regression mesuree le 19/12 sur #33013 : 3 tests rouges).
    """
    accounts = gh_identity.HOST_ACCOUNTS
    nominal = gh_identity.NOMINAL_SEAT_ACCOUNTS
    for host, login in accounts.items():
        assert nominal.get(host) == login, (
            f"compte REEL non porte par la table nominale : {host}"
        )
    for siege in gh_identity.SIEGES_SANS_COMPTE_REEL:
        assert siege in ROSTER, f"siege hors roster : {siege}"
        assert nominal.get(siege) == siege, (
            f"siege mesure ABSENT, sans identite nominale : {siege}"
        )
        assert siege not in accounts, (
            f"{siege} est mesure ABSENT (404) : il ne doit pas figurer dans "
            "la table des comptes REELS"
        )
