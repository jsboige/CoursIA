"""Resolution du jeton GitHub par compte machine — epinglage par organe, pas par discipline.

#17418 Phase A. Le bucket GraphQL GitHub est 5000/h par UTILISATEUR : toutes
les lanes qui sortent sous le login partage (``jsboige``) vident le meme seau.
Mesure du 2026-09-22 : seau a sec -> ``check_adjoint_prevalidation.py`` rend
rc=2 UNKNOWN sur 10/10 PRs, indiscernable de « pas de dossier », ~3 h sans
merge pendant que 10 dossiers READY existaient.

Ce module est l'implementation UNIQUE de la resolution :

- ``GH_TOKEN`` deja pose (epinglage explicite, CI runner, session debug) ->
  respecte tel quel ;
- sinon -> ``gh auth token --user <compte-machine-local>`` et pose
  ``os.environ["GH_TOKEN"]``. Jamais ``gh auth switch`` : c'est un etat global
  du process ``gh`` qui corrompt les autres lanes du meme trousseau ;
- compte machine non resolvable -> echec BRUYANT avec la remediation. Un repli
  muet sur le compte actif reconstituerait exactement le seau unique qu'on
  corrige.

Transition Phase B/C (#17418, FERMEE le 2026-09-24) : les lanes dont le compte
machine n'existe pas (``myia-po-2024``..``2027``) posent
``COURSIA_GH_PINNING=off`` — le helper renonce ALORS en imprimant un
avertissement fort sur stderr (jamais en silence), et
``detect_shared_login.py`` continue de les nommer comme tournant sous le login
partage. Le plan qui ferme cette echappatoire est desormais #17437 : identites
GitHub App par lane, jetons forges par ``github_app_token.py`` — le PAT
machine de la Phase C y est explicitement rejete (60 req/h sans GraphQL).

Identites d'AUTEUR (#17437) : le module porte aussi l'ensemble des logins
acceptes comme auteurs d'un dossier (``ACCEPTED_DOSSIER_AUTHORS``) — le login
partage d'aujourd'hui, et les identites GitHub App par lane qui le remplacent.
Il vit ici plutot que dans chacun des gates parce que DEUX d'entre eux
comparent l'auteur d'un dossier (``check_adjoint_prevalidation.py``,
``check_closure_dossier.py``) : deux copies du meme ensemble divergeraient au
premier changement de lanes, et l'une des deux refuserait alors des dossiers
legitimes sans que personne ne le voie.
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import socket
import subprocess
import sys
import threading
import time
from pathlib import Path

SHARED_LOGIN = "jsboige"

# Comptes machine mesures le 2026-09-22 (#17418) : ai-01, po-2023 et Web1
# existent ; po-2024..2027 repondent 404 (mesure du 19/12, API GitHub --
# voir le commentaire de la table). La Phase C (#17437) leur creera un
# compte ; jusqu'a la, ils n'ont pas de jeton propre et passent par leur App.
#
# Roster de la flotte = FLEET_ROSTER dans ``scripts/secrets/agent_keyring.py``
# (9 machines au 2026-10-20, roster RooSync propage le meme jour -- #21687).
# Les deux listes se croisent par test ; une divergence rougit au lieu de se
# decouvrir a la premiere observation refusee.
HOST_ACCOUNTS = {
    "myia-ai-01": "myia-ai-01",
    "myia-po-2023": "myia-po-2023",
    "myia-web1": "MyIA-Web1",
    # La table n'accepte que des comptes REELS : un login cite par un siege
    # qui n'existe pas fait que le siege se croit en mode « compte » et
    # ecrit sous une identite fantome. Mesure du 19/12 (API GitHub) :
    # `users/myia-po-2024`, `users/myia-po-2025`, `users/myia-po-2026` et
    # `users/myia-po-2027` repondent **404**, en anonyme comme en
    # authentifie, et ne sont pas des Apps non plus (`apps/<login>` ->
    # 404) ; les vrais slugs d'App suivent `coursia-lane-<lane>`
    # (`APP_DOSSIER_LANES`).
    #
    # Ces quatre sieges sont donc des sieges a App, comme `myia-po-2028` et
    # `myia-web2` qui n'ont pas de login mesure : la regle « compte absent
    # de la table -> siege a App » les y place par construction, et non par
    # l'etat local du trousseau. Le nom des machines en attente est porte
    # par le test croise des rosters (`scripts/tests/test_fleet_roster.py`),
    # qui exige que l'ecart soit fini, nomme et borne.
}

# --- Comptes NOMINAUX de siege ---------------------------------------------
#
# `HOST_ACCOUNTS` repond a une question de JETON (« quel compte resout le
# token de ce siege ? ») : elle n'accepte que des comptes REELS, et c'est
# bien ainsi qu'elle doit se lire.
#
# L'IDENTITE d'une PR est une autre question (« le compte qui a ouvert cette
# PR est-il celui de la lane ? »), et elle ne depend pas de l'existence du
# compte : la garde `check_lane_pr_identity.py` doit reconnaitre le compte
# d'un siege comme identite de la lane, que ce compte existe aujourd'hui
# (mesure 404) ou non -- le plan #17437 Phase C le cree pour chaque siege.
#
# Sans cette separation, un siege sans compte reel perdait son identite : la
# garde classait IDENTITE-INCONNUE une PR ouverte sous le compte de son
# siege (regression mesuree le 19/12 sur #33013 : 3 tests rouges).
#
# `SIEGES_SANS_COMPTE_REEL` nomme les sieges dont le login a ete mesure
# ABSENT ; le login NOMINAL d'un siege est son nom (convention portee par
# `HOST_ACCOUNTS` : `myia-po-2025` -> `myia-po-2025`).
SIEGES_SANS_COMPTE_REEL = (
    "myia-po-2024",
    "myia-po-2025",
    "myia-po-2026",
    "myia-po-2027",
)
NOMINAL_SEAT_ACCOUNTS = {
    **HOST_ACCOUNTS,
    **{siege: siege for siege in SIEGES_SANS_COMPTE_REEL},
}

# --- Identites d'auteur des dossiers (#17437) -------------------------------
#
# Un dossier (prevalidation adjointe, fermeture d'issue) est un acte de
# verification tierce : le gate qui le lit verifie QUI l'a signe. Aujourd'hui
# toutes les lanes signent sous ``SHARED_LOGIN``. #17437 provisionne une GitHub
# App par lane (``coursia-lane-po-2024[bot]``), les comptes machine etant brides
# au tarif anonyme ; le jour ou une lane poste sous son App, un gate qui compare
# l'auteur au seul ``SHARED_LOGIN`` refuse un dossier pourtant legitime — et le
# refuse pour TOUTES les lanes d'un coup, sans message qui designe la cause.
#
# Source de verite des noms : ``scripts/secrets/github_app_manifest.py``
# (``APP_PREFIX`` + ``LANES``), plus le pilote ``coursia-lane-ai-01``. La liste
# est FIGEE ici plutot que derivee a l'execution : ``github_app_manifest``
# importe ``webbrowser``/``http.server`` et lit ``.secrets/``, ce qu'un gate
# appele en CI ne peut pas se permettre. Un login absent de cette table est
# refuse (echec FERME) : l'ensemble s'elargit par une edition consciente, jamais
# par une correspondance de forme.
APP_LOGIN_PREFIX = "coursia-lane-"
APP_DOSSIER_LANES = (
    "po-2023",
    "po-2024",
    "po-2025",
    "po-2026",
    "po-2027",
    "po-2028",
    "web1",
    "ai-01",
)
# #17437 (Q187, 2026-11-14) : l'App PROPRE a la lane coordinateur
# ``myia-ai-01:CoursIA``. Elle existe desormais (App 5763709, slug
# ``coursia-coord-ai01``, creee le 2026-11-14 sur le go du user, installee
# sur jsboige/CoursIA seulement). Sa cle privee dediee
# (``.secrets/github-apps/coursia-coord-ai01.pem``) n'est PAS la cle de
# l'App de machine ``coursia-lane-ai-01``, que la lane worker soeur
# ``myia-ai-01:CoursIA-2`` lit aussi : c'est cette separation qui la rend
# eligible a porter la voix du coordinateur. Litteral EXPLICITE, pas derive
# du prefixe ``APP_LOGIN_PREFIX`` (elle ne s'appelle pas ``coursia-lane-*``) :
# un login construit par forme ne prouverait rien. Fail-closed comme le
# reste : absente de la table = refuse.
COORDINATOR_LANE_APP_LOGIN = "coursia-coord-ai01[bot]"
ACCEPTED_DOSSIER_AUTHORS = frozenset(
    (SHARED_LOGIN, COORDINATOR_LANE_APP_LOGIN)
    + tuple(f"{APP_LOGIN_PREFIX}{lane}[bot]" for lane in APP_DOSSIER_LANES)
)

# --- Normalisation de l'auteur lu sur une surface GraphQL ou REST ----------
#
# Les deux surfaces ne rendent pas le MEME login pour un acteur de type
# `Bot`. Mesure firsthand (2026-10-21, ai-01, commentaire `github-actions`
# sur #21390) :
#
#   GraphQL  `author { __typename login }` : login = "github-actions"
#                                              (SANS suffixe), __typename = "Bot"
#   REST     `user`                        : login = "github-actions[bot]"
#                                              (AVEC suffixe), type = "Bot"
#
# `ACCEPTED_DOSSIER_AUTHORS` est ecrit en orthographe REST : toute lecture
# doit donc etre normalisee AVANT la comparaison. Le gate de fermeture lit
# en GraphQL, le gate de prevalidation adjointe en REST : sans normalisation,
# le premier refuse une App de lane que le second accepte (issue #21818,
# symptome mesure par la lane secretaire : "comment author
# 'coursia-lane-po-2026' is not an accepted dossier author").
#
# La reconstruction du suffixe s'appuie sur le TYPE de l'acteur, jamais sur la
# forme du login : sans cette exigence, un compte UTILISATEUR nomme comme le
# slug de l'App ("coursia-lane-po-2026", sans suffixe) passerait le gate.
# ---------------------------------------------------------------------------


def author_is_bot(author: dict) -> bool:
    """L'acteur est-il une App (type `Bot`) ?

    Accepte les deux formes rencontrees : `__typename` (GraphQL) et `type`
    (REST). Un auteur dont le type est inconnu n'est PAS un bot : le doute
    profite au refus.
    """
    if not isinstance(author, dict):
        return False
    typename = str(author.get("__typename") or "").strip()
    if typename:
        return typename == "Bot"
    atype = str(author.get("type") or "").strip()
    if atype:
        return atype == "Bot"
    return False


def normalize_author_login(author: dict) -> str:
    """Login d'auteur en orthographe REST (suffixe `[bot]` pour une App).

    Point de passage UNIQUE : les deux gates qui comparent l'auteur d'un
    dossier passent par ici, donc une seule definition de la forme canonique.
    Un login deja suffixe est renvoye tel quel (idempotent) : la lecture REST
    ne change rien, la lecture GraphQL est corrigee.
    """
    if not isinstance(author, dict):
        return ""
    login = str(author.get("login") or "").strip()
    if not login:
        return ""
    if login.endswith("[bot]"):
        return login
    if author_is_bot(author):
        return login + "[bot]"
    return login


def is_accepted_dossier_author(author: dict) -> bool:
    """L'auteur est-il un signataire de dossier accepte ?

    La comparaison se fait sur le login NORMALISE : un dossier signe sous une
    App de lane est accepte quelle que soit la surface qui a lu l'auteur.
    """
    return normalize_author_login(author) in ACCEPTED_DOSSIER_AUTHORS


def is_fleet_app_login(login: str) -> bool:
    """Le login est-il celui d'une App de lane de la flotte ?

    GitHub rend une App de lane sous trois formes selon la surface :
    `app/coursia-lane-po-2028` (auteur d'une PR), `coursia-lane-po-2028[bot]`
    (REST) et `coursia-lane-po-2028` (GraphQL, sans le suffixe). Les deux
    decorations sont retirees avant la comparaison au prefixe canonique, qui
    se termine par un tiret : `coursia-laneur-...` ne le partage pas et reste
    etranger.

    Point de passage UNIQUE : les organes qui bornent le perimetre « flotte »
    d'une PR (`check_creation_provenance.py`, `simulate_creation_budget.py`)
    passent par ici, jamais par une copie locale du roster -- une copie
    diverge au premier changement de lanes. Mesure du 14/12 : 36 des 93 PRs
    ouvertes sont portees par une App de lane ; sans cette normalisation, la
    garde de provenance les sortait du perimetre **sans les verifier**.
    """
    candidat = (login or "").strip()
    if candidat.startswith("app/"):
        candidat = candidat[len("app/"):]
    if candidat.endswith("[bot]"):
        candidat = candidat[: -len("[bot]")]
    return candidat.startswith(APP_LOGIN_PREFIX)


def canonical_login(login: str) -> str:
    """Forme de LECTURE d'un login -> forme CANONIQUE du depot.

    Une meme App se lit sous trois formes : `app/<slug>` (auteur d'une PR
    lu par le client `gh`), `<slug>` (GraphQL) et `<slug>[bot]` (REST).
    Seule la forme REST est celle que portent les tables du depot
    (`seat_app_login()`, `known_fleet_logins()`).

    La normalisation porte sur la DECORATION de la surface (`app/`) : elle
    ne deduit jamais le suffixe `[bot]` d'un login nu, car un compte
    UTILISATEUR nomme comme le slug de l'App doit rester distinguable
    (cf `normalize_author_login`, qui, lui, s'appuie sur le TYPE de
    l'acteur).

    Point de passage UNIQUE : un organe qui compare un auteur a une App de
    siege passe par ici, jamais par une copie locale de la forme. Mesure
    du 16/12 (#32416) : le client `gh` rend `app/coursia-lane-po-2027`,
    la garde d'identite d'ouverture des PRs comparait cette forme a
    `coursia-lane-po-2027[bot]` et classait IDENTITE-INCONNUE chaque PR
    conforme.
    """
    candidat = (login or "").strip()
    if candidat.startswith("app/"):
        slug = candidat[len("app/"):].strip()
        if slug and not slug.endswith("[bot]"):
            slug += "[bot]"
        return slug
    return candidat


RATE_LIMIT_RE = re.compile(r"rate limit", re.IGNORECASE)


class GhIdentityError(RuntimeError):
    """Aucun jeton machine resolvable — le repli sur le compte actif est interdit."""


def machine_hostname() -> str:
    """Hostname normalise — ``COMPUTERNAME`` prime sur Windows (cf #17418)."""
    name = os.environ.get("COMPUTERNAME") or socket.gethostname()
    return name.split(".")[0].strip().lower()


def machine_account(hostname: str | None = None) -> str:
    """Compte GitHub de la machine locale — CARTOGRAPHIE d'identite du siege.

    La table lue est ``NOMINAL_SEAT_ACCOUNTS`` : elle porte l'IDENTITE d'un
    siege (le siege EST son compte nominal, que la Phase C l'ait cree ou
    non — la cartographie existe deja pour tous les sieges). La table
    ``HOST_ACCOUNTS``, elle, ne porte que des comptes REELS et sert a la
    question du JETON : « ce siege peut-il resoudre un jeton machine ? »
    (``gh_seat_config.py``).

    ``COURSIA_GH_ACCOUNT`` est une configuration EXPLICITE (tests, machines au
    nom hors convention) — pas un repli : elle ne masque rien, elle designe.
    """
    explicit = os.environ.get("COURSIA_GH_ACCOUNT")
    if explicit:
        return explicit
    host = (hostname if hostname is not None else machine_hostname()).lower()
    try:
        return NOMINAL_SEAT_ACCOUNTS[host]
    except KeyError:
        raise GhIdentityError(
            f"hostname '{host}' n'a pas de compte machine connu. "
            f"Comptes mappees : {', '.join(sorted(NOMINAL_SEAT_ACCOUNTS))}. "
            "Poser COURSIA_GH_ACCOUNT=<compte> si cette machine doit en "
            "utiliser un, ou COURSIA_GH_PINNING=off pendant la transition "
            "vers les identites App (#17437)."
        ) from None


def pinning_disabled() -> bool:
    return os.environ.get("COURSIA_GH_PINNING", "").lower() == "off"


def resolve_gh_token() -> str:
    """Jeton a epingler : GH_TOKEN existant, sinon trousseau du compte machine.

    N'imprime JAMAIS la valeur du jeton.
    """
    existing = os.environ.get("GH_TOKEN")
    if existing:
        return existing
    account = machine_account()
    if (not os.environ.get("COURSIA_GH_ACCOUNT")
            and account not in set(HOST_ACCOUNTS.values())):
        raise GhIdentityError(
            f"compte machine '{account}' n'existe pas sur GitHub (404 mesure "
            f"le 19/12) : ce siege est un siege a APP, son jeton vient de "
            f"github_app_token.py (plan #17437 Phase C) -- pas du trousseau "
            f"machine."
        )
    try:
        proc = subprocess.run(
            ["gh", "auth", "token", "--user", account],
            capture_output=True, text=True, encoding="utf-8", timeout=30,
        )
    except FileNotFoundError as exc:
        raise GhIdentityError(f"gh CLI introuvable : {exc}") from exc
    if proc.returncode != 0 or not proc.stdout.strip():
        detail = (proc.stderr or proc.stdout).strip()[:300]
        raise GhIdentityError(
            f"gh auth token --user {account} a echoue (rc={proc.returncode}) : "
            f"{detail or 'sortie vide'}. Forger le jeton de l'identite App de "
            f"la lane (github_app_token.py, plan #17437 — le PAT machine de la "
            f"Phase C #17418 est rejete : 60 req/h sans GraphQL), ou poser "
            f"GH_TOKEN explicitement."
        )
    return proc.stdout.strip()


def pin_gh_token() -> str:
    """Epingle le jeton machine dans ``os.environ`` — idempotent, loud en echec.

    Transition : ``COURSIA_GH_PINNING=off`` renonce en preventif avec un
    avertissement fort (lanes sans identite App pourvue — plan #17437).
    """
    if os.environ.get("GH_TOKEN"):
        return os.environ["GH_TOKEN"]
    if pinning_disabled():
        print(
            "GH-IDENTITY (WARN): COURSIA_GH_PINNING=off — appel(s) GitHub sous "
            f"le compte actif (potentiellement le login partage '{SHARED_LOGIN}', "
            "seau commun). Dettes visibles par detect_shared_login.py. "
            "Identites App par lane : plan #17437.",
            file=sys.stderr,
        )
        return ""
    token = resolve_gh_token()
    os.environ["GH_TOKEN"] = token
    return token


def gh_env(base: dict | None = None) -> dict:
    """Env de subprocess avec le jeton epingle (pour les env construits a la main)."""
    env = dict(base if base is not None else os.environ)
    if not env.get("GH_TOKEN"):
        if not pinning_disabled():
            env["GH_TOKEN"] = resolve_gh_token()
    return env


# --- Mode LECTURE : le jeton d'installation de l'App de la lane (#17437 P1) --
#
# Le seau GraphQL est PAR UTILISATEUR : toutes les lanes sortent sous
# `jsboige` et vident le meme seau (5000 req/h). Une GitHub App porte un seau
# PAR INSTALLATION : la lecture de masse peut donc partir ailleurs sans
# toucher au quota d'ecriture, qui reste sous `jsboige`.
#
# Mesure du 2026-11-24 (ce siege, App `coursia-lane-ai-01`, App 5036190) :
#   jeton de l'App  -> `rate_limit` : core 5000/5000, graphql 5000/5000
#   jeton `jsboige` -> le meme seau, epuisement mesure par la flotte
# L'App est bien installee sur `jsboige/CoursIA` (`/installation/repositories`
# -> 1 depot). Un jeton d'installation ne peut PAS appeler `/user` (403
# `Resource not accessible by integration`) : c'est une installation, pas un
# utilisateur -- les organes qui ont besoin de `/user` ne passent pas en
# mode lecture.
#
# Trois proprietes non negociables :
#
# 1. **L'ecriture ne change pas.** `post_dossier.resolve_write_token()`
#    resout `jsboige` en ECARTANT `GH_TOKEN` de l'environnement : le jeton
#    App ne peut donc pas s'y substituer par accident.
# 2. **Le jeton ne transite ni par le disque ni par l'ecran.** Il vit en
#    memoire, dans le processus de l'organe ; il n'est jamais ecrit, jamais
#    affiche, jamais pose dans la configuration partagee de `gh`.
# 3. **Son absence n'est jamais silencieuse.** Pas d'App exploitable -> l'organe
#    dit pourquoi il lit sous le compte partage, sur stderr.

#: Le dossier des cles deposees par le flux App Manifest.
APP_KEY_DIRNAME = "github-apps"

#: Le prefixe de l'entree de coffre qui porte la PEM d'une App.
APP_VAULT_ENTRY = "github-app "

#: Le depot de reference (une App n'est lisible que sur les depots ou elle est
#: installee).
DEFAULT_REPO = "jsboige/CoursIA"

#: Le jeton forge depend de l'App et du depot vise.
_LECTURE_JETON: dict[tuple[str, str], tuple[str, float]] = {}

#: L'absence d'App n'est annoncee qu'une fois par processus.
_LECTURE_ANNONCE = False


def app_slug(hostname: str | None = None) -> str | None:
    """Le slug de l'App de la machine : ``coursia-lane-<lane>``.

    La machine `myia-po-2025` porte l'App `coursia-lane-po-2025` ; la machine
    `myia-ai-01` porte `coursia-lane-ai-01` (le pilote, App 5036190). La
    convention est celle du manifeste (`github_app_manifest.APP_PREFIX`).

    L'App du COORDINATEUR (`coursia-coord-ai01`) n'est **pas** celle de la
    lane worker : elle porte la voix du coordinateur, elle ne se lit pas.
    """
    host = (hostname or machine_hostname()).split(".")[0].strip().lower()
    lane = host[len("myia-"):] if host.startswith("myia-") else host
    if not lane:
        return None
    return f"{APP_LOGIN_PREFIX}{lane}"


def app_key_dir(base: Path | str | None = None) -> Path:
    """Le dossier des cles deposees (``.secrets/github-apps`` du depot)."""
    racine = Path(base) if base else Path(__file__).resolve().parents[2]
    return racine / ".secrets" / APP_KEY_DIRNAME


def _app_id_fiche(slug: str, key_dir: Path | None = None) -> str | None:
    """L'App ID, lu dans la fiche deposee a cote de la PEM."""
    path = (key_dir or app_key_dir()) / f"{slug}.json"
    try:
        fiche = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    identifiant = fiche.get("id")
    return str(identifiant) if identifiant else None


#: Delai au-dela duquel la lecture du coffre est abandonnee. Le coffre vit sur
#: un Drive synchronise (`agent_keyring.DEFAULT_VAULT`) : quand son blob n'est
#: pas en cache local, `PyKeePass` bloque le processus appelant sans echeance.
#: Mesure du 2026-12-04 (po-2026, #30469) : `open_vault(quiet=True)` rendait la
#: main apres 182,3 s. L'enveloppe d'une commande de tirage est de 55 s
#: (`tapis_borne.BUDGET_S`, I6 de #28114) et `read_env()` la consommait avant
#: la premiere lecture GitHub : le tirage tombait sur son cache a chaque appel,
#: et le qualificateur mesurait `appels: 0`. L'App ID n'est pas un secret :
#: le perdre ne coute que l'identite nominative, pas une capacite.
COFFRE_LECTURE_S = 10.0

#: Memoire des lectures du coffre partage, par slug :
#: `(App ID ou None, expiration, muet)`. TTL 300 s, comme le cache d'ECHEC de
#: `lecture_token` (#30469).
#:
#: Sans elle, chaque PROCESSUS de l'arbre de commande repayait l'attente :
#: mesure du 24/12 sur ai-01 (#28114, I6), le tirage de lane rendait en
#: **120 s** -- six lectures a 10 s du coffre muet, plus le forge -- au lieu de
#: la borne de 55 s. La memoire rend la premiere lecture la seule payante.
_APP_ID_MEMO: dict[str, tuple[str | None, float, bool]] = {}

#: Verdict NEGATIF partage par l'ENVIRONNEMENT : le coffre de ce siege a ete
#: muet (lecture au-dela du delai), donc l'App de la lane n'est pas exploitable
#: dans cet arbre de commande. Aucun secret ne transite : c'est un etat, pas
#: une valeur. Herite par les sous-processus (ils ne rouvrent donc pas le
#: coffre), et perdu avec l'arbre.
APP_ABSENT_ENV = "COURSIA_GH_APP_ABSENT"

#: TTL du verdict negatif (secondes) -- meme ordre de grandeur que le cache
#: d'echec de `lecture_token` (300 s).
APP_ABSENT_TTL_S = 300.0


def _app_id_coffre(slug: str, timeout: float = COFFRE_LECTURE_S) -> str | None:
    """L'App ID, lu dans l'entree du coffre partage (`github-app <slug>`).

    La lecture est **memorisee** par slug (TTL 300 s) : un coffre muet est
    paye UNE fois par processus, pas une fois par appel (#28114 I6, mesure du
    24/12 : le tirage de lane rendait en 120 s).

    La lecture est BORNEE (`timeout`, 10 s par defaut) : elle tourne dans un
    fil, et la fonction rend `None` -- donc l'identite de base -- si le coffre
    ne repond pas dans le delai. Sans borne, un coffre lent tient l'appelant
    aussi longtemps qu'il lui faut (#30469).

    Le fil est `daemon` et n'ecrit que dans son dictionnaire local : un appel
    abandonne ne mute aucun etat du module, et il meurt avec le processus.
    Le cache d'echec de `lecture_token` (300 s) borne le nombre de fils
    abandonnes a un par slug et par tranche de cinq minutes.

    L'import du coffre est LOCAL : `gh_identity` est importe par des organes
    qui n'ont ni `pykeepass` ni besoin de l'App.
    """
    resultat: dict[str, object] = {}

    memo = _APP_ID_MEMO.get(slug)
    if memo is not None and memo[1] > time.time():
        return memo[0]

    def _lire() -> None:
        try:
            secrets_dir = str(Path(__file__).resolve().parents[1] / "secrets")
            if secrets_dir not in sys.path:
                sys.path.insert(0, secrets_dir)
            import agent_keyring  # noqa: PLC0415
            kp = agent_keyring.open_vault(quiet=True)
            entree = agent_keyring.find_entry(
                kp, f"{APP_VAULT_ENTRY}{slug}", agent_keyring.DEFAULT_GROUP)
        except (Exception, SystemExit) as exc:  # pragma: no cover - coffre absent, module absent
            # `SystemExit` inclus : `open_vault` leve `SystemExit(EXIT_UNKNOWN)`
            # quand le module `pykeepass` est absent, et `SystemExit` herite de
            # `BaseException` -- un `except Exception` seul laisse l'exception
            # remonter et tue l'organe au lieu de retomber sur le jeton normal.
            resultat["erreur"] = exc
            return
        resultat["entree"] = entree

    fil = threading.Thread(target=_lire, name=f"coffre-{slug}", daemon=True)
    fil.start()
    fil.join(timeout)
    if fil.is_alive():
        print(f"GH-IDENTITY (INFO): coffre muet au-dela de {timeout:.0f} s pour "
              f"l'App {slug} -- identite de base", file=sys.stderr)
        _APP_ID_MEMO[slug] = (None, time.time() + APP_ABSENT_TTL_S, True)
        return None
    erreur = resultat.get("erreur")
    if erreur is not None:
        print(f"GH-IDENTITY (INFO): coffre illisible pour l'App {slug} : "
              f"{type(erreur).__name__}", file=sys.stderr)
        _APP_ID_MEMO[slug] = (None, time.time() + APP_ABSENT_TTL_S, False)
        return None
    entree = resultat.get("entree")
    if entree is None:
        _APP_ID_MEMO[slug] = (None, time.time() + APP_ABSENT_TTL_S, False)
        return None
    app_id = (entree.username or "").strip() or None
    _APP_ID_MEMO[slug] = (app_id, time.time() + APP_ABSENT_TTL_S, False)
    return app_id


def _app_id_muet(slug: str) -> bool:
    """Le coffre de ce siege a-t-il repondu au-dela du delai (lecture muet) ?

    Verdict **negatif** partage : il autorise a propager l'absence d'App aux
    sous-processus (marqueur d'environnement), pour qu'ils ne rouvrent pas un
    coffre deja connu muet.
    """
    memo = _APP_ID_MEMO.get(slug)
    return bool(memo is not None and memo[2])


def _forge_depuis_le_coffre(slug: str, app_id: str, repo: str) -> str | None:
    """Le jeton d'installation, forge dans un sous-processus ou le coffre
    injecte la PEM dans l'environnement de l'enfant.

    La PEM ne transite ni par `argv` ni par le disque : le coffre l'injecte
    chez l'enfant, et l'enfant ne rend que le jeton.
    """
    scripts_dir = Path(__file__).resolve().parents[1]
    try:
        proc = subprocess.run(
            [
                sys.executable, str(scripts_dir / "secrets" / "agent_keyring.py"),
                "run",
                "--env", f"APP_PEM={APP_VAULT_ENTRY}{slug}",
                "--",
                sys.executable, str(scripts_dir / "secrets" / "github_app_token.py"),
                "--app-id", app_id,
                "--key-env", "APP_PEM",
                "--repo", repo,
                "--quiet",
            ],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=120,
        )
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    jeton = (proc.stdout or "").strip()
    return jeton or None


def lecture_token(slug: str | None = None, repo: str = DEFAULT_REPO,
                  key_dir: Path | str | None = None) -> str | None:
    """Le jeton d'installation de l'App de la lane, ou None.

    Deux sources, dans cet ordre :

    - la **PEM deposee** dans ``.secrets/github-apps/<slug>.pem`` (le flux App
      Manifest y ecrit la cle et la fiche qui porte l'App ID) ;
    - le **coffre partage** (`github-app <slug>`), qui porte la meme cle et
      l'App ID dans son champ `user`.

    Le jeton est memorise pour la duree de sa vie (une heure) : une passe de
    lecture ne le forge pas a chaque appel. L'ECHEC est memorise lui aussi
    (cinq minutes) : sans App, chaque appel GH ne doit pas rouvrir le
    coffre.
    """
    slug = slug or app_slug()
    if not slug:
        return None
    if os.environ.get(APP_ABSENT_ENV):
        # Le coffre a ete muet dans l'ARBRE de commande (verdict transmis par
        # l'environnement) : on ne le rouvre pas, on rend l'identite de base.
        return None
    memorise = _LECTURE_JETON.get((slug, repo))
    if memorise and memorise[1] > time.time():
        return memorise[0] or None

    dossier = app_key_dir(key_dir)
    pem = dossier / f"{slug}.pem"
    app_id = _app_id_fiche(slug, dossier)
    jeton: str | None = None
    if pem.is_file() and app_id:
        try:
            proc = subprocess.run(
                [
                    sys.executable,
                    str(Path(__file__).resolve().parents[1] / "secrets" / "github_app_token.py"),
                    "--app-id", app_id, "--key", str(pem), "--repo", repo, "--quiet",
                ],
                capture_output=True, text=True, encoding="utf-8", errors="replace",
                timeout=120,
            )
        except (OSError, subprocess.TimeoutExpired):
            proc = None
        if proc is not None and proc.returncode == 0:
            jeton = (proc.stdout or "").strip() or None
    if not jeton:
        app_id = app_id or _app_id_coffre(slug)
        if app_id:
            jeton = _forge_depuis_le_coffre(slug, app_id, repo)
        if not jeton and _app_id_muet(slug):
            # Coffre muet : le verdict negatif est pose dans l'ENVIRONNEMENT,
            # donc les sous-processus ne repayent pas l'attente (#28114 I6).
            os.environ[APP_ABSENT_ENV] = "1"
    _LECTURE_JETON[(slug, repo)] = (jeton or "", time.time() + (3000 if jeton else 300))
    return jeton


def read_env(base: dict | None = None) -> dict:
    """L'environnement des LECTURES : `GH_TOKEN` = jeton App quand il existe.

    L'environnement de base est copie, jamais modifie : l'ecriture garde le
    jeton qu'elle a resolu.
    """
    env = dict(base if base is not None else os.environ)
    jeton = lecture_token()
    if jeton:
        env["GH_TOKEN"] = jeton
    else:
        _annonce_repli_lecture()
    if os.environ.get(APP_ABSENT_ENV):
        # Le verdict negatif est recopie dans l'env rendu : le sous-processus
        # herite du verdict et ne rouvre pas le coffre muet.
        env[APP_ABSENT_ENV] = "1"
    return env


def _annonce_repli_lecture() -> None:
    global _LECTURE_ANNONCE
    if not _LECTURE_ANNONCE:
        _LECTURE_ANNONCE = True
        print(
            "GH-IDENTITY (INFO): pas de jeton App exploitable pour cette "
            "machine -- les lectures utilisent l'identite de base "
            "(seau partage). Pose : la cle deposee dans "
            f".secrets/{APP_KEY_DIRNAME}/, ou l'entree de coffre "
            f"'{APP_VAULT_ENTRY}<slug>'.",
            file=sys.stderr,
        )


@contextlib.contextmanager
def lecture(base: dict | None = None):
    """Fait passer les LECTURES de ce bloc sur le jeton App de la lane.

    Le jeton n'est pose que pendant le bloc et l'environnement est rendu a
    l'identique a la sortie : une ecriture faite hors du bloc garde le
    jeton du compte partage. L'absence d'App n'est pas silencieuse.
    """
    jeton = lecture_token()
    if not jeton:
        _annonce_repli_lecture()
        yield base
        return
    memorise = os.environ.get("GH_TOKEN")
    os.environ["GH_TOKEN"] = jeton
    try:
        yield base
    finally:
        if memorise is None:
            os.environ.pop("GH_TOKEN", None)
        else:
            os.environ["GH_TOKEN"] = memorise


def is_rate_limit_error(text: str) -> bool:
    return bool(RATE_LIMIT_RE.search(text or ""))


def rate_limit_banner(exc_text: str) -> str:
    """Ligne que l'appelant lit SANS --json : rc=2 rate-limit != rc=1 dossier absent.

    C'est la confusion des deux qui a coute ~3 h de merge le 2026-09-22, plus
    que le quota lui-meme.
    """
    detail = (exc_text or "").strip().splitlines()
    first = detail[0][:200] if detail else ""
    return (
        "[RATE-LIMIT] refus GitHub par epuisement de quota — ce n'est PAS un "
        "dossier absent (rc=1). Reessayer avec le jeton machine epingle : "
        "GH_TOKEN=$(gh auth token --user <compte-machine>). Motif : " + first
    )


def _cli(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--whoami", action="store_true",
        help="identite + quota GraphQL obtenus par le MEME chemin de resolution que les organes",
    )
    parser.add_argument(
        "--account", action="store_true",
        help="affiche uniquement le compte machine resolu (sans appel reseau)",
    )
    parser.add_argument(
        "--read", action="store_true",
        help="mode lecture : l'App de la machine est-elle exploitable ? "
             "(aucun jeton n'est affiche ; le seau de l'App est lu)",
    )
    args = parser.parse_args(argv)
    if args.account:
        print(machine_account())
        return 0
    if args.read:
        slug = app_slug()
        jeton = lecture_token()
        print(f"app={slug} jeton={'OBTENU' if jeton else 'ABSENT'}")
        if not jeton:
            return 1
        env = dict(os.environ, GH_TOKEN=jeton)
        proc = subprocess.run(
            ["gh", "api", "rate_limit", "--jq",
             '"graphql=\\(.resources.graphql.remaining)/\\(.resources.graphql.limit) '
             'core=\\(.resources.core.remaining)/\\(.resources.core.limit)"'],
            capture_output=True, text=True, encoding="utf-8", env=env,
        )
        if proc.returncode != 0:
            print(f"gh api rate_limit a echoue : {proc.stderr.strip()[:300]}",
                  file=sys.stderr)
            return 1
        print(proc.stdout.strip())
        return 0
    if args.whoami:
        try:
            pin_gh_token()
        except GhIdentityError as exc:
            print(f"GH-IDENTITY (FAIL): {exc}", file=sys.stderr)
            return 1
        proc = subprocess.run(
            ["gh", "api", "user", "--jq", ".login"],
            capture_output=True, text=True, encoding="utf-8",
        )
        if proc.returncode != 0:
            print(f"gh api user a echoue : {proc.stderr.strip()[:300]}", file=sys.stderr)
            return 1
        login = proc.stdout.strip()
        quota = subprocess.run(
            ["gh", "api", "rate_limit", "--jq", ".resources.graphql.remaining"],
            capture_output=True, text=True, encoding="utf-8",
        )
        print(f"login={login} graphql_remaining={quota.stdout.strip()}")
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":  # pragma: no cover
    sys.exit(_cli())
