#!/usr/bin/env python3
"""Plancher de temps entre le DERNIER commit de tete d'une PR et son merge.

Mandat user 2026-09-07 : « Je veux bien un delai de 2h oui stp, si certains
checks doivent durcir, n'hesite pas. »

Pourquoi ce module existe, et pourquoi il vit DANS le `PR gate`
--------------------------------------------------------------

Mesure du 2026-09-07 sur la protection de `main` :

    required_status_checks.contexts = ["PR gate"]
    required_pull_request_reviews  = null
    strict                          = false
    enforce_admins                  = false

Une seule surface peut refuser un merge sur ce depot : le check `PR gate`.
Aucune fenetre horaire n'existe nulle part -- une recherche des motifs
`datetime.now().hour`, `MERGE_HOURS`, `ALLOWED_HOURS` sur `scripts/` rend
zero -- et les deux seuls mecanismes temporels du depot ne gatent PAS un
merge :

  * `DWELL_HOURS_DEFAULT = 24.0` (`scripts/pick_idle_grain.py`) refuse de
    *proposer* une issue creee il y a moins de 24 h -- c'est un picker, pas
    un gate ;
  * l'attente bornee du `PR gate` (`--timeout-min 59` depuis le 2026-11-14,
    55 avant, 45 avant cela) attend que les constituants concluent -- elle ne
    differe rien une fois qu'ils sont verts.

D'ou l'attachement retenu : le plancher est evalue par le gate lui-meme,
**apres** que les constituants ont conclu verts, et **hors** de la boucle
d'attente. Aucun runner n'est tenu a dormir : un sommeil de 2 h tiendrait
2 h le slot que l'agregateur occupe deja.

Comment le rouge se leve tout seul
----------------------------------

Un check-run ne se re-evalue pas : rendu rouge a T+5 min parce que la tete est
jeune, il resterait rouge pour toujours si personne ne le rejouait. Deux
organes deja en place rejouent precisement ce cas de figure, sans qu'aucun ne
soit a ecrire :

  * `pr-gate-rerun.yml` -- `workflow_run` sur la fin d'un garde ;
  * `pr-gate-stale-sweep.yml` -- balayage periodique (`cron: '7 * * * *'`,
    mais cadence REELLE mesuree 2 h 33 - 5 h 18 entre tirs, #15197) qui
    selectionne exactement « une jambe `PR gate` rouge alors que tout le reste
    est vert », c'est-a-dire l'etat qu'une PR en attente de plancher presente,
    et **re-lance le run d'origine** (un POST d'un check-run homonyme atterrit
    dans une suite etrangere et GitHub ANDe les deux -- mesure #11519).

Consequence a assumer et a dire : le plancher est un PLANCHER, pas une
horloge. Une PR devient mergeable au premier balayage suivant l'ecoulement
des 2 h -- donc, a la cadence mesuree, entre 2 h 00 et ~7 h 20 apres son
dernier commit, pas a 2 h 00 pile et pas a 3 h 00 non plus.

Et la consequence qui compte pour une lane : cette fenetre est trop large
pour etre attendue. Le verdict le dit donc explicitement -- on enchaine un
autre grain, et on rejoue la jambe soi-meme apres l'ecoulement si on veut
la merger sans attendre le balayage. Le message NE DOIT PAS dire qu'aucun
geste n'est requis : c'etait faux (le balayage n'est pas horaire) et cela
transformait un minuteur en instruction d'attente. Voir #15726.

La date lue est celle du COMMITTER, pas de l'auteur
---------------------------------------------------

`--amend`, `rebase`, `gh pr update-branch` conservent la date d'auteur et
rafraichissent celle du committer. Le mandat parle du « dernier commit de
tete » : c'est la date de committer qui la porte. Une PR rebasee re-arme donc
son plancher, ce qui est le comportement voulu -- la tete qui va etre mergee
n'a jamais ete observee 2 h par la CI avant le rebase.

#16149 -- le rafraichissement de base ne re-arme plus le plancher qu'il franchit
--------------------------------------------------------------------------------

`gh pr update-branch` est le seul remede a un rouge perime (un `gh run rerun`
rejoue la base gelee d'origine), mais il cree un commit de fusion qui
rafraichit la date de committer : le remede re-armait les 120 min qu'il sert
a franchir -- une taxe de 2 h par reparation, sur un commit sans aucun
contenu d'auteur (son delta appartient a `main`, deja gate par ses propres
gardes). Le plancher se mesure desormais sur le DERNIER COMMIT QUI MODIFIE
LE COTE PR. Un rebase, lui, reecrit les commits d'auteur : single-parent, il
reste mesure -- le comportement voulu ci-dessus. Une fusion dont le second
parent n'est PAS sur la base (l'auteur incorpore sa propre sous-branche)
introduit du contenu d'auteur : elle reste mesuree aussi. Une filiation
illisible ne vaut pas reconnaissance de rafraichissement : la fusion se
mesure alors elle-meme (comportement d'avant #16149 -- plus strict, jamais
plus lache).

CR ai-01 2026-09-16 -- la forme des parents ne prouve pas l'absence de contenu
-----------------------------------------------------------------------------

Contre-exemple exact-tree (review CHANGES_REQUESTED sur la tete b722ae246f) :
un `git merge main` MANUEL avec resolution substantielle de conflit a
exactement la forme de parents d'un update-branch (second parent ancetre de
la base) tout en ecrivant du contenu d'auteur frais dans l'arbre. Remonter
sur la seule forme des parents exemptait a tort cette resolution : le
plancher etait mesure sur le vieux premier parent alors que la tete portait
du contenu jamais observe par la CI.

L'exemption exige desormais une PREUVE d'absence de contenu d'auteur :
l'arbre du commit de fusion doit etre IDENTIQUE a l'auto-merge de ses deux
parents, verifie par `git merge-tree --write-tree <P1> <P2>` (Git >= 2.38)
apres fetch borne des parents manquants. Un auto-merge impossible (conflits
-- sortie non nulle de merge-tree) prouve qu'un VRAI merge ne peut exister
qu'avec une resolution d'auteur : jamais exemptee. Une preuve indisponible
(git absent, fetch muet, sortie illisible) ne vaut PAS exemption : la fusion
se mesure elle-meme -- fail-closed, exactement comme une filiation
illisible. Le prix assume : un update-branch serveur dont la preuve echoue
pour raison d'infrastructure re-arme le plancher (2 h) ; c'est le trade-off
d'une frontiere de securite -- on ne franchit jamais sur une absence de
preuve.

CR ai-01 2026-09-16 19:10Z -- la preuve doit etre ATTEIGNABLE dans le gate
---------------------------------------------------------------------------

`pr-gate.yml` tourne sur un checkout `actions/checkout@v4` SANS fetch-depth
(shallow depth 1) et sparse. Dans cette topologie, chaque parent est ramene
en `--depth=1` : les deux parents n'ont aucun historique commun, `merge-base`
echoue, et `git merge-tree --write-tree` refuse de calculer ("unrelated
histories") -- la preuve d'equivalence etait INATTENABLE et meme un
update-branch serveur LEGITIME se re-armait 120 min. Le repair : avant
merge-tree, on approfondit le checkout par palliers bornes
(`git fetch --deepen=N`, cap `_DEEPEN_MAX_DEPTH`) jusqu'a rendre le
merge-base calculable. Au-dela du cap, ou dans un depot non shallow (des
historiques veritablement sans relation), la preuve reste indisponible ->
fail-closed : l'exemption ne franchit jamais sur une absence de preuve
(inchange).

Derogation
----------

Le label `merge-dwell-waived` leve le plancher pour la PR qui le porte. Il
existe pour un cas nomme : `main` est rouge et le correctif ne doit pas
attendre 2 h. Le module dit **dans le message** que la derogation a joue, pour
qu'elle reste lisible dans le log du gate et pas seulement dans la liste des
labels.

#18686 -- la derogation est VERIFIEE, pas crue
----------------------------------------------

Le login `jsboige` etant partage par toutes les lanes et par le user, aucun
controle par auteur de l'evenement ne distingue personne : le 01/10, une lane
a pose le label elle-meme sur deux PRs de contenu sans aucun rapport avec un
`main` rouge. Le gate verifie desormais lui-meme la condition que cette
section nommait deja : le label ne joue QUE si la tete de la branche par
defaut porte un check-run COMPLETE en conclusion `failure` (un rouge de `main`,
quelle que soit la suite qui le porte -- on ne re-resout pas « la suite que la
PR repare » : c'est une lecture de plus par PR labellisee, et un rouge est un
rouge). Le motif releve (nom du check en echec) est rendu dans le message.

Sinon le message dit « label present, condition non remplie » et le plancher
s'applique normalement. Une couleur de `main` ILLISIBLE ne vaut pas rouge :
la derogation ne franchise jamais sur une absence de preuve -- fail-closed,
comme l'exemption de rafraichissement plus haut. Le cas « issue de rouge main
citee dans le body » de l'organe n'est PAS implante : une citation d'issue
ouverte est porte par la moitie des PRs du depot, l'accepter rendrait la
derogation atteignable par n'importe quel body -- exactement le bypass que
l'organe vient de subir. Arbitrage documente dans la PR.

#26364, tranche T7 -- la COUCHE DE DECISION est sortie
----------------------------------------------------------

Le VERDICT du plancher, la FORME du message « plancher non ecoule », le
MOTIF d'un rouge, la MORT d'une racine shallow et le PARCOURS d'ascendance
vivent dans `scripts/ci/merge_dwell_decision.py`, un module NEUF et PUR :
il ne parle ni a `gh`, ni a `git`, ni au disque, ni a l'horloge. L'organe
garde les EFFETS -- il mesure -- et le module DECIDE.

Les noms restent accessibles depuis l'organe : `evaluate`,
`parse_pending_message`, `WAIVER_LABEL`, `SWEEP_MINUTE`,
`MAIN_RED_WORKFLOWS`, `MAIN_RED_CONCLUSIONS`, `MAIN_VERDICT_CONCLUSIONS`,
`MAIN_RED_HISTORY_LIMIT` et `main_red_declared_check` y sont
RE-EXPORTS, et les quatre fonctions a effet (`_main_red_motif`,
`_repair_motif`, `prune_dead_shallow_roots`, `_ancestry_readable`) y gardent
leur signature et leur comportement.

"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path



#: Plancher par defaut, en minutes. 120 = le mandat user du 2026-09-07.
DEFAULT_DWELL_MIN = 120.0

# La COUCHE DE DECISION du plancher (le verdict, la forme du message, le
# motif d'un rouge, la mort d'une racine shallow, le parcours d'ascendance)
# sort dans `scripts/ci/merge_dwell_decision.py` : un module NEUF et PUR.
# L'organe garde les EFFETS (`gh`, `git`, disque) ; il mesure, le module decide.
try:
    import merge_dwell_decision as md
except ImportError:  # meme shim que check_lib_versions (tests hors scripts/ci/)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import merge_dwell_decision as md

from merge_dwell_decision import (  # noqa: E402
    MAIN_RED_CONCLUSIONS,
    MAIN_RED_HISTORY_LIMIT,
    MAIN_RED_WORKFLOWS,
    MAIN_VERDICT_CONCLUSIONS,
    SWEEP_MINUTE,
    WAIVER_LABEL,
    evaluate,
    main_red_declared_check as main_red_declared_check,
    parse_pending_message,
)




class DwellError(RuntimeError):
    """Etat de plancher illisible. Rule 1 du gate : on refuse, on ne passe pas."""


def parse_iso8601(value: str) -> datetime:
    """Parse une date ISO-8601 GitHub (`2026-09-07T09:48:43Z`) en aware-UTC.

    `datetime.fromisoformat` n'accepte le `Z` qu'a partir de Python 3.11 ; le
    remplacement explicite garde le module lisible sur 3.10, la version
    plancher annoncee par `CLAUDE.md` section E.
    """
    text = (value or "").strip()
    if not text:
        raise DwellError("date vide")
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        parsed = datetime.fromisoformat(text)
    except ValueError as exc:
        raise DwellError("date illisible: {!r}".format(value)) from exc
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed.astimezone(timezone.utc)




def _gh_json(path: str) -> object:
    try:
        completed = subprocess.run(
            ["gh", "api", path],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=False,
        )
    except FileNotFoundError as exc:  # pragma: no cover - environnement
        raise DwellError("gh CLI absent: {}".format(exc)) from exc
    if completed.returncode != 0:
        raise DwellError(
            "gh api {} a echoue (exit {}): {}".format(
                path, completed.returncode, completed.stderr.strip()[:300]
            )
        )
    try:
        return json.loads(completed.stdout)
    except json.JSONDecodeError as exc:
        raise DwellError("reponse non-JSON de gh api {}".format(path)) from exc


def _commit_payload(repo: str, sha: str, fetch=_gh_json) -> dict:
    payload = fetch("repos/{}/commits/{}".format(repo, sha))
    if not isinstance(payload, dict):
        raise DwellError("payload commit inattendu pour {}".format(sha[:12]))
    return payload


def _committer_date(payload: dict, sha: str) -> datetime:
    committer = ((payload.get("commit") or {}).get("committer") or {})
    date = committer.get("date")
    if not date:
        raise DwellError("pas de commit.committer.date sur {}".format(sha[:12]))
    return parse_iso8601(date)


def head_committed_at(repo: str, sha: str, fetch=_gh_json) -> datetime:
    """Date de COMMITTER de `sha`. Leve `DwellError` si elle est illisible."""
    return _committer_date(_commit_payload(repo, sha, fetch), sha)


def _second_parent_is_base_ancestor(
    repo: str, parent_sha: str, base_sha: str, fetch=_gh_json
) -> bool:
    """#16149 : le second parent du commit de fusion est-il un ancetre de la
    base ? C'est la signature d'un rafraichissement de base (`gh pr
    update-branch` comme `git merge main` manuel). L'egalite directe evite
    l'appel compare ; sinon `compare/{base}...{parent}` rend "behind" quand
    parent est un ancetre de base. Une lecture illisible ne vaut PAS
    reconnaissance : False, la fusion se mesure alors elle-meme (comportement
    d'avant #16149 -- plus strict, jamais plus lache)."""
    if parent_sha == base_sha:
        return True
    try:
        cmp = fetch(
            "repos/{}/compare/{}...{}".format(repo, base_sha, parent_sha)
        )
    except DwellError:
        return False
    if not isinstance(cmp, dict):
        return False
    return cmp.get("status") in ("behind", "identical")


def _default_run_git(args):
    """Execute `git <args>` dans le depot courant (le gate tourne a la racine
    du checkout). Renvoie (returncode, stdout) ; les erreurs d'execution
    remontent a l'appelant, qui les traite en preuve indisponible."""
    completed = subprocess.run(
        ["git"] + list(args),
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=False,
    )
    return completed.returncode, completed.stdout


#: Refs candidates pour la base canonique, du plus canonique au plus large.
#: La porte de pile (cf. `check_adjoint_prevalidation.py`) mesure
#: ``main..tete`` ; le gate exige `baseRefName == main`, donc la base est
#: toujours `main`.
_BASE_REF_CANDIDATES = (
    "refs/remotes/origin/main",
    "origin/main",
    "main",
)


def _resolve_base_ref(run_git):
    """La ref de la base resolue localement, ou None.

    Aucun candidat resolu = base inconnue (checkout minimal) : les appelants
    traitent alors le depot comme potentiellement tronque, comme avant le
    correctif #23089.
    """
    for ref in _BASE_REF_CANDIDATES:
        try:
            rc, _ = run_git(["rev-parse", "--verify", "--quiet", ref + "^{commit}"])
        except (OSError, subprocess.SubprocessError):
            return None
        if rc == 0:
            return ref
    return None


def shallow_boundary_shas(run_git):
    """Les SHA declares comme racines shallow par le depot (`.git/shallow`).

    Chaque ligne est un commit dont l'ascendance est coupee. Le fichier peut
    etre absent (depot complet) : la liste est alors vide.
    """
    try:
        rc, out = run_git(["rev-parse", "--git-path", "shallow"])
    except (OSError, subprocess.SubprocessError):
        return []
    if rc != 0:
        return []
    path = (out or "").strip()
    if not path:
        return []
    try:
        with open(path, encoding="utf-8") as handle:
            return [line.strip() for line in handle if line.strip()]
    except OSError:
        return []


def base_history_truncated(run_git=None, base_ref=None):
    """L'historique de la base est-il REELLEMENT tronque ?

    `git rev-parse --is-shallow-repository` rend `true` des que `.git/shallow`
    porte UNE ligne -- y compris des racines mortes, sans rapport avec la base.
    Mesure (ai-01, 2026-10-28) : six bornes etrangeres a l'historique de
    `main`, booleen `true` en permanence, alors que `main` etait complet
    (18 788 commits visibles, le compte de l'API). Un predicat base sur ce
    booleen seul ne protege donc rien : la jambe locale resterait
    atteignable, et le clone complet serait rendu superficiel par le fetch.

    Seule une borne qui est un ANCETRE de la base tronque l'historique de la
    base -- c'est la seule question que pose un calcul `main..tete`. Base
    inconnue (aucun candidat resolu) : on repond conservativement `True`, le
    depot est traite comme tronque (comportement d'avant le correctif).
    """
    if run_git is None:
        run_git = _default_run_git
    try:
        rc, out = run_git(["rev-parse", "--is-shallow-repository"])
    except (OSError, subprocess.SubprocessError):
        return False
    if rc != 0 or (out or "").strip() != "true":
        return False
    boundaries = shallow_boundary_shas(run_git)
    if not boundaries:
        return False
    if base_ref is None:
        base_ref = _resolve_base_ref(run_git)
    if base_ref is None:
        return True
    for sha in boundaries:
        try:
            rc, _ = run_git(["merge-base", "--is-ancestor", sha, base_ref])
        except (OSError, subprocess.SubprocessError):
            return True
        if rc == 0:
            return True
    return False


def _shallow_path(run_git):
    """Le chemin du fichier `.git/shallow` du depot courant, ou None."""
    try:
        rc, out = run_git(["rev-parse", "--git-path", "shallow"])
    except (OSError, subprocess.SubprocessError):
        return None
    if rc != 0:
        return None
    return (out or "").strip() or None


def _raw_parents(sha, run_git):
    """TOUS les parents BRUTS d'un commit, ou None si l'objet est illisible.

    Les parents sont lus dans l'objet commit lui-meme (`git cat-file commit`)
    et non par `rev-list --parents` : sur une frontiere shallow, le graft
    MASQUE les parents a la traversee (mesure : `rev-list --parents` rend le
    seul sha, sans parent), alors que l'objet conserve ses lignes `parent`.
    Ce sont ces lignes qui disent si la frontiere tranche un historique reel
    ou si elle ne masque rien du tout.

    Tous les parents, et pas seulement le premier : le graft coupe la
    traversee de TOUS les parents d'un commit de fusion, donc un second
    parent absent est exactement aussi dangereux a exposer que le premier.
    Une liste vide signifie « racine d'histoire » ; `None` signifie
    « illisible », et les deux ne se confondent pas.
    """
    try:
        rc, out = run_git(["cat-file", "commit", sha])
    except (OSError, subprocess.SubprocessError):
        return None
    if rc != 0:
        return None
    return [
        line.split(" ", 1)[1].strip()
        for line in (out or "").splitlines()
        if line.startswith("parent ")
    ]


def _first_parent(sha, run_git):
    """Le premier parent BRUT d'un commit, ou None (racine d'histoire ou illisible)."""
    parents = _raw_parents(sha, run_git)
    return parents[0] if parents else None






def _ancestry_readable(sha, run_git):
    """L'ascendance COMPLETE de `sha` est-elle presente dans la base d'objets ?

    C'est la condition qui rend sur a retirer une frontiere shallow dont le
    parent est present (#23089, option (a) demandee par le coordinateur) :
    tant que le parcours atteint une VRAIE racine d'histoire sans rencontrer
    d'objet absent, le graft ne masque rien, et le retirer ne coupe aucun
    `git log`.

    La lecture procede par bonds : `rev-list --max-parents=0` rend les
    racines atteignables, greffes COMPRISES (une frontiere declaree y
    apparait comme une racine) ; pour chaque racine on relit ses parents
    BRUTS dans l'objet, et on repart au-dessus de ceux qui en ont encore un.
    Une racine dont les parents bruts sont absents de la liste est une vraie
    racine ; celle qui en porte encore un est une frontiere de graft et se
    detend a son tour. Le parcours ne conclut que lorsque la pile est vide :
    une seule branche qui atteint une vraie racine ne suffit pas, car une
    frontiere de FUSION peut en avoir une complete et l'autre tronquee.

    Ce que la fonction mesure est le graphe de COMMITS, pas les arbres : un
    blob absent ne fait pas echouer un `rev-list` de commits, et le graft
    shallow ne coupe que les commits.

    Lecture impossible, objet absent, budget epuise -> `False`. Le doute ne
    retire jamais rien.

    L'organe garde les EFFETS : il interroge `git` (`rev-list`, `cat-file`)
    et passe les MESURES au module pur, qui tient le parcours (budget, graft,
    lecture refusee) et rend le verdict.
    """
    state = md.ancestry_state(sha)
    while True:
        verdict, mesure, state = md.ancestry_step(state)
        if verdict is not None:
            return verdict
        kind, cible = mesure
        if kind == "roots":
            try:
                rc, out = run_git(["rev-list", "--max-parents=0", cible])
            except (OSError, subprocess.SubprocessError):
                rc, out = 1, ""
            racines = (out or "").split() if rc == 0 else []
            verdict, state = md.ancestry_roots(state, rc == 0, racines)
        else:
            verdict, state = md.ancestry_parents(
                state, _raw_parents(cible, run_git)
            )
        if verdict is not None:
            return verdict




#: Borne de lecture des reflogs dans `_alive_tips`. Un reflog de depot actif
#: peut porter des dizaines de milliers d'entrees ; au-dela de cette borne on
#: garde les plus recentes (l'ordre de `git reflog` est du plus recent au plus
#: ancien), et `_reachable_from` reste fail-safe sur ce qui n'a pas ete lu.
_ALIVE_TIPS_RELOG_MAX = 500


def _alive_tips(run_git):
    """Les tetes depuis lesquelles une racine shallow peut etre ATTEINTE.

    `for-each-ref` ne voit que les refs. Trois temoins d'historique vive lui
    echappent : un `HEAD` detache, le `HEAD` de chaque worktree lie, et les
    entrees de reflog. Une racine atteinte depuis l'un d'eux n'est PAS morte :
    la retirer couperait un `git log` reel (#23110, reserve ai-01 du
    2026-10-28).

    Lecture impossible -> liste vide, et c'est `_reachable_from` qui protege :
    un doute ne retire jamais rien.
    """
    tips: list[str] = []
    seen: set[str] = set()

    def add(raw):
        sha = (raw or "").strip()
        if sha and sha not in seen:
            seen.add(sha)
            tips.append(sha)

    def read(argv):
        try:
            rc, out = run_git(argv)
        except (OSError, subprocess.SubprocessError):
            return ""
        return out or "" if rc == 0 else ""

    add(read(["rev-parse", "HEAD"]))
    # Worktrees lies : un worktree en HEAD detache n'apparait dans aucune ref,
    # et son HEAD est distinct de celui du depot courant. On demande son HEAD
    # par chemin (`-C <path>`) plutot que de lire la ligne `HEAD <sha>` du
    # porcelain (git >= 2.36 seulement) : la meme reponse sur toute version.
    for line in read(["worktree", "list", "--porcelain"]).splitlines():
        if line.startswith("worktree "):
            path = line.split(" ", 1)[1].strip()
            if path:
                add(read(["-C", path, "rev-parse", "HEAD"]))
        elif line.startswith("HEAD "):
            add(line.split(" ", 1)[1])
    # Les reflogs retiennent des tetes qu'aucune ref ne porte plus.
    for line in read(["reflog", "--format=%H", "--all"]).splitlines()[:_ALIVE_TIPS_RELOG_MAX]:
        add(line)
    return tips


def _reachable_from(sha, tip, run_git):
    """`sha` est-il un ancetre de `tip` (lui-meme inclus) ?

    Lecture impossible -> `True` : on ne retire pas une racine sur un doute.
    Retirer une racine VIVANTE casse le parcours qui la traversait, alors que
    laisser une racine morte ne coute qu'un booleen `is-shallow-repository`.
    """
    try:
        rc, _ = run_git(["merge-base", "--is-ancestor", sha, tip])
    except (OSError, subprocess.SubprocessError):
        return True
    return rc == 0


def _mesure_racine_shallow(mesure, sha, faits, tips, run_git):
    """UNE mesure sur une racine shallow : l'organe parle a git, le module decide.

    Les mesures, dans l'ordre ou le module les demande :
    * `refs` : une ref contient-elle la racine ? (`for-each-ref --contains`) ;
    * `reachable` : HEAD, HEAD de worktree ou reflog l'atteignent-ils ?
    * `parents` : les parents BRUTS de la racine (`cat-file commit`) ;
    * `parent_present` : le premier parent est-il present (`cat-file -e`) ?
    * `ancestry_readable` : l'ascendance complete est-elle lisible ?

    `None` rend une lecture IMPOSSIBLE : le module la traite comme un doute
    et garde la racine.
    """
    if mesure == "refs":
        try:
            rc, out = run_git(
                ["for-each-ref", "--contains", sha, "--format=%(refname)"]
            )
        except (OSError, subprocess.SubprocessError):
            return None
        return rc == 0 and bool((out or "").strip())
    if mesure == "reachable":
        return any(_reachable_from(sha, tip, run_git) for tip in tips)
    if mesure == "parents":
        return _raw_parents(sha, run_git)
    if mesure == "parent_present":
        parents = faits.get("parents") or []
        try:
            rc, _ = run_git(["cat-file", "-e", parents[0] + "^{commit}"])
        except (OSError, subprocess.SubprocessError):
            return None
        return rc == 0
    if mesure == "ancestry_readable":
        return _ancestry_readable(sha, run_git)
    raise ValueError("mesure inconnue: {!r}".format(mesure))


def prune_dead_shallow_roots(run_git=None):
    """Retire les racines shallow MORTES du depot courant.

    Une racine shallow declaree dans `.git/shallow` que plus aucune ref ne
    contient, et dont le parent est absent du depot, ne sert a rien : elle
    ne masque aucun historique (il n'existe pas ici) et elle rend le depot
    "shallow" en permanence -- `git rev-parse --is-shallow-repository` rend
    alors `true` pour toujours, et toute garde fondee sur ce booleen croit
    le depot tronque alors que son historique est complet.

    Mesure (ai-01, 2026-10-28) : six racines de cette sorte dans le clone du
    coordinateur, que `git fetch --unshallow` n'efface pas (il n'a rien a
    approfondir pour elles : leur parent n'existe pas dans ce depot).

    **Second cas, mesure sur le meme clone le 2026-11-01 (option (a) du
    coordinateur)** : les six racines ont en realite leur parent PRESENT, et
    l'ancien critere les gardait toutes -- `--prune-shallow` rendait 0 et
    `is-shallow-repository` restait `true` indefiniment. Une frontiere qu'on
    peut PROUVER sans effet est morte aussi : si tous ses parents bruts sont
    presents et que l'ascendance complete est lisible
    (`_ancestry_readable`), le graft ne masque rien, et le retirer ne coupe
    aucun parcours. Le retrait n'a lieu que sur cette preuve ; parent present
    mais ascendance illisible = frontiere GARDEE.

    Le retrait n'enleve rien : une racine qu'aucune ref ne contient n'est
    atteignable par aucun parcours de l'historique, et soit son parent etait
    deja absent -- le parcours s'arretait la de toute facon --, soit son
    ascendance entiere est presente, donc rien n'est plus masque. Seule la
    reponse "shallow" du depot change.

    **Commande EXPLICITE, jamais appelee par une garde (#23110).** La porte
    pile (`check_adjoint_prevalidation.build_stack_index`) appelait cette
    fonction a chaque passe : une lecture y ecrivait dans `.git/shallow` du
    clone de l'appelant, alors que la liste des racines shallow appartient au
    transport (`.git/shallow` est ce que `fetch` et `clone` ecrivent). Le
    geste se fait donc a la main, par `merge_dwell.py --prune-shallow`, quand
    l'operateur constate qu'un depot complet se declare shallow.

    Le critere d'une racine VIVANTE ne se limite pas aux refs : `HEAD`, le
    `HEAD` de chaque worktree lie et les reflogs comptent aussi, par
    atteignabilite (`merge-base --is-ancestor`) et non par identite.

    Renvoie les SHA retires (liste vide si rien a faire).
    """
    if run_git is None:
        run_git = _default_run_git
    boundaries = shallow_boundary_shas(run_git)
    if not boundaries:
        return []
    tips = _alive_tips(run_git)
    dead: list[str] = []
    for sha in boundaries:
        # L'organe MESURE, le module DECIDE : a chaque etape, le module dit
        # ce qu'il reste a mesurer, l'organe prend la mesure et la rapporte.
        # Les mesures sont prises dans le meme ordre qu'avant, et une racine
        # VIVANTE n'est pas mesuree jusqu'au bout -- une racine morte se
        # prouve par l'absence de toute attache, pas par une lecture de plus.
        faits: dict = {}
        while True:
            verdict = md.prune_verdict(faits)
            if verdict is not None:
                if verdict:
                    dead.append(sha)
                break
            mesure = md.prune_next_measure(faits)
            faits[mesure] = _mesure_racine_shallow(
                mesure, sha, faits, tips, run_git
            )


    if not dead:
        return []
    path = _shallow_path(run_git)
    if not path:
        return []
    keep = [sha for sha in boundaries if sha not in dead]
    if not keep:
        # Plus aucune frontiere : le FICHIER lui-meme doit disparaitre.
        # Mesure (2026-10-28) : `git rev-parse --is-shallow-repository`
        # reste `true` tant que `.git/shallow` EXISTE, meme vide -- le
        # booleen teste la presence du fichier, pas son contenu. Un fichier
        # laisse en place maintiendrait donc le depot "shallow" en
        # permanence, exactement comme les racines mortes qu'on vient de
        # retirer.
        try:
            os.unlink(path)
        except OSError:
            return []
        return dead
    temporary = path + ".prune-tmp"
    try:
        with open(temporary, "w", encoding="utf-8", newline="\n") as handle:
            for sha in keep:
                handle.write(sha + "\n")
        os.replace(temporary, path)
    except OSError:
        try:
            os.unlink(temporary)
        except OSError:
            pass
        return []
    return dead


def _ensure_commit_present(sha, run_git):
    """Best effort : ramener localement un parent absent avant merge-tree.
    Le checkout du gate porte le cote PR ; la base, elle, peut manquer. Un
    echec ici n'est PAS fatal : merge-tree echouera ensuite et la fusion se
    mesurera elle-meme (fail-closed, cf. CR 2026-09-16). L'approfondissement
    qui rendra le merge-base calculable est gere par `_deepen_until_merge_base`.

    #23089 : `--depth=1` sur un depot COMPLET y cree une borne superficielle
    -- le depot passe shallow alors que son historique etait complet, et les
    calculs `main..tete` se mettent a voir des commits deja merges comme
    « propres » (faux « stack top », #22244 et #22252 rendues BLOCKED sur des
    squash deja merges le 2026-10-28). La borne n'a de sens que dans un
    depot dont l'historique de la base est DEJA tronque : le checkout du gate,
    qui est shallow par construction. Ailleurs, le fetch se fait sans
    `--depth` et ne rend jamais le depot superficiel.
    """
    try:
        rc, _ = run_git(["cat-file", "-e", sha + "^{commit}"])
        if rc == 0:
            return
        if base_history_truncated(run_git):
            run_git(["fetch", "--depth=1", "--quiet", "origin", sha])
        else:
            run_git(["fetch", "--quiet", "origin", sha])
    except (OSError, subprocess.SubprocessError):
        pass  # best effort : merge-tree echouera, la fusion se mesurera


#: Bornes de l'approfondissement shallow (CR ai-01 2026-09-16 19:10Z). Le
#: checkout du gate est shallow (actions/checkout@v4 sans fetch-depth, depth
#: 1) : deux parents ramenes en --depth=1 n'ont aucun historique commun, et
#: merge-tree refuse alors de calculer -- le cas legitime update-branch se
#: re-armait. On approfondit par palliers croissants jusqu'au merge-base ;
#: au-dela de la borne, la preuve reste indisponible -> fail-closed.
_DEEPEN_START_DEPTH = 64
_DEEPEN_FACTOR = 2
_DEEPEN_MAX_DEPTH = 1024


def _merge_base_available(first, second, run_git):
    """Le merge-base des deux parents est-il calculable localement ?
    Une execution defaillante vaut indisponible (False), jamais acquise."""
    try:
        rc, _ = run_git(["merge-base", first, second])
        return rc == 0
    except (OSError, subprocess.SubprocessError):
        return False


def _is_shallow_repository(run_git):
    """Le checkout courant est-il shallow ? `git fetch --deepen` y est
    refuse : un merge-base introuvable dans un depot COMPLET est un
    veritable unrelated-histories, qui reste fail-closed sans aucun fetch."""
    try:
        rc, out = run_git(["rev-parse", "--is-shallow-repository"])
        return rc == 0 and (out or "").strip() == "true"
    except (OSError, subprocess.SubprocessError):
        return False


def _deepen_until_merge_base(first, second, run_git):
    """Best effort borne : rendre le merge-base de deux parents calculable.

    `git fetch --deepen=N` approfondit TOUTES les frontieres shallow du
    checkout (y compris les parents ramenes par sha en --depth=1) ; le
    merge-base est re-teste apres chaque pallier. Echec ou cap atteint :
    False -- merge-tree echouera ensuite et la fusion se mesurera elle-meme
    (fail-closed, cf. CR 2026-09-16). Ne leve jamais."""
    if not _is_shallow_repository(run_git):
        return False
    depth = _DEEPEN_START_DEPTH
    while depth <= _DEEPEN_MAX_DEPTH:
        try:
            rc, _ = run_git(
                ["fetch", "--deepen={}".format(depth), "--quiet", "origin"]
            )
            if rc == 0 and _merge_base_available(first, second, run_git):
                return True
        except (OSError, subprocess.SubprocessError):
            return False
        depth *= _DEEPEN_FACTOR
    return False


def _auto_merge_tree(first, second, run_git):
    """Tree OID de l'auto-merge de deux parents, ou None si non calculable.

    `git merge-tree --write-tree` (Git >= 2.38) ecrit l'arbre du merge
    automatique SANS toucher a l'index ni au worktree, et sort non nul en
    cas de conflits -- un merge reel n'existe alors qu'avec une resolution
    d'auteur : jamais content-free. Dans le checkout shallow du gate, les
    parents sont d'abord approfondis par palliers bornes jusqu'a rendre le
    merge-base calculable (CR ai-01 2026-09-16 19:10Z). Toute execution
    defaillante (git absent, OSError, sortie vide) vaut preuve indisponible :
    None, fail-closed."""
    try:
        if not _merge_base_available(first, second, run_git):
            _deepen_until_merge_base(first, second, run_git)
        rc, out = run_git(["merge-tree", "--write-tree", first, second])
    except (OSError, subprocess.SubprocessError):
        return None
    if rc != 0:
        return None
    for line in (out or "").splitlines():
        oid = line.strip()
        if oid:
            return oid
    return None


def _tree_sha(payload):
    commit = payload.get("commit") or {}
    tree = commit.get("tree") or {}
    return tree.get("sha") if isinstance(tree, dict) else None


#: Borne de la remontee first-parent : au-dela, l'etat est pathologique (une
#: PR accumule rarement 50 rafraichissements de base non rebases) et on
#: refuse plutot que de mesurer silencieusement un commit arbitraire.
_MAX_WALK = 50


def last_authoritative_committed_at(
    repo: str,
    sha: str,
    base_sha: str,
    fetch=_gh_json,
    run_git=None,
) -> datetime:
    """#16149 : date de COMMITTER du dernier commit qui modifie le cote PR.

    La remontee est celle de `last_authoritative_sha` ; seule la date du
    commit atteint est rendue ici."""
    current, payload = _walk_authoritative(repo, sha, base_sha, fetch, run_git)
    return _committer_date(payload, current)


def last_authoritative_sha(
    repo: str,
    sha: str,
    base_sha: str,
    fetch=_gh_json,
    run_git=None,
) -> str:
    """SHA du dernier commit qui modifie le cote PR (meme remontee que le
    plancher DWELL). Deux tetes qui rendent le meme SHA ne different que par
    des rafraichissements de base PROUVES content-free : c'est ce que lit
    `merge_ready` pour savoir si l'approbation du coordinateur, posee sur une
    tete anterieure, couvre encore le contenu de la tete courante."""
    current, _payload = _walk_authoritative(repo, sha, base_sha, fetch, run_git)
    return current


def _empty_commit_parent(repo, payload, base_sha, fetch):
    """Parent d'un commit VIDE du cote PR, ou None.

    Un commit vide (`git commit --allow-empty`, pousse pour relancer la CI)
    ne modifie pas le cote PR : il ne doit ni rearmer le plancher, ni perimer
    l'approbation du coordinateur. Mesure fondatrice : #26899, approuvee,
    plancher rearme de 2 h le 2026-11-16 par un commit « reveil a arbre
    identique ».

    Trois preuves, toutes requises : la liste `files` du commit est presente
    et vide (aucun appel de plus dans le cas courant) ; l'arbre du parent est
    identique a celui du commit ; le parent est du cote PR (il n'est pas un
    ancetre de la base). Une preuve absente ou illisible rend None : le
    commit se mesure lui-meme, comme avant -- fail-closed."""
    files = payload.get("files")
    if not isinstance(files, list) or files:
        return None
    parent = ((payload.get("parents") or [{}])[0] or {}).get("sha") or ""
    tree = _tree_sha(payload)
    if not parent or not tree:
        return None
    try:
        parent_tree = _tree_sha(_commit_payload(repo, parent, fetch))
    except DwellError:
        return None
    if parent_tree != tree or parent == base_sha:
        return None
    try:
        cmp = fetch("repos/{}/compare/{}...{}".format(repo, base_sha, parent))
    except DwellError:
        return None
    # « ahead » / « diverged » : le parent porte des commits absents de la
    # base, il est du cote PR. « behind » / « identical » / illisible : non.
    if not isinstance(cmp, dict) or cmp.get("status") not in ("ahead", "diverged"):
        return None
    return parent


def _walk_authoritative(repo, sha, base_sha, fetch, run_git):
    """Remontee first-parent commune au plancher DWELL et a `merge_ready`.

    Remonte la chaine first-parent au-dela des fusions de rafraichissement
    de base PROUVEES content-free : deux parents, le SECOND ancetre de la
    base, ET l'arbre du commit identique a l'auto-merge des parents (CR
    ai-01 2026-09-16 : la forme des parents seule n'exempte pas une
    resolution manuelle de conflit). Le rebase, la fusion d'une sous-branche
    propre, une resolution d'auteur et toute fusion dont la preuve
    d'equivalence est indisponible restent mesurees -- fail-closed. Elle
    franchit aussi les commits VIDES du cote PR (`_empty_commit_parent`)."""
    if run_git is None:
        run_git = _default_run_git
    current = sha
    for _ in range(_MAX_WALK):
        payload = _commit_payload(repo, current, fetch)
        parents = payload.get("parents") or []
        if len(parents) == 2:
            second = (parents[1] or {}).get("sha") or ""
            if second and _second_parent_is_base_ancestor(
                repo, second, base_sha, fetch
            ):
                first = (parents[0] or {}).get("sha")
                if not first:
                    raise DwellError(
                        "fusion sans premier parent sur {}".format(current[:12])
                    )
                # CR 2026-09-16 : preuve d'absence de contenu d'auteur.
                # L'arbre du merge doit etre exactement l'auto-merge ; sinon
                # (resolution substantif, conflits, preuve muette) la fusion
                # se mesure elle-meme.
                _ensure_commit_present(first, run_git)
                _ensure_commit_present(second, run_git)
                auto_tree = _auto_merge_tree(first, second, run_git)
                merge_tree = _tree_sha(payload)
                if auto_tree and merge_tree and auto_tree == merge_tree:
                    current = first
                    continue
                return current, payload
        if len(parents) == 1:
            parent = _empty_commit_parent(repo, payload, base_sha, fetch)
            if parent:
                current = parent
                continue
        return current, payload
    raise DwellError(
        "chaine first-parent de plus de {} fusions de base depuis {} "
        "-- etat pathologique, refus".format(_MAX_WALK, sha[:12])
    )


def _pr_payload(repo: str, pr_number: int, fetch=_gh_json) -> dict:
    payload = fetch("repos/{}/pulls/{}".format(repo, pr_number))
    if not isinstance(payload, dict):
        raise DwellError("payload PR inattendu pour #{}".format(pr_number))
    return payload


def _labels_carry_waiver(payload: dict) -> bool:
    names = {
        (label or {}).get("name", "")
        for label in (payload.get("labels") or [])
        if isinstance(label, dict)
    }
    return WAIVER_LABEL in names


def is_waived(repo: str, pr_number: int, fetch=_gh_json) -> bool:
    """La PR porte-t-elle `merge-dwell-waived` ?

    Un echec de lecture n'est PAS une derogation : il remonte en `DwellError`
    et le gate refuse (rule 1). Lire « pas de label » d'une API muette est
    exactement le zero propre que le harnais interdit de croire.

    #18686 : ceci ne dit PAS que la derogation JOUE -- seulement que le label
    est pose. La condition (main rouge) est verifiee par `_main_red_motif`,
    consommee par `check`.
    """
    return _labels_carry_waiver(_pr_payload(repo, pr_number, fetch))


def _default_branch(repo: str, fetch=_gh_json) -> str:
    payload = fetch("repos/{}".format(repo))
    branch = payload.get("default_branch") if isinstance(payload, dict) else None
    if not branch:
        raise DwellError("pas de default_branch sur {}".format(repo))
    return branch




def _main_red_motif(repo: str, fetch=_gh_json,
                    checkrun_grain: bool = True) -> "str | None":
    """#18686 + #18790 + #18796 + #32470 : motif de rouge observable sur la
    branche par defaut, ou None si vert.

    Deux grains, dans cet ordre :

    1. **le grain des RUNS** -- le plus frais des workflows de
       `MAIN_RED_WORKFLOWS`, pli latest-wins ;
    2. **le grain du CHECK-RUN** (`_main_red_checkrun_motif`), consulte
       SEULEMENT quand le premier ne rend aucune couleur. C'est le grain
       de la sentinelle `main-red` (`merge_ready._scripts_tests_check`).

    Pourquoi le second grain (#32470) : le grain des runs ne voit un run
    que lorsqu'il est `completed`. Mesure du 2026-12-16 : a 10:23Z, le
    run du commit rouge `b0584ae3fcc` etait encore `queued` -- son job
    `Scripts Tests (CPU) (3)` etait pourtant TERMINE en `failure` -- et les
    runs suivants de `main` etaient `cancelled`. La couleur de `main` etait
    donc ILLISIBLE, la derogation restait fermee, et la PR qui reparait
    `main` (#32460) attendait son plancher de 120 min pendant que la
    sentinelle retenait le pool entier : les deux organes se bloquaient
    mutuellement.

    `checkrun_grain=False` coupe la seconde lecture : un appelant qui ne
    veut pas lire l'historique de la branche (ou qui veut le grain des
    runs seul) le demande explicitement.

    L'organe garde les EFFETS : il lit les runs des workflows de
    `MAIN_RED_WORKFLOWS` sur l'API, puis passe les MESURES au module pur,
    qui tire le verdict -- le plus frais des workflows, pli latest-wins --
    et rend le motif. Le raisonnement complet (pourquoi les check-runs de la
    tete, pourquoi la fenetre globale des runs) est dans le module.

    Une couleur ILLISIBLE ne vaut PAS rouge : None, la derogation ne
    franchise jamais sur une absence de preuve -- fail-closed, comme
    l'exemption de rafraichissement de base. Pas de DwellError ici : un
    label dont la condition ne peut pas etre prouvee retombe sur le
    plancher NORMAL, le gate continue de mesurer sans refuser.
    """
    try:
        branch = _default_branch(repo, fetch)
    except DwellError:
        return None
    mesures: list = []
    for _yml, display_name in MAIN_RED_WORKFLOWS:
        try:
            payload = fetch(
                "repos/{}/actions/workflows/{}/runs"
                "?branch={}&event=push&status=completed&per_page=10".format(
                    repo, _yml, branch
                )
            )
        except DwellError:
            return None
        entries = (
            payload.get("workflow_runs") if isinstance(payload, dict) else None
        )
        if not isinstance(entries, list) or not entries:
            continue
        # #19069 : `status=completed` inclut les runs `cancelled`/`skipped`.
        # En passe de merge en rafale, la concurrence du workflow annule les
        # runs intermediaires et le dernier run rendu n'a alors AUCUN
        # verdict : la derogation restait fermee alors que le dernier run
        # reellement conclu sur main etait rouge. Le module saute les runs
        # sans verdict et prend le premier reellement conclu ; #19180 : un
        # `timed_out` ou un `startup_failure` EST un verdict (rouge).
        mesures.append((display_name, entries))
    motif = md.main_red_motif(branch, mesures)
    if motif is not None or not checkrun_grain:
        return motif
    return _main_red_checkrun_motif(repo, branch, fetch)


def _main_red_checkrun_motif(repo: str, branch: str, fetch=_gh_json,
                             limit: int = MAIN_RED_HISTORY_LIMIT) -> "str | None":
    """#32470 : rouge de main au GRAIN DU CHECK-RUN -- le grain de la
    sentinelle `main-red` (`merge_ready._scripts_tests_check`).

    L'organe garde les EFFETS : il remonte l'historique de la branche par
    defaut (borne `MAIN_RED_HISTORY_LIMIT` du module de decision) puis
    lit les check-runs de chaque commit, et passe les MESURES au module
    pur, qui DECIDE (rouge / vert / remontee) et rend le motif. Les bornes
    du jugement et la raison de chacune sont dans le module.

    Une lecture muette ne prouve rien : le module rend None (fail-closed),
    la derogation ne franchit jamais sur une absence de preuve.
    """
    try:
        payload = fetch(
            "repos/{}/commits?sha={}&per_page={}".format(repo, branch, limit)
        )
    except Exception:  # noqa: BLE001 -- fail-closed : une lecture muette ne
        # prouve rien. Le gate ne doit pas tomber sur une lecture de plus.
        return None
    if not isinstance(payload, list):
        return None
    commits: list = []
    for entry in payload:
        if not isinstance(entry, dict) or not entry.get("sha"):
            continue
        sha = entry["sha"]
        try:
            runs = _latest_check_runs(repo, sha, fetch)
        except Exception:  # noqa: BLE001 -- fail-closed : lecture IMPOSSIBLE
            runs = None
        commits.append((sha, runs))
    return md.main_red_checkrun_motif(branch, commits)


def _latest_check_runs(repo: str, ref: str, fetch=_gh_json, max_pages: int = 5):
    """Dernier check-run par NOM sur `ref`, ou None si la couleur est illisible.

    Pli latest-wins par `started_at` : la liste rendue par l'API contient
    aussi les tentatives supersedees. Lire la premiere entree est le defaut
    que #16765 a mesure (six rouges tous supersedes sur un meme head) : un
    rouge perime rouvrirait la derogation sur un organe deja vert, et un
    vert perime l'ouvrirait sur un organe encore rouge.

    Pagination : une tete de PR de carnets porte 129 check-runs mesures
    (review 5622234166) -- au-dela de `per_page=100`, le nom-preuve peut
    vivre en page 2 et la voie se fermer a tort, precisement sur la
    population visee. On suit les pages tant qu'une page est pleine,
    bornees a `max_pages` (500 check-runs).

    Fail-closed : payload illisible -> None, jamais un dictionnaire vide qui
    se lirait « aucun organe rouge » (une couleur illisible ne vaut pas vert,
    cf #18686).
    """
    all_runs: "list[dict]" = []
    page = 1
    while page <= max_pages:
        url = "repos/{}/commits/{}/check-runs?per_page=100".format(repo, ref)
        if page > 1:
            url += "&page={}".format(page)
        try:
            payload = fetch(url)
        except DwellError:
            return None
        if not isinstance(payload, dict):
            return None
        runs = payload.get("check_runs")
        if not isinstance(runs, list):
            return None
        all_runs.extend(run for run in runs if isinstance(run, dict))
        if len(runs) < 100:
            break
        page += 1
    latest: "dict[str, dict]" = {}
    for run in all_runs:
        name = run.get("name")
        if not name:
            continue
        previous = latest.get(name)
        if previous is None or (
            (run.get("started_at") or "") >= (previous.get("started_at") or "")
        ):
            latest[name] = run
    return latest


def _pr_earlier_red_organs(repo: str, pr_number: int, head_sha: str,
                           fetch=_gh_json, max_commits: int = 10):
    """Organes rouges a des commits ANTERIEURS de la PR (#22085, review).

    Un organe qui ne tourne que sur `pull_request` n'a AUCUN check-run a la
    tete de la branche par defaut : sa couleur « de main » n'existe pas la
    ou une lecture des check-runs de main la cherchait (mesure review
    5622234166 : 12 check-runs push sur la tete de main -- Pages, Quarto,
    CodeQL -- aucun `Live-read freshness`). Le rouge se voit sur les PRs ;
    la mesure reelle de ce que CETTE PR a repare est donc son propre
    passe : chaque push re-poste les check-runs sur la nouvelle tete, les
    commits anterieurs gardent les leurs.

    Retourne {nom: check-run rouge} (premier rouge rencontre par commit,
    base -> tete). Une lecture impossible rend un dict vide : ce segment
    ne prouve rien, il ne deroge pas -- fail-closed.
    """
    try:
        payload = fetch("repos/{}/pulls/{}/commits?per_page={}".format(
            repo, pr_number, max_commits))
    except DwellError:
        return {}
    if not isinstance(payload, list):
        return {}
    shas: "list[str]" = []
    for entry in payload:
        if isinstance(entry, dict) and entry.get("sha"):
            shas.append(entry["sha"])
    red: "dict[str, dict]" = {}
    for sha in shas:
        if sha == head_sha:
            continue
        runs = _latest_check_runs(repo, sha, fetch)
        if not runs:
            continue
        for name, run in runs.items():
            if (run.get("conclusion") in MAIN_RED_CONCLUSIONS
                    and name not in red):
                red[name] = run
    return red


def _repair_motif(repo: str, head_sha: "str | None", pr_number: "int | None",
                  fetch=_gh_json):
    """#22085 : motif de derogation quand la PR REPARE un rouge.

    Le rouge de #22018 (`Live-read freshness`) n'est pas visible « depuis la
    PR » au sens de #18686 : l'organe tourne aussi sur `pull_request`, donc
    toutes les PRs le voient -- mais la PR qui le repare devait attendre son
    plancher de 120 min comme les autres, et `MAIN_RED_WORKFLOWS` ne le
    couvrait pas.

    L'organe garde les EFFETS : il lit les check-runs de la branche par
    defaut, ceux des commits anterieurs de la PR et ceux de la tete, puis
    passe les MESURES au module pur, qui tire le verdict (l'organe que la PR
    fait passer au vert, APRES le rouge) et rend le motif.

    Deux sources de rouge, toutes deux reelles et fail-closed :

    1. les organes ROUGES a la tete de la branche par defaut, pli
       latest-wins -- mesure reelle pour les organes `push` (Pages, Quarto,
       CodeQL...) ;
    2. les organes rouges a des commits ANTERIEURS de cette PR
       (`_pr_earlier_red_organs`) -- mesure reelle pour les organes qui ne
       tournent que sur `pull_request` : jamais presents sur main, leur
       rouge ne se lit que sur les PRs.

    La derogation s'ouvre sur le premier organe que la PR rend `success` a
    sa tete, A CONDITION que ce vert soit POSTERIEUR au rouge (review,
    point 2 : un vert anterieur au rouge ne prouve aucune reparation --
    une PR sans rapport garde son plancher). Le label seul ne suffit donc
    jamais, et la preuve porte sur l'organe precis -- pas sur une couleur
    globale.

    Limite assumee : l'API ne dit pas quels organes sont BLOQUANTS. Un
    organe advisory rouge peut donc ouvrir la voie -- mais seulement pour
    une PR qui le fait passer au vert, ce qui reste une reparation reelle.
    """
    if not head_sha or pr_number is None:
        return None
    try:
        branch = _default_branch(repo, fetch)
    except DwellError:
        return None
    main_latest = _latest_check_runs(repo, branch, fetch)
    if main_latest is None:
        return None
    reds = md.red_organs(
        branch, main_latest,
        _pr_earlier_red_organs(repo, pr_number, head_sha, fetch),
    )
    if not reds:
        return None
    head_latest = _latest_check_runs(repo, head_sha, fetch)
    if not head_latest:
        return None
    return md.repair_motif(reds, head_latest)


def _generated_delivery_motif(repo: str, pr_number: int, fetch=_gh_json):
    """#34401 : les fichiers de la livraison sont-ils tous generes ?

    Une lecture en echec ne vaut pas exemption : le plancher s'applique.
    """
    try:
        files = fetch("repos/{}/pulls/{}/files?per_page={}".format(
            repo, pr_number, md.DELIVERY_MAX_FILES))
    except DwellError:
        return None
    return md.generated_delivery_motif(files)


def check(
    repo: str,
    sha: str,
    pr_number: "int | None",
    dwell_min: float = DEFAULT_DWELL_MIN,
    now: "datetime | None" = None,
    fetch=_gh_json,
    run_git=None,
) -> tuple[bool, str]:
    """Verdict reseau complet. Renvoie `(ok, message)`.

    `pr_number is None` desactive le plancher : le gate tourne alors hors
    contexte de PR (`workflow_dispatch`), ou son check-run atterrit sur le
    commit de la branche par defaut et ne peut de toute facon pas bouger le
    `mergeState` d'une PR (documente en tete de `pr-gate.yml`). Y appliquer
    un plancher rougirait la branche par defaut sans rien gater.

    #18686 : le label `merge-dwell-waived` ne leve le plancher que si `main`
    est VERIFIE rouge (`_main_red_motif`). Sinon le message le dit
    (« label present, condition non remplie ») et le plancher s'applique.

    #34401 : la livraison generee du catalogue n'attend pas, a condition que
    CHACUN de ses fichiers soit ecrit par l'automate. Un commit d'auteur sur
    cette branche rend le plancher a toute la PR.
    """
    if dwell_min <= 0 or pr_number is None:
        return True, "dwell non applicable (hors contexte de PR ou desactive)"
    pr = _pr_payload(repo, pr_number, fetch=fetch)
    if md.is_delivery_branch(repo, pr):
        motif = _generated_delivery_motif(repo, pr_number, fetch)
        if motif:
            return True, (
                "dwell non applicable : livraison generee du catalogue "
                "({}, #34401)".format(motif)
            )
    waived = _labels_carry_waiver(pr)
    waiver_motif = ""
    unmet_note = ""
    if waived:
        motif = _main_red_motif(repo, fetch)
        if motif is None:
            # #22085 : seconde voie. Le rouge que toutes les PRs voient (un
            # organe qui tourne aussi sur `pull_request`) n'ouvre la
            # derogation que si CETTE PR prouve qu'elle le repare a sa tete.
            motif = _repair_motif(repo, sha, pr_number, fetch)
        if motif is None:
            waived = False
            unmet_note = (
                " -- label `{}` present mais condition non remplie "
                "(main vert, rouge non repare par cette PR, ou couleur "
                "illisible) : plancher applique".format(WAIVER_LABEL)
            )
        else:
            waiver_motif = motif
    base_sha = ((pr.get("base") or {}).get("sha") or "")
    if not base_sha:
        raise DwellError("pas de base.sha sur la PR #{}".format(pr_number))
    committed = last_authoritative_committed_at(
        repo, sha, base_sha, fetch=fetch, run_git=run_git
    )
    ok, _remaining, message = evaluate(
        committed, now or datetime.now(timezone.utc), dwell_min, waived,
        waiver_motif=waiver_motif,
    )
    return ok, message + unmet_note


if __name__ == "__main__":  # pragma: no cover - commande manuelle
    import argparse
    import sys

    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[0] if __doc__ else "merge_dwell"
    )
    parser.add_argument(
        "--prune-shallow",
        action="store_true",
        help="#23110 : retirer les racines shallow MORTES du depot courant "
        "(commande EXPLICITE, a lancer a la main -- aucune garde ne "
        "l'appelle, `git fetch --unshallow` ne les efface pas). Les SHA "
        "retires sortent sur stdout, un par ligne.",
    )
    args = parser.parse_args()
    if not args.prune_shallow:
        parser.error("exactly one of --prune-shallow is required")
    removed = prune_dead_shallow_roots()
    for sha in removed:
        print(sha)
    print(
        "racines shallow mortes retirees : {}".format(len(removed)),
        file=sys.stderr,
    )
    raise SystemExit(0)
