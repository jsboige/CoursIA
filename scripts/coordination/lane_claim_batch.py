"""La COUCHE DE DECISION du batch d'issues (`check_issues_batch`).

En mode batch, `scripts/check_lane_claim.py` rend un JSON de verdicts par
issue (FREE / BLOCKED / IMPLICIT / ERROR) : c'est la forme que le tapis
(`scripts/pick_idle_grain.py`) consomme EN PROCESSUS (#22630) et que la CLI
imprime telle quelle (`_run_check_batch`).

Ce module porte la part qui DECIDE :

- le remappage du code de sortie de `_run_check` en code de verdict ;
- la lecture du resume JSON (lanes bloquantes, chemins occupes) ;
- la reconnaissance d'une ligne-verdict et d'un bloquant NOMME ;
- l'assemblage du payload de verdict d'une issue -- cles ET ordre des cles ;
- la forme du JSON rendu (mode, lane, nombre d'issues, resultats, phases).

L'organe garde les EFFETS : la lecture du payload (reseau ou `--from-json`),
l'appel a `_run_check`, la capture de ses deux flux, l'horloge
(`time.monotonic`) et le journal de phases sur stderr. Il MESURE, puis
demande ici la decision.

Le module est PUR : ni reseau, ni disque, ni horloge, ni journal. Il
n'importe jamais l'organe -- la fleche est a sens unique. Son contrat de
purete est verifie sur son ARBRE SYNTAXTIQUE par
`scripts/tests/test_lane_claim_batch.py`.

Aucune decision n'est dupliquee : l'organe appelle ce module et garde les
coquilles de compatibilite (`_summarize_run_check_output`,
`_names_a_blocker`, `_find_verdict_line`) pour les tests epingles qui les
interrogent sur l'organe.
"""
from __future__ import annotations

import json
from typing import Any

#: Les quatre codes de verdict du batch -- les codes de sortie de
#: `_run_check`, sous le nom que le picker sait remapper.
CODE_FREE = "FREE"
CODE_BLOCKED = "BLOCKED"
CODE_IMPLICIT = "IMPLICIT"
CODE_ERROR = "ERROR"

#: Sortie de `_run_check` qui porte le verdict IMPLICIT (#14300).
_EXIT_IMPLICIT = 3

#: Sortie de `_run_check` qui porte le verdict BLOCKED (claim d'une autre lane).
_EXIT_BLOCKED = 1

#: Sortie de `_run_check` qui porte NOT_SCOPED / path-collision / gh-error.
_EXIT_AMBIGU = 2

#: Origine d'un echec de LECTURE du payload : le fichier `--from-json`.
FAILURE_FROM_JSON = "from-json"

#: Origine d'un echec de LECTURE du payload : le transport GitHub.
FAILURE_GH = "gh"

#: Origine d'un echec du check unitaire lui-meme (exception attrapee).
FAILURE_EXCEPTION = "exception"

# Prefixes des lignes-verdict de `_run_check`. Extraits ici parce que
# deux jambes les consultent (le resume machine et le champ `human`),
# et que #22916 a montre qu'une jambe qui en oublie une source rend un
# diagnostic faux sans jamais echouer.
_VERDICT_LINE_PREFIXES = (
    "CLEAR:", "BLOCKED:", "IMPLICIT:", "LOCKED",
    "DEAD-SCOPE", "NOT_SCOPED", "SCOPED_OCCUPIED", "DUMP",
    "IMPLICIT_UNMEASURED",  # #28869 : jambe demandee, non tournee (exit 2)
)


def summarize_run_check_output(verdict_text: str, returncode: int) -> str:
    """Court libelle machine-consommable issu de la sortie d'un `_run_check`.

    Le code de retour de `_run_check`:
        0 -> CLEAR (libre)
        1 -> BLOCKED (autre lane tient un claim)
        2 -> NOT_SCOPED / path-collision / gh-error
        3 -> IMPLICIT (#14300, PR ouverte d'une autre lane)

    Le texte porte la phrase "CLEAR: no other lane claims #N" ou
    "BLOCKED: another lane holds an active claim on #N" ou
    "IMPLICIT: lane X a une PR ouverte ..." ou un WARN NOT_SCOPED.

    #22916 -- ce texte doit etre la CONCATENATION stdout + stderr, pas
    le seul stdout : les deux verdicts `NOT_SCOPED` (call sans
    `--paths`, et scope entierement mort #12345) partent sur **stderr**
    juste avant `return 2`. Un resume nourri du seul stdout ne trouvait
    donc jamais la phrase et classait tout scope mort en `ERROR`, alors
    que le verdict est `BLOCKED` pour un appelant -- c'est la meme
    famille d'echec que #22684 (le verdict existait, le resume ne le
    voyait pas). Le stream qui porte la phrase est un detail d'emission :
    un resume qui en depend n'est pas un resume, c'est un couplage.

    Pour le batch (#19643, c.1778) on s'en tient a 4 codes. Le picker
    (pick_idle_grain.check_claims) les remappe sur ses propres codes
    internes, et la nuance OWNED_BY_ME / FREE_STALE est portee par
    d'autres jambes -- le mode batch est une borne superieure du cout
    (1 subprocess.run au lieu de N), pas une degradation de la
    discrimination. Source: PR #21373 review ai-01 5571014393.
    """
    text = verdict_text or ""
    if returncode == 0:
        return CODE_FREE
    if returncode == _EXIT_IMPLICIT:
        return CODE_IMPLICIT
    if returncode == _EXIT_BLOCKED:
        return CODE_BLOCKED
    if returncode == _EXIT_AMBIGU:
        # exit 2 = NOT_SCOPED, path-collision, ou gh-error. Le picker
        # n'agit pas sur un verdict 2 (sortie du chemin "free" du
        # picker), donc on le note sans le confondre avec un BLOCKED
        # d'une autre lane.
        #
        # #23098 : la classe `NOT_SCOPED` **nomme** son bloquant (le
        # champ `Blocked-by (legacy blocking_lanes field...)` et la
        # liste des scopes revendiques). Ce n'est donc pas un verdict
        # muet : le reducer doit le lire comme un blocage, sinon un
        # grain occupe reste servable (`ERROR` est servable par
        # defaut, cf pick_idle_grain.py). Le texte peut arriver sur
        # stdout OU stderr selon la branche -- les deux flux sont
        # concatenees par l'appelant.
        if "NOT_SCOPED" in text or "OPEN PR(s) of other lanes touch" in text:
            return CODE_BLOCKED
        return CODE_ERROR
    return f"EXIT_{returncode}"


def names_a_blocker(evidence: str, stdout_json: str = "") -> bool:
    """Le verdict nomme-t-il un bloquant ? (predicat #23098)

    `ERROR` est **servable par defaut** cote tapis : on ne refuse pas un
    grain faute d'avoir pu verifier son claim. Ce fail-open est assume et
    doit rester entier la ou l'organe est reellement muet.

    Mais un verdict qui **nomme** son bloquant n'est pas muet : `NOT_SCOPED`
    porte le champ `Blocked-by (legacy blocking_lanes field, taken at face
    value)` et les scopes revendiques ; `BLOCKED` porte la phrase
    `BLOCKED: another lane holds an active claim`. Traiter ces deux classes
    comme `ERROR` laissait un grain **occupe** au fond de l'urne -- mesure
    du 2026-10-30 (c.746) : #20035, #19741 et #14318 sortaient tous
    `code=ERROR, human=(ERROR)` du batch alors que le meme appel unitaire
    rendait `NOT_SCOPED` + `Blocked-by ...` (voir le test du depot
    `assert "NOT_SCOPED" in captured.err`).

    Ce predicat separe les deux classes : il ne dit PAS que le grain est
    libre, il dit que l'organe **a repondu** -- donc qu'il n'a pas le droit
    de le servir en fail-open.

    Sources de preuve :
    - le JSON de synthese porte `blocking_lanes` (liste non vide = bloquant
      nomme) ;
    - le texte porte `Blocked-by (legacy `blocking_lanes` field` ou la
      phrase `BLOCKED: another lane holds an active claim`.
    """
    text = evidence or ""
    if stdout_json:
        brace = stdout_json.find("{")
        if brace != -1:
            try:
                data, _ = json.JSONDecoder().raw_decode(stdout_json[brace:])
            except json.JSONDecodeError:
                data = None
            if isinstance(data, dict):
                if data.get("blocking_lanes"):
                    return True
                # Un claim actif d'une autre lane, meme sans
                # `blocking_lanes` (le champ legacy est parfois vide
                # alors que `active_claims` est peuple) : le verdict
                # `BLOCKED:` le dit aussi sur la sortie humaine.
                if data.get("blocked") is True and data.get("active_claims"):
                    return True
    if "Blocked-by (legacy `blocking_lanes` field" in text:
        return True
    if "BLOCKED: another lane holds an active claim" in text:
        return True
    if "OPEN PR(s) of other lanes touch" in text:
        return True
    return False


def occupied_paths_from_summary(stdout_text: str) -> dict[str, list[str]]:
    """#25873 -- the `occupied_paths` field of a `_run_check` resume JSON.

    Sibling of `blocking_lanes_from_summary`: the batch path reads the two
    flux (stdout JSON + stderr verdict) and the belt needs the occupied paths
    to tell the lane to work OUTSIDE that perimeter. Same `raw_decode` (the
    stdout carries a human phrase after the object). Empty when the JSON is
    absent, is not a dict, or the verdict is not SCOPED_OCCUPIED.
    """
    text = stdout_text or ""
    brace = text.find("{")
    if brace == -1:
        return {}
    try:
        data, _ = json.JSONDecoder().raw_decode(text[brace:])
    except json.JSONDecodeError:
        return {}
    if not isinstance(data, dict):
        return {}
    occ = data.get("occupied_paths")
    if not isinstance(occ, dict):
        return {}
    return {str(k): [str(p) for p in v] for k, v in occ.items() if v}


def blocking_lanes_from_summary(stdout_text: str) -> list[str]:
    """Les lanes bloquantes portees par le resume JSON d'un `_run_check`.

    #22983 -- le resume JSON (`print(json.dumps(summary, ...))`) porte
    `blocking_lanes` ; le message `NOT_SCOPED:` va, lui, sur **stderr**
    (`file=sys.stderr`, l.3881). Le reduiteur du picker historique lit le
    JSON et rend BLOCKED des qu'`blocking_lanes` est non vide ; la voie
    batch, elle, ne lisait que le **stdout** a la recherche du mot
    `NOT_SCOPED` -- qui n'y est jamais. Mesure du 27/10 : 14 issues sur
    150 rendaient le verdict `ERROR` alors que 4 lanes en tenaient le
    grain.

    Consequence : `ERROR` est **servable** par le tapis (fail-OPEN assume,
    l.9438 du picker) quand `BLOCKED` est retenu. La voie batch servait
    donc des grains tenus par d'autres lanes -- exactement la collision que
    la jambe IMPLICIT (#14300) existe pour empecher.

    Le predicat est celui du reduiteur historique : `blocking_lanes`
    non vide -> BLOCKED. `raw_decode` (et non `loads`) parce que le stdout
    porte une phrase humaine APRES l'objet.
    """
    text = stdout_text or ""
    brace = text.find("{")
    if brace == -1:
        return []
    try:
        data, _ = json.JSONDecoder().raw_decode(text[brace:])
    except json.JSONDecodeError:
        return []
    if not isinstance(data, dict):
        return []
    blocking = data.get("blocking_lanes") or []
    if not isinstance(blocking, list):
        return []
    return [str(b) for b in blocking]


def find_verdict_line(text: str) -> str:
    """Derniere ligne-verdict de `text`, ou chaine vide (#22916).

    Parcourt de la fin vers le debut pour eviter le bruit du JSON de
    synthese imprime avant le verdict. Ne regarde qu'un flux a la fois :
    l'appelant passe stdout puis stderr, dans cet ordre.
    """
    for line in reversed((text or "").splitlines()):
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith(_VERDICT_LINE_PREFIXES):
            return stripped
    return ""


def new_issue_verdict(issue: str) -> dict[str, Any]:
    """Le verdict d'une issue AVANT son check : six cles, rien n'est decide.

    `exit` et `code` sont inconnus, `human` est vide. Le verdict nait avant
    les lectures et se remplit EN PLACE, decision par decision
    (`decide_issue_verdict`, `fail_issue_verdict`, `close_issue_verdict`) :
    ce qui a deja ete decide survive a une decision ulterieuse qui leverait.
    """
    return {
        "issue": issue,
        "exit": None,
        "code": None,
        "human": "",
        "duration": 0.0,
        "stderr_tail": "",
    }


def decide_issue_verdict(
    verdict: dict[str, Any],
    rc: int,
    stdout_text: str,
    stderr_text: str,
) -> None:
    """Decide EN PLACE le verdict d'une issue dont le check a rendu `rc`.

    C'est la forme que le tapis lit (`code`, `exit`, `human`, `duration`,
    `stderr_tail`, `blocker_named`, `occupied_paths`) et que la CLI imprime
    telle quelle : l'ordre des cles est donc partie du CONTRAT du JSON
    rendu, pas un detail de representation.

    La DECISION est entierement ici :

    - le code de verdict vient du code de sortie de `_run_check` et du
      texte qu'il a rendu (`summarize_run_check_output`) ;
    - `ERROR` peut etre ABAISSE en `BLOCKED` quand le resume JSON nomme
      des lanes bloquantes (#22983) -- jamais l'inverse ;
    - le champ `human` nomme le verdict : les lanes bloquantes d'abord
      (« BLOQUE par ... », meme libelle que le reduiteur historique du
      picker), sinon la ligne-verdict, sinon le code entre parentheses.

    Les deux flux sont concatenes (`stdout + "\\n" + stderr`) : #22916 a
    montre qu'un resume nourri du seul stdout lit faux (un `NOT_SCOPED`
    parti sur stderr y devient `ERROR`).

    L'ORDRE des affectations est celui de l'organe d'avant l'extraction :
    `exit` d'abord -- le code de sortie est une MESURE, il ne depend
    d'aucune decision -- puis chaque decision a mesure qu'elle nait. Une
    decision qui LEVE laisse dans `verdict` ce qui a deja ete decide ;
    l'organe note l'echec par `fail_issue_verdict`.
    """
    captured = stdout_text or ""
    err_captured = stderr_text or ""
    evidence = captured + "\n" + err_captured

    verdict["exit"] = rc
    verdict["code"] = summarize_run_check_output(evidence, rc)
    verdict["blocker_named"] = names_a_blocker(evidence, stdout_json=captured)
    verdict["occupied_paths"] = occupied_paths_from_summary(captured)

    # #22983 -- la voie batch doit rendre le MEME verdict que le
    # reduiteur historique du picker : `exit 2` + un resume JSON qui
    # nommage des lanes bloquantes = BLOCKED. Ce cas est distinct de
    # `NOT_SCOPED` (#23098, qui lit la mention litterale sur stdout
    # OU stderr) : ici, c'est le resume JSON sur stdout qui porte la
    # liste. La clause ne peut qu'ABAISSER `ERROR` vers `BLOCKED`,
    # jamais l'inverse.
    bloquantes: list[str] = []
    if verdict["code"] == CODE_ERROR and rc == _EXIT_AMBIGU:
        bloquantes = blocking_lanes_from_summary(captured)
        if bloquantes:
            verdict["code"] = CODE_BLOCKED

    # Human: stdout d'abord (verdict canonique), stderr en repli --
    # jamais un melange, pour qu'une erreur de diagnostic sur stderr
    # ne puisse pas masquer le verdict rendu sur stdout (#22916).
    verdict_line = (find_verdict_line(captured)
                    or find_verdict_line(err_captured))
    if bloquantes:
        # #22983 -- meme libelle que le reduiteur historique du
        # picker (« BLOQUE par <lanes> ») : la voie batch et la
        # voie historique doivent se distinguer sur le VERDICT,
        # pas sur la phrase. La phrase lue dans le stdout
        # (« CLEAR: ... ») ne prime pas ici : le resume JSON
        # fait foi.
        human = "BLOQUE par " + ", ".join(bloquantes)
    elif verdict_line:
        human = verdict_line[:200]
    else:
        # Pas de ligne-verdict : ERROR (exit 2) ou sortie
        # minimale. Le `code` est deja informatif ; on le
        # garde comme reponse humaine. Le `stderr_tail`
        # contient le detail (scope typo, transport, etc).
        human = f"({verdict['code']})"
    verdict["human"] = human or verdict["code"]


def fail_issue_verdict(
    verdict: dict[str, Any],
    kind: str,
    detail: str,
) -> None:
    """Note EN PLACE le verdict d'une issue dont le CHECK n'a pas abouti.

    Trois origines, trois libelles -- tous trois des verdicts `ERROR` :

    - `from-json` : le fichier `--from-json` n'a pas pu etre lu ou
      decode ;
    - `gh` : le transport GitHub a refuse la lecture du fil ;
    - `exception` : le check unitaire a leve (le libelle nomme le TYPE
      de l'exception, jamais son message : le message peut porter une
      donnee du grain).

    Ce qui a deja ete decide RESTE, `exit` en tete : une decision qui leve
    APRES que `_run_check` a rendu son code de sortie laisse ce code dans
    le verdict -- c'est le comportement de l'organe d'avant l'extraction
    (#26364). Une LECTURE qui echoue laisse les six cles du verdict neuf :
    `blocker_named` et `occupied_paths` n'ont pas de sens quand aucun
    check n'a rendu de verdict.
    """
    if kind == FAILURE_FROM_JSON:
        human = f"{FAILURE_FROM_JSON}: {detail}"
    elif kind == FAILURE_GH:
        human = f"{FAILURE_GH}: {detail}"
    elif kind == FAILURE_EXCEPTION:
        human = f"(batch indisponible: {detail})"
    else:
        raise ValueError(f"origine d'echec inconnue : {kind!r}")
    verdict["code"] = CODE_ERROR
    verdict["human"] = human


def close_issue_verdict(
    verdict: dict[str, Any],
    duration: float,
    stderr_text: str,
) -> None:
    """Clot EN PLACE le verdict : la duree mesuree et la queue de stderr.

    `duration` est fourni par l'appelant : l'horloge est un EFFET, elle
    reste dans l'organe. La queue de stderr : 200 derniers chars (les WARN
    longs -- #11239, #12624, scope dead -- sont diagnostiques sans inonder) ;
    un stderr vide laisse la queue vide.
    """
    verdict["duration"] = duration
    err_captured = stderr_text or ""
    if err_captured:
        verdict["stderr_tail"] = err_captured[-200:].strip()


def build_batch_output(
    lane: str,
    issues: list[str],
    results: dict[str, Any],
    phases: list[dict[str, Any]],
    total_wall: float,
) -> dict[str, Any]:
    """La FORME du JSON rendu par le mode batch -- cles et ORDRE des cles.

    `mode`, `lane`, `n_issues`, `results`, `phases`, `total_wall` : cet
    ordre est le contrat de la forme rendue (#19643), celle que la CLI
    imprime et que le tapis relit.

    `n_issues` compte les issues DEMANDEES, `results` compte les issues
    DISTINCTES traitees : les deux diffferent des que la meme issue est
    demandee deux fois (la seconde ecrase la premiere dans `results`).
    Le compte demande est donc mesure sur la liste, jamais sur le
    dictionnaire des resultats.

    `phases` et `total_wall` viennent de l'organe : le journal de phases
    et l'horloge sont des EFFETS.
    """
    return {
        "mode": "batch",
        "lane": lane,
        "n_issues": len(issues),
        "results": results,
        "phases": phases,
        "total_wall": total_wall,
    }
