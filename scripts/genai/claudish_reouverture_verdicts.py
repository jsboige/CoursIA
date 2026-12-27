#!/usr/bin/env python3
"""Verdicts purs du gate de reouverture de la fournee A (issue #14926).

Ce module ne fait **aucun appel reseau** et ne lit **aucun secret** : il
transforme des observations deja collectees (par
`scripts/genai/check_claudish_reouverture.py`) en verdicts par condition.

La separation est deliberee : le produit n'est pas son propre verificateur, et
le test peut rejouer des observations seches, sans cle et sans reseau — meme
motif que `scripts/ci/issue_concerns_analyse.py`.

Les quatre conditions sont celles du document canonique
[`docs/genai/claudish-consumer-perimeter.md`](../../docs/genai/claudish-consumer-perimeter.md)
(section « Condition de réouverture », etat du 2026-10-07) :

1. la passerelle sert les modeles vises **hors repli** ;
2. elle relaie `chat_template_kwargs`, `seed` et `logprobs` sans les perdre ;
3. `render_envs.py --check` rend 0 sur la machine qui execute ;
4. la valeur serveur de la passerelle correspond a celle que `master.env`
   distribue.

Deux signaux **supplementaires** sont mesures et rendus hors des quatre
conditions, parce qu'ils ne sont pas ecrits dans le document : l'identite du
serving (la facade et la voie directe servent-elles la meme chose ?) et la
derive du cote consommateur (la cle locale correspond-elle a la valeur
distribuee ?). Un signal qui n'est pas une condition ne peut pas faire basculer
le gate : il est rendu a part, avec sa preuve.

Usage : ce module n'a pas de ligne de commande ; il est consomme par
`scripts/genai/check_claudish_reouverture.py` (l'organe de mesure) et par
`scripts/tests/test_claudish_reouverture.py` (les temoins).
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

#: Liste close et chiffree des semantiques du gate (mesure du 2026-10-07).
SEMANTIQUE_CLOS: tuple[str, ...] = ("chat_template_kwargs", "seed", "logprobs")

#: Parametres hors liste close, que les carnets vises passent reellement
#: (mesure du 2026-12-16 sur le parse JSON de leurs cellules). Ils ne
#: tranchent pas le gate ecrit dans le document ; ils servent a dire si la
#: reformulation de la condition 2 tient.
PARAMETRES_HORS_LISTE: tuple[str, ...] = (
    "max_tokens",
    "max_completion_tokens",
    "stream",
)

#: Autres parametres d'API observables, hors liste close : ils servent a dire
#: ce que les carnets passent reellement, pas a trancher le gate.
PARAMETRES_API_OBSERVABLES: tuple[str, ...] = (
    "max_tokens",
    "max_completion_tokens",
    "stream",
    "stream_options",
    "temperature",
    "top_p",
)

#: Une cle de dictionnaire : `"chat_template_kwargs":` ou `'seed':`.
_CLE_DICT = re.compile(r"""["']([A-Za-z_][A-Za-z0-9_]*)["']\s*:""")

#: Modeles dont la seule presence dans la reponse prouve que la passerelle
#: dispose d'une table de routage reelle (un service qui repond 200 a tout
#: sert un repli, pas le modele vise).
_STATUTS_REJET_CONNU = (403, 404)


def cles_api(source: str) -> set[str]:
    """Noms utilises comme **cle de dictionnaire** dans une source de cellule.

    Le discriminant est la citation de la cle : `"chat_template_kwargs":` est
    un parametre d'API, `torch.manual_seed(SEED)` ou `random.Random(seed)` ne
    le sont pas. C'est precisement la confusion que le document canonique
    signale : une enumeration des parametres par `grep` de chaine sous-compte
    et confond le seed d'un generateur aleatoire avec un seed d'API.
    """
    return {m.group(1) for m in _CLE_DICT.finditer(source)}


def parse_semantiques_notebook(
    chemin: Path | str,
    noms: tuple[str, ...] = SEMANTIQUE_CLOS,
    racine: Path | str | None = None,
) -> dict[str, Any]:
    """Inventaire des parametres d'API reellement passes par un carnet.

    L'instrument parse le JSON du carnet — jamais un `grep` du fichier
    `.ipynb`, dont les guillemets echappes sous-compentent — puis ne retient
    que les noms utilises comme cle de dictionnaire.

    :param chemin: chemin du carnet `.ipynb`.
    :param noms: noms a statuer (par defaut la liste close du gate).
    :param racine: si fourni, le chemin est rendu **relatif** a cette racine :
        un artefact publie ne doit pas porter le chemin absolu du poste.
    :return: un rapport JSON-serialisable.
    """
    chemin = Path(chemin)
    rapport: dict[str, Any] = {
        "chemin": (
            chemin.relative_to(racine).as_posix() if racine else chemin.as_posix()
        ),
        "present": chemin.is_file(),
        "cellules_code": 0,
        "cles_api": [],
        "semantiques_utilisees": [],
        "erreurs": [],
    }
    if not rapport["present"]:
        rapport["erreurs"].append("carnet absent")
        return rapport
    try:
        carnet = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        rapport["erreurs"].append(f"JSON illisible : {type(exc).__name__}")
        return rapport

    trouvees: set[str] = set()
    for cellule in carnet.get("cells", []):
        if cellule.get("cell_type") != "code":
            continue
        rapport["cellules_code"] += 1
        source = cellule.get("source")
        if isinstance(source, list):
            source = "".join(source)
        trouvees |= cles_api(source or "")

    rapport["cles_api"] = sorted(trouvees & (set(noms) | set(PARAMETRES_API_OBSERVABLES)))
    rapport["semantiques_utilisees"] = [nom for nom in noms if nom in trouvees]
    return rapport


def _preuve(texte: str) -> list[str]:
    """Une preuve est une ligne de texte, jamais une valeur de secret."""
    return [texte]


def _condition_1(facade: dict[str, Any]) -> dict[str, Any]:
    """Condition 1 — la passerelle sert les modeles vises hors repli.

    Trois exigences mesurees conjointement :

    - le modele vise repond 200 ;
    - le nom **echo** par la reponse est le modele demande (une substitution
      silencieuse n'est pas un service du modele vise) ;
    - un modele inconnu est **rejete** (403/404) : une passerelle qui repond
      200 a tout sert un repli, et son echo ne prouve alors rien.
    """
    cible = facade.get("modele_cible") or {}
    inconnu = facade.get("modele_inconnu") or {}
    demande = cible.get("modele_demande")
    echo = cible.get("model_echo")
    statuts_rejet = list(_STATUTS_REJET_CONNU)

    tenure = (
        cible.get("status") == 200
        and echo is not None
        and demande is not None
        and echo == demande
        and inconnu.get("status") in statuts_rejet
    )

    details: list[str] = []
    if cible.get("status") != 200:
        details.append(f"modele vise : HTTP {cible.get('status')}")
    if echo != demande:
        details.append(f"echo {echo!r} different du modele demande {demande!r}")
    if inconnu.get("status") not in statuts_rejet:
        details.append(
            f"modele inconnu : HTTP {inconnu.get('status')} "
            f"(un rejet {statuts_rejet} prouve une table de routage reelle)"
        )
    if not details:
        details.append(
            f"modele {demande} : HTTP 200, echo {echo!r}, modele inconnu rejete "
            f"(HTTP {inconnu.get('status')})"
        )

    return {
        "tenue": bool(tenure),
        "detail": " ; ".join(details),
        "preuves": _preuve(f"POST /v1/chat/completions modele={demande} -> 200, echo={echo!r}"),
    }


def _verdict_chat_template_kwargs(bloc: dict[str, Any]) -> dict[str, Any]:
    """`chat_template_kwargs` est relayee si le parametre change la reponse.

    Signature discriminante mesuree : le budget de completion etant consomme
    par le raisonnement du gabarit, `content` est `null` sans le parametre
    et non nul avec. Une reponse non vide dans les deux cas, sans difference,
    ne prouve rien (le gate demande une demonstration, pas une absence
    d'erreur).

    Les DEUX appels doivent avoir repondu (HTTP 200) : un appel qui n'a pas
    repondu (`status` nul : reseau, TLS, DNS ; ou un statut d'erreur) ne rend
    aucun `content`, et l'absence de contenu serait alors imputee au
    parametre alors qu'elle vient de l'echec de l'appel. Un temoin muet ne
    demontre pas une signature discriminante.
    """
    avec = bloc.get("avec") or {}
    sans = bloc.get("sans") or {}
    for _nom, _appel in (("avec", avec), ("sans", sans)):
        if _appel.get("status") != 200:
            return {
                "relayee": False,
                "detail": (
                    f"l'appel {_nom} n'a pas repondu (status "
                    f"{_appel.get('status')!r}) : le temoin ne demontre aucune "
                    "signature discriminante"
                ),
            }
    contenu_avec = avec.get("content")
    contenu_sans = sans.get("content")
    non_vide_avec = isinstance(contenu_avec, str) and contenu_avec.strip() != ""
    vide_sans = contenu_sans is None or (isinstance(contenu_sans, str) and contenu_sans.strip() == "")

    if non_vide_avec and vide_sans:
        return {
            "relayee": True,
            "detail": "content nul sans le parametre, non nul avec : signature discriminante",
        }
    if non_vide_avec and contenu_avec != contenu_sans:
        return {"relayee": True, "detail": "la reponse differe avec et sans le parametre"}
    return {
        "relayee": False,
        "detail": (
            "non demontre : content sans le parametre = "
            f"{contenu_sans!r}, avec le parametre = {contenu_avec!r}"
        ),
    }


def _verdict_seed(bloc: dict[str, Any]) -> dict[str, Any]:
    """`seed` est relayee si deux appels de meme graine donnent le meme texte.

    Le temoin sans graine est obligatoire : sans lui, deux textes identiques
    prouveraient seulement que le modele est deterministe, et le test serait
    vide. Deux textes differents de meme graine prouvent l'absence de relayage.
    """
    a = bloc.get("a") or {}
    b = bloc.get("b") or {}
    temoin = bloc.get("temoin") or {}
    contenu_a = a.get("content")
    contenu_b = b.get("content")
    contenu_t = temoin.get("content")

    if contenu_a is None or contenu_b is None:
        return {"relayee": False, "detail": "au moins un appel de controle n'a pas repondu"}
    if contenu_a != contenu_b:
        return {
            "relayee": False,
            "detail": "deux appels de meme graine ont rendu deux textes differents",
        }
    if contenu_t is None:
        # Temoin absent ou sans reponse : deux textes identiques prouveraient
        # seulement que le modele est deterministe, et le test serait vide.
        # C'est un echec de mesure, pas une reussite de relayage.
        return {
            "relayee": False,
            "detail": "temoin sans graine absent ou sans reponse : le test n'a pas de valeur",
        }
    if contenu_t == contenu_a:
        return {
            "relayee": False,
            "detail": "temoin sans graine identique : le modele est deterministe, test sans valeur",
        }
    return {
        "relayee": True,
        "detail": "meme graine -> meme texte, temoin sans graine -> texte different",
    }


def _verdict_logprobs(bloc: dict[str, Any]) -> dict[str, Any]:
    """`logprobs` est relayee si la reponse transporte des logprobs **utiles**.

    Une cle presente et `null` ne prouve rien : elle montre que le parametre a
    traverse le schema, pas que le modele a produit la distribution. La preuve
    exige une liste de jetons non vide. La cle **absente** et la cle **nulle**
    sont deux etats distincts, et les deux sont un echec.
    """
    choix = bloc.get("choix") or {}
    if "logprobs" not in choix:
        return {"relayee": False, "detail": "aucune cle logprobs dans le choix"}
    logprobs = choix.get("logprobs")
    if logprobs is None:
        return {
            "relayee": False,
            "detail": "cle logprobs presente mais null : presence sans valeur",
        }
    if not isinstance(logprobs, dict):
        return {"relayee": False, "detail": f"logprobs present mais non structure ({type(logprobs).__name__})"}
    contenu = logprobs.get("content")
    if isinstance(contenu, list) and contenu:
        return {"relayee": True, "detail": f"{len(contenu)} jeton(s) de logprobs dans la reponse"}
    return {
        "relayee": False,
        "detail": "cle logprobs presente mais sans jeton : presence sans valeur",
    }


def _verdict_max_completion_tokens(bloc: dict[str, Any]) -> dict[str, Any]:
    """`max_completion_tokens` est relayee si la reponse s'arrete au budget.

    La preuve est arithmetique : `completion_tokens` doit valoir exactement le
    budget demande. Une reponse plus courte ne prouve rien (le modele a pu
    finir avant) ; une reponse plus longue prouve que le budget a ete ignore.
    """
    budget = bloc.get("budget")
    usage = bloc.get("usage") or {}
    mesures = usage.get("completion_tokens")
    if budget is None or mesures is None:
        return {"relayee": False, "detail": "budget ou usage absent de la reponse"}
    if mesures == budget:
        return {"relayee": True, "detail": f"completion_tokens = {mesures} = budget demande"}
    return {
        "relayee": False,
        "detail": f"completion_tokens = {mesures} pour un budget de {budget}",
    }


def _verdict_max_tokens(bloc: dict[str, Any]) -> dict[str, Any]:
    """`max_tokens` est relayee si la reponse s'arrete au budget demande.

    La preuve est arithmetique, comme pour `max_completion_tokens` :
    `completion_tokens` doit valoir **exactement** le budget demande. Une
    reponse plus courte ne prouve rien (le modele a pu finir avant) ; une
    reponse plus longue prouve que le budget a ete ignore. Accepter
    `<= budget` confondait « compatible » et « prouve ».
    """
    budget = bloc.get("budget")
    usage = bloc.get("usage") or {}
    mesures = usage.get("completion_tokens")
    if budget is None or mesures is None:
        return {"relayee": False, "detail": "budget ou usage absent de la reponse"}
    if mesures == budget:
        return {"relayee": True, "detail": f"completion_tokens = {mesures} = budget demande"}
    return {
        "relayee": False,
        "detail": f"completion_tokens = {mesures} pour un budget de {budget}",
    }


def _verdict_stream(bloc: dict[str, Any]) -> dict[str, Any]:
    """Le flux est relayee si les morceaux arrivent et si la fin est marquee."""
    marqueur = bloc.get("marqueur_fin")
    deltas = bloc.get("deltas_contenu")
    if marqueur is None and deltas is None:
        return {"relayee": False, "detail": "aucune mesure de flux dans la reponse"}
    if marqueur and (deltas or 0) >= 1:
        return {"relayee": True, "detail": f"{deltas} morceau(x) de contenu, marqueur de fin present"}
    return {
        "relayee": False,
        "detail": f"marqueur de fin : {marqueur} ; morceaux de contenu : {deltas}",
    }


def _condition_2(facade: dict[str, Any]) -> dict[str, Any]:
    """Condition 2 — la liste close des semantiques est relayee, sans perte."""
    details: list[str] = []
    sous_verdicts: dict[str, Any] = {}

    for nom, verificateur in (
        ("chat_template_kwargs", _verdict_chat_template_kwargs),
        ("seed", _verdict_seed),
        ("logprobs", _verdict_logprobs),
    ):
        bloc = facade.get(nom) or {}
        verdict = verificateur(bloc)
        sous_verdicts[nom] = verdict
        details.append(f"{nom} : {verdict['detail']}")

    return {
        "tenue": all(v["relayee"] for v in sous_verdicts.values()),
        "detail": " ; ".join(details),
        "preuves": [f"{nom} : {v['detail']}" for nom, v in sous_verdicts.items()],
        "semantiques": sous_verdicts,
    }


def _condition_3(distribution: dict[str, Any]) -> dict[str, Any]:
    """Condition 3 — `render_envs.py --check` rend 0 sur la machine qui execute."""
    rc = distribution.get("render_envs_check_rc")
    derive = distribution.get("derive") or []
    detail = f"render_envs.py --check : rc={rc}"
    if derive:
        detail += f" ; derive : {', '.join(derive)}"
    return {
        "tenue": rc == 0,
        "detail": detail,
        "preuves": [detail],
    }


def _condition_4(distribution: dict[str, Any]) -> dict[str, Any]:
    """Condition 4 — la valeur serveur de la passerelle est celle que `master.env` distribue.

    La preuve est operationnelle, et elle est **double** : la cle distribuee
    (celle du coffre, lue par l'organe via `agent_keyring.py`) doit etre
    acceptee par la passerelle (200), et une cle **volontairement invalide**
    doit etre rejetee (401/403). Le seul 200 de la cle distribuee prouverait
    la compatibilite de la passerelle, pas l'alignement de sa valeur : une
    passerelle qui accepte n'importe quel Bearer le passerait.
    """
    statut = distribution.get("cle_distribuee_facade_status")
    statut_invalide = distribution.get("cle_invalide_facade_status")
    detail = f"cle distribuee acceptee par la facade : HTTP {statut}"
    if statut is None:
        detail = "cle distribuee non mesuree contre la facade"
    if statut_invalide is None:
        temoin = "temoin negatif (cle invalide) non mesure"
    elif statut_invalide in (401, 403):
        temoin = f"temoin negatif (cle invalide) rejete : HTTP {statut_invalide}"
    else:
        temoin = f"temoin negatif (cle invalide) non rejete : HTTP {statut_invalide}"
    return {
        "tenue": statut == 200 and statut_invalide in (401, 403),
        "detail": f"{detail} ; {temoin}",
        "preuves": [detail, temoin],
    }


def _signal_identite(facade: dict[str, Any], direct: dict[str, Any] | None) -> dict[str, Any]:
    """Signal hors gate — la facade et la voie directe servent-elles la meme chose ?

    Le nom de modele echo par une reponse ne prouve **pas** le serving : une
    passerelle peut repondre `swift-1.5-27b` a une requete qui demandait
    `qwen4-35b-a3b`. L'identite se mesure par les sorties : deux prompts
    identiques donnes aux deux voies doivent rendre les memes textes.
    """
    if not direct:
        return {
            "verdict": "NON MESURE",
            "detail": "voie directe indisponible : rien a comparer",
            "preuves": [],
        }
    comparaison = direct.get("comparaison") or {}
    echo_facade = comparaison.get("facade_model_echo")
    echo_direct = comparaison.get("direct_model_echo")
    brut = comparaison.get("textes_identiques")
    # Trois etats, pas deux : `None` veut dire « non mesure » (une des deux
    # voies n'a pas repondu). Confondre « non mesure » et « different »
    # ferait porter au signal une conclusion que la mesure ne prouve pas.
    mesure = brut is not None
    identique = brut is True
    memes_modeles = echo_facade is not None and echo_facade == echo_direct

    if not mesure:
        verdict = "NON MESURE"
    elif identique and memes_modeles:
        verdict = "SERVING IDENTIQUE"
    elif not identique:
        verdict = "SERVING DIFFERENT"
    else:
        verdict = "SERVING NON ETABLI"

    return {
        "verdict": verdict,
        "detail": (
            f"meme prompt, facade echo {echo_facade!r} / voie directe echo {echo_direct!r} ; "
            f"textes identiques : {brut if mesure else 'non mesure'}"
        ),
        "preuves": [
            "comparaison de sorties sur prompts identiques (le nom de modele ne prouve pas le serving)"
        ],
    }


def _signal_derive_consommateur(distribution: dict[str, Any]) -> dict[str, Any]:
    """Signal hors gate — la cle locale du consommateur est-elle en phase ?

    Le cote consommateur appelle la voie directe avec la cle de son `.env`.
    Si la cle distribuee est rejetee par ce serveur (401) alors que la cle
    locale est acceptee, les deux valeurs diffèrent : le consommateur sert un
    autre secret que celui que la distribution declare.
    """
    statut_direct = distribution.get("cle_distribuee_direct_status")
    statut_local = distribution.get("cle_locale_direct_status")
    detail = f"cle distribuee sur la voie directe : HTTP {statut_direct} ; cle locale : HTTP {statut_local}"
    if statut_direct == 401 and statut_local == 200:
        verdict = "CLE LOCALE HORS PHASE"
    elif statut_direct == 200:
        verdict = "PHASE"
    else:
        verdict = "NON MESURE"
    return {"verdict": verdict, "detail": detail, "preuves": [detail]}


def _parametres_observes(facade: dict[str, Any]) -> dict[str, Any]:
    """Verdicts des parametres hors liste close, mesures sur la meme facade.

    Ils ne tranchent pas le gate : ils disent si les parametres que les
    carnets vises passent reellement sont relayes, ce qui est la question que
    la liste close du 2026-10-07 ne pose pas.
    """
    return {
        "max_completion_tokens": _verdict_max_completion_tokens(facade.get("max_completion_tokens") or {}),
        "max_tokens": _verdict_max_tokens(facade.get("max_tokens") or {}),
        "stream": _verdict_stream(facade.get("stream") or {}),
    }


def verifier_conditions(obs: dict[str, Any]) -> dict[str, Any]:
    """Verdict global du gate de reouverture de la fournee A.

    :param obs: observations collectees par l'organe de mesure.
    :return: le verdict par condition, le verdict global, les signaux hors
        gate et une reformulation (condition 2 restreinte aux semantiques
        reellement utilisees par les carnets vises).
    """
    facade = obs.get("facade") or {}
    direct = obs.get("direct")
    distribution = obs.get("distribution") or {}

    conditions = {
        "modeles_vises_hors_repli": _condition_1(facade),
        "semantiques_relayees": _condition_2(facade),
        "distribution_en_phase": _condition_3(distribution),
        "valeur_serveur_alignee": _condition_4(distribution),
    }
    non_tenues = [nom for nom, verdict in conditions.items() if not verdict["tenue"]]
    gate = "RENDU" if not non_tenues else "NON_RENDU"

    signaux = {
        "identite_serving": _signal_identite(facade, direct),
        "derive_consommateur": _signal_derive_consommateur(distribution),
        "parametres_hors_liste": _parametres_observes(facade),
    }

    reformulation = _reformulation(conditions, obs)

    return {
        "conditions": conditions,
        "gate": gate,
        "conditions_non_tenues": non_tenues,
        "signaux": signaux,
        "reformulation": reformulation,
    }


def _reformulation(conditions: dict[str, Any], obs: dict[str, Any]) -> dict[str, Any]:
    """Condition 2 restreinte aux semantiques reellement utilisees par les carnets.

    La liste close du 2026-10-07 (`chat_template_kwargs`, `seed`, `logprobs`)
    demande trois semantiques ; les carnets vises n'en passent qu'une, et
    passent d'autres parametres que la liste close ignore. La reformulation
    est une **proposition**, rendue a part : elle ne change pas le verdict du
    gate ecrit dans le document.
    """
    carnets = obs.get("notebooks") or []
    utilisees: set[str] = set()
    for carnet in carnets:
        cles = set(carnet.get("cles_api") or [])
        utilisees |= cles & (set(SEMANTIQUE_CLOS) | set(PARAMETRES_HORS_LISTE))
    if not carnets:
        return {
            "applicable": False,
            "detail": "aucun carnet analyse : reformulation non applicable",
            "gate": "INCONCLUANT",
        }

    sous = conditions["semantiques_relayees"]["semantiques"]
    hors = _parametres_observes(obs.get("facade") or {})
    if not utilisees:
        return {
            "applicable": False,
            "detail": "aucun carnet ne passe de semantique de la liste close",
            "gate": "INCONCLUANT",
        }

    manquantes: list[str] = []
    for nom in sorted(utilisees):
        verdict = sous.get(nom) or hors.get(nom) or {}
        if not verdict.get("relayee"):
            manquantes.append(nom)
    detail = (
        f"semantiques reellement utilisees par les carnets vises : {', '.join(sorted(utilisees))} ; "
        f"non relayees parmi elles : {', '.join(manquantes) if manquantes else 'aucune'}"
    )
    return {
        "applicable": True,
        "semantiques_utilisees": sorted(utilisees),
        "tenue": not manquantes,
        "detail": detail,
        "gate": "RENDU" if not manquantes else "NON_RENDU",
    }


#: Le module n'a pas d'entree en ligne de commande : il est importe par
#: l'organe de mesure et par ses temoins, jamais execute seul.
