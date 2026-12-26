#!/usr/bin/env python3
"""Mesure le gate de reouverture de la fournee A de #14926.

L'issue #14926 (claudish) a tranche en 2026-10-07 que la migration des deux
carnets `10b_Inference_Mechanics` et `10c_Long_Context_Strategies` attend un
**gate** : quatre conditions reunies (voir
`docs/genai/claudish-consumer-perimeter.md`, section « Condition de
réouverture »). Ce gate etait mesure a la main, une fois ; il n'a pas d'organe
de rejeu. Cet organe le rejoue, sur la facade et sur la voie directe, et rend
un verdict par condition.

Ce que l'organe refuse de faire :

- il ne consulte **jamais** `/v1/models` : cette route est exempte
  d'authentification et sa liste vide est le comportement normal d'un sidecar
  relais ; elle ne prouve ni la presence d'un modele, ni sa disponibilite ;
- il n'affiche **aucune** valeur de cle : la cle du coffre est lue dans
  l'environnement (`CLAUDISH_PROXY_KEY`) et n'est jamais ecrite dans la sortie ;
- il ne confond pas une cle **presente et nulle** avec une semantique
  relayee : `logprobs: null` ne prouve rien ;
- il ne confond pas un nom de modele **echo** avec le serving : l'identite se
  mesure par les sorties (memes prompts, memes textes).

Usage :

    python scripts/secrets/agent_keyring.py run --env CLAUDISH_PROXY_KEY=CLAUDISH_PROXY_KEY -- \\
        python scripts/genai/check_claudish_reouverture.py

    python scripts/genai/check_claudish_reouverture.py --aide

Codes de sortie :
    0 = gate rendu
    1 = gate non rendu (mesures faites)
    2 = mesure impossible (cle absente, reseau injoignable)
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from claudish_reouverture_verdicts import (  # noqa: E402  (import apres sys.path)
    SEMANTIQUE_CLOS,
    parse_semantiques_notebook,
    verifier_conditions,
)

_REPO_ROOT = Path(__file__).resolve().parents[2]

FACADE_DEFAUT = "https://models.myia.io/v1"
#: Voie directe des carnets : l'endpoint vLLM du sidebar. C'est la valeur par
#: defaut de `10c_Long_Context_Strategies` ; le `.env` du consommateur peut la
#: redéfinir, il ne la remplace pas.
DIRECT_DEFAUT = "http://192.168.0.47:5002/v1"
MODELE_DEFAUT = "swift-1.5-27b"
ALIAS_DEFAUT = "qwen3.6-35b-a3b"
MODELE_INCONNU = "modele-inexistant-temoin-claudish"
#: Temoin negatif de la condition 4 : une cle **volontairement invalide**.
#: Ce n'est pas un secret — c'est une constante publique du depot, qui doit
#: etre rejetee par la facade. Un 200 sur cette cle prouverait que la
#: facade accepte n'importe quelle valeur, et la condition 4 ne mesurerait
#: plus l'alignement de la valeur distribuee.
CLE_INVALIDE = "temoin-negatif-cle-invalide-reouverture"
ENV_GENAI_DEFAUT = "MyIA.AI.Notebooks/GenAI/.env"
CARNETS_DEFAUT = (
    "MyIA.AI.Notebooks/GenAI/Texte/Texte-10b-Inference_Mechanics-Python.ipynb",
    "MyIA.AI.Notebooks/GenAI/Texte/Texte-10c-Long_Context_Strategies-Python.ipynb",
)

#: Prompt d'echantillonnage : il doit autoriser plusieurs reponses, sinon le
#: test de la graine compare deux fois la meme sortie deterministe et ne
#: prouve rien.
PROMPT_ECHTILLON = (
    "Ecris une phrase poetic courte qui decrit une averse sur une ville endormie."
)

#: Prompt de comparaison d'identite : le texte doit dependre du modele, sinon
#: deux servings differents rendent la meme phrase.
PROMPT_IDENTITE = "Resume en une phrase le role d'un cache KV dans un decodeur autoregressif."

#: Prompt de comptage : le modele doit produire une suite de nombres, ce qui
#: rend le budget de completion observable sur l'usage.
PROMPT_COMPTE = "Compte a voix haute les nombres de un a cinquante."

_DERIVE = re.compile(r"^\s*(?P<cible>[^:]+):\s*(?P<cle>[A-Z0-9_]+)\s+DIVERGE\b")


def _lire_env_genai(chemin: Path) -> dict[str, str]:
    """Lit les valeurs de configuration et la cle locale du `.env` GenAI.

    Les **valeurs de configuration** (base URL, modele) sont des faits de
    configuration, pas des secrets : elles sont rendues. La cle n'est jamais
    rendue — elle sert a un seul appel, compare a la cle du coffre.
    """
    config: dict[str, str] = {}
    if not chemin.is_file():
        return config
    for ligne in chemin.read_text(encoding="utf-8", errors="replace").splitlines():
        ligne = ligne.strip()
        if not ligne or ligne.startswith("#") or "=" not in ligne:
            continue
        nom, valeur = ligne.split("=", 1)
        config[nom.strip()] = valeur.strip().strip('"').strip("'")
    return config


def _post_json(
    url: str,
    charge: dict[str, Any],
    cle: str | None,
    timeout: float = 60.0,
) -> dict[str, Any]:
    """POST JSON : rend un rapport `{status, model, content, ...}`.

    Aucune valeur de cle n'est rendue ni journalisee.
    """
    entetes = {"Content-Type": "application/json"}
    if cle:
        entetes["Authorization"] = f"Bearer {cle}"
    requete = urllib.request.Request(
        url,
        data=json.dumps(charge).encode("utf-8"),
        headers=entetes,
        method="POST",
    )
    try:
        with urllib.request.urlopen(requete, timeout=timeout) as reponse:
            corps = reponse.read().decode("utf-8", errors="replace")
            statut = reponse.status
    except urllib.error.HTTPError as exc:
        corps = exc.read().decode("utf-8", errors="replace")
        statut = exc.code
    except Exception as exc:  # reseau injoignable, TLS, DNS
        return {"status": None, "erreur": f"{type(exc).__name__}: {exc}"[:200]}

    try:
        corps_json = json.loads(corps)
    except ValueError:
        corps_json = {}
    choix = (corps_json.get("choices") or [{}])[0] or {}
    message = choix.get("message") or {}
    erreur = corps_json.get("error")
    if isinstance(erreur, dict):
        erreur = erreur.get("message")
    return {
        "status": statut,
        "model_echo": corps_json.get("model"),
        "content": message.get("content"),
        "finish_reason": choix.get("finish_reason"),
        "usage": corps_json.get("usage"),
        "logprobs": choix.get("logprobs"),
        "erreur": erreur,
    }


def _post_stream(url: str, charge: dict[str, Any], cle: str | None, timeout: float = 90.0) -> dict[str, Any]:
    """POST en mode flux : compte les morceaux et lit l'usage final."""
    entetes = {"Content-Type": "application/json"}
    if cle:
        entetes["Authorization"] = f"Bearer {cle}"
    charge = dict(charge, stream=True, stream_options={"include_usage": True})
    requete = urllib.request.Request(
        url,
        data=json.dumps(charge).encode("utf-8"),
        headers=entetes,
        method="POST",
    )
    morceaux = 0
    deltas = 0
    usage: dict[str, Any] | None = None
    echo: str | None = None
    termine = False
    try:
        with urllib.request.urlopen(requete, timeout=timeout) as reponse:
            for ligne in reponse:
                morceaux += 1
                texte = ligne.decode("utf-8", errors="replace").strip()
                if not texte.startswith("data:"):
                    continue
                charge_ligne = texte[len("data:"):].strip()
                if charge_ligne == "[DONE]":
                    termine = True
                    continue
                try:
                    evenement = json.loads(charge_ligne)
                except ValueError:
                    continue
                if evenement.get("model"):
                    echo = evenement["model"]
                if evenement.get("usage"):
                    usage = evenement["usage"]
                delta = ((evenement.get("choices") or [{}])[0] or {}).get("delta") or {}
                if delta.get("content"):
                    deltas += 1
    except Exception as exc:
        return {"status": None, "erreur": f"{type(exc).__name__}: {exc}"[:200]}
    return {
        "status": 200,
        "morceaux": morceaux,
        "deltas_contenu": deltas,
        "marqueur_fin": termine,
        "usage": usage,
        "model_echo": echo,
    }


def _probe_facade(base: str, modele: str, alias: str, cle: str, timeout: float) -> dict[str, Any]:
    """Toutes les sondes de la facade, dans un rapport unique."""
    url = f"{base.rstrip('/')}/chat/completions"

    def _charge(
        modele_demande: str,
        prompt: str = "Reponds exactement : OK",
        sans_max_tokens: bool = False,
        **extra: Any,
    ) -> dict[str, Any]:
        charge: dict[str, Any] = {
            "model": modele_demande,
            "messages": [{"role": "user", "content": prompt}],
            "temperature": 0,
        }
        if not sans_max_tokens:
            charge["max_tokens"] = 32
        charge.update(extra)
        if sans_max_tokens:
            charge.pop("max_tokens", None)
        return charge

    rapport: dict[str, Any] = {"base_url": base}

    cible = _post_json(url, _charge(modele, chat_template_kwargs={"enable_thinking": False}), cle, timeout)
    cible["modele_demande"] = modele
    rapport["modele_cible"] = cible

    alias_probe = _post_json(url, _charge(alias, chat_template_kwargs={"enable_thinking": False}), cle, timeout)
    alias_probe["modele_demande"] = alias
    rapport["modele_alias"] = alias_probe

    inconnu = _post_json(url, _charge(MODELE_INCONNU), cle, timeout)
    inconnu["modele_demande"] = MODELE_INCONNU
    rapport["modele_inconnu"] = inconnu

    # Temoin negatif de la condition 4 : la meme requete avec une cle
    # volontairement invalide. Elle doit etre rejetee ; un 200 prouverait que
    # la facade n'a pas de table de valeurs.
    temoin_negatif = _post_json(url, _charge(modele), CLE_INVALIDE, timeout)
    temoin_negatif["modele_demande"] = modele
    rapport["temoin_negatif"] = temoin_negatif

    # `chat_template_kwargs` : budget court, le raisonnement du gabarit
    # consomme le budget et laisse `content` a null sans le parametre.
    with_cle = _post_json(
        url,
        _charge(modele, max_tokens=5, chat_template_kwargs={"enable_thinking": False}),
        cle,
        timeout,
    )
    sans_cle = _post_json(url, _charge(modele, max_tokens=5), cle, timeout)
    rapport["chat_template_kwargs"] = {"avec": with_cle, "sans": sans_cle}

    # `seed` : meme graine deux fois, plus un temoin sans graine. Le prompt
    # doit autoriser plusieurs reponses — un prompt trivial rend deux fois la
    # meme chaine et le test ne prouve rien. La temperature est haute pour
    # que l'echantillonnage soit possible ; un temoin identique signale un
    # modele deterministe et un test sans valeur.
    def _graine(graine: int | None) -> dict[str, Any]:
        charge = _charge(
            modele,
            prompt=PROMPT_ECHTILLON,
            max_tokens=48,
            temperature=0.7,
            chat_template_kwargs={"enable_thinking": False},
        )
        if graine is not None:
            charge["seed"] = graine
        return _post_json(url, charge, cle, timeout)

    rapport["seed"] = {"a": _graine(42), "b": _graine(42), "temoin": _graine(None)}

    # `logprobs` : la presence de la cle ne suffit pas, il faut des jetons.
    # Le raisonnement est desactive : sinon le budget est consomme par la
    # reflexion et le contenu produit ne dit rien du parametre demande.
    rapport["logprobs"] = {
        "choix": _post_json(
            url,
            _charge(
                modele,
                prompt=PROMPT_ECHTILLON,
                max_tokens=32,
                chat_template_kwargs={"enable_thinking": False},
                logprobs=True,
                top_logprobs=2,
            ),
            cle,
            timeout,
        )
    }

    rapport["stream"] = _post_stream(
        url,
        _charge(modele, prompt=PROMPT_ECHTILLON, max_tokens=48, chat_template_kwargs={"enable_thinking": False}),
        cle,
        timeout,
    )

    # `max_completion_tokens` : la reponse doit s'arreter exactement au
    # budget demande. Le raisonnement est desactive pour que le budget porte
    # sur le contenu produit, et `max_tokens` n'est **pas** envoye : les
    # deux parametres ensemble ne diraient pas lequel le serveur a retenu.
    # C'est la charge de `10c`, qui n'envoie que `max_completion_tokens`.
    budget = 12
    reponse_budget = _post_json(
        url,
        _charge(
            modele,
            prompt=PROMPT_COMPTE,
            sans_max_tokens=True,
            max_completion_tokens=budget,
            chat_template_kwargs={"enable_thinking": False},
        ),
        cle,
        timeout,
    )
    rapport["max_completion_tokens"] = {"budget": budget, "usage": reponse_budget.get("usage"), "reponse": reponse_budget}

    # `max_tokens` : la reponse ne doit pas depasser le budget. C'est la
    # charge de `10b`, qui n'envoie que `max_tokens`.
    reponse_max_tokens = _post_json(
        url,
        _charge(
            modele,
            prompt=PROMPT_COMPTE,
            max_tokens=12,
            chat_template_kwargs={"enable_thinking": False},
        ),
        cle,
        timeout,
    )
    rapport["max_tokens"] = {"budget": 12, "usage": reponse_max_tokens.get("usage"), "reponse": reponse_max_tokens}

    return rapport


def _probe_direct(
    base: str,
    modele: str,
    cle_locale: str | None,
    cle_distribuee: str | None,
    timeout: float,
) -> dict[str, Any]:
    """Sondes de la voie directe des carnets, et comparaison d'identite."""
    url = f"{base.rstrip('/')}/chat/completions"
    charge = {
        "model": modele,
        "messages": [{"role": "user", "content": PROMPT_IDENTITE}],
        "temperature": 0,
        "max_tokens": 120,
        "chat_template_kwargs": {"enable_thinking": False},
    }
    rapport: dict[str, Any] = {"base_url": base, "modele_demande": modele}

    local = _post_json(url, charge, cle_locale, timeout) if cle_locale else {"status": None, "erreur": "cle locale absente"}
    distribue = _post_json(url, charge, cle_distribuee, timeout) if cle_distribuee else {"status": None, "erreur": "cle distribuee absente"}
    rapport["avec_cle_locale"] = local
    rapport["avec_cle_distribuee"] = distribue
    rapport["comparaison"] = {
        "direct_model_echo": local.get("model_echo"),
        "facade_model_echo": None,
        "textes_identiques": None,
    }
    return rapport


def _render_envs_check(timeout: float = 120.0) -> dict[str, Any]:
    """Lance `render_envs.py --check` et rend son code de sortie et sa derive.

    Seuls le code de sortie et les **noms** des cles en derive sont rendus ;
    l'organe affiche deja « valeurs non affichees », et l'organe-ci ne relit
    que les lignes de derive pour en extraire la cible et le nom de la cle.
    """
    commande = [sys.executable, str(_REPO_ROOT / "scripts" / "secrets" / "render_envs.py"), "--check"]
    try:
        termine = subprocess.run(
            commande,
            cwd=str(_REPO_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
    except Exception as exc:
        return {"render_envs_check_rc": None, "derive": [], "erreur": f"{type(exc).__name__}: {exc}"[:200]}
    sortie = (termine.stdout or "") + (termine.stderr or "")
    derive = []
    for ligne in sortie.splitlines():
        correspondance = _DERIVE.match(ligne)
        if correspondance:
            derive.append(f"{correspondance.group('cible').strip()}: {correspondance.group('cle')}")
    return {"render_envs_check_rc": termine.returncode, "derive": derive}


def _main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        description=(
            "Mesure les quatre conditions de reouverture de la fournee A de #14926 "
            "(facade claudish + voie directe), puis rend un verdict par condition."
        ),
        epilog=(
            "La cle du coffre se lit dans l'environnement : enveloppez l'appel avec "
            "`python scripts/secrets/agent_keyring.py run --env CLAUDISH_PROXY_KEY=CLAUDISH_PROXY_KEY -- ...`. "
            "Aucune valeur de cle n'est affichee. Codes de sortie : 0 gate rendu, "
            "1 gate non rendu, 2 mesure impossible."
        ),
    )
    parseur.add_argument("--base-url", default=FACADE_DEFAUT, help="base URL de la facade (defaut : %(default)s)")
    parseur.add_argument("--modele", default=None, help="modele vise (defaut : lu dans le .env GenAI, sinon swift-1.5-27b)")
    parseur.add_argument("--alias", default=ALIAS_DEFAUT, help="second modele connu, temoin de substitution (defaut : %(default)s)")
    parseur.add_argument("--env-genai", default=ENV_GENAI_DEFAUT, help="`.env` du consommateur (defaut : %(default)s)")
    parseur.add_argument("--direct-base-url", default=None, help="base URL de la voie directe (defaut : lu dans le .env GenAI)")
    parseur.add_argument("--direct-modele", default=None, help="modele de la voie directe (defaut : lu dans le .env GenAI)")
    parseur.add_argument("--sans-direct", action="store_true", help="ne pas sonder la voie directe")
    parseur.add_argument("--timeout", type=float, default=90.0, help="delai d'appel en secondes (defaut : %(default)s)")
    parseur.add_argument("--carnets", nargs="*", default=list(CARNETS_DEFAUT), help="carnets a inventorier")
    parseur.add_argument("--sortie", type=Path, default=None, help="ecrire aussi le rapport JSON dans ce fichier")
    args = parseur.parse_args(argv)

    cle = os.environ.get("CLAUDISH_PROXY_KEY")
    if not cle:
        print(
            "Cle CLAUDISH_PROXY_KEY absente de l'environnement. Enveloppez l'appel avec :\n"
            "  python scripts/secrets/agent_keyring.py run --env CLAUDISH_PROXY_KEY=CLAUDISH_PROXY_KEY -- "
            "python scripts/genai/check_claudish_reouverture.py",
            file=sys.stderr,
        )
        return 2

    env_genai = _lire_env_genai(Path(args.env_genai))
    modele = args.modele or env_genai.get("VLLM_MODEL_ID") or env_genai.get("VLLM_MODEL") or MODELE_DEFAUT
    direct_base = args.direct_base_url or env_genai.get("VLLM_BASE_URL") or DIRECT_DEFAUT
    direct_modele = args.direct_modele or env_genai.get("VLLM_MODEL_ID") or env_genai.get("VLLM_MODEL") or modele
    cle_locale = env_genai.get("VLLM_API_KEY")

    facade = _probe_facade(args.base_url, modele, args.alias, cle, args.timeout)

    direct: dict[str, Any] | None = None
    if direct_base and not args.sans_direct:
        direct = _probe_direct(direct_base, direct_modele, cle_locale, cle, args.timeout)

    distribution = _render_envs_check()
    distribution["cle_distribuee_facade_status"] = facade.get("modele_cible", {}).get("status")
    distribution["cle_invalide_facade_status"] = facade.get("temoin_negatif", {}).get("status")
    distribution["cle_distribuee_direct_status"] = (
        direct.get("avec_cle_distribuee", {}).get("status") if direct else None
    )
    distribution["cle_locale_direct_status"] = (
        direct.get("avec_cle_locale", {}).get("status") if direct else None
    )

    carnets = [
        parse_semantiques_notebook(_REPO_ROOT / chemin, racine=_REPO_ROOT)
        for chemin in args.carnets
    ]

    # Comparaison d'identite : la facade et la voie directe, meme prompt.
    if direct is not None:
        prompt = {
            "model": modele,
            "messages": [{"role": "user", "content": PROMPT_IDENTITE}],
            "temperature": 0,
            "max_tokens": 120,
            "chat_template_kwargs": {"enable_thinking": False},
        }
        reponse_facade = _post_json(
            f"{args.base_url.rstrip('/')}/chat/completions", prompt, cle, args.timeout
        )
        direct["comparaison"]["facade_model_echo"] = reponse_facade.get("model_echo")
        contenu_facade = reponse_facade.get("content")
        contenu_direct = direct.get("avec_cle_locale", {}).get("content")
        # Trois etats : `None` = non mesure. Un echec d'une des deux voies ne
        # doit pas se lire comme « les deux servings different ».
        direct["comparaison"]["textes_identiques"] = (
            None
            if contenu_facade is None or contenu_direct is None
            else contenu_facade == contenu_direct
        )

    observations = {
        "facade": facade,
        "direct": direct,
        "distribution": distribution,
        "notebooks": carnets,
        "semantiques_close": list(SEMANTIQUE_CLOS),
    }
    rapport = {
        "issue": 14926,
        "organe": "scripts/genai/check_claudish_reouverture.py",
        "observations": observations,
        "verdict": verifier_conditions(observations),
    }

    texte = json.dumps(rapport, ensure_ascii=False, indent=2)
    if args.sortie:
        args.sortie.parent.mkdir(parents=True, exist_ok=True)
        args.sortie.write_text(texte + "\n", encoding="utf-8")
    print(texte)

    verdict = rapport["verdict"]
    print("\nVerdict du gate de reouverture : " + verdict["gate"], file=sys.stderr)
    for nom, condition in verdict["conditions"].items():
        etat = "TENUE" if condition["tenue"] else "NON TENUE"
        print(f"  [{etat}] {nom} — {condition['detail']}", file=sys.stderr)
    for nom, signal in verdict["signaux"].items():
        if "verdict" in signal:
            print(f"  [SIGNAL] {nom} — {signal['verdict']} : {signal['detail']}", file=sys.stderr)
        else:
            for parametre, sous in signal.items():
                etat = "RELAYE" if sous.get("relayee") else "NON RELAYE"
                print(f"  [SIGNAL] {nom}.{parametre} — {etat} : {sous.get('detail')}", file=sys.stderr)
    reformulation = verdict["reformulation"]
    if reformulation.get("applicable"):
        etat = "TIENT" if reformulation.get("tenue") else "NE TIENT PAS"
        print(f"  [REFORMULATION] {etat} : {reformulation['detail']}", file=sys.stderr)
    return 0 if verdict["gate"] == "RENDU" else 1


def main(argv: list[str] | None = None) -> int:
    """Point d'entree CLI."""
    try:
        return _main(argv)
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    raise SystemExit(main())
