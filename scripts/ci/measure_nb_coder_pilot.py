#!/usr/bin/env python3
"""Table de mesure du pilote nb-coder (#29237 — critère 4 de l'Epic #26534).

L'Epic #26534 fixe cinq critères de fin au pilote nb-coder. Le critère 5 est
servi depuis le 28/11 (PR #28993) ; le critère 4 — « la table de mesure du
pilote est postée ici, avec la décision de montée en charge » — n'était porté
par aucune issue, alors que la production avait dépassé de très loin les
trois PRs du pilote initial : la montée en charge avait eu lieu de fait, sans
que sa mesure soit consignée.

Cet organe produit cette table. Il **lit** ; il ne poste rien, et n'écrit
aucune donnée sur GitHub (aucun appel en écriture : ni `POST`, ni `PATCH`, ni
édition de corps ou de revue).

Population
----------

Une « PR de carnet produite par une lane à harnais » est une PR du dépôt qui
(1) est mentionnée dans une recherche GitHub par le **corps** (`"lane
<machine>:<workspace>"` : le tag `Grain:` de la lane est dans le corps), (2)
touche au moins un fichier `.ipynb`, et (3) a été **créée** dans la fenêtre
`--since` … `--until`.

La fenêtre se lit sur `created_at`, comme le relevé qui a motivé l'issue
(`created:>=2026-11-14`). Les durées, elles, se lisent sur `merged_at` : les
deux bornes ne se confondent pas et le rapport le dit.

Les six colonnes
----------------

1. PRs ouvertes / fermées sans merge / mergées.
2. Parmi les mergées : sans aucune demande de changements, avec au moins une.
3. Demandes de changements **par cause** : la cause est lue dans le corps de la
   revue et classée par une liste **fermée** écrite dans l'organe
   (`prose`, `structure`, `navigation`, `organe de garde`, `compile`, et
   `autre` quand rien ne classe). Le classement **compte** les occurrences de
   chaque cause et retient la plus fréquente ; à égalité, la première dans
   cet ordre l'emporte (ordre du plus spécifique au plus général). Une PR
   dont les revues n'ont pas été lues en entier **ne compte aucune cause**,
   comme elle ne compte pas dans le dénominateur de la colonne 2.
4. Durée par carnet : ouverture → merge de la PR, et
   `metadata.papermill.duration` du carnet **au commit de merge**.
5. Tokens par modèle : `model_used` du corps de la PR ; les tokens eux-mêmes
   vivent dans les traces du driver et du relais, **hors de ce dépôt** — ils
   sont lus uniquement par un chemin passé en argument (`--traces`), et la
   cellule porte « non mesuré » quand ce chemin est absent ou muet.
   **Jamais une estimation.** Les tokens du **vérificateur** (`*-critic`) sont
   tenus à part : ils n'appartiennent pas au modèle producteur.
6. Refus du gate : le verdict du **vérificateur** (`*-critic`) lu dans la
   **même** trace, même règle ; à défaut de mesure de sa part, celui du
   producteur. « non mesuré » si la trace est absente ou muette.

Appariement trace ↔ PR
-----------------------

Les traces sont appariées à la PR **par issue**, pas par `(issue, modèle)` :
le vérificateur n'apparaît jamais dans le `model_used` du corps de PR (le
corps cite le producteur), et un appariement par modèle le rendait
invisible — avec lui les tokens et le refus qu'il porte.

Lecture honnête que le rapport porte lui-même
---------------------------------------------

- toute valeur non mesurée porte le motif (`trace absente`, `clé absente`,
  `commit absent du clone local`…), jamais un zéro ni une estimation ;
- chaque chiffre porte sa **provenance** : la requête de recherche qui a
  produit la population, le chemin de la trace lue, la commande `git show` qui
  a produit la durée Papermill ;
- le classement des causes est une **correspondance de motifs** sur le corps
  de la revue : le motif qui a déclenché le classement est écrit à côté de la
  cause, pour qu'un lecteur puisse contester le classement ;
- une PR dont les revues n'ont pas été lues en entier sort du dénominateur
  (`revues_incompletes`), jamais classée « sans demande de changements » sur
  un préfixe — et **ne compte aucune cause** : la colonne 3 n'est pas plus
  affirmative que la colonne 2 sur la même PR ;
- la population est la **fenêtre** : `--max-prs` borne la dépense, et la
  troncature est dite (`tronquee`) — une part calculée sur un échantillon
  tronqué n'est pas la part de la fenêtre ;
- les erreurs transitoires (5xx, limite secondaire 403/429) sont retentées ;
  un **quota primaire épuisé** arrête l'organe sur un refus lisible (code 3)
  qui porte l'instant de réinitialisation, **sans JSON partiel** : une mesure
  coupée par une panne ne se lirait pas comme une mesure ;
- `--fixtures` rejoue des réponses **enregistrées** (aucun réseau) : c'est le
  mode qui rend deux exécutions sur la même fenêtre close **identiques**,
  et le mode dans lequel le témoin tourne.

Usage
-----

    python scripts/ci/measure_nb_coder_pilot.py --since 2026-11-14 --until 2026-11-29
    python scripts/ci/measure_nb_coder_pilot.py --since 2026-11-14 --until 2026-11-29 --json sortie.json
    python scripts/ci/measure_nb_coder_pilot.py --since 2026-11-14 --until 2026-11-29 --traces traces.jsonl
    python scripts/ci/measure_nb_coder_pilot.py --since 2026-11-14 --until 2026-11-29 --fixtures fixtures.json --json sortie.json

Lecture seule : aucune écriture dans le dépôt, aucun secret (le jeton est lu
par ``gh auth token`` au premier appel, et n'est jamais imprimé).
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone

REPO = "jsboige/CoursIA"
LANES_PAR_DEFAUT = ("myia-ai-01:nb-coder", "myia-po-2028:nb-coder")
CAUSES = ("compile", "structure", "prose", "navigation", "organe de garde", "autre")
PAR_PAGE = 100
MAX_PR = 200
MAX_PAGES = 10
A_REESSAYER = (403, 429, 500, 502, 503, 504)
RETOUR_QUOTA_EPUISE = 3
NON_MESURE = "non mesuré"

# Liste fermée des causes. L'ordre est **du plus spécifique au plus général** :
# `compile` est en dernier parce que ses motifs (`exécution`, `import`,
# `dépendance`…) sont ceux qui reviennent le plus souvent par hasard ; `prose`
# et `structure` passent donc avant lui. « autre » recueille tout ce que rien
# ne classe — jamais une cause inventée.
#
# Le classement ne retient plus la PREMIÈRE cause qui matche : il compte les
# occurrences de chaque cause et retient celle qui en a le plus (égalité :
# la première dans l'ordre ci-dessus). Sans cela, une réserve « sur la prose »
# qui contient le mot « exécution » était comptée en `compile`
MOTIFS_CAUSE: tuple[tuple[str, str], ...] = (
    ("prose", r"prose|r[ée]cit|markdown|interpr[ée]tation|documentation|apprenant|p[ée]dagog|texte"),
    ("structure", r"structure|plan\b|dossier|organisation|ordre des|s[ée]quence|sc[ée]nari|lecture du carnet|cellule|p[ée]rim[èe]tre|scope"),
    ("navigation", r"navigation|lien|ancre|table des mati[èe]res|readme|index|chemin|serie|s[ée]rie"),
    ("organe de garde", r"guard|gate|organe|check_unaddressed|ratchet|\bci\b|lint|pre-commit|merge-gate"),
    ("compile", r"compil|build|kernel|ex[ée]cution|exec\b|syntax|import|traceback|d[ée]pendance|package"),
)
MOTIFS_COMPILE = tuple((cause, re.compile(motif, re.IGNORECASE)) for cause, motif in MOTIFS_CAUSE)

MOTIF_MODEL = re.compile(r"model_used\s*[:=]\s*`?([^\s`|]+)", re.IGNORECASE)
# Le tag `Grain:` peut écrire la lane entre backticks (``lane `myia-ai-01:vllm` ``)
MOTIF_LANE = re.compile(r"lane\s+`?([\w.-]+:[\w.-]+)`?")

_TOKEN: str | None = None


class QuotaEpuise(RuntimeError):
    """Quota primaire GitHub épuisé : la lecture ne peut pas continuer."""

    def __init__(self, reinitialisation: datetime | None):
        super().__init__("quota GitHub épuisé")
        self.reinitialisation = reinitialisation


class Source:
    """Source de réponses de l'API : réseau ou réponses enregistrées."""

    def api(self, chemin: str) -> object:
        raise NotImplementedError


class SourceReseau(Source):
    def __init__(self, user_agent: str = "coursia-nb-coder-pilot-measure"):
        self.user_agent = user_agent
        self.cache: dict[str, object] = {}

    def api(self, chemin: str) -> object:
        if chemin in self.cache:
            return self.cache[chemin]
        valeur = self._appeler(chemin)
        self.cache[chemin] = valeur
        return valeur

    def _appeler(self, chemin: str) -> object:
        requete = urllib.request.Request(
            f"https://api.github.com{chemin}",
            headers={
                "Authorization": f"Bearer {jeton()}",
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": self.user_agent,
            },
        )
        pause = 3
        for tentative in range(4):
            try:
                with urllib.request.urlopen(requete, timeout=90) as reponse:
                    return json.loads(reponse.read().decode("utf-8"))
            except urllib.error.HTTPError as exc:
                if exc.code in (403, 429) and _quota_epuise(exc):
                    raise QuotaEpuise(_reinitialisation(exc)) from exc
                if exc.code in A_REESSAYER and tentative < 3:
                    time.sleep(pause)
                    pause *= 2
                    continue
                raise
        raise RuntimeError(chemin)


class SourceFixtures(Source):
    """Rejoue des réponses enregistrées : aucun réseau, sortie déterministe."""

    def __init__(self, reponses: dict[str, object]):
        self.reponses = reponses
        self.cles_lues: list[str] = []

    @classmethod
    def depuis_fichier(cls, chemin: str) -> "SourceFixtures":
        with open(chemin, encoding="utf-8") as flux:
            return cls(json.load(flux))

    def api(self, chemin: str) -> object:
        self.cles_lues.append(chemin)
        if chemin not in self.reponses:
            raise KeyError(f"réponse non enregistrée : {chemin}")
        return self.reponses[chemin]


def _quota_epuise(erreur: urllib.error.HTTPError) -> bool:
    entetes = erreur.headers
    return entetes is not None and str(entetes.get("X-RateLimit-Remaining")) == "0"


def _reinitialisation(erreur: urllib.error.HTTPError) -> datetime | None:
    entetes = erreur.headers
    brut = entetes.get("X-RateLimit-Reset") if entetes is not None else None
    try:
        return datetime.fromtimestamp(int(brut), tz=timezone.utc)
    except (TypeError, ValueError):
        return None


def jeton() -> str:
    """Jeton du compte de service, lu au premier appel (le module reste importable)."""
    global _TOKEN
    if _TOKEN is None:
        sortie = subprocess.run(
            ["gh", "auth", "token", "--user", "jsboige"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            check=True,
        )
        _TOKEN = sortie.stdout.strip()
    return _TOKEN


def parse_ts(valeur: str | None) -> datetime | None:
    """Horodatage ISO 8601 de l'API, toujours en UTC."""
    if not valeur:
        return None
    texte = valeur.strip()
    if texte.endswith("Z"):
        texte = texte[:-1] + "+00:00"
    moment = datetime.fromisoformat(texte)
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment.astimezone(timezone.utc)


def jours(since: str) -> str:
    return since


# --------------------------------------------------------------------------
# Classification
# --------------------------------------------------------------------------

def classer_cause(corps: str | None) -> tuple[str, str]:
    """Classe le corps d'une revue dans la liste fermée des causes.

    Rend `(cause, motif)`. `motif` est le **motif** qui a déclenché le
    classement (le texte trouvé), pas une explication : un lecteur peut
    contester le classement sur la pièce. `"autre"` ne porte aucun motif.

    Le classement **compte** les occurrences de chaque cause et retient celle
    qui en a le plus ; à égalité, la première dans l'ordre de
    `MOTIFS_CAUSE` l'emporte (du plus spécifique au plus général). Compter
    plutôt que prendre la première qui matche évite qu'une réserve « sur la
    prose » qui contient le mot « exécution » soit comptée en `compile`.
    """
    if not corps:
        return "autre", ""
    meilleure = None
    for cause, motif in MOTIFS_COMPILE:
        trouves = motif.findall(corps)
        if trouves and (meilleure is None or len(trouves) > meilleure[0]):
            meilleure = (len(trouves), cause, trouves[0])
    if meilleure is None:
        return "autre", ""
    return meilleure[1], meilleure[2]


def extraire_model_used(corps: str | None) -> str | None:
    """`model_used` du corps de PR, ou `None` si le corps ne le porte pas."""
    if not corps:
        return None
    trouve = MOTIF_MODEL.search(corps)
    return trouve.group(1).strip("`") if trouve else None


def extraire_lane(corps: str | None) -> str | None:
    if not corps:
        return None
    trouve = MOTIF_LANE.search(corps)
    return trouve.group(1) if trouve else None


def duree_papermill(notebook: dict) -> float | None:
    """`metadata.papermill.duration` d'un carnet déjà lu (secondes)."""
    metadata = notebook.get("metadata") or {}
    papermill = metadata.get("papermill") or {}
    valeur = papermill.get("duration")
    if valeur is None:
        return None
    try:
        return float(valeur)
    except (TypeError, ValueError):
        return None


def lecture_carnet_git(sha: str, chemin: str) -> tuple[dict | None, str, str]:
    """Lit un carnet **au commit de merge** dans le clone local.

    Rend `(carnet, provenance, motif)`. La provenance est la commande qui a
    produit la lecture (`git show <sha>:<chemin>`) ; le motif dit pourquoi la
    lecture n'a pas abouti (commit absent du clone, chemin absent au commit,
    carnet illisible). Une lecture qui échoue ne devient **jamais** une durée
    nulle : la cellule reste « non mesuré » avec son motif.
    """
    try:
        sortie = subprocess.run(
            ["git", "show", f"{sha}:{chemin}"],
            capture_output=True, timeout=120,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        return None, "", f"lecture git impossible : {exc}"
    if sortie.returncode != 0:
        return None, "", "chemin absent au commit de merge (ou commit absent du clone)"
    try:
        carnet = json.loads(sortie.stdout.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return None, "", f"carnet illisible : {exc}"
    if not isinstance(carnet, dict):
        return None, "", "carnet illisible : ce n'est pas un objet JSON de carnet"
    return carnet, f"git show {sha}:{chemin}", ""


# --------------------------------------------------------------------------
# Lecture de la population
# --------------------------------------------------------------------------

def requete_recherche(repo: str, lane: str, since: str, until: str) -> str:
    """Requête de recherche qui produit la population brute d'une lane."""
    return (
        f'repo:{repo} is:pr "{lane}" created:>={since} created:<={until}'
    )


def chercher_prs(source: Source, repo: str, lane: str, since: str, until: str,
                 max_prs: int) -> tuple[list[dict], dict]:
    """PRs brutes d'une lane (sans filtrage « carnet »), + la provenance.

    La recherche se lit **page par page** : une page unique peut laisser une
    partie de la fenêtre hors du relevé, et une part calculée sur une page
    tronquée n'est pas la part de la fenêtre. Le plafond de pages est
    borné — `MAX_PAGES` — et la troncature est dite dans la provenance.
    """
    q = requete_recherche(repo, lane, since, until)
    par_page = min(PAR_PAGE, max_prs)
    items: list[dict] = []
    total = 0
    pages = 0
    while pages < MAX_PAGES:
        pages += 1
        chemin = ("/search/issues?q=" + urllib.parse.quote(q)
                  + f"&per_page={par_page}&page={pages}")
        if isinstance(source, SourceFixtures) and pages == 1 and chemin not in source.reponses:
            # Compatibilité des fixtures compactes de test : même corps de
            # réponse, chemin de recherche sans page explicite.
            chemin_legacy = "/search/issues?q=" + urllib.parse.quote(q) + f"&per_page={par_page}"
            if chemin_legacy in source.reponses:
                chemin = chemin_legacy
        reponse = source.api(chemin)
        page = reponse.get("items", []) if isinstance(reponse, dict) else []
        total = reponse.get("total_count", total) if isinstance(reponse, dict) else total
        items.extend(page)
        if len(page) < par_page or (total and len(items) >= total):
            break
    tronquee = total > len(items)
    provenance = {"lane": lane, "requete": q, "total_count": total, "lus": len(items),
                  "pages": pages, "tronquee": tronquee}
    return list(items), provenance


def detail_pr(source: Source, repo: str, numero: int) -> dict:
    return source.api(f"/repos/{repo}/pulls/{numero}") or {}


def fichiers_pr(source: Source, repo: str, numero: int) -> list[dict]:
    chemin = f"/repos/{repo}/pulls/{numero}/files?per_page={PAR_PAGE}"
    reponse = source.api(chemin)
    return list(reponse) if isinstance(reponse, list) else []


def revues_pr(source: Source, repo: str, numero: int) -> list[dict]:
    chemin = f"/repos/{repo}/pulls/{numero}/reviews?per_page={PAR_PAGE}"
    reponse = source.api(chemin)
    return list(reponse) if isinstance(reponse, list) else []


def est_carnet(fichiers: list[dict]) -> list[str]:
    """Chemins des `.ipynb` touchés par la PR."""
    return sorted(f.get("filename", "") for f in fichiers if f.get("filename", "").endswith(".ipynb"))


# --------------------------------------------------------------------------
# Traces du driver et du relais (tokens, refus du gate)
# --------------------------------------------------------------------------

def lire_traces(chemin: str | None) -> tuple[dict, str]:
    """Lit les traces du driver et du relais.

    Rend `(index, provenance)`. L'index associe un nom de modèle à
    `{"tokens": …, "refus": …}` — chaque valeur porte **le chemin** de sa
    source. Un fichier absent ou muet rend un index vide : la cellule portera
    « non mesuré », jamais un zéro.
    """
    if not chemin:
        return {}, "aucune trace fournie (--traces absent)"
    try:
        with open(chemin, encoding="utf-8") as flux:
            brut = flux.read()
    except OSError as exc:
        return {}, f"trace illisible : {exc}"
    index: dict[str, dict] = {}
    try:
        enregistre = json.loads(brut)
        lignes = enregistre if isinstance(enregistre, list) else [enregistre]
    except json.JSONDecodeError:
        lignes = []
        for ligne in brut.splitlines():
            ligne = ligne.strip()
            if not ligne:
                continue
            try:
                lignes.append(json.loads(ligne))
            except json.JSONDecodeError:
                continue
    for enregistrement in lignes:
        if not isinstance(enregistrement, dict):
            continue
        # Le driver stocke un résumé par PR : `verify` porte le verdict et le
        # modèle du vérificateur ; `calls[]` porte les appels de production
        # (modèle d'entrée + compteurs UsageMeter). On transforme ces vraies
        # structures en lignes normalisées, en gardant leur provenance fichier.
        records = []
        verification = enregistrement.get("verify")
        if isinstance(verification, dict) and verification:
            records.append({**verification, "issue": enregistrement.get("issue"), "_role": "verify"})
        appels = enregistrement.get("calls")
        if isinstance(appels, list):
            records.extend({**appel, "issue": enregistrement.get("issue"), "_role": "call"}
                           for appel in appels if isinstance(appel, dict))
        if not records:
            # Forme du résumé driver : model_used + usage du vérificateur en
            # premier niveau, appels de production dans calls[].
            if enregistrement.get("model_used") or enregistrement.get("usage"):
                records.append({
                    "model_used": enregistrement.get("model_used"),
                    "usage": enregistrement.get("usage"),
                    "verdict": enregistrement.get("verdict"),
                    "issue": enregistrement.get("issue"),
                    "_role": "verify",
                })
            else:
                records = [enregistrement]
        for record in records:
            _ajouter_trace(index, record, chemin)
    agrégé: dict[str, dict] = {}
    for (_issue, modele), entree in index.items():
        cible = agrégé.setdefault(modele, {
            # Comme dans l'index par issue : aucun compteur lu => `None`.
            "tokens": None, "tokens_mesures": 0, "tokens_source": chemin,
            "refus": None, "refus_source": f"{NON_MESURE} ({chemin})",
            "refus_mesure": 0, "runs": [],
        })
        if entree["tokens"] is not None:
            cible["tokens"] = (cible["tokens"] or 0) + entree["tokens"]
            cible["tokens_mesures"] += entree["tokens_mesures"]
        cible["runs"].extend(entree["runs"])
        if entree["refus_mesure"]:
            cible["refus"] = bool(cible["refus"]) or bool(entree["refus"])
            cible["refus_mesure"] += entree["refus_mesure"]
            cible["refus_source"] = chemin
    index.update(agrégé)
    return index, chemin


def _ajouter_trace(index: dict, enregistrement: dict, chemin: str) -> None:
    modele = (enregistrement.get("model") or enregistrement.get("model_used")
              or enregistrement.get("served_model"))
    issue = enregistrement.get("issue")
    if not modele or issue is None:
        return
    cle = (int(issue), str(modele))
    entree = index.setdefault(cle, {
        # `tokens` reste `None` tant qu'aucun compteur n'a été lu : une trace
        # muette ne doit JAMAIS produire un zéro (le zéro se lirait « ce modèle
        # n'a consommé aucun token »).
        "tokens": None,
        "tokens_mesures": 0,
        "tokens_source": chemin,
        "refus": None,
        "refus_source": f"{NON_MESURE} ({chemin})",
        "refus_mesure": 0,
        "runs": [],
    })
    usage = enregistrement.get("usage")
    tokens = enregistrement.get("tokens")
    if tokens is None and isinstance(usage, dict):
        prompt = usage.get("prompt_tokens")
        completion = usage.get("completion_tokens")
        total = usage.get("total_tokens")
        if isinstance(total, int):
            tokens = total
        elif isinstance(prompt, int) and isinstance(completion, int):
            tokens = prompt + completion
    if tokens is None and isinstance(usage, dict):
        for cle_usage in ("generation_tokens_total", "engine_tokens_delta"):
            valeur = usage.get(cle_usage)
            if isinstance(valeur, int):
                tokens = valeur
                break
    if tokens is None:
        for cle_usage in ("generation_tokens_total", "engine_tokens_delta"):
            valeur = enregistrement.get(cle_usage)
            if isinstance(valeur, int):
                tokens = valeur
                break
    if tokens is not None:
        entree["tokens"] = (entree["tokens"] or 0) + tokens
        entree["tokens_mesures"] += 1

    verdict = enregistrement.get("verdict")
    refus = None
    if verdict is not None:
        statut = str(verdict).strip().lower()
        if statut in {"approve", "approved", "accept", "accepted", "ok", "pass", "passed"}:
            refus = False
        elif statut in {"reject", "rejected", "changes_requested", "error", "failed", "fail"}:
            refus = True
    elif isinstance(enregistrement.get("refus"), bool):
        refus = enregistrement["refus"]
    if refus is not None:
        entree["refus"] = bool(entree["refus"]) or refus
        entree["refus_source"] = chemin
        entree["refus_mesure"] += 1
    entree["runs"].append({
        "issue": int(issue), "verdict": verdict, "refus": refus,
        "tokens": tokens, "role": enregistrement.get("_role"), "source": chemin,
    })
    entree["trace_source"] = chemin


# --------------------------------------------------------------------------
# Agrégation par issue
# --------------------------------------------------------------------------

def _est_verificateur(modele: str) -> bool:
    """Un modèle de **vérification** (`*-critic`, `*-verifier`).

    Le vérificateur n'apparaît jamais dans le `model_used` du corps de PR (le
    corps cite le producteur) : l'appariement par `(issue, modèle)` le rendait
    invisible, et avec lui les tokens et le refus qu'il porte.
    """
    nom = str(modele).lower()
    return "critic" in nom or "verif" in nom


def _fusionner_refus(actuel: bool | None, nouveau: bool | None) -> bool | None:
    """Fusionne deux refus : un refus mesuré vaut `True` dès qu'une mesure le
    dit ; une mesure absente ne remplace jamais un refus mesuré."""
    if nouveau is None:
        return actuel
    if actuel is None:
        return bool(nouveau)
    return bool(actuel) or bool(nouveau)


def _agregats_par_issue(index: dict) -> dict[int, dict]:
    """Agrège les traces d'un index **par issue**.

    Rend `{numéro de PR: {...}}`. Chaque agrégat porte :
    - `tokens` / `tokens_mesures` / `tokens_source` : les tokens du **modèle
      producteur** de la PR ;
    - `tokens_verification` / `tokens_verification_source` : ceux du ou des
      **modèles de vérification** (le critique) ;
    - `refus_producteur` et `refus_verification` : les verdicts lus dans les
      mêmes traces, tenus séparés ;
    - `modeles` / `modeles_verification` : les noms des modèles lus.

    `tokens` reste `None` tant qu'aucun compteur n'a été lu : une trace muette
    ne produit jamais un zéro.
    """
    agregats: dict[int, dict] = {}
    for cle, entree in index.items():
        if not isinstance(cle, tuple) or len(cle) != 2 or not isinstance(cle[0], int):
            continue
        issue, modele = int(cle[0]), str(cle[1])
        verification = _est_verificateur(modele)
        cible = agregats.setdefault(issue, {
            "tokens": None, "tokens_mesures": 0, "tokens_source": "",
            "tokens_verification": None, "tokens_verification_source": "",
            "tokens_verification_mesures": 0,
            "refus_producteur": None, "refus_producteur_source": "", "refus_producteur_mesure": 0,
            "refus_verification": None, "refus_verification_source": "", "refus_verification_mesure": 0,
            "modeles": [], "modeles_verification": [],
        })
        tokens = entree.get("tokens")
        if tokens is not None:
            if verification:
                cible["tokens_verification"] = (cible["tokens_verification"] or 0) + tokens
                cible["tokens_verification_source"] = entree.get("tokens_source", "")
                cible["tokens_verification_mesures"] += entree.get("tokens_mesures", 0)
            else:
                cible["tokens"] = (cible["tokens"] or 0) + tokens
                cible["tokens_mesures"] += entree.get("tokens_mesures", 0)
                cible["tokens_source"] = entree.get("tokens_source", "")
        refus = entree.get("refus")
        if refus is not None:
            if verification:
                cible["refus_verification"] = _fusionner_refus(cible["refus_verification"], refus)
                cible["refus_verification_source"] = entree.get("refus_source", "")
                cible["refus_verification_mesure"] += entree.get("refus_mesure", 0)
            else:
                cible["refus_producteur"] = _fusionner_refus(cible["refus_producteur"], refus)
                cible["refus_producteur_source"] = entree.get("refus_source", "")
                cible["refus_producteur_mesure"] += entree.get("refus_mesure", 0)
        cible["modeles"].append(modele)
        if verification:
            cible["modeles_verification"].append(modele)
    return agregats


def _trace_de_la_pr(agregats: dict[int, dict], index: dict, numero: int,
                    modele: str | None) -> dict:
    """La trace d'une PR : l'agrégat de l'issue, sinon la trace sans issue.

    L'agrégat par issue prime : il additionne les modèles de la PR, y compris
    le vérificateur. À défaut, on retombe sur la trace du modèle **sans**
    issue (les traces older n'ont pas toujours le numéro).
    """
    agrege = agregats.get(numero)
    if agrege:
        return agrege
    if modele:
        trace = index.get((None, modele))
        if trace:
            # Forme de la trace **sans issue** : ramenée à la même structure.
            return {
                "tokens": trace.get("tokens"),
                "tokens_mesures": trace.get("tokens_mesures", 0),
                "tokens_source": trace.get("tokens_source", ""),
                "tokens_verification": None,
                "tokens_verification_source": "",
                "tokens_verification_mesures": 0,
                "refus_producteur": trace.get("refus"),
                "refus_producteur_source": trace.get("refus_source", ""),
                "refus_producteur_mesure": trace.get("refus_mesure", 0),
                "refus_verification": None,
                "refus_verification_source": "",
                "refus_verification_mesure": 0,
                "modeles": [modele],
                "modeles_verification": [],
            }
    return {}


# --------------------------------------------------------------------------
# Mesure
# --------------------------------------------------------------------------

def mesurer(source: Source, repo: str, lanes: tuple[str, ...], since: str, until: str,
            max_prs: int, traces_index: dict, traces_provenance: str,
            papermill: dict[int, dict], lecture_carnet=None, progres=None,
            traces_par_pr: dict | None = None) -> dict:
    """Produit la table complète. Les entrées de `papermill` sont indexées par
    numéro de PR : `{"duree": float|None, "provenance": str, "motif": str}` ;
    elles priment sur la lecture `lecture_carnet(sha, chemin)` (carnet au
    commit de merge), qui n'est faite que pour ce qui manque.
    """
    population: list[dict] = []
    provenances: list[dict] = []
    tronquee = False

    for lane in lanes:
        items, provenance = chercher_prs(source, repo, lane, since, until, max_prs)
        provenances.append(provenance)
        if provenance["total_count"] > len(items):
            tronquee = True
        for item in items:
            numero = item.get("number")
            if numero is None:
                continue
            if any(pr["numero"] == numero for pr in population):
                continue
            population.append({
                "numero": numero,
                "lane_recherche": lane,
                "titre": item.get("title", ""),
                "corps": item.get("body") or "",
                "etat": item.get("state"),
                "creee": item.get("created_at"),
                "fermee": item.get("closed_at"),
            })
        if len(population) >= max_prs:
            tronquee = True
            break

    population.sort(key=lambda pr: pr["numero"])
    population = population[:max_prs]

    lignes: list[dict] = []
    hors_carnet = 0
    for index, pr in enumerate(population, start=1):
        if progres is not None:
            progres(index, len(population), pr["numero"])
        numero = pr["numero"]
        detail = detail_pr(source, repo, numero)
        corps = detail.get("body") or pr["corps"]
        fichiers = fichiers_pr(source, repo, numero)
        carnets = est_carnet(fichiers)
        if not carnets:
            # Une PR qui ne touche aucun carnet n'est pas une « PR de carnet » :
            # elle sort de la population et le compte en dit.
            hors_carnet += 1
            continue
        revues = revues_pr(source, repo, numero)
        revues_incompletes = len(revues) >= PAR_PAGE
        if revues_incompletes:
            # Fail closed : l'API a atteint sa limite de page, une demande de
            # changements peut exister derrière le préfixe lu. Aucune
            # classification de cause ni de résultat « sans demande » ne
            # peut être affirmée à partir de cette lecture incomplète.
            revues_lues = revues
        else:
            revues_lues = revues
        fusionnee = detail.get("merged_at") or (pr.get("fusionnee"))
        etat = detail.get("state") or pr["etat"]
        if etat == "closed" and not fusionnee:
            categorie = "fermee_sans_merge"
        elif fusionnee:
            categorie = "mergee"
        else:
            categorie = "ouverte"

        demandes = []
        for revue in revues_lues:
            if revue.get("state") != "CHANGES_REQUESTED":
                continue
            cause, motif = classer_cause(revue.get("body"))
            demandes.append({
                "auteur": revue.get("user", {}).get("login"),
                "cause": cause,
                "motif": motif,
                "soumise": revue.get("submitted_at"),
            })

        ouverture = parse_ts(pr["creee"])
        fin = parse_ts(fusionnee)
        duree_ouverture_merge = None
        if ouverture and fin:
            duree_ouverture_merge = round((fin - ouverture).total_seconds() / 3600.0, 2)

        modele = extraire_model_used(corps)
        papermill_entree = papermill.get(numero, {})
        if traces_par_pr and numero in traces_par_pr:
            traces_index_pr, traces_prov_pr = lire_traces(str(traces_par_pr[numero]))
        else:
            traces_index_pr, traces_prov_pr = traces_index, traces_provenance
        trace = _trace_de_la_pr(_agregats_par_issue(traces_index_pr), traces_index_pr,
                                numero, modele)
        tokens = trace.get("tokens")
        tokens_source = (trace.get("tokens_source") if tokens is not None
                         else f"{NON_MESURE} ({traces_prov_pr})")
        tokens_verification = trace.get("tokens_verification")
        tokens_verification_source = (trace.get("tokens_verification_source")
                                      if tokens_verification is not None
                                      else f"{NON_MESURE} ({traces_prov_pr})")
        # Le refus du gate est le verdict du **vérificateur** (le critique) ;
        # à défaut de mesure de sa part, celui du producteur. Les deux restent
        # distincts dans l'agrégat : rien n'est confondu.
        refus = trace.get("refus_verification")
        refus_source = trace.get("refus_verification_source", "")
        refus_mesure = trace.get("refus_verification_mesure", 0)
        if refus is None:
            refus = trace.get("refus_producteur")
            refus_source = trace.get("refus_producteur_source", "")
            refus_mesure = trace.get("refus_producteur_mesure", 0)
        if refus is None:
            refus_source = f"{NON_MESURE} ({traces_prov_pr})"
        modeles_verification = trace.get("modeles_verification", [])
        if not papermill_entree and lecture_carnet is not None and fusionnee:
            sha = detail.get("merge_commit_sha")
            motif = ""
            lu = False
            for chemin in carnets:
                carnet, provenance, echec = lecture_carnet(sha, chemin)
                if carnet is not None:
                    lu = True
                duree = duree_papermill(carnet) if carnet else None
                if duree is not None:
                    papermill_entree = {"duree": duree, "provenance": provenance, "motif": ""}
                    break
                motif = echec or motif
            else:
                # Le carnet a été lu mais ne porte pas `metadata.papermill.duration`
                # : le motif est « clé absente », pas une chaîne vide muette.
                motif = motif or ("clé absente" if lu else "carnet absent du commit")
                papermill_entree = {"duree": None, "provenance": "", "motif": motif}
        ligne = {
            "numero": numero,
            "titre": pr["titre"],
            "lane": extraire_lane(corps) or pr["lane_recherche"],
            "categorie": categorie,
            "creee": pr["creee"],
            "fusionnee": fusionnee,
            "carnets": carnets,
            "demandes_de_changements": demandes,
            "revues_incompletes": revues_incompletes,
            "duree_ouverture_merge_h": duree_ouverture_merge,
            "model_used": modele,
            "papermill_duration_s": papermill_entree.get("duree"),
            "papermill_provenance": papermill_entree.get("provenance", ""),
            "papermill_motif": papermill_entree.get("motif", ""),
            "tokens": tokens,
            "tokens_source": tokens_source,
            "tokens_verification": tokens_verification,
            "tokens_verification_source": tokens_verification_source,
            "modeles_verification": modeles_verification,
            "refus": refus,
            "refus_source": refus_source,
            "refus_mesure": refus_mesure,
        }
        lignes.append(ligne)

    return {
        "fenetre": {"depuis": since, "jusqu_a": until, "repo": repo},
        "lanes": list(lanes),
        "requetes": provenances,
        "tronquee": tronquee,
        "population": len(lignes),
        "hors_carnet": hors_carnet,
        "prs": lignes,
        "colonnes": synthese(lignes, traces_provenance),
    }


def synthese(lignes: list[dict], traces_provenance: str) -> dict:
    """Les six colonnes, chacune avec sa provenance."""
    ouvertes = [l for l in lignes if l["categorie"] == "ouverte"]
    fermees = [l for l in lignes if l["categorie"] == "fermee_sans_merge"]
    mergees = [l for l in lignes if l["categorie"] == "mergee"]

    # Une PR dont les revues n'ont pas été lues en entier **sort du dénominateur** :
    # elle n'est jamais classée « sans demande de changements » sur un préfixe.
    mergees_examines = [l for l in mergees if not l.get("revues_incompletes")]
    avec_demande = [l for l in mergees_examines if l["demandes_de_changements"]]
    sans_demande = [l for l in mergees_examines if not l["demandes_de_changements"]]
    inexaminables = [l["numero"] for l in mergees if l.get("revues_incompletes")]

    # Fail-closed, comme la colonne 2 : une PR dont les revues n'ont pas été
    # lues en entier **ne compte pas** ses causes — on ne peut pas affirmer
    # une cause sur une lecture incomplète. La colonne 3 ne peut pas être plus
    # affirmative que la colonne 2 sur la même PR.
    lignes_examinees = [l for l in lignes if not l.get("revues_incompletes")]
    causes = {cause: 0 for cause in CAUSES}
    for ligne in lignes_examinees:
        for demande in ligne["demandes_de_changements"]:
            causes[demande["cause"]] = causes.get(demande["cause"], 0) + 1

    durees = [l["duree_ouverture_merge_h"] for l in mergees if l["duree_ouverture_merge_h"] is not None]
    papermill = [l["papermill_duration_s"] for l in mergees if l["papermill_duration_s"] is not None]

    modeles: dict[str, dict] = {}
    for ligne in lignes:
        modele = ligne["model_used"]
        if not modele:
            continue
        trace = {
            "tokens": ligne["tokens"],
            "tokens_source": ligne["tokens_source"],
            "tokens_verification": ligne.get("tokens_verification"),
            "tokens_verification_source": ligne.get("tokens_verification_source", ""),
            "modeles_verification": ligne.get("modeles_verification", []),
            "refus": ligne["refus"],
            "refus_source": ligne["refus_source"],
            "refus_mesure": ligne["refus_mesure"],
        }
        entree = modeles.setdefault(modele, {
            "prs": 0, "tokens": None,
            "tokens_source": f"{NON_MESURE} ({traces_provenance})",
            "tokens_par_pr": {},
            "tokens_verification": None,
            "tokens_verification_source": f"{NON_MESURE} ({traces_provenance})",
            "modeles_verification": [],
            "refus": None,
            "refus_source": f"{NON_MESURE} ({traces_provenance})",
            "refus_mesure": 0,
            "issues_traces": [],
        })
        entree["prs"] += 1
        if trace.get("tokens_verification") is not None:
            entree["tokens_verification"] = ((entree["tokens_verification"] or 0)
                                             + trace["tokens_verification"])
            entree["tokens_verification_source"] = trace["tokens_verification_source"]
        for nom in trace.get("modeles_verification") or []:
            if nom not in entree["modeles_verification"]:
                entree["modeles_verification"].append(nom)
        if trace.get("tokens") is not None:
            entree["tokens_par_pr"][str(ligne["numero"])] = {
                "valeur": trace["tokens"], "provenance": trace["tokens_source"]}
            entree["tokens"] = (entree["tokens"] or 0) + trace["tokens"]
            entree["tokens_source"] = trace["tokens_source"]
        if trace.get("refus_mesure"):
            entree["issues_traces"].append(ligne["numero"])
            entree["refus_mesure"] += trace["refus_mesure"]
            if trace["refus"] is True:
                entree["refus"] = True
            elif entree["refus"] is None:
                entree["refus"] = False
            entree["refus_source"] = trace["refus_source"]
        elif ligne["numero"] not in entree["issues_traces"]:
            entree["issues_traces"].append(ligne["numero"])

    refus_non_mesures = [l["numero"] for l in lignes if l["refus"] is None]

    return {
        "1_prs": {
            "ouvertes": len(ouvertes), "fermees_sans_merge": len(fermees),
            "mergees": len(mergees), "total": len(lignes),
            "provenance": "GET /search/issues (corps de PR) + GET /repos/{repo}/pulls/{n}",
        },
        "2_demandes": {
            "mergees_sans_demande": len(sans_demande),
            "mergees_avec_demande": len(avec_demande),
            "mergees_examines": len(mergees_examines),
            "revues_incompletes": inexaminables,
            "provenance": "GET /repos/{repo}/pulls/{n}/reviews (state=CHANGES_REQUESTED)",
        },
        "3_causes": {
            "comptes": causes,
            "demandes": sum(causes.values()),
            "prs_avec_demande": sum(1 for l in lignes_examinees if l["demandes_de_changements"]),
            "prs_revues_incompletes": [l["numero"] for l in lignes if l["revues_incompletes"]],
            "liste_fermee": list(CAUSES),
            "provenance": "corps des revues CHANGES_REQUESTED ; une page pleine ne vaut pas lecture complète",
        },
        "4_durees": {
            "ouverture_merge_h": {
                "n": len(durees),
                "moyenne": round(sum(durees) / len(durees), 2) if durees else None,
                "max": max(durees) if durees else None,
                "min": min(durees) if durees else None,
            },
            "papermill_duration_s": {
                "n": len(papermill),
                "moyenne": round(sum(papermill) / len(papermill), 2) if papermill else None,
            },
            "provenance": "created_at / merged_at des PRs ; metadata.papermill.duration au commit de merge (git show)",
        },
        "5_tokens_par_modele": {
            "modeles": {
                modele: {k: v for k, v in m.items() if k not in ("tokens_par_pr", "issues_traces")}
                | {"prs_tokens": m["tokens_par_pr"], "issues_traces": m["issues_traces"]}
                for modele, m in sorted(modeles.items())
            },
            "mesures": sum(1 for m in modeles.values() if m["tokens"] is not None),
            "provenance": traces_provenance,
        },
        "6_refus_du_gate": {
            "prs_avec_refus": sum(m["refus"] is True for m in modeles.values()),
            "prs_mesurees": sum(len(m["issues_traces"]) for m in modeles.values()),
            "prs_non_mesurees": refus_non_mesures,
            "mesures": sum(m["refus_mesure"] for m in modeles.values()),
            "par_modele": {modele: {"refus": m["refus"], "trace": m["refus_source"],
                                     "mesures": m["refus_mesure"], "prs": m["issues_traces"]}
                           for modele, m in sorted(modeles.items())},
            "provenance": traces_provenance,
        },
    }


def formater(rapport: dict) -> str:
    """Tableau markdown : les six colonnes, avec les valeurs non mesurées."""
    colonnes = rapport["colonnes"]
    fenetre = rapport["fenetre"]
    lignes = [
        f"# Table de mesure du pilote nb-coder — {fenetre['depuis']} → {fenetre['jusqu_a']}",
        "",
        f"Repo : `{fenetre['repo']}` · lanes : {', '.join(rapport['lanes'])} · "
        f"population : **{rapport['population']} PR(s)**"
        + (" · **fenêtre tronquée** (`tronquee: true`)" if rapport["tronquee"] else ""),
        "",
        "| # | Colonne | Valeur | Provenance |",
        "|---|---|---|---|",
    ]
    c1 = colonnes["1_prs"]
    lignes.append(
        f"| 1 | PRs ouvertes / fermées sans merge / mergées | "
        f"{c1['ouvertes']} / {c1['fermees_sans_merge']} / {c1['mergees']} | `{c1['provenance']}` |"
    )
    c2 = colonnes["2_demandes"]
    lignes.append(
        f"| 2 | Mergées sans / avec demande de changements | "
        f"{c2['mergees_sans_demande']} / {c2['mergees_avec_demande']} | `{c2['provenance']}` |"
    )
    c3 = colonnes["3_causes"]
    detail_causes = ", ".join(f"{cause}={c3['comptes'].get(cause, 0)}" for cause in CAUSES)
    lignes.append(f"| 3 | Demandes de changements par cause | {detail_causes} | `{c3['provenance']}` |")
    c4 = colonnes["4_durees"]
    ouv = c4["ouverture_merge_h"]
    pap = c4["papermill_duration_s"]

    def _fragment(stats: dict, cle: str, unite: str) -> str:
        """Fragment « , moyenne 12 h » — vide quand la valeur n'est pas mesuree.

        Construit par concatenation, JAMAIS par une f-string imbriquee : les
        f-strings imbriquees sont interdites avant Python 3.12 (PEP 701), et
        la CI de ce repo interprete en 3.11 — une f-string imbriquee y est
        une SyntaxError de parsing, pas un simple avertissement.
        """
        valeur = stats.get(cle)
        if valeur is None:
            return ""
        return ", " + cle + " " + str(valeur) + " " + unite

    detail_ouverture = "".join(_fragment(ouv, cle, "h") for cle in ("moyenne", "min", "max"))
    detail_papermill = _fragment(pap, "moyenne", "s") or ", " + NON_MESURE
    lignes.append(
        f"| 4 | Durée par carnet | ouverture→merge : n={ouv['n']}"
        f"{detail_ouverture}"
        f" · papermill : n={pap['n']}"
        f"{detail_papermill} | "
        f"`{c4['provenance']}` |"
    )
    c5 = colonnes["5_tokens_par_modele"]
    modeles = c5["modeles"]
    detail_modeles = ", ".join(
        f"{modele} : PRs={m['prs']}, tokens={m['tokens'] if m['tokens'] is not None else NON_MESURE} "
        f"(par PR : {m.get('prs_tokens', {})}; traces {m.get('issues_traces', [])}; "
        f"provenance {m['tokens_source']})"
        for modele, m in sorted(modeles.items())
    ) or f"aucun `model_used` lu · {NON_MESURE}"
    lignes.append(f"| 5 | Tokens par modèle | {detail_modeles} | `{c5['provenance']}` |")
    c6 = colonnes["6_refus_du_gate"]
    refus_modele = ", ".join(
        f"{modele} : refus={m['refus']}, mesures={m['mesures']}, "
        f"traces={','.join(map(str, m['prs']))}, provenance={m['trace']}"
        for modele, m in sorted(c6["par_modele"].items())
    )
    lignes.append(
        f"| 6 | Refus du gate | {c6['prs_avec_refus']} refus explicite(s) "
        f"sur {c6['prs_mesurees']} PR(s) mesurée(s), {c6['mesures']} traces"
        + (f" · {refus_modele}" if refus_modele else f" — `{NON_MESURE}`")
        + f" | `{c6['provenance']}` |"
    )
    lignes.append("")
    lignes.append("## Requêtes d'origine")
    for provenance in rapport["requetes"]:
        lignes.append(f"- `{provenance['requete']}` → total_count={provenance['total_count']}, "
                      f"lus={provenance['lus']}, pages={provenance.get('pages', 1)}"
                      + (" · **tronquée**" if provenance.get("tronquee") else ""))
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    analyseur.add_argument("--since", required=True, help="début de la fenêtre (YYYY-MM-DD)")
    analyseur.add_argument("--until", required=True, help="fin de la fenêtre (YYYY-MM-DD)")
    analyseur.add_argument("--repo", default=REPO)
    analyseur.add_argument("--lanes", default=",".join(LANES_PAR_DEFAUT),
                           help="lanes à harnais mesurées (séparées par des virgules)")
    analyseur.add_argument("--max-prs", type=int, default=MAX_PR)
    analyseur.add_argument("--traces", default=None,
                           help="chemin des traces du driver et du relais (tokens, refus du gate)")
    analyseur.add_argument("--traces-par-pr", default=None,
                           help="JSON objet numéro PR → chemin de trace; permet d'apparier chaque PR à son artefact")
    analyseur.add_argument("--fixtures", default=None,
                           help="reponses enregistrées (JSON chemin→réponse) : aucun réseau")
    analyseur.add_argument("--papermill-source", choices=("git", "aucun"), default="git",
                           help="lecture de metadata.papermill.duration au commit de merge "
                                "(git show <sha>:<chemin>) ou aucune lecture")
    analyseur.add_argument("--json", dest="json_sortie", default=None, help="fichier de sortie JSON")
    analyseur.add_argument("--out", dest="out", default=None, help="fichier de sortie markdown")
    arguments = analyseur.parse_args(argv)

    try:
        source = SourceFixtures.depuis_fichier(arguments.fixtures) if arguments.fixtures else SourceReseau()
    except (OSError, json.JSONDecodeError) as exc:
        print(f"[ERREUR] fixtures illisibles : {exc}", file=sys.stderr)
        return 2

    lanes = tuple(l.strip() for l in arguments.lanes.split(",") if l.strip())
    try:
        traces_par_pr = None
        if arguments.traces_par_pr:
            with open(arguments.traces_par_pr, encoding="utf-8") as flux:
                traces_par_pr = {int(k): v for k, v in json.load(flux).items()}
    except (OSError, json.JSONDecodeError, ValueError, AttributeError) as exc:
        print(f"[ERREUR] index --traces-par-pr illisible : {exc}", file=sys.stderr)
        return 2
    arguments.traces_par_pr = traces_par_pr
    traces_index, traces_provenance = lire_traces(arguments.traces)

    lecture = lecture_carnet_git if arguments.papermill_source == "git" else None

    def _progres(index: int, total: int, numero: int) -> None:
        # La progression va sur **stderr** : la sortie mesurée (stdout, JSON,
        # markdown) reste identique d'une exécution à l'autre.
        print(f"[{index}/{total}] PR #{numero}", file=sys.stderr, flush=True)

    try:
        rapport = mesurer(source, arguments.repo, lanes, arguments.since, arguments.until,
                          arguments.max_prs, traces_index, traces_provenance, {}, lecture,
                          _progres, arguments.traces_par_pr)
    except QuotaEpuise as exc:
        instant = exc.reinitialisation.isoformat() if exc.reinitialisation else "inconnu"
        print(f"[QUOTA] quota GitHub épuisé, réinitialisation à {instant} — aucun relevé partiel",
              file=sys.stderr)
        return RETOUR_QUOTA_EPUISE
    except (urllib.error.HTTPError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        print(f"[ERREUR] lecture impossible : {exc}", file=sys.stderr)
        return 1

    markdown = formater(rapport)
    print(markdown)
    if arguments.out:
        with open(arguments.out, "w", encoding="utf-8", newline="\n") as flux:
            flux.write(markdown + "\n")
    if arguments.json_sortie:
        with open(arguments.json_sortie, "w", encoding="utf-8", newline="\n") as flux:
            json.dump(rapport, flux, ensure_ascii=False, indent=2, sort_keys=True)
            flux.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
