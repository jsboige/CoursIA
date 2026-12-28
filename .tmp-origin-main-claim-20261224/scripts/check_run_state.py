#!/usr/bin/env python3
"""Etat reel des checks d'une PR, lu a la source (#16765).

Defaut mesure (ai-01, 18/09, fondateurs #16232/#16499/#16579) : le champ
`statusCheckRollup` est une LISTE PLATE qui contient TOUTES les jambes du head,
y compris celles supersedees par une tentative plus recente. Le rollup de
#16232 rend bien les trois jambes `Always-on guards` (CANCELLED 02:12:41Z,
FAILURE 02:12:44Z, SUCCESS 02:19:13Z) -- dans un ordre NON chronologique.
Tout lecteur qui scanne la liste et retient la premiere jambe rouge par nom
refuse une PR verte : les six rouges du rollup de #16232 etaient tous
supersedes sur le meme head.

La lecture juste est le fold canonique de `scripts/pr_gate.py::dedupe_latest`
(#11808/#11869) : derniere jambe par nom, clee (started_at, id). Ce helper en
est l'exposition read-side -- les organes et les lots de dossier appellent
`fold_latest()` au lieu de lire le rollup brut. Le contrat du dossier adjoint
(`checks: latest-wins-green`, check_adjoint_prevalidation.py) se prouve avec
cet instrument.

DEUX VUES, NE PAS LES CONFONDRE :

1. `latest` (fold) : le verdict le plus recent par nom. C'est la reponse a
   « que dit CE check maintenant ? » et le remede au refus sur rouge perime.
   #16232 est MERGE avec une jambe rouge residuelle encore presente sur son
   head : pour un meme nom d'un meme app, le gate retient la plus recente.

   UNE EXCEPTION, et elle est recente (#25510, tranche T-C) : une jambe
   `skipped` ne remplace jamais une jambe anterieure non-skipped du meme nom.
   Un job saute mesure rien du code, et `skipped` compte comme VERT : sous un
   repli latest-wins simple, une edition de titre emettrait un `skipped` plus
   recent que le verdict reel, et une PR rouge se debloquerait d'elle-meme.

2. `residual_reds` : les jambes rouges ANCIENNES encore presentes sous un vert
   recent. Elles ne disparaissent PAS de la liste plate. Contre-preuve mesuree
   (#11532, CodeQL default setup) : une jambe rouge d'une suite distincte a
   BLOQUE la PR malgre un vert homonyme plus recent -- GitHub fait un AND
   inter-suites dans ce cas, pas un latest-wins. Un `latest` vert n'est donc
   JAMAIS une preuve de mergeabilite, et ce helper ne l'affirme pas : il rend
   les deux faits, le lecteur tranche (mergeStateStatus / rerun de la jambe).

Asymetrie des verdicts (meme contrat que check_stale_guard_reds.py / le sweep
PR gate) : RED = verdict RENDU d'echec ({failure, timed_out}) ; GREEN =
{success, neutral, skipped} ; cancelled/stale/action_required = sans verdict,
montres pour lecture mais jamais comptes rouges (un cancel-storm n'est pas un
echec de garde, cf #13156).

Premisse du fold par nom : le nom identifie le job. Gardee par
scripts/ci/check_unique_check_run_names.py (#11869) -- ne pas dedupliquer par
(workflow, name) en remplacement d'un fix de collision.

Sortie :
    python scripts/check_run_state.py --pr 16232
    python scripts/check_run_state.py --sha <head_sha> --json
Exit : 0 = vue latest toute verte ; 1 = au moins un rouge dans la vue latest ;
2 = erreur d'instrument.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys

# Lectures REST conditionnelles (ETag persiste, partage par machine) :
# protocole pr_gate #26260 etendu aux processus courts. Le module porte les
# invariants (un 304 est une preuve serveur d'unchangement ; tout echec
# non-304 reste un echec) ; `_run_gh` ne fait que router les argv applicables.
try:
    import gh_etag
except ImportError:  # meme shim que les organes voisins (tests hors scripts/)
    # #13737 tranche 2 : gh_etag est reloge dans scripts/ci/.
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import gh_etag

try:
    import gh_identity
except ImportError:  # meme shim que gh_etag (tests hors scripts/)
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "ci"))
    import gh_identity

RED = {"failure", "timed_out"}
GREEN = {"success", "neutral", "skipped"}
REPO = "jsboige/CoursIA"


def normalize_leg(entry: dict) -> dict:
    """Une jambe, des deux formes possibles : check-run REST (snake_case,
    conclusions minuscules) ou entree de rollup GraphQL (camelCase,
    conclusions MAJUSCULES). Champs rendus : name, conclusion (minuscule),
    started_at, id, details_url. TOUJOURS appliquer -- un pass-through cru
    casse la clee started_at sur la forme camelCase et laisse les
    conclusions majuscules hors des ensembles RED/GREEN."""
    return {
        "name": entry.get("name") or entry.get("context") or "?",
        "conclusion": (entry.get("conclusion") or entry.get("state") or "").lower(),
        # StatusContext n'expose QUE createdAt : sans ce repli, toutes ses
        # jambes seraient a clee vide et departagees par l'ordre de liste --
        # exactement le defaut non chronologique que le fold existe pour fermer.
        "started_at": (entry.get("started_at") or entry.get("startedAt")
                       or entry.get("createdAt") or ""),
        "id": entry.get("id") or 0,
        "details_url": entry.get("details_url") or entry.get("detailsUrl") or "",
    }


def _is_skipped(leg: dict) -> bool:
    """Whether the normalized leg is a SKIPPED job.

    A skipped job measured NOTHING about the code : it is the absence of a
    verdict, not a verdict. `skipped` is nonetheless counted as a PASS
    (`GREEN`), so it must never be read as the newest opinion about its name
    (#25510, tranche T-C).
    """
    return (leg.get("conclusion") or "").lower() == "skipped"


def fold_latest(legs: list[dict]) -> dict[str, dict]:
    """Derniere jambe par nom, semantique dedupe_latest (clee started_at puis
    id, monotones au niveau check-run -- #11416 : un rerun cree une entree
    fraiche d'id ET de started_at plus grands).

    LE REPLI SUR LE SKIP (#25510, T-C) : une jambe `skipped` ne remplace JAMAIS
    une jambe anterieure non-skipped du meme nom, sur la meme tete. Un job
    saute (garde job-level, `paths:`) mesure rien, et `skipped` compte comme
    VERT : sous un repli latest-wins simple, une edition de titre emettrait un
    `skipped` plus recent que le verdict reel, et une PR ROUGE se
    debloquerait d'elle-meme. Effet de bord fail-closed accepte : un rouge
    reste affiche jusqu'au push suivant.

    La jambe rendue est la jambe BRUTE enrichie des champs canoniques
    (name/conclusion/started_at/id/details_url ecrasent les formes brutes) :
    un consommateur qui lit isRequired ou databaseId sur une jambe du rollup
    GraphQL les retrouve intactes -- la normalisation n'ote plus d'information
    qu'elle n'en ajoute (#16889)."""
    best: dict[str, tuple[tuple, dict]] = {}
    for index, raw in enumerate(legs):
        leg = normalize_leg(raw)
        # La NATURE est en tete de la cle (verdict reel > `skipped`), donc le
        # repli est independant de l'ordre d'arrivee : `check-runs` rend les
        # entrees du plus recent au plus ancien.
        key = (not _is_skipped(leg),
               leg.get("started_at") or "",
               leg.get("id") or 0,
               index)
        current = best.get(leg["name"])
        if current is None:
            merged = dict(raw)
            merged.update(leg)
            best[leg["name"]] = (key, merged)
            continue
        if key >= current[0]:
            merged = dict(raw)
            merged.update(leg)
            best[leg["name"]] = (key, merged)
    return {name: leg for name, (_, leg) in best.items()}


def residual_reds(legs: list[dict]) -> list[dict]:
    """Jambes rouges anciennes sous un vert recent du meme nom (classe #16765
    pour la lecture, #11532 pour la contre-preuve de blocage)."""
    grouped: dict[str, list[dict]] = {}
    for raw in legs:
        leg = normalize_leg(raw)
        grouped.setdefault(leg["name"], []).append(leg)
    out = []
    for name, group in grouped.items():
        group.sort(key=lambda c: (c.get("started_at") or "", c.get("id") or 0))
        if group[-1].get("conclusion") not in GREEN:
            continue
        for leg in group[:-1]:
            if leg.get("conclusion") in RED:
                out.append({"name": name, **{k: leg[k] for k in
                                             ("conclusion", "started_at", "id")}})
    return out


def _run_gh(args: list[str]) -> str:
    """Un appel gh, en texte. Les lectures REST conditionnables (ETag
    persiste #26260) passent par `gh_etag` : un 304 sert le corps certifie
    inchange par le serveur et ne consomme aucun quota ; tout echec non-304
    reste un `RuntimeError`, comme le chemin d'origine -- un cache absent ou
    corrompu coute un 200, il ne change jamais le verdict."""
    # #17437 : les lectures de cet organe consomment le seau de l'App de la
    # lane, PAS le seau partage de `jsboige`. `read_env` est une fabrique
    # resolue a chaque transport : le jeton App est pose sur le `env` du
    # sous-processus, donc les deux chemins (ETag et direct) sont couverts.
    # Sans App exploitable, la couche se replie sur l'identite de base et
    # l'ANNONCE : le quota se degrade, le verdict ne bouge pas.
    env = gh_identity.read_env()
    etag_path = gh_etag.etag_applicable(args)
    if etag_path is not None:
        try:
            body, _ = gh_etag.conditional_get(etag_path, env=env)
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(f"gh api {etag_path[:40]}... -> timeout "
                               f"{exc.timeout}s") from exc
        except subprocess.CalledProcessError as exc:
            raise RuntimeError(f"gh api {etag_path[:40]}... -> {exc.returncode}: "
                               f"{(exc.stderr or '')[:200]}") from exc
        return json.dumps(body)
    proc = subprocess.run(["gh", *args], capture_output=True, text=True,
                          encoding="utf-8", errors="replace", env=env)
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:4])}... -> {proc.returncode}: "
                           f"{proc.stderr[:200]}")
    return proc.stdout


def _head_sha(pr: int) -> str:
    """Head d'une PR : REST d'abord, GraphQL en repli (#19912/#19913/#19917).

    Defaut mesure (po-2023, 2026-10-08) : `gh pr view` est GraphQL. Sous
    throttle GraphQL il echoue par `API rate limit already exceeded for user
    ID ...` ALORS que `core` est ouvert (`rate_limit` rendait 5000/5000 core
    et 4461/5000 graphql) et que le meme champ est servi par REST. L'instrument
    entier mourait sur `instrument error`, et `pick_idle_grain.py` -- qui
    l'appelle -- classait la PR « organe non lisible » : **un defaut
    d'instrument lu comme un defaut de PR**, sur trois PR d'une meme lane.

    REST en tete parce que c'est le chemin qui survit au throttle qui a produit
    le defaut ; GraphQL garde en repli pour le cas inverse (endpoint `pulls`
    indisponible, jeton sans scope). Les deux rendent le meme SHA : ce n'est
    pas un choix de source, c'est une redondance de transport.
    """
    try:
        return json.loads(_run_gh(["api", f"repos/{REPO}/pulls/{pr}"]))["head"]["sha"]
    except (RuntimeError, KeyError, TypeError, ValueError):
        return json.loads(_run_gh(["pr", "view", str(pr), "--repo", REPO,
                                   "--json", "headRefOid"]))["headRefOid"]


def collect(pr: int | None = None, sha: str | None = None) -> tuple[str, list[dict]]:
    """(head_sha, jambes) lus a la source REST -- l'issue #16765 la nomme la
    source fiable : commits/<head>/check-runs, tri par started_at, dernier par
    nom fait foi."""
    sha = sha or _head_sha(pr)
    # --paginate : au-dela de 100 jambes (110 mesurees sur #17807), la page 2
    # porte des jambes -- `PR gate` compris -- qu'une lecture a une page ne voit pas.
    rows = _run_gh(["api", f"repos/{REPO}/commits/{sha}/check-runs?per_page=100",
                    "--paginate",
                    "--jq", ".check_runs[] | {name, conclusion, started_at, id, "
                    "details_url} | tojson"])
    legs = [json.loads(line) for line in rows.splitlines() if line.strip()]
    return sha, legs


def _required_contexts(repo: str = REPO, base: str = "main") -> set[str] | None:
    """Noms de checks requis sur la branche `base`, lus a la protection de
    branche. `None` si l'appel echoue (permission, 404, reseau) : l'ABSENCE de
    la donnee n'est PAS une absence de check requis -- un lecteur qui
    transformerait un 403 en « aucun check requis » blanchirait la classe
    #21463 (PR BLOCKEE sans check rendu, le check requis etant simplement
    illisible). Fail-closed cote determination, pas cote verdict.

    UNE EXCEPTION, mesuree le 18/11/2026 sur #27242 (pile de PRs) : une
    branche **non protegee** repond 404 « Branch not protected ». Ce n'est pas
    une illisibilite : la branche existe, elle n'exige AUCUN check. Le jeu
    requis y est CONNU et VIDE, donc `set()` -- pas `None`, qui dirait « on ne
    sait pas ». Une branche *introuvable* (« Branch not found ») reste
    `None` : la, on ne sait toujours pas."""
    try:
        doc = json.loads(_run_gh(["api", f"repos/{repo}/branches/{base}/protection"]))
    except RuntimeError as exc:
        if "Branch not protected" in str(exc):
            return set()
        return None
    except (ValueError, KeyError, TypeError):
        return None
    rsc = doc.get("required_status_checks") or {}
    contexts = rsc.get("contexts")
    if not isinstance(contexts, list):
        return None
    return {c for c in contexts if isinstance(c, str)}


def _pr_base(pr: int) -> str | None:
    """Branche de BASE d'une PR (REST). `None` si illisible : l'appelant garde
    alors `main` par defaut, et le verdict reste fail-closed.

    Pourquoi cette lecture (#27242, 18/11/2026) : le jeu des checks requis est
    une propriete de la branche **ciblee**. Une PR empilee (base = branche de
    feature, non protegee) n'a AUCUN check requis -- et `pr-gate.yml` ne se
    declenche que sur `base: main`, donc son `PR gate` n'y est JAMAIS poste.
    Lire la protection de `main` pour une telle PR affirmait un check requis
    absent : un « BLOQUEE sans rouge visible » (#21463) sur une PR que
    GitHub, lui, juge `CLEAN`. L'instrument inventait donc le blocage."""
    try:
        doc = json.loads(_run_gh(["api", f"repos/{REPO}/pulls/{pr}"]))
    except (RuntimeError, ValueError, KeyError, TypeError):
        return None
    ref = (doc.get("base") or {}).get("ref")
    return ref if isinstance(ref, str) and ref else None


def render(sha: str, legs: list[dict],
           required: set[str] | None = None) -> dict:
    latest = fold_latest(legs)
    reds = sorted(name for name, leg in latest.items()
                  if leg.get("conclusion") in RED)
    residuals = residual_reds(legs)
    counts: dict[str, int] = {}
    for leg in legs:
        counts[leg.get("name") or leg.get("context") or "?"] = \
            counts.get(leg.get("name") or leg.get("context") or "?", 0) + 1
    # #21463 -- un check requis JAMAIS POSTE est invisible au fold : la liste
    # plate `commits/<head>/check-runs` ne le contient tout simplement pas,
    # donc `latest` le montre ni rouge ni vert. Si le jeu des checks requis est
    # connu (`required` non-None), le rendre explicite : `missing_required` =
    # requis - presents. `None` (indeterminable, protection illisible) et `[]`
    # (aucun manque) sont distincts -- ne pas les confondre.
    if required is None:
        missing_required: set[str] | None = None
    else:
        missing_required = sorted(required - set(latest.keys()))
    return {
        "head": sha,
        "n_legs": len(legs),
        "n_names": len(latest),
        "latest": {name: {"conclusion": leg.get("conclusion"),
                          "started_at": leg.get("started_at")}
                   for name, leg in sorted(latest.items())},
        "legs_per_name": counts,
        "latest_reds": reds,
        "residual_reds": residuals,
        "missing_required": missing_required,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--pr", type=int)
    g.add_argument("--sha")
    ap.add_argument("--json", action="store_true", dest="as_json")
    args = ap.parse_args(argv)
    try:
        sha, legs = collect(pr=args.pr, sha=args.sha)
    except RuntimeError as exc:
        print(f"instrument error: {exc}", file=sys.stderr)
        return 2
    # #21463 -- le jeu des checks requis, lu a la protection de la branche
    # CIBLEE par la PR (best-effort : None si illisible, alors missing_required
    # reste None et n'influence ni la sortie ni le code de sortie).
    # La base se lit sur la PR elle-meme : une PR empilee (base = branche de
    # feature) n'exige aucun check, et lire `main` affirmait un check absent.
    base = (_pr_base(args.pr) if args.pr else None) or "main"
    required = _required_contexts(base=base)
    state = render(sha, legs, required)
    state["base"] = base
    if args.as_json:
        print(json.dumps(state, ensure_ascii=False, indent=1))
    else:
        print(f"head {sha} -- {state['n_legs']} jambes / {state['n_names']} noms "
              f"(source: commits/<head>/check-runs ; base {base})")
        multi = {n: c for n, c in state["legs_per_name"].items() if c > 1}
        for name, leg in sorted(state["latest"].items()):
            mark = "RED" if leg["conclusion"] in RED else \
                   "..." if leg["conclusion"] not in GREEN else "OK"
            extra = f" x{multi[name]} jambes" if name in multi else ""
            print(f"  [{mark}] {name}: {leg['conclusion']} @{leg['started_at']}{extra}")
        if state["residual_reds"]:
            print(f"residual_reds ({len(state['residual_reds'])}) -- rouges "
                  f"supersedes encore presents sous un vert recent ; ne "
                  f"presagent PAS l'etat merge (#11532 CodeQL a bloque ainsi, "
                  f"#16232 a merge malgre) :")
            for r in state["residual_reds"]:
                print(f"    {r['name']}: {r['conclusion']} @{r['started_at']}")
        if state["missing_required"]:
            print(f"missing_required ({len(state['missing_required'])}) -- checks "
                  f"REQUIS absents de la tete (jamais postes) ; la PR est "
                  f"BLOCHEE sans rouge visible (#21463) :")
            for name in state["missing_required"]:
                print(f"    [MISSING-REQUIRED] {name}")
        elif state["missing_required"] is None:
            print("missing_required: indeterminable (protection de branche "
                  "illisible) -- aucune absence n'est affirmee")
    # #21463 -- « pas un vert » : un check requis absent de la tete rend le
    # verdict NON-vert (exit 1), au meme titre qu'un rouge. `missing_required`
    # n'est truthy que s'il est une liste NON VIDE : None (indeterminable) et
    # [] (aucun manque) restent verts.
    return 1 if (state["latest_reds"] or state["missing_required"]) else 0


if __name__ == "__main__":
    sys.exit(main())
