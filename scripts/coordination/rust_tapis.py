#!/usr/bin/env python3
"""Grand tapis des portages Rust (#32251) -- une table par page, claims compris.

Ce que fait cet organe
----------------------

Il rend la **table de tapis** des portages Rust a prevoir : une ligne par
jumeau Rust a creer, avec la station, la serie, la page, le carnet Python
source, le jumeau C#, les bibliotheques, la cible Rust, l'etat de la spec,
l'amorce executee, le specifieur, le codeur, le claim (lu comme
``scripts/check_lane_claim.py`` le lit, clause ``paths:`` comprise), et la PR
avec son etat.

Il ne tient **aucun etat persistant** : tout est recalcule depuis
``git ls-files``, les issues et les PRs ouvertes. Le cache de lectures GitHub
est un-cache de *transport* (TTL par defaut 15 min), pas un etat du tapis.

Le chemin des stations vient du trace du coordinateur (#26510, commentaire
7727130907, 15/12, precise a 10:00Z) : sept stations, et 122 pages hors
chemin par defaut. Les pages d'une serie **non nommee** au trace ne sont pas
classees d'office : elles sont ressorties comme
`hors chemin (serie non nommee au trace)`, avec leur serie, pour arbitrage.
Le 15/12 a 10:00Z, le trace a **nomme** les trois series qui ne l'etaient pas
(`SciencesCalcul/Droit` en station 7, `Search/Part4-Metaheuristics` en 5,
`SymbolicAI/SymPy` en 4) : elles quittent « hors chemin » et rejoignent leur
station, **les comptes du tableau ne changent pas** (482 pages au total).
Aucune serie non nommee ne subsiste au 15/12 10:00Z : la regle reste en
place pour le prochain trace qui en nommerait une autre, et l'ecart y serait
**affiche**, jamais tranche en silence.

Usage
-----

    python scripts/coordination/rust_tapis.py                 # la table, en markdown
    python scripts/coordination/rust_tapis.py --json          # la table, en JSON
    python scripts/coordination/rust_tapis.py --publish       # publie les commentaires a marqueur
    python scripts/coordination/rust_tapis.py --station 2     # une station seule
    python scripts/coordination/rust_tapis.py --signaux       # les signaux de claim seuls

Publication : un commentaire a marqueur **par station**, rafraichi en place
(modele `GRAIN-ORPHANS-SWEEP` de #13086, voir
`scripts/notebook_tools/prose/md_table_sweep_comment.py`), sur l'issue de la station
quand elle existe (#32244, #32245, #32246 pour les stations 1 a 3), sinon sur
#32251. Une synthese par station est publiee sur #32251.

Garde de lecture
----------------

Les colonnes **« bibliotheques »** et **« cible Rust »** valent
`a qualifier` tant que #32250 n'a pas livre l'inventaire : aucune
crate n'est devinee. Quand #32250 livrera, l'organe lira son artefact et
remplira la cible ; c'est une porte de **fail-CLOSED** sur le contenu, pas sur
le compte de lignes.

La colonne **« Amorce executee »** est une porte **avant le codeur** : « oui »
quand l'issue de spec mentionne le noyau `evcxr`, « non » quand l'amorce est
ecrite sans etre executee, `a qualifier` quand l'issue n'en dit rien.

Signaux de claim
----------------

Trois signaux, calcules sur les claims actifs :

- **perime** : une page claimee sans PR depuis plus de 48 h ;
- **absent** : une page portee (PR ouverte) sans claim ;
- **double** : deux lanes actives sur la meme page.

Le seuil de 48 h est celui du protocole de claim (`check_lane_claim.py`,
peremption 48 h).

La couche d'analyse et de rendu (#26364)
----------------------------------------

La couche qui décide de l'état d'une page, des signaux, du pool et des
tableaux vit dans le module pur « rust_tapis_analyse.py » : l'organe lit et
publie (git, « gh », cache, horloge, sortie), le module décide. Le module ne
lit ni fichier, ni réseau, ni horloge ; ses noms sont réimportés ici pour que
l'espace de noms de l'organe reste le même. Se croise ici le cœur pur de
« prs_par_fichier » : le criblage « prs_rust » vient du module, la lecture des
fichiers de chaque PR reste dans l'organe.
"""
from __future__ import annotations

import argparse
import datetime
import json
import os
import subprocess
import sys
import time
from pathlib import Path

COORDINATION_DIR = Path(__file__).resolve().parent
if str(COORDINATION_DIR) not in sys.path:
    sys.path.insert(0, str(COORDINATION_DIR))

# La couche PURE d'analyse et de rendu (#26364, tranche T7) : elle reçoit du
# texte et des structures déjà lus et rend des structures, sans disque, sans
# réseau, sans horloge, sans journal. Ses noms sont importés ici pour que
# l'espace de noms de l'organe reste le même (mêmes constantes, mêmes
# fonctions, mêmes sorties).
from rust_tapis_analyse import (  # noqa: E402,F401
    A_QUALIFIER,
    Claim,
    FIN_SYNTHESE,
    ISSUE_QUALIFICATION,
    Ligne,
    MARQUEUR_SYNTHESE,
    Page,
    RACINE_NOTEBOOKS,
    SEUIL_PEREMPTION_H,
    STATIONS,
    _COLONNES,
    _ISO,
    _age_heures,
    _amorce,
    _cellule,
    _cellule_claim,
    _codeur,
    _couvre,
    _couvre_chemin,
    _couvre_epic_wide,
    _forme_graphql,
    _issue_de_page,
    _issue_de_station,
    _mots,
    _pages_de_lot,
    _reconstruire,
    _serie_de,
    _specifieur,
    _station_de,
    _statut_spec,
    claims_actifs,
    corps_synthese,
    detecter_doubles,
    est_issue_du_chemin,
    etat_de_page,
    lanes_actives,
    pool_pages,
    prs_rust,
    signaux,
    table_station,
)

#: Depot GitHub (les lectures reseau).
DEPOT_GH = os.environ.get("GH_REPO", "jsboige/CoursIA")


#: L'issue de synthese du grand tapis (#32251).
ISSUE_SYNTHESE = 32251


#: Marqueur des commentaires de station.
MARQUEUR_STATION = "<!-- RUST-TAPIS:STATION-{numero}:START -->"
FIN_STATION = "<!-- RUST-TAPIS:STATION-{numero}:END -->"


#: Marqueur du commentaire des pages hors chemin.
MARQUEUR_HORS_CHEMIN = "<!-- RUST-TAPIS:HORS-CHEMIN:START -->"
FIN_HORS_CHEMIN = "<!-- RUST-TAPIS:HORS-CHEMIN:END -->"


# --------------------------------------------------------------------------
# Le pool : pages C# sans jumeau Rust
# --------------------------------------------------------------------------

def _fichiers_tracked(repo: str) -> list[str]:
    """Les fichiers suivis de l'arbre, par `git ls-files`."""
    sortie = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", repo, "ls-files"],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        check=True, timeout=180,
    ).stdout
    return [ligne for ligne in sortie.splitlines() if ligne.strip()]


# --------------------------------------------------------------------------
# Les lectures GitHub
# --------------------------------------------------------------------------

def _gh(args: list[str], timeout: int = 90) -> str:
    """Un appel `gh` en lecture seule, avec le jeton de l'identite epinglee."""
    env = dict(os.environ)
    jeton = env.get("GH_TOKEN")
    if not jeton:
        try:
            jeton = subprocess.run(
                ["gh", "auth", "token", "--user", "jsboige"],
                capture_output=True, text=True, encoding="utf-8", errors="replace",
                check=True, timeout=60,
            ).stdout.strip()
            env["GH_TOKEN"] = jeton
        except Exception:  # noqa: BLE001 -- lecture seulement : on continue
            pass
    proc = subprocess.run(
        args, capture_output=True, text=True, encoding="utf-8", errors="replace",
        timeout=timeout, env=env,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args[:3])} : rc={proc.returncode} {proc.stderr[:400]}")
    return proc.stdout


def _api(path: str, timeout: int = 90) -> list:
    """Une lecture REST paginee (`gh api --paginate --slurp`)."""
    brut = _gh(["gh", "api", "--paginate", "--slurp", path], timeout=timeout)
    donnees = json.loads(brut)
    if isinstance(donnees, list) and donnees and isinstance(donnees[0], list):
        return [item for page in donnees for item in page]
    return donnees if isinstance(donnees, list) else [donnees]


def _issues_du_chemin() -> list[dict]:
    """Les issues ouvertes du chemin Rust (station, lot, spec de page).

    La recherche porte sur le **titre** (`in:title Rust`) : c'est la que le
    chemin Rust nomme ses pages. Mesure du 15/12 : 46 issues ouvertes portent
    `Rust` dans leur titre, contre 233 qui le portent dans le corps.

    L'API de recherche rend le **corps entier** de chaque issue (verifie :
    35 522 caracteres pour #32252, identique a `gh issue view`) : le statut de
    la spec, l'amorce et la lane du specifieur en sortent sans un appel de
    plus par issue.
    """
    brut = _gh([
        "gh", "api", "--paginate", "--slurp",
        f"search/issues?q=repo:{DEPOT_GH}+is:issue+is:open+in:title+Rust&per_page=100",
    ], timeout=120)
    donnees = json.loads(brut)
    enveloppes = donnees if isinstance(donnees, list) else [donnees]
    items: list[dict] = []
    for enveloppe in enveloppes:
        if isinstance(enveloppe, dict) and "items" in enveloppe:
            items.extend(enveloppe["items"])
        elif isinstance(enveloppe, list):
            items.extend(enveloppe)
    resultat: list[dict] = []
    for issue in items:
        titre = issue.get("title") or ""
        if not est_issue_du_chemin(titre):
            continue
        resultat.append({
            "number": issue["number"],
            "title": titre,
            "body": issue.get("body") or "",
            "labels": [lab["name"] for lab in issue.get("labels") or []],
        })
    return resultat


def _commentaires(issue: int) -> list[dict]:
    """Les commentaires d'une issue (lecture paginee)."""
    return _api(f"repos/{DEPOT_GH}/issues/{issue}/comments?per_page=100")


def _prs_ouvertes() -> list[dict]:
    """Les PRs ouvertes (metadonnees)."""
    return _api(f"repos/{DEPOT_GH}/pulls?state=open&per_page=100")


def _etats_pr_par_lots(refs: list[int], taille: int = 50) -> dict[int, str]:
    """L'etat de PRs par lots GraphQL (50 alias par appel).

    Un appel REST par PR coutait ~105 requetes a chaque expiration du cache ;
    l'API GraphQL rend l'etat de 50 PRs dans un seul appel. Le champ `state`
    porte deja la valeur mergee (``MERGED``), pas besoin du booleen `merged`.
    """
    proprietaire, _, depot = DEPOT_GH.partition("/")
    etats: dict[int, str] = {}
    for i in range(0, len(refs), taille):
        lot = refs[i:i + taille]
        alias = " ".join(f"p{n}: pullRequest(number: {n}) {{ state }}" for n in lot)
        requete = (f'query {{ repository(owner: "{proprietaire}", name: "{depot}") '
                   f'{{ {alias} }} }}')
        try:
            data = json.loads(_gh(["gh", "api", "graphql", "-f", f"query={requete}"],
                                 timeout=120))
        except (RuntimeError, OSError, ValueError):
            continue
        noeud = (data.get("data") or {}).get("repository") or {}
        for n in lot:
            entree = noeud.get(f"p{n}")
            if isinstance(entree, dict):
                etats[n] = entree.get("state") or "CLOSED"
    return etats


def _etats_pr(refs: set[int], prs_ouverts: list[dict]) -> dict[int, str]:
    """L'etat des PRs citees par les marqueurs `[DELIVERED]`.

    Les PRs ouvertes sont deja connues (un seul appel) ; les autres sont lues
    par lots GraphQL. Une PR illisible vaut **CLOSED** : une information
    absente ne bloque jamais une lane.
    """
    etats: dict[int, str] = {}
    ouverts = {int(p["number"]) for p in prs_ouverts}
    restants = [ref for ref in sorted(refs) if ref not in ouverts]
    lus = _etats_pr_par_lots(restants)
    for ref in restants:
        etats[ref] = lus.get(ref, "CLOSED")
    for ref in sorted(ouverts.intersection(refs)):
        etats[ref] = "OPEN"
    return etats


def _fichiers_pr(pr: int) -> list[str]:
    """Les fichiers modifies par une PR."""
    brut = _gh([
        "gh", "api", "--paginate", "--slurp",
        f"repos/{DEPOT_GH}/pulls/{pr}/files?per_page=100",
    ], timeout=120)
    donnees = json.loads(brut)
    if isinstance(donnees, list) and donnees and isinstance(donnees[0], list):
        donnees = [item for page in donnees for item in page]
    return [f.get("filename") for f in donnees if f.get("filename")]


# --------------------------------------------------------------------------
# Les claims
# --------------------------------------------------------------------------

def _parse_claims(issue: dict, commentaires: list[dict]) -> list[Claim]:
    """Les claims d'une issue, lus par le parseur de `check_lane_claim.py`.

    Le lecteur officiel est reutilise tel quel : `_parse_claim_events` lit un
    evenement **par ligne de marqueur**, avec la clause `paths:` de cette
    ligne-la, l'autor de l'evenement, et son horodatage serveur.
    """
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from check_lane_claim import _parse_claim_events  # noqa: PLC0415

    claims: list[Claim] = []
    for commentaire in commentaires:
        for ev in _parse_claim_events(_forme_graphql(commentaire)):
            claims.append(Claim(
                lane=ev.lane or "(non attribuee)",
                issue=int(issue["number"]),
                marker=ev.marker,
                created_at=ev.created_at or "",
                paths=tuple(ev.paths) if ev.paths else None,
                url=ev.url or "",
                action=ev.get("action", "open"),
                titre_issue=issue.get("title") or "",
                pr_ref=ev.get("pr_ref"),
            ))
    return claims


# --------------------------------------------------------------------------
# Les PRs
# --------------------------------------------------------------------------

def prs_par_fichier(prs: list[dict]) -> dict[str, list[dict]]:
    """Les PRs ouvertes, indexees par fichier modifie.

    Le criblage : une PR de portage porte `Rust` dans son titre ou dans sa
    branche (mesure : les PRs `Add(notebooks,#N): X-Rust — portage depuis
    X-Python`). Les seules PRs dont on lit la liste de fichiers sont celles-la
    -- une PR sans mention de Rust ne peut pas creer de jumeau Rust.
    """
    indexe: dict[str, list[dict]] = {}
    for pr in prs_rust(prs):
        for chemin in _fichiers_pr(int(pr["number"])):
            indexe.setdefault(chemin, []).append(pr)
    return indexe


# --------------------------------------------------------------------------
# Rendu (l'organe) : les corps des commentaires a marqueur
# --------------------------------------------------------------------------

def corps_station(numero: int, lignes: list[Ligne], issue: int | None) -> str:
    """Le corps du commentaire a marqueur d'une station."""
    horodatage = datetime.datetime.now(datetime.timezone.utc).strftime(_ISO)
    out = [MARQUEUR_STATION.format(numero=numero),
           f"**Station {numero} — {len(lignes)} page(s) a porter** "
           f"(mesure du {horodatage}).",
           ""]
    out.append(table_station(numero, lignes))
    out.append("")
    out.append(f"Issue de station : #{issue}" if issue else
               "Issue de station : pas encore ouverte.")
    out.append("")
    out.append(f"Colonnes « bibliotheques » et « cible Rust » : `{A_QUALIFIER}` "
               f"tant que #{ISSUE_QUALIFICATION} n'a pas livre l'inventaire — "
               "aucune crate n'est devinee.")
    out.append(FIN_STATION.format(numero=numero))
    return "\n".join(out)


# --------------------------------------------------------------------------
# La publication
# --------------------------------------------------------------------------

def _upsert(issue: int, corps: str) -> None:
    """Un seul commentaire a marqueur par issue, mis a jour en place.

    Les lectures et les ecritures passent par l'**API REST** : le quota
    GraphQL de ce siege est epuise, et `gh issue view --json comments`
    (GraphQL) echouerait la publication d'un organe qui n'a rien demande
    d'autre. Le corps passe par `--body-file -` (entree standard) : jamais
    par la ligne de commande, qui casse sur les accents et les `|`.
    """
    marqueur = corps.splitlines()[0]
    commentaires = _api(
        f"repos/{DEPOT_GH}/issues/{issue}/comments?per_page=100")
    cible = next(
        (c["id"] for c in commentaires
         if marqueur in (c.get("body") or "")),
        None,
    )
    if cible is not None:
        _gh(["gh", "api", f"repos/{DEPOT_GH}/issues/comments/{cible}",
             "-X", "PATCH", "-f", f"body={corps}"], timeout=90)
        return
    proc = subprocess.run(
        ["gh", "issue", "comment", str(issue), "--repo", DEPOT_GH, "--body-file", "-"],
        input=corps, capture_output=True, text=True, encoding="utf-8",
        errors="replace", timeout=90, newline="",
        env={**os.environ, "GH_TOKEN": os.environ.get("GH_TOKEN", "")},
    )
    if proc.returncode != 0:
        raise RuntimeError(f"commentaire #{issue} : {proc.stderr[:300]}")


def corps_hors_chemin(lignes: list[Ligne]) -> str:
    """Le corps du commentaire des pages hors chemin.

    Ces pages ne sont pas classees : leur serie n'est pas nommee au trace
    (#26510, commentaire 7727130907). Elles ne sont pas retirees non plus :
    elles sont listees, avec leur serie, pour arbitrage du coordinateur.
    """
    horodatage = datetime.datetime.now(datetime.timezone.utc).strftime(_ISO)
    out = [MARQUEUR_HORS_CHEMIN,
           f"**Hors chemin — {len(lignes)} page(s) non classees** au trace du "
           f"chemin Rust (mesure du {horodatage}).",
           "",
           "Le trace nomme sept stations ; ces pages sont dans des series qu'il "
           "ne nomme pas. Elles ne sont pas retirees : elles attendent "
           "l'arbitrage du coordinateur (station d'entree, ou hors chemin "
           "confirme).",
           ""]
    out.append(table_station(None, lignes))
    out.append("")
    out.append(FIN_HORS_CHEMIN)
    return "\n".join(out)


def publier(repartition: dict, signaux_calc: dict, lignes: list[Ligne],
            maintenant: datetime.datetime,
            lanes: dict[str, int] | None = None,
            hors_chemin: list[Ligne] | None = None) -> list[str]:
    """Publie les commentaires a marqueur : une station, puis la synthese."""
    publies: list[str] = []
    for numero in sorted(repartition):
        station = next((s for s in STATIONS if s["numero"] == numero), None)
        issue = station["issue"] if station else None
        cible_issue = issue or ISSUE_SYNTHESE
        corps = corps_station(numero, repartition[numero], issue)
        _upsert(cible_issue, corps)
        publies.append(f"station {numero} -> #{cible_issue}")
    if hors_chemin:
        _upsert(ISSUE_SYNTHESE, corps_hors_chemin(hors_chemin))
        publies.append(f"hors chemin -> #{ISSUE_SYNTHESE}")
    corps = corps_synthese(repartition, signaux_calc, lignes, maintenant, lanes)
    _upsert(ISSUE_SYNTHESE, corps)
    publies.append(f"synthese -> #{ISSUE_SYNTHESE}")
    return publies


# --------------------------------------------------------------------------
# Le cycle
# --------------------------------------------------------------------------

def _cache_path(repo: str) -> Path:
    return Path(repo) / ".tmp" / "rust-tapis-cache.json"


#: Version du cache de transport : un changement de forme invalide l'ancien.
#:
#: Incidence du 2027-01-01 : le champ `pr_ref` a ete ajoute aux claims sans
#: bump de version. Le cache ecrit par cette version lisait alors `pr_ref`
#: dans une version 2 du cache, etait accepte tel quel par la version 2
#: deployee sur `main`, dont le `Claim` ne connait pas ce champ : l'organe
#: plantait en `TypeError: Claim.__init__() got an unexpected keyword
#: argument 'pr_ref'`. Un changement de forme du payload ** bumps** donc la
#: version : chaque version ignore le cache de l'autre et relit ses sources.
VERSION_CACHE = 3


def _charger_cache(repo: str, ttl_s: int) -> dict | None:
    """Le cache de transport (pas un etat du tapis)."""
    chemin = _cache_path(repo)
    if not chemin.exists() or ttl_s <= 0:
        return None
    try:
        brut = json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    if brut.get("version") != VERSION_CACHE:
        return None
    if time.time() - brut.get("ecrit", 0) > ttl_s:
        return None
    return brut.get("donnees")


def _ecrire_cache(repo: str, donnees: dict) -> None:
    chemin = _cache_path(repo)
    try:
        chemin.parent.mkdir(parents=True, exist_ok=True)
        chemin.write_text(
            json.dumps({"version": VERSION_CACHE, "ecrit": time.time(),
                        "donnees": donnees}, ensure_ascii=False),
            encoding="utf-8",
        )
    except OSError:
        pass


def collecter(repo: str, ttl_cache: int = 900) -> dict:
    """Collecte les lectures : pool, issues, claims, PRs."""
    cache = _charger_cache(repo, ttl_cache)
    if cache is not None:
        return cache

    tracked = _fichiers_tracked(repo)
    pages = pool_pages(tracked)

    issues = _issues_du_chemin()
    commentaires: dict[int, list[dict]] = {}
    claims: list[Claim] = []
    for issue in issues:
        cmts = _commentaires(int(issue["number"]))
        commentaires[int(issue["number"])] = cmts
        claims.extend(_parse_claims(issue, cmts))

    prs = _prs_ouvertes()
    indexe = prs_par_fichier(prs)

    # L'etat des PRs citees par les `[DELIVERED]` : sous la semantique v2, une
    # livraison dont la PR est encore ouverte **ne libere pas** la lane.
    refs = {c.pr_ref for c in claims if c.pr_ref}
    pr_states = _etats_pr(refs, prs) if refs else {}

    donnees = {
        "pages": [vars(p) for p in pages],
        "issues": issues,
        "claims": [vars(c) for c in claims],
        "pr_states": pr_states,
        "prs_index": {
            chemin: [{"number": p["number"], "title": p.get("title", ""),
                      "head": p.get("head", {})} for p in prs_liste]
            for chemin, prs_liste in indexe.items()
        },
    }
    _ecrire_cache(repo, donnees)
    return donnees


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default=str(Path(__file__).resolve().parents[2]),
                    help="racine du depot")
    ap.add_argument("--station", type=int, default=None,
                    help="une station seule (1 a 7)")
    ap.add_argument("--json", action="store_true", help="sortie JSON")
    ap.add_argument("--publish", action="store_true",
                    help="publie les commentaires a marqueur (par defaut : impression)")
    ap.add_argument("--signaux", action="store_true",
                    help="les seuls signaux de claim")
    ap.add_argument("--cache-ttl", type=int, default=900,
                    help="duree de vie du cache de transport (0 = pas de cache)")
    args = ap.parse_args(argv)

    maintenant = datetime.datetime.now(datetime.timezone.utc)
    donnees = collecter(args.repo, args.cache_ttl)
    pages, issues, claims, prs_index = _reconstruire(donnees)

    actifs = claims_actifs(claims, donnees.get("pr_states"))
    issue_par_page = {}
    for page in pages:
        issue = _issue_de_page(issues, page)
        if issue is not None:
            issue_par_page[page.chemin_rust] = issue

    lignes: list[Ligne] = []
    for page in pages:
        ligne = etat_de_page(page, issues, actifs, prs_index, maintenant, issue_par_page)
        lignes.append(ligne)

    repartition: dict[int, list[Ligne]] = {}
    hors_chemin: list[Ligne] = []
    for ligne in lignes:
        if ligne.page.station is None:
            hors_chemin.append(ligne)
        else:
            repartition.setdefault(ligne.page.station, []).append(ligne)

    signaux_calc = signaux(lignes, maintenant)
    signaux_calc["double"] = detecter_doubles(lignes, actifs)
    lanes = lanes_actives(lignes, actifs)

    if args.signaux:
        print(json.dumps(signaux_calc, indent=2, ensure_ascii=False))
        return 0

    if args.json:
        print(json.dumps({
            "mesure": maintenant.strftime(_ISO),
            "pages": [
                {
                    "station": ligne.page.station, "serie": ligne.page.serie,
                    "page": ligne.page.nom, "csharp": ligne.page.chemin_csharp,
                    "python": ligne.page.chemin_python, "rust": ligne.page.chemin_rust,
                    "spec": ligne.spec, "specifieur": ligne.specifieur,
                    "codeur": ligne.codeur,
                    "claim": ligne.claim, "pr": ligne.pr, "etat": ligne.etat,
                    "notes": ligne.notes,
                }
                for ligne in lignes
            ],
            "signaux": signaux_calc,
        }, indent=2, ensure_ascii=False))
        return 0

    if args.station is not None:
        print(table_station(args.station, repartition.get(args.station, [])))
        return 0

    for numero in sorted(repartition):
        print(table_station(numero, repartition[numero]))
        print()
    if hors_chemin:
        print(table_station(None, hors_chemin))
        print()
    print("**Signaux de claim**")
    print(f"- perime : {len(signaux_calc['perime'])}")
    print(f"- absent : {len(signaux_calc['absent'])}")
    print(f"- double : {len(signaux_calc['double'])}")

    if args.publish:
        publies = publier(repartition, signaux_calc, lignes, maintenant, lanes,
                          hors_chemin)
        print("\n**Publie** : " + ", ".join(publies))
    return 0


if __name__ == "__main__":
    sys.exit(main())
