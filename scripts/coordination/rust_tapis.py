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
`scripts/notebook_tools/md_table_sweep_comment.py`), sur l'issue de la station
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
"""
from __future__ import annotations

import argparse
import datetime
import json
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

#: Racine des carnets dans l'arbre du depot.
RACINE_NOTEBOOKS = "MyIA.AI.Notebooks/"

#: Depot GitHub (les lectures reseau).
DEPOT_GH = os.environ.get("GH_REPO", "jsboige/CoursIA")

#: Le chemin des stations (#26510, commentaire 7727130907, 15/12).
#: `series` : prefixes de chemin (relatifs a `MyIA.AI.Notebooks/`) nommes au
#: trace pour la station. Une page dont la serie n'est pas nommee ici n'est
#: pas classee : elle ressort en `hors chemin`.
STATIONS: tuple[dict, ...] = (
    {
        "numero": 1,
        "titre": "Sudoku",
        "series": ("Sudoku",),
        "issue": 32244,
        "crates": "ndarray, plotters, cp_sat, z3, dlx",
    },
    {
        "numero": 2,
        "titre": "Search fondations et CSP",
        "series": ("Search/Part1-Foundations", "Search/Part2-CSP"),
        "issue": 32245,
        "crates": "petgraph, ndarray, plotters, rand, cp_sat",
    },
    {
        "numero": 3,
        "titre": "Theorie des jeux et sous-series",
        "series": ("GameTheory",),
        "issue": 32246,
        "crates": "ndarray, plotters, petgraph, z3 ; nashpy reecrit",
    },
    {
        "numero": 4,
        "titre": "SymbolicAI",
        "series": (
            "SymbolicAI/SMT",
            "SymbolicAI/SemanticWeb",
            "SymbolicAI/ArgumentAnalysis",
            "SymbolicAI/Planners",
            "ML/ApprentissageSymbolique",
            "SymbolicAI/SmartContracts",
            "SymbolicAI/SymPy",
            "SymbolicAI/Tweety",
        ),
        "issue": None,
        "crates": "z3, oxigraph, reserves de licence des lots 7 et 8",
    },
    {
        "numero": 5,
        "titre": "Search cas pratiques et frontieres",
        "series": ("Search/Part3-Cas-pratiques", "Search/Part4-Metaheuristics",
                   "Search/Part5-Frontieres"),
        "issue": None,
        "crates": "cp_sat, highs, ndarray, plotters",
    },
    {
        "numero": 6,
        "titre": "ML, RL et Probas",
        "series": ("ML/DataScienceWithAgents", "ML/ApprentissageParRenforcement", "Probas"),
        "issue": None,
        "crates": "linfa, smartcore, candle ou burn ; environnements RL ecrits en Rust",
    },
    {
        "numero": 7,
        "titre": "SciencesCalcul",
        "series": (
            "SciencesCalcul/Informatique",
            "SciencesCalcul/Physique",
            "SciencesCalcul/Mathematiques",
            "SciencesCalcul/Biologie",
            "SciencesCalcul/Droit",
        ),
        "issue": None,
        "crates": "std d'abord",
    },
)

#: L'issue de synthese du grand tapis (#32251).
ISSUE_SYNTHESE = 32251

#: L'issue de qualification des bibliotheques (#32250) : tant qu'elle n'est
#: pas close, les colonnes de contenu valent `a qualifier`.
ISSUE_QUALIFICATION = 32250

#: Age au-dela duquel un claim sans PR est perime (protocole de claim).
SEUIL_PEREMPTION_H = 48

#: Marqueur des commentaires de station.
MARQUEUR_STATION = "<!-- RUST-TAPIS:STATION-{numero}:START -->"
FIN_STATION = "<!-- RUST-TAPIS:STATION-{numero}:END -->"

#: Marqueur du commentaire de synthese.
MARQUEUR_SYNTHESE = "<!-- RUST-TAPIS:SYNTHESE:START -->"
FIN_SYNTHESE = "<!-- RUST-TAPIS:SYNTHESE:END -->"

#: Marqueur du commentaire des pages hors chemin.
MARQUEUR_HORS_CHEMIN = "<!-- RUST-TAPIS:HORS-CHEMIN:START -->"
FIN_HORS_CHEMIN = "<!-- RUST-TAPIS:HORS-CHEMIN:END -->"

#: Valeur des colonnes de contenu tant que #32250 n'a pas livre.
A_QUALIFIER = "a qualifier"

_ISO = "%Y-%m-%dT%H:%M:%SZ"

#: Les titres d'issue qui portent un page du chemin Rust.
_TITRE_PAGE = re.compile(
    r"^(Spec portage Rust|Parite Rust)\s*[-:]\s*(?P<page>.+?)"
    r"(\s*\((?P<lot>[^)]*)\))?\s*$"
)

#: Les titres d'issue qui portent un lot.
_TITRE_LOT = re.compile(r"^\[Origami Rust\]\s*Lot\s*.?Rust std\s*·\s*(?P<lot>.+?)\s*$")

#: Les titres d'issue qui portent une station du chemin.
_TITRE_STATION = re.compile(r"^\[Chemin Rust · Station (?P<numero>\d+)\]")


@dataclass(frozen=True)
class Page:
    """Un jumeau Rust a creer."""

    station: int | None
    serie: str
    nom: str
    chemin_csharp: str
    chemin_python: str | None
    chemin_rust: str

    @property
    def hors_chemin(self) -> bool:
        return self.station is None

    @property
    def dossier(self) -> str:
        return str(Path(self.chemin_rust).parent).replace("\\", "/")


@dataclass
class Claim:
    """Un marqueur de claim lu sur une issue du chemin."""

    lane: str
    issue: int
    marker: str
    created_at: str
    paths: tuple[str, ...] | None
    url: str = ""
    action: str = "open"
    titre_issue: str = ""


@dataclass
class Ligne:
    """Une ligne de la table."""

    page: Page
    cible: str = A_QUALIFIER
    spec: str = "a specifier"
    amorce: str = "a qualifier"
    specifieur: str = "-"
    codeur: str = "-"
    claim: str = "-"
    pr: str = "-"
    etat: str = "a specifier"
    notes: list[str] = field(default_factory=list)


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


def _serie_de(chemin_rel: str) -> str:
    """La serie d'une page : les deux premiers segments du chemin relatif.

    `GameTheory/SocialChoice/X.ipynb` -> `GameTheory/SocialChoice` ;
    `GameTheory/X.ipynb` -> `GameTheory`.
    """
    parts = chemin_rel.split("/")
    if len(parts) == 1:
        return parts[0]
    if len(parts) == 2:
        return parts[0]
    return "/".join(parts[:2])


def _station_de(chemin_rel: str) -> int | None:
    """La station d'une page, ou `None` (hors chemin).

    Une serie nommee au trace (#26510, commentaire 7727130907) donne sa
    station ; toute autre serie n'est pas classee d'office.
    """
    serie = _serie_de(chemin_rel)
    for station in STATIONS:
        for prefixe in station["series"]:
            if serie == prefixe or serie.startswith(prefixe + "/"):
                return int(station["numero"])
    return None


def pool_pages(tracked: list[str]) -> list[Page]:
    """Les pages a porter : un jumeau C# sans jumeau Rust.

    La cle de jumeau est le chemin du carnet **sans** son drapeau de langage :
    `X-CSharp.ipynb` et `X-Rust.ipynb` sont la meme page. Une page dont le
    jumeau Rust existe deja n'est pas a porter ; son carnet Python est
    recherche a la meme cle.
    """
    rust = {p for p in tracked if p.endswith("-Rust.ipynb")}
    python_ = {p for p in tracked if p.endswith("-Python.ipynb")}
    pages: list[Page] = []
    for chemin in tracked:
        if not chemin.endswith("-CSharp.ipynb"):
            continue
        base = chemin[: -len("-CSharp.ipynb")]
        if base + "-Rust.ipynb" in rust:
            continue
        rel = chemin[len(RACINE_NOTEBOOKS):] if chemin.startswith(RACINE_NOTEBOOKS) else chemin
        nom = Path(rel).name[: -len("-CSharp.ipynb")]
        pages.append(Page(
            station=_station_de(rel),
            serie=_serie_de(rel),
            nom=nom,
            chemin_csharp=chemin,
            chemin_python=base + "-Python.ipynb" if base + "-Python.ipynb" in python_ else None,
            chemin_rust=base + "-Rust.ipynb",
        ))
    pages.sort(key=lambda p: (p.station is None, p.station or 0, p.serie, p.nom))
    return pages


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
        if not (_TITRE_STATION.match(titre) or _TITRE_LOT.match(titre)
                or _TITRE_PAGE.match(titre)):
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
            ))
    return claims


def _forme_graphql(commentaire: dict) -> dict:
    """Un commentaire REST mis a la forme que le lecteur de claims attend.

    Le lecteur officiel (`check_lane_claim._parse_claim_events`) lit la forme
    GraphQL (`author.login`, `createdAt`, `url`). L'API REST rend
    `user.login`, `created_at`, `html_url` : sans cette traduction, le claim
    serait lu **sans auteur et sans horodatage** -- la peremption ne serait
    plus mesurable.
    """
    return {
        "body": commentaire.get("body") or "",
        "author": {"login": (commentaire.get("user") or {}).get("login")},
        "createdAt": commentaire.get("created_at"),
        "url": commentaire.get("html_url"),
    }


def claims_actifs(claims: list[Claim]) -> dict[str, Claim]:
    """Le dernier claim **actif** par lane.

    Le reducteur est celui du protocole : `[CLAIMED]` et `[CLAIMED-AMEND]`
    ouvrent, les autres marqueurs ferment. Un lane sans `lane` lisible est
    signale comme `(non attribuee)` : elle n'est jamais devinee.
    """
    actifs: dict[str, Claim] = {}
    for claim in sorted(claims, key=lambda c: (c.created_at, c.issue)):
        if claim.action == "open":
            actifs[claim.lane] = claim
        elif claim.lane in actifs:
            del actifs[claim.lane]
    return actifs


def _cellule_claim(claim: Claim, largeur: int = 70) -> str:
    """La cellule « claim » : la lane, le perimetre, l'horodatage.

    Un claim peut porter vingt chemins : la cellule tronque le perimetre
    plutot que de laisser une ligne de tableau de dix metres.
    """
    if claim.paths:
        perimetre = f"{len(claim.paths)} chemin(s) : {claim.paths[0]}"
    else:
        perimetre = "epic-wide"
    if len(perimetre) > largeur:
        perimetre = perimetre[: largeur - 3] + "..."
    return f"{claim.lane} — {perimetre} — {claim.created_at}"


def _couvre_chemin(glob: str, chemin: str) -> bool:
    """Un glob de clause `paths:` couvre-t-il ce chemin ?"""
    import fnmatch  # noqa: PLC0415

    if glob == chemin:
        return True
    if fnmatch.fnmatch(chemin, glob):
        return True
    # Un glob de dossier (`.../Dossier/**`) couvre tout son contenu.
    if glob.endswith("/**"):
        return chemin.startswith(glob[:-2])
    return False


def _couvre(claim: Claim, page: Page) -> bool:
    """Le claim couvre-t-il la page ?

    - clause `paths:` presente : la page est couverte si l'un des globs
      couvre le chemin Rust, le chemin C# ou le chemin Python ;
    - clause absente : le claim est **epic-wide** sur son issue. Il ne
      couvre alors que les pages de cette issue -- et l'issue est identifiee
      par le titre (station, lot, ou spec de page).
    """
    if claim.paths:
        for chemin in (page.chemin_rust, page.chemin_csharp, page.chemin_python or ""):
            if chemin and any(_couvre_chemin(g, chemin) for g in claim.paths):
                return True
        return False
    return False


def _pages_de_lot(titre: str, pages: list[Page]) -> list[Page] | None:
    """Les pages d'un lot, deduites de son titre.

    Un lot nomme une famille (« Rust std · Informatique ») : on retient les
    pages dont la serie porte ce mot. Une correspondance **ambigue** (plusieurs
    familles) rend `None` : le claim epic-wide du lot n'est alors attribue a
    aucune page plutot qu'a un lot de pages au hasard.
    """
    m = _TITRE_LOT.match(titre)
    if not m:
        return None
    mot = m.group("lot").strip().lower()
    if not mot:
        return None
    retenues = [p for p in pages if mot in p.serie.lower()]
    if not retenues:
        return None
    series = {p.serie for p in retenues}
    if len(series) > 3:
        return None
    return retenues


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
    for pr in prs:
        titre = (pr.get("title") or "").lower()
        branche = ((pr.get("head") or {}).get("ref") or "").lower()
        if "rust" not in titre and "rust" not in branche:
            continue
        for chemin in _fichiers_pr(int(pr["number"])):
            indexe.setdefault(chemin, []).append(pr)
    return indexe


# --------------------------------------------------------------------------
# L'etat d'une page
# --------------------------------------------------------------------------

def _issue_de_page(titres: list[dict], page: Page) -> dict | None:
    """L'issue de spec d'une page, deduite de son titre.

    Le titre d'une issue de spec nomme la page (`Spec portage Rust -- X`).
    La correspondance est **exacte** : les mots du titre (minuscules, sans
    ponctuation) doivent etre ceux du nom de la page. Une correspondance
    multiple rend `None` : la page reste « a specifier » plutot que
    rattachee au hasard.
    """
    mots_page = _mots(page.nom)
    if not mots_page:
        return None
    candidats = []
    for issue in titres:
        m = _TITRE_PAGE.match(issue["title"])
        if not m:
            continue
        mots_titre = _mots(m.group("page"))
        if mots_titre and mots_titre == mots_page:
            candidats.append(issue)
    if len(candidats) == 1:
        return candidats[0]
    return None


def _mots(texte: str) -> frozenset[str]:
    """Les mots significatifs d'un nom de page (minuscules, sans ponctuation)."""
    return frozenset(
        mot for mot in re.split(r"[^0-9A-Za-z]+", texte.lower()) if mot
    )


def etat_de_page(page: Page, issues: list[dict], claims: dict[str, Claim],
                 prs_index: dict[str, list[dict]], maintenant: datetime.datetime,
                 issue_par_page: dict[str, dict]) -> Ligne:
    """La ligne d'une page : contenu, claim, PR, etat."""
    ligne = Ligne(page=page)

    issue_spec = issue_par_page.get(page.chemin_rust)
    if issue_spec is not None:
        ligne.spec = _statut_spec(issue_spec)
        ligne.amorce = _amorce(issue_spec)
        ligne.specifieur = _specifieur(issue_spec)
    else:
        ligne.spec = "a specifier"

    prs = prs_index.get(page.chemin_rust, [])
    if prs:
        pr = prs[0]
        ligne.pr = f"#{pr['number']}"
        ligne.codeur = _codeur(pr)
        ligne.etat = "en portage"
    elif issue_spec is not None:
        ligne.etat = "amorcee"

    # Le claim : le dernier claim actif qui couvre la page.
    couvrant = [
        claim for claim in claims.values()
        if _couvre(claim, page) or _couvre_epic_wide(claim, page, issue_par_page)
    ]
    if couvrant:
        claim = max(couvrant, key=lambda c: c.created_at)
        ligne.claim = _cellule_claim(claim)
        if not ligne.codeur:
            ligne.codeur = claim.lane
        age_h = _age_heures(claim.created_at, maintenant)
        if age_h is not None and age_h > SEUIL_PEREMPTION_H and not prs:
            ligne.etat = "claim perime"
            ligne.notes.append(f"claim sans PR depuis {int(age_h)} h")
    elif prs:
        ligne.etat = "portee sans claim"
        ligne.notes.append("PR ouverte sans claim actif")
    return ligne


def _couvre_epic_wide(claim: Claim, page: Page, issue_par_page: dict[str, dict]) -> bool:
    """Un claim epic-wide couvre-t-il la page ?

    Un claim sans clause `paths:` verrouille son **issue** entiere. Il ne
    couvre une page que si cette page est rattachee a cette issue :
    - issue de spec de la page : oui ;
    - issue de station : oui si la page est de cette station ;
    - issue de lot : oui si la page est du lot.
    """
    if claim.paths:
        return False
    cible = issue_par_page.get(page.chemin_rust)
    if cible is not None and cible["number"] == claim.issue:
        return True
    station_issue = _issue_de_station(claim.titre_issue)
    if station_issue is not None:
        return page.station == station_issue
    return False


def _issue_de_station(titre: str) -> int | None:
    m = _TITRE_STATION.match(titre)
    return int(m.group("numero")) if m else None


def _specifieur(issue: dict) -> str:
    """La lane qui a ecrit la spec (le tag `Grain:` du corps de l'issue).

    Le corps porte la ligne `Grain: <genre> -- lane <machine:workspace>` : c'est
    la que se lit la lane du specifieur. Une page dont le corps ne porte pas
    de tag reste « a lire dans le body » : la lane n'est jamais devinee.
    """
    corps = issue.get("body") or ""
    for ligne in corps.splitlines():
        if ligne.startswith("Grain:") and "-- lane " in ligne:
            return ligne.split("-- lane ", 1)[1].strip().split()[0]
    m = re.search(r"\blane ([A-Za-z0-9_.-]+:[A-Za-z0-9_.-]+)", corps)
    return m.group(1) if m else "(a lire dans le body)"


def _statut_spec(issue: dict) -> str:
    """Le statut de la spec d'une page, lu dans le corps de son issue.

    L'issue porte son statut entre crochets (`[SPEC-DRAFT]`) et la mention de
    l'amorce ; l'amorce a sa propre colonne (`_amorce`), la porte avant le
    codeur. Sans issue de spec, la page est « a specifier ».
    """
    corps = issue.get("body") or ""
    m = re.search(r"\[(SPEC-[A-Z]+)\]", corps)
    return m.group(1) if m else "spec ouverte"


def _amorce(issue: dict) -> str:
    """L'amorce est-elle **executee** ? (colonne « Amorce executee »)

    Trois valeurs, jamais deux : `oui` quand l'issue mentionne le noyau
    `evcxr` (l'amorce a ete executee), `non` quand l'amorce est ecrite mais
    pas executee, `a qualifier` quand l'issue n'en dit rien. La colonne est
    la **porte avant le codeur** : un codeur ne prend une page que si
    l'amorce est executee.
    """
    corps = (issue.get("body") or "").lower()
    if "evcxr" in corps:
        return "oui"
    if "amorce" in corps:
        return "non"
    return A_QUALIFIER


def _codeur(pr: dict) -> str:
    """La lane qui porte le portage.

    Les PRs du modele `nb_coder` portent une branche `nbcoder/...` : la lane
    qui les porte est celle du modele. Sinon, la lane est a confirmer par le
    coordinateur (le login GitHub n'est pas une lane).
    """
    branche = (pr.get("head") or {}).get("ref") or ""
    if branche.startswith("nbcoder/"):
        return "myia-ai-01:vllm (modele nb_coder)"
    return "lane a confirmer"


def _age_heures(created_at: str, maintenant: datetime.datetime) -> float | None:
    """L'age d'un claim en heures, ou `None` si l'horodatage est illisible."""
    if not created_at:
        return None
    try:
        moment = datetime.datetime.strptime(created_at, _ISO).replace(
            tzinfo=datetime.timezone.utc)
    except ValueError:
        return None
    return (maintenant - moment).total_seconds() / 3600.0


# --------------------------------------------------------------------------
# Les signaux
# --------------------------------------------------------------------------

def signaux(lines: list[Ligne], maintenant: datetime.datetime) -> dict[str, list[dict]]:
    """Les trois signaux de claim.

    - **perime** : page claimee, sans PR, claim de plus de 48 h ;
    - **absent** : page portee (PR ouverte) sans claim actif ;
    - **double** : deux lanes actives sur la meme page.
    """
    perime: list[dict] = []
    absent: list[dict] = []
    double: list[dict] = []
    for ligne in lines:
        if ligne.etat == "claim perime":
            perime.append({"page": ligne.page.chemin_rust, "notes": ligne.notes})
        if ligne.etat == "portee sans claim":
            absent.append({"page": ligne.page.chemin_rust, "notes": ligne.notes})
    return {"perime": perime, "absent": absent, "double": double}


def lanes_actives(lines: list[Ligne], claims: dict[str, Claim]) -> dict[str, int]:
    """Les lanes actives, et le nombre de pages qu'elles couvrent."""
    compte: dict[str, int] = {}
    for ligne in lines:
        for claim in claims.values():
            if _couvre(claim, ligne.page):
                compte[claim.lane] = compte.get(claim.lane, 0) + 1
    return compte


def detecter_doubles(lines: list[Ligne], claims: dict[str, Claim]) -> list[dict]:
    """Les pages couvertes par deux lanes actives distinctes."""
    resultat: list[dict] = []
    for ligne in lines:
        lanes = {
            claim.lane for claim in claims.values()
            if _couvre(claim, ligne.page) or _couvre_epic_wide(claim, ligne.page, {})
        }
        if len(lanes) > 1:
            resultat.append({"page": ligne.page.chemin_rust, "lanes": sorted(lanes)})
    return resultat


# --------------------------------------------------------------------------
# Rendu
# --------------------------------------------------------------------------

_COLONNES = (
    "Station", "Serie", "Page", "Carnet Python", "Jumeau C#",
    "Bibliotheques", "Cible Rust", "Spec", "Amorce executee", "Specifieur",
    "Codeur", "Claim", "PR, etat",
)


def _cellule(valeur: object) -> str:
    """Une cellule de tableau markdown : pas de `|` dedans."""
    return str(valeur or "-").replace("|", "/").replace("\n", " ")


def table_station(numero: int | None, lignes: list[Ligne]) -> str:
    """Le tableau markdown d'une station (ou du hors-chemin)."""
    titre = "Hors chemin (non classe au trace)" if numero is None else f"Station {numero}"
    out = [f"### {titre} — {len(lignes)} page(s)", ""]
    out.append("| " + " | ".join(_COLONNES) + " |")
    out.append("| " + " | ".join("---" for _ in _COLONNES) + " |")
    for ligne in lignes:
        page = ligne.page
        out.append("| " + " | ".join(_cellule(v) for v in (
            page.station if page.station is not None else "hors chemin",
            page.serie,
            page.nom,
            Path(page.chemin_python).name if page.chemin_python else "aucun",
            Path(page.chemin_csharp).name,
            A_QUALIFIER,
            ligne.cible,
            ligne.spec,
            ligne.amorce,
            ligne.specifieur,
            ligne.codeur,
            ligne.claim,
            f"{ligne.pr} — {ligne.etat}" if ligne.pr != "-" else ligne.etat,
        )) + " |")
    return "\n".join(out)


def corps_synthese(repartition: dict, signaux_calc: dict, lignes: list[Ligne],
                   maintenant: datetime.datetime,
                   lanes: dict[str, int] | None = None) -> str:
    """Le corps du commentaire de synthese sur #32251."""
    horodatage = maintenant.strftime(_ISO)
    out = [MARQUEUR_SYNTHESE,
           f"**Grand tapis des portages Rust** — {sum(len(v) for v in repartition.values())} "
           f"page(s) a porter (mesure du {horodatage}, `git ls-files` sur `main`).",
           ""]
    out.append("| Station | Pages | A specifier | Amorcees | Amorce executee "
               "| En portage | Livrees |")
    out.append("| --- | --- | --- | --- | --- | --- | --- |")
    for numero in sorted(repartition):
        lot = repartition[numero]
        etats = [ligne.etat for ligne in lot]
        out.append(
            f"| {numero} | {len(lot)} | "
            f"{etats.count('a specifier')} | {etats.count('amorcee')} | "
            f"{sum(1 for ligne in lot if ligne.amorce == 'oui')} | "
            f"{etats.count('en portage')} | {etats.count('livre')} |"
        )
    out.append("")
    if lanes:
        out.append("**Lanes actives** (claim actif sur au moins une page)")
        out.append("")
        for lane in sorted(lanes, key=lambda nom: -lanes[nom]):
            out.append(f"- `{lane}` — {lanes[lane]} page(s)")
        out.append("")
    out.append("**Signaux de claim**")
    out.append("")
    out.append(f"- perime (claim sans PR depuis plus de {SEUIL_PEREMPTION_H} h) : "
               f"{len(signaux_calc['perime'])}")
    out.append(f"- absent (page portee sans claim) : {len(signaux_calc['absent'])}")
    out.append(f"- double (deux lanes sur une meme page) : {len(signaux_calc['double'])}")
    for cle in ("perime", "absent", "double"):
        for entree in signaux_calc[cle][:20]:
            out.append(f"  - `{cle}` — `{entree.get('page')}`")
    out.append("")
    out.append(
        "Les colonnes « bibliotheques » et « cible Rust » valent "
        f"`{A_QUALIFIER}` tant que #{ISSUE_QUALIFICATION} n'a pas livre "
        "l'inventaire : aucune crate n'est devinee. La colonne "
        "« Amorce executee » vaut « oui » quand l'issue de spec mentionne le "
        "noyau `evcxr`, « non » quand l'amorce est ecrite sans etre executee, "
        f"`{A_QUALIFIER}` sinon : c'est la porte avant le codeur."
    )
    out.append(FIN_SYNTHESE)
    return "\n".join(out)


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
VERSION_CACHE = 2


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

    donnees = {
        "pages": [vars(p) for p in pages],
        "issues": issues,
        "claims": [vars(c) for c in claims],
        "prs_index": {
            chemin: [{"number": p["number"], "title": p.get("title", ""),
                      "head": p.get("head", {})} for p in prs_liste]
            for chemin, prs_liste in indexe.items()
        },
    }
    _ecrire_cache(repo, donnees)
    return donnees


def _reconstruire(donnees: dict) -> tuple[list[Page], list[dict], list[Claim],
                                          dict[str, list[dict]]]:
    pages = [Page(**p) for p in donnees["pages"]]
    issues = donnees["issues"]
    claims = [Claim(**c) for c in donnees["claims"]]
    prs_index = donnees["prs_index"]
    return pages, issues, claims, prs_index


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

    actifs = claims_actifs(claims)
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
